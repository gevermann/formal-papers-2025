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

public import Papers.arxiv_2508_19983.FiniteNetworkAlgebra
public import Papers.arxiv_2508_19983.MatchedAsymptotics

/-!
# Large-$N$ Boundary and Coefficient Asymptotics for Finite Proofreading Networks

This module establishes the first part of Section 6 (`\label{sec:rigorous}`, lines 1782–1820 of
`main.tex`) of E. Franco and J. J. L. Velázquez, *Critical lack of equilibrium in stochastic kinetic
proofreading* (`arXiv:2508.19983`): Lemma `lem:asympt F1` on the homogeneous coefficients
$F_1(N), F_2(N)$, convergence of the root ratio $\Psi_N \to \varphi(\sigma)$, and convergence of
the boundary ratio $G_N = \hat{n}_0(0) / \hat{n}_S(0) \to G$ under $\mu(N) \sim e^{-b N}$ ($b > 0$).

## Main declarations

- `Papers.arxiv_2508_19983.tendsto_finiteF1_zero_mu`,
  `Papers.arxiv_2508_19983.tendsto_finiteF1_zero_mu_div`,
  `Papers.arxiv_2508_19983.tendsto_finiteF2_zero_mu_div`,
  `Papers.arxiv_2508_19983.tendsto_finiteF2_zero_mu_div_coeffGZero`: Lemma `lem:asympt F1`.
- `Papers.arxiv_2508_19983.eventually_denomAMu_ne_zero`,
  `Papers.arxiv_2508_19983.tendsto_phiMuOne_div_phiMuTwo_pow`,
  `Papers.arxiv_2508_19983.tendsto_inv_phiMuTwo_pow`,
  `Papers.arxiv_2508_19983.tendsto_finitePsiN`,
  `Papers.arxiv_2508_19983.tendsto_coeffAMu`,
  `Papers.arxiv_2508_19983.tendsto_finiteGN`,
  `Papers.arxiv_2508_19983.tendsto_laplaceZeroC_zero_div_laplaceZeroS`: asymptotic root ratio
  $\Psi_N \to \varphi(\sigma)$ and boundary ratio $\hat{n}_0(0) / \hat{n}_S(0) \to G$.

## Source correspondence

In `main.tex` (`arXiv:2508.19983`):
- Section 6 (`\label{lem:asympt F1}`, lines 1782–1790): `tendsto_finiteF1_zero_mu`,
  `tendsto_finiteF1_zero_mu_div`, `tendsto_finiteF2_zero_mu_div`.
- Section 6 (Proposition proof, lines 1814–1820): `tendsto_finitePsiN`, `tendsto_finiteGN`,
  `tendsto_laplaceZeroC_zero_div_laplaceZeroS`.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2508_19983

/-! ### Lemma `lem:asympt F1`: Asymptotics of $F_1(N)$ and $F_2(N)$ -/

section CoefficientAsymptotics

/-- Lemma `lem:asympt F1`, part 1: for fixed $n_S, n_0$ and $\alpha > 0, E > 0$,
$F_1(N) \to n_0 - A(0) n_S$ as $N \to \infty$. -/
theorem tendsto_finiteF1_zero_mu {α E : ℝ} (hα : 0 < α) (hE : 0 < E) (Δ σ nS n0 : ℝ) :
    Tendsto (fun N : ℕ ↦ finiteF1 α E Δ σ 0 N nS n0) atTop (𝓝 (n0 - coeffAZero α E Δ σ * nS)) := by
  have hφ1_pos : 0 < phiRate α E Δ σ := phiRate_pos hα E Δ σ
  have hφ2_gt1 : 1 < phiRateTwo α E Δ σ :=
    (Real.one_lt_exp_iff.mpr hE).trans (exp_lt_phiRateTwo hα E Δ σ)
  have hφ2_pos : 0 < phiRateTwo α E Δ σ := zero_lt_one.trans hφ2_gt1
  have hrat_lt : phiRate α E Δ σ / phiRateTwo α E Δ σ < 1 :=
    (div_lt_one hφ2_pos).mpr (phiRate_lt_phiRateTwo hα E Δ σ)
  have hcongr : (fun N : ℕ ↦ finiteF1 α E Δ σ 0 N nS n0) = fun N : ℕ ↦
      (coeffAZero α E Δ σ * nS * (phiRateTwo α E Δ σ)⁻¹ ^ (N + 1) +
          (n0 - coeffAZero α E Δ σ * nS)) /
        (1 - (phiRate α E Δ σ / phiRateTwo α E Δ σ) ^ (N + 1)) := by
    ext N
    rw [finiteF1_def, coeffAMu_zero, phiMuOne_zero, phiMuTwo_zero, inv_pow, div_pow]
    have hpow2 : phiRateTwo α E Δ σ ^ (N + 1) ≠ 0 := pow_ne_zero _ hφ2_pos.ne'
    have hden : phiRateTwo α E Δ σ ^ (N + 1) - phiRate α E Δ σ ^ (N + 1) ≠ 0 := by
      simpa using (phiMuTwo_pow_sub_phiMuOne_pow_pos hα E Δ σ le_rfl N).ne'
    field_simp [hpow2, hden]
  rw [hcongr]
  have h1 : Tendsto (fun N : ℕ ↦ (phiRateTwo α E Δ σ)⁻¹ ^ (N + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hφ2_pos.le)
      (inv_lt_one_of_one_lt₀ hφ2_gt1)).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun N : ℕ ↦ (phiRate α E Δ σ / phiRateTwo α E Δ σ) ^ (N + 1))
      atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hφ1_pos.le hφ2_pos.le) hrat_lt).comp
      (tendsto_add_atTop_nat 1)
  have hnum : Tendsto (fun N : ℕ ↦ coeffAZero α E Δ σ * nS *
        (phiRateTwo α E Δ σ)⁻¹ ^ (N + 1) + (n0 - coeffAZero α E Δ σ * nS))
      atTop (𝓝 (n0 - coeffAZero α E Δ σ * nS)) := by
    simpa using (h1.const_mul (coeffAZero α E Δ σ * nS)).add_const _
  have hden : Tendsto (fun N : ℕ ↦ 1 - (phiRate α E Δ σ / phiRateTwo α E Δ σ) ^ (N + 1))
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h2
  simpa [Pi.div_def] using hnum.div hden one_ne_zero

/-- Ratio form of Lemma `lem:asympt F1`, part 1 when $n_0 \ne A(0) n_S$. -/
theorem tendsto_finiteF1_zero_mu_div {α E : ℝ} (hα : 0 < α) (hE : 0 < E) (Δ σ nS n0 : ℝ)
    (hne : n0 - coeffAZero α E Δ σ * nS ≠ 0) :
    Tendsto (fun N : ℕ ↦ finiteF1 α E Δ σ 0 N nS n0 / (n0 - coeffAZero α E Δ σ * nS))
      atTop (𝓝 1) := by
  simpa [div_self hne] using (tendsto_finiteF1_zero_mu hα hE Δ σ nS n0).div_const
    (n0 - coeffAZero α E Δ σ * nS)

/-- Lemma `lem:asympt F1`, part 2: whenever the numerator
$A(0) n_S + (n_0 - A(0) n_S)\varphi(\sigma)^{N+1}$ is eventually nonzero,
$F_2(N) \sim -\frac{A(0) n_S + (n_0 - A(0) n_S)\varphi(\sigma)^{N+1}}{\varphi_2^{N+1}}$ as
$N \to \infty$. -/
theorem tendsto_finiteF2_zero_mu_div {α : ℝ} (hα : 0 < α) (E Δ σ nS n0 : ℝ)
    (hne : ∀ᶠ N : ℕ in atTop,
      coeffAZero α E Δ σ * nS + (n0 - coeffAZero α E Δ σ * nS) * phiRate α E Δ σ ^ (N + 1) ≠ 0) :
    Tendsto (fun N : ℕ ↦ finiteF2 α E Δ σ 0 N nS n0 /
        (-(coeffAZero α E Δ σ * nS +
            (n0 - coeffAZero α E Δ σ * nS) * phiRate α E Δ σ ^ (N + 1)) /
          phiRateTwo α E Δ σ ^ (N + 1)))
      atTop (𝓝 1) := by
  have hφ1_pos : 0 < phiRate α E Δ σ := phiRate_pos hα E Δ σ
  have hφ2_pos : 0 < phiRateTwo α E Δ σ := hφ1_pos.trans (phiRate_lt_phiRateTwo hα E Δ σ)
  have hrat_lt : phiRate α E Δ σ / phiRateTwo α E Δ σ < 1 :=
    (div_lt_one hφ2_pos).mpr (phiRate_lt_phiRateTwo hα E Δ σ)
  have hpow : Tendsto (fun N : ℕ ↦ (phiRate α E Δ σ / phiRateTwo α E Δ σ) ^ (N + 1))
      atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hφ1_pos.le hφ2_pos.le) hrat_lt).comp
      (tendsto_add_atTop_nat 1)
  have hlim : Tendsto (fun N : ℕ ↦ (1 - (phiRate α E Δ σ / phiRateTwo α E Δ σ) ^ (N + 1))⁻¹)
      atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).inv₀ (by norm_num)
  refine hlim.congr' ?_
  filter_upwards [hne] with N hnum
  rw [finiteF2_def, coeffAMu_zero, phiMuOne_zero, phiMuTwo_zero, div_pow]
  set num : ℝ :=
    coeffAZero α E Δ σ * nS + (n0 - coeffAZero α E Δ σ * nS) * phiRate α E Δ σ ^ (N + 1)
  have hneg : -num ≠ 0 := neg_ne_zero.mpr hnum
  have hpow2 : phiRateTwo α E Δ σ ^ (N + 1) ≠ 0 := pow_ne_zero _ hφ2_pos.ne'
  have hden : phiRateTwo α E Δ σ ^ (N + 1) - phiRate α E Δ σ ^ (N + 1) ≠ 0 := by
    simpa using (phiMuTwo_pow_sub_phiMuOne_pow_pos hα E Δ σ le_rfl N).ne'
  have hden' : phiRate α E Δ σ ^ (N + 1) - phiRateTwo α E Δ σ ^ (N + 1) ≠ 0 := by
    intro h; exact hden (by linarith)
  field_simp [hnum, hneg, hpow2, hden, hden']
  ring

/-- Concrete non-critical specialization of Lemma `lem:asympt F1`, part 2 at $n_0 = G n_S$ with
$n_S > 0$. -/
theorem tendsto_finiteF2_zero_mu_div_coeffGZero {α E : ℝ} (hα : 0 < α) (hE : 0 < E)
    {Δ σ : ℝ} (hΔ : Δ ≠ critDelta α E σ) {nS : ℝ} (hnS : 0 < nS) :
    Tendsto (fun N : ℕ ↦ finiteF2 α E Δ σ 0 N nS (coeffGZero α E Δ σ * nS) /
        (-(coeffAZero α E Δ σ * nS +
            (coeffGZero α E Δ σ * nS - coeffAZero α E Δ σ * nS) * phiRate α E Δ σ ^ (N + 1)) /
          phiRateTwo α E Δ σ ^ (N + 1)))
      atTop (𝓝 1) := by
  refine tendsto_finiteF2_zero_mu_div hα E Δ σ nS (coeffGZero α E Δ σ * nS) ?_
  rcases lt_or_gt_of_ne hΔ with hlt | hgt
  · have hA : 0 < coeffAZero α E Δ σ * nS := mul_pos (coeffAZero_pos_of_lt hα hE hlt) hnS
    have hpow : Tendsto (fun N : ℕ ↦ phiRate α E Δ σ ^ (N + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (phiRate_pos hα E Δ σ).le
        ((phiRate_lt_one_iff hα hE Δ σ).mpr hlt)).comp (tendsto_add_atTop_nat 1)
    have htend : Tendsto (fun N : ℕ ↦ coeffAZero α E Δ σ * nS +
        (coeffGZero α E Δ σ * nS - coeffAZero α E Δ σ * nS) * phiRate α E Δ σ ^ (N + 1))
        atTop (𝓝 (coeffAZero α E Δ σ * nS)) := by
      simpa using tendsto_const_nhds.add (hpow.const_mul _)
    exact (htend.eventually (lt_mem_nhds hA)).mono fun _ h ↦ h.ne'
  · have hGA : 0 < (coeffGZero α E Δ σ - coeffAZero α E Δ σ) * nS :=
      mul_pos (coeffGZero_sub_coeffAZero_pos_of_gt hα hE hgt) hnS
    have hpow : Tendsto (fun N : ℕ ↦ phiRate α E Δ σ ^ (N + 1)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt ((phiRate_gt_one_iff hα hE Δ σ).mpr hgt)).comp
        (tendsto_add_atTop_nat 1)
    have htop : Tendsto (fun N : ℕ ↦ coeffAZero α E Δ σ * nS +
        (coeffGZero α E Δ σ - coeffAZero α E Δ σ) * nS * phiRate α E Δ σ ^ (N + 1))
        atTop atTop :=
      tendsto_const_nhds.add_atTop (hpow.const_mul_atTop hGA)
    exact (htop.eventually_gt_atTop 0).mono fun N h ↦ by
      have heq : coeffAZero α E Δ σ * nS +
          (coeffGZero α E Δ σ * nS - coeffAZero α E Δ σ * nS) * phiRate α E Δ σ ^ (N + 1) =
          coeffAZero α E Δ σ * nS +
          (coeffGZero α E Δ σ - coeffAZero α E Δ σ) * nS * phiRate α E Δ σ ^ (N + 1) := by ring
      rw [heq]; exact h.ne'

end CoefficientAsymptotics

/-! ### Auxiliary Root-Ratio Limits and Boundary Ratio $G_N \to G$ -/

section BoundaryAsymptotics

/-- Eventual nonvanishing of the $\mu$-shifted particular-solution denominator across all
parameter regimes (subcritical, critical, and supercritical) when $\mu(N) > 0$ and
$\mu(N) \sim e^{-b N}$ ($b > 0$). -/
theorem eventually_denomAMu_ne_zero {α E b : ℝ} (hα : 0 < α) (hE : 0 < E) (Δ σ : ℝ) (hb : 0 < b)
    {μ : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N)
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1)) :
    ∀ᶠ N : ℕ in atTop,
      μ N + Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1) ≠ 0 := by
  by_cases hΔ : Δ = critDelta α E σ
  · have hzero : Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1) = 0 := by
      by_contra hne
      exact ((denomAZero_ne_zero_iff hα hE Δ σ).mp hne) hΔ
    refine Eventually.of_forall fun N ↦ ?_
    have heq : μ N + Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1) = μ N := by linarith
    rw [heq]; exact (hμ_pos N).ne'
  · have hne0 : Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1) ≠ 0 :=
      (denomAZero_ne_zero_iff hα hE Δ σ).mpr hΔ
    have htend : Tendsto (fun N : ℕ ↦
        μ N + Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1))
        atTop (𝓝 (Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1))) := by
      simpa [add_sub_assoc] using (tendsto_mu_zero hb hμ_asymp).add_const
        (Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1))
    exact htend.eventually_ne hne0

/-- Exponential decay $(\varphi_{1,\mu(N)} / \varphi_{2,\mu(N)})^N \to 0$ for $\alpha > 0$ and
$\mu(N) > 0$. -/
theorem tendsto_phiMuOne_div_phiMuTwo_pow {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ)
    {μ : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N) :
    Tendsto (fun N : ℕ ↦ (phiMuOne α E Δ σ (μ N) / phiMuTwo α E Δ σ (μ N)) ^ N)
      atTop (𝓝 0) := by
  have h1pos : 0 < phiRate α E Δ σ := phiRate_pos hα E Δ σ
  have h2pos : 0 < phiRateTwo α E Δ σ := h1pos.trans (phiRate_lt_phiRateTwo hα E Δ σ)
  have hrat_lt : phiRate α E Δ σ / phiRateTwo α E Δ σ < 1 :=
    (div_lt_one h2pos).mpr (phiRate_lt_phiRateTwo hα E Δ σ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg h1pos.le h2pos.le) hrat_lt)
    (Eventually.of_forall fun N ↦ pow_nonneg (div_nonneg (phiMuOne_pos hα E Δ σ (hμ_pos N).le).le
      (phiMuTwo_pos hα E Δ σ (hμ_pos N).le).le) N)
    (Eventually.of_forall fun N ↦ pow_le_pow_left₀
      (div_nonneg (phiMuOne_pos hα E Δ σ (hμ_pos N).le).le
        (phiMuTwo_pos hα E Δ σ (hμ_pos N).le).le)
      (div_le_div₀ h1pos.le (phiMuOne_le_phiRate hα E Δ σ (hμ_pos N).le)
        h2pos (phiRateTwo_le_phiMuTwo hα E Δ σ (hμ_pos N).le)) N)

/-- Exponential decay $\varphi_{2,\mu(N)}^{-N} \to 0$ for $\alpha > 0, E > 0$ and $\mu(N) > 0$. -/
theorem tendsto_inv_phiMuTwo_pow {α E : ℝ} (hα : 0 < α) (hE : 0 < E) (Δ σ : ℝ)
    {μ : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N) :
    Tendsto (fun N : ℕ ↦ (phiMuTwo α E Δ σ (μ N))⁻¹ ^ N) atTop (𝓝 0) := by
  have h2gt1 : 1 < phiRateTwo α E Δ σ :=
    (Real.one_lt_exp_iff.mpr hE).trans (exp_lt_phiRateTwo hα E Δ σ)
  have h2pos : 0 < phiRateTwo α E Δ σ := zero_lt_one.trans h2gt1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr h2pos.le) (inv_lt_one_of_one_lt₀ h2gt1))
    (Eventually.of_forall fun N ↦ pow_nonneg (inv_nonneg.mpr
      (phiMuTwo_pos hα E Δ σ (hμ_pos N).le).le) N)
    (Eventually.of_forall fun N ↦ pow_le_pow_left₀
      (inv_nonneg.mpr (phiMuTwo_pos hα E Δ σ (hμ_pos N).le).le)
      (inv_anti₀ h2pos (phiRateTwo_le_phiMuTwo hα E Δ σ (hμ_pos N).le)) N)

/-- Exponential decay $(\varphi_{1,\mu(N)} / \varphi_{2,\mu(N)})^{N+1} \to 0$. -/
theorem tendsto_phiMuOne_div_phiMuTwo_pow_succ {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ)
    {μ : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N) :
    Tendsto (fun N : ℕ ↦ (phiMuOne α E Δ σ (μ N) / phiMuTwo α E Δ σ (μ N)) ^ (N + 1))
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_phiMuOne_div_phiMuTwo_pow hα E Δ σ hμ_pos)
    (Eventually.of_forall fun N ↦ pow_nonneg (div_nonneg (phiMuOne_pos hα E Δ σ (hμ_pos N).le).le
      (phiMuTwo_pos hα E Δ σ (hμ_pos N).le).le) (N + 1))
    (Eventually.of_forall fun N ↦ ?_)
  have hnn : 0 ≤ phiMuOne α E Δ σ (μ N) / phiMuTwo α E Δ σ (μ N) :=
    div_nonneg (phiMuOne_pos hα E Δ σ (hμ_pos N).le).le (phiMuTwo_pos hα E Δ σ (hμ_pos N).le).le
  have hle : phiMuOne α E Δ σ (μ N) / phiMuTwo α E Δ σ (μ N) ≤ 1 :=
    (div_le_one (phiMuTwo_pos hα E Δ σ (hμ_pos N).le)).mpr
      (phiMuOne_lt_phiMuTwo hα E Δ σ (hμ_pos N).le).le
  rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hnn N) hle

/-- Exponential decay $\varphi_{2,\mu(N)}^{-(N+1)} \to 0$ for $\alpha > 0, E > 0$. -/
theorem tendsto_inv_phiMuTwo_pow_succ {α E : ℝ} (hα : 0 < α) (hE : 0 < E) (Δ σ : ℝ)
    {μ : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N) :
    Tendsto (fun N : ℕ ↦ (phiMuTwo α E Δ σ (μ N))⁻¹ ^ (N + 1)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_inv_phiMuTwo_pow hα hE Δ σ hμ_pos)
    (Eventually.of_forall fun N ↦ pow_nonneg
      (inv_nonneg.mpr (phiMuTwo_pos hα E Δ σ (hμ_pos N).le).le) (N + 1))
    (Eventually.of_forall fun N ↦ ?_)
  have hgt1 : 1 < phiMuTwo α E Δ σ (μ N) :=
    (Real.one_lt_exp_iff.mpr hE).trans (exp_lt_phiMuTwo hα E Δ σ (hμ_pos N).le)
  have hnn : 0 ≤ (phiMuTwo α E Δ σ (μ N))⁻¹ := inv_nonneg.mpr (zero_lt_one.trans hgt1).le
  rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hnn N) (inv_lt_one_of_one_lt₀ hgt1).le

/-- Algebraic normalization of $(\varphi_2^{N+1} - \varphi_1^{N+1})^{-1}$. -/
theorem div_phiMuTwo_pow_sub_phiMuOne_pow {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {μ : ℝ}
    (hμ : 0 ≤ μ) (N : ℕ) (x : ℝ) :
    x / (phiMuTwo α E Δ σ μ ^ (N + 1) - phiMuOne α E Δ σ μ ^ (N + 1)) =
      (x * (phiMuTwo α E Δ σ μ)⁻¹ ^ (N + 1)) /
        (1 - (phiMuOne α E Δ σ μ / phiMuTwo α E Δ σ μ) ^ (N + 1)) := by
  rw [inv_pow, div_pow]
  have hpow2 : phiMuTwo α E Δ σ μ ^ (N + 1) ≠ 0 := pow_ne_zero _ (phiMuTwo_pos hα E Δ σ hμ).ne'
  have hden : phiMuTwo α E Δ σ μ ^ (N + 1) - phiMuOne α E Δ σ μ ^ (N + 1) ≠ 0 :=
    (phiMuTwo_pow_sub_phiMuOne_pow_pos hα E Δ σ hμ N).ne'
  field_simp [hpow2, hden]

/-- Asymptotic normalization $1 - (\varphi_{1,\mu(N)} / \varphi_{2,\mu(N)})^{N+1} \to 1$. -/
theorem tendsto_one_sub_phiMuOne_div_phiMuTwo_pow_succ {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ)
    {μ : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N) :
    Tendsto (fun N : ℕ ↦ 1 - (phiMuOne α E Δ σ (μ N) / phiMuTwo α E Δ σ (μ N)) ^ (N + 1))
      atTop (𝓝 1) := by
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_phiMuOne_div_phiMuTwo_pow_succ hα E Δ σ hμ_pos)

/-- Decay $(\varphi_{1,\mu(N)} - \varphi_{2,\mu(N)}) / (\varphi_{2,\mu(N)}^{N+1} -
\varphi_{1,\mu(N)}^{N+1}) \to 0$. -/
theorem tendsto_phiMuOne_sub_phiMuTwo_div_pow {α E b : ℝ} (hα : 0 < α) (hE : 0 < E)
    (Δ σ : ℝ) (hb : 0 < b) {μ : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N)
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ ↦
      (phiMuOne α E Δ σ (μ N) - phiMuTwo α E Δ σ (μ N)) /
        (phiMuTwo α E Δ σ (μ N) ^ (N + 1) - phiMuOne α E Δ σ (μ N) ^ (N + 1)))
      atTop (𝓝 0) := by
  have hcongr : (fun N : ℕ ↦
      (phiMuOne α E Δ σ (μ N) - phiMuTwo α E Δ σ (μ N)) /
        (phiMuTwo α E Δ σ (μ N) ^ (N + 1) - phiMuOne α E Δ σ (μ N) ^ (N + 1))) =
      fun N : ℕ ↦
        ((phiMuOne α E Δ σ (μ N) - phiMuTwo α E Δ σ (μ N)) *
          (phiMuTwo α E Δ σ (μ N))⁻¹ ^ (N + 1)) /
        (1 - (phiMuOne α E Δ σ (μ N) / phiMuTwo α E Δ σ (μ N)) ^ (N + 1)) :=
    funext fun N ↦ div_phiMuTwo_pow_sub_phiMuOne_pow hα E Δ σ (hμ_pos N).le N _
  rw [hcongr]
  have hφ1 := (tendsto_phiMuOne_zero α E Δ σ).comp (tendsto_mu_zero hb hμ_asymp)
  have hφ2 := (tendsto_phiMuTwo_zero α E Δ σ).comp (tendsto_mu_zero hb hμ_asymp)
  have hnum := (hφ1.sub hφ2).mul (tendsto_inv_phiMuTwo_pow_succ hα hE Δ σ hμ_pos)
  simpa [Pi.div_def] using
    hnum.div (tendsto_one_sub_phiMuOne_div_phiMuTwo_pow_succ hα E Δ σ hμ_pos) one_ne_zero

/-- Convergence of the auxiliary root ratio $\Psi_N \to \varphi(\sigma)$ across all regimes. -/
theorem tendsto_finitePsiN {α b : ℝ} (hα : 0 < α) (E Δ σ : ℝ) (hb : 0 < b)
    {μ : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N)
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ ↦ finitePsiN α E Δ σ (μ N) N) atTop (𝓝 (phiRate α E Δ σ)) := by
  have hφ1 := (tendsto_phiMuOne_zero α E Δ σ).comp (tendsto_mu_zero hb hμ_asymp)
  have hφ2 := (tendsto_phiMuTwo_zero α E Δ σ).comp (tendsto_mu_zero hb hμ_asymp)
  have hrat := tendsto_phiMuOne_div_phiMuTwo_pow_succ hα E Δ σ hμ_pos
  have hdiff_eq : (fun N : ℕ ↦ phiMuOne α E Δ σ (μ N) - finitePsiN α E Δ σ (μ N) N) =
      fun N : ℕ ↦
        (phiMuOne α E Δ σ (μ N) / phiMuTwo α E Δ σ (μ N)) ^ (N + 1) *
          (phiMuTwo α E Δ σ (μ N) - phiMuOne α E Δ σ (μ N)) /
        (1 - (phiMuOne α E Δ σ (μ N) / phiMuTwo α E Δ σ (μ N)) ^ (N + 1)) := by
    ext N
    rw [phiMuOne_sub_finitePsiN hα E Δ σ (hμ_pos N).le N,
      div_phiMuTwo_pow_sub_phiMuOne_pow hα E Δ σ (hμ_pos N).le N]
    rw [div_pow, inv_pow]; ring
  have hdiff_zero :
      Tendsto (fun N : ℕ ↦ phiMuOne α E Δ σ (μ N) - finitePsiN α E Δ σ (μ N) N) atTop (𝓝 0) := by
    rw [hdiff_eq]
    simpa [Pi.div_def] using (hrat.mul (hφ2.sub hφ1)).div
      (tendsto_one_sub_phiMuOne_div_phiMuTwo_pow_succ hα E Δ σ hμ_pos) one_ne_zero
  have hcongr : (fun N : ℕ ↦ finitePsiN α E Δ σ (μ N) N) =
      fun N : ℕ ↦ phiMuOne α E Δ σ (μ N) -
        (phiMuOne α E Δ σ (μ N) - finitePsiN α E Δ σ (μ N) N) := by
    ext N; ring
  rw [hcongr]
  simpa using hφ1.sub hdiff_zero

/-- Convergence $A_{\mu(N)} \to A(0)$ in the non-critical regime $\Delta \ne \Delta_c(\sigma)$. -/
theorem tendsto_coeffAMu {α E Δ σ b : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : Δ ≠ critDelta α E σ) (hb : 0 < b) {μ : ℕ → ℝ}
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ ↦ coeffAMu α E Δ σ (μ N)) atTop (𝓝 (coeffAZero α E Δ σ)) := by
  have hne : Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1) ≠ 0 :=
    (denomAZero_ne_zero_iff hα hE Δ σ).mpr hΔ
  have hden : Tendsto (fun N : ℕ ↦
      μ N + Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1))
      atTop (𝓝 (Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1))) := by
    simpa [add_sub_assoc] using (tendsto_mu_zero hb hμ_asymp).add_const
      (Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1))
  simpa [coeffAMu_def, coeffAZero_def] using hden.inv₀ hne

/-- Convergence of the finite-$N$ boundary ratio $G_N \to G$ (`coeffGZero`) for
$\Delta \ne \Delta_c(\sigma)$ (line 1816 of `main.tex`). -/
theorem tendsto_finiteGN {α E Δ σ b : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : Δ ≠ critDelta α E σ) (hb : 0 < b) {μ : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N)
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ ↦ finiteGN α E Δ σ (μ N) N) atTop (𝓝 (coeffGZero α E Δ σ)) := by
  have hμ0 := tendsto_mu_zero hb hμ_asymp
  have hΨ := tendsto_finitePsiN hα E Δ σ hb hμ_pos hμ_asymp
  have hA := tendsto_coeffAMu hα hE hΔ hb hμ_asymp
  have hsmall := tendsto_phiMuOne_sub_phiMuTwo_div_pow hα hE Δ σ hb hμ_pos hμ_asymp
  have hnum : Tendsto (fun N : ℕ ↦
      1 + α * coeffAMu α E Δ σ (μ N) + α * coeffAMu α E Δ σ (μ N) *
        ((phiMuOne α E Δ σ (μ N) - phiMuTwo α E Δ σ (μ N)) /
            (phiMuTwo α E Δ σ (μ N) ^ (N + 1) - phiMuOne α E Δ σ (μ N) ^ (N + 1)) -
          finitePsiN α E Δ σ (μ N) N))
      atTop (𝓝 (1 + α * coeffAZero α E Δ σ * (1 - phiRate α E Δ σ))) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).add (hA.const_mul α)).add
      ((hA.const_mul α).mul (hsmall.sub hΨ))
    have hlim : 1 + α * coeffAZero α E Δ σ + α * coeffAZero α E Δ σ * (0 - phiRate α E Δ σ) =
        1 + α * coeffAZero α E Δ σ * (1 - phiRate α E Δ σ) := by ring
    rwa [hlim] at h1
  have hden : Tendsto (fun N : ℕ ↦
      Real.exp σ + α * Real.exp Δ + μ N - α * finitePsiN α E Δ σ (μ N) N)
      atTop (𝓝 (Real.exp σ + α * Real.exp Δ - α * phiRate α E Δ σ)) := by
    simpa using ((tendsto_const_nhds (x := Real.exp σ + α * Real.exp Δ)).add hμ0).sub
      (hΨ.const_mul α)
  simpa [Pi.div_def, finiteGN_def, coeffGZero_def] using
    hnum.div hden (denomBZero_pos hα E Δ σ).ne'

/-- Exact ODE Laplace ratio convergence $\hat{n}_0(0) / \hat{n}_S(0) \to G$ for
$\Delta \ne \Delta_c(\sigma)$. -/
theorem tendsto_laplaceZeroC_zero_div_laplaceZeroS {α E Δ σ b : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : Δ ≠ critDelta α E σ) (hb : 0 < b) {μ : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N)
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ ↦
      laplaceZeroC N α E Δ σ (μ N) ⟨0, Nat.succ_pos N⟩ / laplaceZeroS N α E Δ σ (μ N))
      atTop (𝓝 (coeffGZero α E Δ σ)) := by
  refine (tendsto_finiteGN hα hE hΔ hb hμ_pos hμ_asymp).congr' ?_
  filter_upwards [eventually_denomAMu_ne_zero hα hE Δ σ hb hμ_pos hμ_asymp] with N hA
  rw [laplaceZeroC_zero_eq_finiteGN_mul N hα E Δ σ (hμ_pos N) hA,
    mul_div_cancel_right₀ _ (laplaceZeroS_pos N hα E Δ σ (hμ_pos N)).ne']

end BoundaryAsymptotics

end Papers.arxiv_2508_19983
