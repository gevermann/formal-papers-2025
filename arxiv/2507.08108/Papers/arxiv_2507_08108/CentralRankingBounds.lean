module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeganeh Alimohammadi, Kiana Asgari,
   "Mallows Model with Learned Distance Metrics: Sampling and Maximum Likelihood Estimation",
   arXiv:2507.08108, https://arxiv.org/abs/2507.08108. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Title: Mallows Model with Learned Distance Metrics: Sampling and Maximum Likelihood Estimation
Authors: Yeganeh Alimohammadi, Kiana Asgari
Source: arXiv:2507.08108 (v1), https://arxiv.org/abs/2507.08108
Copyright: Copyright © 2025 Yeganeh Alimohammadi, Kiana Asgari
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode)
Disclaimer of warranties: Provided as-is without warranties (see CC BY 4.0 Section 5).
Adaptation notice: This Lean 4 module is an AI-generated formalization adapted from the source.
Non-endorsement notice: Neither the authors nor the licensor endorse this adaptation.
-/

public import «Papers».arxiv_2507_08108.CentralRanking

import Mathlib.Probability.Moments.SubGaussian

/-!
# Finite-Sample Hoeffding Bounds and Sharpness Counterexamples (`arXiv:2507.08108v1`)

This module formalizes the finite-sample Hoeffding error bound for central ranking estimation and
compiling counterexamples documenting the statement boundaries of `arXiv:2507.08108v1` under
standard Lean axioms:

1. **Population optimality gap and finite-sample Hoeffding concentration**: `centralRankingGap`,
   its explicit $\beta_0$-dependent positive lower bound (`centralRankingGap_ge_explicit`,
   `centralRankingGap_pos`), and sub-Gaussian Hoeffding concentration
   (`measureReal_centralRanking_ne_le_exp`):
   $\mathbb{P}(\hat{\sigma}_m \ne \sigma_0) \le
   n! \cdot \exp(-m \delta^2 / (2 n^{2\tilde{\alpha} + 2}))$.
2. **Sharpness counterexamples**: `counterexample_lemma21_alpha0_lt_one` and
   `counterexample_lemma21_tildeAlpha_lt_one` on `Fin 6`, and
   `counterexample_thm24_beta_independent_bound` on `Fin 2` at sample size $m = 433$.

## Main declarations

* `Papers.arxiv_2507_08108.centralRankingGap`,
  `Papers.arxiv_2507_08108.centralRankingGap_le_sub_of_ne`,
  `Papers.arxiv_2507_08108.centralRankingGap_ge_explicit`,
  `Papers.arxiv_2507_08108.centralRankingGap_pos`,
  `Papers.arxiv_2507_08108.centralRankingGap_nonneg`,
  `Papers.arxiv_2507_08108.measureReal_centralRanking_ne_le_exp`.
* `Papers.arxiv_2507_08108.counterexample_lemma21_alpha0_lt_one`,
  `Papers.arxiv_2507_08108.counterexample_lemma21_tildeAlpha_lt_one`,
  `Papers.arxiv_2507_08108.counterexample_thm24_beta_independent_bound`.

## Source correspondence

Corresponds to `arXiv:2507.08108v1`:

* `text/mle.tex` (`\label{thm:main_mle}`(1), lines 136–141; Remark 2.5, lines 177–183) &
  `text/appendix.tex` (lines 353–399): population gap $\delta$ and finite-sample Hoeffding bound
  $\mathbb{P}(\hat{\sigma}_m \ne \sigma_0) \le n! \exp(-m \delta^2 / (2 n^{2\tilde{\alpha}+2}))$.
-/

@[expose] public section

namespace Papers.arxiv_2507_08108

open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology
open Filter Finset MeasureTheory ProbabilityTheory

/-! ### 1. Population Optimality Gap and Finite-Sample Hoeffding Bound -/

/-- Population optimality gap
$\delta = \min_{\sigma \ne 1} (\mathbb{E}_{\alpha_0, \beta_0, 1}[d_{\tilde{\alpha}}(\Pi, \sigma)] -
\mathbb{E}_{\alpha_0, \beta_0, 1}[d_{\tilde{\alpha}}(\Pi, 1)])$
of expected $L_{\tilde{\alpha}}$ distance (equal to `0` when `n < 2`). -/
noncomputable def centralRankingGap (n : ℕ) (α₀ β₀ α' : ℝ) : ℝ :=
  if h : (Finset.univ.erase (1 : Equiv.Perm (Fin n))).Nonempty then
    (Finset.univ.erase (1 : Equiv.Perm (Fin n))).inf' h
      (fun σ ↦ expectedMallowsDist n α₀ β₀ α' 1 σ - expectedMallowsDist n α₀ β₀ α' 1 1)
  else 0

/-- Definitional unfolding of `centralRankingGap`. -/
theorem centralRankingGap_def (n : ℕ) (α₀ β₀ α' : ℝ) :
    centralRankingGap n α₀ β₀ α' =
      if h : (Finset.univ.erase (1 : Equiv.Perm (Fin n))).Nonempty then
        (Finset.univ.erase (1 : Equiv.Perm (Fin n))).inf' h
          (fun σ ↦ expectedMallowsDist n α₀ β₀ α' 1 σ - expectedMallowsDist n α₀ β₀ α' 1 1)
      else 0 :=
  rfl

/-- For any $\sigma \ne \sigma_0$, `centralRankingGap n α₀ β₀ α'` lower-bounds the expected
$L_{\tilde{\alpha}}$ optimality gap between $\sigma$ and $\sigma_0$. -/
theorem centralRankingGap_le_sub_of_ne {n : ℕ} (α₀ β₀ α' : ℝ)
    (σ₀ : Equiv.Perm (Fin n)) {σ : Equiv.Perm (Fin n)} (hne : σ ≠ σ₀) :
    centralRankingGap n α₀ β₀ α' ≤
      expectedMallowsDist n α₀ β₀ α' σ₀ σ - expectedMallowsDist n α₀ β₀ α' σ₀ σ₀ := by
  have hmem : σ * σ₀⁻¹ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)) :=
    Finset.mem_erase.mpr ⟨mt mul_inv_eq_one.mp hne, Finset.mem_univ _⟩
  have hne_set : (Finset.univ.erase (1 : Equiv.Perm (Fin n))).Nonempty := ⟨σ * σ₀⁻¹, hmem⟩
  rw [centralRankingGap_def]; simp only [hne_set, ↓reduceDIte]
  rw [expectedMallowsDist_eq_one n α₀ β₀ α' σ₀ σ,
    expectedMallowsDist_eq_one n α₀ β₀ α' σ₀ σ₀, mul_inv_cancel]
  exact Finset.inf'_le _ hmem

/-- Explicit $\beta_0$-dependent lower bound on `centralRankingGap` for $n \ge 2$,
$\alpha_0 \ge 1$, $\beta_0 > 0$, and $\tilde{\alpha} \ge 1$. -/
theorem centralRankingGap_ge_explicit {n : ℕ} (hn : 2 ≤ n) {α₀ β₀ α' : ℝ}
    (hα₀ : 1 ≤ α₀) (hβ₀ : 0 < β₀) (hα' : 1 ≤ α') :
    2 * (1 - Real.exp (-2 * β₀)) * Real.exp (-β₀ * (n : ℝ) ^ (α₀ + 1)) / (Nat.factorial n : ℝ) ≤
      centralRankingGap n α₀ β₀ α' := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hswap_ne : Equiv.swap i₀ i₁ ≠ (1 : Equiv.Perm (Fin n)) := fun h ↦ by
    have happ := congrArg (· i₀) h
    simp [i₀, i₁, Fin.ext_iff] at happ
  have hne_set : (Finset.univ.erase (1 : Equiv.Perm (Fin n))).Nonempty :=
    ⟨Equiv.swap i₀ i₁, Finset.mem_erase.mpr ⟨hswap_ne, Finset.mem_univ _⟩⟩
  rw [centralRankingGap_def]; simp only [hne_set, ↓reduceDIte]
  exact (Finset.le_inf'_iff hne_set _).mpr fun σ hσ ↦
    expectedMallowsDist_one_sub_ge hα₀ hβ₀ hα' (Finset.ne_of_mem_erase hσ)

/-- Strict positivity of `centralRankingGap n α₀ β₀ α'` when $n \ge 2$, $\alpha_0 \ge 1$,
$\beta_0 > 0$, and $\tilde{\alpha} \ge 1$. -/
theorem centralRankingGap_pos {n : ℕ} (hn : 2 ≤ n) {α₀ β₀ α' : ℝ}
    (hα₀ : 1 ≤ α₀) (hβ₀ : 0 < β₀) (hα' : 1 ≤ α') :
    0 < centralRankingGap n α₀ β₀ α' := by
  have hge := centralRankingGap_ge_explicit hn hα₀ hβ₀ hα'
  have hexp : Real.exp (-2 * β₀) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hpos : 0 < 2 * (1 - Real.exp (-2 * β₀)) * Real.exp (-β₀ * (n : ℝ) ^ (α₀ + 1)) /
      (Nat.factorial n : ℝ) :=
    div_pos (mul_pos (by linarith) (Real.exp_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos n))
  linarith

/-- Nonnegativity of `centralRankingGap n α₀ β₀ α'` for all $n \in \mathbb{N}$ when
$\alpha_0 \ge 1$, $\beta_0 > 0$, and $\tilde{\alpha} \ge 1$. -/
theorem centralRankingGap_nonneg (n : ℕ) {α₀ β₀ α' : ℝ}
    (hα₀ : 1 ≤ α₀) (hβ₀ : 0 < β₀) (hα' : 1 ≤ α') :
    0 ≤ centralRankingGap n α₀ β₀ α' := by
  by_cases hn : 2 ≤ n
  · exact (centralRankingGap_pos hn hα₀ hβ₀ hα').le
  · have hsub : Subsingleton (Equiv.Perm (Fin n)) :=
      ⟨fun σ₁ σ₂ ↦ by ext x; have := (σ₁ x).isLt; have := (σ₂ x).isLt; omega⟩
    have hemp : ¬(Finset.univ.erase (1 : Equiv.Perm (Fin n))).Nonempty := by
      rintro ⟨σ, hσ⟩; exact (Finset.ne_of_mem_erase hσ) (Subsingleton.elim σ 1)
    rw [centralRankingGap_def]; simp only [hemp, ↓reduceDIte]; exact le_rfl

/-- Finite-sample Hoeffding concentration bound for any empirical $L_{\tilde{\alpha}}$ central
ranking minimizer under mutually independent rankings from `mallowsMeasure n α₀ β₀ σ₀`:
$$\mathbb{P}(\hat{\sigma}_m \ne \sigma_0) \le
  n! \cdot \exp\!\left(-\frac{m \delta^2}{2 n^{2\tilde{\alpha} + 2}}\right),$$
where $\delta = \mathrm{centralRankingGap}\, n\, \alpha_0\, \beta_0\, \tilde{\alpha}$. -/
theorem measureReal_centralRanking_ne_le_exp {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {α₀ β₀ α' : ℝ} (hα₀ : 1 ≤ α₀) (hβ₀ : 0 < β₀) (hα' : 1 ≤ α')
    (σ₀ : Equiv.Perm (Fin n)) {obs : ℕ → Ω → Equiv.Perm (Fin n)}
    (h_indep : iIndepFun obs P)
    (h_ident : ∀ l, IdentDistrib (obs l) id P (mallowsMeasure n α₀ β₀ σ₀))
    {σ_hat : ℕ → Ω → Equiv.Perm (Fin n)}
    (hmin : ∀ m ω, IsMinOn (fun τ ↦ ∑ l ∈ Finset.range m, mallowsDist α' (obs l ω) τ)
      Set.univ (σ_hat m ω))
    (m : ℕ) :
    P.real {ω | σ_hat m ω ≠ σ₀} ≤
      (Nat.factorial n : ℝ) *
        Real.exp (-(m : ℝ) * (centralRankingGap n α₀ β₀ α') ^ 2 /
          (2 * (n : ℝ) ^ (2 * α' + 2))) := by
  by_cases hn : n < 2
  · have hsub : Subsingleton (Equiv.Perm (Fin n)) :=
      ⟨fun σ₁ σ₂ ↦ by ext x; have := (σ₁ x).isLt; have := (σ₂ x).isLt; omega⟩
    have hemp : {ω : Ω | σ_hat m ω ≠ σ₀} = ∅ := by
      ext ω; simp [Subsingleton.elim (σ_hat m ω) σ₀]
    rw [hemp, measureReal_empty]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _)
  push Not at hn
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [Nat.cast_zero, neg_zero, zero_mul, zero_div, Real.exp_zero, mul_one]
    have h1 : P.real {ω | σ_hat 0 ω ≠ σ₀} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _) (measure_ne_top P _)).trans_eq
        (by rw [measureReal_def, measure_univ, ENNReal.toReal_one])
    exact h1.trans (by exact_mod_cast Nat.factorial_pos n)
  let δ : ℝ := centralRankingGap n α₀ β₀ α'
  have hδ_pos : 0 < δ := centralRankingGap_pos hn hα₀ hβ₀ hα'
  let L : ℝ := (n : ℝ) ^ (α' + 1)
  have hL_pos : 0 < L := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) (α' + 1)
  let c : ℝ≥0 := (‖L - (-L)‖₊ / 2) ^ 2
  have hc_val : (c : ℝ) = (n : ℝ) ^ (2 * α' + 2) := by
    have hnorm : (‖L - (-L)‖₊ : ℝ) = 2 * L := by
      rw [coe_nnNorm, sub_neg_eq_add, ← two_mul, Real.norm_eq_abs, abs_of_pos (by linarith)]
    calc (c : ℝ) = ((‖L - (-L)‖₊ : ℝ) / 2) ^ 2 := by norm_cast
      _ = L ^ (2 : ℕ) := by rw [hnorm]; ring
      _ = (n : ℝ) ^ ((α' + 1) * 2) := by
          rw [← Real.rpow_natCast L 2, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
      _ = (n : ℝ) ^ (2 * α' + 2) := by congr 1; ring
  have hτ_bound : ∀ τ ∈ Finset.univ.erase σ₀,
      P.real {ω | ∑ l ∈ Finset.range m, mallowsDist α' (obs l ω) τ ≤
        ∑ l ∈ Finset.range m, mallowsDist α' (obs l ω) σ₀} ≤
      Real.exp (-(m : ℝ) * δ ^ 2 / (2 * (n : ℝ) ^ (2 * α' + 2))) := by
    intro τ hτ
    have hne : τ ≠ σ₀ := Finset.ne_of_mem_erase hτ
    let g : Equiv.Perm (Fin n) → ℝ := fun π ↦ mallowsDist α' π σ₀ - mallowsDist α' π τ
    have hg_meas : Measurable g := Measurable.of_discrete
    let Y : ℕ → Ω → ℝ := fun l ω ↦ g (obs l ω)
    let μY : ℕ → ℝ := fun l ↦ P[Y l]
    let X : ℕ → Ω → ℝ := fun l ω ↦ Y l ω - μY l
    have hg_Icc : ∀ π : Equiv.Perm (Fin n), g π ∈ Set.Icc (-L) L := fun π ↦
      ⟨by linarith [mallowsDist_nonneg α' π σ₀,
          mallowsDist_le_rpow_add_one (by linarith : 0 ≤ α') π τ],
       by linarith [mallowsDist_le_rpow_add_one (by linarith : 0 ≤ α') π σ₀,
          mallowsDist_nonneg α' π τ]⟩
    have hY_ident : ∀ l, IdentDistrib (Y l) g P (mallowsMeasure n α₀ β₀ σ₀) :=
      fun l ↦ (h_ident l).comp hg_meas
    have hY_mean : ∀ l, μY l =
        expectedMallowsDist n α₀ β₀ α' σ₀ σ₀ - expectedMallowsDist n α₀ β₀ α' σ₀ τ := fun l ↦ by
      dsimp only [μY]
      rw [(hY_ident l).integral_eq,
        integral_sub (integrable_mallowsMeasure α₀ β₀ σ₀ _) (integrable_mallowsMeasure α₀ β₀ σ₀ _),
        ← expectedMallowsDist_def, ← expectedMallowsDist_def]
    have hX_subG : ∀ l < m, HasSubgaussianMGF (X l) c P := fun l _ ↦
      ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc
        (hg_meas.comp_aemeasurable (h_ident l).aemeasurable_fst)
        (Filter.Eventually.of_forall fun ω ↦ hg_Icc (obs l ω))
    have hX_indep : iIndepFun X P :=
      h_indep.comp (fun l π ↦ g π - μY l) (fun _ ↦ Measurable.of_discrete)
    have hsub_ev : {ω | ∑ l ∈ Finset.range m, mallowsDist α' (obs l ω) τ ≤
        ∑ l ∈ Finset.range m, mallowsDist α' (obs l ω) σ₀} ⊆
        {ω | (m : ℝ) * δ ≤ ∑ l ∈ Finset.range m, X l ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hsum_X : ∑ l ∈ Finset.range m, X l ω =
          (∑ l ∈ Finset.range m, mallowsDist α' (obs l ω) σ₀ -
            ∑ l ∈ Finset.range m, mallowsDist α' (obs l ω) τ) +
          (m : ℝ) * (expectedMallowsDist n α₀ β₀ α' σ₀ τ -
            expectedMallowsDist n α₀ β₀ α' σ₀ σ₀) := by
        simp only [X, Y, g, hY_mean, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]; ring
      rw [hsum_X]
      nlinarith [centralRankingGap_le_sub_of_ne α₀ β₀ α' σ₀ hne, Nat.cast_nonneg (α := ℝ) m]
    have hhoeff := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hX_indep hX_subG
      (ε := (m : ℝ) * δ) (by positivity)
    refine (measureReal_mono hsub_ev (measure_ne_top P _)).trans (hhoeff.trans_eq ?_)
    congr 1; rw [hc_val]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
    field_simp [hm_ne, hL_pos.ne']
  have hbad_sub : {ω | σ_hat m ω ≠ σ₀} ⊆
      ⋃ τ ∈ Finset.univ.erase σ₀,
        {ω | ∑ l ∈ Finset.range m, mallowsDist α' (obs l ω) τ ≤
          ∑ l ∈ Finset.range m, mallowsDist α' (obs l ω) σ₀} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop] at hω ⊢
    exact ⟨σ_hat m ω, Finset.mem_erase.mpr ⟨hω, Finset.mem_univ _⟩,
      hmin m ω (Set.mem_univ σ₀)⟩
  calc
    P.real {ω | σ_hat m ω ≠ σ₀}
      ≤ ∑ τ ∈ Finset.univ.erase σ₀,
          P.real {ω | ∑ l ∈ Finset.range m, mallowsDist α' (obs l ω) τ ≤
            ∑ l ∈ Finset.range m, mallowsDist α' (obs l ω) σ₀} :=
        (measureReal_mono hbad_sub (measure_ne_top P _)).trans
          (measureReal_biUnion_finset_le (Finset.univ.erase σ₀) _)
    _ ≤ ∑ _τ ∈ Finset.univ.erase σ₀,
          Real.exp (-(m : ℝ) * δ ^ 2 / (2 * (n : ℝ) ^ (2 * α' + 2))) :=
        Finset.sum_le_sum hτ_bound
    _ = ((Finset.univ.erase σ₀).card : ℝ) *
          Real.exp (-(m : ℝ) * δ ^ 2 / (2 * (n : ℝ) ^ (2 * α' + 2))) := by simp
    _ ≤ (Nat.factorial n : ℝ) *
          Real.exp (-(m : ℝ) * δ ^ 2 / (2 * (n : ℝ) ^ (2 * α' + 2))) := by
        gcongr
        have hcard : (Finset.univ.erase σ₀).card ≤ Fintype.card (Equiv.Perm (Fin n)) :=
          Finset.card_le_univ _
        rw [Fintype.card_perm, Fintype.card_fin] at hcard
        exact_mod_cast hcard

/-! ### 2. Boundary Sharpness Counterexamples -/

private def swapZeroOneFin6 : Equiv.Perm (Fin 6) :=
  Equiv.swap (0 : Fin 6) (1 : Fin 6)

private noncomputable def coordDiffZeroOne (η : ℝ) (x : Fin 6) : ℝ :=
  mallowsCoordDist η x 1 - mallowsCoordDist η x 0

private lemma mallowsDist_swapZeroOneFin6_sub (η : ℝ) (π : Equiv.Perm (Fin 6)) :
    mallowsDist η π swapZeroOneFin6 - mallowsDist η π 1 =
      coordDiffZeroOne η (π 0) - coordDiffZeroOne η (π 1) := by
  have h := mallowsDist_swap_right_sub η π 1 (by decide : (0 : Fin 6) ≠ 1)
  rw [one_mul] at h; rw [swapZeroOneFin6, h]
  simp only [Equiv.Perm.one_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
    coordDiffZeroOne, mallowsCoordDist_def, coordAbsDiff_def, mallowsPowerDiff_def]; ring

private lemma sum_perm_fin6_pair (K : Fin 6 → Fin 6 → ℝ) :
    ∑ π : Equiv.Perm (Fin 6), K (π 0) (π 1) =
      24 * ∑ p ∈ (Finset.univ : Finset (Fin 6)).offDiag, K p.1 p.2 := by
  have hpair_eq : ∀ p ∈ (Finset.univ : Finset (Fin 6)).offDiag,
      ∑ π : Equiv.Perm (Fin 6), K (π 0) (π 1) =
        ∑ π : Equiv.Perm (Fin 6), K (π p.1) (π p.2) := by
    intro p hp
    have hp_ne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    have h01 : (0 : Fin 6) ≠ (1 : Fin 6) := by decide
    let σ : Equiv.Perm (Fin 6) :=
      Equiv.swap (Equiv.swap (0 : Fin 6) p.1 1) p.2 * Equiv.swap 0 p.1
    have hne : p.1 ≠ Equiv.swap (0 : Fin 6) p.1 1 := fun h ↦
      h01 ((Equiv.swap 0 p.1).injective ((Equiv.swap_apply_left 0 p.1).trans h))
    have h0 : σ 0 = p.1 := by
      simp [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne hp_ne]
    have h1 : σ 1 = p.2 := by simp [σ, Equiv.Perm.mul_apply]
    refine (Equiv.sum_comp (Equiv.mulRight σ) fun π ↦ K (π 0) (π 1)).symm.trans ?_
    exact Finset.sum_congr rfl fun π _ ↦ by simp [Equiv.Perm.mul_apply, h0, h1]
  have h30 : (30 : ℝ) * ∑ π : Equiv.Perm (Fin 6), K (π 0) (π 1) =
      ∑ p ∈ (Finset.univ : Finset (Fin 6)).offDiag,
        ∑ π : Equiv.Perm (Fin 6), K (π p.1) (π p.2) := by
    have hcard : ((Finset.univ : Finset (Fin 6)).offDiag.card : ℝ) = 30 := by
      exact_mod_cast (by decide : (Finset.univ : Finset (Fin 6)).offDiag.card = 30)
    rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl hpair_eq
  rw [Finset.sum_comm] at h30
  have hoff : ∀ π : Equiv.Perm (Fin 6),
      ∑ p ∈ (Finset.univ : Finset (Fin 6)).offDiag, K (π p.1) (π p.2) =
        ∑ q ∈ (Finset.univ : Finset (Fin 6)).offDiag, K q.1 q.2 := fun π ↦
    Finset.sum_nbij' (fun p ↦ (π p.1, π p.2)) (fun q ↦ (π⁻¹ q.1, π⁻¹ q.2))
      (fun p hp ↦ by
        simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hp ⊢
        exact π.injective.ne hp)
      (fun q hq ↦ by
        simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hq ⊢
        exact π.symm.injective.ne hq)
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ rfl)
  have h720 : ∑ π : Equiv.Perm (Fin 6),
      ∑ p ∈ (Finset.univ : Finset (Fin 6)).offDiag, K (π p.1) (π p.2) =
      720 * ∑ q ∈ (Finset.univ : Finset (Fin 6)).offDiag, K q.1 q.2 := by
    rw [Finset.sum_congr rfl fun π _ ↦ hoff π, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]; norm_num [Nat.factorial]
  linarith

private lemma swapZeroOneFin6_diff_at_zero (α₀ α' : ℝ) :
    ∫ π, mallowsDist α' π swapZeroOneFin6 ∂mallowsMeasure 6 α₀ 0 1 -
      ∫ π, mallowsDist α' π 1 ∂mallowsMeasure 6 α₀ 0 1 = 0 := by
  rw [integral_mallowsMeasure, integral_mallowsMeasure]
  have hw0 : ∀ π : Equiv.Perm (Fin 6), mallowsWeight α₀ 0 π 1 = 1 := fun _ ↦ by
    simp [mallowsWeight_def]
  simp only [hw0]
  have hcomp := (Equiv.sum_comp (Equiv.mulRight swapZeroOneFin6) fun π ↦
    1 / mallowsPartition 6 α₀ 0 1 * mallowsDist α' π swapZeroOneFin6).symm
  have hswap : ∀ π : Equiv.Perm (Fin 6),
      mallowsDist α' (π * swapZeroOneFin6) swapZeroOneFin6 = mallowsDist α' π 1 := fun π ↦ by
    rw [← mallowsDist_mul_right α' (π * swapZeroOneFin6) swapZeroOneFin6 swapZeroOneFin6,
      mul_assoc]; simp [swapZeroOneFin6]
  rw [hcomp]
  have heq : ∑ π : Equiv.Perm (Fin 6),
      1 / mallowsPartition 6 α₀ 0 1 *
        mallowsDist α' ((Equiv.mulRight swapZeroOneFin6) π) swapZeroOneFin6 =
      ∑ π : Equiv.Perm (Fin 6), 1 / mallowsPartition 6 α₀ 0 1 * mallowsDist α' π 1 :=
    Finset.sum_congr rfl fun _ _ ↦ by simp only [Equiv.coe_mulRight, hswap]
  rw [heq, sub_self]

private lemma deriv_swapZeroOneFin6_at_zero (α₀ α' : ℝ) :
    HasDerivAt
      (fun β ↦ ∫ π, mallowsDist α' π swapZeroOneFin6 ∂mallowsMeasure 6 α₀ β 1 -
        ∫ π, mallowsDist α' π 1 ∂mallowsMeasure 6 α₀ β 1)
      ((1 / 30 : ℝ) *
        (6 * ∑ x : Fin 6, coordDiffZeroOne α₀ x * coordDiffZeroOne α' x -
          (∑ x : Fin 6, coordDiffZeroOne α₀ x) * (∑ x : Fin 6, coordDiffZeroOne α' x)))
      0 := by
  let Δ : Equiv.Perm (Fin 6) → ℝ := fun π ↦
    mallowsDist α' π swapZeroOneFin6 - mallowsDist α' π 1
  let N : ℝ → ℝ := fun β ↦ ∑ π : Equiv.Perm (Fin 6), mallowsWeight α₀ β π 1 * Δ π
  have hfun : (fun β ↦ ∫ π, mallowsDist α' π swapZeroOneFin6 ∂mallowsMeasure 6 α₀ β 1 -
      ∫ π, mallowsDist α' π 1 ∂mallowsMeasure 6 α₀ β 1) =
      fun β ↦ N β / mallowsPartition 6 α₀ β 1 := by
    ext β; rw [integral_mallowsMeasure, integral_mallowsMeasure, ← Finset.sum_sub_distrib]
    simp only [N, Δ, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hΔ_swap : ∀ π : Equiv.Perm (Fin 6), Δ (π * swapZeroOneFin6) = -Δ π := fun π ↦ by
    dsimp only [Δ]; rw [mallowsDist_swapZeroOneFin6_sub, mallowsDist_swapZeroOneFin6_sub]
    simp only [swapZeroOneFin6, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right]; ring
  have hN0 : N 0 = 0 := by
    have hw0 : ∀ π : Equiv.Perm (Fin 6), mallowsWeight α₀ 0 π 1 = 1 := fun _ ↦ by
      simp [mallowsWeight_def]
    simp only [N, hw0, one_mul]
    have hcomp := (Equiv.sum_comp (Equiv.mulRight swapZeroOneFin6) Δ).symm
    have hneg : ∑ π : Equiv.Perm (Fin 6), Δ ((Equiv.mulRight swapZeroOneFin6) π) =
        -∑ π : Equiv.Perm (Fin 6), Δ π := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Equiv.coe_mulRight, hΔ_swap]
    linarith
  have hZ0 : mallowsPartition 6 α₀ 0 1 = 720 := by
    simp only [mallowsPartition_def, mallowsWeight_def, neg_zero, zero_mul, Real.exp_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      mul_one]; norm_num [Nat.factorial]
  have hN_deriv : HasDerivAt N
      (∑ π : Equiv.Perm (Fin 6), (-mallowsDist α₀ π 1 * mallowsWeight α₀ 0 π 1) * Δ π) 0 :=
    HasDerivAt.fun_sum fun π _ ↦ (hasDerivAt_mallowsWeight_beta α₀ 0 π 1).mul_const (Δ π)
  have hquot := hN_deriv.div (hasDerivAt_mallowsPartition_beta 6 α₀ 0 1) (by rw [hZ0]; norm_num)
  rw [hfun]; refine hquot.congr_deriv ?_
  rw [hN0, zero_mul, sub_zero, hZ0]
  have hw0 : ∀ π : Equiv.Perm (Fin 6), mallowsWeight α₀ 0 π 1 = 1 := fun _ ↦ by
    simp [mallowsWeight_def]
  simp only [hw0, mul_one]
  let S := ∑ π : Equiv.Perm (Fin 6), (-mallowsDist α₀ π 1) * Δ π
  have hS_avg : S = (1 / 2 : ℝ) * ∑ π : Equiv.Perm (Fin 6),
      (coordDiffZeroOne α₀ (π 0) - coordDiffZeroOne α₀ (π 1)) *
        (coordDiffZeroOne α' (π 0) - coordDiffZeroOne α' (π 1)) := by
    have hcomp := (Equiv.sum_comp (Equiv.mulRight swapZeroOneFin6)
      fun π ↦ (-mallowsDist α₀ π 1) * Δ π).symm
    have htwo : 2 * S = ∑ π : Equiv.Perm (Fin 6),
        (mallowsDist α₀ (π * swapZeroOneFin6) 1 - mallowsDist α₀ π 1) * Δ π := by
      rw [two_mul]; dsimp only [S]; conv_lhs => rhs; rw [hcomp]; simp only [Equiv.coe_mulRight]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun π _ ↦ by rw [hΔ_swap π]; ring
    have hd_swap : ∀ π : Equiv.Perm (Fin 6),
        mallowsDist α₀ (π * swapZeroOneFin6) 1 - mallowsDist α₀ π 1 =
          coordDiffZeroOne α₀ (π 0) - coordDiffZeroOne α₀ (π 1) := fun π ↦ by
      have h1 : mallowsDist α₀ (π * swapZeroOneFin6) 1 = mallowsDist α₀ π swapZeroOneFin6 := by
        rw [← mallowsDist_mul_right α₀ (π * swapZeroOneFin6) 1 swapZeroOneFin6, mul_assoc]
        simp [swapZeroOneFin6]
      rw [h1, mallowsDist_swapZeroOneFin6_sub]
    have htwo' : 2 * S = ∑ π : Equiv.Perm (Fin 6),
        (coordDiffZeroOne α₀ (π 0) - coordDiffZeroOne α₀ (π 1)) *
          (coordDiffZeroOne α' (π 0) - coordDiffZeroOne α' (π 1)) := by
      rw [htwo]
      exact Finset.sum_congr rfl fun π _ ↦ by
        dsimp only [Δ]; rw [hd_swap, mallowsDist_swapZeroOneFin6_sub]
    linarith
  have hpair := sum_perm_fin6_pair fun x y ↦
    (coordDiffZeroOne α₀ x - coordDiffZeroOne α₀ y) *
      (coordDiffZeroOne α' x - coordDiffZeroOne α' y)
  have hoff_eq : ∑ p ∈ (Finset.univ : Finset (Fin 6)).offDiag,
      (coordDiffZeroOne α₀ p.1 - coordDiffZeroOne α₀ p.2) *
        (coordDiffZeroOne α' p.1 - coordDiffZeroOne α' p.2) =
      2 * (6 * ∑ x : Fin 6, coordDiffZeroOne α₀ x * coordDiffZeroOne α' x -
        (∑ x : Fin 6, coordDiffZeroOne α₀ x) * (∑ x : Fin 6, coordDiffZeroOne α' x)) := by
    have hdiag : ∑ p ∈ (Finset.univ : Finset (Fin 6)).offDiag,
        (coordDiffZeroOne α₀ p.1 - coordDiffZeroOne α₀ p.2) *
          (coordDiffZeroOne α' p.1 - coordDiffZeroOne α' p.2) =
        ∑ x : Fin 6, ∑ y : Fin 6,
          (coordDiffZeroOne α₀ x - coordDiffZeroOne α₀ y) *
            (coordDiffZeroOne α' x - coordDiffZeroOne α' y) := by
      rw [← Finset.sum_product']
      refine Finset.sum_subset (fun _ _ ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_univ _⟩) fun p _ hp ↦ ?_
      simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, not_not] at hp; rw [hp]; ring
    rw [hdiag]
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    have hpull : ∑ x : Fin 6, coordDiffZeroOne α₀ x * (6 * coordDiffZeroOne α' x) =
        6 * ∑ x : Fin 6, coordDiffZeroOne α₀ x * coordDiffZeroOne α' x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hcomm : ∑ x : Fin 6, coordDiffZeroOne α' x * ∑ y : Fin 6, coordDiffZeroOne α₀ y =
        (∑ x : Fin 6, coordDiffZeroOne α₀ x) * (∑ x : Fin 6, coordDiffZeroOne α' x) := by
      rw [← Finset.sum_mul, mul_comm]
    linarith
  change S * 720 / 720 ^ 2 = _
  rw [hS_avg, hpair, hoff_eq]; ring

private lemma quarter_rpow_bounds :
    (11892 / 10000 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) ∧
      (13160 / 10000 : ℝ) ≤ (3 : ℝ) ^ (1 / 4 : ℝ) ∧
      (14142 / 10000 : ℝ) ≤ (4 : ℝ) ^ (1 / 4 : ℝ) ∧
      (5 : ℝ) ^ (1 / 4 : ℝ) ≤ (14954 / 10000 : ℝ) := by
  have hle : ∀ {q x : ℝ}, 0 ≤ q → q ^ (4 : ℕ) ≤ x → q ≤ x ^ (1 / 4 : ℝ) := fun hq hqx ↦
    calc _ = (_ ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hq]; norm_num
      _ ≤ _ ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (pow_nonneg hq 4) hqx (by norm_num)
  have hge : ∀ {x q : ℝ}, 0 ≤ x → 0 ≤ q → x ≤ q ^ (4 : ℕ) → x ^ (1 / 4 : ℝ) ≤ q :=
    fun hx hq hxq ↦
      calc _ ^ (1 / 4 : ℝ) ≤ (_ ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow hx hxq (by norm_num)
        _ = _ := by rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hq]; norm_num
  exact ⟨hle (by norm_num) (by norm_num), hle (by norm_num) (by norm_num),
    hle (by norm_num) (by norm_num), hge (by norm_num) (by norm_num) (by norm_num)⟩

private lemma cov_quarter_twelve_neg :
    6 * ∑ x : Fin 6, coordDiffZeroOne (1 / 4) x * coordDiffZeroOne 12 x -
      (∑ x : Fin 6, coordDiffZeroOne (1 / 4) x) * (∑ x : Fin 6, coordDiffZeroOne 12 x) < 0 := by
  obtain ⟨h2, h3, h4, h5⟩ := quarter_rpow_bounds
  simp only [Fin.sum_univ_six, coordDiffZeroOne, mallowsCoordDist_def, coordAbsDiff_def,
    Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  have hc3 : ((3 : Fin 6) : ℝ) = 3 := rfl
  have hc4 : ((4 : Fin 6) : ℝ) = 4 := rfl
  have hc5 : ((5 : Fin 6) : ℝ) = 5 := rfl
  rw [hc3, hc4, hc5]
  norm_num [abs_of_pos, abs_of_neg]; linarith

private lemma exists_pos_of_hasDerivAt_neg {g : ℝ → ℝ} {d : ℝ} (hg0 : g 0 = 0)
    (hderiv : HasDerivAt g d 0) (hd : d < 0) : ∃ β₀ > 0, g β₀ < 0 := by
  have hev := (hderiv.tendsto_slope_zero_right.eventually (gt_mem_nhds hd)).and self_mem_nhdsWithin
  obtain ⟨β₀, hslope, hβ₀⟩ := hev.exists
  have hβ₀_pos : 0 < β₀ := hβ₀
  simp only [hg0, zero_add, sub_zero, smul_eq_mul] at hslope
  refine ⟨β₀, hβ₀_pos, ?_⟩
  have hinv : 0 < β₀⁻¹ := inv_pos.mpr hβ₀_pos
  nlinarith [mul_inv_cancel₀ hβ₀_pos.ne']

/-- Counterexample on `Fin 6` when $\alpha_0 = 1/4 \in (0, 1)$ and $\tilde{\alpha} = 12 \ge 1$:
there exists $\beta_0 > 0$ for which the transposition `Equiv.swap 0 1` achieves strictly smaller
expected $L_{12}$ distance than `1` under `mallowsMeasure 6 (1 / 4) β₀ 1`. -/
theorem counterexample_lemma21_alpha0_lt_one :
    ∃ β₀ > 0,
      ∫ π, mallowsDist 12 π (Equiv.swap (0 : Fin 6) 1) ∂mallowsMeasure 6 (1 / 4) β₀ 1 <
        ∫ π, mallowsDist 12 π 1 ∂mallowsMeasure 6 (1 / 4) β₀ 1 := by
  obtain ⟨β₀, hβ₀, hlt⟩ := exists_pos_of_hasDerivAt_neg
    (swapZeroOneFin6_diff_at_zero (1 / 4) 12) (deriv_swapZeroOneFin6_at_zero (1 / 4) 12)
    (mul_neg_of_pos_of_neg (by norm_num) cov_quarter_twelve_neg)
  exact ⟨β₀, hβ₀, sub_neg.mp hlt⟩

/-- Symmetric counterexample on `Fin 6` when $\alpha_0 = 12 \ge 1$ and
$\tilde{\alpha} = 1/4 \in (0, 1)$: there exists $\beta_0 > 0$ for which `Equiv.swap 0 1` achieves
strictly smaller expected $L_{1/4}$ distance than `1` under `mallowsMeasure 6 12 β₀ 1`. -/
theorem counterexample_lemma21_tildeAlpha_lt_one :
    ∃ β₀ > 0,
      ∫ π, mallowsDist (1 / 4) π (Equiv.swap (0 : Fin 6) 1) ∂mallowsMeasure 6 12 β₀ 1 <
        ∫ π, mallowsDist (1 / 4) π 1 ∂mallowsMeasure 6 12 β₀ 1 := by
  have hcov_symm :
      6 * ∑ x : Fin 6, coordDiffZeroOne 12 x * coordDiffZeroOne (1 / 4) x -
        (∑ x : Fin 6, coordDiffZeroOne 12 x) * (∑ x : Fin 6, coordDiffZeroOne (1 / 4) x) < 0 := by
    have h1 : ∑ x : Fin 6, coordDiffZeroOne 12 x * coordDiffZeroOne (1 / 4) x =
        ∑ x : Fin 6, coordDiffZeroOne (1 / 4) x * coordDiffZeroOne 12 x :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [h1, mul_comm (∑ x : Fin 6, coordDiffZeroOne 12 x)]
    exact cov_quarter_twelve_neg
  obtain ⟨β₀, hβ₀, hlt⟩ := exists_pos_of_hasDerivAt_neg
    (swapZeroOneFin6_diff_at_zero 12 (1 / 4)) (deriv_swapZeroOneFin6_at_zero 12 (1 / 4))
    (mul_neg_of_pos_of_neg (by norm_num) hcov_symm)
  exact ⟨β₀, hβ₀, sub_neg.mp hlt⟩

private lemma perm_fin2_eq_one_or_swap (π : Equiv.Perm (Fin 2)) :
    π = 1 ∨ π = Equiv.swap 0 1 := by
  fin_cases π <;> decide

private lemma exists_beta_majority_swap_gt_third {m : ℕ} (hm : Odd m) :
    ∃ β₀ > 0,
      let P := Measure.pi (fun _ : Fin m ↦ mallowsMeasure 2 1 β₀ 1)
      iIndepFun (fun (l : Fin m) (ω : Fin m → Equiv.Perm (Fin 2)) ↦ ω l) P ∧
      (∀ l : Fin m, IdentDistrib (fun ω : Fin m → Equiv.Perm (Fin 2) ↦ ω l) id P
        (mallowsMeasure 2 1 β₀ 1)) ∧
      ∀ σ_hat : (Fin m → Equiv.Perm (Fin 2)) → Equiv.Perm (Fin 2),
        (∀ ω, IsMinOn (fun σ ↦ ∑ l : Fin m, mallowsDist 1 (ω l) σ) Set.univ (σ_hat ω)) →
        (1 / 3 : ℝ) < P.real {ω | σ_hat ω ≠ 1} := by
  classical
  obtain ⟨k_odd, rfl⟩ := hm
  let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hτ_ne : τ ≠ 1 := by decide
  let cnt : (Fin (2 * k_odd + 1) → Equiv.Perm (Fin 2)) → ℕ := fun ω ↦
    (Finset.univ.filter (fun l : Fin (2 * k_odd + 1) ↦ ω l = τ)).card
  let E : Set (Fin (2 * k_odd + 1) → Equiv.Perm (Fin 2)) := {ω | 2 * k_odd + 1 < 2 * cnt ω}
  let sE : Finset (Fin (2 * k_odd + 1) → Equiv.Perm (Fin 2)) := Finset.univ.filter (· ∈ E)
  let P_fn : ℝ → Measure (Fin (2 * k_odd + 1) → Equiv.Perm (Fin 2)) :=
    fun β ↦ Measure.pi (fun _ : Fin (2 * k_odd + 1) ↦ mallowsMeasure 2 1 β 1)
  have hmeas_E : MeasurableSet E := by
    have hunion : E = ⋃ ω ∈ sE, ({ω} : Set _) := by ext ω; simp [sE]
    rw [hunion]; exact Finset.measurableSet_biUnion _ fun ω _ ↦ MeasurableSet.singleton ω
  have hP_eq_sum : ∀ β : ℝ, (P_fn β).real E =
      ∑ ω ∈ sE, ∏ l : Fin (2 * k_odd + 1),
        (mallowsWeight 1 β (ω l) 1 / mallowsPartition 2 1 β 1) := by
    intro β
    have hunion : E = ⋃ ω ∈ sE, ({ω} : Set _) := by ext ω; simp [sE]
    have hdisj : Set.PairwiseDisjoint (SetLike.coe sE) (fun ω ↦ ({ω} : Set _)) :=
      fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
    conv_lhs => rw [hunion]
    rw [measureReal_biUnion_finset hdisj (fun ω _ ↦ MeasurableSet.singleton ω)]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun l _ ↦ by
      rw [← measureReal_def, mallowsMeasure_real_singleton]
  have htendsto : Tendsto (fun β ↦ (P_fn β).real E) (𝓝 0) (𝓝 ((P_fn 0).real E)) := by
    have hcont : Continuous (fun β ↦ (P_fn β).real E) := by
      simp only [hP_eq_sum, mallowsPartition_def, mallowsWeight_def]
      have hne : ∀ (β : ℝ), ∑ π : Equiv.Perm (Fin 2),
          Real.exp (-β * mallowsDist 1 π 1) ≠ 0 := fun β ↦ mallowsPartition_ne_zero 2 1 β 1
      fun_prop (disch := exact hne _)
    exact hcont.tendsto 0
  have hP0_half : (P_fn 0).real E = 1 / 2 := by
    let Ψ : (Fin (2 * k_odd + 1) → Equiv.Perm (Fin 2)) ≃
        (Fin (2 * k_odd + 1) → Equiv.Perm (Fin 2)) :=
      Equiv.piCongrRight fun _ ↦ Equiv.mulLeft τ
    have hcnt_Ψ : ∀ ω, cnt (Ψ ω) = 2 * k_odd + 1 - cnt ω := by
      intro ω
      have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun l : Fin (2 * k_odd + 1) ↦ ω l = τ)
      rw [Finset.card_univ, Fintype.card_fin] at hpart
      have hfilter : Finset.univ.filter (fun l ↦ Ψ ω l = τ) =
          Finset.univ.filter (fun l ↦ ¬ω l = τ) := by
        ext l
        simp only [Ψ, Equiv.piCongrRight_apply, Pi.map_apply, Equiv.coe_mulLeft, Finset.mem_filter,
          Finset.mem_univ, true_and]
        rcases perm_fin2_eq_one_or_swap (ω l) with h1 | hswap
        · simp [h1, hτ_ne.symm]
        · change ω l = τ at hswap
          have hττ : τ * τ = 1 := by simp [τ]
          rw [hswap, hττ]
          exact ⟨fun h ↦ absurd h hτ_ne.symm, fun h ↦ absurd rfl h⟩
      change (Finset.univ.filter (fun l ↦ Ψ ω l = τ)).card = _
      change cnt ω + _ = 2 * k_odd + 1 at hpart
      rw [hfilter]; omega
    have hΨ_mem : ∀ ω, Ψ ω ∈ E ↔ ω ∈ Eᶜ := by
      intro ω
      have hle : cnt ω ≤ 2 * k_odd + 1 := by
        simpa using Finset.card_le_univ
          (Finset.univ.filter (fun l : Fin (2 * k_odd + 1) ↦ ω l = τ))
      simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, hcnt_Ψ]; omega
    let sEc : Finset (Fin (2 * k_odd + 1) → Equiv.Perm (Fin 2)) := Finset.univ.filter (· ∈ Eᶜ)
    have hcompl_eq : (P_fn 0).real Eᶜ = (P_fn 0).real E := by
      have hunion : Eᶜ = ⋃ ω ∈ sEc, ({ω} : Set _) := by ext ω; simp [sEc]
      have hdisj : Set.PairwiseDisjoint (SetLike.coe sEc) (fun ω ↦ ({ω} : Set _)) :=
        fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
      conv_lhs => rw [hunion]
      rw [measureReal_biUnion_finset hdisj (fun ω _ ↦ MeasurableSet.singleton ω), hP_eq_sum 0]
      refine Finset.sum_nbij' Ψ Ψ.symm ?_ ?_ (fun _ _ ↦ Ψ.symm_apply_apply _)
        (fun _ _ ↦ Ψ.apply_symm_apply _) ?_
      · intro ω hω
        simp only [sEc, sE, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
        exact (hΨ_mem ω).mpr hω
      · intro ω hω
        simp only [sEc, sE, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
        have h1 : Ψ (Ψ.symm ω) ∈ E := by simpa using hω
        exact (hΨ_mem (Ψ.symm ω)).mp h1
      · intro ω _
        rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
        refine Finset.prod_congr rfl fun _ _ ↦ ?_
        rw [← measureReal_def, mallowsMeasure_real_singleton]; simp [mallowsWeight_def]
    have hsum1 : (P_fn 0).real E + (P_fn 0).real Eᶜ = 1 := by
      rw [← measureReal_union disjoint_compl_right hmeas_E.compl, Set.union_compl_self,
        measureReal_def, measure_univ, ENNReal.toReal_one]
    linarith
  have hev := (htendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).eventually
    (lt_mem_nhds (by rw [hP0_half]; norm_num : (1 / 3 : ℝ) < (P_fn 0).real E))
  obtain ⟨β₀, hPβ₀, hβ₀⟩ := (hev.and self_mem_nhdsWithin).exists
  have hβ₀_pos : 0 < β₀ := hβ₀
  refine ⟨β₀, hβ₀_pos, ProbabilityTheory.iIndepFun_pi (fun _ ↦ aemeasurable_id),
    fun l ↦ ⟨(measurable_pi_apply l).aemeasurable, aemeasurable_id,
      by rw [(MeasureTheory.measurePreserving_eval _ l).map_eq, Measure.map_id]⟩, ?_⟩
  intro σ_hat hmin
  have hE_sub : E ⊆ {ω | σ_hat ω ≠ 1} := by
    intro ω hω; simp only [Set.mem_ofPred_eq]; intro heq
    have hle : ∑ l : Fin (2 * k_odd + 1), mallowsDist 1 (ω l) (σ_hat ω) ≤
        ∑ l : Fin (2 * k_odd + 1), mallowsDist 1 (ω l) τ := hmin ω (Set.mem_univ τ)
    rw [heq] at hle
    have hc_pos : 0 < mallowsDist 1 τ 1 := mallowsDist_pos_of_ne zero_lt_one hτ_ne
    have hsum1 : ∑ l : Fin (2 * k_odd + 1), mallowsDist 1 (ω l) 1 =
        (cnt ω : ℝ) * mallowsDist 1 τ 1 := by
      have hterm : ∀ l, mallowsDist 1 (ω l) 1 = if ω l = τ then mallowsDist 1 τ 1 else 0 :=
        fun l ↦ by
          rcases perm_fin2_eq_one_or_swap (ω l) with h1 | hswap
          · simp [h1, hτ_ne.symm]
          · change ω l = τ at hswap; simp [hswap]
      simp [hterm, cnt, Finset.sum_ite, nsmul_eq_mul]
    have hsumτ : ∑ l : Fin (2 * k_odd + 1), mallowsDist 1 (ω l) τ =
        ((2 * k_odd + 1 - cnt ω : ℕ) : ℝ) * mallowsDist 1 τ 1 := by
      have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun l : Fin (2 * k_odd + 1) ↦ ω l = τ)
      rw [Finset.card_univ, Fintype.card_fin] at hpart
      have hterm : ∀ l, mallowsDist 1 (ω l) τ = if ¬ω l = τ then mallowsDist 1 τ 1 else 0 :=
        fun l ↦ by
          rcases perm_fin2_eq_one_or_swap (ω l) with h1 | hswap
          · simp [h1, hτ_ne.symm, mallowsDist_comm 1 1 τ]
          · change ω l = τ at hswap; simp [hswap]
      have hcard_neg : (Finset.univ.filter (fun l ↦ ¬ω l = τ)).card = 2 * k_odd + 1 - cnt ω := by
        change _ = 2 * k_odd + 1 - (Finset.univ.filter (fun l ↦ ω l = τ)).card; omega
      simp [hterm, Finset.sum_ite, hcard_neg, nsmul_eq_mul]
    have hcnt_le : cnt ω ≤ 2 * k_odd + 1 := by
      simpa using Finset.card_le_univ
        (Finset.univ.filter (fun l : Fin (2 * k_odd + 1) ↦ ω l = τ))
    have hω' : 2 * k_odd + 1 < 2 * cnt ω := hω
    have hstrict : ((2 * k_odd + 1 - cnt ω : ℕ) : ℝ) < (cnt ω : ℝ) :=
      Nat.cast_lt.mpr (by omega)
    nlinarith [hle, hsum1, hsumτ, mul_lt_mul_of_pos_right hstrict hc_pos]
  exact hPβ₀.trans_le (measureReal_mono hE_sub (measure_ne_top _ _))

/-- Counterexample on `Fin 2` ($n = 2$, $\alpha_0 = 1$, $\tilde{\alpha} = 1$, $\sigma_0 = 1$) at
sample size $m = 433$: there exists $\beta_0 > 0$ such that on the canonical product probability
space `(Fin 433 → Equiv.Perm (Fin 2), Measure.pi (fun _ ↦ mallowsMeasure 2 1 β₀ 1))`, every
empirical $L_1$ minimizer $\hat{\sigma}$ violates both $\beta_0$-independent exponential bounds
$n! \exp(-m / (54 n^2))$ and $n! \exp(-m / (3 n^4))$. -/
theorem counterexample_thm24_beta_independent_bound :
    ∃ β₀ > 0,
      let P := Measure.pi (fun _ : Fin 433 ↦ mallowsMeasure 2 1 β₀ 1)
      iIndepFun (fun (l : Fin 433) (ω : Fin 433 → Equiv.Perm (Fin 2)) ↦ ω l) P ∧
      (∀ l : Fin 433, IdentDistrib (fun ω : Fin 433 → Equiv.Perm (Fin 2) ↦ ω l) id P
        (mallowsMeasure 2 1 β₀ 1)) ∧
      ∀ σ_hat : (Fin 433 → Equiv.Perm (Fin 2)) → Equiv.Perm (Fin 2),
        (∀ ω, IsMinOn (fun σ ↦ ∑ l : Fin 433, mallowsDist 1 (ω l) σ) Set.univ (σ_hat ω)) →
        (Nat.factorial 2 : ℝ) * Real.exp (-(433 : ℝ) / (54 * (2 : ℝ) ^ 2)) <
          P.real {ω | σ_hat ω ≠ 1} ∧
        (Nat.factorial 2 : ℝ) * Real.exp (-(433 : ℝ) / (3 * (2 : ℝ) ^ 4)) <
          P.real {ω | σ_hat ω ≠ 1} := by
  have hexp2 : (6 : ℝ) < Real.exp 2 := by
    have h15 : (6 / 5 : ℝ) < Real.exp (1 / 5) := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 / 5 : ℝ) ≠ 0)]
    have hpow : (6 / 5 : ℝ) ^ (10 : ℕ) < (Real.exp (1 / 5)) ^ (10 : ℕ) :=
      pow_lt_pow_left₀ h15 (by norm_num) (by decide)
    rw [← Real.exp_nat_mul] at hpow
    have hnum : (6 : ℝ) < (6 / 5 : ℝ) ^ (10 : ℕ) := by norm_num
    have hexp_eq : (10 : ℕ) * (1 / 5 : ℝ) = 2 := by norm_num
    rw [hexp_eq] at hpow; exact hnum.trans hpow
  have hbound1 : (Nat.factorial 2 : ℝ) * Real.exp (-(433 : ℝ) / (54 * (2 : ℝ) ^ 2)) < 1 / 3 := by
    have hexp_lt : Real.exp (-(433 : ℝ) / (54 * (2 : ℝ) ^ 2)) < Real.exp (-2) := by
      rw [Real.exp_lt_exp]; norm_num
    have h2e : 2 * Real.exp (-2) < 1 / 3 := by
      rw [Real.exp_neg]
      have hpos := Real.exp_pos 2
      have hcancel : 2 * (Real.exp 2)⁻¹ * Real.exp 2 = 2 := by field_simp [hpos.ne']
      nlinarith
    have hfac2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num
    linarith
  have hbound2 : (Nat.factorial 2 : ℝ) * Real.exp (-(433 : ℝ) / (3 * (2 : ℝ) ^ 4)) < 1 / 3 := by
    have hle : Real.exp (-(433 : ℝ) / (3 * (2 : ℝ) ^ 4)) ≤
        Real.exp (-(433 : ℝ) / (54 * (2 : ℝ) ^ 2)) := by
      rw [Real.exp_le_exp]; norm_num
    have hfac2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num
    linarith
  obtain ⟨β₀, hβ₀, hindep, hident, hmaj⟩ :=
    exists_beta_majority_swap_gt_third (m := 433) ⟨216, rfl⟩
  refine ⟨β₀, hβ₀, hindep, hident, fun σ_hat hmin ↦ ?_⟩
  have hgt := hmaj σ_hat hmin
  exact ⟨hbound1.trans hgt, hbound2.trans hgt⟩

end Papers.arxiv_2507_08108

end
