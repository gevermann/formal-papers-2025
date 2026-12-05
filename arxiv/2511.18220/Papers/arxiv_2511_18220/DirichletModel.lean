module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Prystawski, Dilip Arumugam, Noah D.
   Goodman, "Lossy communication constrains iterated learning", arXiv:2511.18220 (v1),
   https://arxiv.org/abs/2511.18220. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.DirichletDivergence
public import Papers.arxiv_2511_18220.Preliminaries
public import TauCeti.Probability.Distributions.Categorical.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Dirichlet–Categorical Iterated Learning Model and Variants

Formalization of the Dirichlet–Categorical conjugate Bayesian learning task, log-density proper
scoring rule, bounded pseudocount grids with symmetric Jeffreys divergence distortion, zero-rate
channel collapse, model variants (exponentially decreasing infinite-support source distribution,
varying lifespan $L$, and alternative true distributions), analytic matrix population dynamics, and
Boltzmann selective social learning reweighting from Sections 2–3 and Appendices B–D of Prystawski,
Arumugam, and Goodman, *"Lossy communication constrains iterated learning"* (`arXiv:2511.18220v1`),
under standard Lean axioms.

## Main declarations

- **Dirichlet–Categorical conjugate updates**: `dirichletStepUpdate`, `dirichletSampleUpdate`,
  `dirichletSampleUpdate_zero`, `dirichletSampleUpdate_succ`, `dirichletSampleUpdate_pos`,
  `sum_dirichletSampleUpdate`, `dirichletSampleUpdate_append`, `dirichletPredictiveMean`.
- **Log-density proper scoring rule**: `dirichletLogScore`, `dirichletLogScore_uniform_prior`,
  `dirichletLogScore_step_diff`, `expected_dirichletLogScore_step_diff_eq_kl`,
  `expected_dirichletLogScore_step_diff_nonneg`,
  `expected_dirichletLogScore_step_diff_eq_zero_iff`.
- **Bounded pseudocount grids and Jeffreys distortion**: `PseudocountGrid`, `pseudocountVec`,
  `dirichletJeffreysDistortion`, `dirichletJeffreysDistortion_comm`,
  `dirichletJeffreysDistortion_nonneg`, `dirichletJeffreysDistortion_eq_zero_iff`,
  `dirichletJeffreysDistortion_eq_toReal_jeffreysDiv`, `exists_zero_rate_const_dirichlet_channel`.
- **Model variants and concrete paper parameters**: `expDecreasingSourceWeight`,
  `summable_expDecreasingSourceWeight`, `tsum_expDecreasingSourceWeight`,
  `tsum_expDecreasingSourceWeight_paper`, `pMain`, `pCloser`, `pFarther`, `pUniformThree`,
  `beta_two_two_jeffreysDistortion_uniform`.
- **Analytic population dynamics and selective social learning**: `IsColumnStochastic`,
  `IsSimplexVec`, `analyticPrevalence`, `analyticPrevalence_one`, `analyticPrevalence_succ_succ`,
  `isSimplexVec_analyticPrevalence`, `analyticExpectedScore`, `sslReweight`,
  `isSimplexVec_sslReweight`, `expected_score_le_sslReweight`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Matrix
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2511_18220

/-! ### 1. Dirichlet–Categorical Conjugate Posterior Update -/

section ConjugateUpdate

/-- Single-observation Dirichlet–Categorical conjugate posterior update on pseudocounts
$\boldsymbol{\alpha} \in \mathbb{R}^K$: observing $x \in \{0, \dots, K-1\}$ increments $\alpha_x$
by $1$ and leaves all other coordinates unchanged (`main.tex`, Section 2.2). -/
@[expose] def dirichletStepUpdate {K : ℕ} (α : Fin K → ℝ) (x : Fin K) : Fin K → ℝ :=
  Function.update α x (α x + 1)

/-- Definitional unfolding of `dirichletStepUpdate`. -/
theorem dirichletStepUpdate_def {K : ℕ} (α : Fin K → ℝ) (x : Fin K) :
    dirichletStepUpdate α x = Function.update α x (α x + 1) := rfl

@[simp]
theorem dirichletStepUpdate_self {K : ℕ} (α : Fin K → ℝ) (x : Fin K) :
    dirichletStepUpdate α x x = α x + 1 := by
  rw [dirichletStepUpdate_def, Function.update_self]

@[simp]
theorem dirichletStepUpdate_of_ne {K : ℕ} (α : Fin K → ℝ) {x j : Fin K} (hj : j ≠ x) :
    dirichletStepUpdate α x j = α j := by
  rw [dirichletStepUpdate_def, Function.update_of_ne hj]

/-- Positivity of Dirichlet pseudocounts is preserved under a single observation update. -/
theorem dirichletStepUpdate_pos {K : ℕ} {α : Fin K → ℝ} (hα : ∀ j, 0 < α j) (x : Fin K) :
    ∀ j, 0 < dirichletStepUpdate α x j := by
  intro j
  by_cases hj : j = x
  · subst hj
    rw [dirichletStepUpdate_self]
    linarith [hα j]
  · rw [dirichletStepUpdate_of_ne α hj]
    exact hα j

/-- Total concentration $\sum_j \alpha_j$ increases by $1$ after a single observation. -/
theorem sum_dirichletStepUpdate {K : ℕ} (α : Fin K → ℝ) (x : Fin K) :
    ∑ j : Fin K, dirichletStepUpdate α x j = (∑ j : Fin K, α j) + 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ x), dirichletStepUpdate_self]
  have herase : ∑ j ∈ Finset.univ.erase x, dirichletStepUpdate α x j =
      ∑ j ∈ Finset.univ.erase x, α j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact dirichletStepUpdate_of_ne α (Finset.ne_of_mem_erase hj)
  rw [herase]
  ring

/-- Multi-sample Dirichlet–Categorical conjugate posterior update over a lifespan of $L$
observations $x_0, \dots, x_{L-1} \in \{0, \dots, K-1\}$: each pseudocount $\alpha_j$ increases by
the empirical frequency $|\{i < L : x_i = j\}|$ (`main.tex`, Section 2.2; `appendices.tex`,
Appendix B.2). -/
@[expose] def dirichletSampleUpdate {K L : ℕ} (α : Fin K → ℝ) (xs : Fin L → Fin K) : Fin K → ℝ :=
  fun j ↦ α j + ((Finset.univ.filter fun i : Fin L ↦ xs i = j).card : ℝ)

/-- Definitional unfolding of `dirichletSampleUpdate`. -/
theorem dirichletSampleUpdate_def {K L : ℕ} (α : Fin K → ℝ) (xs : Fin L → Fin K) :
    dirichletSampleUpdate α xs =
      fun j ↦ α j + ((Finset.univ.filter fun i : Fin L ↦ xs i = j).card : ℝ) := rfl

@[simp]
theorem dirichletSampleUpdate_apply {K L : ℕ} (α : Fin K → ℝ) (xs : Fin L → Fin K) (j : Fin K) :
    dirichletSampleUpdate α xs j =
      α j + ((Finset.univ.filter fun i : Fin L ↦ xs i = j).card : ℝ) := rfl

/-- Zero observations leave the Dirichlet prior parameters unchanged. -/
@[simp]
theorem dirichletSampleUpdate_zero {K : ℕ} (α : Fin K → ℝ) (xs : Fin 0 → Fin K) :
    dirichletSampleUpdate α xs = α := by
  ext j
  simp

/-- Appending one more observation `xs (Fin.last L)` to a sample of length `L` applies
`dirichletStepUpdate` to the batch posterior update of `Fin.init xs`. -/
theorem dirichletSampleUpdate_succ {K L : ℕ} (α : Fin K → ℝ) (xs : Fin (L + 1) → Fin K) :
    dirichletSampleUpdate α xs =
      dirichletStepUpdate (dirichletSampleUpdate α (Fin.init xs)) (xs (Fin.last L)) := by
  ext j
  rw [dirichletSampleUpdate_apply]
  have hcard :
      (Finset.univ.filter fun i : Fin (L + 1) ↦ xs i = j).card =
        (Finset.univ.filter fun i : Fin L ↦ Fin.init xs i = j).card +
          if xs (Fin.last L) = j then 1 else 0 := by
    simp only [Finset.card_filter, Fin.sum_univ_castSucc, Fin.init_def]
    rw [← Finset.card_filter]
    rfl
  by_cases hj : j = xs (Fin.last L)
  · subst hj
    simp [dirichletStepUpdate_self, dirichletSampleUpdate_apply, hcard]
    ring
  · have hj' : xs (Fin.last L) ≠ j := fun h ↦ hj h.symm
    simp [dirichletStepUpdate_of_ne _ hj, dirichletSampleUpdate_apply, hcard, hj']

/-- Sequential batch updates across two generations with observation sequences `xs₁` and `xs₂`
agree identically with a single update on the concatenated sample `Fin.append xs₁ xs₂` (lossless
posterior passing, `main.tex`, Sections 1 and 2.2). -/
theorem dirichletSampleUpdate_append {K L₁ L₂ : ℕ} (α : Fin K → ℝ)
    (xs₁ : Fin L₁ → Fin K) (xs₂ : Fin L₂ → Fin K) :
    dirichletSampleUpdate (dirichletSampleUpdate α xs₁) xs₂ =
      dirichletSampleUpdate α (Fin.append xs₁ xs₂) := by
  induction L₂ with
  | zero =>
    have hemp : Fin.append xs₁ xs₂ = xs₁ := by
      ext i
      cases i using Fin.addCases with
      | left i₁ =>
        have hca : (i₁ : Fin (L₁ + 0)) = Fin.castAdd 0 i₁ := rfl
        rw [hca, Fin.append_left]
        simp
      | right i₂ => exact Fin.elim0 i₂
    rw [dirichletSampleUpdate_zero, hemp]
  | succ L₂ ih =>
    have hinit :
        Fin.init (@Fin.append L₁ (L₂ + 1) (Fin K) xs₁ xs₂ : Fin ((L₁ + L₂) + 1) → Fin K) =
          Fin.append xs₁ (Fin.init xs₂) := by
      ext i
      cases i using Fin.addCases with
      | left i₁ =>
        dsimp only [Fin.init]
        have hca : (Fin.castAdd L₂ i₁).castSucc = Fin.castAdd (L₂ + 1) i₁ := rfl
        rw [hca, Fin.append_left, Fin.append_left]
      | right i₂ =>
        dsimp only [Fin.init]
        have hna : (Fin.natAdd L₁ i₂).castSucc = Fin.natAdd L₁ i₂.castSucc := rfl
        rw [hna, Fin.append_right, Fin.append_right]
        rfl
    have hlast : (Fin.append xs₁ xs₂) (Fin.last (L₁ + L₂)) = xs₂ (Fin.last L₂) := by
      have hidx : Fin.last (L₁ + L₂) = Fin.natAdd L₁ (Fin.last L₂) := by
        ext
        simp
      rw [hidx, Fin.append_right]
    rw [dirichletSampleUpdate_succ, ih (Fin.init xs₂), dirichletSampleUpdate_succ, hinit]
    exact congrArg _ hlast.symm

/-- Strict positivity of pseudocounts is preserved across any batch of `L` observations. -/
theorem dirichletSampleUpdate_pos {K L : ℕ} {α : Fin K → ℝ} (hα : ∀ j, 0 < α j)
    (xs : Fin L → Fin K) : ∀ j, 0 < dirichletSampleUpdate α xs j := by
  intro j
  rw [dirichletSampleUpdate_apply]
  have hcard : (0 : ℝ) ≤ ((Finset.univ.filter fun i : Fin L ↦ xs i = j).card : ℝ) :=
    Nat.cast_nonneg _
  linarith [hα j]

/-- Total pseudocount concentration increases by `L` after `L` observations. -/
theorem sum_dirichletSampleUpdate {K L : ℕ} (α : Fin K → ℝ) (xs : Fin L → Fin K) :
    ∑ j : Fin K, dirichletSampleUpdate α xs j = (∑ j : Fin K, α j) + (L : ℝ) := by
  induction L with
  | zero =>
    rw [dirichletSampleUpdate_zero]
    simp
  | succ L ih =>
    rw [dirichletSampleUpdate_succ, sum_dirichletStepUpdate, ih (Fin.init xs)]
    push_cast
    ring

/-- Posterior predictive categorical probabilities $\hat{p}_j(\boldsymbol{\alpha}) =
\alpha_j / \sum_{k=1}^K \alpha_k =
\mathbb{E}_{P \sim \mathrm{Dirichlet}(\boldsymbol{\alpha})}[P_j]$. -/
@[expose] def dirichletPredictiveMean {K : ℕ} (α : Fin K → ℝ) (j : Fin K) : ℝ :=
  α j / ∑ k : Fin K, α k

/-- Definitional unfolding of `dirichletPredictiveMean`. -/
theorem dirichletPredictiveMean_def {K : ℕ} (α : Fin K → ℝ) (j : Fin K) :
    dirichletPredictiveMean α j = α j / ∑ k : Fin K, α k := rfl

@[simp]
theorem dirichletPredictiveMean_apply {K : ℕ} (α : Fin K → ℝ) (j : Fin K) :
    dirichletPredictiveMean α j = α j / ∑ k : Fin K, α k := rfl

/-- For positive pseudocounts, every coordinate of `dirichletPredictiveMean α` is strictly
positive. -/
theorem dirichletPredictiveMean_pos {K : ℕ} {α : Fin K → ℝ} (hα : ∀ j, 0 < α j) (j : Fin K) :
    0 < dirichletPredictiveMean α j := by
  rw [dirichletPredictiveMean_apply]
  exact div_pos (hα j) (Finset.sum_pos (fun k _ ↦ hα k) ⟨j, Finset.mem_univ j⟩)

/-- For positive pseudocounts on `Fin K` with `1 ≤ K`, the predictive probabilities sum to `1`. -/
theorem sum_dirichletPredictiveMean {K : ℕ} [NeZero K] {α : Fin K → ℝ} (hα : ∀ j, 0 < α j) :
    ∑ j : Fin K, dirichletPredictiveMean α j = 1 := by
  have hsum_pos : 0 < ∑ k : Fin K, α k :=
    Finset.sum_pos (fun k _ ↦ hα k) Finset.univ_nonempty
  simp_rw [dirichletPredictiveMean_apply, ← Finset.sum_div]
  exact div_self hsum_pos.ne'

end ConjugateUpdate

/-! ### 2. Log-Density Proper Scoring Rule -/

section ProperScoringRule

/-- Log-density accuracy score $\mathrm{score}(\boldsymbol{\alpha}) = \log p(\mathbf{p};
\boldsymbol{\alpha}) = \sum_{j=1}^K (\alpha_j - 1)\log p_j - \log B(\boldsymbol{\alpha})$
of a Dirichlet belief $\boldsymbol{\alpha}$ evaluated at the true probability vector $\mathbf{p}$
(`main.tex`, Section 2.2). -/
@[expose] def dirichletLogScore {K : ℕ} (p α : Fin K → ℝ) : ℝ :=
  (∑ j : Fin K, (α j - 1) * Real.log (p j)) - Real.log (ProbabilityTheory.mvBeta α)

/-- Definitional unfolding of `dirichletLogScore`. -/
theorem dirichletLogScore_def {K : ℕ} (p α : Fin K → ℝ) :
    dirichletLogScore p α =
      (∑ j : Fin K, (α j - 1) * Real.log (p j)) - Real.log (ProbabilityTheory.mvBeta α) := rfl

/-- Under the uniform Dirichlet prior $\boldsymbol{\alpha} = (1, \dots, 1)$ on the $(K-1)$-simplex,
the log-density score is constant and equals $\log \Gamma(K) = \log((K-1)!)$. -/
theorem dirichletLogScore_uniform_prior {K : ℕ} (p : Fin K → ℝ) :
    dirichletLogScore p (fun _ : Fin K ↦ 1) = Real.log (Real.Gamma (K : ℝ)) := by
  have hB : ProbabilityTheory.mvBeta (fun _ : Fin K ↦ (1 : ℝ)) = (Real.Gamma (K : ℝ))⁻¹ := by
    rw [ProbabilityTheory.mvBeta_def]
    simp [Real.Gamma_one]
  rw [dirichletLogScore_def, hB, Real.log_inv]
  simp

/-- Exact single-observation score increment: observing $x$ with $p_x > 0$ changes
$\mathrm{score}(\boldsymbol{\alpha})$ by $\log p_x + \log(\sum_j \alpha_j) - \log \alpha_x =
\log(p_x / \hat{p}_x(\boldsymbol{\alpha}))$. -/
theorem dirichletLogScore_step_diff {K : ℕ} {p α : Fin K → ℝ} {x : Fin K}
    (_hp : 0 < p x) (hα : ∀ j, 0 < α j) :
    dirichletLogScore p (dirichletStepUpdate α x) - dirichletLogScore p α =
      Real.log (p x) + Real.log (∑ j : Fin K, α j) - Real.log (α x) := by
  have : Nonempty (Fin K) := ⟨x⟩
  have hα_upd : ∀ j, 0 < dirichletStepUpdate α x j := dirichletStepUpdate_pos hα x
  have hB_pos : 0 < ProbabilityTheory.mvBeta α := ProbabilityTheory.mvBeta_pos hα
  have hBupd_pos : 0 < ProbabilityTheory.mvBeta (dirichletStepUpdate α x) :=
    ProbabilityTheory.mvBeta_pos hα_upd
  have hsum_pos : 0 < ∑ j : Fin K, α j :=
    Finset.sum_pos (fun j _ ↦ hα j) ⟨x, Finset.mem_univ x⟩
  have hsum_diff :
      (∑ j : Fin K, (dirichletStepUpdate α x j - 1) * Real.log (p j)) -
        (∑ j : Fin K, (α j - 1) * Real.log (p j)) = Real.log (p x) := by
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    have herase :
        ∑ j ∈ Finset.univ.erase x,
          ((dirichletStepUpdate α x j - 1) * Real.log (p j) - (α j - 1) * Real.log (p j)) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [dirichletStepUpdate_of_ne α (Finset.ne_of_mem_erase hj), sub_self]
    rw [herase, add_zero, dirichletStepUpdate_self]
    ring
  have hlog_beta :
      Real.log (ProbabilityTheory.mvBeta (dirichletStepUpdate α x)) -
        Real.log (ProbabilityTheory.mvBeta α) =
      Real.log (α x) - Real.log (∑ j : Fin K, α j) := by
    rw [← Real.log_div hBupd_pos.ne' hB_pos.ne', dirichletStepUpdate_def,
      ProbabilityTheory.mvBeta_update_add_one_div hα x,
      Real.log_div (hα x).ne' hsum_pos.ne']
  rw [dirichletLogScore_def, dirichletLogScore_def]
  have hrearr :
      ((∑ j : Fin K, (dirichletStepUpdate α x j - 1) * Real.log (p j)) -
        Real.log (ProbabilityTheory.mvBeta (dirichletStepUpdate α x))) -
      ((∑ j : Fin K, (α j - 1) * Real.log (p j)) - Real.log (ProbabilityTheory.mvBeta α)) =
      ((∑ j : Fin K, (dirichletStepUpdate α x j - 1) * Real.log (p j)) -
        (∑ j : Fin K, (α j - 1) * Real.log (p j))) -
      (Real.log (ProbabilityTheory.mvBeta (dirichletStepUpdate α x)) -
        Real.log (ProbabilityTheory.mvBeta α)) := by
    ring
  rw [hrearr, hsum_diff, hlog_beta]
  ring

/-- Expected single-step log-score gain under $X \sim \mathrm{Categorical}(\mathbf{p})$ equals the
Kullback–Leibler divergence $\sum_x p_x \log(p_x / \hat{p}_x(\boldsymbol{\alpha}))$ between the
true distribution $\mathbf{p}$ and the Dirichlet predictive mean
$\hat{\mathbf{p}}(\boldsymbol{\alpha})$ (`main.tex`, Section 2.2). -/
theorem expected_dirichletLogScore_step_diff_eq_kl {K : ℕ} {p α : Fin K → ℝ}
    (hp : ∀ j, 0 < p j) (hα : ∀ j, 0 < α j) :
    ∑ x : Fin K, p x * (dirichletLogScore p (dirichletStepUpdate α x) - dirichletLogScore p α) =
      ∑ x : Fin K, p x * Real.log (p x / dirichletPredictiveMean α x) := by
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hsum_pos : 0 < ∑ j : Fin K, α j :=
    Finset.sum_pos (fun j _ ↦ hα j) ⟨x, Finset.mem_univ x⟩
  rw [dirichletLogScore_step_diff (hp x) hα, dirichletPredictiveMean_apply,
    Real.log_div (hp x).ne' (div_pos (hα x) hsum_pos).ne',
    Real.log_div (hα x).ne' hsum_pos.ne']
  ring

/-- **Expected score improvement (proper scoring rule inequality)**: observing a sample from
$\mathrm{Categorical}(\mathbf{p})$ never decreases expected log-density score (`main.tex`,
Section 2.2). -/
theorem expected_dirichletLogScore_step_diff_nonneg {K : ℕ} {p α : Fin K → ℝ}
    (hp : ∀ j, 0 < p j) (hpsum : ∑ j : Fin K, p j = 1) (hα : ∀ j, 0 < α j) :
    0 ≤ ∑ x : Fin K,
      p x * (dirichletLogScore p (dirichletStepUpdate α x) - dirichletLogScore p α) := by
  have hne : Nonempty (Fin K) := by
    by_contra hemp
    have hempty : IsEmpty (Fin K) := not_nonempty_iff.mp hemp
    simp at hpsum
  have : NeZero K :=
    ⟨fun hK ↦ by subst hK; exact False.elim (Fin.elim0 (Classical.arbitrary (Fin 0)))⟩
  rw [expected_dirichletLogScore_step_diff_eq_kl hp hα]
  have hterm : ∀ x : Fin K,
      p x * Real.log (p x / dirichletPredictiveMean α x) =
        InformationTheory.klFun (p x / dirichletPredictiveMean α x) * dirichletPredictiveMean α x +
          p x - dirichletPredictiveMean α x := by
    intro x
    have hq_ne : dirichletPredictiveMean α x ≠ 0 := (dirichletPredictiveMean_pos hα x).ne'
    simp only [InformationTheory.klFun]
    field_simp
    ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hpsum, sum_dirichletPredictiveMean hα,
    add_sub_cancel_right]
  exact Finset.sum_nonneg fun x _ ↦
    mul_nonneg
      (InformationTheory.klFun_nonneg (div_pos (hp x) (dirichletPredictiveMean_pos hα x)).le)
      (dirichletPredictiveMean_pos hα x).le

/-- **Strict propriety / characterization of zero expected gain**: the expected one-step
log-score gain vanishes if and only if the Dirichlet predictive mean
$\hat{\mathbf{p}}(\boldsymbol{\alpha})$ already equals the true probability vector $\mathbf{p}$. -/
theorem expected_dirichletLogScore_step_diff_eq_zero_iff {K : ℕ} {p α : Fin K → ℝ}
    (hp : ∀ j, 0 < p j) (hpsum : ∑ j : Fin K, p j = 1) (hα : ∀ j, 0 < α j) :
    (∑ x : Fin K,
        p x * (dirichletLogScore p (dirichletStepUpdate α x) - dirichletLogScore p α)) = 0 ↔
      dirichletPredictiveMean α = p := by
  have hne : Nonempty (Fin K) := by
    by_contra hemp
    have hempty : IsEmpty (Fin K) := not_nonempty_iff.mp hemp
    simp at hpsum
  have : NeZero K :=
    ⟨fun hK ↦ by subst hK; exact False.elim (Fin.elim0 (Classical.arbitrary (Fin 0)))⟩
  rw [expected_dirichletLogScore_step_diff_eq_kl hp hα]
  have hterm : ∀ x : Fin K,
      p x * Real.log (p x / dirichletPredictiveMean α x) =
        InformationTheory.klFun (p x / dirichletPredictiveMean α x) * dirichletPredictiveMean α x +
          p x - dirichletPredictiveMean α x := by
    intro x
    have hq_ne : dirichletPredictiveMean α x ≠ 0 := (dirichletPredictiveMean_pos hα x).ne'
    simp only [InformationTheory.klFun]
    field_simp
    ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hpsum, sum_dirichletPredictiveMean hα,
    add_sub_cancel_right,
    Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
      mul_nonneg
        (InformationTheory.klFun_nonneg (div_pos (hp x) (dirichletPredictiveMean_pos hα x)).le)
        (dirichletPredictiveMean_pos hα x).le]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext x
    have hx := h x (Finset.mem_univ x)
    have hkl0 : InformationTheory.klFun (p x / dirichletPredictiveMean α x) = 0 :=
      (mul_eq_zero.mp hx).resolve_right (dirichletPredictiveMean_pos hα x).ne'
    have hdiv1 : p x / dirichletPredictiveMean α x = 1 :=
      (InformationTheory.klFun_eq_zero_iff
        (div_pos (hp x) (dirichletPredictiveMean_pos hα x)).le).mp hkl0
    exact ((div_eq_one_iff_eq (dirichletPredictiveMean_pos hα x).ne').mp hdiv1).symm
  · intro x _
    rw [h, div_self (hp x).ne', InformationTheory.klFun_one, zero_mul]

end ProperScoringRule

/-! ### 3. Bounded Pseudocount Grids, Jeffreys Distortion & Zero-Rate Regime -/

section BoundedGridAndDistortion

/-- Finite grid of $K$-dimensional integer pseudocount indices in $\{0, \dots, M-1\}$, representing
positive integer Dirichlet parameters $\{1, \dots, M\}^K$ (`main.tex`, Section 2.2: $M_{\mathrm{in}}
= 21$, $M_{\mathrm{out}} = 20$; Section 3.1: $M = 5$). -/
abbrev PseudocountGrid (K M : ℕ) : Type := Fin K → Fin M

/-- Positive Dirichlet pseudocount vector $\alpha_j = c_j + 1 \in \{1, \dots, M\}$ associated to a
grid index $c \in \mathrm{PseudocountGrid}(K, M)$. -/
def pseudocountVec {K M : ℕ} (c : PseudocountGrid K M) : Fin K → ℝ :=
  fun j ↦ (c j : ℝ) + 1

/-- Definitional unfolding of `pseudocountVec`. -/
theorem pseudocountVec_def {K M : ℕ} (c : PseudocountGrid K M) :
    pseudocountVec c = fun j ↦ (c j : ℝ) + 1 := by
  unfold pseudocountVec; rfl

@[simp]
theorem pseudocountVec_apply {K M : ℕ} (c : PseudocountGrid K M) (j : Fin K) :
    pseudocountVec c j = (c j : ℝ) + 1 := by
  unfold pseudocountVec; rfl

/-- Every coordinate of `pseudocountVec c` is strictly positive (`≥ 1`). -/
theorem pseudocountVec_pos {K M : ℕ} (c : PseudocountGrid K M) (j : Fin K) :
    0 < pseudocountVec c j := by
  rw [pseudocountVec_apply]
  positivity

/-- Symmetric Jeffreys divergence distortion $D_{\mathrm{J}}(\mathrm{Dir}(\boldsymbol{\alpha}(c))
\Vert \mathrm{Dir}(\boldsymbol{\alpha}(c')))$ between transmitted and received Dirichlet beliefs
(`main.tex`, Section 2.2). -/
def dirichletJeffreysDistortion {K M_in M_out : ℕ}
    (c : PseudocountGrid K M_in) (c' : PseudocountGrid K M_out) : ℝ :=
  ProbabilityTheory.dirichletJeffreysDiv (pseudocountVec c) (pseudocountVec c')

/-- Definitional unfolding of `dirichletJeffreysDistortion`. -/
theorem dirichletJeffreysDistortion_def {K M_in M_out : ℕ}
    (c : PseudocountGrid K M_in) (c' : PseudocountGrid K M_out) :
    dirichletJeffreysDistortion c c' =
      ProbabilityTheory.dirichletJeffreysDiv (pseudocountVec c) (pseudocountVec c') := by
  unfold dirichletJeffreysDistortion; rfl

/-- Symmetry of `dirichletJeffreysDistortion`. -/
theorem dirichletJeffreysDistortion_comm {K M_in M_out : ℕ}
    (c : PseudocountGrid K M_in) (c' : PseudocountGrid K M_out) :
    dirichletJeffreysDistortion c c' = dirichletJeffreysDistortion c' c :=
  ProbabilityTheory.dirichletJeffreysDiv_comm (pseudocountVec c) (pseudocountVec c')

/-- Nonnegativity of `dirichletJeffreysDistortion` for $K \ge 1$. -/
theorem dirichletJeffreysDistortion_nonneg {K M_in M_out : ℕ} [NeZero K]
    (c : PseudocountGrid K M_in) (c' : PseudocountGrid K M_out) :
    0 ≤ dirichletJeffreysDistortion c c' :=
  ProbabilityTheory.dirichletJeffreysDiv_nonneg (pseudocountVec_pos c) (pseudocountVec_pos c')

/-- Definiteness of `dirichletJeffreysDistortion` for $K \ge 2$: distortion vanishes if and only if
the transmitted and received pseudocount vectors coincide. -/
theorem dirichletJeffreysDistortion_eq_zero_iff {K M_in M_out : ℕ} [Nontrivial (Fin K)]
    (c : PseudocountGrid K M_in) (c' : PseudocountGrid K M_out) :
    dirichletJeffreysDistortion c c' = 0 ↔ pseudocountVec c = pseudocountVec c' :=
  ProbabilityTheory.dirichletJeffreysDiv_eq_zero_iff (pseudocountVec_pos c) (pseudocountVec_pos c')

/-- Exact equality between `dirichletJeffreysDistortion c c'` and the real-valued measure-theoretic
Jeffreys divergence on `EuclideanSpace ℝ (Fin K)`. -/
theorem dirichletJeffreysDistortion_eq_toReal_jeffreysDiv {K M_in M_out : ℕ} [NeZero K]
    (c : PseudocountGrid K M_in) (c' : PseudocountGrid K M_out) :
    dirichletJeffreysDistortion c c' =
      (InformationTheory.jeffreysDiv
        (TauCeti.Probability.dirichletMeasure (pseudocountVec c))
        (TauCeti.Probability.dirichletMeasure (pseudocountVec c'))).toReal :=
  (ProbabilityTheory.toReal_jeffreysDiv_dirichletMeasure
    (pseudocountVec_pos c) (pseudocountVec_pos c')).symm

/-- **Zero-rate channel collapse (`main.tex`, Section 3.2)**: at rate limit $R = 0$ bits (where any
discrete channel $W : \mathrm{PseudocountGrid}(K, M_{\mathrm{in}}) \to
\mathrm{PMF}(\mathrm{PseudocountGrid}(K, M_{\mathrm{out}}))$ has output independent of the
source input, i.e., $W(c) = q$ whenever $p_{\mathrm{src}}(c) \neq 0$), for nonempty output grid
(`1 ≤ M_out`), minimum expected Jeffreys distortion over all zero-rate channels is attained by a
constant deterministic channel mapping every input belief to a single centroid belief `c_star`. -/
theorem exists_zero_rate_const_dirichlet_channel {K M_in M_out : ℕ} [NeZero M_out]
    (p_src : PMF (PseudocountGrid K M_in)) :
    ∃ c_star : PseudocountGrid K M_out,
      (∀ c' : PseudocountGrid K M_out,
        (∑ c : PseudocountGrid K M_in, (p_src c).toReal * dirichletJeffreysDistortion c c_star) ≤
          ∑ c : PseudocountGrid K M_in, (p_src c).toReal * dirichletJeffreysDistortion c c') ∧
      (∀ (W : PseudocountGrid K M_in → PMF (PseudocountGrid K M_out))
        (q : PMF (PseudocountGrid K M_out)),
        (∀ c, p_src c ≠ 0 → W c = q) →
        (∑ c : PseudocountGrid K M_in, (p_src c).toReal * dirichletJeffreysDistortion c c_star) ≤
          ∑ c : PseudocountGrid K M_in, ∑ c' : PseudocountGrid K M_out,
            (p_src c).toReal * (W c c').toReal * dirichletJeffreysDistortion c c') := by
  let f : PseudocountGrid K M_out → ℝ := fun c' ↦
    ∑ c : PseudocountGrid K M_in, (p_src c).toReal * dirichletJeffreysDistortion c c'
  obtain ⟨c_star, _, hc_star⟩ :=
    Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  refine ⟨c_star, fun c' ↦ hc_star c' (Finset.mem_univ c'), fun W q hW ↦ ?_⟩
  have hrewrite :
      (∑ c : PseudocountGrid K M_in, ∑ c' : PseudocountGrid K M_out,
        (p_src c).toReal * (W c c').toReal * dirichletJeffreysDistortion c c') =
      ∑ c' : PseudocountGrid K M_out, (q c').toReal * f c' := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c' _ ↦ ?_
    dsimp only [f]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases hpc : p_src c = 0
    · simp [hpc]
    · rw [hW c hpc]
      ring
  have hq_sum : ∑ c' : PseudocountGrid K M_out, (q c').toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun c' _ ↦ q.apply_ne_top c')]
    exact congrArg ENNReal.toReal (by simpa using q.tsum_coe)
  rw [hrewrite]
  calc f c_star
      = (∑ c' : PseudocountGrid K M_out, (q c').toReal) * f c_star := by
        rw [hq_sum, one_mul]
    _ = ∑ c' : PseudocountGrid K M_out, (q c').toReal * f c_star :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ c' : PseudocountGrid K M_out, (q c').toReal * f c' :=
        Finset.sum_le_sum fun c' _ ↦
          mul_le_mul_of_nonneg_left (hc_star c' (Finset.mem_univ c')) ENNReal.toReal_nonneg

end BoundedGridAndDistortion

/-! ### 4. Model Variants and Concrete Paper Parameters -/

section ModelVariants

/-- Unnormalized weight $w_r(\boldsymbol{\alpha}) = r^{-\sum_{j=1}^K (\alpha_j + 1)}$ for the
exponentially decreasing source distribution over all integer pseudocounts $\alpha_j + 1 \ge 1$
(`appendices.tex`, Appendix B.1, $r = 1.1$). -/
def expDecreasingSourceWeight {K : ℕ} (r : ℝ) (α : Fin K → ℕ) : ℝ :=
  r ^ (-(∑ j : Fin K, ((α j : ℝ) + 1)))

/-- Definitional unfolding of `expDecreasingSourceWeight`. -/
theorem expDecreasingSourceWeight_def {K : ℕ} (r : ℝ) (α : Fin K → ℕ) :
    expDecreasingSourceWeight r α = r ^ (-(∑ j : Fin K, ((α j : ℝ) + 1))) := by
  unfold expDecreasingSourceWeight; rfl

@[simp]
theorem expDecreasingSourceWeight_apply {K : ℕ} (r : ℝ) (α : Fin K → ℕ) :
    expDecreasingSourceWeight r α = r ^ (-(∑ j : Fin K, ((α j : ℝ) + 1))) := by
  unfold expDecreasingSourceWeight; rfl

/-- Every weight `expDecreasingSourceWeight r α` is strictly positive for `0 < r`. -/
theorem expDecreasingSourceWeight_pos {K : ℕ} {r : ℝ} (hr : 0 < r) (α : Fin K → ℕ) :
    0 < expDecreasingSourceWeight r α :=
  Real.rpow_pos_of_pos hr _

private lemma expDecreasing_single_factor {r : ℝ} (hr : 0 < r) (n : ℕ) :
    r ^ (-((n : ℝ) + 1)) = r⁻¹ * (r⁻¹) ^ n := by
  have h1 : r ^ (-((n : ℝ) + 1)) = (r⁻¹) ^ ((n : ℝ) + 1) := by
    rw [Real.rpow_neg hr.le, Real.inv_rpow hr.le]
  have h2 : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [h1, h2, Real.rpow_natCast, pow_succ']

private lemma summable_expDecreasing_single {r : ℝ} (hr : 1 < r) :
    Summable (fun n : ℕ ↦ r ^ (-((n : ℝ) + 1))) := by
  have hr_pos : 0 < r := by linarith
  have hq_nonneg : 0 ≤ r⁻¹ := inv_nonneg.mpr hr_pos.le
  have hq_lt : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  simp_rw [expDecreasing_single_factor hr_pos]
  exact (summable_geometric_of_lt_one hq_nonneg hq_lt).mul_left r⁻¹

private lemma tsum_expDecreasing_single {r : ℝ} (hr : 1 < r) :
    (∑' n : ℕ, r ^ (-((n : ℝ) + 1))) = (r - 1)⁻¹ := by
  have hr_pos : 0 < r := by linarith
  have hq_nonneg : 0 ≤ r⁻¹ := inv_nonneg.mpr hr_pos.le
  have hq_lt : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  simp_rw [expDecreasing_single_factor hr_pos]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nonneg hq_lt]
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hsub_ne : r - 1 ≠ 0 := by linarith
  field_simp

private lemma expDecreasingSourceWeight_cons {K : ℕ} {r : ℝ} (hr : 0 < r)
    (n : ℕ) (α : Fin K → ℕ) :
    expDecreasingSourceWeight r (Fin.cons n α) =
      r ^ (-((n : ℝ) + 1)) * expDecreasingSourceWeight r α := by
  rw [expDecreasingSourceWeight_apply, expDecreasingSourceWeight_apply, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, neg_add_rev]
  rw [Real.rpow_add hr, mul_comm]

/-- Summability and exact closed-form partition function $\sum_{\boldsymbol{\alpha} \in
\mathbb{N}^K} r^{-\sum_{j=1}^K (\alpha_j + 1)} = (r - 1)^{-K}$ for any base $r > 1$
(`appendices.tex`, Appendix B.1). -/
theorem summable_and_tsum_expDecreasingSourceWeight (K : ℕ) {r : ℝ} (hr : 1 < r) :
    Summable (expDecreasingSourceWeight (K := K) r) ∧
      (∑' α : Fin K → ℕ, expDecreasingSourceWeight r α) = (r - 1)⁻¹ ^ K := by
  have hr_pos : 0 < r := by linarith
  induction K with
  | zero =>
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    rw [tsum_eq_single (fun _ : Fin 0 ↦ (0 : ℕ))
      (fun α hα ↦ False.elim (hα (Subsingleton.elim _ _)))]
    simp [expDecreasingSourceWeight_apply]
  | succ K ih =>
    obtain ⟨hs_K, ht_K⟩ := ih
    let e : ℕ × (Fin K → ℕ) ≃ (Fin (K + 1) → ℕ) :=
      Fin.consEquiv (fun _ : Fin (K + 1) ↦ ℕ)
    have hprod_sum :
        Summable (fun p : ℕ × (Fin K → ℕ) ↦
          r ^ (-((p.1 : ℝ) + 1)) * expDecreasingSourceWeight r p.2) :=
      Summable.mul_of_nonneg (summable_expDecreasing_single hr) hs_K
        (fun n ↦ (Real.rpow_pos_of_pos hr_pos _).le)
        (fun α ↦ (expDecreasingSourceWeight_pos hr_pos α).le)
    have hcomp :
        (fun p : ℕ × (Fin K → ℕ) ↦ expDecreasingSourceWeight r (e p)) =
          fun p ↦ r ^ (-((p.1 : ℝ) + 1)) * expDecreasingSourceWeight r p.2 := by
      ext ⟨n, α⟩
      exact expDecreasingSourceWeight_cons hr_pos n α
    have hs_succ : Summable (expDecreasingSourceWeight (K := K + 1) r) := by
      rw [← e.summable_iff]
      exact hprod_sum.congr fun p ↦ (congrFun hcomp p).symm
    refine ⟨hs_succ, ?_⟩
    rw [← e.tsum_eq, tsum_congr fun p ↦ congrFun hcomp p,
      ← (summable_expDecreasing_single hr).tsum_mul_tsum hs_K hprod_sum,
      tsum_expDecreasing_single hr, ht_K, pow_succ']

/-- Summability of `expDecreasingSourceWeight r` over `Fin K → ℕ` for `1 < r`. -/
theorem summable_expDecreasingSourceWeight {K : ℕ} {r : ℝ} (hr : 1 < r) :
    Summable (expDecreasingSourceWeight (K := K) r) :=
  (summable_and_tsum_expDecreasingSourceWeight K hr).1

/-- Exact normalization constant $\sum_{\boldsymbol{\alpha} \in \mathbb{N}^K}
r^{-\sum_{j=1}^K (\alpha_j + 1)} = (r - 1)^{-K}$ for `1 < r`. -/
theorem tsum_expDecreasingSourceWeight {K : ℕ} {r : ℝ} (hr : 1 < r) :
    (∑' α : Fin K → ℕ, expDecreasingSourceWeight r α) = (r - 1)⁻¹ ^ K :=
  (summable_and_tsum_expDecreasingSourceWeight K hr).2

/-- Concrete paper base $r = 1.1 = 11/10$ (`appendices.tex`, Appendix B.1): the partition function
over all infinite integer pseudocount vectors in $\mathbb{N}^K$ equals $10^K$. -/
theorem tsum_expDecreasingSourceWeight_paper (K : ℕ) :
    (∑' α : Fin K → ℕ, expDecreasingSourceWeight (11 / 10 : ℝ) α) = (10 : ℝ) ^ K := by
  rw [tsum_expDecreasingSourceWeight (by norm_num : (1 : ℝ) < 11 / 10)]
  norm_num

/-- Main paper true probability vector $\mathbf{p} = [0.7, 0.2, 0.1]$ (`main.tex`, Section 3). -/
def pMain : Fin 3 → ℝ := ![7 / 10, 2 / 10, 1 / 10]

/-- Appendix B.3 true probability vector $\mathbf{p} = [0.5, 0.25, 0.25]$ closer to uniform. -/
def pCloser : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]

/-- Appendix B.3 true probability vector $\mathbf{p} = [0.9, 0.05, 0.05]$ farther from uniform. -/
def pFarther : Fin 3 → ℝ := ![9 / 10, 1 / 20, 1 / 20]

/-- Uniform probability vector $\mathbf{p}_{\mathrm{unif}} = [1/3, 1/3, 1/3]$ on the $2$-simplex. -/
def pUniformThree : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]

/-- `pMain`, `pCloser`, `pFarther`, and `pUniformThree` lie in the open $2$-simplex and are ordered
by squared Euclidean distance from `pUniformThree` (`appendices.tex`, Appendix B.3). -/
theorem paper_simplex_vectors_valid_and_ordered :
    ((∀ j, 0 < pMain j) ∧ ∑ j, pMain j = 1) ∧
    ((∀ j, 0 < pCloser j) ∧ ∑ j, pCloser j = 1) ∧
    ((∀ j, 0 < pFarther j) ∧ ∑ j, pFarther j = 1) ∧
    ((∀ j, 0 < pUniformThree j) ∧ ∑ j, pUniformThree j = 1) ∧
    (∑ j, (pCloser j - pUniformThree j) ^ 2 < ∑ j, (pMain j - pUniformThree j) ^ 2) ∧
    (∑ j, (pMain j - pUniformThree j) ^ 2 < ∑ j, (pFarther j - pUniformThree j) ^ 2) := by
  refine ⟨⟨fun j ↦ ?_, ?_⟩, ⟨fun j ↦ ?_, ?_⟩, ⟨fun j ↦ ?_, ?_⟩, ⟨fun j ↦ ?_, ?_⟩, ?_, ?_⟩
  · fin_cases j <;> norm_num [pMain]
  · simp [Fin.sum_univ_three, pMain]; norm_num
  · fin_cases j <;> norm_num [pCloser]
  · simp [Fin.sum_univ_three, pCloser]; norm_num
  · fin_cases j <;> norm_num [pFarther]
  · simp [Fin.sum_univ_three, pFarther]; norm_num
  · fin_cases j <;> norm_num [pUniformThree]
  · simp [Fin.sum_univ_three, pUniformThree]; norm_num
  · simp [Fin.sum_univ_three, pCloser, pMain, pUniformThree]; norm_num
  · simp [Fin.sum_univ_three, pMain, pFarther, pUniformThree]; norm_num

/-- Zero-rate Beta-Bernoulli benchmark (`main.tex`, Section 3.2): on `PseudocountGrid 2 5`, the
informative symmetric centroid $\mathrm{Beta}(2, 2)$ has symmetric Jeffreys distortion $1/3 > 0$
from the flat prior $\mathrm{Beta}(1, 1)$. -/
theorem beta_two_two_jeffreysDistortion_uniform :
    dirichletJeffreysDistortion
        (fun _ : Fin 2 ↦ (⟨1, by decide⟩ : Fin 5))
        (fun _ : Fin 2 ↦ (⟨0, by decide⟩ : Fin 5)) = 1 / 3 ∧
      0 < dirichletJeffreysDistortion
        (fun _ : Fin 2 ↦ (⟨1, by decide⟩ : Fin 5))
        (fun _ : Fin 2 ↦ (⟨0, by decide⟩ : Fin 5)) := by
  have hvec2 : pseudocountVec (fun _ : Fin 2 ↦ (⟨1, by decide⟩ : Fin 5)) = ![2, 2] := by
    ext i; fin_cases i <;> norm_num
  have hvec1 : pseudocountVec (fun _ : Fin 2 ↦ (⟨0, by decide⟩ : Fin 5)) = ![1, 1] := by
    ext i; fin_cases i <;> norm_num
  have h1 : ∀ m : ℕ, (1 : ℝ) ≠ -(m : ℝ) := fun m ↦ by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
  have h2 : ∀ m : ℕ, (2 : ℝ) ≠ -(m : ℝ) := fun m ↦ by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
  have h3 : ∀ m : ℕ, (3 : ℝ) ≠ -(m : ℝ) := fun m ↦ by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
  have hd2 : Real.digamma 2 = Real.digamma 1 + 1 := by
    have h := Real.digamma_apply_add_one h1; norm_num at h; exact h
  have hd3 : Real.digamma 3 = Real.digamma 1 + 3 / 2 := by
    have h := Real.digamma_apply_add_one h2; norm_num [hd2] at h; linarith
  have hd4 : Real.digamma 4 = Real.digamma 1 + 11 / 6 := by
    have h := Real.digamma_apply_add_one h3; norm_num [hd3] at h; linarith
  have heq : dirichletJeffreysDistortion
      (fun _ : Fin 2 ↦ (⟨1, by decide⟩ : Fin 5))
      (fun _ : Fin 2 ↦ (⟨0, by decide⟩ : Fin 5)) = 1 / 3 := by
    rw [dirichletJeffreysDistortion_def, ProbabilityTheory.dirichletJeffreysDiv_def, hvec2, hvec1,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num [hd2, hd4]
  exact ⟨heq, by linarith⟩

end ModelVariants

/-! ### 5. Analytic Matrix Representation of Population Dynamics -/

section AnalyticDynamics

/-- A real $n \times n$ matrix $M$ is column-stochastic if every entry is nonnegative and every
column sums to $1$ (`appendices.tex`, Appendix C). -/
def IsColumnStochastic {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ M i j) ∧ (∀ j, ∑ i, M i j = 1)

/-- Definitional unfolding of `IsColumnStochastic`. -/
theorem IsColumnStochastic_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    IsColumnStochastic M ↔ (∀ i j, 0 ≤ M i j) ∧ (∀ j, ∑ i, M i j = 1) := by
  unfold IsColumnStochastic; rfl

/-- A vector $\mathbf{b} \in \mathbb{R}^n$ lies in the probability simplex if $b_i \ge 0$ for all
$i$ and $\sum_{i=1}^n b_i = 1$. -/
def IsSimplexVec {n : ℕ} (b : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ b i) ∧ (∑ i, b i = 1)

/-- Definitional unfolding of `IsSimplexVec`. -/
theorem IsSimplexVec_def {n : ℕ} (b : Fin n → ℝ) :
    IsSimplexVec b ↔ (∀ i, 0 ≤ b i) ∧ (∑ i, b i = 1) := by
  unfold IsSimplexVec; rfl

/-- Product of two column-stochastic matrices is column-stochastic. -/
theorem IsColumnStochastic.mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsColumnStochastic A) (hB : IsColumnStochastic B) :
    IsColumnStochastic (A * B) := by
  refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
  · rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hA.1 i k) (hB.1 k j)
  · simp_rw [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hA.2, one_mul, hB.2]

/-- Powers of a column-stochastic matrix are column-stochastic. -/
theorem IsColumnStochastic.pow {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsColumnStochastic M) (k : ℕ) :
    IsColumnStochastic (M ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
    · by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    · simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul hM

/-- Multiplication by a column-stochastic matrix preserves the probability simplex. -/
theorem IsColumnStochastic.mulVec_isSimplexVec {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} (hM : IsColumnStochastic M) (hb : IsSimplexVec b) :
    IsSimplexVec (M.mulVec b) := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hM.1 i j) (hb.1 j)
  · simp_rw [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hM.2, one_mul, hb.2]

/-- Analytic belief prevalence vector $\mathbf{b}_g$ after $g$ generations of observation
transition $O$ and channel transmission $C$: $\mathbf{b}_0$ at $g = 0$, and
$\mathbf{b}_g = O(CO)^{g-1}\mathbf{b}_0$ for $g \ge 1$ (`appendices.tex`, Appendix C). -/
def analyticPrevalence {n : ℕ} (O C : Matrix (Fin n) (Fin n) ℝ) (b₀ : Fin n → ℝ) :
    ℕ → (Fin n → ℝ)
  | 0 => b₀
  | g + 1 => (O * (C * O) ^ g).mulVec b₀

@[simp]
theorem analyticPrevalence_zero {n : ℕ} (O C : Matrix (Fin n) (Fin n) ℝ) (b₀ : Fin n → ℝ) :
    analyticPrevalence O C b₀ 0 = b₀ := by
  unfold analyticPrevalence; rfl

@[simp]
theorem analyticPrevalence_succ {n : ℕ} (O C : Matrix (Fin n) (Fin n) ℝ) (b₀ : Fin n → ℝ)
    (g : ℕ) :
    analyticPrevalence O C b₀ (g + 1) = (O * (C * O) ^ g).mulVec b₀ := by
  unfold analyticPrevalence; rfl

/-- Generation $1$ posterior prevalence is $\mathbf{b}_1 = O \mathbf{b}_0$. -/
theorem analyticPrevalence_one {n : ℕ} (O C : Matrix (Fin n) (Fin n) ℝ) (b₀ : Fin n → ℝ) :
    analyticPrevalence O C b₀ 1 = O.mulVec b₀ := by
  simp

/-- Generational recurrence $\mathbf{b}_{g+2} = O(C \mathbf{b}_{g+1})$ (`appendices.tex`,
Appendix C). -/
theorem analyticPrevalence_succ_succ {n : ℕ} (O C : Matrix (Fin n) (Fin n) ℝ) (b₀ : Fin n → ℝ)
    (g : ℕ) :
    analyticPrevalence O C b₀ (g + 2) =
      O.mulVec (C.mulVec (analyticPrevalence O C b₀ (g + 1))) := by
  rw [analyticPrevalence_succ, analyticPrevalence_succ, pow_succ', Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- For column-stochastic $O, C$ and a simplex initial prevalence $\mathbf{b}_0$, every
generation's prevalence $\mathbf{b}_g$ lies in the probability simplex. -/
theorem isSimplexVec_analyticPrevalence {n : ℕ} {O C : Matrix (Fin n) (Fin n) ℝ}
    {b₀ : Fin n → ℝ} (hO : IsColumnStochastic O) (hC : IsColumnStochastic C)
    (hb₀ : IsSimplexVec b₀) (g : ℕ) :
    IsSimplexVec (analyticPrevalence O C b₀ g) := by
  cases g with
  | zero => exact hb₀
  | succ g =>
    rw [analyticPrevalence_succ]
    exact (hO.mul ((hC.mul hO).pow g)).mulVec_isSimplexVec hb₀

/-- Population expected score $\sum_{i=1}^n b_{g,i}\,\mathrm{score}_i$ at generation $g$
(`appendices.tex`, Appendix C). -/
def analyticExpectedScore {n : ℕ} (O C : Matrix (Fin n) (Fin n) ℝ)
    (b₀ scoreVec : Fin n → ℝ) (g : ℕ) : ℝ :=
  ∑ i : Fin n, analyticPrevalence O C b₀ g i * scoreVec i

/-- Definitional unfolding of `analyticExpectedScore`. -/
theorem analyticExpectedScore_def {n : ℕ} (O C : Matrix (Fin n) (Fin n) ℝ)
    (b₀ scoreVec : Fin n → ℝ) (g : ℕ) :
    analyticExpectedScore O C b₀ scoreVec g =
      ∑ i : Fin n, analyticPrevalence O C b₀ g i * scoreVec i := by
  unfold analyticExpectedScore; rfl

end AnalyticDynamics

/-! ### 6. Selective Social Learning Boltzmann Reweighting -/

section SelectiveSocialLearning

/-- Boltzmann selective social learning reweighting at temperature $\tau$:
$p_L(i) = \frac{p(i)\exp(\mathrm{score}(i)/\tau)}{\sum_j p(j)\exp(\mathrm{score}(j)/\tau)}$
(`appendices.tex`, Appendix D, Equation 1). -/
def sslReweight {n : ℕ} (p score : Fin n → ℝ) (τ : ℝ) (i : Fin n) : ℝ :=
  (p i * Real.exp (score i / τ)) / ∑ j : Fin n, p j * Real.exp (score j / τ)

/-- Definitional unfolding of `sslReweight`. -/
theorem sslReweight_def {n : ℕ} (p score : Fin n → ℝ) (τ : ℝ) :
    sslReweight p score τ =
      fun i ↦ (p i * Real.exp (score i / τ)) / ∑ j : Fin n, p j * Real.exp (score j / τ) := by
  unfold sslReweight; rfl

@[simp]
theorem sslReweight_apply {n : ℕ} (p score : Fin n → ℝ) (τ : ℝ) (i : Fin n) :
    sslReweight p score τ i =
      (p i * Real.exp (score i / τ)) / ∑ j : Fin n, p j * Real.exp (score j / τ) := by
  unfold sslReweight; rfl

/-- The Boltzmann partition function $\sum_j p(j)\exp(\mathrm{score}(j)/\tau)$ is strictly
positive for every probability vector $p$ on `Fin n`. -/
theorem sslReweight_denom_pos {n : ℕ} {p : Fin n → ℝ} (hp : IsSimplexVec p)
    (score : Fin n → ℝ) (τ : ℝ) :
    0 < ∑ j : Fin n, p j * Real.exp (score j / τ) := by
  have hex : ∃ j₀ ∈ (Finset.univ : Finset (Fin n)), 0 < p j₀ := by
    by_contra hall
    push Not at hall
    have hzero : ∑ j : Fin n, p j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ le_antisymm (hall j hj) (hp.1 j)
    linarith [hp.2]
  obtain ⟨j₀, hj₀, hpj₀⟩ := hex
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hp.1 j) (Real.exp_pos _).le)
    ⟨j₀, hj₀, mul_pos hpj₀ (Real.exp_pos _)⟩

/-- Selective social learning reweighting maps any simplex vector $p$ to a valid simplex vector
`sslReweight p score τ`. -/
theorem isSimplexVec_sslReweight {n : ℕ} {p : Fin n → ℝ} (hp : IsSimplexVec p)
    (score : Fin n → ℝ) (τ : ℝ) :
    IsSimplexVec (sslReweight p score τ) := by
  have hden : 0 < ∑ j : Fin n, p j * Real.exp (score j / τ) := sslReweight_denom_pos hp score τ
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [sslReweight_apply]
    exact div_nonneg (mul_nonneg (hp.1 i) (Real.exp_pos _).le) hden.le
  · simp_rw [sslReweight_apply, ← Finset.sum_div]
    exact div_self hden.ne'

/-- **Monotonicity of expected score under selective social learning (`appendices.tex`,
Appendix D)**: for any positive temperature $\tau > 0$ and simplex distribution $p$, choosing a
teacher via Boltzmann reweighting `sslReweight p score τ` never decreases expected score compared
to uniform random selection $p$. -/
theorem expected_score_le_sslReweight {n : ℕ} {p : Fin n → ℝ} (hp : IsSimplexVec p)
    (score : Fin n → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∑ i : Fin n, p i * score i ≤ ∑ i : Fin n, sslReweight p score τ i * score i := by
  have hden : 0 < ∑ j : Fin n, p j * Real.exp (score j / τ) := sslReweight_denom_pos hp score τ
  have hdouble :
      0 ≤ ∑ i : Fin n, ∑ j : Fin n,
        p i * p j * (score i - score j) *
          (Real.exp (score i / τ) - Real.exp (score j / τ)) := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    have hpij : 0 ≤ p i * p j := mul_nonneg (hp.1 i) (hp.1 j)
    rcases le_total (score i) (score j) with hij | hji
    · have h1 : score i - score j ≤ 0 := sub_nonpos.mpr hij
      have h2 : Real.exp (score i / τ) - Real.exp (score j / τ) ≤ 0 :=
        sub_nonpos.mpr (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hij hτ.le))
      have h12 : 0 ≤ (score i - score j) * (Real.exp (score i / τ) - Real.exp (score j / τ)) :=
        mul_nonneg_of_nonpos_of_nonpos h1 h2
      rw [mul_assoc]
      exact mul_nonneg hpij h12
    · have h1 : 0 ≤ score i - score j := sub_nonneg.mpr hji
      have h2 : 0 ≤ Real.exp (score i / τ) - Real.exp (score j / τ) :=
        sub_nonneg.mpr (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hji hτ.le))
      have h12 : 0 ≤ (score i - score j) * (Real.exp (score i / τ) - Real.exp (score j / τ)) :=
        mul_nonneg h1 h2
      rw [mul_assoc]
      exact mul_nonneg hpij h12
  have hexpand :
      (∑ i : Fin n, ∑ j : Fin n,
        p i * p j * (score i - score j) *
          (Real.exp (score i / τ) - Real.exp (score j / τ))) =
      2 * ((∑ i : Fin n, p i * Real.exp (score i / τ) * score i) -
        (∑ j : Fin n, p j * Real.exp (score j / τ)) * (∑ i : Fin n, p i * score i)) := by
    have hterm : ∀ i j : Fin n,
        p i * p j * (score i - score j) *
          (Real.exp (score i / τ) - Real.exp (score j / τ)) =
        p j * (p i * Real.exp (score i / τ) * score i) +
        p i * (p j * Real.exp (score j / τ) * score j) -
        (p j * Real.exp (score j / τ)) * (p i * score i) -
        (p i * Real.exp (score i / τ)) * (p j * score j) := fun i j ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hs1 : (∑ i : Fin n, ∑ j : Fin n, p j * (p i * Real.exp (score i / τ) * score i)) =
        ∑ i : Fin n, p i * Real.exp (score i / τ) * score i := by
      simp_rw [← Finset.sum_mul, hp.2, one_mul]
    have hs2 : (∑ i : Fin n, ∑ j : Fin n, p i * (p j * Real.exp (score j / τ) * score j)) =
        ∑ i : Fin n, p i * Real.exp (score i / τ) * score i := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hp.2, one_mul]
    have hs3 : (∑ i : Fin n, ∑ j : Fin n, (p j * Real.exp (score j / τ)) * (p i * score i)) =
        (∑ j : Fin n, p j * Real.exp (score j / τ)) * (∑ i : Fin n, p i * score i) := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hs4 : (∑ i : Fin n, ∑ j : Fin n, (p i * Real.exp (score i / τ)) * (p j * score j)) =
        (∑ j : Fin n, p j * Real.exp (score j / τ)) * (∑ i : Fin n, p i * score i) := by
      simp_rw [← Finset.mul_sum]
      rw [Finset.sum_mul]
    rw [hs1, hs2, hs3, hs4]
    ring
  have hmul_le :
      (∑ j : Fin n, p j * Real.exp (score j / τ)) * (∑ i : Fin n, p i * score i) ≤
        ∑ i : Fin n, p i * Real.exp (score i / τ) * score i := by
    linarith
  rw [← mul_le_mul_iff_right₀ hden]
  calc (∑ j : Fin n, p j * Real.exp (score j / τ)) * (∑ i : Fin n, p i * score i)
      ≤ ∑ i : Fin n, p i * Real.exp (score i / τ) * score i := hmul_le
    _ = ∑ i : Fin n, (∑ j : Fin n, p j * Real.exp (score j / τ)) *
          (sslReweight p score τ i * score i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sslReweight_apply]
      field_simp
    _ = (∑ j : Fin n, p j * Real.exp (score j / τ)) *
          (∑ i : Fin n, sslReweight p score τ i * score i) :=
      (Finset.mul_sum _ _ _).symm

end SelectiveSocialLearning

end Papers.arxiv_2511_18220

end
