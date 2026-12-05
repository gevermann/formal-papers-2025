module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Taylor, Jiesen Wang, "Strategic
   Customer Behavior in an M/M/1 Feedback Queue with General Payoffs", arXiv:2507.11263,
   https://arxiv.org/abs/2507.11263. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11263.SojournDistribution
public import Papers.arxiv_2507_11263.StrictMonotonicity

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Order.IntermediateValue

/-!
# Deadline-Constrained Payoffs and Symmetric Nash Equilibria

Deadline sojourn probabilities $\phi_i^{(x)}(\Xi) = \mathbb{P}(W_i^{(x)} \le \Xi)$, deadline
payoff criterion `\eqref{eq:payoff2}`, and symmetric Nash equilibrium threshold characterization
and existence for Taylor and Wang, *Strategic Customer Behavior in an M/M/1 Feedback Queue with
General Payoffs* (`arXiv:2507.11263`), Section 6 (lines 641–665):

1. **Deadline sojourn probability and payoff criterion**:
   `feedbackDeadlineProb`, `feedbackDeadlinePayoff`, `IsFeedbackDeadlineNashEqN`.
2. **Cutoff invariance, stochastic-dominance monotonicity, and strict $[m, m + 1]$ decrease**:
   proves that $\phi_i^{(x)}(\Xi)$ decreases along joining position $i$, decreases along the
   population threshold $x \ge 0$, is continuous on $[m, m + 1]$ for $m \ge 1$, and strictly
   decreases on $[m, m + 1]$ for $m \ge 1$ and $\Xi > 0$.
3. **Symmetric deadline Nash equilibrium characterization and existence**
   (`isFeedbackDeadlineNashEqN_iff`, `exists_isFeedbackDeadlineNashEqN`): characterizes all
   symmetric threshold equilibria $x_e^{(\gamma, \Xi)}$ across the four regimes of Section 6
   (lines 655–664, repairing the typographical $P_m^{(m)}(\Xi) \to \phi_m^{(m)}(\Xi)$ in line 660)
   and proves equilibrium existence for every $\gamma \in (0, 1)$ and $\Xi > 0$.

## Main declarations

- `Papers.arxiv_2507_11263.feedbackDeadlineProb`,
  `Papers.arxiv_2507_11263.feedbackDeadlinePayoff`,
  `Papers.arxiv_2507_11263.IsFeedbackDeadlineNashEqN`.
- `Papers.arxiv_2507_11263.feedbackDeadlineProb_nonneg`,
  `Papers.arxiv_2507_11263.feedbackDeadlineProb_le_one`,
  `Papers.arxiv_2507_11263.feedbackDeadlineProb_diag_antitone`,
  `Papers.arxiv_2507_11263.feedbackDeadlineProb_anti_threshold`,
  `Papers.arxiv_2507_11263.continuousOn_feedbackDeadlineProb_Icc`,
  `Papers.arxiv_2507_11263.strictAntiOn_feedbackDeadlineProb_Icc`.
- `Papers.arxiv_2507_11263.isFeedbackDeadlineNashEqN_iff`,
  `Papers.arxiv_2507_11263.exists_isFeedbackDeadlineNashEqN`.

## Source correspondence

- Section 6: deadline probability $\phi_i^{(x)}(\Xi)$ (line 645),
  payoff criterion $\phi_i^{(x)}(\Xi) - \gamma$ (`\label{eq:payoff2}`, line 650), and
  symmetric Nash equilibrium threshold $x_e^{(\gamma, \Xi)}$ (lines 655–664).

## Formalization Notes

- In Section 6, line 660, the third branch of the deadline Nash equilibrium threshold formula
  writes $\phi_{m+1}^{(m)}(\Xi) \le \gamma \le P_m^{(m)}(\Xi)$ with $P_m^{(m)}(\Xi)$ in place
  of $\phi_m^{(m)}(\Xi)$ (`isFeedbackDeadlineNashEqN_iff`).
- In Section 6, line 664, $\chi_m^{(\gamma, \Xi)} := \{x : \phi_{m+1}^{(x)}(\Xi) = \gamma\}$ is
  a singleton inside $(m, m + 1)$ by strict decrease of $x \mapsto \phi_{m+1}^{(x)}(\Xi)$ on
  $[m, m + 1]$ (`strictAntiOn_feedbackDeadlineProb_Icc`).
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix Topology

namespace Papers.arxiv_2507_11263

/-! ### 1. Deadline Sojourn Probability $\phi_i^{(x)}(\Xi)$ and Payoff Criterion -/

section DeadlineDefinitions

/-- Probability $\phi_i^{(x)}(\Xi) \equiv \mathbb{P}(W_i^{(x)} \le \Xi) = F_{i,i}^{(x)}(\Xi)$
that a tagged customer arriving in position $i$ completes service within deadline $\Xi$ when the
population uses threshold $x$ (Section 6, line 645). -/
def feedbackDeadlineProb (lam mu q x Xi : ℝ) (i : ℕ) : ℝ :=
  feedbackSojournCDF lam mu q x Xi i i

/-- Deadline-constrained expected payoff $\phi_i^{(x)}(\Xi) - \gamma$ (`\label{eq:payoff2}`,
Section 6, line 650) for a customer with delay-risk tolerance $\gamma \in [0, 1]$. -/
def feedbackDeadlinePayoff (lam mu q gamma Xi x : ℝ) (i : ℕ) : ℝ :=
  feedbackDeadlineProb lam mu q x Xi i - gamma

/-- Symmetric Nash equilibrium threshold $x \ge 0$ under the deadline payoff criterion
`\eqref{eq:payoff2}` (Section 6, lines 652–664): at every joining position $i \ge 1$, the
threshold strategy $u^{(x)}(i)$ joins whenever $\phi_i^{(x)}(\Xi) > \gamma$ and balks whenever
$\phi_i^{(x)}(\Xi) < \gamma$. -/
def IsFeedbackDeadlineNashEqN (lam mu q gamma Xi x : ℝ) : Prop :=
  0 ≤ x ∧ ∀ i : ℕ, 1 ≤ i →
    (0 < feedbackDeadlinePayoff lam mu q gamma Xi x i → feedbackJoinProb x (i : ℤ) = 1) ∧
    (feedbackDeadlinePayoff lam mu q gamma Xi x i < 0 → feedbackJoinProb x (i : ℤ) = 0)

lemma feedbackDeadlineProb_def (lam mu q x Xi : ℝ) (i : ℕ) :
    feedbackDeadlineProb lam mu q x Xi i = feedbackSojournCDF lam mu q x Xi i i := rfl

lemma feedbackDeadlinePayoff_def (lam mu q gamma Xi x : ℝ) (i : ℕ) :
    feedbackDeadlinePayoff lam mu q gamma Xi x i =
      feedbackDeadlineProb lam mu q x Xi i - gamma := rfl

lemma isFeedbackDeadlineNashEqN_def (lam mu q gamma Xi x : ℝ) :
    IsFeedbackDeadlineNashEqN lam mu q gamma Xi x ↔
      0 ≤ x ∧ ∀ i : ℕ, 1 ≤ i →
        (0 < feedbackDeadlinePayoff lam mu q gamma Xi x i → feedbackJoinProb x (i : ℤ) = 1) ∧
        (feedbackDeadlinePayoff lam mu q gamma Xi x i < 0 → feedbackJoinProb x (i : ℤ) = 0) :=
  Iff.rfl

theorem feedbackDeadlineProb_nonneg {lam mu q x Xi : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hx : 0 ≤ x) (i : ℕ) :
    0 ≤ feedbackDeadlineProb lam mu q x Xi i :=
  feedbackSojournCDF_nonneg hlam hmu hq0 hq1 hx Xi i i

theorem feedbackDeadlineProb_le_one {lam mu q x Xi : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (i : ℕ) :
    feedbackDeadlineProb lam mu q x Xi i ≤ 1 :=
  feedbackSojournCDF_le_one hlam hmu hq0 hq1 Xi i i

lemma feedbackDeadlineProb_of_le_zero (lam mu q x : ℝ) {Xi : ℝ} (hXi : Xi ≤ 0) (i : ℕ) :
    feedbackDeadlineProb lam mu q x Xi i = 0 :=
  feedbackSojournCDF_of_le_zero lam mu q x hXi i i

end DeadlineDefinitions

/-! ### 2. Discrete-Step Absorption Recurrence, Cutoff Invariance, and Dominance -/

section DiscreteAbsorptionAndDominance

/-- Discrete-step survival probability $((P_0^{(M, x)})^n \mathbf{1})_s$ after $n$ uniformized
transitions on `FeedbackTransient M`. -/
private def stepSurvivalNWith (M : ℕ) (lam mu q x : ℝ) (n : ℕ)
    (s : FeedbackTransient M) : ℝ :=
  ((feedbackTransProbNWith M lam mu q 0 x ^ n) *ᵥ fun _ ↦ (1 : ℝ)) s

/-- Discrete-step absorption probability $1 - ((P_0^{(M, x)})^n \mathbf{1})_s$ within $n$
uniformized transitions on `FeedbackTransient M`. -/
private def stepAbsorbNWith (M : ℕ) (lam mu q x : ℝ) (n : ℕ)
    (s : FeedbackTransient M) : ℝ :=
  1 - stepSurvivalNWith M lam mu q x n s

private lemma stepSurvivalNWith_zero (M : ℕ) (lam mu q x : ℝ) (s : FeedbackTransient M) :
    stepSurvivalNWith M lam mu q x 0 s = 1 := by
  simp [stepSurvivalNWith, Matrix.one_mulVec]

private lemma stepSurvivalNWith_succ (M : ℕ) (lam mu q x : ℝ) (n : ℕ)
    (s : FeedbackTransient M) :
    stepSurvivalNWith M lam mu q x (n + 1) s =
      ∑ s' : FeedbackTransient M,
        feedbackTransProbNWith M lam mu q 0 x s s' * stepSurvivalNWith M lam mu q x n s' := by
  dsimp only [stepSurvivalNWith]
  rw [pow_succ', ← Matrix.mulVec_mulVec]
  rfl

private lemma stepSurvivalNWith_nonneg {M : ℕ} {lam mu q x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (n : ℕ) (s : FeedbackTransient M) :
    0 ≤ stepSurvivalNWith M lam mu q x n s := by
  have hP := feedbackTransProbNWith_nonneg (M := M) (x := x) hlam hmu hq0 hq1 le_rfl
  dsimp only [stepSurvivalNWith, Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun s' _ ↦ by
    simpa only [mul_one] using Matrix.pow_apply_nonneg hP n s s'

private lemma stepSurvivalNWith_le_one {M : ℕ} {lam mu q x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0)
    (n : ℕ) (s : FeedbackTransient M) :
    stepSurvivalNWith M lam mu q x n s ≤ 1 := by
  have hsub := isRowSubstochastic_feedbackTransProbNWith hlam hmu hq0 hq1 le_rfl hjoin
  simpa [stepSurvivalNWith, Matrix.mulVec, dotProduct] using (hsub.pow n).2 s

private lemma stepSurvivalNWith_antitone_steps {M : ℕ} {lam mu q x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0)
    (n : ℕ) (s : FeedbackTransient M) :
    stepSurvivalNWith M lam mu q x (n + 1) s ≤ stepSurvivalNWith M lam mu q x n s := by
  have hP := feedbackTransProbNWith_nonneg (M := M) (x := x) hlam hmu.le hq0 hq1 le_rfl
  induction n generalizing s with
  | zero =>
    rw [stepSurvivalNWith_zero]
    exact stepSurvivalNWith_le_one hlam hmu hq0 hq1 hjoin 1 s
  | succ n ih =>
    rw [stepSurvivalNWith_succ, stepSurvivalNWith_succ]
    exact Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (ih s') (hP s s')

private lemma stepAbsorbNWith_zero (M : ℕ) (lam mu q x : ℝ) (s : FeedbackTransient M) :
    stepAbsorbNWith M lam mu q x 0 s = 0 := by
  simp [stepAbsorbNWith, stepSurvivalNWith_zero]

private lemma stepAbsorbNWith_nonneg {M : ℕ} {lam mu q x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0)
    (n : ℕ) (s : FeedbackTransient M) :
    0 ≤ stepAbsorbNWith M lam mu q x n s := by
  dsimp only [stepAbsorbNWith]
  linarith [stepSurvivalNWith_le_one hlam hmu hq0 hq1 hjoin n s]

private lemma stepAbsorbNWith_le_one {M : ℕ} {lam mu q x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (n : ℕ) (s : FeedbackTransient M) :
    stepAbsorbNWith M lam mu q x n s ≤ 1 := by
  dsimp only [stepAbsorbNWith]
  linarith [stepSurvivalNWith_nonneg (x := x) hlam hmu hq0 hq1 n s]

private lemma stepAbsorbNWith_mono_steps {M : ℕ} {lam mu q x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0)
    (n : ℕ) (s : FeedbackTransient M) :
    stepAbsorbNWith M lam mu q x n s ≤ stepAbsorbNWith M lam mu q x (n + 1) s := by
  dsimp only [stepAbsorbNWith]
  linarith [stepSurvivalNWith_antitone_steps hlam hmu hq0 hq1 hjoin n s]

private lemma stepAbsorbNWith_succ {M : ℕ} {lam mu q x : ℝ}
    (hpos : lam + mu ≠ 0) (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0)
    (n : ℕ) (s : FeedbackTransient M) :
    stepAbsorbNWith M lam mu q x (n + 1) s =
      (if s.pos = 1 then mu * q / (lam + mu) else 0) +
        ∑ s' : FeedbackTransient M,
          feedbackTransProbNWith M lam mu q 0 x s s' * stepAbsorbNWith M lam mu q x n s' := by
  have hden0 : lam + mu + 0 ≠ 0 := by simpa using hpos
  have hrow := feedbackTransProbNWith_rowSum_of_joinZero (M := M) (lam := lam) (mu := mu)
    (q := q) (alpha := 0) (x := x) hjoin hden0 s
  simp only [add_zero, zero_add] at hrow
  dsimp only [stepAbsorbNWith]
  rw [stepSurvivalNWith_succ]
  have hsum : (∑ s' : FeedbackTransient M,
      feedbackTransProbNWith M lam mu q 0 x s s' * (1 - stepSurvivalNWith M lam mu q x n s')) =
      (∑ s' : FeedbackTransient M, feedbackTransProbNWith M lam mu q 0 x s s') -
        ∑ s' : FeedbackTransient M,
          feedbackTransProbNWith M lam mu q 0 x s s' * stepSurvivalNWith M lam mu q x n s' := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
  rw [hsum, hrow]
  split_ifs <;> ring

private lemma stepAbsorbNWith_eq_zero_of_lt_pos {M : ℕ} {lam mu q x : ℝ}
    (hpos : lam + mu ≠ 0) (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0)
    (n : ℕ) (s : FeedbackTransient M) (hnp : n < s.pos) :
    stepAbsorbNWith M lam mu q x n s = 0 := by
  induction n generalizing s with
  | zero => exact stepAbsorbNWith_zero M lam mu q x s
  | succ n ih =>
    rw [stepAbsorbNWith_succ hpos hjoin]
    have hne1 : s.pos ≠ 1 := by omega
    rw [sum_feedbackTransProbNWith_mul lam mu q 0 x hjoin _ s]
    simp only [hne1, ↓reduceIte, ↓reduceDIte, add_zero, zero_add]
    have h1 : stepAbsorbNWith M lam mu q x n
        ⟨s.pos - 1, s.total - 1, by omega, by have := s.pos_le; omega,
          by have := s.total_le; omega⟩ = 0 := ih _ (by dsimp; omega)
    have h2 : stepAbsorbNWith M lam mu q x n
        ⟨s.pos - 1, s.total, by omega, by have := s.pos_le; omega, s.total_le⟩ = 0 :=
      ih _ (by dsimp; omega)
    have h3 : stepAbsorbNWith M lam mu q x n s = 0 := ih s (by omega)
    simp only [h1, h2, h3, mul_zero, add_zero]
    by_cases hlt : s.total < M
    · have h4 : stepAbsorbNWith M lam mu q x n
          ⟨s.pos, s.total + 1, s.pos_ge, s.pos_le.trans (Nat.le_succ _), hlt⟩ = 0 :=
        ih _ (by dsimp; omega)
      simp only [hlt, ↓reduceDIte, h4, mul_zero, zero_div]
    · simp only [hlt, ↓reduceDIte, mul_zero, zero_div]

private lemma stepSurvivalNWith_eq_of_le {M M' : ℕ} (hMM' : M ≤ M')
    {lam mu q x : ℝ}
    (hjoinM : feedbackJoinProb x (M + 1 : ℤ) = 0)
    (hjoinM' : feedbackJoinProb x (M' + 1 : ℤ) = 0)
    (n : ℕ) (s : FeedbackTransient M) :
    stepSurvivalNWith M lam mu q x n s =
      stepSurvivalNWith M' lam mu q x n
        ⟨s.pos, s.total, s.pos_ge, s.pos_le, s.total_le.trans hMM'⟩ := by
  induction n generalizing s with
  | zero => simp [stepSurvivalNWith_zero]
  | succ n ih =>
    rw [stepSurvivalNWith_succ, stepSurvivalNWith_succ,
      sum_feedbackTransProbNWith_mul lam mu q 0 x hjoinM _ s,
      sum_feedbackTransProbNWith_mul lam mu q 0 x hjoinM' _ _]
    have harr : feedbackJoinProb x (s.total + 1 : ℤ) *
        (if h : s.total < M then
          stepSurvivalNWith M lam mu q x n
            ⟨s.pos, s.total + 1, s.pos_ge, s.pos_le.trans (Nat.le_succ _), h⟩ else 0) =
        feedbackJoinProb x (s.total + 1 : ℤ) *
        (if h' : s.total < M' then
          stepSurvivalNWith M' lam mu q x n
            ⟨s.pos, s.total + 1, s.pos_ge, s.pos_le.trans (Nat.le_succ _), h'⟩ else 0) := by
      by_cases hlt : s.total < M
      · have hlt' : s.total < M' := hlt.trans_le hMM'
        simp only [hlt, hlt', ↓reduceDIte, ih _]
      · have htot : s.total = M := le_antisymm s.total_le (not_lt.mp hlt)
        simp [htot, hjoinM]
    simp only [add_zero]
    rw [harr, ih s]
    by_cases h1 : s.pos = 1
    · simp only [eq_true h1, ↓reduceDIte]
      rw [ih ⟨s.total, s.total, s.pos_ge.trans s.pos_le, le_rfl, s.total_le⟩]
    · simp only [eq_false h1, ↓reduceDIte]
      rw [ih ⟨s.pos - 1, s.total - 1, by have := s.pos_ge; omega,
            by have := s.pos_le; omega,
            by have := s.pos_ge; have := s.pos_le; have := s.total_le; omega⟩,
        ih ⟨s.pos - 1, s.total, by have := s.pos_ge; omega,
            by have := s.pos_ge; have := s.pos_le; omega, s.total_le⟩]

lemma feedbackSojournCDFWith_eq_of_le {M M' : ℕ} (hMM' : M ≤ M')
    {lam mu q x w : ℝ} (hpos : lam + mu ≠ 0)
    (hjoinM : feedbackJoinProb x (M + 1 : ℤ) = 0)
    (hjoinM' : feedbackJoinProb x (M' + 1 : ℤ) = 0)
    (s : FeedbackTransient M) :
    feedbackSojournCDFWith M lam mu q x w s =
      feedbackSojournCDFWith M' lam mu q x w
        ⟨s.pos, s.total, s.pos_ge, s.pos_le, s.total_le.trans hMM'⟩ := by
  rw [feedbackSojournCDFWith_def, feedbackSojournCDFWith_def]
  split_ifs with hw
  · congr 1
    let s' : FeedbackTransient M' := ⟨s.pos, s.total, s.pos_ge, s.pos_le, s.total_le.trans hMM'⟩
    have h1 := hasSum_exp_smul_mulVec_feedbackSubGenN (M := M) (lam := lam) (mu := mu) (q := q)
      (x := x) hpos w (fun _ ↦ 1) s
    have h2 := hasSum_exp_smul_mulVec_feedbackSubGenN (M := M') (lam := lam) (mu := mu) (q := q)
      (x := x) hpos w (fun _ ↦ 1) s'
    have heq : (fun n : ℕ ↦
        (Real.exp (-((lam + mu) * w)) * (((lam + mu) * w) ^ n / (n.factorial : ℝ))) *
          stepSurvivalNWith M lam mu q x n s) =
        fun n : ℕ ↦
          (Real.exp (-((lam + mu) * w)) * (((lam + mu) * w) ^ n / (n.factorial : ℝ))) *
            stepSurvivalNWith M' lam mu q x n s' := by
      ext n; rw [stepSurvivalNWith_eq_of_le hMM' hjoinM hjoinM' n s]
    rw [← feedbackSurvivalVecWith_def] at h1 h2
    exact h1.unique (heq ▸ h2)
  · rfl

private lemma stepAbsorbNWith_anti_of_rel_of_le {M : ℕ} {lam mu q x₁ x₂ : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hx : x₁ ≤ x₂)
    (hjoin1 : feedbackJoinProb x₁ (M + 1 : ℤ) = 0)
    (hjoin2 : feedbackJoinProb x₂ (M + 1 : ℤ) = 0)
    (n : ℕ) {s₁ s₂ : FeedbackTransient M} (hrel : FeedbackPreorder s₁ s₂) :
    stepAbsorbNWith M lam mu q x₂ n s₂ ≤ stepAbsorbNWith M lam mu q x₁ n s₁ := by
  have hpos : lam + mu ≠ 0 := by linarith
  have hden_pos : 0 < lam + mu := by linarith
  have hq' : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  induction n generalizing x₁ x₂ s₁ s₂ with
  | zero => simp [stepAbsorbNWith_zero]
  | succ n ih =>
    have hmono1 : ∀ a : FeedbackTransient M,
        stepAbsorbNWith M lam mu q x₁ n a ≤ stepAbsorbNWith M lam mu q x₁ (n + 1) a :=
      stepAbsorbNWith_mono_steps hlam hmu hq0 hq1 hjoin1 n
    have hnn1 : ∀ a : FeedbackTransient M, 0 ≤ stepAbsorbNWith M lam mu q x₁ n a :=
      stepAbsorbNWith_nonneg hlam hmu hq0 hq1 hjoin1 n
    have hle1_2 : ∀ a : FeedbackTransient M, stepAbsorbNWith M lam mu q x₂ n a ≤ 1 :=
      stepAbsorbNWith_le_one hlam hmu.le hq0 hq1 n
    rcases hrel.1.eq_or_lt with hpos_eq | hpos_lt
    · rw [stepAbsorbNWith_succ hpos hjoin2, stepAbsorbNWith_succ hpos hjoin1,
        sum_feedbackTransProbNWith_mul lam mu q 0 x₂ hjoin2 _ s₂,
        sum_feedbackTransProbNWith_mul lam mu q 0 x₁ hjoin1 _ s₁]
      simp only [add_zero]
      let p₁ := feedbackJoinProb x₁ (s₁.total + 1 : ℤ)
      let p₂ := feedbackJoinProb x₂ (s₂.total + 1 : ℤ)
      have hp1_0 : 0 ≤ p₁ := feedbackJoinProb_nonneg x₁ _
      have hp1_1 : p₁ ≤ 1 := feedbackJoinProb_le_one x₁ _
      have hp2_0 : 0 ≤ p₂ := feedbackJoinProb_nonneg x₂ _
      have hp2_1 : p₂ ≤ 1 := feedbackJoinProb_le_one x₂ _
      have htot : s₁.total ≤ s₂.total := by
        have := hrel.2; have := s₁.pos_le; have := s₂.pos_le; omega
      have harr : p₂ * (if h : s₂.total < M then
            stepAbsorbNWith M lam mu q x₂ n
              ⟨s₂.pos, s₂.total + 1, s₂.pos_ge, s₂.pos_le.trans (Nat.le_succ _), h⟩ else 0) +
          (1 - p₂) * stepAbsorbNWith M lam mu q x₂ n s₂ ≤
          p₁ * (if h : s₁.total < M then
            stepAbsorbNWith M lam mu q x₁ n
              ⟨s₁.pos, s₁.total + 1, s₁.pos_ge, s₁.pos_le.trans (Nat.le_succ _), h⟩ else 0) +
          (1 - p₁) * stepAbsorbNWith M lam mu q x₁ n s₁ := by
        by_cases hlt2 : s₂.total < M
        · have hlt1 : s₁.total < M := htot.trans_lt hlt2
          simp only [hlt2, hlt1, ↓reduceDIte]
          let s₁' : FeedbackTransient M :=
            ⟨s₁.pos, s₁.total + 1, s₁.pos_ge, s₁.pos_le.trans (Nat.le_succ _), hlt1⟩
          let s₂' : FeedbackTransient M :=
            ⟨s₂.pos, s₂.total + 1, s₂.pos_ge, s₂.pos_le.trans (Nat.le_succ _), hlt2⟩
          rcases htot.eq_or_lt with htot_eq | htot_lt
          · have hs_eq : s₁ = s₂ := FeedbackTransient.ext hpos_eq htot_eq
            subst hs_eq
            have hp_le : p₁ ≤ p₂ := feedbackJoinProb_monotone_threshold hx _
            have h1 : stepAbsorbNWith M lam mu q x₂ n s₂' ≤
                stepAbsorbNWith M lam mu q x₁ n s₁' :=
              ih hx hjoin1 hjoin2 ⟨le_rfl, by dsimp [s₁', s₂']; omega⟩
            have h2 : stepAbsorbNWith M lam mu q x₂ n s₁ ≤
                stepAbsorbNWith M lam mu q x₁ n s₁ := ih hx hjoin1 hjoin2 ⟨le_rfl, le_rfl⟩
            have h3 : stepAbsorbNWith M lam mu q x₂ n s₂' ≤
                stepAbsorbNWith M lam mu q x₂ n s₁ :=
              ih le_rfl hjoin2 hjoin2 (s₁ := s₁) (s₂ := s₂')
                ⟨le_rfl, by dsimp [s₂']; have := s₁.pos_le; omega⟩
            change p₂ * stepAbsorbNWith M lam mu q x₂ n s₂' +
                (1 - p₂) * stepAbsorbNWith M lam mu q x₂ n s₁ ≤
              p₁ * stepAbsorbNWith M lam mu q x₁ n s₁' +
                (1 - p₁) * stepAbsorbNWith M lam mu q x₁ n s₁
            nlinarith [sub_nonneg.mpr hp_le, sub_nonneg.mpr h3, hp1_0, sub_nonneg.mpr hp1_1]
          · have h_cross : stepAbsorbNWith M lam mu q x₂ n s₂ ≤
                stepAbsorbNWith M lam mu q x₁ n s₁' :=
              ih hx hjoin1 hjoin2 ⟨hpos_eq.le, by dsimp [s₁']; omega⟩
            have h_s2' : stepAbsorbNWith M lam mu q x₂ n s₂' ≤
                stepAbsorbNWith M lam mu q x₂ n s₂ :=
              ih le_rfl hjoin2 hjoin2 (s₁ := s₂) (s₂ := s₂')
                ⟨le_rfl, by dsimp [s₂']; have := s₂.pos_le; omega⟩
            have h_s1 : stepAbsorbNWith M lam mu q x₂ n s₂ ≤
                stepAbsorbNWith M lam mu q x₁ n s₁ := ih hx hjoin1 hjoin2 ⟨hpos_eq.le, by omega⟩
            change p₂ * stepAbsorbNWith M lam mu q x₂ n s₂' +
                (1 - p₂) * stepAbsorbNWith M lam mu q x₂ n s₂ ≤
              p₁ * stepAbsorbNWith M lam mu q x₁ n s₁' +
                (1 - p₁) * stepAbsorbNWith M lam mu q x₁ n s₁
            nlinarith [hp2_0, sub_nonneg.mpr hp2_1, sub_nonneg.mpr h_s2', hp1_0,
              sub_nonneg.mpr hp1_1]
        · have htot2 : s₂.total = M := le_antisymm s₂.total_le (not_lt.mp hlt2)
          have hp2_z : p₂ = 0 := by simpa [p₂, htot2] using hjoin2
          change p₂ * _ + (1 - p₂) * stepAbsorbNWith M lam mu q x₂ n s₂ ≤
            p₁ * _ + (1 - p₁) * stepAbsorbNWith M lam mu q x₁ n s₁
          rw [hp2_z, zero_mul, zero_add, sub_zero, one_mul]
          by_cases hlt1 : s₁.total < M
          · simp only [hlt1, ↓reduceDIte]
            let s₁' : FeedbackTransient M :=
              ⟨s₁.pos, s₁.total + 1, s₁.pos_ge, s₁.pos_le.trans (Nat.le_succ _), hlt1⟩
            have h_cross : stepAbsorbNWith M lam mu q x₂ n s₂ ≤
                stepAbsorbNWith M lam mu q x₁ n s₁' :=
              ih hx hjoin1 hjoin2 ⟨hpos_eq.le, by dsimp [s₁']; omega⟩
            have h_s1 : stepAbsorbNWith M lam mu q x₂ n s₂ ≤
                stepAbsorbNWith M lam mu q x₁ n s₁ := ih hx hjoin1 hjoin2 ⟨hpos_eq.le, by omega⟩
            nlinarith [hp1_0, sub_nonneg.mpr hp1_1]
          · have htot1 : s₁.total = M := le_antisymm s₁.total_le (not_lt.mp hlt1)
            have hp1_z : p₁ = 0 := by simpa [p₁, htot1] using hjoin1
            rw [hp1_z, zero_mul, zero_add, sub_zero, one_mul]
            exact ih hx hjoin1 hjoin2 ⟨hpos_eq.le, by omega⟩
      by_cases h1 : s₁.pos = 1
      · have h2 : s₂.pos = 1 := hpos_eq.symm.trans h1
        simp only [eq_true h1, eq_true h2, ↓reduceIte, ↓reduceDIte]
        have hwrap : stepAbsorbNWith M lam mu q x₂ n
            ⟨s₂.total, s₂.total, s₂.pos_ge.trans s₂.pos_le, le_rfl, s₂.total_le⟩ ≤
            stepAbsorbNWith M lam mu q x₁ n
            ⟨s₁.total, s₁.total, s₁.pos_ge.trans s₁.pos_le, le_rfl, s₁.total_le⟩ :=
          ih hx hjoin1 hjoin2 ⟨htot, by dsimp; omega⟩
        have hdiv : (lam * (p₂ * (if h : s₂.total < M then
              stepAbsorbNWith M lam mu q x₂ n
                ⟨s₂.pos, s₂.total + 1, s₂.pos_ge, s₂.pos_le.trans (Nat.le_succ _), h⟩ else 0) +
            (1 - p₂) * stepAbsorbNWith M lam mu q x₂ n s₂) +
            mu * (1 - q) * stepAbsorbNWith M lam mu q x₂ n
              ⟨s₂.total, s₂.total, s₂.pos_ge.trans s₂.pos_le, le_rfl, s₂.total_le⟩) /
            (lam + mu) ≤
            (lam * (p₁ * (if h : s₁.total < M then
              stepAbsorbNWith M lam mu q x₁ n
                ⟨s₁.pos, s₁.total + 1, s₁.pos_ge, s₁.pos_le.trans (Nat.le_succ _), h⟩ else 0) +
            (1 - p₁) * stepAbsorbNWith M lam mu q x₁ n s₁) +
            mu * (1 - q) * stepAbsorbNWith M lam mu q x₁ n
              ⟨s₁.total, s₁.total, s₁.pos_ge.trans s₁.pos_le, le_rfl, s₁.total_le⟩) /
            (lam + mu) := by
          refine div_le_div_of_nonneg_right ?_ hden_pos.le
          nlinarith [mul_le_mul_of_nonneg_left harr hlam, mul_nonneg hmu.le hq']
        linarith
      · have h2 : s₂.pos ≠ 1 := fun h ↦ h1 (hpos_eq.trans h)
        simp only [eq_false h1, eq_false h2, ↓reduceIte, ↓reduceDIte, zero_add]
        have hdn1 : stepAbsorbNWith M lam mu q x₂ n
            ⟨s₂.pos - 1, s₂.total - 1, by have := s₂.pos_ge; omega,
              by have := s₂.pos_le; omega,
              by have := s₂.pos_ge; have := s₂.pos_le; have := s₂.total_le; omega⟩ ≤
            stepAbsorbNWith M lam mu q x₁ n
            ⟨s₁.pos - 1, s₁.total - 1, by have := s₁.pos_ge; omega,
              by have := s₁.pos_le; omega,
              by have := s₁.pos_ge; have := s₁.pos_le; have := s₁.total_le; omega⟩ :=
          ih hx hjoin1 hjoin2
            ⟨by dsimp; omega, by have := s₁.pos_le; have := s₂.pos_le; dsimp; omega⟩
        have hdn2 : stepAbsorbNWith M lam mu q x₂ n
            ⟨s₂.pos - 1, s₂.total, by have := s₂.pos_ge; omega,
              by have := s₂.pos_ge; have := s₂.pos_le; omega, s₂.total_le⟩ ≤
            stepAbsorbNWith M lam mu q x₁ n
            ⟨s₁.pos - 1, s₁.total, by have := s₁.pos_ge; omega,
              by have := s₁.pos_ge; have := s₁.pos_le; omega, s₁.total_le⟩ :=
          ih hx hjoin1 hjoin2
            ⟨by dsimp; omega, by have := s₁.pos_le; have := s₂.pos_le; dsimp; omega⟩
        refine div_le_div_of_nonneg_right ?_ hden_pos.le
        nlinarith [mul_le_mul_of_nonneg_left harr hlam, mul_nonneg hmu.le hq0,
          mul_nonneg hmu.le hq']
    · refine (le_trans ?_ (hmono1 s₁))
      have hne1 : s₂.pos ≠ 1 := by have := s₁.pos_ge; omega
      rw [stepAbsorbNWith_succ hpos hjoin2,
        sum_feedbackTransProbNWith_mul lam mu q 0 x₂ hjoin2 _ s₂]
      simp only [hne1, ↓reduceIte, ↓reduceDIte, zero_add, add_zero]
      let p₂ := feedbackJoinProb x₂ (s₂.total + 1 : ℤ)
      have hp2_0 : 0 ≤ p₂ := feedbackJoinProb_nonneg x₂ _
      have hp2_1 : p₂ ≤ 1 := feedbackJoinProb_le_one x₂ _
      have harr_le : p₂ * (if h : s₂.total < M then
            stepAbsorbNWith M lam mu q x₂ n
              ⟨s₂.pos, s₂.total + 1, s₂.pos_ge, s₂.pos_le.trans (Nat.le_succ _), h⟩ else 0) +
          (1 - p₂) * stepAbsorbNWith M lam mu q x₂ n s₂ ≤
          stepAbsorbNWith M lam mu q x₁ n s₁ := by
        by_cases hlt2 : s₂.total < M
        · simp only [hlt2, ↓reduceDIte]
          have hup := ih hx hjoin1 hjoin2 (s₁ := s₁)
            (s₂ := ⟨s₂.pos, s₂.total + 1, s₂.pos_ge, s₂.pos_le.trans (Nat.le_succ _), hlt2⟩)
            ⟨hpos_lt.le, by dsimp; have := hrel.2; omega⟩
          have hst := ih hx hjoin1 hjoin2 ⟨hpos_lt.le, hrel.2⟩
          nlinarith [hp2_0, sub_nonneg.mpr hp2_1, sub_nonneg.mpr hup, sub_nonneg.mpr hst]
        · have htot2 : s₂.total = M := le_antisymm s₂.total_le (not_lt.mp hlt2)
          have hp2_z : p₂ = 0 := by simpa [p₂, htot2] using hjoin2
          rw [hp2_z, zero_mul, zero_add, sub_zero, one_mul]
          exact ih hx hjoin1 hjoin2 ⟨hpos_lt.le, hrel.2⟩
      have hdn1 := ih hx hjoin1 hjoin2 (s₁ := s₁)
        (s₂ := ⟨s₂.pos - 1, s₂.total - 1, by have := s₂.pos_ge; omega,
          by have := s₂.pos_le; omega,
          by have := s₂.pos_ge; have := s₂.pos_le; have := s₂.total_le; omega⟩)
        ⟨by dsimp; omega, by dsimp; have := s₂.pos_ge; have := s₂.pos_le; have := hrel.2; omega⟩
      have hdn2 := ih hx hjoin1 hjoin2 (s₁ := s₁)
        (s₂ := ⟨s₂.pos - 1, s₂.total, by have := s₂.pos_ge; omega,
          by have := s₂.pos_ge; have := s₂.pos_le; omega, s₂.total_le⟩)
        ⟨by dsimp; omega,
          by dsimp; have := s₂.pos_ge; have := s₂.pos_le;
             have := hrel.2; omega⟩
      rw [div_le_iff₀ hden_pos]
      nlinarith [mul_le_mul_of_nonneg_left harr_le hlam, mul_nonneg hmu.le hq0,
        mul_nonneg hmu.le hq', hnn1 s₁]

theorem feedbackSojournCDFWith_anti_of_rel_of_le {M : ℕ} {lam mu q x₁ x₂ w : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hx : x₁ ≤ x₂)
    (hjoin1 : feedbackJoinProb x₁ (M + 1 : ℤ) = 0)
    (hjoin2 : feedbackJoinProb x₂ (M + 1 : ℤ) = 0)
    {s₁ s₂ : FeedbackTransient M} (hrel : FeedbackPreorder s₁ s₂) :
    feedbackSojournCDFWith M lam mu q x₂ w s₂ ≤
      feedbackSojournCDFWith M lam mu q x₁ w s₁ := by
  rw [feedbackSojournCDFWith_def, feedbackSojournCDFWith_def]
  split_ifs with hw
  · have hpos : lam + mu ≠ 0 := by linarith
    suffices hsurv : feedbackSurvivalVecWith M lam mu q x₁ w s₁ ≤
        feedbackSurvivalVecWith M lam mu q x₂ w s₂ by linarith
    have hcoeff_nn : ∀ n : ℕ,
        0 ≤ Real.exp (-((lam + mu) * w)) * (((lam + mu) * w) ^ n / (n.factorial : ℝ)) := fun n ↦
      mul_nonneg (Real.exp_pos _).le
        (div_nonneg (pow_nonneg (mul_nonneg (by linarith) hw) n) (Nat.cast_nonneg _))
    rw [feedbackSurvivalVecWith_def, feedbackSurvivalVecWith_def]
    refine hasSum_le (fun n ↦ ?_)
      (hasSum_exp_smul_mulVec_feedbackSubGenN hpos w _ s₁)
      (hasSum_exp_smul_mulVec_feedbackSubGenN hpos w _ s₂)
    refine mul_le_mul_of_nonneg_left ?_ (hcoeff_nn n)
    have habs := stepAbsorbNWith_anti_of_rel_of_le hlam hmu hq0 hq1 hx hjoin1 hjoin2 n hrel
    dsimp only [stepAbsorbNWith, stepSurvivalNWith] at habs
    linarith
  · exact le_rfl

/-- Antitonicity of $\phi_i^{(x)}(\Xi)$ in the joining position $i \ge 1$. -/
theorem feedbackDeadlineProb_diag_antitone {lam mu q x Xi : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hx : 0 ≤ x)
    {i₁ i₂ : ℕ} (hi1 : 1 ≤ i₁) (hle : i₁ ≤ i₂) :
    feedbackDeadlineProb lam mu q x Xi i₂ ≤ feedbackDeadlineProb lam mu q x Xi i₁ := by
  rw [feedbackDeadlineProb_def, feedbackDeadlineProb_def, feedbackSojournCDF_def,
    feedbackSojournCDF_def]
  by_cases hi2 : i₂ ≤ feedbackCutoff x
  · have hi1' : i₁ ≤ feedbackCutoff x := hle.trans hi2
    have h1 : 1 ≤ i₁ ∧ i₁ ≤ i₁ ∧ i₁ ≤ feedbackCutoff x := ⟨hi1, le_rfl, hi1'⟩
    have h2 : 1 ≤ i₂ ∧ i₂ ≤ i₂ ∧ i₂ ≤ feedbackCutoff x := ⟨hi1.trans hle, le_rfl, hi2⟩
    simp only [h1, h2]
    exact feedbackSojournCDFWith_anti_of_rel_of_le hlam hmu hq0 hq1 le_rfl
      (feedbackJoinProb_add_one_eq_zero_of_le hx le_rfl)
      (feedbackJoinProb_add_one_eq_zero_of_le hx le_rfl)
      ⟨hle, by dsimp; omega⟩
  · have h2 : ¬(1 ≤ i₂ ∧ i₂ ≤ i₂ ∧ i₂ ≤ feedbackCutoff x) := fun h ↦ hi2 h.2.2
    simp only [h2, ↓reduceDIte]
    split_ifs with h1
    · exact feedbackSojournCDFWith_nonneg hlam hmu hq0 hq1
        (feedbackJoinProb_add_one_eq_zero_of_le hx le_rfl) Xi _
    · exact le_rfl

/-- Antitonicity of $\phi_i^{(x)}(\Xi)$ in the population threshold $x \ge 0$ for all admissible
joining positions $1 \le i \le \lfloor x_1 \rfloor + 1$. -/
theorem feedbackDeadlineProb_anti_threshold {lam mu q x₁ x₂ Xi : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hx1 : 0 ≤ x₁) (hx : x₁ ≤ x₂) {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ feedbackCutoff x₁) :
    feedbackDeadlineProb lam mu q x₂ Xi i ≤ feedbackDeadlineProb lam mu q x₁ Xi i := by
  rw [feedbackDeadlineProb_def, feedbackDeadlineProb_def, feedbackSojournCDF_def,
    feedbackSojournCDF_def]
  have hx2 : 0 ≤ x₂ := hx1.trans hx
  have hcut : feedbackCutoff x₁ ≤ feedbackCutoff x₂ := by
    rw [feedbackCutoff_def, feedbackCutoff_def]
    exact Nat.add_le_add_right (Nat.floor_mono hx) 1
  have h1 : 1 ≤ i ∧ i ≤ i ∧ i ≤ feedbackCutoff x₁ := ⟨hi1, le_rfl, hi⟩
  have h2 : 1 ≤ i ∧ i ≤ i ∧ i ≤ feedbackCutoff x₂ := ⟨hi1, le_rfl, hi.trans hcut⟩
  rw [dite_eq_left h1, dite_eq_left h2,
    feedbackSojournCDFWith_eq_of_le hcut (by linarith)
      (feedbackJoinProb_add_one_eq_zero_of_le hx1 le_rfl)
      (feedbackJoinProb_add_one_eq_zero_of_le hx1 hcut)]
  exact feedbackSojournCDFWith_anti_of_rel_of_le hlam hmu hq0 hq1 hx
    (feedbackJoinProb_add_one_eq_zero_of_le hx1 hcut)
    (feedbackJoinProb_add_one_eq_zero_of_le hx2 le_rfl)
    ⟨le_rfl, le_rfl⟩

lemma feedbackDeadlineProb_one_eq_of_le_one {lam mu q x Xi : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (_hq0 : 0 ≤ q) (_hq1 : q ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    feedbackDeadlineProb lam mu q x Xi 1 = feedbackDeadlineProb lam mu q 0 Xi 1 := by
  have hcutx : 1 ≤ feedbackCutoff x := by simp [feedbackCutoff_def]
  have hjoin_x2 : feedbackJoinProb x ((1 : ℤ) + 1) = 0 := by
    rcases hx1.lt_or_eq with hlt | rfl
    · have hfl : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using hx0, by simpa using hlt⟩
      exact feedbackJoinProb_of_add_two_le x (by omega)
    · rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by simp, feedbackJoinProb_natCast_eq]
      simp
  have hjoin_02 : feedbackJoinProb 0 ((1 : ℤ) + 1) = 0 :=
    feedbackJoinProb_of_add_two_le 0 (by simp)
  have hmat : feedbackSubGenN 1 lam mu q x = feedbackSubGenN 1 lam mu q 0 := by
    ext a b
    have ha : a.total = 1 := by have := a.pos_ge; have := a.pos_le; have := a.total_le; omega
    rw [feedbackSubGenN_def, feedbackSubGenN_def, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.sub_apply, feedbackTransProbNWith_def, feedbackTransProbNWith_def]
    simp only [ha, Nat.cast_one, hjoin_x2, hjoin_02]
  have hx_cond : 1 ≤ 1 ∧ 1 ≤ 1 ∧ 1 ≤ feedbackCutoff x := ⟨le_rfl, le_rfl, hcutx⟩
  have h0_cond : 1 ≤ 1 ∧ 1 ≤ 1 ∧ 1 ≤ feedbackCutoff 0 :=
    ⟨le_rfl, le_rfl, by simp [feedbackCutoff_def]⟩
  rw [feedbackDeadlineProb_def, feedbackDeadlineProb_def, feedbackSojournCDF_def,
    feedbackSojournCDF_def, dite_eq_left hx_cond, dite_eq_left h0_cond]
  have hlhs : feedbackSojournCDFWith (feedbackCutoff x) lam mu q x Xi
      ⟨1, 1, le_rfl, le_rfl, hx_cond.2.2⟩ =
      feedbackSojournCDFWith 1 lam mu q x Xi ⟨1, 1, le_rfl, le_rfl, le_rfl⟩ :=
    (feedbackSojournCDFWith_eq_of_le hcutx (by linarith)
      (by simpa using hjoin_x2)
      (feedbackJoinProb_add_one_eq_zero_of_le hx0 le_rfl)
      ⟨1, 1, le_rfl, le_rfl, le_rfl⟩).symm
  have hrhs : feedbackSojournCDFWith (feedbackCutoff 0) lam mu q 0 Xi
      ⟨1, 1, le_rfl, le_rfl, h0_cond.2.2⟩ =
      feedbackSojournCDFWith 1 lam mu q 0 Xi ⟨1, 1, le_rfl, le_rfl, le_rfl⟩ :=
    (feedbackSojournCDFWith_eq_of_le (by simp [feedbackCutoff_def] : 1 ≤ feedbackCutoff 0)
      (by linarith) (by simp)
      (feedbackJoinProb_add_one_eq_zero_of_le le_rfl le_rfl)
      ⟨1, 1, le_rfl, le_rfl, le_rfl⟩).symm
  rw [hlhs, hrhs, feedbackSojournCDFWith_def, feedbackSojournCDFWith_def,
    feedbackSurvivalVecWith_def, feedbackSurvivalVecWith_def, hmat]

end DiscreteAbsorptionAndDominance

/-! ### 3. Interval Continuity and Strict Decrease on $[m, m + 1]$ -/

section IntervalContinuityAndStrictDecrease

private lemma feedbackJoinProb_succ_eq_sub_Icc {m : ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc (m : ℝ) (m + 1 : ℝ)) :
    feedbackJoinProb x ((m : ℤ) + 1) = x - (m : ℝ) := by
  rcases hx.2.lt_or_eq with hlt | rfl
  · have hfl : ⌊x⌋ = (m : ℤ) := Int.floor_eq_iff.mpr ⟨hx.1, by exact_mod_cast hlt⟩
    simpa [hfl] using feedbackJoinProb_floor_add_one x
  · rw [show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring, feedbackJoinProb_natCast_eq]
    simp only [show (m : ℤ) + 1 ≤ ((m + 1 : ℕ) : ℤ) by omega, ↓reduceIte]
    push_cast; ring

private lemma feedbackDeadlineProb_eq_sojournCDFWith_Icc {m : ℕ} (hm : 1 ≤ m)
    {lam mu q x Xi : ℝ} (hpos : lam + mu ≠ 0)
    (hx : x ∈ Set.Icc (m : ℝ) (m + 1 : ℝ)) :
    feedbackDeadlineProb lam mu q x Xi (m + 1) =
      feedbackSojournCDFWith (m + 1) lam mu q x Xi
        ⟨m + 1, m + 1, by omega, le_rfl, le_rfl⟩ := by
  have hx0 : 0 ≤ x := (Nat.cast_nonneg m).trans hx.1
  have hcut : m + 1 ≤ feedbackCutoff x := by
    rw [feedbackCutoff_def]
    exact Nat.add_le_add_right ((Nat.le_floor_iff hx0).mpr hx.1) 1
  have hj_m1 : feedbackJoinProb x (((m + 1 : ℕ) : ℤ) + 1) = 0 :=
    feedbackJoinProb_add_two_zero_of_mem_Icc hx
  have hcond : 1 ≤ m + 1 ∧ m + 1 ≤ m + 1 ∧ m + 1 ≤ feedbackCutoff x := ⟨by omega, le_rfl, hcut⟩
  rw [feedbackDeadlineProb_def, feedbackSojournCDF_def, dite_eq_left hcond,
    feedbackSojournCDFWith_eq_of_le hcut hpos hj_m1
      (feedbackJoinProb_add_one_eq_zero_of_le hx0 le_rfl)]

/-- Continuity of $x \mapsto \phi_{m+1}^{(x)}(\Xi)$ on $[m, m + 1]$ for every $m \ge 1$. -/
theorem continuousOn_feedbackDeadlineProb_Icc {m : ℕ} (hm : 1 ≤ m)
    {lam mu q Xi : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hXi : 0 ≤ Xi) :
    ContinuousOn (fun x : ℝ ↦ feedbackDeadlineProb lam mu q x Xi (m + 1))
      (Set.Icc (m : ℝ) (m + 1 : ℝ)) := by
  let M := m + 1
  let s : FeedbackTransient M := ⟨m + 1, m + 1, by omega, le_rfl, le_rfl⟩
  have hpos : lam + mu ≠ 0 := by linarith
  have heq : Set.EqOn (fun x : ℝ ↦ feedbackDeadlineProb lam mu q x Xi (m + 1))
      (fun x : ℝ ↦ 1 - feedbackSurvivalVecWith M lam mu q x Xi s)
      (Set.Icc (m : ℝ) (m + 1 : ℝ)) := fun x hx ↦ by
    dsimp only
    rw [feedbackDeadlineProb_eq_sojournCDFWith_Icc hm hpos hx, feedbackSojournCDFWith_def,
      ite_eq_left hXi]
  refine ContinuousOn.congr ?_ heq
  refine continuousOn_const.sub ?_
  have hstep_cont : ∀ n : ℕ, ∀ u : FeedbackTransient M,
      ContinuousOn (fun x : ℝ ↦ stepSurvivalNWith M lam mu q x n u)
        (Set.Icc (m : ℝ) (m + 1 : ℝ)) := by
    intro n
    induction n with
    | zero =>
      intro u
      simpa [stepSurvivalNWith_zero] using continuousOn_const
    | succ n ih =>
      intro u
      have hrew : Set.EqOn (fun x : ℝ ↦ stepSurvivalNWith M lam mu q x (n + 1) u)
          (fun x : ℝ ↦
            (lam * (feedbackJoinProb x (u.total + 1 : ℤ) *
              (if h : u.total < M then
                stepSurvivalNWith M lam mu q x n
                  ⟨u.pos, u.total + 1, u.pos_ge, u.pos_le.trans (Nat.le_succ _), h⟩ else 0) +
              (1 - feedbackJoinProb x (u.total + 1 : ℤ)) *
                stepSurvivalNWith M lam mu q x n u) +
              (if hu1 : u.pos = 1 then
                mu * (1 - q) * stepSurvivalNWith M lam mu q x n
                  ⟨u.total, u.total, u.pos_ge.trans u.pos_le, le_rfl, u.total_le⟩
              else
                mu * q * stepSurvivalNWith M lam mu q x n
                  ⟨u.pos - 1, u.total - 1, by have := u.pos_ge; omega,
                    by have := u.pos_le; omega,
                    by have := u.pos_ge; have := u.pos_le; have := u.total_le; omega⟩ +
                mu * (1 - q) * stepSurvivalNWith M lam mu q x n
                  ⟨u.pos - 1, u.total, by have := u.pos_ge; omega,
                    by have := u.pos_ge; have := u.pos_le; omega, u.total_le⟩)) /
              (lam + mu))
          (Set.Icc (m : ℝ) (m + 1 : ℝ)) := fun x hx ↦ by
        dsimp only
        rw [stepSurvivalNWith_succ,
          sum_feedbackTransProbNWith_mul lam mu q 0 x
            (feedbackJoinProb_add_two_zero_of_mem_Icc hx) _ u]
        simp only [add_zero]
        rfl
      refine ContinuousOn.congr ?_ hrew
      have hp_cont : ContinuousOn (fun x : ℝ ↦ feedbackJoinProb x (u.total + 1 : ℤ))
          (Set.Icc (m : ℝ) (m + 1 : ℝ)) := by
        by_cases hlt : u.total < m
        · have heq1 : Set.EqOn (fun x : ℝ ↦ feedbackJoinProb x (u.total + 1 : ℤ))
              (fun _ ↦ (1 : ℝ)) (Set.Icc (m : ℝ) (m + 1 : ℝ)) := fun x hx ↦ by
            dsimp only
            have hle_fl : (u.total + 1 : ℤ) ≤ ⌊x⌋ := by
              have : (m : ℤ) ≤ ⌊x⌋ := (Int.le_floor).mpr hx.1
              omega
            rw [feedbackJoinProb_def, ite_eq_left hle_fl]
          exact continuousOn_const.congr heq1
        · by_cases heqm : u.total = m
          · have heq2 : Set.EqOn (fun x : ℝ ↦ feedbackJoinProb x (u.total + 1 : ℤ))
                (fun x : ℝ ↦ x - (m : ℝ)) (Set.Icc (m : ℝ) (m + 1 : ℝ)) := fun x hx ↦ by
              simpa [heqm] using feedbackJoinProb_succ_eq_sub_Icc hx
            exact (continuousOn_id.sub continuousOn_const).congr heq2
          · have htot : u.total = m + 1 := by have := u.total_le; dsimp [M] at this; omega
            have heq0 : Set.EqOn (fun x : ℝ ↦ feedbackJoinProb x (u.total + 1 : ℤ))
                (fun _ ↦ (0 : ℝ)) (Set.Icc (m : ℝ) (m + 1 : ℝ)) := fun x hx ↦ by
              simpa [htot] using feedbackJoinProb_add_two_zero_of_mem_Icc hx
            exact continuousOn_const.congr heq0
      refine ContinuousOn.div_const ?_ _
      refine (continuousOn_const.mul ((hp_cont.mul ?_).add
        ((continuousOn_const.sub hp_cont).mul (ih u)))).add ?_
      · split_ifs
        · exact ih _
        · exact continuousOn_const
      · split_ifs
        · exact continuousOn_const.mul (ih _)
        · exact (continuousOn_const.mul (ih _)).add (continuousOn_const.mul (ih _))
  let c : ℕ → ℝ := fun n ↦
    Real.exp (-((lam + mu) * Xi)) * (((lam + mu) * Xi) ^ n / (n.factorial : ℝ))
  have hc_nn : ∀ n : ℕ, 0 ≤ c n := fun n ↦
    mul_nonneg (Real.exp_pos _).le
      (div_nonneg (pow_nonneg (mul_nonneg (by linarith) hXi) n) (Nat.cast_nonneg _))
  have hc_summ : Summable c := by
    have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((lam + mu) * Xi)).mul_left
      (Real.exp (-((lam + mu) * Xi)))
    exact (h.congr_fun fun n ↦ by simp only [c, smul_eq_mul]; ring).summable
  have htsum_eq : Set.EqOn (fun x : ℝ ↦ feedbackSurvivalVecWith M lam mu q x Xi s)
      (fun x : ℝ ↦ ∑' n : ℕ, c n * stepSurvivalNWith M lam mu q x n s)
      (Set.Icc (m : ℝ) (m + 1 : ℝ)) := fun x _ ↦ by
    dsimp only
    rw [feedbackSurvivalVecWith_def]
    exact (hasSum_exp_smul_mulVec_feedbackSubGenN hpos Xi _ s).tsum_eq.symm
  refine ContinuousOn.congr ?_ htsum_eq
  refine continuousOn_tsum (fun n ↦ continuousOn_const.mul (hstep_cont n s)) hc_summ
    fun n x hx ↦ ?_
  have hj := feedbackJoinProb_add_two_zero_of_mem_Icc hx
  have h0 := stepSurvivalNWith_nonneg (M := M) (x := x) hlam.le hmu.le hq0 hq1 n s
  have h1 := stepSurvivalNWith_le_one (M := M) (x := x) hlam.le hmu hq0 hq1 hj n s
  rw [Real.norm_of_nonneg (mul_nonneg (hc_nn n) h0)]
  exact mul_le_of_le_one_right (hc_nn n) h1

private lemma stepAbsorbNWith_two_one_two_lt_one_one {M : ℕ} (hM : 2 ≤ M)
    {lam mu q x : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q < 1)
    (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0) :
    stepAbsorbNWith M lam mu q x 2 ⟨1, 2, le_rfl, by omega, hM⟩ <
      stepAbsorbNWith M lam mu q x 2 ⟨1, 1, le_rfl, le_rfl, by omega⟩ := by
  have hpos : lam + mu ≠ 0 := by linarith
  have hden : 0 < lam + mu := by linarith
  have hu1 : ∀ u : FeedbackTransient M,
      stepAbsorbNWith M lam mu q x 1 u = if u.pos = 1 then mu * q / (lam + mu) else 0 := fun u ↦ by
    rw [stepAbsorbNWith_succ hpos hjoin]
    simp [stepAbsorbNWith_zero]
  let s11 : FeedbackTransient M := ⟨1, 1, le_rfl, le_rfl, by omega⟩
  let s12 : FeedbackTransient M := ⟨1, 2, le_rfl, by omega, hM⟩
  have hs11_lt : s11.total < M := by dsimp [s11]; omega
  have hs11 : stepAbsorbNWith M lam mu q x 2 s11 =
      mu * q / (lam + mu) +
        (lam * (mu * q / (lam + mu)) + mu * (1 - q) * (mu * q / (lam + mu))) / (lam + mu) := by
    rw [stepAbsorbNWith_succ hpos hjoin 1 s11,
      sum_feedbackTransProbNWith_mul lam mu q 0 x hjoin _ s11]
    simp [s11, hs11_lt, hu1]
    ring
  have hs12 : stepAbsorbNWith M lam mu q x 2 s12 =
      mu * q / (lam + mu) + (lam * (mu * q / (lam + mu))) / (lam + mu) := by
    by_cases hlt : s12.total < M
    · rw [stepAbsorbNWith_succ hpos hjoin 1 s12,
        sum_feedbackTransProbNWith_mul lam mu q 0 x hjoin _ s12]
      simp [s12, hlt, hu1]
      ring
    · have hM2 : M = 2 := by dsimp [s12] at hlt; omega
      have hj3 : feedbackJoinProb x (3 : ℤ) = 0 := by simpa [hM2] using hjoin
      rw [stepAbsorbNWith_succ hpos hjoin 1 s12,
        sum_feedbackTransProbNWith_mul lam mu q 0 x hjoin _ s12]
      simp [s12, hlt, hu1, hj3]
  change stepAbsorbNWith M lam mu q x 2 s12 < stepAbsorbNWith M lam mu q x 2 s11
  rw [hs11, hs12]
  have hdiff :
      (mu * q / (lam + mu) +
        (lam * (mu * q / (lam + mu)) + mu * (1 - q) * (mu * q / (lam + mu))) / (lam + mu)) -
      (mu * q / (lam + mu) + (lam * (mu * q / (lam + mu))) / (lam + mu)) =
      (mu * (1 - q) * (mu * q)) / (lam + mu) ^ 2 := by
    field_simp [hden.ne']; ring
  have hpos_diff : 0 < (mu * (1 - q) * (mu * q)) / (lam + mu) ^ 2 :=
    div_pos (mul_pos (mul_pos hmu (sub_pos.mpr hq1)) (mul_pos hmu hq0)) (sq_pos_of_pos hden)
  linarith

private lemma stepAbsorbNWith_diag_succ_lt_diag {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m)
    {lam mu q x : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q < 1)
    (hjoin : feedbackJoinProb x (((m + 1 : ℕ) : ℤ) + 1) = 0) :
    stepAbsorbNWith (m + 1) lam mu q x (r + 1) ⟨r, r + 1, hr1, Nat.le_succ r, by omega⟩ <
      stepAbsorbNWith (m + 1) lam mu q x (r + 1) ⟨r, r, hr1, le_rfl, by omega⟩ := by
  let M := m + 1
  have hpos : lam + mu ≠ 0 := by linarith
  have hden : 0 < lam + mu := by linarith
  have hq' : 0 ≤ 1 - q := sub_nonneg.mpr hq1.le
  induction r with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      exact stepAbsorbNWith_two_one_two_lt_one_one (by omega) hlam hmu hq0 hq1 hjoin
    | succ r =>
      have hprev := ih (by omega) (by omega)
      let a : FeedbackTransient M := ⟨r + 2, r + 2, by omega, le_rfl, by omega⟩
      let b : FeedbackTransient M := ⟨r + 2, r + 3, by omega, Nat.le_succ _, by omega⟩
      have hne1_a : a.pos ≠ 1 := by dsimp [a]; omega
      have hne1_b : b.pos ≠ 1 := by dsimp [b]; omega
      rw [stepAbsorbNWith_succ hpos hjoin (r + 2) b, stepAbsorbNWith_succ hpos hjoin (r + 2) a,
        sum_feedbackTransProbNWith_mul lam mu q 0 x hjoin _ b,
        sum_feedbackTransProbNWith_mul lam mu q 0 x hjoin _ a]
      simp only [hne1_b, hne1_a, ↓reduceIte, ↓reduceDIte, zero_add, add_zero]
      have hanti : ∀ u v : FeedbackTransient M, FeedbackPreorder u v →
          stepAbsorbNWith M lam mu q x (r + 2) v ≤ stepAbsorbNWith M lam mu q x (r + 2) u :=
        fun u v huv ↦ stepAbsorbNWith_anti_of_rel_of_le hlam hmu hq0.le hq1.le le_rfl hjoin hjoin
          (r + 2) huv
      let pb := feedbackJoinProb x (b.total + 1 : ℤ)
      let pa := feedbackJoinProb x (a.total + 1 : ℤ)
      have hpb0 : 0 ≤ pb := feedbackJoinProb_nonneg x _
      have hpb1 : pb ≤ 1 := feedbackJoinProb_le_one x _
      have hpa0 : 0 ≤ pa := feedbackJoinProb_nonneg x _
      have hpa1 : pa ≤ 1 := feedbackJoinProb_le_one x _
      have harr : pb * (if h : b.total < M then
            stepAbsorbNWith M lam mu q x (r + 2)
              ⟨b.pos, b.total + 1, b.pos_ge, b.pos_le.trans (Nat.le_succ _), h⟩ else 0) +
          (1 - pb) * stepAbsorbNWith M lam mu q x (r + 2) b ≤
          pa * (if h : a.total < M then
            stepAbsorbNWith M lam mu q x (r + 2)
              ⟨a.pos, a.total + 1, a.pos_ge, a.pos_le.trans (Nat.le_succ _), h⟩ else 0) +
          (1 - pa) * stepAbsorbNWith M lam mu q x (r + 2) a := by
        have hlt_a : a.total < M := by dsimp [a, M]; omega
        simp only [hlt_a, ↓reduceDIte]
        by_cases hlt_b : b.total < M
        · simp only [hlt_b, ↓reduceDIte]
          have h1 := hanti b ⟨b.pos, b.total + 1, b.pos_ge, b.pos_le.trans (Nat.le_succ _), hlt_b⟩
            ⟨le_rfl, by dsimp [b]; omega⟩
          have h2 := hanti a b ⟨le_rfl, by dsimp [a, b]; omega⟩
          nlinarith [hpb0, sub_nonneg.mpr hpb1, hpa0, sub_nonneg.mpr hpa1]
        · have htot_b : b.total = M := le_antisymm b.total_le (not_lt.mp hlt_b)
          have hjoinM : feedbackJoinProb x (M + 1 : ℤ) = 0 := hjoin
          have hpbz : pb = 0 := by simpa [pb, htot_b] using hjoinM
          simp only [hlt_b, ↓reduceDIte, hpbz, zero_mul, zero_add, sub_zero, one_mul]
          have h2 := hanti a b ⟨le_rfl, by dsimp [a, b]; omega⟩
          nlinarith [hpa0, sub_nonneg.mpr hpa1]
      have hdn2 : stepAbsorbNWith M lam mu q x (r + 2)
          ⟨b.pos - 1, b.total, by have := b.pos_ge; omega, by have := b.pos_le; omega,
            b.total_le⟩ ≤
          stepAbsorbNWith M lam mu q x (r + 2)
          ⟨a.pos - 1, a.total, by have := a.pos_ge; omega, by have := a.pos_le; omega,
            a.total_le⟩ :=
        hanti _ _ ⟨by dsimp [a, b]; omega, by dsimp [a, b]; omega⟩
      have hdn1_a : (⟨a.pos - 1, a.total - 1, by have := a.pos_ge; omega,
          by have := a.pos_le; omega, by have := a.total_le; omega⟩ : FeedbackTransient M) =
          ⟨r + 1, r + 1, by omega, le_rfl, by omega⟩ := rfl
      have hdn1_b : (⟨b.pos - 1, b.total - 1, by have := b.pos_ge; omega,
          by have := b.pos_le; omega, by have := b.total_le; omega⟩ : FeedbackTransient M) =
          ⟨r + 1, r + 2, by omega, Nat.le_succ _, by omega⟩ := rfl
      rw [hdn1_a, hdn1_b]
      refine div_lt_div_of_pos_right ?_ hden
      nlinarith [mul_le_mul_of_nonneg_left harr hlam, mul_pos hmu hq0, mul_nonneg hmu.le hq']

private lemma stepAbsorbNWith_m_add_two_lt {m : ℕ} (hm : 1 ≤ m)
    {lam mu q x₁ x₂ : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q < 1)
    (hx₁ : x₁ ∈ Set.Icc (m : ℝ) (m + 1 : ℝ))
    (hx₂ : x₂ ∈ Set.Icc (m : ℝ) (m + 1 : ℝ)) (hlt : x₁ < x₂) :
    stepAbsorbNWith (m + 1) lam mu q x₂ (m + 2) ⟨m, m, hm, le_rfl, Nat.le_succ m⟩ <
      stepAbsorbNWith (m + 1) lam mu q x₁ (m + 2) ⟨m, m, hm, le_rfl, Nat.le_succ m⟩ := by
  let M := m + 1
  have hpos : lam + mu ≠ 0 := by linarith
  have hden : 0 < lam + mu := by linarith
  have hq' : 0 ≤ 1 - q := sub_nonneg.mpr hq1.le
  have hj1 := feedbackJoinProb_add_two_zero_of_mem_Icc hx₁
  have hj2 := feedbackJoinProb_add_two_zero_of_mem_Icc hx₂
  let sm : FeedbackTransient M := ⟨m, m, hm, le_rfl, Nat.le_succ m⟩
  let sm1 : FeedbackTransient M := ⟨m, m + 1, hm, Nat.le_succ m, le_rfl⟩
  have hsm_lt : sm.total < m + 1 := Nat.lt_succ_self m
  rw [stepAbsorbNWith_succ hpos hj2 (m + 1) sm, stepAbsorbNWith_succ hpos hj1 (m + 1) sm,
    sum_feedbackTransProbNWith_mul lam mu q 0 x₂ hj2 _ sm,
    sum_feedbackTransProbNWith_mul lam mu q 0 x₁ hj1 _ sm]
  simp only [add_zero, hsm_lt, ↓reduceDIte]
  have hp1 : feedbackJoinProb x₁ (sm.total + 1 : ℤ) = x₁ - (m : ℝ) :=
    feedbackJoinProb_succ_eq_sub_Icc hx₁
  have hp2 : feedbackJoinProb x₂ (sm.total + 1 : ℤ) = x₂ - (m : ℝ) :=
    feedbackJoinProb_succ_eq_sub_Icc hx₂
  rw [hp1, hp2]
  have h1_sm1 : stepAbsorbNWith M lam mu q x₂ (m + 1) sm1 ≤
      stepAbsorbNWith M lam mu q x₁ (m + 1) sm1 :=
    stepAbsorbNWith_anti_of_rel_of_le hlam.le hmu hq0.le hq1.le hlt.le hj1 hj2 (m + 1)
      ⟨le_rfl, le_rfl⟩
  have h1_sm : stepAbsorbNWith M lam mu q x₂ (m + 1) sm ≤
      stepAbsorbNWith M lam mu q x₁ (m + 1) sm :=
    stepAbsorbNWith_anti_of_rel_of_le hlam.le hmu hq0.le hq1.le hlt.le hj1 hj2 (m + 1)
      ⟨le_rfl, le_rfl⟩
  have hgap : stepAbsorbNWith M lam mu q x₁ (m + 1) sm1 <
      stepAbsorbNWith M lam mu q x₁ (m + 1) sm :=
    stepAbsorbNWith_diag_succ_lt_diag hm le_rfl hlam.le hmu hq0 hq1 hj1
  have harr : (x₂ - (m : ℝ)) * stepAbsorbNWith M lam mu q x₂ (m + 1) sm1 +
      (1 - (x₂ - (m : ℝ))) * stepAbsorbNWith M lam mu q x₂ (m + 1) sm <
      (x₁ - (m : ℝ)) * stepAbsorbNWith M lam mu q x₁ (m + 1) sm1 +
      (1 - (x₁ - (m : ℝ))) * stepAbsorbNWith M lam mu q x₁ (m + 1) sm := by
    have hx2_0 : 0 ≤ x₂ - (m : ℝ) := sub_nonneg.mpr hx₂.1
    have hx2_1 : 0 ≤ 1 - (x₂ - (m : ℝ)) := by linarith [hx₂.2]
    nlinarith [sub_pos.mpr hlt, sub_pos.mpr hgap]
  by_cases h1 : sm.pos = 1
  · simp only [eq_true h1, ↓reduceIte, ↓reduceDIte]
    have hwrap : stepAbsorbNWith M lam mu q x₂ (m + 1)
        ⟨sm.total, sm.total, sm.pos_ge.trans sm.pos_le, le_rfl, sm.total_le⟩ ≤
        stepAbsorbNWith M lam mu q x₁ (m + 1)
        ⟨sm.total, sm.total, sm.pos_ge.trans sm.pos_le, le_rfl, sm.total_le⟩ :=
      stepAbsorbNWith_anti_of_rel_of_le hlam.le hmu hq0.le hq1.le hlt.le hj1 hj2 (m + 1)
        ⟨le_rfl, le_rfl⟩
    have hdiv : (lam * ((x₂ - (m : ℝ)) * stepAbsorbNWith M lam mu q x₂ (m + 1) sm1 +
          (1 - (x₂ - (m : ℝ))) * stepAbsorbNWith M lam mu q x₂ (m + 1) sm) +
        mu * (1 - q) * stepAbsorbNWith M lam mu q x₂ (m + 1)
          ⟨sm.total, sm.total, sm.pos_ge.trans sm.pos_le, le_rfl, sm.total_le⟩) / (lam + mu) <
        (lam * ((x₁ - (m : ℝ)) * stepAbsorbNWith M lam mu q x₁ (m + 1) sm1 +
          (1 - (x₁ - (m : ℝ))) * stepAbsorbNWith M lam mu q x₁ (m + 1) sm) +
        mu * (1 - q) * stepAbsorbNWith M lam mu q x₁ (m + 1)
          ⟨sm.total, sm.total, sm.pos_ge.trans sm.pos_le, le_rfl, sm.total_le⟩) / (lam + mu) := by
      refine div_lt_div_of_pos_right ?_ hden
      nlinarith [mul_lt_mul_of_pos_left harr hlam, mul_nonneg hmu.le hq']
    linarith
  · simp only [eq_false h1, ↓reduceIte, ↓reduceDIte, zero_add]
    have hdn1 := stepAbsorbNWith_anti_of_rel_of_le (M := M) hlam.le hmu hq0.le hq1.le hlt.le
      hj1 hj2 (m + 1) (s₁ := ⟨sm.pos - 1, sm.total - 1, by have := sm.pos_ge; omega,
        by have := sm.pos_le; omega,
        by dsimp [M]; have := sm.pos_ge; have := sm.pos_le; have := sm.total_le; omega⟩)
      ⟨le_rfl, le_rfl⟩
    have hdn2 := stepAbsorbNWith_anti_of_rel_of_le (M := M) hlam.le hmu hq0.le hq1.le hlt.le
      hj1 hj2 (m + 1) (s₁ := ⟨sm.pos - 1, sm.total, by have := sm.pos_ge; omega,
        by have := sm.pos_ge; have := sm.pos_le; omega,
        sm.total_le⟩) ⟨le_rfl, le_rfl⟩
    refine div_lt_div_of_pos_right ?_ hden
    nlinarith [mul_lt_mul_of_pos_left harr hlam, mul_nonneg hmu.le hq0.le, mul_nonneg hmu.le hq']

private lemma stepAbsorbNWith_m_add_three_lt {m : ℕ} (hm : 1 ≤ m)
    {lam mu q x₁ x₂ : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q < 1)
    (hx₁ : x₁ ∈ Set.Icc (m : ℝ) (m + 1 : ℝ))
    (hx₂ : x₂ ∈ Set.Icc (m : ℝ) (m + 1 : ℝ)) (hlt : x₁ < x₂) :
    stepAbsorbNWith (m + 1) lam mu q x₂ (m + 3) ⟨m + 1, m + 1, by omega, le_rfl, le_rfl⟩ <
      stepAbsorbNWith (m + 1) lam mu q x₁ (m + 3) ⟨m + 1, m + 1, by omega, le_rfl, le_rfl⟩ := by
  let M := m + 1
  have hpos : lam + mu ≠ 0 := by linarith
  have hden : 0 < lam + mu := by linarith
  have hq' : 0 ≤ 1 - q := sub_nonneg.mpr hq1.le
  have hj1 := feedbackJoinProb_add_two_zero_of_mem_Icc hx₁
  have hj2 := feedbackJoinProb_add_two_zero_of_mem_Icc hx₂
  let d : FeedbackTransient M := ⟨m + 1, m + 1, by omega, le_rfl, le_rfl⟩
  have hd_ne1 : d.pos ≠ 1 := by dsimp [d]; omega
  rw [stepAbsorbNWith_succ hpos hj2 (m + 2) d, stepAbsorbNWith_succ hpos hj1 (m + 2) d,
    sum_feedbackTransProbNWith_mul lam mu q 0 x₂ hj2 _ d,
    sum_feedbackTransProbNWith_mul lam mu q 0 x₁ hj1 _ d]
  have hd_join1 : feedbackJoinProb x₁ (d.total + 1 : ℤ) = 0 := hj1
  have hd_join2 : feedbackJoinProb x₂ (d.total + 1 : ℤ) = 0 := hj2
  simp only [hd_ne1, ↓reduceIte, ↓reduceDIte, zero_add, hd_join1, hd_join2, zero_mul, sub_zero,
    one_mul]
  have hd_dn1 : (⟨d.pos - 1, d.total - 1, by have := d.pos_ge; omega,
      by have := d.pos_le; omega, by have := d.total_le; omega⟩ : FeedbackTransient M) =
      ⟨m, m, hm, le_rfl, Nat.le_succ m⟩ := rfl
  rw [hd_dn1]
  have h_st := stepAbsorbNWith_anti_of_rel_of_le hlam.le hmu hq0.le hq1.le hlt.le hj1 hj2
    (m + 2) (s₁ := d) ⟨le_rfl, le_rfl⟩
  have h_dn2 := stepAbsorbNWith_anti_of_rel_of_le (M := M) hlam.le hmu hq0.le hq1.le hlt.le
    hj1 hj2 (m + 2) (s₁ := ⟨d.pos - 1, d.total, by have := d.pos_ge; omega,
      by have := d.pos_le; omega, d.total_le⟩) ⟨le_rfl, le_rfl⟩
  have h_dn1_lt := stepAbsorbNWith_m_add_two_lt hm hlam hmu hq0 hq1 hx₁ hx₂ hlt
  refine div_lt_div_of_pos_right ?_ (by linarith : 0 < lam + mu + 0)
  nlinarith [mul_pos hmu hq0, mul_nonneg hmu.le hq']

/-- Strict decrease on $[m, m + 1]$ ($m \ge 1$) of $x \mapsto \phi_{m+1}^{(x)}(\Xi)$ when
$\lambda > 0, \mu > 0, 0 < q < 1, \Xi > 0$ (Section 6, line 664). -/
theorem strictAntiOn_feedbackDeadlineProb_Icc {m : ℕ} (hm : 1 ≤ m)
    {lam mu q Xi : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q < 1)
    (hXi : 0 < Xi) :
    StrictAntiOn (fun x : ℝ ↦ feedbackDeadlineProb lam mu q x Xi (m + 1))
      (Set.Icc (m : ℝ) (m + 1 : ℝ)) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  dsimp only
  let M := m + 1
  let s : FeedbackTransient M := ⟨m + 1, m + 1, by omega, le_rfl, le_rfl⟩
  have hpos : lam + mu ≠ 0 := by linarith
  have hden : 0 < lam + mu := by linarith
  have hj1 := feedbackJoinProb_add_two_zero_of_mem_Icc hx₁
  have hj2 := feedbackJoinProb_add_two_zero_of_mem_Icc hx₂
  rw [feedbackDeadlineProb_eq_sojournCDFWith_Icc hm hpos hx₁,
    feedbackDeadlineProb_eq_sojournCDFWith_Icc hm hpos hx₂,
    feedbackSojournCDFWith_def, feedbackSojournCDFWith_def]
  simp only [hXi.le, ↓reduceIte]
  suffices hsurv : feedbackSurvivalVecWith M lam mu q x₁ Xi s <
      feedbackSurvivalVecWith M lam mu q x₂ Xi s by linarith
  let c : ℕ → ℝ := fun n ↦
    Real.exp (-((lam + mu) * Xi)) * (((lam + mu) * Xi) ^ n / (n.factorial : ℝ))
  have hc_pos : ∀ n : ℕ, 0 < c n := fun n ↦
    mul_pos (Real.exp_pos _)
      (div_pos (pow_pos (mul_pos hden hXi) n) (Nat.cast_pos.mpr (Nat.factorial_pos n)))
  rw [feedbackSurvivalVecWith_def, feedbackSurvivalVecWith_def]
  refine hasSum_lt (i := m + 3) (fun n ↦ ?_) ?_
    (hasSum_exp_smul_mulVec_feedbackSubGenN hpos Xi _ s)
    (hasSum_exp_smul_mulVec_feedbackSubGenN hpos Xi _ s)
  · refine mul_le_mul_of_nonneg_left ?_ (hc_pos n).le
    have habs := stepAbsorbNWith_anti_of_rel_of_le hlam.le hmu hq0.le hq1.le hlt.le hj1 hj2 n
      (s₁ := s) ⟨le_rfl, le_rfl⟩
    dsimp only [stepAbsorbNWith, stepSurvivalNWith] at habs
    linarith
  · refine mul_lt_mul_of_pos_left ?_ (hc_pos (m + 3))
    have habs_lt := stepAbsorbNWith_m_add_three_lt hm hlam hmu hq0 hq1 hx₁ hx₂ hlt
    dsimp only [stepAbsorbNWith, stepSurvivalNWith] at habs_lt
    linarith

end IntervalContinuityAndStrictDecrease

/-! ### 4. Symmetric Deadline Nash Equilibrium Characterization and Existence -/

section DeadlineEquilibriumCharacterization

private lemma feedbackDeadlinePayoff_diag_antitone (gamma : ℝ) {lam mu q x Xi : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hx : 0 ≤ x)
    {i₁ i₂ : ℕ} (hi1 : 1 ≤ i₁) (hle : i₁ ≤ i₂) :
    feedbackDeadlinePayoff lam mu q gamma Xi x i₂ ≤
      feedbackDeadlinePayoff lam mu q gamma Xi x i₁ := by
  rw [feedbackDeadlinePayoff_def, feedbackDeadlinePayoff_def]
  exact sub_le_sub_right (feedbackDeadlineProb_diag_antitone hlam hmu hq0 hq1 hx hi1 hle) gamma

private lemma feedbackDeadlinePayoff_one_eq_of_le_one (gamma : ℝ) {lam mu q x Xi : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    feedbackDeadlinePayoff lam mu q gamma Xi x 1 =
      feedbackDeadlinePayoff lam mu q gamma Xi 0 1 := by
  rw [feedbackDeadlinePayoff_def, feedbackDeadlinePayoff_def,
    feedbackDeadlineProb_one_eq_of_le_one hlam hmu hq0 hq1 hx0 hx1]

/-- **Section 6 Deadline Nash Equilibrium Characterization (lines 655–664)**:
exact four-regime characterization of symmetric threshold Nash equilibria $x_e^{(\gamma, \Xi)}$
under the deadline payoff criterion `\eqref{eq:payoff2}` (repairing the typographical
$P_m^{(m)}(\Xi) \to \phi_m^{(m)}(\Xi)$ in line 660). -/
theorem isFeedbackDeadlineNashEqN_iff {lam mu q gamma Xi x : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q < 1) (hXi : 0 < Xi) :
    IsFeedbackDeadlineNashEqN lam mu q gamma Xi x ↔
      (feedbackDeadlineProb lam mu q 0 Xi 1 < gamma ∧ x = 0) ∨
      (feedbackDeadlineProb lam mu q 0 Xi 1 = gamma ∧ x ∈ Set.Icc (0 : ℝ) 1) ∨
      (∃ m : ℕ, 1 ≤ m ∧ x = (m : ℝ) ∧
        feedbackDeadlineProb lam mu q (m : ℝ) Xi (m + 1) ≤ gamma ∧
        gamma ≤ feedbackDeadlineProb lam mu q (m : ℝ) Xi m) ∨
      (∃ m : ℕ, 1 ≤ m ∧
        feedbackDeadlineProb lam mu q ((m + 1 : ℕ) : ℝ) Xi (m + 1) < gamma ∧
        gamma < feedbackDeadlineProb lam mu q (m : ℝ) Xi (m + 1) ∧
        x ∈ Set.Ioo (m : ℝ) (m + 1 : ℝ) ∧
        feedbackDeadlineProb lam mu q x Xi (m + 1) = gamma) := by
  constructor
  · rintro ⟨hx0, hbr⟩
    by_cases hx1 : x ≤ 1
    · have hp1_eq := feedbackDeadlinePayoff_one_eq_of_le_one (Xi := Xi) gamma hlam.le hmu hq0.le
        hq1.le hx0 hx1
      rcases lt_trichotomy (feedbackDeadlineProb lam mu q 0 Xi 1) gamma with hlt | heq | hgt
      · left
        refine ⟨hlt, ?_⟩
        have hneg0 : feedbackDeadlinePayoff lam mu q gamma Xi 0 1 < 0 := by
          rw [feedbackDeadlinePayoff_def]; linarith
        have hu0 : feedbackJoinProb x 1 = 0 := (hbr 1 le_rfl).2 (hp1_eq.trans_lt hneg0)
        by_contra hne
        have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hne)
        rcases hx1.lt_or_eq with hlt1 | rfl
        · have hfl : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using hx0, by simpa using hlt1⟩
          have : feedbackJoinProb x (0 + 1) = x - ((0 : ℤ) : ℝ) :=
            hfl ▸ feedbackJoinProb_floor_add_one x
          simp only [zero_add, Int.cast_zero, sub_zero] at this
          linarith
        · have h11 : feedbackJoinProb ((1 : ℕ) : ℝ) 1 = 1 := by
            rw [feedbackJoinProb_natCast_eq]; simp
          simp only [Nat.cast_one] at h11
          linarith
      · right; left; exact ⟨heq, hx0, hx1⟩
      · right; right; left
        have hpos0 : 0 < feedbackDeadlinePayoff lam mu q gamma Xi 0 1 := by
          rw [feedbackDeadlinePayoff_def]; linarith
        have hu1 : feedbackJoinProb x 1 = 1 := (hbr 1 le_rfl).1 (hp1_eq.symm ▸ hpos0)
        have hx_eq_1 : x = 1 := by
          by_contra hne
          have hlt1 : x < 1 := lt_of_le_of_ne hx1 hne
          have hfl : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using hx0, by simpa using hlt1⟩
          have : feedbackJoinProb x (0 + 1) = x - ((0 : ℤ) : ℝ) :=
            hfl ▸ feedbackJoinProb_floor_add_one x
          simp only [zero_add, Int.cast_zero, sub_zero] at this
          linarith
        subst hx_eq_1
        refine ⟨1, le_rfl, by simp, ?_, ?_⟩
        · by_contra hpos
          have hpos' : 0 < feedbackDeadlinePayoff lam mu q gamma Xi 1 2 := by
            rw [feedbackDeadlinePayoff_def]; simpa using not_le.mp hpos
          have hu2 : feedbackJoinProb 1 2 = 1 := by simpa using (hbr 2 (by omega)).1 hpos'
          have hu2_0 : feedbackJoinProb ((1 : ℕ) : ℝ) 2 = 0 := by
            rw [feedbackJoinProb_natCast_eq]; simp
          simp only [Nat.cast_one] at hu2_0
          linarith
        · rw [Nat.cast_one,
            feedbackDeadlineProb_one_eq_of_le_one hlam.le hmu hq0.le hq1.le zero_le_one le_rfl]
          exact hgt.le
    · have hx1' : 1 < x := not_le.mp hx1
      let m : ℕ := ⌊x⌋₊
      have hm1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast hx1'.le)
      have hmx : (m : ℝ) ≤ x := Nat.floor_le hx0
      have hxm1 : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
      rcases hmx.eq_or_lt with hx_int | hx_frac
      · right; right; left
        refine ⟨m, hm1, hx_int.symm, ?_, ?_⟩
        · by_contra hpos
          have hpos' : 0 < feedbackDeadlinePayoff lam mu q gamma Xi x (m + 1) := by
            rw [feedbackDeadlinePayoff_def, ← hx_int]; exact sub_pos.mpr (not_le.mp hpos)
          have hu_m1 := (hbr (m + 1) (by omega)).1 hpos'
          rw [← hx_int, feedbackJoinProb_natCast_eq] at hu_m1
          simp at hu_m1
        · by_contra hneg
          have hneg' : feedbackDeadlinePayoff lam mu q gamma Xi x m < 0 := by
            rw [feedbackDeadlinePayoff_def, ← hx_int]; exact sub_neg.mpr (not_le.mp hneg)
          have hu_m := (hbr m hm1).2 hneg'
          rw [← hx_int, feedbackJoinProb_natCast_eq] at hu_m
          simp at hu_m
      · right; right; right
        have hfl : ⌊x⌋ = (m : ℤ) :=
          Int.floor_eq_iff.mpr ⟨hmx, by exact_mod_cast hxm1⟩
        have hu_mid : feedbackJoinProb x ((m + 1 : ℕ) : ℤ) = x - (m : ℝ) := by
          have : ((m + 1 : ℕ) : ℤ) = ⌊x⌋ + 1 := by push_cast; omega
          rw [this, feedbackJoinProb_floor_add_one, hfl]; push_cast; ring
        have hp_zero : feedbackDeadlinePayoff lam mu q gamma Xi x (m + 1) = 0 := by
          rcases lt_trichotomy (feedbackDeadlinePayoff lam mu q gamma Xi x (m + 1)) 0 with
            hlt | heq | hgt
          · have h0 := (hbr (m + 1) (by omega)).2 hlt
            linarith
          · exact heq
          · have h1 := (hbr (m + 1) (by omega)).1 hgt
            linarith
        have hphi_eq : feedbackDeadlineProb lam mu q x Xi (m + 1) = gamma := by
          rw [feedbackDeadlinePayoff_def] at hp_zero; linarith
        have hstrict := strictAntiOn_feedbackDeadlineProb_Icc hm1 hlam hmu hq0 hq1 hXi
        have hx_Icc : x ∈ Set.Icc (m : ℝ) (m + 1 : ℝ) := ⟨hmx, hxm1.le⟩
        have hlo : gamma < feedbackDeadlineProb lam mu q (m : ℝ) Xi (m + 1) := by
          have := hstrict (Set.left_mem_Icc.mpr (by linarith)) hx_Icc hx_frac
          dsimp only at this; linarith
        have hhi : feedbackDeadlineProb lam mu q ((m + 1 : ℕ) : ℝ) Xi (m + 1) < gamma := by
          have hst := hstrict hx_Icc (Set.right_mem_Icc.mpr (by linarith)) hxm1
          dsimp only at hst
          rw [show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring]
          linarith
        exact ⟨m, hm1, hhi, hlo, ⟨hx_frac, hxm1⟩, hphi_eq⟩
  · rintro (⟨hz0, rfl⟩ | ⟨hz0, hx0, hx1⟩ | ⟨m, hm1, rfl, hhi, hlo⟩ |
      ⟨m, hm1, _, _, ⟨hmx, hxm1⟩, hphi_eq⟩)
    · refine ⟨le_rfl, fun i hi ↦ ⟨fun hpos ↦ ?_, fun _ ↦ ?_⟩⟩
      · have hneg0 : feedbackDeadlinePayoff lam mu q gamma Xi 0 1 < 0 := by
          rw [feedbackDeadlinePayoff_def]; linarith
        linarith [feedbackDeadlinePayoff_diag_antitone (Xi := Xi) gamma hlam.le hmu hq0.le hq1.le
          le_rfl le_rfl hi]
      · rw [feedbackJoinProb_def, Int.floor_zero]
        split_ifs with h1 h2
        · omega
        · simp
        · rfl
    · refine ⟨hx0, fun i hi ↦ ?_⟩
      have hp1 : feedbackDeadlinePayoff lam mu q gamma Xi x 1 = 0 := by
        rw [feedbackDeadlinePayoff_one_eq_of_le_one gamma hlam.le hmu hq0.le hq1.le hx0 hx1,
          feedbackDeadlinePayoff_def]
        linarith
      rcases eq_or_lt_of_le hi with rfl | hi2
      · exact ⟨fun hpos ↦ absurd hp1 hpos.ne', fun hneg ↦ absurd hp1 hneg.ne⟩
      · refine ⟨fun hpos ↦ ?_, fun _ ↦ ?_⟩
        · linarith [feedbackDeadlinePayoff_diag_antitone (Xi := Xi) gamma hlam.le hmu hq0.le hq1.le
            hx0 le_rfl hi2.le]
        · rcases hx1.lt_or_eq with hlt1 | rfl
          · have hfl0 : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using hx0, by simpa using hlt1⟩
            exact feedbackJoinProb_of_add_two_le x (by omega)
          · rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by simp, feedbackJoinProb_natCast_eq]
            simp [show ¬((i : ℤ) ≤ 1) by omega]
    · refine ⟨Nat.cast_nonneg m, fun i hi ↦ ?_⟩
      by_cases him : i ≤ m
      · refine ⟨fun _ ↦ ?_, fun hneg ↦ ?_⟩
        · rw [feedbackJoinProb_natCast_eq]; simp [him]
        · have hlo' : 0 ≤ feedbackDeadlinePayoff lam mu q gamma Xi (m : ℝ) m := by
            rw [feedbackDeadlinePayoff_def]; linarith
          linarith [feedbackDeadlinePayoff_diag_antitone (Xi := Xi) gamma hlam.le hmu hq0.le hq1.le
            (Nat.cast_nonneg m) hi him]
      · refine ⟨fun hpos ↦ ?_, fun _ ↦ ?_⟩
        · have hhi' : feedbackDeadlinePayoff lam mu q gamma Xi (m : ℝ) (m + 1) ≤ 0 := by
            rw [feedbackDeadlinePayoff_def]; linarith
          linarith [feedbackDeadlinePayoff_diag_antitone (Xi := Xi) gamma hlam.le hmu hq0.le hq1.le
            (Nat.cast_nonneg m) (by omega : 1 ≤ m + 1) (by omega : m + 1 ≤ i)]
        · rw [feedbackJoinProb_natCast_eq]; simp [him]
    · refine ⟨(Nat.cast_nonneg m).trans hmx.le, fun i hi ↦ ?_⟩
      have hp_m1 : feedbackDeadlinePayoff lam mu q gamma Xi x (m + 1) = 0 := by
        rw [feedbackDeadlinePayoff_def]; linarith
      rcases lt_trichotomy i (m + 1) with hlt | rfl | hgt
      · refine ⟨fun _ ↦ ?_, fun hneg ↦ ?_⟩
        · have hfl : (i : ℤ) ≤ ⌊x⌋ :=
            (Int.le_floor).mpr ((Nat.cast_le.mpr (by omega : i ≤ m)).trans hmx.le)
          rw [feedbackJoinProb_def]
          simp only [hfl, ↓reduceIte]
        · linarith [feedbackDeadlinePayoff_diag_antitone (Xi := Xi) gamma hlam.le hmu hq0.le hq1.le
            ((Nat.cast_nonneg m).trans hmx.le) hi (by omega : i ≤ m + 1)]
      · exact ⟨fun hpos ↦ absurd hp_m1 hpos.ne', fun hneg ↦ absurd hp_m1 hneg.ne⟩
      · refine ⟨fun hpos ↦ ?_, fun _ ↦ ?_⟩
        · linarith [feedbackDeadlinePayoff_diag_antitone (Xi := Xi) gamma hlam.le hmu hq0.le hq1.le
            ((Nat.cast_nonneg m).trans hmx.le) (by omega : 1 ≤ m + 1) (by omega : m + 1 ≤ i)]
        · have hfl : ⌊x⌋ + 2 ≤ (i : ℤ) := by
            have hfl_eq : ⌊x⌋ = (m : ℤ) :=
              Int.floor_eq_iff.mpr ⟨hmx.le, by exact_mod_cast hxm1⟩
            omega
          exact feedbackJoinProb_of_add_two_le x hfl

/-- Upper tail bound $\phi_{m+1}^{(m)}(\Xi) \le 1 - \sum_{n=0}^m e^{-(\lambda+\mu)\Xi}
\frac{((\lambda+\mu)\Xi)^n}{n!}$: at least $m + 1$ transitions are required to reach position
$1$ and exit from state $(m + 1, m + 1)$. -/
theorem feedbackDeadlineProb_le_poisson_tail {lam mu q Xi : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hXi : 0 ≤ Xi) (m : ℕ) :
    feedbackDeadlineProb lam mu q (m : ℝ) Xi (m + 1) ≤
      1 - ∑ n ∈ Finset.range (m + 1),
        Real.exp (-((lam + mu) * Xi)) * (((lam + mu) * Xi) ^ n / (n.factorial : ℝ)) := by
  have hpos : lam + mu ≠ 0 := by linarith
  have hcut : feedbackCutoff (m : ℝ) = m + 1 := by
    rw [feedbackCutoff_def, Nat.floor_natCast]
  let M := m + 1
  let s : FeedbackTransient M := ⟨m + 1, m + 1, by omega, le_rfl, le_rfl⟩
  have hjoin : feedbackJoinProb (m : ℝ) (M + 1 : ℤ) = 0 :=
    feedbackJoinProb_add_two_zero_of_mem_Icc (Set.left_mem_Icc.mpr (by linarith))
  have hcond : 1 ≤ m + 1 ∧ m + 1 ≤ m + 1 ∧ m + 1 ≤ feedbackCutoff (m : ℝ) :=
    ⟨by omega, le_rfl, by omega⟩
  have hcdf_eq : feedbackSojournCDFWith (feedbackCutoff (m : ℝ)) lam mu q (m : ℝ) Xi
      ⟨m + 1, m + 1, by omega, le_rfl, hcond.2.2⟩ =
      feedbackSojournCDFWith M lam mu q (m : ℝ) Xi s :=
    feedbackSojournCDFWith_eq_of_le (Nat.le_of_eq hcut) hpos
      (feedbackJoinProb_add_one_eq_zero_of_le (M := feedbackCutoff (m : ℝ))
        (Nat.cast_nonneg m) le_rfl) hjoin
      ⟨m + 1, m + 1, by omega, le_rfl, by omega⟩
  rw [feedbackDeadlineProb_def, feedbackSojournCDF_def, dite_eq_left hcond, hcdf_eq,
    feedbackSojournCDFWith_def, ite_eq_left hXi]
  suffices hsurv : (∑ n ∈ Finset.range (m + 1),
      Real.exp (-((lam + mu) * Xi)) * (((lam + mu) * Xi) ^ n / (n.factorial : ℝ))) ≤
      feedbackSurvivalVecWith M lam mu q (m : ℝ) Xi s by linarith
  let c : ℕ → ℝ := fun n ↦
    Real.exp (-((lam + mu) * Xi)) * (((lam + mu) * Xi) ^ n / (n.factorial : ℝ))
  have hc_nn : ∀ n : ℕ, 0 ≤ c n := fun n ↦
    mul_nonneg (Real.exp_pos _).le
      (div_nonneg (pow_nonneg (mul_nonneg (by linarith) hXi) n) (Nat.cast_nonneg _))
  have hsum := hasSum_exp_smul_mulVec_feedbackSubGenN (M := M) (lam := lam) (mu := mu) (q := q)
    (x := (m : ℝ)) hpos Xi (fun _ ↦ 1) s
  rw [feedbackSurvivalVecWith_def, ← hsum.tsum_eq]
  have hsplit := hsum.summable.sum_add_tsum_nat_add (m + 1)
  have htail_nn : 0 ≤ ∑' n : ℕ,
      c (n + (m + 1)) * stepSurvivalNWith M lam mu q (m : ℝ) (n + (m + 1)) s :=
    tsum_nonneg fun n ↦ mul_nonneg (hc_nn _)
      (stepSurvivalNWith_nonneg (M := M) (x := (m : ℝ)) hlam hmu.le hq0 hq1 _ s)
  have hhead :
      (∑ n ∈ Finset.range (m + 1), c n * stepSurvivalNWith M lam mu q (m : ℝ) n s) =
        ∑ n ∈ Finset.range (m + 1), c n := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnp : n < s.pos := by dsimp [s]; exact Finset.mem_range.mp hn
    have habs0 := stepAbsorbNWith_eq_zero_of_lt_pos (q := q) hpos hjoin n s hnp
    have hsurv1 : stepSurvivalNWith M lam mu q (m : ℝ) n s = 1 := by
      dsimp only [stepAbsorbNWith] at habs0; linarith
    rw [hsurv1, mul_one]
  dsimp only [stepSurvivalNWith] at hhead htail_nn
  linarith

/-- Vanishing of the diagonal deadline probability:
$\lim_{m \to \infty} \phi_{m+1}^{(m)}(\Xi) = 0$. -/
theorem tendsto_feedbackDeadlineProb_diag_zero {lam mu q Xi : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hXi : 0 ≤ Xi) :
    Tendsto (fun m : ℕ ↦ feedbackDeadlineProb lam mu q (m : ℝ) Xi (m + 1)) atTop (𝓝 0) := by
  let c : ℕ → ℝ := fun n ↦
    Real.exp (-((lam + mu) * Xi)) * (((lam + mu) * Xi) ^ n / (n.factorial : ℝ))
  have hscalar : HasSum c 1 := by
    have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((lam + mu) * Xi)).mul_left
      (Real.exp (-((lam + mu) * Xi)))
    rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    exact h.congr_fun fun n ↦ by simp only [c, smul_eq_mul]; ring
  have htail_lim : Tendsto (fun m : ℕ ↦ 1 - ∑ n ∈ Finset.range (m + 1), c n) atTop (𝓝 0) := by
    have hpart : Tendsto (fun k : ℕ ↦ ∑ n ∈ Finset.range k, c n) atTop (𝓝 1) :=
      hscalar.tendsto_sum_nat
    have hpart' := hpart.comp (tendsto_add_atTop_nat 1)
    have hsub : Tendsto (fun m : ℕ ↦ 1 - ∑ n ∈ Finset.range (m + 1), c n) atTop (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub hpart'
    rw [sub_self] at hsub
    exact hsub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail_lim
    (fun m ↦ feedbackDeadlineProb_nonneg hlam hmu hq0 hq1 (Nat.cast_nonneg m) (m + 1))
    (fun m ↦ feedbackDeadlineProb_le_poisson_tail hlam hmu hq0 hq1 hXi m)

/-- **Existence of a symmetric deadline Nash equilibrium** for every $\gamma \in (0, 1)$ and
deadline $\Xi > 0$. -/
theorem exists_isFeedbackDeadlineNashEqN {lam mu q gamma Xi : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q < 1)
    (hγ0 : 0 < gamma) (hXi : 0 < Xi) :
    ∃ x : ℝ, 0 ≤ x ∧ IsFeedbackDeadlineNashEqN lam mu q gamma Xi x := by
  simp_rw [isFeedbackDeadlineNashEqN_iff hlam hmu hq0 hq1 hXi]
  rcases lt_trichotomy (feedbackDeadlineProb lam mu q 0 Xi 1) gamma with h0_lt | h0_eq | h0_gt
  · exact ⟨0, le_rfl, Or.inl ⟨h0_lt, rfl⟩⟩
  · exact ⟨0, le_rfl, Or.inr (Or.inl ⟨h0_eq, le_rfl, zero_le_one⟩)⟩
  · have hlim := tendsto_feedbackDeadlineProb_diag_zero hlam.le hmu hq0.le hq1.le hXi.le
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) gamma hγ0
    have hN_lt : feedbackDeadlineProb lam mu q (N : ℝ) Xi (N + 1) < gamma := by
      have hd := hN N le_rfl
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (feedbackDeadlineProb_nonneg hlam.le hmu hq0.le hq1.le
          (Nat.cast_nonneg N) (N + 1))] at hd
      exact hd
    have hN0 : N ≠ 0 := by
      intro h0
      rw [h0, Nat.cast_zero, zero_add] at hN_lt
      linarith
    let P : ℕ → Prop := fun k ↦ 1 ≤ k ∧
      feedbackDeadlineProb lam mu q (k : ℝ) Xi k < gamma
    have hP_ex : ∃ k, P k := by
      refine ⟨N + 1, by omega, ?_⟩
      exact (feedbackDeadlineProb_anti_threshold hlam.le hmu hq0.le hq1.le
        (Nat.cast_nonneg N) (by exact_mod_cast Nat.le_succ N) (by omega)
        (by simp [feedbackCutoff_def])).trans_lt hN_lt
    classical
    let k := Nat.find hP_ex
    obtain ⟨hk1, hk_lt⟩ := Nat.find_spec hP_ex
    let m := k - 1
    have hkm : k = m + 1 := by omega
    have hk_lt' : feedbackDeadlineProb lam mu q ((m + 1 : ℕ) : ℝ) Xi (m + 1) < gamma := by
      simpa [k, hkm] using hk_lt
    have hm1 : 1 ≤ m := by
      by_contra hm0
      have hm0' : m = 0 := by omega
      rw [hm0', zero_add, Nat.cast_one,
        feedbackDeadlineProb_one_eq_of_le_one hlam.le hmu hq0.le hq1.le zero_le_one le_rfl]
        at hk_lt'
      linarith
    have hlo_ge : gamma ≤ feedbackDeadlineProb lam mu q (m : ℝ) Xi m := by
      by_contra hlt_m
      have hPm : P m := ⟨hm1, not_le.mp hlt_m⟩
      have hk_le := Nat.find_min' hP_ex hPm
      omega
    by_cases hmid : feedbackDeadlineProb lam mu q (m : ℝ) Xi (m + 1) ≤ gamma
    · exact ⟨(m : ℝ), Nat.cast_nonneg m, Or.inr (Or.inr (Or.inl ⟨m, hm1, rfl, hmid, hlo_ge⟩))⟩
    · have h_gt_m : gamma < feedbackDeadlineProb lam mu q (m : ℝ) Xi (m + 1) := not_le.mp hmid
      have hcont := continuousOn_feedbackDeadlineProb_Icc hm1 hlam hmu hq0.le hq1.le hXi.le
      have hmem_ivt : gamma ∈ Set.Icc
          (feedbackDeadlineProb lam mu q ((m : ℝ) + 1) Xi (m + 1))
          (feedbackDeadlineProb lam mu q (m : ℝ) Xi (m + 1)) := by
        refine ⟨?_, h_gt_m.le⟩
        simpa [Nat.cast_add, Nat.cast_one] using hk_lt'.le
      obtain ⟨x, hx_Icc, hx_eq⟩ := intermediate_value_Icc' (by linarith) hcont hmem_ivt
      have hx_ne_m : x ≠ (m : ℝ) := fun h ↦ by rw [h] at hx_eq; linarith
      have hx_ne_m1 : x ≠ (m : ℝ) + 1 := fun h ↦ by
        rw [h, ← show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring] at hx_eq
        linarith
      have hx_Ioo : x ∈ Set.Ioo (m : ℝ) (m + 1 : ℝ) :=
        ⟨lt_of_le_of_ne hx_Icc.1 (Ne.symm hx_ne_m), lt_of_le_of_ne hx_Icc.2 hx_ne_m1⟩
      exact ⟨x, (Nat.cast_nonneg m).trans hx_Icc.1,
        Or.inr (Or.inr (Or.inr ⟨m, hm1, hk_lt', h_gt_m, hx_Ioo, hx_eq⟩))⟩

end DeadlineEquilibriumCharacterization

end Papers.arxiv_2507_11263

