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

public import Papers.arxiv_2507_11263.StochasticDominance

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Continuous-Time Sojourn Time Distributions and Laplace Transforms

Continuous-time absorbing Markov chain subgenerators, phase-type sojourn time cumulative
distribution functions $F_{i,j}^{(x)}(w) = \mathbb{P}(W_{i,j}^{(x)} \le w)$, densities
$f_{i,j}^{(x)}(t)$, and real and complex Laplace-Stieltjes transform identities
`\eqref{eq: Laplace1}` for Taylor and Wang, *Strategic Customer Behavior in an M/M/1 Feedback Queue
with General Payoffs* (`arXiv:2507.11263`), Section 6:

1. **Transient subgenerator and uniformized exponential semigroup** (`feedbackSubGenN`,
   `feedbackExitRateVec`, `hasSum_exp_smul_feedbackSubGenN`): connects the transient block of the
   continuous-time generator `feedbackGenN` to $P_0^{(M, x)}$ via Poisson uniformization.
2. **Sojourn time distribution function and density** (`feedbackSurvivalVecWith`,
   `feedbackSojournCDFWith`, `feedbackSojournCDF`, `feedbackSojournPDFWith`, `feedbackSojournPDF`):
   proves $0 \le F_{i,j}^{(x)}(w) \le 1$, $F_{i,j}^{(x)}(w) = 0$ for $w \le 0$, monotonicity in $w$,
   $F_{i,j}^{(x)}(w) = \int_0^w f_{i,j}^{(x)}(t)\,dt$,
   and $\lim_{w \to \infty} F_{i,j}^{(x)}(w) = 1$.
3. **Laplace-Stieltjes transform identity**
   (`feedbackSojournPDF_laplace_eq_gamma`, `feedbackSojournPDF_complexLaplace_eq_gammaNC`): proves
   that the Laplace transform of $W_{i,j}^{(x)}$ equals $\mathbb{E}[e^{-\alpha W_{i,j}^{(x)}}]$ for
   all $\alpha \ge 0$ and $\widetilde{F}_{i,j}^{(x)}(\alpha)$ (`feedbackGammaNC`) for all
   $\alpha \in \mathbb{C}$ with $\mathrm{Re}(\alpha) \ge 0$.

## Main declarations

- `Papers.arxiv_2507_11263.feedbackSubGenN`, `Papers.arxiv_2507_11263.feedbackExitRateVec`.
- `Papers.arxiv_2507_11263.feedbackSurvivalVecWith`,
  `Papers.arxiv_2507_11263.feedbackSojournCDFWith`,
  `Papers.arxiv_2507_11263.feedbackSojournCDF`,
  `Papers.arxiv_2507_11263.feedbackSojournPDFWith`,
  `Papers.arxiv_2507_11263.feedbackSojournPDF`.
- `Papers.arxiv_2507_11263.feedbackSojournCDF_nonneg`,
  `Papers.arxiv_2507_11263.feedbackSojournCDF_le_one`,
  `Papers.arxiv_2507_11263.feedbackSojournCDF_monotone`,
  `Papers.arxiv_2507_11263.tendsto_feedbackSojournCDF_atTop`.
- `Papers.arxiv_2507_11263.feedbackSojournPDF_laplace_eq_gamma`,
  `Papers.arxiv_2507_11263.feedbackSojournPDF_complexLaplace_eq_gammaNC`.

## Source correspondence

- Section 6: sojourn time distribution $F_{i,j}^{(x)}(w)$ (line 630)
  and Laplace transform $\widetilde{F}_{i,j}^{(x)}(\alpha) = \mathbb{E}[e^{-\alpha W_{i,j}^{(x)}}]$
  for $\mathrm{Re}(\alpha) \ge 0$ (`\label{eq: Laplace1}`, lines 632–636).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix Topology

namespace Papers.arxiv_2507_11263

/-! ### 1. Transient CTMC Subgenerator and Uniformized Semigroup -/

section TransientSubgenerator

/-- Transient continuous-time subgenerator $Q_{\mathrm{tr}}^{(M)}(x) = (\lambda + \mu)
(P_0^{(M, x)} - I)$ on `FeedbackTransient M`. -/
def feedbackSubGenN (M : ℕ) (lam mu q x : ℝ) :
    Matrix (FeedbackTransient M) (FeedbackTransient M) ℝ :=
  (lam + mu) • (feedbackTransProbNWith M lam mu q 0 x - 1)

/-- Exit-to-absorption rate vector $q_{\mathrm{exit}}^{(M)}$ on `FeedbackTransient M`:
$\mu q$ when `s.pos = 1` and $0$ otherwise. -/
def feedbackExitRateVec (M : ℕ) (mu q : ℝ) : FeedbackTransient M → ℝ :=
  fun s ↦ if s.pos = 1 then mu * q else 0

lemma feedbackSubGenN_def (M : ℕ) (lam mu q x : ℝ) :
    feedbackSubGenN M lam mu q x =
      (lam + mu) • (feedbackTransProbNWith M lam mu q 0 x - 1) := rfl

lemma feedbackExitRateVec_def (M : ℕ) (mu q : ℝ) (s : FeedbackTransient M) :
    feedbackExitRateVec M mu q s = if s.pos = 1 then mu * q else 0 := rfl

/-- At `M = feedbackCutoff x`, `feedbackSubGenN` coincides with the transient block of
`feedbackGenN`. -/
theorem feedbackSubGenN_cutoff_eq_feedbackGenN {lam mu q x : ℝ} (hx : 0 ≤ x)
    (hpos : 0 < lam + mu) (s s' : FeedbackTransient (feedbackCutoff x)) :
    feedbackSubGenN (feedbackCutoff x) lam mu q x s s' =
      feedbackGenN lam mu q x (some s) (some s') := by
  rw [feedbackSubGenN_def, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  by_cases hss' : s = s'
  · subst hss'
    rw [Matrix.one_apply_eq, feedbackTransProbNWith_cutoff, feedbackGenN_some_self hx hpos s]
  · rw [Matrix.one_apply_ne hss', sub_zero, feedbackTransProbNWith_cutoff,
      feedbackGenN_some_some_ne _ _ _ _ hss']

lemma feedbackSubGenN_mulVec_one {M : ℕ} {lam mu q x : ℝ} (hpos : lam + mu ≠ 0)
    (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0) :
    feedbackSubGenN M lam mu q x *ᵥ (fun _ ↦ (1 : ℝ)) = -feedbackExitRateVec M mu q := by
  ext s
  rw [feedbackSubGenN_def, Matrix.smul_mulVec, Pi.smul_apply, Matrix.sub_mulVec,
    Matrix.one_mulVec, Pi.sub_apply, Matrix.mulVec, dotProduct, smul_eq_mul, Pi.neg_apply,
    feedbackExitRateVec_def]
  simp only [mul_one]
  have hden0 : lam + mu + 0 ≠ 0 := by simpa using hpos
  have hrow := feedbackTransProbNWith_rowSum_of_joinZero (M := M) (lam := lam) (mu := mu)
    (q := q) (alpha := 0) (x := x) hjoin hden0 s
  simp only [add_zero, zero_add] at hrow
  rw [hrow]
  field_simp [hpos]
  ring

lemma uniformizedChain_feedbackSubGenN {M : ℕ} {lam mu q x : ℝ} (hpos : lam + mu ≠ 0) :
    Matrix.uniformizedChain (feedbackSubGenN M lam mu q x) (lam + mu) =
      feedbackTransProbNWith M lam mu q 0 x := by
  ext s s'
  rw [Matrix.uniformizedChain_apply, feedbackSubGenN_def, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul, inv_mul_cancel_left₀ hpos]
  by_cases hss' : s = s'
  · subst hss'; simp
  · simp [hss']

/-- Exact Poisson uniformization series for $\exp(t \cdot Q_{\mathrm{tr}}^{(M)}(x))$. -/
theorem hasSum_exp_smul_feedbackSubGenN {M : ℕ} {lam mu q x : ℝ} (hpos : lam + mu ≠ 0)
    (t : ℝ) :
    HasSum (fun n : ℕ ↦
      (Real.exp (-((lam + mu) * t)) * (((lam + mu) * t) ^ n / (n.factorial : ℝ))) •
        feedbackTransProbNWith M lam mu q 0 x ^ n)
      (NormedSpace.exp (t • feedbackSubGenN M lam mu q x)) := by
  simpa only [uniformizedChain_feedbackSubGenN hpos] using
    Matrix.hasSum_exp_smul_uniformizedChain (feedbackSubGenN M lam mu q x) hpos t

end TransientSubgenerator

/-! ### 2. Sojourn Time CDF $F_{i,j}^{(x)}(w)$ and Density $f_{i,j}^{(x)}(t)$ -/

section SojournCDFAndPDF

/-- Survival probability vector $\exp(w Q_{\mathrm{tr}}^{(M)}(x)) \mathbf{1}$ on
`FeedbackTransient M`. -/
def feedbackSurvivalVecWith (M : ℕ) (lam mu q x w : ℝ) : FeedbackTransient M → ℝ :=
  NormedSpace.exp (w • feedbackSubGenN M lam mu q x) *ᵥ fun _ ↦ 1

/-- Parametric sojourn time cumulative distribution function $F_{s}^{(M, x)}(w)$ on
`FeedbackTransient M` ($0$ for $w < 0$, and $1 - (\exp(w Q_{\mathrm{tr}}^{(M)}(x)) \mathbf{1})_s$
for $w \ge 0$). -/
def feedbackSojournCDFWith (M : ℕ) (lam mu q x w : ℝ) (s : FeedbackTransient M) : ℝ :=
  if 0 ≤ w then 1 - feedbackSurvivalVecWith M lam mu q x w s else 0

/-- Sojourn time cumulative distribution function $F_{i,j}^{(x)}(w) = \mathbb{P}(W_{i,j}^{(x)} \le
w)$ in the $N$-case (Section 6, line 630). -/
def feedbackSojournCDF (lam mu q x w : ℝ) (i j : ℕ) : ℝ :=
  if h : 1 ≤ i ∧ i ≤ j ∧ j ≤ feedbackCutoff x then
    feedbackSojournCDFWith (feedbackCutoff x) lam mu q x w ⟨i, j, h.1, h.2.1, h.2.2⟩
  else 0

/-- Sojourn time probability density vector $f^{(M, x)}(t) = \exp(t Q_{\mathrm{tr}}^{(M)}(x))
q_{\mathrm{exit}}^{(M)}$ on `FeedbackTransient M` for $t \ge 0$. -/
def feedbackSojournPDFWith (M : ℕ) (lam mu q x t : ℝ) : FeedbackTransient M → ℝ :=
  NormedSpace.exp (t • feedbackSubGenN M lam mu q x) *ᵥ feedbackExitRateVec M mu q

/-- Sojourn time probability density $f_{i,j}^{(x)}(t)$ in the $N$-case for $t \ge 0$. -/
def feedbackSojournPDF (lam mu q x t : ℝ) (i j : ℕ) : ℝ :=
  if h : 1 ≤ i ∧ i ≤ j ∧ j ≤ feedbackCutoff x then
    feedbackSojournPDFWith (feedbackCutoff x) lam mu q x t ⟨i, j, h.1, h.2.1, h.2.2⟩
  else 0

lemma feedbackSurvivalVecWith_def (M : ℕ) (lam mu q x w : ℝ) :
    feedbackSurvivalVecWith M lam mu q x w =
      NormedSpace.exp (w • feedbackSubGenN M lam mu q x) *ᵥ fun _ ↦ 1 := rfl

lemma feedbackSojournCDFWith_def (M : ℕ) (lam mu q x w : ℝ) (s : FeedbackTransient M) :
    feedbackSojournCDFWith M lam mu q x w s =
      if 0 ≤ w then 1 - feedbackSurvivalVecWith M lam mu q x w s else 0 := rfl

lemma feedbackSojournCDF_def (lam mu q x w : ℝ) (i j : ℕ) :
    feedbackSojournCDF lam mu q x w i j =
      if h : 1 ≤ i ∧ i ≤ j ∧ j ≤ feedbackCutoff x then
        feedbackSojournCDFWith (feedbackCutoff x) lam mu q x w ⟨i, j, h.1, h.2.1, h.2.2⟩
      else 0 := rfl

lemma feedbackSojournPDFWith_def (M : ℕ) (lam mu q x t : ℝ) :
    feedbackSojournPDFWith M lam mu q x t =
      NormedSpace.exp (t • feedbackSubGenN M lam mu q x) *ᵥ feedbackExitRateVec M mu q := rfl

lemma feedbackSojournPDF_def (lam mu q x t : ℝ) (i j : ℕ) :
    feedbackSojournPDF lam mu q x t i j =
      if h : 1 ≤ i ∧ i ≤ j ∧ j ≤ feedbackCutoff x then
        feedbackSojournPDFWith (feedbackCutoff x) lam mu q x t ⟨i, j, h.1, h.2.1, h.2.2⟩
      else 0 := rfl

lemma feedbackSojournCDF_of_lt_zero (lam mu q x : ℝ) {w : ℝ} (hw : w < 0) (i j : ℕ) :
    feedbackSojournCDF lam mu q x w i j = 0 := by
  rw [feedbackSojournCDF_def]
  split_ifs
  · rw [feedbackSojournCDFWith_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hw))]
  · rfl

@[simp, grind =]
lemma feedbackSojournCDF_zero (lam mu q x : ℝ) (i j : ℕ) :
    feedbackSojournCDF lam mu q x 0 i j = 0 := by
  rw [feedbackSojournCDF_def]
  split_ifs
  · simp [feedbackSojournCDFWith_def, feedbackSurvivalVecWith_def, Matrix.one_mulVec]
  · rfl

lemma feedbackSojournCDF_of_le_zero (lam mu q x : ℝ) {w : ℝ} (hw : w ≤ 0) (i j : ℕ) :
    feedbackSojournCDF lam mu q x w i j = 0 := by
  rcases hw.lt_or_eq with hlt | rfl
  · exact feedbackSojournCDF_of_lt_zero lam mu q x hlt i j
  · exact feedbackSojournCDF_zero lam mu q x i j

lemma hasSum_exp_smul_mulVec_feedbackSubGenN {M : ℕ} {lam mu q x : ℝ}
    (hpos : lam + mu ≠ 0) (t : ℝ) (v : FeedbackTransient M → ℝ)
    (s : FeedbackTransient M) :
    HasSum (fun n : ℕ ↦
      (Real.exp (-((lam + mu) * t)) * (((lam + mu) * t) ^ n / (n.factorial : ℝ))) *
        ((feedbackTransProbNWith M lam mu q 0 x ^ n) *ᵥ v) s)
      ((NormedSpace.exp (t • feedbackSubGenN M lam mu q x) *ᵥ v) s) := by
  let eval : Matrix (FeedbackTransient M) (FeedbackTransient M) ℝ →+ ℝ :=
    ⟨⟨fun A ↦ (A *ᵥ v) s, by simp⟩, fun A B ↦ by simp [Matrix.add_mulVec]⟩
  have hcont : Continuous eval := by
    change Continuous (fun A : Matrix (FeedbackTransient M) (FeedbackTransient M) ℝ ↦
      ∑ u, A s u * v u)
    exact continuous_finsetSum _ fun u _ ↦ (continuous_apply_apply s u).mul continuous_const
  refine ((hasSum_exp_smul_feedbackSubGenN hpos t).map eval hcont).congr_fun fun n ↦ ?_
  dsimp only [eval, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Function.comp_def]
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]

lemma exp_smul_feedbackSubGenN_apply_nonneg {M : ℕ} {lam mu q x t : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ht : 0 ≤ t)
    (s s' : FeedbackTransient M) :
    0 ≤ NormedSpace.exp (t • feedbackSubGenN M lam mu q x) s s' := by
  have hpos : lam + mu ≠ 0 := by linarith
  have hP_nn := feedbackTransProbNWith_nonneg (M := M) (x := x) hlam hmu.le hq0 hq1 le_rfl
  let eval : Matrix (FeedbackTransient M) (FeedbackTransient M) ℝ →+ ℝ :=
    ⟨⟨fun A ↦ A s s', rfl⟩, fun _ _ ↦ rfl⟩
  have hcont : Continuous eval := continuous_apply_apply s s'
  have hsum := (hasSum_exp_smul_feedbackSubGenN (M := M) (lam := lam) (mu := mu) (q := q)
    (x := x) hpos t).map eval hcont
  refine hsum.nonneg fun n ↦ ?_
  change 0 ≤ (Real.exp (-((lam + mu) * t)) * (((lam + mu) * t) ^ n / (n.factorial : ℝ))) *
    (feedbackTransProbNWith M lam mu q 0 x ^ n) s s'
  have hprod_nn : 0 ≤ (lam + mu) * t := mul_nonneg (by linarith) ht
  exact mul_nonneg (mul_nonneg (Real.exp_pos _).le
    (div_nonneg (pow_nonneg hprod_nn n) (Nat.cast_nonneg _)))
    (Matrix.pow_apply_nonneg hP_nn n s s')

lemma feedbackSurvivalVecWith_nonneg {M : ℕ} {lam mu q x w : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hw : 0 ≤ w)
    (s : FeedbackTransient M) :
    0 ≤ feedbackSurvivalVecWith M lam mu q x w s := by
  rw [feedbackSurvivalVecWith_def, Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun s' _ ↦ by
    simpa only [mul_one] using exp_smul_feedbackSubGenN_apply_nonneg hlam hmu hq0 hq1 hw s s'

lemma feedbackSurvivalVecWith_le_one {M : ℕ} {lam mu q x w : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hw : 0 ≤ w)
    (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0) (s : FeedbackTransient M) :
    feedbackSurvivalVecWith M lam mu q x w s ≤ 1 := by
  have hpos : lam + mu ≠ 0 := by linarith
  have hP_sub := isRowSubstochastic_feedbackTransProbNWith hlam hmu hq0 hq1 le_rfl hjoin
  have hsum := hasSum_exp_smul_mulVec_feedbackSubGenN (M := M) (lam := lam) (mu := mu) (q := q)
    (x := x) hpos w (fun _ ↦ 1) s
  have hcoeff_nn : ∀ n : ℕ,
      0 ≤ Real.exp (-((lam + mu) * w)) * (((lam + mu) * w) ^ n / (n.factorial : ℝ)) := fun n ↦
    mul_nonneg (Real.exp_pos _).le
      (div_nonneg (pow_nonneg (mul_nonneg (by linarith) hw) n) (Nat.cast_nonneg _))
  have hscalar : HasSum (fun n : ℕ ↦
      Real.exp (-((lam + mu) * w)) * (((lam + mu) * w) ^ n / (n.factorial : ℝ))) 1 := by
    have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((lam + mu) * w)).mul_left
      (Real.exp (-((lam + mu) * w)))
    rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    exact h.congr_fun fun n ↦ by simp only [smul_eq_mul]; ring
  rw [feedbackSurvivalVecWith_def]
  refine hasSum_le (fun n ↦ ?_) hsum hscalar
  have hrow_le : ((feedbackTransProbNWith M lam mu q 0 x ^ n) *ᵥ fun _ ↦ (1 : ℝ)) s ≤ 1 := by
    simpa [Matrix.mulVec, dotProduct] using (hP_sub.pow n).2 s
  exact mul_le_of_le_one_right (hcoeff_nn n) hrow_le

lemma feedbackSojournCDFWith_nonneg {M : ℕ} {lam mu q x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0) (w : ℝ) (s : FeedbackTransient M) :
    0 ≤ feedbackSojournCDFWith M lam mu q x w s := by
  rw [feedbackSojournCDFWith_def]
  split_ifs with hw
  · linarith [feedbackSurvivalVecWith_le_one hlam hmu hq0 hq1 hw hjoin s]
  · exact le_rfl

lemma feedbackSojournCDFWith_le_one {M : ℕ} {lam mu q x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (w : ℝ) (s : FeedbackTransient M) :
    feedbackSojournCDFWith M lam mu q x w s ≤ 1 := by
  rw [feedbackSojournCDFWith_def]
  split_ifs with hw
  · linarith [feedbackSurvivalVecWith_nonneg (x := x) hlam hmu hq0 hq1 hw s]
  · exact zero_le_one

/-- $0 \le F_{i,j}^{(x)}(w)$ for all $w \in \mathbb{R}$. -/
theorem feedbackSojournCDF_nonneg {lam mu q x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hx : 0 ≤ x)
    (w : ℝ) (i j : ℕ) :
    0 ≤ feedbackSojournCDF lam mu q x w i j := by
  rw [feedbackSojournCDF_def]
  split_ifs
  · exact feedbackSojournCDFWith_nonneg hlam hmu hq0 hq1
      (feedbackJoinProb_add_one_eq_zero_of_le hx le_rfl) w _
  · exact le_rfl

/-- $F_{i,j}^{(x)}(w) \le 1$ for all $w \in \mathbb{R}$. -/
theorem feedbackSojournCDF_le_one {lam mu q x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (w : ℝ) (i j : ℕ) :
    feedbackSojournCDF lam mu q x w i j ≤ 1 := by
  rw [feedbackSojournCDF_def]
  split_ifs
  · exact feedbackSojournCDFWith_le_one hlam hmu hq0 hq1 w _
  · exact zero_le_one

/-- Monotonicity of $w \mapsto F_{i,j}^{(x)}(w)$ on $\mathbb{R}$. -/
theorem feedbackSojournCDF_monotone {lam mu q x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hx : 0 ≤ x)
    (i j : ℕ) :
    Monotone (fun w : ℝ ↦ feedbackSojournCDF lam mu q x w i j) := by
  intro w₁ w₂ hw
  dsimp only
  by_cases hw₂ : w₂ < 0
  · rw [feedbackSojournCDF_of_lt_zero lam mu q x (hw.trans_lt hw₂),
      feedbackSojournCDF_of_lt_zero lam mu q x hw₂]
  push Not at hw₂
  by_cases hw₁ : w₁ < 0
  · rw [feedbackSojournCDF_of_lt_zero lam mu q x hw₁]
    exact feedbackSojournCDF_nonneg hlam hmu hq0 hq1 hx w₂ i j
  push Not at hw₁
  rw [feedbackSojournCDF_def, feedbackSojournCDF_def]
  split_ifs with h
  · rw [feedbackSojournCDFWith_def, feedbackSojournCDFWith_def]
    simp only [hw₁, hw₂, ↓reduceIte]
    have hsplit : w₂ = w₁ + (w₂ - w₁) := by ring
    have hsurv : feedbackSurvivalVecWith (feedbackCutoff x) lam mu q x w₂
        ⟨i, j, h.1, h.2.1, h.2.2⟩ ≤
        feedbackSurvivalVecWith (feedbackCutoff x) lam mu q x w₁
        ⟨i, j, h.1, h.2.1, h.2.2⟩ := by
      rw [feedbackSurvivalVecWith_def, feedbackSurvivalVecWith_def, hsplit,
        Matrix.exp_add_smul, ← Matrix.mulVec_mulVec]
      change ∑ s', NormedSpace.exp (w₁ • feedbackSubGenN (feedbackCutoff x) lam mu q x)
          ⟨i, j, h.1, h.2.1, h.2.2⟩ s' *
          feedbackSurvivalVecWith (feedbackCutoff x) lam mu q x (w₂ - w₁) s' ≤
        ∑ s', NormedSpace.exp (w₁ • feedbackSubGenN (feedbackCutoff x) lam mu q x)
          ⟨i, j, h.1, h.2.1, h.2.2⟩ s' * 1
      refine Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left
        (feedbackSurvivalVecWith_le_one hlam hmu hq0 hq1 (sub_nonneg.mpr hw)
          (feedbackJoinProb_add_one_eq_zero_of_le hx le_rfl) s')
        (exp_smul_feedbackSubGenN_apply_nonneg hlam hmu hq0 hq1 hw₁ _ s')
    linarith
  · exact le_rfl

private lemma hasDerivAt_feedbackSurvivalVecWith {M : ℕ} {lam mu q x : ℝ}
    (hpos : lam + mu ≠ 0) (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0)
    (s : FeedbackTransient M) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ feedbackSurvivalVecWith M lam mu q x u s)
      (-feedbackSojournPDFWith M lam mu q x t s) t := by
  let Q := feedbackSubGenN M lam mu q x
  have hd_mat := Matrix.hasDerivAt_exp_smul Q t
  have hd_entry : ∀ s' : FeedbackTransient M,
      HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • Q) s s')
        ((NormedSpace.exp (t • Q) * Q) s s') t := fun s' ↦
    HasFDerivAtFilter.of_isLittleOTVS (((hd_mat.isLittleOTVS.proj s).proj s'))
  have hd_sum : HasDerivAt (fun u : ℝ ↦ feedbackSurvivalVecWith M lam mu q x u s)
      (∑ s' : FeedbackTransient M, (NormedSpace.exp (t • Q) * Q) s s' * 1) t := by
    change HasDerivAt (fun u : ℝ ↦ ∑ s' : FeedbackTransient M, NormedSpace.exp (u • Q) s s' * 1)
      (∑ s' : FeedbackTransient M, (NormedSpace.exp (t • Q) * Q) s s' * 1) t
    induction (Finset.univ : Finset (FeedbackTransient M)) using Finset.induction_on with
    | empty => simpa using hasDerivAt_const t (0 : ℝ)
    | @insert a S ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((hd_entry a).mul_const (1 : ℝ)).add ih
  have heval : (∑ s' : FeedbackTransient M, (NormedSpace.exp (t • Q) * Q) s s' * 1) =
      -feedbackSojournPDFWith M lam mu q x t s := by
    have hvec : (NormedSpace.exp (t • Q) * Q) *ᵥ (fun _ ↦ (1 : ℝ)) =
        -feedbackSojournPDFWith M lam mu q x t := by
      rw [← Matrix.mulVec_mulVec, feedbackSubGenN_mulVec_one hpos hjoin, Matrix.mulVec_neg]
      rfl
    simpa [Matrix.mulVec, dotProduct] using congr_fun hvec s
  exact heval ▸ hd_sum

/-- Fundamental theorem of calculus representation $F_s^{(M, x)}(w) = \int_0^w f_s^{(M, x)}(t)\,dt$
for $w \ge 0$. -/
theorem feedbackSojournCDFWith_eq_intervalIntegral {M : ℕ} {lam mu q x w : ℝ}
    (hpos : lam + mu ≠ 0) (hw : 0 ≤ w) (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0)
    (s : FeedbackTransient M) :
    feedbackSojournCDFWith M lam mu q x w s =
      ∫ t in (0 : ℝ)..w, feedbackSojournPDFWith M lam mu q x t s := by
  let Q := feedbackSubGenN M lam mu q x
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) w,
      HasDerivAt (fun u : ℝ ↦ 1 - feedbackSurvivalVecWith M lam mu q x u s)
        (feedbackSojournPDFWith M lam mu q x t s) t := fun t _ ↦ by
    have hsub := (hasDerivAt_const t (1 : ℝ)).sub
      (hasDerivAt_feedbackSurvivalVecWith (q := q) hpos hjoin s t)
    rwa [zero_sub, neg_neg] at hsub
  have hcont : IntervalIntegrable (fun t : ℝ ↦ feedbackSojournPDFWith M lam mu q x t s)
      volume 0 w := by
    refine Continuous.intervalIntegrable ?_ 0 w
    change Continuous (fun t : ℝ ↦
      ∑ s', NormedSpace.exp (t • Q) s s' * feedbackExitRateVec M mu q s')
    exact continuous_finsetSum _ fun s' _ ↦
      ((continuous_apply_apply s s').comp (Matrix.continuous_exp_smul Q)).mul continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont]
  simp [feedbackSojournCDFWith_def, feedbackSurvivalVecWith_def, hw, Matrix.one_mulVec]

/-- Properness of the sojourn time distribution:
$\lim_{w \to \infty} F_{i,j}^{(x)}(w) = 1$ for every transient state $(i, j)$. -/
theorem tendsto_feedbackSojournCDF_atTop {lam mu q x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hx : 0 ≤ x)
    {i j : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ feedbackCutoff x) :
    Tendsto (fun w : ℝ ↦ feedbackSojournCDF lam mu q x w i j) atTop (𝓝 1) := by
  let M := feedbackCutoff x
  let s : FeedbackTransient M := ⟨i, j, hi1, hij, hj⟩
  let P := feedbackTransProbNWith M lam mu q 0 x
  have hjoin := feedbackJoinProb_add_one_eq_zero_of_le hx le_rfl
  have hρ := perronRoot_feedbackTransProbNWith_lt_one hlam hmu hq0 hq1 le_rfl hjoin
  have hP_nn := feedbackTransProbNWith_nonneg (M := M) (x := x) hlam hmu.le hq0.le hq1 le_rfl
  have hP_sub := isRowSubstochastic_feedbackTransProbNWith hlam hmu hq0.le hq1 le_rfl hjoin
  have hpos : lam + mu ≠ 0 := by linarith
  have hsurv_zero : Tendsto (fun w : ℝ ↦ feedbackSurvivalVecWith M lam mu q x w s) atTop (𝓝 0) := by
    have hpow_zero : Tendsto (fun n : ℕ ↦ ((P ^ n) *ᵥ fun _ ↦ (1 : ℝ)) s) atTop (𝓝 0) :=
      (hasSum_mulVec_of_perronRoot_lt_one hρ (fun _ ↦ 1) s).summable.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at hpow_zero ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hpow_zero (ε / 2) (half_pos hε)
    have hpoly : Tendsto (fun w : ℝ ↦
        ∑ n ∈ Finset.range N,
          Real.exp (-((lam + mu) * w)) * (((lam + mu) * w) ^ n / (n.factorial : ℝ)))
        atTop (𝓝 0) := by
      have hterm : ∀ n : ℕ, Tendsto (fun w : ℝ ↦
          Real.exp (-((lam + mu) * w)) * (((lam + mu) * w) ^ n / (n.factorial : ℝ)))
          atTop (𝓝 0) := fun n ↦ by
        have hcomp : Tendsto (fun u : ℝ ↦ u ^ n * Real.exp (-u) / (n.factorial : ℝ))
            atTop (𝓝 (0 / (n.factorial : ℝ))) :=
          (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).div_const _
        rw [zero_div] at hcomp
        have hmul : Tendsto (fun w : ℝ ↦ (lam + mu) * w) atTop atTop :=
          Tendsto.const_mul_atTop (by linarith) tendsto_id
        refine (hcomp.comp hmul).congr fun w ↦ ?_
        dsimp [Function.comp_def]; ring
      clear hN
      induction N with
      | zero => simp
      | succ N ih =>
        simpa only [Finset.sum_range_succ, add_zero] using ih.add (hterm N)
    obtain ⟨W₀, hW₀⟩ := (Metric.tendsto_atTop.mp hpoly) (ε / 2) (half_pos hε)
    refine ⟨max W₀ 0, fun w hw ↦ ?_⟩
    have hw0 : 0 ≤ w := (le_max_right W₀ 0).trans hw
    have hwW : W₀ ≤ w := (le_max_left W₀ 0).trans hw
    have hsum := hasSum_exp_smul_mulVec_feedbackSubGenN (M := M) (lam := lam) (mu := mu) (q := q)
      (x := x) hpos w (fun _ ↦ 1) s
    have hcoeff_nn : ∀ n : ℕ,
        0 ≤ Real.exp (-((lam + mu) * w)) * (((lam + mu) * w) ^ n / (n.factorial : ℝ)) := fun n ↦
      mul_nonneg (Real.exp_pos _).le
        (div_nonneg (pow_nonneg (mul_nonneg (by linarith) hw0) n) (Nat.cast_nonneg _))
    have hscalar : HasSum (fun n : ℕ ↦
        Real.exp (-((lam + mu) * w)) * (((lam + mu) * w) ^ n / (n.factorial : ℝ))) 1 := by
      have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((lam + mu) * w)).mul_left
        (Real.exp (-((lam + mu) * w)))
      rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
      exact h.congr_fun fun n ↦ by simp only [smul_eq_mul]; ring
    have hsurv_split := hsum.summable.sum_add_tsum_nat_add N
    rw [hsum.tsum_eq] at hsurv_split
    have hhead_bound : (∑ n ∈ Finset.range N,
        Real.exp (-((lam + mu) * w)) * (((lam + mu) * w) ^ n / (n.factorial : ℝ)) *
          ((P ^ n) *ᵥ fun _ ↦ (1 : ℝ)) s) < ε / 2 := by
      have hle : (∑ n ∈ Finset.range N,
          Real.exp (-((lam + mu) * w)) * (((lam + mu) * w) ^ n / (n.factorial : ℝ)) *
            ((P ^ n) *ᵥ fun _ ↦ (1 : ℝ)) s) ≤
          ∑ n ∈ Finset.range N,
            Real.exp (-((lam + mu) * w)) * (((lam + mu) * w) ^ n / (n.factorial : ℝ)) := by
        refine Finset.sum_le_sum fun n _ ↦ mul_le_of_le_one_right (hcoeff_nn n) ?_
        simpa [Matrix.mulVec, dotProduct] using (hP_sub.pow n).2 s
      have hdist := hW₀ w hwW
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (Finset.sum_nonneg fun n _ ↦ hcoeff_nn n)] at hdist
      exact hle.trans_lt hdist
    have htail_bound : (∑' n : ℕ,
        Real.exp (-((lam + mu) * w)) * (((lam + mu) * w) ^ (n + N) / ((n + N).factorial : ℝ)) *
          ((P ^ (n + N)) *ᵥ fun _ ↦ (1 : ℝ)) s) ≤ ε / 2 := by
      have hsumm_rhs : Summable (fun n : ℕ ↦
          (Real.exp (-((lam + mu) * w)) * (((lam + mu) * w) ^ (n + N) / ((n + N).factorial : ℝ))) *
            (ε / 2)) :=
        ((summable_nat_add_iff N).mpr hscalar.summable).mul_right (ε / 2)
      have hsumm_lhs : Summable (fun n : ℕ ↦
          Real.exp (-((lam + mu) * w)) * (((lam + mu) * w) ^ (n + N) / ((n + N).factorial : ℝ)) *
            ((P ^ (n + N)) *ᵥ fun _ ↦ (1 : ℝ)) s) :=
        (summable_nat_add_iff N).mpr hsum.summable
      have hle_tsum := hsumm_lhs.tsum_le_tsum (fun n ↦ by
        have hpn := hN (n + N) (by omega)
        have hpn_nn : 0 ≤ ((P ^ (n + N)) *ᵥ fun _ ↦ (1 : ℝ)) s := by
          change 0 ≤ ∑ u, (P ^ (n + N)) s u * 1
          exact Finset.sum_nonneg fun u _ ↦ by
            simpa only [mul_one] using Matrix.pow_apply_nonneg hP_nn (n + N) s u
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hpn_nn] at hpn
        exact mul_le_mul_of_nonneg_left hpn.le (hcoeff_nn (n + N))) hsumm_rhs
      rw [tsum_mul_right] at hle_tsum
      have htail_coeff_le : (∑' n : ℕ, Real.exp (-((lam + mu) * w)) *
          (((lam + mu) * w) ^ (n + N) / ((n + N).factorial : ℝ))) ≤ 1 := by
        have hsp := hscalar.summable.sum_add_tsum_nat_add N
        rw [hscalar.tsum_eq] at hsp
        have hfin_nn : 0 ≤ ∑ n ∈ Finset.range N, Real.exp (-((lam + mu) * w)) *
            (((lam + mu) * w) ^ n / (n.factorial : ℝ)) :=
          Finset.sum_nonneg fun n _ ↦ hcoeff_nn n
        linarith
      nlinarith
    have hsurv_nn := feedbackSurvivalVecWith_nonneg (x := x) hlam hmu hq0.le hq1 hw0 s
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hsurv_nn]
    dsimp only [P] at hhead_bound htail_bound
    rw [feedbackSurvivalVecWith_def]
    linarith
  have hcdf_eq : ∀ᶠ w : ℝ in atTop,
      feedbackSojournCDF lam mu q x w i j = 1 - feedbackSurvivalVecWith M lam mu q x w s := by
    refine Filter.eventually_atTop.mpr ⟨0, fun w hw ↦ ?_⟩
    rw [feedbackSojournCDF_def, dite_eq_left_of_eq_true (eq_true ⟨hi1, hij, hj⟩),
      feedbackSojournCDFWith_def]
    split_ifs with h1
    · rfl
    · exact absurd hw h1
  simpa using (tendsto_const_nhds.sub hsurv_zero).congr' (hcdf_eq.mono fun _ h ↦ h.symm)

end SojournCDFAndPDF

/-! ### 3. Laplace-Stieltjes Transform Identity -/

section LaplaceTransform

private lemma feedbackTransProbNC_eq_smul {lam mu q : ℝ} (hpos : lam + mu ≠ 0)
    (α : ℂ) (x : ℝ) :
    feedbackTransProbNC lam mu q α x =
      (((lam : ℂ) + (mu : ℂ)) / ((lam : ℂ) + (mu : ℂ) + α)) •
        (feedbackTransProbN lam mu q 0 x).map Complex.ofReal := by
  have hpos_c : (lam : ℂ) + (mu : ℂ) ≠ 0 := by exact_mod_cast hpos
  ext s s'
  rw [feedbackTransProbNC_def, Matrix.smul_apply, Matrix.map_apply, feedbackTransProbN_def,
    smul_eq_mul]
  dsimp only
  simp only [add_zero]
  by_cases hdenα : (lam : ℂ) + (mu : ℂ) + α = 0
  · simp [hdenα]
  · split_ifs <;> simp [hpos_c] <;> field_simp [hpos_c, hdenα]

private lemma integrableOn_pow_mul_cexp_neg_mul_Ioi (n : ℕ) {w : ℂ} (hw : 0 < w.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ n * Complex.exp (-(w * (t : ℂ)))) (Set.Ioi 0) := by
  refine (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi n hw).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le, Complex.norm_exp]
  simp

private lemma integral_pow_mul_cexp_neg_mul_Ioi (n : ℕ) {w : ℂ} (hw : 0 < w.re) :
    ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ n * Complex.exp (-(w * (t : ℂ))) =
      (n.factorial : ℂ) / w ^ (n + 1) := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have hexp_tendsto : ∀ k : ℕ,
      Tendsto (fun u : ℝ ↦ -((u : ℂ) ^ k * Complex.exp (-(w * (u : ℂ))) / w)) atTop (𝓝 0) := by
    intro k
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hreal : Tendsto (fun u : ℝ ↦ u ^ k * Real.exp (-(w.re * u)) / ‖w‖)
        atTop (𝓝 (0 / ‖w‖)) := by
      have h1 : Tendsto (fun u : ℝ ↦ u ^ k * Real.exp (-(w.re * u))) atTop (𝓝 0) := by
        have h2 : Tendsto (fun u : ℝ ↦ (w.re * u) ^ k * Real.exp (-(w.re * u)) / w.re ^ k)
            atTop (𝓝 (0 / w.re ^ k)) :=
          ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
            (Tendsto.const_mul_atTop hw tendsto_id)).div_const _
        rw [zero_div] at h2
        refine h2.congr fun u ↦ ?_
        rw [mul_pow]
        field_simp [hw.ne']
      exact h1.div_const _
    rw [zero_div] at hreal
    refine hreal.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    rw [norm_neg, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu,
      Complex.norm_exp]
    simp
  have hd_lin : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ -(w * (u : ℂ))) (-w) t := fun t ↦
    (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul w).neg).congr_deriv (by simp)
  induction n with
  | zero =>
    have hd : ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun u : ℝ ↦ -((u : ℂ) ^ 0 * Complex.exp (-(w * (u : ℂ))) / w))
          ((t : ℂ) ^ 0 * Complex.exp (-(w * (t : ℂ)))) t := fun t _ ↦ by
      simp only [pow_zero, one_mul]
      have h2 := (((Complex.hasDerivAt_exp (-(w * (t : ℂ)))).comp t (hd_lin t)).div_const w).neg
      refine h2.congr_deriv ?_
      field_simp [hw0]
    have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hd
      (integrableOn_pow_mul_cexp_neg_mul_Ioi 0 hw) (hexp_tendsto 0)
    simp only [Complex.ofReal_zero, pow_zero, one_mul, mul_zero, zero_sub, neg_neg] at hint
    simpa using hint
  | succ n ih =>
    let g : ℝ → ℂ := fun t ↦
      (t : ℂ) ^ (n + 1) * Complex.exp (-(w * (t : ℂ))) -
        (((n + 1 : ℕ) : ℂ) / w) * ((t : ℂ) ^ n * Complex.exp (-(w * (t : ℂ))))
    have hd : ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun u : ℝ ↦ -((u : ℂ) ^ (n + 1) * Complex.exp (-(w * (u : ℂ))) / w))
          (g t) t := fun t _ ↦ by
      have hp : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ (n + 1))
          (((n + 1 : ℕ) : ℂ) * (t : ℂ) ^ n) t :=
        ((Complex.ofRealCLM.hasDerivAt (x := t)).pow (n + 1)).congr_deriv (by simp)
      have he : HasDerivAt (fun u : ℝ ↦ Complex.exp (-(w * (u : ℂ))))
          (Complex.exp (-(w * (t : ℂ))) * (-w)) t :=
        (Complex.hasDerivAt_exp (-(w * (t : ℂ)))).comp t (hd_lin t)
      have hmul := ((hp.mul he).div_const w).neg
      refine hmul.congr_deriv ?_
      dsimp only [g]
      field_simp [hw0]
      ring
    have hg_int : IntegrableOn g (Set.Ioi 0) :=
      (integrableOn_pow_mul_cexp_neg_mul_Ioi (n + 1) hw).sub
        ((integrableOn_pow_mul_cexp_neg_mul_Ioi n hw).const_mul _)
    have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hd hg_int
      (hexp_tendsto (n + 1))
    simp only [Complex.ofReal_zero, zero_pow (Nat.succ_ne_zero n), zero_mul, zero_div, neg_zero,
      sub_self] at hint
    dsimp only [g] at hint
    rw [MeasureTheory.integral_sub (integrableOn_pow_mul_cexp_neg_mul_Ioi (n + 1) hw)
      ((integrableOn_pow_mul_cexp_neg_mul_Ioi n hw).const_mul _),
      MeasureTheory.integral_const_mul, ih] at hint
    have hsub : (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (n + 1) * Complex.exp (-(w * (t : ℂ)))) =
        (((n + 1 : ℕ) : ℂ) / w) * ((n.factorial : ℂ) / w ^ (n + 1)) :=
      sub_eq_zero.mp hint
    rw [hsub, Nat.factorial_succ, Nat.cast_mul, pow_succ w (n + 1)]
    field_simp [hw0]

private lemma complexLaplaceSeries_poisson {lam mu q x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hx : 0 ≤ x)
    {α : ℂ} (hα : 0 ≤ α.re) :
    let M := feedbackCutoff x
    let P₀ := feedbackTransProbN lam mu q 0 x
    let qExit := feedbackExitRateVec M mu q
    let w : ℂ := α + ((lam : ℂ) + (mu : ℂ))
    let v : FeedbackTransient M → ℂ := fun u ↦
      ∑' n : ℕ, (((lam : ℂ) + (mu : ℂ)) ^ n / w ^ (n + 1)) * (((P₀ ^ n) *ᵥ qExit) u : ℂ)
    ((1 : Matrix _ _ ℂ) - feedbackTransProbNC lam mu q α x) *ᵥ v =
      fun u ↦ (((mu : ℂ) * (q : ℂ) / ((lam : ℂ) + (mu : ℂ) + α)) *
        (feedbackPosOneIndicator M u : ℂ)) := by
  intro M P₀ qExit w v
  have hΛ : 0 < lam + mu := by linarith
  have hw_re : 0 < w.re := by
    change (α + ((lam : ℂ) + (mu : ℂ))).re > 0
    simp; linarith
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_re
  have hjoin := feedbackJoinProb_add_one_eq_zero_of_le hx le_rfl
  have hρ₀ : P₀.perronRoot < 1 := by
    dsimp only [P₀]; rw [← feedbackTransProbNWith_cutoff]
    exact perronRoot_feedbackTransProbNWith_lt_one hlam hmu hq0 hq1 le_rfl hjoin
  have hP₀_nn : ∀ u v', 0 ≤ P₀ u v' :=
    feedbackTransProbN_nonneg hlam hmu.le hq0.le hq1 le_rfl
  have hqExit_nn : ∀ u, 0 ≤ qExit u := fun u ↦ by
    dsimp only [qExit]; rw [feedbackExitRateVec_def]; split_ifs <;> positivity
  have ha_nn : ∀ (n : ℕ) (u : FeedbackTransient M), 0 ≤ ((P₀ ^ n) *ᵥ qExit) u := fun n u ↦ by
    change 0 ≤ ∑ v', (P₀ ^ n) u v' * qExit v'
    exact Finset.sum_nonneg fun v' _ ↦
      mul_nonneg (Matrix.pow_apply_nonneg hP₀_nn n u v') (hqExit_nn v')
  have hseries_summable : ∀ u : FeedbackTransient M,
      Summable (fun n : ℕ ↦
        (((lam : ℂ) + (mu : ℂ)) ^ n / w ^ (n + 1)) * (((P₀ ^ n) *ᵥ qExit) u : ℂ)) := by
    intro u
    refine Summable.of_norm_bounded (g := fun n : ℕ ↦ ((P₀ ^ n) *ᵥ qExit) u / (lam + mu))
      ((hasSum_mulVec_of_perronRoot_lt_one hρ₀ qExit u).summable.div_const (lam + mu)) fun n ↦ ?_
    have hΛ_c : ‖(lam : ℂ) + (mu : ℂ)‖ = lam + mu := by
      rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg hΛ.le]
    rw [norm_mul, norm_div, norm_pow, norm_pow, hΛ_c, Complex.norm_real,
      Real.norm_of_nonneg (ha_nn n u)]
    have hw_le : lam + mu ≤ ‖w‖ := by
      have hw_re_ge : lam + mu ≤ w.re := by
        change lam + mu ≤ (α + ((lam : ℂ) + (mu : ℂ))).re; simp; linarith
      exact hw_re_ge.trans ((le_abs_self _).trans (Complex.abs_re_le_norm w))
    have hquot : (lam + mu) ^ n / ‖w‖ ^ (n + 1) ≤ 1 / (lam + mu) := by
      rw [div_le_div_iff₀ (pow_pos (hΛ.trans_le hw_le) _) hΛ, one_mul, ← pow_succ]
      exact pow_le_pow_left₀ hΛ.le hw_le (n + 1)
    calc (lam + mu) ^ n / ‖w‖ ^ (n + 1) * ((P₀ ^ n) *ᵥ qExit) u
        ≤ (1 / (lam + mu)) * ((P₀ ^ n) *ᵥ qExit) u :=
          mul_le_mul_of_nonneg_right hquot (ha_nn n u)
      _ = ((P₀ ^ n) *ᵥ qExit) u / (lam + mu) := by ring
  ext u
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, feedbackTransProbNC_eq_smul hΛ.ne',
    Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  have hstep : ∀ n : ℕ,
      (∑ u', (P₀.map Complex.ofReal) u u' * (((P₀ ^ n) *ᵥ qExit) u' : ℂ)) =
        (((P₀ ^ (n + 1)) *ᵥ qExit) u : ℂ) := by
    intro n
    have hreal : ((P₀ ^ (n + 1)) *ᵥ qExit) u = ∑ u', P₀ u u' * ((P₀ ^ n) *ᵥ qExit) u' := by
      rw [pow_succ', ← Matrix.mulVec_mulVec]; rfl
    rw [hreal]; push_cast; rfl
  have hmul_sum : (∑ u', (P₀.map Complex.ofReal) u u' * v u') =
      ∑' n : ℕ, (((lam : ℂ) + (mu : ℂ)) ^ n / w ^ (n + 1)) *
        (((P₀ ^ (n + 1)) *ᵥ qExit) u : ℂ) := by
    change (∑ u', (P₀.map Complex.ofReal) u u' *
        ∑' n : ℕ, (((lam : ℂ) + (mu : ℂ)) ^ n / w ^ (n + 1)) *
          (((P₀ ^ n) *ᵥ qExit) u' : ℂ)) = _
    simp_rw [← Summable.tsum_mul_left _ (hseries_summable _)]
    rw [← Summable.tsum_finsetSum (fun u' _ ↦ (hseries_summable u').mul_left _)]
    refine tsum_congr fun n ↦ ?_
    rw [← hstep n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u' _ ↦ ?_
    dsimp only [Matrix.map_apply]
    exact mul_left_comm _ _ _
  rw [hmul_sum]
  have hsplit : v u = (((lam : ℂ) + (mu : ℂ)) ^ 0 / w ^ (0 + 1)) * (((P₀ ^ 0) *ᵥ qExit) u : ℂ) +
      ∑' n : ℕ, (((lam : ℂ) + (mu : ℂ)) ^ (n + 1) / w ^ (n + 1 + 1)) *
        (((P₀ ^ (n + 1)) *ᵥ qExit) u : ℂ) :=
    (hseries_summable u).tsum_eq_zero_add
  rw [hsplit]
  have hshift_rhs_summ : Summable (fun n : ℕ ↦
      (((lam : ℂ) + (mu : ℂ)) ^ n / w ^ (n + 1)) *
        (((P₀ ^ (n + 1)) *ᵥ qExit) u : ℂ)) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ ↦ ((P₀ ^ (n + 1)) *ᵥ qExit) u / (lam + mu))
      (((summable_nat_add_iff 1).mpr
        (hasSum_mulVec_of_perronRoot_lt_one hρ₀ qExit u).summable).div_const (lam + mu)) fun n ↦ ?_
    have hΛ_c : ‖(lam : ℂ) + (mu : ℂ)‖ = lam + mu := by
      rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg hΛ.le]
    rw [norm_mul, norm_div, norm_pow, norm_pow, hΛ_c, Complex.norm_real,
      Real.norm_of_nonneg (ha_nn (n + 1) u)]
    have hw_le : lam + mu ≤ ‖w‖ := by
      have hw_re_ge : lam + mu ≤ w.re := by
        change lam + mu ≤ (α + ((lam : ℂ) + (mu : ℂ))).re; simp; linarith
      exact hw_re_ge.trans ((le_abs_self _).trans (Complex.abs_re_le_norm w))
    have hquot : (lam + mu) ^ n / ‖w‖ ^ (n + 1) ≤ 1 / (lam + mu) := by
      rw [div_le_div_iff₀ (pow_pos (hΛ.trans_le hw_le) _) hΛ, one_mul, ← pow_succ]
      exact pow_le_pow_left₀ hΛ.le hw_le (n + 1)
    calc (lam + mu) ^ n / ‖w‖ ^ (n + 1) * ((P₀ ^ (n + 1)) *ᵥ qExit) u
        ≤ (1 / (lam + mu)) * ((P₀ ^ (n + 1)) *ᵥ qExit) u :=
          mul_le_mul_of_nonneg_right hquot (ha_nn (n + 1) u)
      _ = ((P₀ ^ (n + 1)) *ᵥ qExit) u / (lam + mu) := by ring
  have hshift : (∑' n : ℕ, (((lam : ℂ) + (mu : ℂ)) ^ (n + 1) / w ^ (n + 1 + 1)) *
      (((P₀ ^ (n + 1)) *ᵥ qExit) u : ℂ)) =
      (((lam : ℂ) + (mu : ℂ)) / w) *
        ∑' n : ℕ, (((lam : ℂ) + (mu : ℂ)) ^ n / w ^ (n + 1)) *
          (((P₀ ^ (n + 1)) *ᵥ qExit) u : ℂ) := by
    rw [← hshift_rhs_summ.tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [pow_succ, pow_succ w (n + 1)]
    field_simp [hw_ne]
  rw [hshift]
  have hw_eq : (lam : ℂ) + (mu : ℂ) + α = w := by dsimp [w]; ring
  rw [hw_eq]
  simp only [pow_zero, one_div, Matrix.one_mulVec]
  have hq_eq : (qExit u : ℂ) = ((mu : ℂ) * (q : ℂ)) * (feedbackPosOneIndicator M u : ℂ) := by
    dsimp only [qExit]
    rw [feedbackExitRateVec_def, feedbackPosOneIndicator_def]
    split_ifs <;> simp
  rw [hq_eq]
  field_simp [hw_ne]
  ring

/-- **Complex Laplace-Stieltjes transform identity (`\label{eq: Laplace1}`, lines 632–636)**:
for every $\alpha \in \mathbb{C}$ with $\mathrm{Re}(\alpha) \ge 0$,
$\widetilde{F}_{i,j}^{(x)}(\alpha) = \int_0^\infty e^{-\alpha t} f_{i,j}^{(x)}(t)\,dt$ agrees
with the complex resolvent `feedbackGammaNC`. -/
theorem feedbackSojournPDF_complexLaplace_eq_gammaNC {lam mu q x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hx : 0 ≤ x)
    {α : ℂ} (hα : 0 ≤ α.re)
    (s : FeedbackTransient (feedbackCutoff x)) :
    (∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (-α * (t : ℂ)) *
          (feedbackSojournPDF lam mu q x t s.pos s.total : ℂ)) =
      feedbackGammaNC lam mu q α x s := by
  let M := feedbackCutoff x
  let P₀ := feedbackTransProbN lam mu q 0 x
  let qExit := feedbackExitRateVec M mu q
  let Λ : ℝ := lam + mu
  have hΛ : 0 < Λ := by dsimp [Λ]; linarith
  let w : ℂ := α + ((lam : ℂ) + (mu : ℂ))
  have hw_re : 0 < w.re := by
    change (α + ((lam : ℂ) + (mu : ℂ))).re > 0
    simp; linarith
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_re
  have hjoin := feedbackJoinProb_add_one_eq_zero_of_le hx le_rfl
  have hP₀_eq : feedbackTransProbNWith M lam mu q 0 x = P₀ :=
    feedbackTransProbNWith_cutoff _ _ _ _ _
  have hρ₀ : P₀.perronRoot < 1 := by
    rw [← hP₀_eq]
    exact perronRoot_feedbackTransProbNWith_lt_one hlam hmu hq0 hq1 le_rfl hjoin
  have hP₀_nn : ∀ u v, 0 ≤ P₀ u v :=
    feedbackTransProbN_nonneg hlam hmu.le hq0.le hq1 le_rfl
  have hqExit_nn : ∀ u, 0 ≤ qExit u := fun u ↦ by
    dsimp only [qExit]; rw [feedbackExitRateVec_def]; split_ifs <;> positivity
  have ha_nn : ∀ (n : ℕ) (u : FeedbackTransient M), 0 ≤ ((P₀ ^ n) *ᵥ qExit) u := fun n u ↦ by
    change 0 ≤ ∑ v, (P₀ ^ n) u v * qExit v
    exact Finset.sum_nonneg fun v _ ↦
      mul_nonneg (Matrix.pow_apply_nonneg hP₀_nn n u v) (hqExit_nn v)
  have ha_hasSum : ∀ u : FeedbackTransient M,
      HasSum (fun n : ℕ ↦ ((P₀ ^ n) *ᵥ qExit) u)
        ((((1 : Matrix _ _ ℝ) - P₀)⁻¹ *ᵥ qExit) u) := fun u ↦
    hasSum_mulVec_of_perronRoot_lt_one hρ₀ qExit u
  let term : FeedbackTransient M → ℕ → ℝ → ℂ := fun u n t ↦
    ((((lam : ℂ) + (mu : ℂ)) ^ n / (n.factorial : ℂ)) * (((P₀ ^ n) *ᵥ qExit) u : ℂ)) *
      ((t : ℂ) ^ n * Complex.exp (-(w * (t : ℂ))))
  have hterm_int : ∀ (u : FeedbackTransient M) (n : ℕ),
      IntegrableOn (term u n) (Set.Ioi 0) := fun u n ↦
    (integrableOn_pow_mul_cexp_neg_mul_Ioi n hw_re).const_mul _
  have hterm_eval : ∀ (u : FeedbackTransient M) (n : ℕ),
      (∫ t in Set.Ioi (0 : ℝ), term u n t) =
        (((lam : ℂ) + (mu : ℂ)) ^ n / w ^ (n + 1)) * (((P₀ ^ n) *ᵥ qExit) u : ℂ) := by
    intro u n
    dsimp only [term]
    rw [MeasureTheory.integral_const_mul, integral_pow_mul_cexp_neg_mul_Ioi n hw_re]
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hfac, hw_ne]
  let v : FeedbackTransient M → ℂ := fun u ↦
    ∑' n : ℕ, (((lam : ℂ) + (mu : ℂ)) ^ n / w ^ (n + 1)) * (((P₀ ^ n) *ᵥ qExit) u : ℂ)
  have hint_eq_v : ∀ u : FeedbackTransient M,
      (∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (-α * (t : ℂ)) *
          (feedbackSojournPDF lam mu q x t u.pos u.total : ℂ)) = v u := by
    intro u
    have hpoint : ∀ t ∈ Set.Ioi (0 : ℝ),
        HasSum (fun n : ℕ ↦ term u n t)
          (Complex.exp (-α * (t : ℂ)) *
            (feedbackSojournPDF lam mu q x t u.pos u.total : ℂ)) := by
      intro t _
      have hpdf : feedbackSojournPDF lam mu q x t u.pos u.total =
          feedbackSojournPDFWith M lam mu q x t u := by
        rw [feedbackSojournPDF_def,
          dite_eq_left_of_eq_true (eq_true ⟨u.pos_ge, u.pos_le, u.total_le⟩)]
      rw [hpdf, feedbackSojournPDFWith_def]
      have hreal := hasSum_exp_smul_mulVec_feedbackSubGenN (M := M) (lam := lam) (mu := mu)
        (q := q) (x := x) hΛ.ne' t qExit u
      have hc := (hreal.map Complex.ofRealCLM Complex.ofRealCLM.continuous).mul_left
        (Complex.exp (-α * (t : ℂ)))
      refine hc.congr_fun fun n ↦ ?_
      dsimp only [term, Complex.ofRealCLM_apply, Function.comp_def]
      rw [hP₀_eq]
      push_cast
      rw [mul_pow]
      have hexp_mul : Complex.exp (-α * (t : ℂ)) *
          Complex.exp (-(((lam : ℂ) + (mu : ℂ)) * (t : ℂ))) = Complex.exp (-(w * (t : ℂ))) := by
        rw [← Complex.exp_add]; congr 1; dsimp [w]; ring
      calc (((lam : ℂ) + (mu : ℂ)) ^ n / (n.factorial : ℂ)) *
            (((P₀ ^ n) *ᵥ qExit) u : ℂ) *
            ((t : ℂ) ^ n * Complex.exp (-(w * (t : ℂ))))
          = (Complex.exp (-α * (t : ℂ)) *
              Complex.exp (-(((lam : ℂ) + (mu : ℂ)) * (t : ℂ)))) *
              (((lam : ℂ) + (mu : ℂ)) ^ n / (n.factorial : ℂ)) *
              (((P₀ ^ n) *ᵥ qExit) u : ℂ) * (t : ℂ) ^ n := by rw [← hexp_mul]; ring
        _ = Complex.exp (-α * (t : ℂ)) *
              (Complex.exp (-(((lam : ℂ) + (mu : ℂ)) * (t : ℂ))) *
                (((lam : ℂ) + (mu : ℂ)) ^ n * (t : ℂ) ^ n / (n.factorial : ℂ)) *
                (((P₀ ^ n) *ᵥ qExit) u : ℂ)) := by ring
    have hnorm_sum : Summable (fun n : ℕ ↦ ∫ t in Set.Ioi (0 : ℝ), ‖term u n t‖) := by
      have hdom : ∀ n : ℕ, (∫ t in Set.Ioi (0 : ℝ), ‖term u n t‖) ≤
          ((P₀ ^ n) *ᵥ qExit) u / Λ := by
        intro n
        have hΛ_c : ‖(lam : ℂ) + (mu : ℂ)‖ = Λ := by
          rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg hΛ.le]
        have hrew : (∫ t in Set.Ioi (0 : ℝ), ‖term u n t‖) =
            (Λ ^ n / (n.factorial : ℝ) * ((P₀ ^ n) *ᵥ qExit) u) *
              ∫ t in Set.Ioi (0 : ℝ), t ^ n * Real.exp (-(w.re * t)) := by
          rw [← MeasureTheory.integral_const_mul]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
          dsimp only [term]
          simp [norm_pow, hΛ_c, Complex.norm_exp,
            Real.norm_of_nonneg (ha_nn n u), Real.norm_of_nonneg ht.le, mul_assoc]
        rw [hrew, TauCeti.integral_pow_mul_exp_neg_mul_Ioi n hw_re]
        have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have hval : (Λ ^ n / (n.factorial : ℝ) * ((P₀ ^ n) *ᵥ qExit) u) *
            ((n.factorial : ℝ) / w.re ^ (n + 1)) =
            (Λ ^ n / w.re ^ (n + 1)) * ((P₀ ^ n) *ᵥ qExit) u := by
          field_simp [hfac, hw_re.ne']
        rw [hval]
        have hw_ge : Λ ≤ w.re := by
          change Λ ≤ (α + ((lam : ℂ) + (mu : ℂ))).re; simp; linarith
        have hquot : Λ ^ n / w.re ^ (n + 1) ≤ 1 / Λ := by
          rw [div_le_div_iff₀ (pow_pos (hΛ.trans_le hw_ge) _) hΛ, one_mul, ← pow_succ]
          exact pow_le_pow_left₀ hΛ.le hw_ge (n + 1)
        calc (Λ ^ n / w.re ^ (n + 1)) * ((P₀ ^ n) *ᵥ qExit) u
            ≤ (1 / Λ) * ((P₀ ^ n) *ᵥ qExit) u :=
              mul_le_mul_of_nonneg_right hquot (ha_nn n u)
          _ = ((P₀ ^ n) *ᵥ qExit) u / Λ := by ring
      exact Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        hdom ((ha_hasSum u).summable.div_const Λ)
    have htsum_eq := MeasureTheory.integral_tsum_of_summable_integral_norm
      (fun n ↦ hterm_int u n) hnorm_sum
    have hae_eq : (fun t : ℝ ↦
        Complex.exp (-α * (t : ℂ)) *
          (feedbackSojournPDF lam mu q x t u.pos u.total : ℂ)) =ᵐ[volume.restrict (Set.Ioi 0)]
        fun t : ℝ ↦ ∑' n : ℕ, term u n t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (hpoint t ht).tsum_eq.symm
    rw [MeasureTheory.integral_congr_ae hae_eq, ← htsum_eq]
    exact tsum_congr fun n ↦ hterm_eval u n
  have hden_re : (lam : ℂ) + (mu : ℂ) + α.re ≠ 0 := by
    have hpos_re : (0 : ℝ) < ((lam : ℂ) + (mu : ℂ) + α.re).re := by simp; linarith
    exact fun h ↦ by simp [h] at hpos_re
  have hu : IsUnit ((1 : Matrix _ _ ℂ) - feedbackTransProbNC lam mu q α x) :=
    isUnit_one_sub_feedbackTransProbNC hlam hmu hq0 hq1 hx hα
  rw [hint_eq_v s, feedbackGammaNC_apply_of_ne_zero hden_re]
  have hsol : v = ((1 : Matrix _ _ ℂ) - feedbackTransProbNC lam mu q α x)⁻¹ *ᵥ
      fun u ↦ (((mu : ℂ) * (q : ℂ) / ((lam : ℂ) + (mu : ℂ) + α)) *
        (feedbackPosOneIndicator M u : ℂ)) := by
    calc v = (1 : Matrix _ _ ℂ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = (((1 : Matrix _ _ ℂ) - feedbackTransProbNC lam mu q α x)⁻¹ *
            ((1 : Matrix _ _ ℂ) - feedbackTransProbNC lam mu q α x)) *ᵥ v := by
          rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)]
      _ = _ := by
          rw [← Matrix.mulVec_mulVec]
          exact congrArg (((1 : Matrix _ _ ℂ) - feedbackTransProbNC lam mu q α x)⁻¹ *ᵥ ·)
            (complexLaplaceSeries_poisson hlam hmu hq0 hq1 hx hα)
  exact congrFun hsol s

/-- **Real Laplace-Stieltjes transform identity**:
for every $\alpha \ge 0$,
$\int_0^\infty e^{-\alpha t} f_{i,j}^{(x)}(t)\,dt = \mathbb{E}[e^{-\alpha W_{i,j}^{(x)}}]$. -/
theorem feedbackSojournPDF_laplace_eq_gamma {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha) (hx : 0 ≤ x)
    {i j : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ feedbackCutoff x) :
    (∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-alpha * t) * feedbackSojournPDF lam mu q x t i j) =
      feedbackGammaEntryN lam mu q alpha x i j := by
  let s : FeedbackTransient (feedbackCutoff x) := ⟨i, j, hi1, hij, hj⟩
  have hc := feedbackSojournPDF_complexLaplace_eq_gammaNC hlam hmu hq0 hq1 hx
    (α := (alpha : ℂ)) (by simpa using hα) s
  have hre_int : ((∫ t in Set.Ioi (0 : ℝ),
      Complex.exp (-(alpha : ℂ) * (t : ℂ)) *
        (feedbackSojournPDF lam mu q x t i j : ℂ)).re) =
      ∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-alpha * t) * feedbackSojournPDF lam mu q x t i j := by
    have hpos : lam + mu ≠ 0 := by linarith
    have hjoin := feedbackJoinProb_add_one_eq_zero_of_le hx le_rfl
    have hpdf_nn : ∀ t : ℝ, 0 ≤ t →
        0 ≤ feedbackSojournPDFWith (feedbackCutoff x) lam mu q x t s := fun t ht ↦ by
      rw [feedbackSojournPDFWith_def, Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun u _ ↦ mul_nonneg
        (exp_smul_feedbackSubGenN_apply_nonneg hlam hmu hq0.le hq1 ht s u)
        (by rw [feedbackExitRateVec_def]; split_ifs <;> positivity)
    have hsurv_lim : Tendsto
        (fun t : ℝ ↦ feedbackSurvivalVecWith (feedbackCutoff x) lam mu q x t s) atTop (𝓝 0) := by
      have hcdf_lim := tendsto_feedbackSojournCDF_atTop hlam hmu hq0 hq1 hx hi1 hij hj
      have hev : ∀ᶠ t : ℝ in atTop,
          feedbackSurvivalVecWith (feedbackCutoff x) lam mu q x t s =
            1 - feedbackSojournCDF lam mu q x t i j :=
        Filter.eventually_atTop.mpr ⟨0, fun t (ht : 0 ≤ t) ↦ by
          rw [feedbackSojournCDF_def, dite_eq_left_of_eq_true (eq_true ⟨hi1, hij, hj⟩),
            feedbackSojournCDFWith_def]
          simp only [ht, ↓reduceIte]
          ring⟩
      simpa using (tendsto_const_nhds.sub hcdf_lim).congr' (hev.mono fun _ h ↦ h.symm)
    have hint_pdf : IntegrableOn
        (fun t : ℝ ↦ feedbackSojournPDFWith (feedbackCutoff x) lam mu q x t s) (Set.Ioi 0) := by
      have hneg := MeasureTheory.integrableOn_Ioi_deriv_of_nonpos'
        (fun t _ ↦ hasDerivAt_feedbackSurvivalVecWith hpos hjoin s t)
        (fun t (ht : 0 < t) ↦ neg_nonpos.mpr (hpdf_nn t ht.le))
        hsurv_lim
      simpa using hneg.neg
    have hint_real : IntegrableOn
        (fun t : ℝ ↦ Real.exp (-alpha * t) * feedbackSojournPDF lam mu q x t i j) (Set.Ioi 0) := by
      have hrew : (fun t : ℝ ↦ Real.exp (-alpha * t) * feedbackSojournPDF lam mu q x t i j) =
          fun t : ℝ ↦ Real.exp (-alpha * t) *
            feedbackSojournPDFWith (feedbackCutoff x) lam mu q x t s := by
        ext t
        rw [feedbackSojournPDF_def, dite_eq_left_of_eq_true (eq_true ⟨hi1, hij, hj⟩)]
      rw [hrew]
      refine hint_pdf.mono' ?_ ?_
      · have hcont : Continuous (fun t : ℝ ↦ Real.exp (-alpha * t) *
            feedbackSojournPDFWith (feedbackCutoff x) lam mu q x t s) := by
          change Continuous (fun t : ℝ ↦ Real.exp (-alpha * t) *
            ∑ u, NormedSpace.exp (t • feedbackSubGenN (feedbackCutoff x) lam mu q x) s u *
              feedbackExitRateVec (feedbackCutoff x) mu q u)
          refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul ?_
          exact continuous_finsetSum _ fun u _ ↦
            ((continuous_apply_apply s u).comp
              (Matrix.continuous_exp_smul _)).mul continuous_const
        exact hcont.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hpdf_nn t ht.le))]
        have hexp1 : Real.exp (-alpha * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        nlinarith [hpdf_nn t ht.le]
    have hcast : (fun t : ℝ ↦
        Complex.exp (-(alpha : ℂ) * (t : ℂ)) * (feedbackSojournPDF lam mu q x t i j : ℂ)) =
        fun t : ℝ ↦
          Complex.ofRealCLM (Real.exp (-alpha * t) * feedbackSojournPDF lam mu q x t i j) := by
      ext t; dsimp [Complex.ofRealCLM_apply]; push_cast; rfl
    rw [hcast, Complex.ofRealCLM.integral_comp_comm hint_real]
    rfl
  have hre_gamma : (feedbackGammaNC lam mu q (alpha : ℂ) x s).re =
      feedbackGammaEntryN lam mu q alpha x i j := by
    have hα_re : (0 : ℝ) ≤ ((alpha : ℂ)).re := by simpa using hα
    have hu : IsUnit ((1 : Matrix _ _ ℂ) - feedbackTransProbNC lam mu q (alpha : ℂ) x) :=
      isUnit_one_sub_feedbackTransProbNC hlam hmu hq0 hq1 hx hα_re
    have hpoiss_c : ((1 : Matrix _ _ ℂ) - feedbackTransProbNC lam mu q (alpha : ℂ) x) *ᵥ
        (fun u ↦ (feedbackGammaN lam mu q alpha x u : ℂ)) =
        fun u ↦ (feedbackExitRewardVec lam mu q ((alpha : ℂ)).re (feedbackCutoff x) u : ℂ) *
          (((lam : ℂ) + (mu : ℂ) + ((alpha : ℂ)).re) /
            ((lam : ℂ) + (mu : ℂ) + (alpha : ℂ))) := by
      ext u
      have hreal_p := congrFun (feedbackGammaN_poisson hlam hmu hq0 hq1 hα hx) u
      have hcast_p : (((1 : Matrix _ _ ℝ) - feedbackTransProbN lam mu q alpha x) *ᵥ
          feedbackGammaN lam mu q alpha x) u =
          feedbackExitRewardVec lam mu q alpha (feedbackCutoff x) u := hreal_p
      have hmat : ((1 : Matrix _ _ ℂ) - feedbackTransProbNC lam mu q (alpha : ℂ) x) =
          ((1 : Matrix _ _ ℝ) - feedbackTransProbN lam mu q alpha x).map Complex.ofReal := by
        ext a b
        rw [Matrix.sub_apply, Matrix.map_apply, Matrix.sub_apply, feedbackTransProbNC_def,
          feedbackTransProbN_def]
        by_cases hab : a = b
        · subst hab; simp only [Matrix.one_apply_eq]; split_ifs <;> simp
        · simp only [Matrix.one_apply_ne hab, zero_sub]; split_ifs <;> simp
      rw [hmat, Matrix.mulVec, dotProduct]
      have hsum_c : (∑ v, ((1 : Matrix _ _ ℝ) - feedbackTransProbN lam mu q alpha x).map
          Complex.ofReal u v * (feedbackGammaN lam mu q alpha x v : ℂ)) =
          ((((1 : Matrix _ _ ℝ) - feedbackTransProbN lam mu q alpha x) *ᵥ
            feedbackGammaN lam mu q alpha x) u : ℂ) := by
        rw [Matrix.mulVec, dotProduct]; push_cast; rfl
      rw [hsum_c, hcast_p]
      have hden : (lam : ℂ) + (mu : ℂ) + (alpha : ℂ) ≠ 0 := by
        have hpos : (0 : ℝ) < ((lam : ℂ) + (mu : ℂ) + (alpha : ℂ)).re := by simp; linarith
        exact fun h ↦ by simp [h] at hpos
      simp only [Complex.ofReal_re, div_self hden, mul_one]
    have hnc_eq : feedbackGammaNC lam mu q (alpha : ℂ) x s =
        (feedbackGammaN lam mu q alpha x s : ℂ) := by
      have hsol : (fun u ↦ (feedbackGammaN lam mu q alpha x u : ℂ)) =
          feedbackGammaNC lam mu q (alpha : ℂ) x := by
        rw [feedbackGammaNC_def]
        calc (fun u ↦ (feedbackGammaN lam mu q alpha x u : ℂ))
            = (1 : Matrix _ _ ℂ) *ᵥ (fun u ↦ (feedbackGammaN lam mu q alpha x u : ℂ)) :=
              (Matrix.one_mulVec _).symm
          _ = (((1 : Matrix _ _ ℂ) - feedbackTransProbNC lam mu q (alpha : ℂ) x)⁻¹ *
                ((1 : Matrix _ _ ℂ) - feedbackTransProbNC lam mu q (alpha : ℂ) x)) *ᵥ
                (fun u ↦ (feedbackGammaN lam mu q alpha x u : ℂ)) := by
              rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)]
          _ = _ := by rw [← Matrix.mulVec_mulVec, hpoiss_c]
      exact (congrFun hsol s).symm
    rw [hnc_eq, Complex.ofReal_re]
    exact (feedbackGammaEntryN_eq_feedbackGammaN hlam hmu hq0 hq1 hα hx hi1 hij hj).symm
  rw [← hre_int, hc, hre_gamma]

end LaplaceTransform

end Papers.arxiv_2507_11263
