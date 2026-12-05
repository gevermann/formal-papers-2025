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
public import Papers.arxiv_2507_11263.Resolvent

/-!
# Discount Vectors, Poisson Recursions, Closed Forms, and Interval Continuity

Discount-factor vectors, payoff definitions, Poisson recursions, small-$x$ closed forms, and
closed-interval continuity for Taylor and Wang, *Strategic Customer Behavior in an M/M/1 Feedback
Queue with General Payoffs* (`arXiv:2507.11263`), Sections 3–4 and Appendix C:

1. **Discount vectors and payoffs** (`feedbackGammaN`, `feedbackGammaNWith`, `feedbackGammaNC`,
   `feedbackGammaR`, `feedbackGammaRWith`, `feedbackGammaEntryN`, `feedbackGammaEntryR`,
   `feedbackPayoffN`, `feedbackPayoffR`): Poisson equations `\eqref{eq:EPoisson}`,
   `\eqref{eq:d}`, `\eqref{eq:Wij}`, `\eqref{eq:EPoisson2}`, Appendix C, nonnegativity, upper
   bound $1$, $\alpha = 0$ evaluation, and cutoff-restriction invariance.
2. **Small-$x$ closed forms and interval continuity** (`feedbackGammaEntryN_one_one_of_le_one`,
   `feedbackGammaEntryN_two_two_of_le_one`, `continuousOn_feedbackGammaNWith_Icc`,
   `continuousOn_feedbackGammaRWith_Icc`): analytical formulas (eq. (3.8), line 254) for
   $0 \le x \le 1$, and continuity on closed intervals $[m, m + 1]$.

## Main declarations

- `Papers.arxiv_2507_11263.feedbackGammaN`, `Papers.arxiv_2507_11263.feedbackGammaNWith`,
  `Papers.arxiv_2507_11263.feedbackGammaNC`, `Papers.arxiv_2507_11263.feedbackGammaR`,
  `Papers.arxiv_2507_11263.feedbackGammaRWith`.
- `Papers.arxiv_2507_11263.feedbackGammaEntryN`, `Papers.arxiv_2507_11263.feedbackGammaEntryR`,
  `Papers.arxiv_2507_11263.feedbackPayoffN`, `Papers.arxiv_2507_11263.feedbackPayoffR`.
- - `Papers.arxiv_2507_11263.feedbackGammaN_poisson`,
  `Papers.arxiv_2507_11263.feedbackGammaN_eq_visitSum`,
  `Papers.arxiv_2507_11263.feedbackGammaNWith_firstStep`,
  `Papers.arxiv_2507_11263.feedbackGammaRWith_firstStep`,
  `Papers.arxiv_2507_11263.feedbackGammaNWith_restrict_eq`,
  `Papers.arxiv_2507_11263.feedbackGammaRWith_restrict_eq`.
- `Papers.arxiv_2507_11263.feedbackGammaEntryN_one_one_of_le_one`,
  `Papers.arxiv_2507_11263.feedbackGammaEntryN_two_two_of_le_one`,
  `Papers.arxiv_2507_11263.continuousOn_feedbackGammaNWith_Icc`,
  `Papers.arxiv_2507_11263.continuousOn_feedbackGammaRWith_Icc`.

## Source correspondence

- Section 3: `\label{eq:Wij}`, and small-$x$ closed forms
  (lines 251–255).
- Section 4: `\label{eq:totalDisFactor2}`,
  and Appendix C.

## Formalization Notes

- Equations `\eqref{eq:Wij}` (lines 216, 218) and Appendix C (lines 1035–1037) write arrival
  indicators using $i$ rather than $j = s.\mathrm{total}$; `feedbackGammaNWith_firstStep` and
  `feedbackGammaRWith_firstStep` state the exact recursions in $j$.
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix Topology

namespace Papers.arxiv_2507_11263

/-!
### 1. Discount Vectors $\bm{\gamma}_\alpha^{(x)}$,
$\widehat{\bm{\gamma}}_\alpha^{(M, x)}$, and Payoffs
-/

section GammaAndPayoff

/-- Expected discounted reward vector $\bm{\gamma}_\alpha^{(x)}$ in the $N$-case: $((1 -
P_\alpha^{(x)})^{-1} *ᵥ \bm{g}_\alpha)$. -/
def feedbackGammaN (lam mu q alpha x : ℝ) : FeedbackTransient (feedbackCutoff x) → ℝ :=
  ((1 : Matrix _ _ ℝ) - feedbackTransProbN lam mu q alpha x)⁻¹ *ᵥ
    feedbackExitRewardVec lam mu q alpha (feedbackCutoff x)

/-- Extended-cutoff $N$-case expected discounted reward vector on `FeedbackTransient M`. -/
def feedbackGammaNWith (M : ℕ) (lam mu q alpha x : ℝ) : FeedbackTransient M → ℝ :=
  ((1 : Matrix _ _ ℝ) - feedbackTransProbNWith M lam mu q alpha x)⁻¹ *ᵥ
    feedbackExitRewardVec lam mu q alpha M

/-- Complex-parameter $N$-case expected discounted reward vector. -/
def feedbackGammaNC (lam mu q : ℝ) (α : ℂ) (x : ℝ) : FeedbackTransient (feedbackCutoff x) → ℂ :=
  ((1 : Matrix _ _ ℂ) - feedbackTransProbNC lam mu q α x)⁻¹ *ᵥ
    fun s ↦ (feedbackExitRewardVec lam mu q α.re (feedbackCutoff x) s : ℂ) *
      (((lam : ℂ) + (mu : ℂ) + α.re) / ((lam : ℂ) + (mu : ℂ) + α))

/-- $R$-case expected discounted reward vector $\widehat{\bm{\gamma}}_\alpha^{(M, x)}$ on
`FeedbackTransient M` where the tagged customer uses threshold $M$. -/
def feedbackGammaRWith (M : ℕ) (lam mu q alpha x : ℝ) : FeedbackTransient M → ℝ :=
  ((1 : Matrix _ _ ℝ) - feedbackTransProbRWith M lam mu q alpha x)⁻¹ *ᵥ
    feedbackExitRewardVec lam mu q alpha M

/-- $R$-case expected discounted reward vector
$\widehat{\bm{\gamma}}_\alpha^{(\lfloor x \rfloor + 1, x)}$. -/
def feedbackGammaR (lam mu q alpha x : ℝ) : FeedbackTransient (feedbackCutoff x) → ℝ :=
  ((1 : Matrix _ _ ℝ) - feedbackTransProbR lam mu q alpha x)⁻¹ *ᵥ
    feedbackExitRewardVec lam mu q alpha (feedbackCutoff x)

lemma feedbackGammaN_def (lam mu q alpha x : ℝ) :
    feedbackGammaN lam mu q alpha x =
      ((1 : Matrix _ _ ℝ) - feedbackTransProbN lam mu q alpha x)⁻¹ *ᵥ
        feedbackExitRewardVec lam mu q alpha (feedbackCutoff x) := rfl

lemma feedbackGammaNWith_def (M : ℕ) (lam mu q alpha x : ℝ) :
    feedbackGammaNWith M lam mu q alpha x =
      ((1 : Matrix _ _ ℝ) - feedbackTransProbNWith M lam mu q alpha x)⁻¹ *ᵥ
        feedbackExitRewardVec lam mu q alpha M := rfl

lemma feedbackGammaRWith_def (M : ℕ) (lam mu q alpha x : ℝ) :
    feedbackGammaRWith M lam mu q alpha x =
      ((1 : Matrix _ _ ℝ) - feedbackTransProbRWith M lam mu q alpha x)⁻¹ *ᵥ
        feedbackExitRewardVec lam mu q alpha M := rfl

lemma feedbackGammaR_def (lam mu q alpha x : ℝ) :
    feedbackGammaR lam mu q alpha x =
      ((1 : Matrix _ _ ℝ) - feedbackTransProbR lam mu q alpha x)⁻¹ *ᵥ
        feedbackExitRewardVec lam mu q alpha (feedbackCutoff x) := rfl

lemma feedbackGammaNWith_cutoff (lam mu q alpha x : ℝ) :
    feedbackGammaNWith (feedbackCutoff x) lam mu q alpha x = feedbackGammaN lam mu q alpha x := by
  rw [feedbackGammaNWith_def, feedbackGammaN_def, feedbackTransProbNWith_cutoff]

lemma feedbackGammaRWith_cutoff (lam mu q alpha x : ℝ) :
    feedbackGammaRWith (feedbackCutoff x) lam mu q alpha x = feedbackGammaR lam mu q alpha x := by
  rw [feedbackGammaRWith_def, feedbackGammaR_def, feedbackTransProbRWith_cutoff]

lemma feedbackGammaNC_def (lam mu q : ℝ) (α : ℂ) (x : ℝ) :
    feedbackGammaNC lam mu q α x =
      ((1 : Matrix _ _ ℂ) - feedbackTransProbNC lam mu q α x)⁻¹ *ᵥ
        fun s ↦ (feedbackExitRewardVec lam mu q α.re (feedbackCutoff x) s : ℂ) *
          (((lam : ℂ) + (mu : ℂ) + α.re) / ((lam : ℂ) + (mu : ℂ) + α)) := rfl

lemma feedbackGammaNC_apply_of_ne_zero {lam mu q : ℝ} {α : ℂ} {x : ℝ}
    (hden_re : (lam : ℂ) + (mu : ℂ) + α.re ≠ 0) :
    feedbackGammaNC lam mu q α x =
      ((1 : Matrix _ _ ℂ) - feedbackTransProbNC lam mu q α x)⁻¹ *ᵥ
        fun s ↦ (((mu : ℂ) * (q : ℂ) / ((lam : ℂ) + (mu : ℂ) + α)) *
          (feedbackPosOneIndicator (feedbackCutoff x) s : ℂ)) := by
  rw [feedbackGammaNC_def]
  congr 1
  ext s
  rw [feedbackExitRewardVec_def]
  push_cast
  field_simp [hden_re]

/-- Poisson's equation `\eqref{eq:EPoisson}` for `feedbackGammaN`. -/
theorem feedbackGammaN_poisson {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha) (hx : 0 ≤ x) :
    ((1 : Matrix _ _ ℝ) - feedbackTransProbN lam mu q alpha x) *ᵥ
        feedbackGammaN lam mu q alpha x =
      feedbackExitRewardVec lam mu q alpha (feedbackCutoff x) := by
  have hu := isUnit_one_sub_feedbackTransProbN hlam hmu hq0 hq1 hα hx
  rw [feedbackGammaN_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), Matrix.one_mulVec]

theorem feedbackGammaNWith_poisson {M : ℕ} {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0) :
    ((1 : Matrix _ _ ℝ) - feedbackTransProbNWith M lam mu q alpha x) *ᵥ
        feedbackGammaNWith M lam mu q alpha x =
      feedbackExitRewardVec lam mu q alpha M := by
  have hu := isUnit_one_sub_feedbackTransProbNWith hlam hmu hq0 hq1 hα hjoin
  rw [feedbackGammaNWith_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), Matrix.one_mulVec]

theorem feedbackGammaRWith_poisson {M : ℕ} {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0) :
    ((1 : Matrix _ _ ℝ) - feedbackTransProbRWith M lam mu q alpha x) *ᵥ
        feedbackGammaRWith M lam mu q alpha x =
      feedbackExitRewardVec lam mu q alpha M := by
  have hu := isUnit_one_sub_feedbackTransProbRWith hlam hmu hq0 hq1 hα hjoin
  rw [feedbackGammaRWith_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), Matrix.one_mulVec]

theorem eq_feedbackGammaNWith_of_poisson {M : ℕ} {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0) {v : FeedbackTransient M → ℝ}
    (hv : ((1 : Matrix _ _ ℝ) - feedbackTransProbNWith M lam mu q alpha x) *ᵥ v =
      feedbackExitRewardVec lam mu q alpha M) :
    v = feedbackGammaNWith M lam mu q alpha x := by
  have hu := isUnit_one_sub_feedbackTransProbNWith hlam hmu hq0 hq1 hα hjoin
  calc v = (1 : Matrix _ _ ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
    _ = (((1 : Matrix _ _ ℝ) - feedbackTransProbNWith M lam mu q alpha x)⁻¹ *
          ((1 : Matrix _ _ ℝ) - feedbackTransProbNWith M lam mu q alpha x)) *ᵥ v := by
        rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)]
    _ = feedbackGammaNWith M lam mu q alpha x := by
        rw [← Matrix.mulVec_mulVec, hv, feedbackGammaNWith_def]

theorem eq_feedbackGammaRWith_of_poisson {M : ℕ} {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0) {v : FeedbackTransient M → ℝ}
    (hv : ((1 : Matrix _ _ ℝ) - feedbackTransProbRWith M lam mu q alpha x) *ᵥ v =
      feedbackExitRewardVec lam mu q alpha M) :
    v = feedbackGammaRWith M lam mu q alpha x := by
  have hu := isUnit_one_sub_feedbackTransProbRWith hlam hmu hq0 hq1 hα hjoin
  calc v = (1 : Matrix _ _ ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
    _ = (((1 : Matrix _ _ ℝ) - feedbackTransProbRWith M lam mu q alpha x)⁻¹ *
          ((1 : Matrix _ _ ℝ) - feedbackTransProbRWith M lam mu q alpha x)) *ᵥ v := by
        rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)]
    _ = feedbackGammaRWith M lam mu q alpha x := by
        rw [← Matrix.mulVec_mulVec, hv, feedbackGammaRWith_def]

/-- Visit-sum representation `\eqref{eq:d}` of `feedbackGammaN`. -/
theorem feedbackGammaN_eq_visitSum {lam mu q alpha x : ℝ} :
    feedbackGammaN lam mu q alpha x =
      (mu * q / (lam + mu + alpha)) •
        (((1 : Matrix _ _ ℝ) - feedbackTransProbN lam mu q alpha x)⁻¹ *ᵥ
          feedbackPosOneIndicator (feedbackCutoff x)) := by
  rw [feedbackGammaN_def, ← Matrix.mulVec_smul]
  rfl

/-- Poisson's equation `\eqref{eq:EPoisson2}` for `feedbackGammaR`. -/
theorem feedbackGammaR_poisson {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha) (hx : 0 ≤ x) :
    ((1 : Matrix _ _ ℝ) - feedbackTransProbR lam mu q alpha x) *ᵥ
        feedbackGammaR lam mu q alpha x =
      feedbackExitRewardVec lam mu q alpha (feedbackCutoff x) := by
  simpa [feedbackTransProbRWith_cutoff, feedbackGammaRWith_cutoff] using
    feedbackGammaRWith_poisson hlam hmu hq0 hq1 hα
      (feedbackJoinProb_add_one_eq_zero_of_le hx le_rfl)

/-- At `alpha = 0`, every component of `feedbackGammaNWith` equals `1`. -/
theorem feedbackGammaNWith_zero_eq_one {M : ℕ} {lam mu q x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0) (s : FeedbackTransient M) :
    feedbackGammaNWith M lam mu q 0 x s = 1 := by
  have hden : lam + mu + 0 ≠ 0 := by linarith
  have h1 : ((1 : Matrix _ _ ℝ) - feedbackTransProbNWith M lam mu q 0 x) *ᵥ (fun _ ↦ (1 : ℝ)) =
      feedbackExitRewardVec lam mu q 0 M := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    ext t
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, mul_one,
      feedbackTransProbNWith_rowSum_of_joinZero hjoin hden t, feedbackExitRewardVec_apply,
      add_zero]
    split_ifs <;> ring
  exact congrFun (eq_feedbackGammaNWith_of_poisson hlam hmu hq0 hq1 le_rfl hjoin h1).symm s

theorem feedbackGammaN_zero_eq_one {lam mu q x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hx : 0 ≤ x)
    (s : FeedbackTransient (feedbackCutoff x)) :
    feedbackGammaN lam mu q 0 x s = 1 := by
  rw [← feedbackGammaNWith_cutoff]
  exact feedbackGammaNWith_zero_eq_one hlam hmu hq0 hq1
    (feedbackJoinProb_add_one_eq_zero_of_le hx le_rfl) s

/-- At `alpha = 0`, every component of `feedbackGammaRWith` equals `1`. -/
theorem feedbackGammaRWith_zero_eq_one {M : ℕ} {lam mu q x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0) (s : FeedbackTransient M) :
    feedbackGammaRWith M lam mu q 0 x s = 1 := by
  have hden : lam + mu + 0 ≠ 0 := by linarith
  have h1 : ((1 : Matrix _ _ ℝ) - feedbackTransProbRWith M lam mu q 0 x) *ᵥ (fun _ ↦ (1 : ℝ)) =
      feedbackExitRewardVec lam mu q 0 M := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    ext t
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, mul_one,
      feedbackTransProbRWith_rowSum_of_joinZero hjoin hden t, feedbackExitRewardVec_apply,
      add_zero]
    split_ifs <;> ring
  exact congrFun (eq_feedbackGammaRWith_of_poisson hlam hmu hq0 hq1 le_rfl hjoin h1).symm s

lemma feedbackGammaNWith_nonneg {M : ℕ} {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0) (s : FeedbackTransient M) :
    0 ≤ feedbackGammaNWith M lam mu q alpha x s := by
  rw [feedbackGammaNWith_def, Matrix.mulVec]
  refine Finset.sum_nonneg fun s' _ ↦ mul_nonneg
    (inv_one_sub_feedbackTransProbNWith_nonneg hlam hmu hq0 hq1 hα hjoin s s') ?_
  rw [feedbackExitRewardVec_apply]
  have hden : 0 < lam + mu + alpha := by linarith
  split_ifs <;> positivity

lemma feedbackGammaRWith_nonneg {M : ℕ} {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0) (s : FeedbackTransient M) :
    0 ≤ feedbackGammaRWith M lam mu q alpha x s := by
  rw [feedbackGammaRWith_def, Matrix.mulVec]
  refine Finset.sum_nonneg fun s' _ ↦ mul_nonneg
    (inv_one_sub_feedbackTransProbRWith_nonneg hlam hmu hq0 hq1 hα hjoin s s') ?_
  rw [feedbackExitRewardVec_apply]
  have hden : 0 < lam + mu + alpha := by linarith
  split_ifs <;> positivity

lemma feedbackGammaNWith_le_one {M : ℕ} {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0) (s : FeedbackTransient M) :
    feedbackGammaNWith M lam mu q alpha x s ≤ 1 := by
  have hdiff : ((1 : Matrix _ _ ℝ) - feedbackTransProbNWith M lam mu q alpha x) *ᵥ
      ((fun _ ↦ (1 : ℝ)) - feedbackGammaNWith M lam mu q alpha x) =
      fun t ↦ (alpha + if t.pos = 1 then mu * q else 0) / (lam + mu + alpha) -
        feedbackExitRewardVec lam mu q alpha M t := by
    rw [Matrix.mulVec_sub, feedbackGammaNWith_poisson hlam hmu hq0 hq1 hα hjoin]
    ext t
    have hden : lam + mu + alpha ≠ 0 := by linarith
    simp only [Pi.sub_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec, dotProduct,
      mul_one, feedbackTransProbNWith_rowSum_of_joinZero hjoin hden t]
    ring
  have hrhs_nn : ∀ t : FeedbackTransient M,
      0 ≤ (alpha + if t.pos = 1 then mu * q else 0) / (lam + mu + alpha) -
        feedbackExitRewardVec lam mu q alpha M t := fun t ↦ by
    have hden : 0 < lam + mu + alpha := by linarith
    have hsimp : (alpha + if t.pos = 1 then mu * q else 0) / (lam + mu + alpha) -
        feedbackExitRewardVec lam mu q alpha M t = alpha / (lam + mu + alpha) := by
      rw [feedbackExitRewardVec_apply]
      split_ifs <;> ring
    rw [hsimp]
    exact div_nonneg hα hden.le
  have hu := isUnit_one_sub_feedbackTransProbNWith hlam hmu hq0 hq1 hα hjoin
  have hinv_eq : (fun _ ↦ (1 : ℝ)) - feedbackGammaNWith M lam mu q alpha x =
      ((1 : Matrix _ _ ℝ) - feedbackTransProbNWith M lam mu q alpha x)⁻¹ *ᵥ
        (((1 : Matrix _ _ ℝ) - feedbackTransProbNWith M lam mu q alpha x) *ᵥ
          ((fun _ ↦ (1 : ℝ)) - feedbackGammaNWith M lam mu q alpha x)) := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
      Matrix.one_mulVec]
  have hdiff_nn : 0 ≤ 1 - feedbackGammaNWith M lam mu q alpha x s := by
    have h1 := congrFun hinv_eq s
    rw [hdiff, Matrix.mulVec, Pi.sub_apply] at h1
    rw [h1]
    exact Finset.sum_nonneg fun t _ ↦ mul_nonneg
      (inv_one_sub_feedbackTransProbNWith_nonneg hlam hmu hq0 hq1 hα hjoin s t) (hrhs_nn t)
  linarith

lemma feedbackGammaRWith_le_one {M : ℕ} {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0) (s : FeedbackTransient M) :
    feedbackGammaRWith M lam mu q alpha x s ≤ 1 := by
  have hdiff : ((1 : Matrix _ _ ℝ) - feedbackTransProbRWith M lam mu q alpha x) *ᵥ
      ((fun _ ↦ (1 : ℝ)) - feedbackGammaRWith M lam mu q alpha x) =
      fun t ↦ (alpha + if t.pos = 1 then mu * q else 0) / (lam + mu + alpha) -
        feedbackExitRewardVec lam mu q alpha M t := by
    rw [Matrix.mulVec_sub, feedbackGammaRWith_poisson hlam hmu hq0 hq1 hα hjoin]
    ext t
    have hden : lam + mu + alpha ≠ 0 := by linarith
    simp only [Pi.sub_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec, dotProduct,
      mul_one, feedbackTransProbRWith_rowSum_of_joinZero hjoin hden t]
    ring
  have hrhs_nn : ∀ t : FeedbackTransient M,
      0 ≤ (alpha + if t.pos = 1 then mu * q else 0) / (lam + mu + alpha) -
        feedbackExitRewardVec lam mu q alpha M t := fun t ↦ by
    have hden : 0 < lam + mu + alpha := by linarith
    have hsimp : (alpha + if t.pos = 1 then mu * q else 0) / (lam + mu + alpha) -
        feedbackExitRewardVec lam mu q alpha M t = alpha / (lam + mu + alpha) := by
      rw [feedbackExitRewardVec_apply]
      split_ifs <;> ring
    rw [hsimp]
    exact div_nonneg hα hden.le
  have hu := isUnit_one_sub_feedbackTransProbRWith hlam hmu hq0 hq1 hα hjoin
  have hinv_eq : (fun _ ↦ (1 : ℝ)) - feedbackGammaRWith M lam mu q alpha x =
      ((1 : Matrix _ _ ℝ) - feedbackTransProbRWith M lam mu q alpha x)⁻¹ *ᵥ
        (((1 : Matrix _ _ ℝ) - feedbackTransProbRWith M lam mu q alpha x) *ᵥ
          ((fun _ ↦ (1 : ℝ)) - feedbackGammaRWith M lam mu q alpha x)) := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
      Matrix.one_mulVec]
  have hdiff_nn : 0 ≤ 1 - feedbackGammaRWith M lam mu q alpha x s := by
    have h1 := congrFun hinv_eq s
    rw [hdiff, Matrix.mulVec, Pi.sub_apply] at h1
    rw [h1]
    exact Finset.sum_nonneg fun t _ ↦ mul_nonneg
      (inv_one_sub_feedbackTransProbRWith_nonneg hlam hmu hq0 hq1 hα hjoin s t) (hrhs_nn t)
  linarith

private lemma feedbackTransProbNWith_mulVec_apply {M : ℕ} (lam mu q alpha x : ℝ)
    (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0)
    (v : FeedbackTransient M → ℝ) (s : FeedbackTransient M) :
    (feedbackTransProbNWith M lam mu q alpha x *ᵥ v) s =
      (lam * (feedbackJoinProb x (s.total + 1 : ℤ) *
          (if h : s.total < M then
            v ⟨s.pos, s.total + 1, s.pos_ge, s.pos_le.trans (Nat.le_succ _), h⟩
          else 0) +
        (1 - feedbackJoinProb x (s.total + 1 : ℤ)) * v s) +
      (if h1 : s.pos = 1 then
        mu * (1 - q) * v ⟨s.total, s.total, s.pos_ge.trans s.pos_le, le_rfl, s.total_le⟩
      else
        mu * q * v ⟨s.pos - 1, s.total - 1, by have := s.pos_ge; omega,
          by have := s.pos_le; omega, by have := s.total_le; omega⟩ +
        mu * (1 - q) * v ⟨s.pos - 1, s.total, by have := s.pos_ge; omega,
          by have := s.pos_le; omega, s.total_le⟩)) / (lam + mu + alpha) := by
  simp only [Matrix.mulVec, dotProduct, feedbackTransProbNWith_def, add_mul,
    Finset.sum_add_distrib]
  have hA1 := sum_arr_ite_mul_feedback lam mu alpha x v hjoin s
  have hA2 := sum_ite_mul_of_mem_feedback
    (fun s' : FeedbackTransient M ↦ s'.pos = s.pos ∧ s'.total = s.total)
    (lam * (1 - feedbackJoinProb x (s.total + 1 : ℤ)) / (lam + mu + alpha)) v s ⟨rfl, rfl⟩
    (fun b ⟨h1, h2⟩ ↦ FeedbackTransient.ext h1 h2)
  rw [hA1, hA2]
  by_cases h1 : s.pos = 1
  · rw [dite_eq_left_of_eq_true (eq_true h1)]
    have hS := sum_ite_mul_of_mem_feedback
      (fun s' : FeedbackTransient M ↦ s'.pos = s.total ∧ s'.total = s.total)
      (mu * (1 - q) / (lam + mu + alpha)) v
      ⟨s.total, s.total, s.pos_ge.trans s.pos_le, le_rfl, s.total_le⟩ ⟨rfl, rfl⟩
      (fun b ⟨h1', h2'⟩ ↦ FeedbackTransient.ext h1' h2')
    simp only [h1, ↓reduceIte] at hS ⊢
    rw [hS]; ring
  · rw [dite_eq_right_of_eq_false (eq_false h1)]
    have hp2 : 2 ≤ s.pos := by have := s.pos_ge; omega
    have hs1 := sum_ite_mul_of_mem_feedback
      (fun s' : FeedbackTransient M ↦ s'.pos = s.pos - 1 ∧ s'.total = s.total - 1)
      (mu * q / (lam + mu + alpha)) v
      ⟨s.pos - 1, s.total - 1, by omega, by have := s.pos_le; omega,
        by have := s.total_le; omega⟩ ⟨rfl, rfl⟩
      (fun b ⟨h1', h2'⟩ ↦ FeedbackTransient.ext h1' h2')
    have hs2 := sum_ite_mul_of_mem_feedback
      (fun s' : FeedbackTransient M ↦ s'.pos = s.pos - 1 ∧ s'.total = s.total)
      (mu * (1 - q) / (lam + mu + alpha)) v
      ⟨s.pos - 1, s.total, by omega, by have := s.pos_le; omega, s.total_le⟩ ⟨rfl, rfl⟩
      (fun b ⟨h1', h2'⟩ ↦ FeedbackTransient.ext h1' h2')
    simp only [h1, ↓reduceIte, add_mul, Finset.sum_add_distrib]
    rw [hs1, hs2]; ring

private lemma feedbackTransProbRWith_mulVec_apply {M : ℕ} (lam mu q alpha x : ℝ)
    (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0)
    (v : FeedbackTransient M → ℝ) (s : FeedbackTransient M) :
    (feedbackTransProbRWith M lam mu q alpha x *ᵥ v) s =
      (lam * (feedbackJoinProb x (s.total + 1 : ℤ) *
          (if h : s.total < M then
            v ⟨s.pos, s.total + 1, s.pos_ge, s.pos_le.trans (Nat.le_succ _), h⟩
          else 0) +
        (1 - feedbackJoinProb x (s.total + 1 : ℤ)) * v s) +
      (if h1 : s.pos = 1 then
        mu * (1 - q) * v ⟨s.total, s.total, s.pos_ge.trans s.pos_le, le_rfl, s.total_le⟩
      else
        mu * (q + (1 - q) * (1 - feedbackJoinProb x (s.total : ℤ))) *
          v ⟨s.pos - 1, s.total - 1, by have := s.pos_ge; omega,
            by have := s.pos_le; omega, by have := s.total_le; omega⟩ +
        mu * (1 - q) * feedbackJoinProb x (s.total : ℤ) *
          v ⟨s.pos - 1, s.total, by have := s.pos_ge; omega,
            by have := s.pos_le; omega, s.total_le⟩)) / (lam + mu + alpha) := by
  simp only [Matrix.mulVec, dotProduct, feedbackTransProbRWith_def, add_mul,
    Finset.sum_add_distrib]
  have hA1 := sum_arr_ite_mul_feedback lam mu alpha x v hjoin s
  have hA2 := sum_ite_mul_of_mem_feedback
    (fun s' : FeedbackTransient M ↦ s'.pos = s.pos ∧ s'.total = s.total)
    (lam * (1 - feedbackJoinProb x (s.total + 1 : ℤ)) / (lam + mu + alpha)) v s ⟨rfl, rfl⟩
    (fun b ⟨h1, h2⟩ ↦ FeedbackTransient.ext h1 h2)
  rw [hA1, hA2]
  by_cases h1 : s.pos = 1
  · rw [dite_eq_left_of_eq_true (eq_true h1)]
    have hS := sum_ite_mul_of_mem_feedback
      (fun s' : FeedbackTransient M ↦ s'.pos = s.total ∧ s'.total = s.total)
      (mu * (1 - q) / (lam + mu + alpha)) v
      ⟨s.total, s.total, s.pos_ge.trans s.pos_le, le_rfl, s.total_le⟩ ⟨rfl, rfl⟩
      (fun b ⟨h1', h2'⟩ ↦ FeedbackTransient.ext h1' h2')
    simp only [h1, ↓reduceIte] at hS ⊢
    rw [hS]; ring
  · rw [dite_eq_right_of_eq_false (eq_false h1)]
    have hp2 : 2 ≤ s.pos := by have := s.pos_ge; omega
    have hs1 := sum_ite_mul_of_mem_feedback
      (fun s' : FeedbackTransient M ↦ s'.pos = s.pos - 1 ∧ s'.total = s.total - 1)
      (mu * (q + (1 - q) * (1 - feedbackJoinProb x (s.total : ℤ))) / (lam + mu + alpha)) v
      ⟨s.pos - 1, s.total - 1, by omega, by have := s.pos_le; omega,
        by have := s.total_le; omega⟩ ⟨rfl, rfl⟩
      (fun b ⟨h1', h2'⟩ ↦ FeedbackTransient.ext h1' h2')
    have hs2 := sum_ite_mul_of_mem_feedback
      (fun s' : FeedbackTransient M ↦ s'.pos = s.pos - 1 ∧ s'.total = s.total)
      (mu * (1 - q) * feedbackJoinProb x (s.total : ℤ) / (lam + mu + alpha)) v
      ⟨s.pos - 1, s.total, by omega, by have := s.pos_le; omega, s.total_le⟩ ⟨rfl, rfl⟩
      (fun b ⟨h1', h2'⟩ ↦ FeedbackTransient.ext h1' h2')
    simp only [h1, ↓reduceIte, add_mul, Finset.sum_add_distrib]
    rw [hs1, hs2]; ring

/-- Componentwise first-step equation `\eqref{eq:Wij}` (with exact level `s.total` indicators)
for `feedbackGammaNWith`. -/
theorem feedbackGammaNWith_firstStep {M : ℕ} {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0) (s : FeedbackTransient M) :
    (lam + mu + alpha) * feedbackGammaNWith M lam mu q alpha x s =
      lam * (feedbackJoinProb x (s.total + 1 : ℤ) *
          (if h : s.total < M then
            feedbackGammaNWith M lam mu q alpha x
              ⟨s.pos, s.total + 1, s.pos_ge, s.pos_le.trans (Nat.le_succ _), h⟩
          else 0) +
        (1 - feedbackJoinProb x (s.total + 1 : ℤ)) *
          feedbackGammaNWith M lam mu q alpha x s) +
      (if h1 : s.pos = 1 then
        mu * q + mu * (1 - q) *
          feedbackGammaNWith M lam mu q alpha x
            ⟨s.total, s.total, s.pos_ge.trans s.pos_le, le_rfl, s.total_le⟩
      else
        mu * q *
          feedbackGammaNWith M lam mu q alpha x
            ⟨s.pos - 1, s.total - 1, by have := s.pos_ge; omega,
              by have := s.pos_le; omega, by have := s.total_le; omega⟩ +
        mu * (1 - q) *
          feedbackGammaNWith M lam mu q alpha x
            ⟨s.pos - 1, s.total, by have := s.pos_ge; omega,
              by have := s.pos_le; omega, s.total_le⟩) := by
  have hden : lam + mu + alpha ≠ 0 := by linarith
  have hp := congrFun (feedbackGammaNWith_poisson hlam hmu hq0 hq1 hα hjoin) s
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, sub_eq_iff_eq_add,
    feedbackTransProbNWith_mulVec_apply lam mu q alpha x hjoin, feedbackExitRewardVec_apply] at hp
  by_cases h1 : s.pos = 1
  · simp only [eq_true h1, ↓reduceIte, ↓reduceDIte] at hp ⊢
    field_simp [hden] at hp; linarith
  · simp only [eq_false h1, ↓reduceIte, ↓reduceDIte] at hp ⊢
    field_simp [hden] at hp; linarith

/-- Componentwise first-step equation (Appendix C) for
`feedbackGammaRWith`. -/
theorem feedbackGammaRWith_firstStep {M : ℕ} {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0) (s : FeedbackTransient M) :
    (lam + mu + alpha) * feedbackGammaRWith M lam mu q alpha x s =
      lam * (feedbackJoinProb x (s.total + 1 : ℤ) *
          (if h : s.total < M then
            feedbackGammaRWith M lam mu q alpha x
              ⟨s.pos, s.total + 1, s.pos_ge, s.pos_le.trans (Nat.le_succ _), h⟩
          else 0) +
        (1 - feedbackJoinProb x (s.total + 1 : ℤ)) *
          feedbackGammaRWith M lam mu q alpha x s) +
      (if h1 : s.pos = 1 then
        mu * q + mu * (1 - q) *
          feedbackGammaRWith M lam mu q alpha x
            ⟨s.total, s.total, s.pos_ge.trans s.pos_le, le_rfl, s.total_le⟩
      else
        mu * (q + (1 - q) * (1 - feedbackJoinProb x (s.total : ℤ))) *
          feedbackGammaRWith M lam mu q alpha x
            ⟨s.pos - 1, s.total - 1, by have := s.pos_ge; omega,
              by have := s.pos_le; omega, by have := s.total_le; omega⟩ +
        mu * (1 - q) * feedbackJoinProb x (s.total : ℤ) *
          feedbackGammaRWith M lam mu q alpha x
            ⟨s.pos - 1, s.total, by have := s.pos_ge; omega,
              by have := s.pos_le; omega, s.total_le⟩) := by
  have hden : lam + mu + alpha ≠ 0 := by linarith
  have hp := congrFun (feedbackGammaRWith_poisson hlam hmu hq0 hq1 hα hjoin) s
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, sub_eq_iff_eq_add,
    feedbackTransProbRWith_mulVec_apply lam mu q alpha x hjoin, feedbackExitRewardVec_apply] at hp
  by_cases h1 : s.pos = 1
  · simp only [eq_true h1, ↓reduceIte, ↓reduceDIte] at hp ⊢
    field_simp [hden] at hp; linarith
  · simp only [eq_false h1, ↓reduceIte, ↓reduceDIte] at hp ⊢
    field_simp [hden] at hp; linarith

/-- Cutoff-restriction invariance for `feedbackGammaNWith`: whenever `M₁ ≤ M₂` and
`feedbackJoinProb x (M₁ + 1 : ℤ) = 0`, `feedbackGammaNWith M₂` restricts identically to
`feedbackGammaNWith M₁` on `FeedbackTransient M₁`. -/
theorem feedbackGammaNWith_restrict_eq {M₁ M₂ : ℕ} {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hjoin1 : feedbackJoinProb x (M₁ + 1 : ℤ) = 0) (hjoin2 : feedbackJoinProb x (M₂ + 1 : ℤ) = 0)
    (hM : M₁ ≤ M₂) (s : FeedbackTransient M₁) :
    feedbackGammaNWith M₂ lam mu q alpha x
        ⟨s.pos, s.total, s.pos_ge, s.pos_le, s.total_le.trans hM⟩ =
      feedbackGammaNWith M₁ lam mu q alpha x s := by
  let v : FeedbackTransient M₁ → ℝ := fun t ↦
    feedbackGammaNWith M₂ lam mu q alpha x
      ⟨t.pos, t.total, t.pos_ge, t.pos_le, t.total_le.trans hM⟩
  have hv : ((1 : Matrix _ _ ℝ) - feedbackTransProbNWith M₁ lam mu q alpha x) *ᵥ v =
      feedbackExitRewardVec lam mu q alpha M₁ := by
    ext t
    have hden : lam + mu + alpha ≠ 0 := by linarith
    have hfs := feedbackGammaNWith_firstStep hlam hmu hq0 hq1 hα hjoin2
      ⟨t.pos, t.total, t.pos_ge, t.pos_le, t.total_le.trans hM⟩
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      feedbackTransProbNWith_mulVec_apply lam mu q alpha x hjoin1, feedbackExitRewardVec_apply]
    have hm1 : feedbackJoinProb x (t.total + 1 : ℤ) *
        (if h : t.total < M₁ then
          v ⟨t.pos, t.total + 1, t.pos_ge, t.pos_le.trans (Nat.le_succ _), h⟩ else 0) =
        feedbackJoinProb x (t.total + 1 : ℤ) *
          (if h : t.total < M₂ then
            feedbackGammaNWith M₂ lam mu q alpha x
              ⟨t.pos, t.total + 1, t.pos_ge, t.pos_le.trans (Nat.le_succ _), h⟩ else 0) := by
      by_cases hlt : t.total < M₁
      · rw [dite_eq_left_of_eq_true (eq_true hlt),
          dite_eq_left_of_eq_true (eq_true (hlt.trans_le hM))]
      · have htot : t.total = M₁ := le_antisymm t.total_le (not_lt.mp hlt)
        have hjoin_t : feedbackJoinProb x (t.total + 1 : ℤ) = 0 := by simpa [htot] using hjoin1
        rw [dite_eq_right_of_eq_false (eq_false hlt), hjoin_t, zero_mul, zero_mul]
    by_cases h1 : t.pos = 1
    · rw [dite_eq_left_of_eq_true (eq_true h1)] at hfs
      simp only [eq_true h1, ↓reduceIte, ↓reduceDIte]
      have hfs' : (lam + mu + alpha) * v t =
          lam * (feedbackJoinProb x (t.total + 1 : ℤ) *
            (if h : t.total < M₂ then feedbackGammaNWith M₂ lam mu q alpha x
              ⟨t.pos, t.total + 1, t.pos_ge, t.pos_le.trans (Nat.le_succ _), h⟩ else 0) +
            (1 - feedbackJoinProb x (t.total + 1 : ℤ)) * v t) +
          (mu * q + mu * (1 - q) *
            v ⟨t.total, t.total, t.pos_ge.trans t.pos_le, le_rfl, t.total_le⟩) := hfs
      rw [hm1]; field_simp [hden]; linear_combination hfs'
    · rw [dite_eq_right_of_eq_false (eq_false h1)] at hfs
      simp only [eq_false h1, ↓reduceIte, ↓reduceDIte]
      have hfs' : (lam + mu + alpha) * v t =
          lam * (feedbackJoinProb x (t.total + 1 : ℤ) *
            (if h : t.total < M₂ then feedbackGammaNWith M₂ lam mu q alpha x
              ⟨t.pos, t.total + 1, t.pos_ge, t.pos_le.trans (Nat.le_succ _), h⟩ else 0) +
            (1 - feedbackJoinProb x (t.total + 1 : ℤ)) * v t) +
          (mu * q * v ⟨t.pos - 1, t.total - 1, by have := t.pos_ge; omega,
            by have := t.pos_le; omega, by have := t.total_le; omega⟩ +
          mu * (1 - q) * v ⟨t.pos - 1, t.total, by have := t.pos_ge; omega,
            by have := t.pos_le; omega, t.total_le⟩) := hfs
      rw [hm1]; field_simp [hden]; linear_combination hfs'
  exact congrFun (eq_feedbackGammaNWith_of_poisson hlam hmu hq0 hq1 hα hjoin1 hv) s

/-- Cutoff-restriction invariance for `feedbackGammaRWith`: whenever `M₁ ≤ M₂` and
`feedbackJoinProb x (M₁ + 1 : ℤ) = 0`, `feedbackGammaRWith M₂` restricts identically to
`feedbackGammaRWith M₁` on `FeedbackTransient M₁`. -/
theorem feedbackGammaRWith_restrict_eq {M₁ M₂ : ℕ} {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hjoin1 : feedbackJoinProb x (M₁ + 1 : ℤ) = 0) (hjoin2 : feedbackJoinProb x (M₂ + 1 : ℤ) = 0)
    (hM : M₁ ≤ M₂) (s : FeedbackTransient M₁) :
    feedbackGammaRWith M₂ lam mu q alpha x
        ⟨s.pos, s.total, s.pos_ge, s.pos_le, s.total_le.trans hM⟩ =
      feedbackGammaRWith M₁ lam mu q alpha x s := by
  let v : FeedbackTransient M₁ → ℝ := fun t ↦
    feedbackGammaRWith M₂ lam mu q alpha x
      ⟨t.pos, t.total, t.pos_ge, t.pos_le, t.total_le.trans hM⟩
  have hv : ((1 : Matrix _ _ ℝ) - feedbackTransProbRWith M₁ lam mu q alpha x) *ᵥ v =
      feedbackExitRewardVec lam mu q alpha M₁ := by
    ext t
    have hden : lam + mu + alpha ≠ 0 := by linarith
    have hfs := feedbackGammaRWith_firstStep hlam hmu hq0 hq1 hα hjoin2
      ⟨t.pos, t.total, t.pos_ge, t.pos_le, t.total_le.trans hM⟩
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      feedbackTransProbRWith_mulVec_apply lam mu q alpha x hjoin1, feedbackExitRewardVec_apply]
    have hm1 : feedbackJoinProb x (t.total + 1 : ℤ) *
        (if h : t.total < M₁ then
          v ⟨t.pos, t.total + 1, t.pos_ge, t.pos_le.trans (Nat.le_succ _), h⟩ else 0) =
        feedbackJoinProb x (t.total + 1 : ℤ) *
          (if h : t.total < M₂ then
            feedbackGammaRWith M₂ lam mu q alpha x
              ⟨t.pos, t.total + 1, t.pos_ge, t.pos_le.trans (Nat.le_succ _), h⟩ else 0) := by
      by_cases hlt : t.total < M₁
      · rw [dite_eq_left_of_eq_true (eq_true hlt),
          dite_eq_left_of_eq_true (eq_true (hlt.trans_le hM))]
      · have htot : t.total = M₁ := le_antisymm t.total_le (not_lt.mp hlt)
        have hjoin_t : feedbackJoinProb x (t.total + 1 : ℤ) = 0 := by simpa [htot] using hjoin1
        rw [dite_eq_right_of_eq_false (eq_false hlt), hjoin_t, zero_mul, zero_mul]
    by_cases h1 : t.pos = 1
    · rw [dite_eq_left_of_eq_true (eq_true h1)] at hfs
      simp only [eq_true h1, ↓reduceIte, ↓reduceDIte]
      have hfs' : (lam + mu + alpha) * v t =
          lam * (feedbackJoinProb x (t.total + 1 : ℤ) *
            (if h : t.total < M₂ then feedbackGammaRWith M₂ lam mu q alpha x
              ⟨t.pos, t.total + 1, t.pos_ge, t.pos_le.trans (Nat.le_succ _), h⟩ else 0) +
            (1 - feedbackJoinProb x (t.total + 1 : ℤ)) * v t) +
          (mu * q + mu * (1 - q) *
            v ⟨t.total, t.total, t.pos_ge.trans t.pos_le, le_rfl, t.total_le⟩) := hfs
      rw [hm1]; field_simp [hden]; linear_combination hfs'
    · rw [dite_eq_right_of_eq_false (eq_false h1)] at hfs
      simp only [eq_false h1, ↓reduceIte, ↓reduceDIte]
      have hfs' : (lam + mu + alpha) * v t =
          lam * (feedbackJoinProb x (t.total + 1 : ℤ) *
            (if h : t.total < M₂ then feedbackGammaRWith M₂ lam mu q alpha x
              ⟨t.pos, t.total + 1, t.pos_ge, t.pos_le.trans (Nat.le_succ _), h⟩ else 0) +
            (1 - feedbackJoinProb x (t.total + 1 : ℤ)) * v t) +
          (mu * (q + (1 - q) * (1 - feedbackJoinProb x (t.total : ℤ))) *
            v ⟨t.pos - 1, t.total - 1, by have := t.pos_ge; omega,
              by have := t.pos_le; omega, by have := t.total_le; omega⟩ +
          mu * (1 - q) * feedbackJoinProb x (t.total : ℤ) *
            v ⟨t.pos - 1, t.total, by have := t.pos_ge; omega,
              by have := t.pos_le; omega, t.total_le⟩) := hfs
      rw [hm1]; field_simp [hden]; linear_combination hfs'
  exact congrFun (eq_feedbackGammaRWith_of_poisson hlam hmu hq0 hq1 hα hjoin1 hv) s

theorem feedbackGammaNWith_eq_feedbackGammaN {M : ℕ} {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hx : 0 ≤ x) (hMx : feedbackCutoff x ≤ M) (s : FeedbackTransient (feedbackCutoff x)) :
    feedbackGammaNWith M lam mu q alpha x
        ⟨s.pos, s.total, s.pos_ge, s.pos_le, s.total_le.trans hMx⟩ =
      feedbackGammaN lam mu q alpha x s := by
  rw [← feedbackGammaNWith_cutoff]
  exact feedbackGammaNWith_restrict_eq hlam hmu hq0 hq1 hα
    (feedbackJoinProb_add_one_eq_zero_of_le hx le_rfl)
    (feedbackJoinProb_add_one_eq_zero_of_le hx hMx) hMx s

/-- Entrywise $N$-case expected discount factor $\mathbb{E}[e^{-\alpha W_{i,j}^{(x)}}]$ for
$1 \le i \le j$ (matching `feedbackGammaN` whenever $j \le \lfloor x \rfloor + 1$). -/
def feedbackGammaEntryN (lam mu q alpha x : ℝ) (i j : ℕ) : ℝ :=
  if h : 1 ≤ i ∧ i ≤ j then
    feedbackGammaNWith (max (feedbackCutoff x) j) lam mu q alpha x
      ⟨i, j, h.1, h.2, le_max_right _ _⟩
  else 0

/-- Expected payoff $z_{i,j}^{(x)}(\alpha) = \mathbb{E}[e^{-\alpha W_{i,j}^{(x)}}] - v$ in the
$N$-case (Section 3, line 337). -/
def feedbackPayoffN (lam mu q alpha v x : ℝ) (i j : ℕ) : ℝ :=
  feedbackGammaEntryN lam mu q alpha x i j - v

/-- Entrywise $R$-case expected discount factor
$\mathbb{E}[e^{-\alpha \widehat{W}_{i,j}^{(M, x)}}]$ for $1 \le i \le j \le M$. -/
def feedbackGammaEntryR (lam mu q alpha x : ℝ) (M i j : ℕ) : ℝ :=
  if h : 1 ≤ i ∧ i ≤ j ∧ j ≤ M then
    feedbackGammaRWith M lam mu q alpha x ⟨i, j, h.1, h.2.1, h.2.2⟩
  else 0

/-- $R$-case expected payoff
$\widehat{z}_{i,j}^{(M, x)}(\alpha) = \mathbb{E}[e^{-\alpha \widehat{W}_{i,j}^{(M, x)}}] - v$
(Section 4, line 382). -/
def feedbackPayoffR (lam mu q alpha v x : ℝ) (M i j : ℕ) : ℝ :=
  feedbackGammaEntryR lam mu q alpha x M i j - v

lemma feedbackGammaEntryN_def (lam mu q alpha x : ℝ) (i j : ℕ) :
    feedbackGammaEntryN lam mu q alpha x i j =
      if h : 1 ≤ i ∧ i ≤ j then
        feedbackGammaNWith (max (feedbackCutoff x) j) lam mu q alpha x
          ⟨i, j, h.1, h.2, le_max_right _ _⟩
      else 0 := rfl

lemma feedbackPayoffN_def (lam mu q alpha v x : ℝ) (i j : ℕ) :
    feedbackPayoffN lam mu q alpha v x i j =
      feedbackGammaEntryN lam mu q alpha x i j - v := rfl

lemma feedbackGammaEntryR_def (lam mu q alpha x : ℝ) (M i j : ℕ) :
    feedbackGammaEntryR lam mu q alpha x M i j =
      if h : 1 ≤ i ∧ i ≤ j ∧ j ≤ M then
        feedbackGammaRWith M lam mu q alpha x ⟨i, j, h.1, h.2.1, h.2.2⟩
      else 0 := rfl

lemma feedbackPayoffR_def (lam mu q alpha v x : ℝ) (M i j : ℕ) :
    feedbackPayoffR lam mu q alpha v x M i j =
      feedbackGammaEntryR lam mu q alpha x M i j - v := rfl

lemma feedbackGammaEntryN_eq_feedbackGammaN {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha) (hx : 0 ≤ x)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ feedbackCutoff x) :
    feedbackGammaEntryN lam mu q alpha x i j =
      feedbackGammaN lam mu q alpha x ⟨i, j, hi, hij, hj⟩ := by
  rw [feedbackGammaEntryN_def, dite_eq_left_of_eq_true (eq_true ⟨hi, hij⟩)]
  exact feedbackGammaNWith_eq_feedbackGammaN hlam hmu hq0 hq1 hα hx (le_max_left _ _)
    ⟨i, j, hi, hij, hj⟩

lemma feedbackGammaEntryN_eq_feedbackGammaNWith {M : ℕ} {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha) (hx : 0 ≤ x)
    (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hjM : j ≤ M) :
    feedbackGammaEntryN lam mu q alpha x i j =
      feedbackGammaNWith M lam mu q alpha x ⟨i, j, hi, hij, hjM⟩ := by
  have h1 := feedbackGammaNWith_restrict_eq hlam hmu hq0 hq1 hα
    (feedbackJoinProb_add_one_eq_zero_of_le hx (le_max_left _ j))
    (feedbackJoinProb_add_one_eq_zero_of_le hx (le_max_left _ M))
    (max_le_max_left _ hjM) ⟨i, j, hi, hij, le_max_right _ _⟩
  have h2 := feedbackGammaNWith_restrict_eq hlam hmu hq0 hq1 hα hjoin
    (feedbackJoinProb_add_one_eq_zero_of_le hx (le_max_left _ M))
    (le_max_right _ M) ⟨i, j, hi, hij, hjM⟩
  rw [feedbackGammaEntryN_def, dite_eq_left_of_eq_true (eq_true ⟨hi, hij⟩)]
  exact h1.symm.trans h2

end GammaAndPayoff

/-! ### 2. Small-$x$ Closed Forms and Closed-Interval Continuity -/

section SmallXAndContinuity

/-- Closed form for $\mathbb{E}[e^{-\alpha W_{1,1}^{(x)}}]$ on $0 \le x \le 1$ (Section 3,
eq. (3.8), line 254). -/
theorem feedbackGammaEntryN_one_one_of_le_one {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    feedbackGammaEntryN lam mu q alpha x 1 1 = mu * q / (alpha + mu * q) := by
  have hfl : ⌊x⌋ = (⌊x⌋₊ : ℤ) := Int.floor_eq_iff.mpr
    ⟨by exact_mod_cast Nat.floor_le hx0, by exact_mod_cast Nat.lt_floor_add_one x⟩
  have hp2 : feedbackJoinProb x (2 : ℤ) = 0 := by
    rw [feedbackJoinProb_def, hfl]
    rcases hx1.lt_or_eq with hlt | rfl
    · simp [Nat.floor_eq_zero.mpr hlt]
    · simp
  have hfs := feedbackGammaNWith_firstStep hlam hmu hq0 hq1 hα
    (feedbackJoinProb_add_one_eq_zero_of_le hx0 (le_max_left _ 1))
    ⟨1, 1, le_rfl, le_rfl, le_max_right _ _⟩
  rw [dite_eq_left_of_eq_true (eq_true rfl)] at hfs
  have hp2' : feedbackJoinProb x (((1 : ℕ) : ℤ) + 1) = 0 := by simpa using hp2
  rw [hp2'] at hfs
  have h11 : feedbackGammaEntryN lam mu q alpha x 1 1 =
      feedbackGammaNWith (max (feedbackCutoff x) 1) lam mu q alpha x
        ⟨1, 1, le_rfl, le_rfl, le_max_right _ _⟩ := by
    rw [feedbackGammaEntryN_def, dite_eq_left_of_eq_true (eq_true ⟨le_rfl, le_rfl⟩)]
  rw [← h11] at hfs
  have hden : alpha + mu * q ≠ 0 := by linarith [mul_pos hmu hq0]
  exact (eq_div_iff hden).mpr (by linarith)

/-- Closed form for $\mathbb{E}[e^{-\alpha W_{2,2}^{(x)}}]$ on $0 \le x \le 1$ (Section 3,
eq. (3.8), line 254). -/
theorem feedbackGammaEntryN_two_two_of_le_one {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    feedbackGammaEntryN lam mu q alpha x 2 2 =
      mu ^ 2 * q * (alpha + 2 * mu * q - mu * q ^ 2) /
        ((alpha + mu * q) * (alpha ^ 2 + 2 * mu * alpha + 2 * mu ^ 2 * q - mu ^ 2 * q ^ 2)) := by
  have hcut : feedbackCutoff x ≤ 2 := by
    rw [feedbackCutoff_def]; have : ⌊x⌋₊ ≤ 1 := Nat.floor_le_one_of_le_one hx1; omega
  let M : ℕ := 2
  have hjoin := feedbackJoinProb_add_one_eq_zero_of_le hx0 hcut
  have he11 : feedbackGammaEntryN lam mu q alpha x 1 1 =
      feedbackGammaNWith M lam mu q alpha x ⟨1, 1, le_rfl, le_rfl, by omega⟩ :=
    feedbackGammaEntryN_eq_feedbackGammaNWith hlam hmu hq0 hq1 hα hx0 hjoin le_rfl le_rfl (by omega)
  have he22 : feedbackGammaEntryN lam mu q alpha x 2 2 =
      feedbackGammaNWith M lam mu q alpha x ⟨2, 2, by omega, le_rfl, le_rfl⟩ :=
    feedbackGammaEntryN_eq_feedbackGammaNWith hlam hmu hq0 hq1 hα hx0 hjoin (by omega) le_rfl le_rfl
  have hs12 := feedbackGammaNWith_firstStep hlam hmu hq0 hq1 hα hjoin
    ⟨1, 2, le_rfl, by omega, le_rfl⟩
  have hs22 := feedbackGammaNWith_firstStep hlam hmu hq0 hq1 hα hjoin
    ⟨2, 2, by omega, le_rfl, le_rfl⟩
  have hp3 : feedbackJoinProb x (((2 : ℕ) : ℤ) + 1) = 0 := by simpa using hjoin
  rw [dite_eq_left_of_eq_true (eq_true rfl), hp3] at hs12
  rw [dite_eq_right_of_eq_false (eq_false (by omega : (2 : ℕ) ≠ 1)), hp3] at hs22
  set g11 := feedbackGammaNWith M lam mu q alpha x ⟨1, 1, le_rfl, le_rfl, by omega⟩
  set g12 := feedbackGammaNWith M lam mu q alpha x ⟨1, 2, le_rfl, by omega, le_rfl⟩
  set g22 := feedbackGammaNWith M lam mu q alpha x ⟨2, 2, by omega, le_rfl, le_rfl⟩
  have hg11_cast : feedbackGammaNWith M lam mu q alpha x
      ⟨2 - 1, 2 - 1, by omega, by omega, by omega⟩ = g11 := rfl
  have hg12_cast : feedbackGammaNWith M lam mu q alpha x
      ⟨2 - 1, 2, by omega, by omega, by omega⟩ = g12 := rfl
  have eq12 : (mu + alpha) * g12 = mu * q + mu * (1 - q) * g22 := by linarith
  have eq22 : (mu + alpha) * g22 = mu * q * g11 + mu * (1 - q) * g12 := by
    rw [hg11_cast, hg12_cast] at hs22
    linarith
  have h11_val : g11 = mu * q / (alpha + mu * q) := by
    rw [← he11]; exact feedbackGammaEntryN_one_one_of_le_one hlam hmu hq0 hq1 hα hx0 hx1
  have hden1 : alpha + mu * q ≠ 0 := by linarith [mul_pos hmu hq0]
  have hden2 : alpha ^ 2 + 2 * mu * alpha + 2 * mu ^ 2 * q - mu ^ 2 * q ^ 2 ≠ 0 := by
    have hpos : 0 < alpha ^ 2 + 2 * mu * alpha + mu ^ 2 * q * (2 - q) := by
      have : 0 < 2 - q := by linarith
      positivity
    linarith
  have hquad : (alpha ^ 2 + 2 * mu * alpha + 2 * mu ^ 2 * q - mu ^ 2 * q ^ 2) * g22 =
      mu * q * (mu + alpha) * g11 + mu ^ 2 * q * (1 - q) := by
    have h1 : (mu + alpha) * ((mu + alpha) * g22) =
        (mu + alpha) * (mu * q * g11) + mu * (1 - q) * ((mu + alpha) * g12) := by
      linear_combination (mu + alpha) * eq22
    rw [eq12] at h1
    linear_combination h1
  rw [h11_val] at hquad
  have hfin : g22 * ((alpha + mu * q) * (alpha ^ 2 + 2 * mu * alpha + 2 * mu ^ 2 * q -
      mu ^ 2 * q ^ 2)) = mu ^ 2 * q * (alpha + 2 * mu * q - mu * q ^ 2) := by
    have hc : (alpha + mu * q) * (mu * q * (mu + alpha) * (mu * q / (alpha + mu * q)) +
        mu ^ 2 * q * (1 - q)) =
        mu ^ 2 * q * (alpha + 2 * mu * q - mu * q ^ 2) := by
      field_simp [hden1]; ring
    linear_combination (alpha + mu * q) * hquad + hc
  rw [he22]
  exact (eq_div_iff (mul_ne_zero hden1 hden2)).mpr hfin

private lemma feedbackJoinProb_eq_on_Icc (m k : ℕ) :
    Set.EqOn (fun x : ℝ ↦ feedbackJoinProb x (k : ℤ))
      (fun x : ℝ ↦ if k ≤ m then (1 : ℝ) else if k = m + 1 then x - (m : ℝ) else 0)
      (Set.Icc (m : ℝ) (m + 1 : ℝ)) := by
  intro x ⟨hlo, hhi⟩
  dsimp only
  rcases hhi.lt_or_eq with hlt | rfl
  · have hfl : ⌊x⌋ = (m : ℤ) := Int.floor_eq_iff.mpr ⟨hlo, by exact_mod_cast hlt⟩
    rw [feedbackJoinProb_def, hfl]
    split_ifs <;> simp_all <;> omega
  · rw [show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring, feedbackJoinProb_natCast_eq]
    by_cases hk1 : k ≤ m
    · have hk2 : (k : ℤ) ≤ (m : ℤ) + 1 := by omega
      simp [hk1, hk2]
    · by_cases hk2 : k = m + 1
      · subst hk2; simp [hk1]
      · have hk3 : ¬ (k : ℤ) ≤ (m : ℤ) + 1 := by omega
        simp [hk1, hk2, hk3]

private lemma continuousOn_feedbackJoinProb_Icc (m k : ℕ) :
    ContinuousOn (fun x : ℝ ↦ feedbackJoinProb x (k : ℤ)) (Set.Icc (m : ℝ) (m + 1 : ℝ)) := by
  refine ContinuousOn.congr ?_ (feedbackJoinProb_eq_on_Icc m k)
  split_ifs
  · exact continuousOn_const
  · exact continuousOn_id.sub continuousOn_const
  · exact continuousOn_const

private lemma feedbackJoinProb_add_two_eq_zero_on_Icc {m : ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc (m : ℝ) (m + 1 : ℝ)) :
    feedbackJoinProb x (((m + 1 : ℕ) : ℤ) + 1) = 0 := by
  have hx0 : 0 ≤ x := (Nat.cast_nonneg m).trans hx.1
  rcases hx.2.lt_or_eq with hlt | rfl
  · have hcut : feedbackCutoff x = m + 1 := by
      rw [feedbackCutoff_def]
      exact congrArg (· + 1) ((Nat.floor_eq_iff hx0).mpr ⟨hx.1, by exact_mod_cast hlt⟩)
    exact feedbackJoinProb_add_one_eq_zero_of_le hx0 hcut.le
  · rw [show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring, feedbackJoinProb_natCast_eq]
    simp

private lemma continuousWithinAt_finset_sum_real {α : Type*} (u : Finset α)
    {f : α → ℝ → ℝ} {S : Set ℝ} {x : ℝ}
    (h : ∀ a ∈ u, ContinuousWithinAt (f a) S x) :
    ContinuousWithinAt (fun y ↦ ∑ a ∈ u, f a y) S x := by
  classical
  induction u using Finset.cons_induction with
  | empty => simpa using continuousWithinAt_const
  | cons a u' ha ih =>
    simp only [Finset.sum_cons]
    exact (h a (Finset.mem_cons_self a u')).add
      (ih fun b hb ↦ h b (Finset.mem_cons_of_mem hb))

/-- Continuity on the closed interval $[m, m + 1]$ of `feedbackGammaNWith (m + 1)`. -/
theorem continuousOn_feedbackGammaNWith_Icc {m : ℕ} {lam mu q alpha : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha) :
    ContinuousOn (fun x : ℝ ↦ feedbackGammaNWith (m + 1) lam mu q alpha x)
      (Set.Icc (m : ℝ) (m + 1 : ℝ)) := by
  let A : ℝ → Matrix (FeedbackTransient (m + 1)) (FeedbackTransient (m + 1)) ℝ :=
    fun x ↦ (1 : Matrix _ _ ℝ) - feedbackTransProbNWith (m + 1) lam mu q alpha x
  have hA_cont : ContinuousOn A (Set.Icc (m : ℝ) (m + 1 : ℝ)) := by
    change ContinuousOn (fun x (s s' : FeedbackTransient (m + 1)) ↦ A x s s')
      (Set.Icc (m : ℝ) (m + 1 : ℝ))
    rw [continuousOn_pi]
    intro s
    rw [continuousOn_pi]
    intro s'
    dsimp only [A, Matrix.sub_apply]
    refine continuousOn_const.sub ?_
    simp only [feedbackTransProbNWith_def]
    have hjoin : ContinuousOn (fun x ↦ feedbackJoinProb x (↑s.total + 1))
        (Set.Icc (m : ℝ) (m + 1 : ℝ)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        continuousOn_feedbackJoinProb_Icc m (s.total + 1)
    refine ContinuousOn.add (ContinuousOn.add ?_ ?_) continuousOn_const
    · split_ifs
      · exact (continuousOn_const.mul hjoin).div_const _
      · exact continuousOn_const
    · split_ifs
      · exact (continuousOn_const.mul (continuousOn_const.sub hjoin)).div_const _
      · exact continuousOn_const
  have hinv_cont : ContinuousOn (fun x ↦ (A x)⁻¹) (Set.Icc (m : ℝ) (m + 1 : ℝ)) := by
    intro x hx
    have hu := isUnit_one_sub_feedbackTransProbNWith hlam hmu hq0 hq1 hα
      (feedbackJoinProb_add_two_eq_zero_on_Icc hx)
    have hdet_ne : (A x).det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
    exact (continuousAt_matrix_inv (A x)
      (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet_ne)).comp_continuousWithinAt
      (hA_cont x hx)
  intro x hx
  have hm := hinv_cont x hx
  rw [continuousWithinAt_pi]
  intro s
  have : (fun y ↦ feedbackGammaNWith (m + 1) lam mu q alpha y s) =
      fun y ↦ ((A y)⁻¹ *ᵥ feedbackExitRewardVec lam mu q alpha (m + 1)) s := rfl
  rw [this]
  simp only [Matrix.mulVec, dotProduct]
  exact continuousWithinAt_finset_sum_real Finset.univ fun t _ ↦
    ((continuousWithinAt_pi.mp (continuousWithinAt_pi.mp hm s) t).mul continuousWithinAt_const)

/-- Continuity on the closed interval $[m, m + 1]$ of `feedbackGammaRWith (m + 1)`. -/
theorem continuousOn_feedbackGammaRWith_Icc {m : ℕ} {lam mu q alpha : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha) :
    ContinuousOn (fun x : ℝ ↦ feedbackGammaRWith (m + 1) lam mu q alpha x)
      (Set.Icc (m : ℝ) (m + 1 : ℝ)) := by
  let A : ℝ → Matrix (FeedbackTransient (m + 1)) (FeedbackTransient (m + 1)) ℝ :=
    fun x ↦ (1 : Matrix _ _ ℝ) - feedbackTransProbRWith (m + 1) lam mu q alpha x
  have hA_cont : ContinuousOn A (Set.Icc (m : ℝ) (m + 1 : ℝ)) := by
    change ContinuousOn (fun x (s s' : FeedbackTransient (m + 1)) ↦ A x s s')
      (Set.Icc (m : ℝ) (m + 1 : ℝ))
    rw [continuousOn_pi]
    intro s
    rw [continuousOn_pi]
    intro s'
    dsimp only [A, Matrix.sub_apply]
    refine continuousOn_const.sub ?_
    simp only [feedbackTransProbRWith_def]
    have hjoin1 : ContinuousOn (fun x ↦ feedbackJoinProb x (↑s.total + 1))
        (Set.Icc (m : ℝ) (m + 1 : ℝ)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        continuousOn_feedbackJoinProb_Icc m (s.total + 1)
    have hjoin0 := continuousOn_feedbackJoinProb_Icc m s.total
    refine ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_
    · split_ifs
      · exact (continuousOn_const.mul hjoin1).div_const _
      · exact continuousOn_const
    · split_ifs
      · exact (continuousOn_const.mul (continuousOn_const.sub hjoin1)).div_const _
      · exact continuousOn_const
    · by_cases hs1 : s.pos = 1
      · simp only [hs1, ↓reduceIte]
        split_ifs <;> exact continuousOn_const
      · simp only [hs1, ↓reduceIte]
        refine ContinuousOn.add ?_ ?_
        · split_ifs
          · exact (continuousOn_const.mul (continuousOn_const.add
              (continuousOn_const.mul (continuousOn_const.sub hjoin0)))).div_const _
          · exact continuousOn_const
        · split_ifs
          · exact (continuousOn_const.mul hjoin0).div_const _
          · exact continuousOn_const
  have hinv_cont : ContinuousOn (fun x ↦ (A x)⁻¹) (Set.Icc (m : ℝ) (m + 1 : ℝ)) := by
    intro x hx
    have hu := isUnit_one_sub_feedbackTransProbRWith hlam hmu hq0 hq1 hα
      (feedbackJoinProb_add_two_eq_zero_on_Icc hx)
    have hdet_ne : (A x).det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
    exact (continuousAt_matrix_inv (A x)
      (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet_ne)).comp_continuousWithinAt
      (hA_cont x hx)
  intro x hx
  have hm := hinv_cont x hx
  rw [continuousWithinAt_pi]
  intro s
  have : (fun y ↦ feedbackGammaRWith (m + 1) lam mu q alpha y s) =
      fun y ↦ ((A y)⁻¹ *ᵥ feedbackExitRewardVec lam mu q alpha (m + 1)) s := rfl
  rw [this]
  simp only [Matrix.mulVec, dotProduct]
  exact continuousWithinAt_finset_sum_real Finset.univ fun t _ ↦
    ((continuousWithinAt_pi.mp (continuousWithinAt_pi.mp hm s) t).mul continuousWithinAt_const)

end SmallXAndContinuity

end Papers.arxiv_2507_11263
