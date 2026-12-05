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
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import Papers.arxiv_2507_11263.Defs

import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Substochastic Resolvents, Seneta Contraction, and Irreducibility Boundary

Resolvent and spectral analysis for Taylor and Wang, *Strategic Customer Behavior in an M/M/1
Feedback Queue with General Payoffs* (`arXiv:2507.11263`), covering Sections 3–4:

1. **General-cutoff QBD matrices and Seneta spectral contraction** (`feedbackTransProbNWith`,
   `feedbackTransProbRWith`, `perronRoot_feedbackTransProbN_lt_one`,
   `perronRoot_feedbackTransProbR_lt_one`, `isUnit_one_sub_feedbackTransProbNC`): proves
   `perronRoot < 1` and Neumann-series invertibility of $I - P_\alpha^{(x)}$ and
   $I - \widehat{P}_\alpha^{(M, x)}$ for all $\alpha \ge 0$ (and $\mathrm{Re}(\alpha) \ge 0$ in
   the complex case) and all thresholds $x \ge 0$, including integer thresholds.
2. **Exact irreducibility boundary** (`isIrreducible_feedbackTransProbN_of_not_int`,
   `not_isIrreducible_feedbackTransProbN_of_natCast`,
   `inv_one_sub_feedbackTransProbR_eq_zero_of_natCast`): verifies irreducibility for fractional
   thresholds and establishes the counterexample at integer $x = m \ge 1$ where level $m + 1$ is
   unreachable from levels $\le m$.

## Main declarations

- - `Papers.arxiv_2507_11263.feedbackTransProbNWith`,
  `Papers.arxiv_2507_11263.feedbackTransProbRWith`.
- `Papers.arxiv_2507_11263.perronRoot_feedbackTransProbNWith_lt_one`,
  `Papers.arxiv_2507_11263.perronRoot_feedbackTransProbRWith_lt_one`,
  `Papers.arxiv_2507_11263.perronRoot_feedbackTransProbN_lt_one`,
  `Papers.arxiv_2507_11263.perronRoot_feedbackTransProbR_lt_one`.
- `Papers.arxiv_2507_11263.isUnit_one_sub_feedbackTransProbN`,
  `Papers.arxiv_2507_11263.isUnit_one_sub_feedbackTransProbR`,
  `Papers.arxiv_2507_11263.isUnit_one_sub_feedbackTransProbNC`.
- `Papers.arxiv_2507_11263.inv_one_sub_feedbackTransProbN_nonneg`,
  `Papers.arxiv_2507_11263.inv_one_sub_feedbackTransProbR_nonneg`.
- `Papers.arxiv_2507_11263.isIrreducible_feedbackTransProbN_of_not_int`,
  `Papers.arxiv_2507_11263.not_isIrreducible_feedbackTransProbN_of_natCast`,
  `Papers.arxiv_2507_11263.inv_one_sub_feedbackTransProbR_eq_zero_of_natCast`.

## Source correspondence

- Section 3: nonsingularity of $I - P_\alpha^{(x)}$ (line 241).
- Section 4: nonsingularity and boundary-block analysis of
  $(I - \widehat{P}_\alpha^{(\lfloor x \rfloor + 1, x)})^{-1}$ (line 453).

## Formalization Notes

- Lines 241 and 453 state that $P_\alpha^{(x)}$ is always irreducible and
  $(I - \widehat{P}_\alpha^{(\lfloor x \rfloor + 1, x)})^{-1} > 0$; both fail at every integer
  $x = m \ge 1$ (`not_isIrreducible_feedbackTransProbN_of_natCast`,
  `inv_one_sub_feedbackTransProbR_eq_zero_of_natCast`), while nonsingularity holds universally via
  Seneta's contraction theorem (`isUnit_one_sub_feedbackTransProbN`,
  `isUnit_one_sub_feedbackTransProbR`).
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix Topology

namespace Papers.arxiv_2507_11263

/-! ### 1. General-Cutoff Substochastic Matrices and Seneta Contraction -/

section SubstochasticAndPerron

/-- General-cutoff $N$-case substochastic jump matrix on `FeedbackTransient M` matching
`feedbackTransProbN` at `M = feedbackCutoff x` and extending to `M ≥ feedbackCutoff x`. -/
def feedbackTransProbNWith (M : ℕ) (lam mu q alpha x : ℝ) :
    Matrix (FeedbackTransient M) (FeedbackTransient M) ℝ :=
  fun s s' ↦
    let denom : ℝ := lam + mu + alpha
    let pJoin : ℝ := feedbackJoinProb x (s.total + 1 : ℤ)
    let arrTerm : ℝ :=
      (if s'.pos = s.pos ∧ s'.total = s.total + 1 then lam * pJoin / denom else 0) +
      (if s'.pos = s.pos ∧ s'.total = s.total then lam * (1 - pJoin) / denom else 0)
    let svcTerm : ℝ :=
      if s.pos = 1 then
        if s'.pos = s.total ∧ s'.total = s.total then mu * (1 - q) / denom else 0
      else
        (if s'.pos = s.pos - 1 ∧ s'.total = s.total - 1 then mu * q / denom else 0) +
        (if s'.pos = s.pos - 1 ∧ s'.total = s.total then mu * (1 - q) / denom else 0)
    arrTerm + svcTerm

lemma feedbackTransProbNWith_def (M : ℕ) (lam mu q alpha x : ℝ)
    (s s' : FeedbackTransient M) :
    feedbackTransProbNWith M lam mu q alpha x s s' =
      let denom : ℝ := lam + mu + alpha
      let pJoin : ℝ := feedbackJoinProb x (s.total + 1 : ℤ)
      ((if s'.pos = s.pos ∧ s'.total = s.total + 1 then lam * pJoin / denom else 0) +
        (if s'.pos = s.pos ∧ s'.total = s.total then lam * (1 - pJoin) / denom else 0)) +
      (if s.pos = 1 then
        if s'.pos = s.total ∧ s'.total = s.total then mu * (1 - q) / denom else 0
      else
        (if s'.pos = s.pos - 1 ∧ s'.total = s.total - 1 then mu * q / denom else 0) +
        (if s'.pos = s.pos - 1 ∧ s'.total = s.total then mu * (1 - q) / denom else 0)) := rfl

lemma feedbackTransProbNWith_cutoff (lam mu q alpha x : ℝ) :
    feedbackTransProbNWith (feedbackCutoff x) lam mu q alpha x =
      feedbackTransProbN lam mu q alpha x := by
  ext s s'
  rw [feedbackTransProbNWith_def, feedbackTransProbN_def]

/-- General-cutoff $R$-case substochastic jump matrix $\widehat{P}_\alpha^{(M, x)}$ on
`FeedbackTransient M` where the tagged customer uses threshold $M$ and others use threshold $x$.
Coincides with `feedbackTransProbR` when `M = feedbackCutoff x`. -/
def feedbackTransProbRWith (M : ℕ) (lam mu q alpha x : ℝ) :
    Matrix (FeedbackTransient M) (FeedbackTransient M) ℝ :=
  fun s s' ↦
    let denom : ℝ := lam + mu + alpha
    let pJoin : ℝ := feedbackJoinProb x (s.total + 1 : ℤ)
    let pRejoin : ℝ := feedbackJoinProb x (s.total : ℤ)
    let arrTerm : ℝ :=
      (if s'.pos = s.pos ∧ s'.total = s.total + 1 then lam * pJoin / denom else 0) +
      (if s'.pos = s.pos ∧ s'.total = s.total then lam * (1 - pJoin) / denom else 0)
    let svcTerm : ℝ :=
      if s.pos = 1 then
        if s'.pos = s.total ∧ s'.total = s.total then mu * (1 - q) / denom else 0
      else
        (if s'.pos = s.pos - 1 ∧ s'.total = s.total - 1 then
          mu * (q + (1 - q) * (1 - pRejoin)) / denom else 0) +
        (if s'.pos = s.pos - 1 ∧ s'.total = s.total then
          mu * (1 - q) * pRejoin / denom else 0)
    arrTerm + svcTerm

lemma feedbackTransProbRWith_def (M : ℕ) (lam mu q alpha x : ℝ)
    (s s' : FeedbackTransient M) :
    feedbackTransProbRWith M lam mu q alpha x s s' =
      let denom : ℝ := lam + mu + alpha
      let pJoin : ℝ := feedbackJoinProb x (s.total + 1 : ℤ)
      let pRejoin : ℝ := feedbackJoinProb x (s.total : ℤ)
      ((if s'.pos = s.pos ∧ s'.total = s.total + 1 then lam * pJoin / denom else 0) +
        (if s'.pos = s.pos ∧ s'.total = s.total then lam * (1 - pJoin) / denom else 0)) +
      (if s.pos = 1 then
        if s'.pos = s.total ∧ s'.total = s.total then mu * (1 - q) / denom else 0
      else
        (if s'.pos = s.pos - 1 ∧ s'.total = s.total - 1 then
          mu * (q + (1 - q) * (1 - pRejoin)) / denom else 0) +
        (if s'.pos = s.pos - 1 ∧ s'.total = s.total then
          mu * (1 - q) * pRejoin / denom else 0)) := rfl

lemma feedbackTransProbRWith_cutoff (lam mu q alpha x : ℝ) :
    feedbackTransProbRWith (feedbackCutoff x) lam mu q alpha x =
      feedbackTransProbR lam mu q alpha x := by
  ext s s'
  rw [feedbackTransProbRWith_def, feedbackTransProbR_def]

lemma feedbackJoinProb_add_one_eq_zero_of_le {M : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (hMx : feedbackCutoff x ≤ M) :
    feedbackJoinProb x (M + 1 : ℤ) = 0 := by
  have hfl : ⌊x⌋ = (⌊x⌋₊ : ℤ) := Int.floor_eq_iff.mpr
    ⟨by exact_mod_cast Nat.floor_le hx, by exact_mod_cast Nat.lt_floor_add_one x⟩
  apply feedbackJoinProb_of_add_two_le x
  rw [hfl]
  have hc : ⌊x⌋₊ + 1 ≤ M := by simpa [feedbackCutoff_def] using hMx
  omega

lemma sum_ite_mul_of_mem_feedback {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p]
    (c : ℝ) (v : α → ℝ) (a₀ : α) (ha₀ : p a₀) (huniq : ∀ b, p b → b = a₀) :
    (∑ a : α, (if p a then c else 0) * v a) = c * v a₀ := by
  rw [Finset.sum_eq_single a₀
    (fun b _ hb ↦ by rw [ite_eq_right_iff.mpr fun h ↦ (hb (huniq b h)).elim, zero_mul])
    (fun h ↦ (h (Finset.mem_univ a₀)).elim)]
  simp only [ha₀, ↓reduceIte]

private lemma sum_eq_ite_of_mem_real {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] (c : ℝ) (huniq : ∃ a : α, p a ∧ ∀ b, p b → b = a) :
    (∑ a : α, if p a then c else 0) = c := by
  obtain ⟨a, ha, huniq⟩ := huniq
  simpa using sum_ite_mul_of_mem_feedback p c (fun _ ↦ 1) a ha huniq

lemma sum_arr_ite_mul_feedback {M : ℕ} (lam mu alpha x : ℝ) (v : FeedbackTransient M → ℝ)
    (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0) (s : FeedbackTransient M) :
    (∑ s' : FeedbackTransient M,
      (if s'.pos = s.pos ∧ s'.total = s.total + 1 then
        lam * feedbackJoinProb x (s.total + 1 : ℤ) / (lam + mu + alpha)
      else 0) * v s') =
      lam * feedbackJoinProb x (s.total + 1 : ℤ) / (lam + mu + alpha) *
        (if h : s.total < M then
          v ⟨s.pos, s.total + 1, s.pos_ge, s.pos_le.trans (Nat.le_succ _), h⟩ else 0) := by
  by_cases hlt : s.total < M
  · rw [dite_eq_left_of_eq_true (eq_true hlt)]
    exact sum_ite_mul_of_mem_feedback _ _ v
      ⟨s.pos, s.total + 1, s.pos_ge, s.pos_le.trans (Nat.le_succ _), hlt⟩
      ⟨rfl, rfl⟩ (fun b ⟨h1, h2⟩ ↦ FeedbackTransient.ext h1 h2)
  · have htot : s.total = M := le_antisymm s.total_le (not_lt.mp hlt)
    rw [dite_eq_right_of_eq_false (eq_false hlt), htot, hjoin]
    simp

lemma feedbackTransProbNWith_nonneg {M : ℕ} {lam mu q alpha x : ℝ} (hlam : 0 ≤ lam)
    (hmu : 0 ≤ mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (s s' : FeedbackTransient M) :
    0 ≤ feedbackTransProbNWith M lam mu q alpha x s s' := by
  rw [feedbackTransProbNWith_def]
  have hden : 0 ≤ lam + mu + alpha := by linarith
  have hp0 : 0 ≤ feedbackJoinProb x (s.total + 1 : ℤ) := feedbackJoinProb_nonneg x _
  have hp1 : 0 ≤ 1 - feedbackJoinProb x (s.total + 1 : ℤ) :=
    sub_nonneg.mpr (feedbackJoinProb_le_one x _)
  have hq' : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  refine add_nonneg (add_nonneg ?_ ?_) ?_ <;> split_ifs <;> positivity

lemma feedbackTransProbRWith_nonneg {M : ℕ} {lam mu q alpha x : ℝ} (hlam : 0 ≤ lam)
    (hmu : 0 ≤ mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (s s' : FeedbackTransient M) :
    0 ≤ feedbackTransProbRWith M lam mu q alpha x s s' := by
  rw [feedbackTransProbRWith_def]
  have hden : 0 ≤ lam + mu + alpha := by linarith
  have hp0 : 0 ≤ feedbackJoinProb x (s.total + 1 : ℤ) := feedbackJoinProb_nonneg x _
  have hp1 : 0 ≤ 1 - feedbackJoinProb x (s.total + 1 : ℤ) :=
    sub_nonneg.mpr (feedbackJoinProb_le_one x _)
  have hr0 : 0 ≤ feedbackJoinProb x (s.total : ℤ) := feedbackJoinProb_nonneg x _
  have hr1 : 0 ≤ 1 - feedbackJoinProb x (s.total : ℤ) :=
    sub_nonneg.mpr (feedbackJoinProb_le_one x _)
  have hq' : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  refine add_nonneg (add_nonneg ?_ ?_) ?_ <;> split_ifs <;> positivity

lemma feedbackTransProbNWith_rowSum_of_joinZero {M : ℕ} {lam mu q alpha x : ℝ}
    (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0) (hden : lam + mu + alpha ≠ 0)
    (s : FeedbackTransient M) :
    (∑ s' : FeedbackTransient M, feedbackTransProbNWith M lam mu q alpha x s s') =
      1 - (alpha + (if s.pos = 1 then mu * q else 0)) / (lam + mu + alpha) := by
  simp only [feedbackTransProbNWith_def, Finset.sum_add_distrib]
  have harr1 := sum_arr_ite_mul_feedback lam mu alpha x (fun _ ↦ 1) hjoin s
  simp only [mul_one] at harr1
  have harr1' : (∑ s' : FeedbackTransient M,
      if s'.pos = s.pos ∧ s'.total = s.total + 1 then
        lam * feedbackJoinProb x (s.total + 1 : ℤ) / (lam + mu + alpha) else 0) =
      lam * feedbackJoinProb x (s.total + 1 : ℤ) / (lam + mu + alpha) := by
    by_cases hlt : s.total < M
    · simpa [hlt] using harr1
    · have htot : s.total = M := le_antisymm s.total_le (not_lt.mp hlt)
      simp [htot, hjoin]
  have harr2 : (∑ s' : FeedbackTransient M,
      if s'.pos = s.pos ∧ s'.total = s.total then
        lam * (1 - feedbackJoinProb x (s.total + 1 : ℤ)) / (lam + mu + alpha) else 0) =
      lam * (1 - feedbackJoinProb x (s.total + 1 : ℤ)) / (lam + mu + alpha) :=
    sum_eq_ite_of_mem_real _ _ ⟨s, ⟨rfl, rfl⟩, fun b ⟨h1, h2⟩ ↦ FeedbackTransient.ext h1 h2⟩
  rw [harr1', harr2]
  by_cases hpos1 : s.pos = 1
  · have hsvc : (∑ s' : FeedbackTransient M,
        if s.pos = 1 then
          if s'.pos = s.total ∧ s'.total = s.total then mu * (1 - q) / (lam + mu + alpha) else 0
        else
          (if s'.pos = s.pos - 1 ∧ s'.total = s.total - 1 then
            mu * q / (lam + mu + alpha) else 0) +
          (if s'.pos = s.pos - 1 ∧ s'.total = s.total then
            mu * (1 - q) / (lam + mu + alpha) else 0)) =
        mu * (1 - q) / (lam + mu + alpha) := by
      simp only [hpos1, ↓reduceIte]
      exact sum_eq_ite_of_mem_real _ _
        ⟨⟨s.total, s.total, s.pos_ge.trans s.pos_le, le_rfl, s.total_le⟩,
          ⟨rfl, rfl⟩, fun b ⟨h1, h2⟩ ↦ FeedbackTransient.ext h1 h2⟩
    rw [hsvc]; simp only [hpos1, ↓reduceIte]; field_simp [hden]; ring
  · have hge2 : 2 ≤ s.pos := by have := s.pos_ge; omega
    have hsvc1 : (∑ s' : FeedbackTransient M,
        if s'.pos = s.pos - 1 ∧ s'.total = s.total - 1 then mu * q / (lam + mu + alpha) else 0) =
        mu * q / (lam + mu + alpha) :=
      sum_eq_ite_of_mem_real _ _
        ⟨⟨s.pos - 1, s.total - 1, by omega,
          by have := s.pos_le; omega, by have := s.total_le; omega⟩,
          ⟨rfl, rfl⟩, fun b ⟨h1, h2⟩ ↦ FeedbackTransient.ext h1 h2⟩
    have hsvc2 : (∑ s' : FeedbackTransient M,
        if s'.pos = s.pos - 1 ∧ s'.total = s.total then
          mu * (1 - q) / (lam + mu + alpha) else 0) = mu * (1 - q) / (lam + mu + alpha) :=
      sum_eq_ite_of_mem_real _ _
        ⟨⟨s.pos - 1, s.total, by omega, by have := s.pos_le; omega, s.total_le⟩,
          ⟨rfl, rfl⟩, fun b ⟨h1, h2⟩ ↦ FeedbackTransient.ext h1 h2⟩
    have hsvc : (∑ s' : FeedbackTransient M,
        if s.pos = 1 then
          if s'.pos = s.total ∧ s'.total = s.total then mu * (1 - q) / (lam + mu + alpha) else 0
        else
          (if s'.pos = s.pos - 1 ∧ s'.total = s.total - 1 then
            mu * q / (lam + mu + alpha) else 0) +
          (if s'.pos = s.pos - 1 ∧ s'.total = s.total then
            mu * (1 - q) / (lam + mu + alpha) else 0)) =
        mu * q / (lam + mu + alpha) + mu * (1 - q) / (lam + mu + alpha) := by
      simp only [hpos1, ↓reduceIte, Finset.sum_add_distrib, hsvc1, hsvc2]
    rw [hsvc]; simp only [hpos1, ↓reduceIte]; field_simp [hden]; ring

lemma feedbackTransProbRWith_rowSum_of_joinZero {M : ℕ} {lam mu q alpha x : ℝ}
    (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0) (hden : lam + mu + alpha ≠ 0)
    (s : FeedbackTransient M) :
    (∑ s' : FeedbackTransient M, feedbackTransProbRWith M lam mu q alpha x s s') =
      1 - (alpha + (if s.pos = 1 then mu * q else 0)) / (lam + mu + alpha) := by
  simp only [feedbackTransProbRWith_def, Finset.sum_add_distrib]
  have harr2 : (∑ s' : FeedbackTransient M,
      if s'.pos = s.pos ∧ s'.total = s.total then
        lam * (1 - feedbackJoinProb x (s.total + 1 : ℤ)) / (lam + mu + alpha) else 0) =
      lam * (1 - feedbackJoinProb x (s.total + 1 : ℤ)) / (lam + mu + alpha) :=
    sum_eq_ite_of_mem_real _ _ ⟨s, ⟨rfl, rfl⟩, fun b ⟨h1, h2⟩ ↦ FeedbackTransient.ext h1 h2⟩
  have harr1 : (∑ s' : FeedbackTransient M,
      if s'.pos = s.pos ∧ s'.total = s.total + 1 then
        lam * feedbackJoinProb x (s.total + 1 : ℤ) / (lam + mu + alpha) else 0) =
      lam * feedbackJoinProb x (s.total + 1 : ℤ) / (lam + mu + alpha) := by
    by_cases hlt : s.total < M
    · exact sum_eq_ite_of_mem_real _ _
        ⟨⟨s.pos, s.total + 1, s.pos_ge, s.pos_le.trans (Nat.le_succ _), hlt⟩,
          ⟨rfl, rfl⟩, fun b ⟨h1, h2⟩ ↦ FeedbackTransient.ext h1 h2⟩
    · have htot : s.total = M := le_antisymm s.total_le (not_lt.mp hlt)
      simp [htot, hjoin]
  rw [harr1, harr2]
  by_cases hpos1 : s.pos = 1
  · have hsvc : (∑ s' : FeedbackTransient M,
        if s.pos = 1 then
          if s'.pos = s.total ∧ s'.total = s.total then mu * (1 - q) / (lam + mu + alpha) else 0
        else
          (if s'.pos = s.pos - 1 ∧ s'.total = s.total - 1 then
            mu * (q + (1 - q) * (1 - feedbackJoinProb x (s.total : ℤ))) / (lam + mu + alpha)
          else 0) +
          (if s'.pos = s.pos - 1 ∧ s'.total = s.total then
            mu * (1 - q) * feedbackJoinProb x (s.total : ℤ) / (lam + mu + alpha) else 0)) =
        mu * (1 - q) / (lam + mu + alpha) := by
      simp only [hpos1, ↓reduceIte]
      exact sum_eq_ite_of_mem_real _ _
        ⟨⟨s.total, s.total, s.pos_ge.trans s.pos_le, le_rfl, s.total_le⟩,
          ⟨rfl, rfl⟩, fun b ⟨h1, h2⟩ ↦ FeedbackTransient.ext h1 h2⟩
    rw [hsvc]; simp only [hpos1, ↓reduceIte]; field_simp [hden]; ring
  · have hge2 : 2 ≤ s.pos := by have := s.pos_ge; omega
    have hsvc1 : (∑ s' : FeedbackTransient M,
        if s'.pos = s.pos - 1 ∧ s'.total = s.total - 1 then
          mu * (q + (1 - q) * (1 - feedbackJoinProb x (s.total : ℤ))) / (lam + mu + alpha)
        else 0) =
        mu * (q + (1 - q) * (1 - feedbackJoinProb x (s.total : ℤ))) / (lam + mu + alpha) :=
      sum_eq_ite_of_mem_real _ _
        ⟨⟨s.pos - 1, s.total - 1, by omega,
          by have := s.pos_le; omega, by have := s.total_le; omega⟩,
          ⟨rfl, rfl⟩, fun b ⟨h1, h2⟩ ↦ FeedbackTransient.ext h1 h2⟩
    have hsvc2 : (∑ s' : FeedbackTransient M,
        if s'.pos = s.pos - 1 ∧ s'.total = s.total then
          mu * (1 - q) * feedbackJoinProb x (s.total : ℤ) / (lam + mu + alpha) else 0) =
        mu * (1 - q) * feedbackJoinProb x (s.total : ℤ) / (lam + mu + alpha) :=
      sum_eq_ite_of_mem_real _ _
        ⟨⟨s.pos - 1, s.total, by omega, by have := s.pos_le; omega, s.total_le⟩,
          ⟨rfl, rfl⟩, fun b ⟨h1, h2⟩ ↦ FeedbackTransient.ext h1 h2⟩
    have hsvc : (∑ s' : FeedbackTransient M,
        if s.pos = 1 then
          if s'.pos = s.total ∧ s'.total = s.total then mu * (1 - q) / (lam + mu + alpha) else 0
        else
          (if s'.pos = s.pos - 1 ∧ s'.total = s.total - 1 then
            mu * (q + (1 - q) * (1 - feedbackJoinProb x (s.total : ℤ))) / (lam + mu + alpha)
          else 0) +
          (if s'.pos = s.pos - 1 ∧ s'.total = s.total then
            mu * (1 - q) * feedbackJoinProb x (s.total : ℤ) / (lam + mu + alpha) else 0)) =
        mu * (q + (1 - q) * (1 - feedbackJoinProb x (s.total : ℤ))) / (lam + mu + alpha) +
          mu * (1 - q) * feedbackJoinProb x (s.total : ℤ) / (lam + mu + alpha) := by
      simp only [hpos1, ↓reduceIte, Finset.sum_add_distrib, hsvc1, hsvc2]
    rw [hsvc]; simp only [hpos1, ↓reduceIte]; field_simp [hden]; ring

lemma isRowSubstochastic_feedbackTransProbNWith {M : ℕ} {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0) :
    (feedbackTransProbNWith M lam mu q alpha x).IsRowSubstochastic := by
  refine ⟨feedbackTransProbNWith_nonneg hlam hmu.le hq0 hq1 hα, fun s ↦ ?_⟩
  have hden_pos : 0 < lam + mu + alpha := by linarith
  rw [feedbackTransProbNWith_rowSum_of_joinZero hjoin hden_pos.ne' s]
  have hnum_nn : 0 ≤ alpha + (if s.pos = 1 then mu * q else 0) := by split_ifs <;> positivity
  exact sub_le_self 1 (div_nonneg hnum_nn hden_pos.le)

lemma isRowSubstochastic_feedbackTransProbRWith {M : ℕ} {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0) :
    (feedbackTransProbRWith M lam mu q alpha x).IsRowSubstochastic := by
  refine ⟨feedbackTransProbRWith_nonneg hlam hmu.le hq0 hq1 hα, fun s ↦ ?_⟩
  have hden_pos : 0 < lam + mu + alpha := by linarith
  rw [feedbackTransProbRWith_rowSum_of_joinZero hjoin hden_pos.ne' s]
  have hnum_nn : 0 ≤ alpha + (if s.pos = 1 then mu * q else 0) := by split_ifs <;> positivity
  exact sub_le_self 1 (div_nonneg hnum_nn hden_pos.le)

private lemma exists_pow_rowSum_lt_one_of_step_down {M : ℕ}
    {P : Matrix (FeedbackTransient M) (FeedbackTransient M) ℝ}
    (hP : P.IsRowSubstochastic)
    (hpos1 : ∀ s : FeedbackTransient M, s.pos = 1 → ∑ s', P s s' < 1)
    (hstep : ∀ (s : FeedbackTransient M) (hs : 1 < s.pos),
      0 < P s ⟨s.pos - 1, s.total - 1, by omega,
        by have := s.pos_le; omega, by have := s.total_le; omega⟩) :
    ∀ s : FeedbackTransient M, ∃ p : ℕ, 0 < p ∧ ∑ s', (P ^ p) s s' < 1 := by
  intro s
  obtain ⟨k, hk⟩ : ∃ k : ℕ, s.pos = k + 1 := ⟨s.pos - 1, by have := s.pos_ge; omega⟩
  induction k generalizing s with
  | zero => exact ⟨1, Nat.one_pos, by simpa using hpos1 s hk⟩
  | succ k ih =>
    have hgt1 : 1 < s.pos := by omega
    let t : FeedbackTransient M :=
      ⟨s.pos - 1, s.total - 1, by omega, by have := s.pos_le; omega,
        by have := s.total_le; omega⟩
    obtain ⟨p, hp_pos, hp_lt⟩ := ih t (by simp [t, hk])
    refine ⟨p + 1, Nat.succ_pos p, ?_⟩
    have hPpow : (P ^ p).IsRowSubstochastic := hP.pow p
    have hdecomp : ∑ s', (P ^ (p + 1)) s s' = ∑ u, P s u * ∑ s', (P ^ p) u s' := by
      rw [pow_succ']
      simp_rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hdecomp]
    have hle : ∀ u : FeedbackTransient M, P s u * ∑ s', (P ^ p) u s' ≤ P s u := fun u ↦
      mul_le_of_le_one_right (hP.nonneg s u) (hPpow.rowSum_le_one u)
    have hlt_t : P s t * ∑ s', (P ^ p) t s' < P s t :=
      mul_lt_of_lt_one_right (hstep s hgt1) hp_lt
    exact (Finset.sum_lt_sum (fun u _ ↦ hle u) ⟨t, Finset.mem_univ t, hlt_t⟩).trans_le
      (hP.rowSum_le_one s)

/-- Universal Seneta contraction for `feedbackTransProbNWith`. -/
theorem perronRoot_feedbackTransProbNWith_lt_one {M : ℕ} {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0) :
    Matrix.perronRoot (feedbackTransProbNWith M lam mu q alpha x) < 1 := by
  have hP := isRowSubstochastic_feedbackTransProbNWith hlam hmu hq0.le hq1 hα hjoin
  have hden_pos : 0 < lam + mu + alpha := by linarith
  refine Matrix.perronRoot_lt_one_of_forall_exists_pow_rowSum_lt_one hP
    (exists_pow_rowSum_lt_one_of_step_down hP (fun s hs ↦ ?_) (fun s hs ↦ ?_))
  · rw [feedbackTransProbNWith_rowSum_of_joinZero hjoin hden_pos.ne' s, hs]
    simp only [↓reduceIte, sub_lt_self_iff]
    exact div_pos (by positivity) hden_pos
  · rw [feedbackTransProbNWith_def]
    have hp1 : 0 ≤ feedbackJoinProb x (s.total + 1 : ℤ) := feedbackJoinProb_nonneg x _
    have hp2 : 0 ≤ 1 - feedbackJoinProb x (s.total + 1 : ℤ) :=
      sub_nonneg.mpr (feedbackJoinProb_le_one x _)
    have hq' : 0 ≤ 1 - q := sub_nonneg.mpr hq1
    have hne1 : s.pos ≠ 1 := by omega
    have harr_nn : 0 ≤ (if s.pos - 1 = s.pos ∧ s.total - 1 = s.total + 1 then
        lam * feedbackJoinProb x (s.total + 1 : ℤ) / (lam + mu + alpha) else 0) +
        (if s.pos - 1 = s.pos ∧ s.total - 1 = s.total then
          lam * (1 - feedbackJoinProb x (s.total + 1 : ℤ)) / (lam + mu + alpha) else 0) := by
      split_ifs <;> positivity
    have hsvc_eq : (if s.pos = 1 then
        if s.pos - 1 = s.total ∧ s.total - 1 = s.total then mu * (1 - q) / (lam + mu + alpha) else 0
      else
        (if s.pos - 1 = s.pos - 1 ∧ s.total - 1 = s.total - 1 then
          mu * q / (lam + mu + alpha) else 0) +
        (if s.pos - 1 = s.pos - 1 ∧ s.total - 1 = s.total then
          mu * (1 - q) / (lam + mu + alpha) else 0)) =
        mu * q / (lam + mu + alpha) +
          (if s.pos - 1 = s.pos - 1 ∧ s.total - 1 = s.total then
            mu * (1 - q) / (lam + mu + alpha) else 0) := by
      simp only [hne1, ↓reduceIte, and_self]
    have hsvc2_nn : 0 ≤ (if s.pos - 1 = s.pos - 1 ∧ s.total - 1 = s.total then
        mu * (1 - q) / (lam + mu + alpha) else 0) := by
      split_ifs <;> positivity
    dsimp only
    rw [hsvc_eq]
    linarith [div_pos (mul_pos hmu hq0) hden_pos]

/-- Universal Seneta contraction for `feedbackTransProbRWith`. -/
theorem perronRoot_feedbackTransProbRWith_lt_one {M : ℕ} {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0) :
    Matrix.perronRoot (feedbackTransProbRWith M lam mu q alpha x) < 1 := by
  have hP := isRowSubstochastic_feedbackTransProbRWith hlam hmu hq0.le hq1 hα hjoin
  have hden_pos : 0 < lam + mu + alpha := by linarith
  refine Matrix.perronRoot_lt_one_of_forall_exists_pow_rowSum_lt_one hP
    (exists_pow_rowSum_lt_one_of_step_down hP (fun s hs ↦ ?_) (fun s hs ↦ ?_))
  · rw [feedbackTransProbRWith_rowSum_of_joinZero hjoin hden_pos.ne' s, hs]
    simp only [↓reduceIte, sub_lt_self_iff]
    exact div_pos (by positivity) hden_pos
  · rw [feedbackTransProbRWith_def]
    have hp1 : 0 ≤ feedbackJoinProb x (s.total + 1 : ℤ) := feedbackJoinProb_nonneg x _
    have hp2 : 0 ≤ 1 - feedbackJoinProb x (s.total + 1 : ℤ) :=
      sub_nonneg.mpr (feedbackJoinProb_le_one x _)
    have hr0 : 0 ≤ feedbackJoinProb x (s.total : ℤ) := feedbackJoinProb_nonneg x _
    have hr1 : 0 ≤ 1 - feedbackJoinProb x (s.total : ℤ) :=
      sub_nonneg.mpr (feedbackJoinProb_le_one x _)
    have hq' : 0 ≤ 1 - q := sub_nonneg.mpr hq1
    have hne1 : s.pos ≠ 1 := by omega
    have harr_nn : 0 ≤ (if s.pos - 1 = s.pos ∧ s.total - 1 = s.total + 1 then
        lam * feedbackJoinProb x (s.total + 1 : ℤ) / (lam + mu + alpha) else 0) +
        (if s.pos - 1 = s.pos ∧ s.total - 1 = s.total then
          lam * (1 - feedbackJoinProb x (s.total + 1 : ℤ)) / (lam + mu + alpha) else 0) := by
      split_ifs <;> positivity
    have hsvc_eq : (if s.pos = 1 then
        if s.pos - 1 = s.total ∧ s.total - 1 = s.total then mu * (1 - q) / (lam + mu + alpha) else 0
      else
        (if s.pos - 1 = s.pos - 1 ∧ s.total - 1 = s.total - 1 then
          mu * (q + (1 - q) * (1 - feedbackJoinProb x (s.total : ℤ))) / (lam + mu + alpha) else 0) +
        (if s.pos - 1 = s.pos - 1 ∧ s.total - 1 = s.total then
          mu * (1 - q) * feedbackJoinProb x (s.total : ℤ) / (lam + mu + alpha) else 0)) =
        mu * (q + (1 - q) * (1 - feedbackJoinProb x (s.total : ℤ))) / (lam + mu + alpha) +
          (if s.pos - 1 = s.pos - 1 ∧ s.total - 1 = s.total then
            mu * (1 - q) * feedbackJoinProb x (s.total : ℤ) / (lam + mu + alpha) else 0) := by
      simp only [hne1, ↓reduceIte, and_self]
    have hsvc2_nn : 0 ≤ (if s.pos - 1 = s.pos - 1 ∧ s.total - 1 = s.total then
        mu * (1 - q) * feedbackJoinProb x (s.total : ℤ) / (lam + mu + alpha) else 0) := by
      split_ifs <;> positivity
    have hnum_pos : 0 < mu * (q + (1 - q) * (1 - feedbackJoinProb x (s.total : ℤ))) :=
      mul_pos hmu (add_pos_of_pos_of_nonneg hq0 (mul_nonneg hq' hr1))
    dsimp only
    rw [hsvc_eq]
    linarith [div_pos hnum_pos hden_pos]

/-- Spectral radius of $P_\alpha^{(x)}$ is strictly less than $1$ (Section 3, line 241). -/
theorem perronRoot_feedbackTransProbN_lt_one {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha) (hx : 0 ≤ x) :
    Matrix.perronRoot (feedbackTransProbN lam mu q alpha x) < 1 := by
  rw [← feedbackTransProbNWith_cutoff]
  exact perronRoot_feedbackTransProbNWith_lt_one hlam hmu hq0 hq1 hα
    (feedbackJoinProb_add_one_eq_zero_of_le hx le_rfl)

/-- Spectral radius of $\widehat{P}_\alpha^{(\lfloor x \rfloor + 1, x)}$ is strictly less than $1$
(Section 4, line 453). -/
theorem perronRoot_feedbackTransProbR_lt_one {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha) (hx : 0 ≤ x) :
    Matrix.perronRoot (feedbackTransProbR lam mu q alpha x) < 1 := by
  rw [← feedbackTransProbRWith_cutoff]
  exact perronRoot_feedbackTransProbRWith_lt_one hlam hmu hq0 hq1 hα
    (feedbackJoinProb_add_one_eq_zero_of_le hx le_rfl)

/-- Nonsingularity of $I - P_\alpha^{(x)}$ (`IsUnit`). -/
theorem isUnit_one_sub_feedbackTransProbN {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha) (hx : 0 ≤ x) :
    IsUnit ((1 : Matrix _ _ ℝ) - feedbackTransProbN lam mu q alpha x) :=
  Matrix.isUnit_one_sub_of_perronRoot_lt_one
    (perronRoot_feedbackTransProbN_lt_one hlam hmu hq0 hq1 hα hx)

/-- Nonsingularity of $I - \widehat{P}_\alpha^{(\lfloor x \rfloor + 1, x)}$ (`IsUnit`). -/
theorem isUnit_one_sub_feedbackTransProbR {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha) (hx : 0 ≤ x) :
    IsUnit ((1 : Matrix _ _ ℝ) - feedbackTransProbR lam mu q alpha x) :=
  Matrix.isUnit_one_sub_of_perronRoot_lt_one
    (perronRoot_feedbackTransProbR_lt_one hlam hmu hq0 hq1 hα hx)

theorem isUnit_one_sub_feedbackTransProbNWith {M : ℕ} {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0) :
    IsUnit ((1 : Matrix _ _ ℝ) - feedbackTransProbNWith M lam mu q alpha x) :=
  Matrix.isUnit_one_sub_of_perronRoot_lt_one
    (perronRoot_feedbackTransProbNWith_lt_one hlam hmu hq0 hq1 hα hjoin)

theorem isUnit_one_sub_feedbackTransProbRWith {M : ℕ} {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0) :
    IsUnit ((1 : Matrix _ _ ℝ) - feedbackTransProbRWith M lam mu q alpha x) :=
  Matrix.isUnit_one_sub_of_perronRoot_lt_one
    (perronRoot_feedbackTransProbRWith_lt_one hlam hmu hq0 hq1 hα hjoin)

theorem inv_one_sub_feedbackTransProbNWith_nonneg {M : ℕ} {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0) (s s' : FeedbackTransient M) :
    0 ≤ ((1 : Matrix (FeedbackTransient M) (FeedbackTransient M) ℝ) -
      feedbackTransProbNWith M lam mu q alpha x)⁻¹ s s' :=
  Matrix.inv_one_sub_nonneg_of_perronRoot_lt_one
    (feedbackTransProbNWith_nonneg hlam hmu.le hq0.le hq1 hα)
    (perronRoot_feedbackTransProbNWith_lt_one hlam hmu hq0 hq1 hα hjoin) s s'

theorem inv_one_sub_feedbackTransProbRWith_nonneg {M : ℕ} {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0) (s s' : FeedbackTransient M) :
    0 ≤ ((1 : Matrix (FeedbackTransient M) (FeedbackTransient M) ℝ) -
      feedbackTransProbRWith M lam mu q alpha x)⁻¹ s s' :=
  Matrix.inv_one_sub_nonneg_of_perronRoot_lt_one
    (feedbackTransProbRWith_nonneg hlam hmu.le hq0.le hq1 hα)
    (perronRoot_feedbackTransProbRWith_lt_one hlam hmu hq0 hq1 hα hjoin) s s'

theorem inv_one_sub_feedbackTransProbN_nonneg {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha) (hx : 0 ≤ x)
    (s s' : FeedbackTransient (feedbackCutoff x)) :
    0 ≤ ((1 : Matrix (FeedbackTransient (feedbackCutoff x))
      (FeedbackTransient (feedbackCutoff x)) ℝ) -
      feedbackTransProbN lam mu q alpha x)⁻¹ s s' := by
  rw [← feedbackTransProbNWith_cutoff]
  exact inv_one_sub_feedbackTransProbNWith_nonneg hlam hmu hq0 hq1 hα
    (feedbackJoinProb_add_one_eq_zero_of_le hx le_rfl) s s'

theorem inv_one_sub_feedbackTransProbR_nonneg {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha) (hx : 0 ≤ x)
    (s s' : FeedbackTransient (feedbackCutoff x)) :
    0 ≤ ((1 : Matrix (FeedbackTransient (feedbackCutoff x))
      (FeedbackTransient (feedbackCutoff x)) ℝ) -
      feedbackTransProbR lam mu q alpha x)⁻¹ s s' := by
  rw [← feedbackTransProbRWith_cutoff]
  exact inv_one_sub_feedbackTransProbRWith_nonneg hlam hmu hq0 hq1 hα
    (feedbackJoinProb_add_one_eq_zero_of_le hx le_rfl) s s'

private lemma norm_pow_feedbackTransProbNC_le {lam mu q x : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {α : ℂ} (hα : 0 ≤ α.re) (k : ℕ)
    (s s' : FeedbackTransient (feedbackCutoff x)) :
    ‖(feedbackTransProbNC lam mu q α x ^ k) s s'‖ ≤
      (feedbackTransProbN lam mu q α.re x ^ k) s s' := by
  have hden_pos : 0 < lam + mu + α.re := by linarith
  induction k generalizing s s' with
  | zero => simp only [pow_zero, Matrix.one_apply]; split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul (ih s u)
      (norm_feedbackTransProbNC_le hlam hmu.le hq0 hq1 hden_pos u s')
      (norm_nonneg _) (Matrix.pow_apply_nonneg
        (feedbackTransProbN_nonneg hlam hmu.le hq0 hq1 hα) k s u)

/-- Neumann-series summability of powers of `feedbackTransProbNC` for `0 ≤ α.re`. -/
theorem summable_pow_feedbackTransProbNC {lam mu q x : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hx : 0 ≤ x) {α : ℂ} (hα : 0 ≤ α.re) :
    Summable (fun k : ℕ ↦ feedbackTransProbNC lam mu q α x ^ k) := by
  have hρ := perronRoot_feedbackTransProbN_lt_one hlam hmu hq0 hq1 hα hx
  have hsumR := (Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one hρ).summable
  refine Pi.summable.mpr fun s ↦ Pi.summable.mpr fun s' ↦ ?_
  have hsum_entry : Summable (fun k : ℕ ↦ (feedbackTransProbN lam mu q α.re x ^ k) s s') :=
    (Pi.summable.mp (Pi.summable.mp hsumR s) s')
  exact Summable.of_norm_bounded hsum_entry fun k ↦
    norm_pow_feedbackTransProbNC_le hlam hmu hq0.le hq1 hα k s s'

/-- Convergence of powers of `feedbackTransProbNC` to `0` and resolvent invertibility of
$I - P_\alpha^{(x)}$ for all complex $\alpha$ with $\mathrm{Re}(\alpha) \ge 0$. -/
theorem hasSum_pow_inv_one_sub_feedbackTransProbNC {lam mu q x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hx : 0 ≤ x)
    {α : ℂ} (hα : 0 ≤ α.re) :
    IsUnit ((1 : Matrix _ _ ℂ) - feedbackTransProbNC lam mu q α x) ∧
      HasSum (fun k : ℕ ↦ feedbackTransProbNC lam mu q α x ^ k)
        ((1 : Matrix _ _ ℂ) - feedbackTransProbNC lam mu q α x)⁻¹ := by
  let PC := feedbackTransProbNC lam mu q α x
  have hsum := summable_pow_feedbackTransProbNC hlam hmu hq0 hq1 hx hα
  have hρ := perronRoot_feedbackTransProbN_lt_one hlam hmu hq0 hq1 hα hx
  have hR_tend := Matrix.tendsto_pow_atTop_zero_of_perronRoot_lt_one hρ
  have hC_tend : Tendsto (fun k : ℕ ↦ PC ^ k) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun s ↦ tendsto_pi_nhds.mpr fun s' ↦ ?_
    exact squeeze_zero_norm (a := fun k : ℕ ↦ (feedbackTransProbN lam mu q α.re x ^ k) s s')
      (fun k ↦ norm_pow_feedbackTransProbNC_le hlam hmu hq0.le hq1 hα k s s')
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hR_tend s) s')
  have hpart : ∀ N : ℕ,
      ((1 : Matrix _ _ ℂ) - PC) * ∑ k ∈ Finset.range N, PC ^ k = 1 - PC ^ N ∧
      (∑ k ∈ Finset.range N, PC ^ k) * ((1 : Matrix _ _ ℂ) - PC) = 1 - PC ^ N := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      constructor
      · rw [Finset.sum_range_succ, Matrix.mul_add, ih.1, sub_mul, Matrix.one_mul, ← pow_succ']
        abel
      · rw [Finset.sum_range_succ, Matrix.add_mul, ih.2, mul_sub, Matrix.mul_one, ← pow_succ]
        abel
  have hrhs : Tendsto (fun N : ℕ ↦ (1 : Matrix _ _ ℂ) - PC ^ N) atTop (𝓝 1) := by
    simpa [sub_zero] using tendsto_const_nhds.sub hC_tend
  have hl : ((1 : Matrix _ _ ℂ) - PC) * ∑' k : ℕ, PC ^ k = 1 :=
    tendsto_nhds_unique
      ((((continuous_const.matrix_mul continuous_id).tendsto _).comp
        hsum.hasSum.tendsto_sum_nat).congr fun N ↦ (hpart N).1)
      hrhs
  have hr : (∑' k : ℕ, PC ^ k) * ((1 : Matrix _ _ ℂ) - PC) = 1 :=
    tendsto_nhds_unique
      ((((continuous_id.matrix_mul continuous_const).tendsto _).comp
        hsum.hasSum.tendsto_sum_nat).congr fun N ↦ (hpart N).2)
      hrhs
  refine ⟨⟨⟨1 - PC, ∑' k : ℕ, PC ^ k, hl, hr⟩, rfl⟩, ?_⟩
  rw [Matrix.inv_eq_right_inv hl]
  exact hsum.hasSum

theorem isUnit_one_sub_feedbackTransProbNC {lam mu q x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hx : 0 ≤ x)
    {α : ℂ} (hα : 0 ≤ α.re) :
    IsUnit ((1 : Matrix _ _ ℂ) - feedbackTransProbNC lam mu q α x) :=
  (hasSum_pow_inv_one_sub_feedbackTransProbNC hlam hmu hq0 hq1 hx hα).1

end SubstochasticAndPerron

/-! ### 2. Irreducibility Characterization and Integer-Threshold Counterexamples -/

section IrreducibilityBoundary

/-- For an integer threshold $x = m \ge 1$, $P_\alpha^{(m)}$ is **not** irreducible: level $m + 1$
has zero transition probability from levels $\le m$ since $A_1^{(m)} = 0$ (Section 3, line 241). -/
theorem not_isIrreducible_feedbackTransProbN_of_natCast {lam mu q alpha : ℝ} {m : ℕ} (hm : 1 ≤ m) :
    ¬ (feedbackTransProbN lam mu q alpha (m : ℝ)).IsIrreducible := by
  intro hirr
  let N := feedbackCutoff (m : ℝ)
  have hN : N = m + 1 := feedbackCutoff_natCast m
  let s0 : FeedbackTransient N := ⟨1, 1, le_rfl, le_rfl, by rw [hN]; omega⟩
  let sTop : FeedbackTransient N := ⟨1, m + 1, le_rfl, by omega, by rw [hN]⟩
  have hstep : ∀ s s' : FeedbackTransient N, s.total ≤ m → m + 1 ≤ s'.total →
      feedbackTransProbN lam mu q alpha (m : ℝ) s s' = 0 := by
    intro s s' hsm hsp
    rw [feedbackTransProbN_def]
    have h1 : ¬ (s'.pos = s.pos ∧ s'.total = s.total + 1) ∨ s.total = m := by omega
    have h2 : ¬ (s'.pos = s.pos ∧ s'.total = s.total) := by omega
    have h3 : ¬ (s'.pos = s.total ∧ s'.total = s.total) := by omega
    have h4 : ¬ (s'.pos = s.pos - 1 ∧ s'.total = s.total - 1) := by omega
    have h5 : ¬ (s'.pos = s.pos - 1 ∧ s'.total = s.total) := by omega
    simp only [h2, h3, h4, h5, ↓reduceIte, add_zero, ite_self]
    rcases h1 with ha1 | htm
    · simp [ha1]
    · simp [htm, feedbackJoinProb_natCast_eq]
  have hpow : ∀ k : ℕ, ∀ s s' : FeedbackTransient N, s.total ≤ m → m + 1 ≤ s'.total →
      (feedbackTransProbN lam mu q alpha (m : ℝ) ^ k) s s' = 0 := by
    intro k
    induction k with
    | zero => intro s s' _ _; have hne : s ≠ s' := fun h ↦ by subst h; omega
              simp [hne]
    | succ k ih =>
      intro s s' hsm hsp
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      by_cases hu : u.total ≤ m
      · rw [hstep u s' hu hsp, mul_zero]
      · rw [ih s u hsm (by omega), zero_mul]
  obtain ⟨k, _, hk⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hirr.nonneg).mp hirr s0 sTop
  rw [hpow k s0 sTop hm le_rfl] at hk
  exact lt_irrefl 0 hk

/-- For an integer threshold $x = m \ge 1$, $\widehat{P}_\alpha^{(m + 1, m)}$ is **not**
irreducible and $(I - \widehat{P}_\alpha^{(m + 1, m)})^{-1}$ vanishes on $(1, 1) \to (1, m + 1)$
(counterexample to Section 4, line 453). -/
theorem inv_one_sub_feedbackTransProbR_eq_zero_of_natCast {lam mu q alpha : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    {m : ℕ} (hm : 1 ≤ m) :
    let N := feedbackCutoff (m : ℝ)
    let s0 : FeedbackTransient N := ⟨1, 1, le_rfl, le_rfl, feedbackCutoff_pos (m : ℝ)⟩
    let sTop : FeedbackTransient N :=
      ⟨1, m + 1, le_rfl, by omega, by simp [N, feedbackCutoff_natCast]⟩
    ¬ (feedbackTransProbR lam mu q alpha (m : ℝ)).IsIrreducible ∧
      ((1 : Matrix (FeedbackTransient (feedbackCutoff (m : ℝ)))
          (FeedbackTransient (feedbackCutoff (m : ℝ))) ℝ) -
        feedbackTransProbR lam mu q alpha (m : ℝ))⁻¹ s0 sTop = 0 := by
  intro N s0 sTop
  let P := feedbackTransProbR lam mu q alpha (m : ℝ)
  have hstep : ∀ s s' : FeedbackTransient N, s.total ≤ m → m + 1 ≤ s'.total → P s s' = 0 := by
    intro s s' hsm hsp
    simp only [P]
    rw [feedbackTransProbR_def]
    have h1 : ¬ (s'.pos = s.pos ∧ s'.total = s.total + 1) ∨ s.total = m := by omega
    have h2 : ¬ (s'.pos = s.pos ∧ s'.total = s.total) := by omega
    have h3 : ¬ (s'.pos = s.total ∧ s'.total = s.total) := by omega
    have h4 : ¬ (s'.pos = s.pos - 1 ∧ s'.total = s.total - 1) := by omega
    have h5 : ¬ (s'.pos = s.pos - 1 ∧ s'.total = s.total) := by omega
    simp only [h2, h3, h4, h5, ↓reduceIte, add_zero, ite_self]
    rcases h1 with ha1 | htm
    · simp [ha1]
    · simp [htm, feedbackJoinProb_natCast_eq]
  have hpow : ∀ k : ℕ, ∀ s s' : FeedbackTransient N, s.total ≤ m → m + 1 ≤ s'.total →
      (P ^ k) s s' = 0 := by
    intro k
    induction k with
    | zero => intro s s' _ _; have hne : s ≠ s' := fun h ↦ by subst h; omega
              simp [hne]
    | succ k ih =>
      intro s s' hsm hsp
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      by_cases hu : u.total ≤ m
      · rw [hstep u s' hu hsp, mul_zero]
      · rw [ih s u hsm (by omega), zero_mul]
  refine ⟨fun hirr ↦ ?_, ?_⟩
  · obtain ⟨k, _, hk⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hirr.nonneg).mp hirr s0 sTop
    rw [hpow k s0 sTop hm le_rfl] at hk
    exact lt_irrefl 0 hk
  · have hsum := Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one
      (perronRoot_feedbackTransProbR_lt_one hlam hmu hq0 hq1 hα (Nat.cast_nonneg m))
    have hEntry := Pi.hasSum.mp (Pi.hasSum.mp hsum s0) sTop
    have hsum0 : HasSum (fun k : ℕ ↦ (P ^ k) s0 sTop) 0 := by
      have hz : (fun k : ℕ ↦ (P ^ k) s0 sTop) = fun _ ↦ 0 :=
        funext fun k ↦ hpow k s0 sTop hm le_rfl
      rw [hz]
      exact hasSum_zero
    exact hEntry.unique hsum0

private lemma feedbackTransProbN_pos_of_step {lam mu q alpha x : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q < 1) (hα : 0 ≤ alpha)
    (hx : 0 ≤ x) (hfrac : x ≠ (⌊x⌋₊ : ℝ)) :
    (∀ (s : FeedbackTransient (feedbackCutoff x)) (hlt : s.total < feedbackCutoff x),
      0 < feedbackTransProbN lam mu q alpha x s
        ⟨s.pos, s.total + 1, s.pos_ge, s.pos_le.trans (Nat.le_succ _), hlt⟩) ∧
    (∀ (s : FeedbackTransient (feedbackCutoff x)) (hs : 1 < s.pos),
      0 < feedbackTransProbN lam mu q alpha x s
        ⟨s.pos - 1, s.total - 1, by omega,
          by have := s.pos_le; omega, by have := s.total_le; omega⟩) ∧
    (∀ (s : FeedbackTransient (feedbackCutoff x)), s.pos = 1 →
      0 < feedbackTransProbN lam mu q alpha x s
        ⟨s.total, s.total, s.pos_ge.trans s.pos_le, le_rfl, s.total_le⟩) := by
  have hden : 0 < lam + mu + alpha := by linarith
  have hq' : 0 < 1 - q := sub_pos.mpr hq1
  refine ⟨fun s hlt ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have hp_pos : 0 < feedbackJoinProb x (s.total + 1 : ℤ) := by
      rw [show (s.total : ℤ) + 1 = ((s.total + 1 : ℕ) : ℤ) by push_cast; ring,
        feedbackJoinProb_natCast_of_nonneg hx (s.total + 1)]
      have hcut : s.total < ⌊x⌋₊ + 1 := by simpa [feedbackCutoff_def] using hlt
      by_cases h1 : s.total + 1 ≤ ⌊x⌋₊
      · simp [h1]
      · have heq : s.total + 1 = ⌊x⌋₊ + 1 := by omega
        have hfr : 0 < feedbackFrac x :=
          lt_of_le_of_ne (feedbackFrac_nonneg hx) (fun h ↦ hfrac (by
            rw [feedbackFrac_def] at h; linarith))
        simp [heq, hfr]
    rw [feedbackTransProbN_def]
    have hp1 : 0 ≤ 1 - feedbackJoinProb x (s.total + 1 : ℤ) :=
      sub_nonneg.mpr (feedbackJoinProb_le_one x _)
    have hnn1 : 0 ≤ if s.pos = s.pos ∧ s.total + 1 = s.total then
        lam * (1 - feedbackJoinProb x (s.total + 1 : ℤ)) / (lam + mu + alpha) else 0 := by
      split_ifs <;> positivity
    have hnn2 : 0 ≤ if s.pos = 1 then
        if s.pos = s.total ∧ s.total + 1 = s.total then mu * (1 - q) / (lam + mu + alpha) else 0
      else (if s.pos = s.pos - 1 ∧ s.total + 1 = s.total - 1 then
          mu * q / (lam + mu + alpha) else 0) +
        (if s.pos = s.pos - 1 ∧ s.total + 1 = s.total then
          mu * (1 - q) / (lam + mu + alpha) else 0) := by
      split_ifs <;> positivity
    simp only [and_self, ↓reduceIte]
    linarith [div_pos (mul_pos hlam hp_pos) hden]
  · rw [feedbackTransProbN_def]
    have hne : s.pos ≠ 1 := by omega
    have hp1 : 0 ≤ feedbackJoinProb x (s.total + 1 : ℤ) := feedbackJoinProb_nonneg x _
    have hp2 : 0 ≤ 1 - feedbackJoinProb x (s.total + 1 : ℤ) :=
      sub_nonneg.mpr (feedbackJoinProb_le_one x _)
    have hnn1 : 0 ≤ (if s.pos - 1 = s.pos ∧ s.total - 1 = s.total + 1 then
        lam * feedbackJoinProb x (s.total + 1 : ℤ) / (lam + mu + alpha) else 0) +
        (if s.pos - 1 = s.pos ∧ s.total - 1 = s.total then
          lam * (1 - feedbackJoinProb x (s.total + 1 : ℤ)) / (lam + mu + alpha) else 0) := by
      split_ifs <;> positivity
    have hnn2 : 0 ≤ if s.pos - 1 = s.pos - 1 ∧ s.total - 1 = s.total then
        mu * (1 - q) / (lam + mu + alpha) else 0 := by
      split_ifs <;> positivity
    simp only [hne, ↓reduceIte, and_self]
    linarith [div_pos (mul_pos hmu hq0) hden]
  · rw [feedbackTransProbN_def]
    simp only [hs, ↓reduceIte, and_self]
    have hp1 : 0 ≤ feedbackJoinProb x (s.total + 1 : ℤ) := feedbackJoinProb_nonneg x _
    have hp2 : 0 ≤ 1 - feedbackJoinProb x (s.total + 1 : ℤ) :=
      sub_nonneg.mpr (feedbackJoinProb_le_one x _)
    have hnn1 : 0 ≤ (if s.total = 1 ∧ s.total = s.total + 1 then
        lam * feedbackJoinProb x (s.total + 1 : ℤ) / (lam + mu + alpha) else 0) +
        (if s.total = 1 ∧ True then
          lam * (1 - feedbackJoinProb x (s.total + 1 : ℤ)) / (lam + mu + alpha) else 0) := by
      split_ifs <;> positivity
    linarith [div_pos (mul_pos hmu hq') hden]

private lemma transGen_of_reflTransGen_transGen {α : Type*} {r : α → α → Prop} {a b c : α}
    (h1 : Relation.ReflTransGen r a b) (h2 : Relation.TransGen r b c) :
    Relation.TransGen r a c := by
  induction h1 using Relation.ReflTransGen.head_induction_on with
  | refl => exact h2
  | head h _ ih => exact .head h ih

/-- For every non-integer threshold $x \ge 0$ (`0 < lam, 0 < mu, 0 < q < 1, 0 ≤ alpha`),
$P_\alpha^{(x)}$ is irreducible (`Matrix.IsIrreducible`). -/
theorem isIrreducible_feedbackTransProbN_of_not_int {lam mu q alpha x : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q < 1) (hα : 0 ≤ alpha)
    (hx : 0 ≤ x) (hfrac : x ≠ (⌊x⌋₊ : ℝ)) :
    (feedbackTransProbN lam mu q alpha x).IsIrreducible := by
  let P := feedbackTransProbN lam mu q alpha x
  have hnn : ∀ s s', 0 ≤ P s s' := feedbackTransProbN_nonneg hlam.le hmu.le hq0.le hq1.le hα
  rw [Matrix.isIrreducible_iff_forall_transGen hnn]
  obtain ⟨hup, hdn, hwrap⟩ := feedbackTransProbN_pos_of_step hlam hmu hq0 hq1 hα hx hfrac
  let N := feedbackCutoff x
  let s11 : FeedbackTransient N := ⟨1, 1, le_rfl, le_rfl, feedbackCutoff_pos x⟩
  have to_one_j : ∀ s : FeedbackTransient N,
      Relation.ReflTransGen P.supportDigraph.Adj s
        ⟨1, s.total - (s.pos - 1), le_rfl,
          by have := s.pos_ge; have := s.pos_le; omega,
          by have := s.total_le; omega⟩ := by
    intro s
    obtain ⟨k, hk⟩ : ∃ k : ℕ, s.pos = k + 1 := ⟨s.pos - 1, by have := s.pos_ge; omega⟩
    induction k generalizing s with
    | zero =>
      have hss : s = ⟨1, s.total - (s.pos - 1), le_rfl,
          by have := s.pos_ge; have := s.pos_le; omega, by have := s.total_le; omega⟩ :=
        FeedbackTransient.ext (by omega) (by simp [hk])
      rw [← hss]
    | succ k ih =>
      let t : FeedbackTransient N :=
        ⟨s.pos - 1, s.total - 1, by omega, by have := s.pos_le; omega,
          by have := s.total_le; omega⟩
      have hadj : P.supportDigraph.Adj s t := hdn s (by omega)
      have iht := ih t (by simp [t, hk])
      have heq : (⟨1, t.total - (t.pos - 1), le_rfl,
          by have := t.pos_ge; have := t.pos_le; omega,
          by have := t.total_le; omega⟩ : FeedbackTransient N) =
          ⟨1, s.total - (s.pos - 1), le_rfl,
            by have := s.pos_ge; have := s.pos_le; omega,
            by have := s.total_le; omega⟩ := by
        ext <;> simp [t]; omega
      rw [heq] at iht
      exact iht.head hadj
  have diag_to_one_one : ∀ k : ℕ, ∀ hk1 : 1 ≤ k, ∀ hkN : k ≤ N,
      Relation.TransGen P.supportDigraph.Adj ⟨1, k, le_rfl, hk1, hkN⟩ s11 := by
    intro k
    induction k with
    | zero => intro hk1; omega
    | succ k _ =>
      intro _ hkN
      cases k with
      | zero =>
        have h11 : (⟨1, 1, le_rfl, le_rfl, hkN⟩ : FeedbackTransient N) = s11 := rfl
        rw [h11]; exact .single (hwrap s11 rfl)
      | succ k =>
        let s : FeedbackTransient N := ⟨1, k + 2, le_rfl, by omega, hkN⟩
        let d : FeedbackTransient N := ⟨k + 2, k + 2, by omega, le_rfl, hkN⟩
        have h1 : P.supportDigraph.Adj s d := hwrap s rfl
        have h2 := to_one_j d
        have hd_eq : (⟨1, d.total - (d.pos - 1), le_rfl,
            by have := d.pos_ge; have := d.pos_le; omega,
            by have := d.total_le; omega⟩ : FeedbackTransient N) = s11 := by
          ext <;> simp [d, s11]
        rw [hd_eq] at h2
        exact (Relation.TransGen.head' h1 h2).tail (hwrap s11 rfl)
  have one_one_to : ∀ j : ℕ, ∀ hj1 : 1 ≤ j, ∀ hjN : j ≤ N,
      Relation.ReflTransGen P.supportDigraph.Adj s11 ⟨1, j, le_rfl, hj1, hjN⟩ := by
    intro j hj1 hjN
    induction j with
    | zero => omega
    | succ j ih =>
      cases j with
      | zero => rfl
      | succ j =>
        let prev : FeedbackTransient N := ⟨1, j + 1, le_rfl, by omega, by omega⟩
        exact (ih (by omega) (by omega)).tail (hup prev (by simp [prev]; omega))
  have step_right : ∀ i j : ℕ, ∀ hi1 : 1 ≤ i, ∀ hij : i ≤ j, ∀ hjN : j ≤ N,
      Relation.ReflTransGen P.supportDigraph.Adj
        ⟨i, i, hi1, le_rfl, hij.trans hjN⟩ ⟨i, j, hi1, hij, hjN⟩ := by
    intro i j hi1 hij hjN
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
    induction d generalizing j with
    | zero => subst hd; rfl
    | succ d ih =>
      have hj_gt : i ≤ i + d := by omega
      let prev : FeedbackTransient N := ⟨i, i + d, hi1, hj_gt, by omega⟩
      have hadj : P.supportDigraph.Adj prev ⟨i, j, hi1, hij, hjN⟩ := by
        have hp := hup prev (by simp [prev]; omega)
        have heq : (⟨prev.pos, prev.total + 1, prev.pos_ge,
            prev.pos_le.trans (Nat.le_succ _), by simp [prev]; omega⟩ : FeedbackTransient N) =
            ⟨i, j, hi1, hij, hjN⟩ := by ext <;> simp [prev]; omega
        rwa [heq] at hp
      exact (ih (i + d) hj_gt (by omega) rfl).tail hadj
  intro s s'
  have h1 := to_one_j s
  have hs_ge : 1 ≤ s.total - (s.pos - 1) := by
    have := s.pos_ge; have := s.pos_le; omega
  have h2 := diag_to_one_one (s.total - (s.pos - 1)) hs_ge (by have := s.total_le; omega)
  have h3 := one_one_to s'.pos s'.pos_ge (s'.pos_le.trans s'.total_le)
  have h4 : P.supportDigraph.Adj
      ⟨1, s'.pos, le_rfl, s'.pos_ge, s'.pos_le.trans s'.total_le⟩
      ⟨s'.pos, s'.pos, s'.pos_ge, le_rfl, s'.pos_le.trans s'.total_le⟩ :=
    hwrap ⟨1, s'.pos, le_rfl, s'.pos_ge, s'.pos_le.trans s'.total_le⟩ rfl
  have h5 := step_right s'.pos s'.total s'.pos_ge s'.pos_le s'.total_le
  exact Relation.TransGen.trans_left (transGen_of_reflTransGen_transGen h1 h2)
    ((h3.tail h4).trans h5)

end IrreducibilityBoundary

end Papers.arxiv_2507_11263
