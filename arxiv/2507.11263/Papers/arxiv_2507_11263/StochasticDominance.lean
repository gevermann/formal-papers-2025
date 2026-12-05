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

public import PaperLib.Probability.Coupling.StochasticOrder
public import Papers.arxiv_2507_11263.VisitCounts

/-!
# Stochastic Dominance and Coupling Monotonicity for Visit Counts and Discount Vectors

Coupling stochastic dominance and expected discount-factor monotonicity for Taylor and Wang,
*Strategic Customer Behavior in an M/M/1 Feedback Queue with General Payoffs* (`arXiv:2507.11263`),
Sections 3–4:

  1. **$N$-case coupling and stochastic dominance**
  (`isStochasticallyDominated_feedbackVisitCount_diag`,
   `isStochasticallyDominated_feedbackVisitCount_total`, `feedbackVisitSumN_diag_antitone`,
   `feedbackVisitSumN_total_antitone`, `feedbackGammaEntryN_diag_antitone`,
   `feedbackGammaEntryN_total_antitone`, `feedbackGammaEntryN_anti_threshold`): proves Lemmas
   1–2, Corollaries 1–2, and threshold antitonicity (line 333).
2. **$R$-case joint monotonicity** (`feedbackGammaRWith_anti_of_rel_of_le`,
   `feedbackGammaEntryR_diag_antitone`, `feedbackGammaEntryR_anti_Icc`): proves monotonicity of
   $\widehat{\bm{\gamma}}_lpha^{(M, x)}$ along queue position, queue length, and threshold.

## Main declarations

- `Papers.arxiv_2507_11263.isStochasticallyDominated_feedbackVisitCount_diag`,
  `Papers.arxiv_2507_11263.isStochasticallyDominated_feedbackVisitCount_total`.
- `Papers.arxiv_2507_11263.feedbackVisitSumN_diag_antitone`,
  `Papers.arxiv_2507_11263.feedbackVisitSumN_total_antitone`,
  `Papers.arxiv_2507_11263.feedbackGammaEntryN_diag_antitone`,
  `Papers.arxiv_2507_11263.feedbackGammaEntryN_total_antitone`,
  `Papers.arxiv_2507_11263.feedbackGammaEntryN_anti_threshold`.
- `Papers.arxiv_2507_11263.feedbackGammaRWith_anti_of_rel_of_le`,
  `Papers.arxiv_2507_11263.feedbackGammaEntryR_diag_antitone`,
  `Papers.arxiv_2507_11263.feedbackGammaEntryR_anti_Icc`.

## Source correspondence

- Section 3: `\label{lemma:1}`, and threshold monotonicity (line 333).
- Section 4: monotonicity of $\widehat{\gamma}_lpha^{(M, x)}$ along
  queue position, queue length, and threshold.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix Topology

namespace Papers.arxiv_2507_11263

/-! ### 2. Coupling Monotonicity, Lemmas 1–2, Corollaries 1–2, and $R$-Case Dominance -/

section MonotonicityAndCoupling

/-- Coupled arrival inequality when `s₁.pos = s₂.pos` and `s₁.total ≤ s₂.total`:
if `f₁, f₂` satisfy `FeedbackPreorder` antitonicity and `x₁ ≤ x₂`, then the arrival step in `s₂`
under `x₂` is bounded above by the arrival step in `s₁` under `x₁`. -/
private lemma arrival_coupled_eq_pos_le {M : ℕ} {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂)
    (hjoin1 : feedbackJoinProb x₁ (M + 1 : ℤ) = 0)
    (hjoin2 : feedbackJoinProb x₂ (M + 1 : ℤ) = 0)
    {f₁ f₂ : FeedbackTransient M → ℝ}
    (hanti : ∀ a b : FeedbackTransient M, FeedbackPreorder a b → f₂ b ≤ f₁ a)
    (hself : ∀ (a : FeedbackTransient M) (hlt : a.total < M),
      f₂ ⟨a.pos, a.total + 1, a.pos_ge, a.pos_le.trans (Nat.le_succ _), hlt⟩ ≤ f₂ a)
    {s₁ s₂ : FeedbackTransient M} (hpos : s₁.pos = s₂.pos) (htot : s₁.total ≤ s₂.total) :
    feedbackJoinProb x₂ (s₂.total + 1 : ℤ) *
        (if h : s₂.total < M then
          f₂ ⟨s₂.pos, s₂.total + 1, s₂.pos_ge, s₂.pos_le.trans (Nat.le_succ _), h⟩ else 0) +
      (1 - feedbackJoinProb x₂ (s₂.total + 1 : ℤ)) * f₂ s₂ ≤
    feedbackJoinProb x₁ (s₁.total + 1 : ℤ) *
        (if h : s₁.total < M then
          f₁ ⟨s₁.pos, s₁.total + 1, s₁.pos_ge, s₁.pos_le.trans (Nat.le_succ _), h⟩ else 0) +
      (1 - feedbackJoinProb x₁ (s₁.total + 1 : ℤ)) * f₁ s₁ := by
  have hrel : FeedbackPreorder s₁ s₂ := ⟨hpos.le, by omega⟩
  let p₁ := feedbackJoinProb x₁ (s₁.total + 1 : ℤ)
  let p₂ := feedbackJoinProb x₂ (s₂.total + 1 : ℤ)
  have hp1_0 : 0 ≤ p₁ := feedbackJoinProb_nonneg x₁ _
  have hp1_1 : p₁ ≤ 1 := feedbackJoinProb_le_one x₁ _
  have hp2_0 : 0 ≤ p₂ := feedbackJoinProb_nonneg x₂ _
  have hp2_1 : p₂ ≤ 1 := feedbackJoinProb_le_one x₂ _
  by_cases hlt2 : s₂.total < M
  · have hlt1 : s₁.total < M := htot.trans_lt hlt2
    rw [dite_eq_left_of_eq_true (eq_true hlt2), dite_eq_left_of_eq_true (eq_true hlt1)]
    let s₁' : FeedbackTransient M :=
      ⟨s₁.pos, s₁.total + 1, s₁.pos_ge, s₁.pos_le.trans (Nat.le_succ _), hlt1⟩
    let s₂' : FeedbackTransient M :=
      ⟨s₂.pos, s₂.total + 1, s₂.pos_ge, s₂.pos_le.trans (Nat.le_succ _), hlt2⟩
    have hrel' : FeedbackPreorder s₁' s₂' := ⟨hpos.le, by dsimp [s₁', s₂']; omega⟩
    rcases htot.eq_or_lt with htot_eq | htot_lt
    · have hs_eq : s₁ = s₂ := FeedbackTransient.ext hpos htot_eq
      subst hs_eq
      have hp_le : p₁ ≤ p₂ := feedbackJoinProb_monotone_threshold hx _
      have h1 : f₂ s₂' ≤ f₁ s₁' := hanti s₁' s₂' hrel'
      have h2 : f₂ s₁ ≤ f₁ s₁ := hanti s₁ s₁ (feedbackPreorder_refl s₁)
      have h3 : f₂ s₂' ≤ f₂ s₁ := hself s₁ hlt1
      change p₂ * f₂ s₂' + (1 - p₂) * f₂ s₁ ≤ p₁ * f₁ s₁' + (1 - p₁) * f₁ s₁
      have hstep : p₂ * f₂ s₂' + (1 - p₂) * f₂ s₁ ≤ p₁ * f₂ s₂' + (1 - p₁) * f₂ s₁ := by
        nlinarith [sub_nonneg.mpr hp_le, sub_nonneg.mpr h3]
      refine hstep.trans ?_
      nlinarith [hp1_0, sub_nonneg.mpr hp1_1]
    · have hrel_cross : FeedbackPreorder s₁' s₂ := ⟨hpos.le, by dsimp [s₁']; omega⟩
      have h_cross : f₂ s₂ ≤ f₁ s₁' := hanti s₁' s₂ hrel_cross
      have h_s2' : f₂ s₂' ≤ f₂ s₂ := hself s₂ hlt2
      have h_s1 : f₂ s₂ ≤ f₁ s₁ := hanti s₁ s₂ hrel
      change p₂ * f₂ s₂' + (1 - p₂) * f₂ s₂ ≤ p₁ * f₁ s₁' + (1 - p₁) * f₁ s₁
      have hlhs : p₂ * f₂ s₂' + (1 - p₂) * f₂ s₂ ≤ f₂ s₂ := by
        nlinarith [hp2_0, sub_nonneg.mpr hp2_1, sub_nonneg.mpr h_s2']
      have hrhs : f₂ s₂ ≤ p₁ * f₁ s₁' + (1 - p₁) * f₁ s₁ := by
        nlinarith [hp1_0, sub_nonneg.mpr hp1_1]
      exact hlhs.trans hrhs
  · have htot2 : s₂.total = M := le_antisymm s₂.total_le (not_lt.mp hlt2)
    have hp2_zero : p₂ = 0 := by simpa [p₂, htot2] using hjoin2
    change p₂ * _ + (1 - p₂) * f₂ s₂ ≤ p₁ * _ + (1 - p₁) * f₁ s₁
    rw [hp2_zero, zero_mul, zero_add, sub_zero, one_mul]
    by_cases hlt1 : s₁.total < M
    · rw [dite_eq_left_of_eq_true (eq_true hlt1)]
      let s₁' : FeedbackTransient M :=
        ⟨s₁.pos, s₁.total + 1, s₁.pos_ge, s₁.pos_le.trans (Nat.le_succ _), hlt1⟩
      have hrel_cross : FeedbackPreorder s₁' s₂ := ⟨hpos.le, by dsimp [s₁']; omega⟩
      have h_cross : f₂ s₂ ≤ f₁ s₁' := hanti s₁' s₂ hrel_cross
      have h_s1 : f₂ s₂ ≤ f₁ s₁ := hanti s₁ s₂ hrel
      nlinarith [hp1_0, sub_nonneg.mpr hp1_1]
    · have htot1 : s₁.total = M := le_antisymm s₁.total_le (not_lt.mp hlt1)
      have hp1_zero : p₁ = 0 := by simpa [p₁, htot1] using hjoin1
      rw [hp1_zero, zero_mul, zero_add, sub_zero, one_mul]
      exact hanti s₁ s₂ hrel

private lemma freeze_step_NWith_le {M : ℕ} {lam mu q alpha x₂ : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hjoin2 : feedbackJoinProb x₂ (M + 1 : ℤ) = 0) {f₁ f₂ : FeedbackTransient M → ℝ}
    (hf1_nn : ∀ a, 0 ≤ f₁ a) (hanti : ∀ a b, FeedbackPreorder a b → f₂ b ≤ f₁ a)
    {s₁ s₂ : FeedbackTransient M} (hrel : FeedbackPreorder s₁ s₂) (hlt_pos : s₁.pos < s₂.pos) :
    (∑ s' : FeedbackTransient M, feedbackTransProbNWith M lam mu q alpha x₂ s₂ s' * f₂ s') ≤
      f₁ s₁ := by
  have hden_pos : 0 < lam + mu + alpha := by linarith
  have hne1 : s₂.pos ≠ 1 := by have := s₁.pos_ge; omega
  rw [sum_feedbackTransProbNWith_mul lam mu q alpha x₂ hjoin2 f₂ s₂]
  simp only [eq_false hne1, ↓reduceDIte]
  let p₂ := feedbackJoinProb x₂ (s₂.total + 1 : ℤ)
  have hp2_0 : 0 ≤ p₂ := feedbackJoinProb_nonneg x₂ _
  have hp2_1 : p₂ ≤ 1 := feedbackJoinProb_le_one x₂ _
  have hq' : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have harr_le : p₂ * (if h : s₂.total < M then
        f₂ ⟨s₂.pos, s₂.total + 1, s₂.pos_ge, s₂.pos_le.trans (Nat.le_succ _), h⟩ else 0) +
      (1 - p₂) * f₂ s₂ ≤ f₁ s₁ := by
    by_cases hlt2 : s₂.total < M
    · rw [dite_eq_left_of_eq_true (eq_true hlt2)]
      have hrel_up : FeedbackPreorder s₁
          ⟨s₂.pos, s₂.total + 1, s₂.pos_ge, s₂.pos_le.trans (Nat.le_succ _), hlt2⟩ :=
        ⟨hrel.1, by have := s₂.pos_le; have := hrel.2; dsimp; omega⟩
      nlinarith [hanti _ _ hrel_up, hanti s₁ s₂ hrel, hp2_0, sub_nonneg.mpr hp2_1]
    · have htot2 : s₂.total = M := le_antisymm s₂.total_le (not_lt.mp hlt2)
      have hp2_z : p₂ = 0 := by simpa [p₂, htot2] using hjoin2
      rw [hp2_z, zero_mul, zero_add, sub_zero, one_mul]; exact hanti s₁ s₂ hrel
  have hrel_dn1 : FeedbackPreorder s₁
      ⟨s₂.pos - 1, s₂.total - 1, by omega, by have := s₂.pos_le; omega,
        by have := s₂.total_le; omega⟩ :=
    ⟨by dsimp; omega, by have := s₂.pos_le; have := hrel.2; dsimp; omega⟩
  have hrel_dn2 : FeedbackPreorder s₁
      ⟨s₂.pos - 1, s₂.total, by omega, by have := s₂.pos_le; omega, s₂.total_le⟩ :=
    ⟨by dsimp; omega, by have := s₂.pos_le; have := hrel.2; dsimp; omega⟩
  have hsvc_le : mu * q * f₂ ⟨s₂.pos - 1, s₂.total - 1, by omega,
        by have := s₂.pos_le; omega, by have := s₂.total_le; omega⟩ +
      mu * (1 - q) * f₂ ⟨s₂.pos - 1, s₂.total, by omega, by have := s₂.pos_le; omega,
        s₂.total_le⟩ ≤ mu * f₁ s₁ := by
    nlinarith [hanti _ _ hrel_dn1, hanti _ _ hrel_dn2, mul_nonneg hmu.le hq0, mul_nonneg hmu.le hq']
  rw [div_le_iff₀ hden_pos]
  nlinarith [mul_le_mul_of_nonneg_left harr_le hlam, mul_nonneg hα (hf1_nn s₁)]

private lemma freeze_step_RWith_le {M : ℕ} {lam mu q alpha x₂ : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hjoin2 : feedbackJoinProb x₂ (M + 1 : ℤ) = 0) {f₁ f₂ : FeedbackTransient M → ℝ}
    (hf1_nn : ∀ a, 0 ≤ f₁ a) (hanti : ∀ a b, FeedbackPreorder a b → f₂ b ≤ f₁ a)
    {s₁ s₂ : FeedbackTransient M} (hrel : FeedbackPreorder s₁ s₂) (hlt_pos : s₁.pos < s₂.pos) :
    (∑ s' : FeedbackTransient M, feedbackTransProbRWith M lam mu q alpha x₂ s₂ s' * f₂ s') ≤
      f₁ s₁ := by
  have hden_pos : 0 < lam + mu + alpha := by linarith
  have hne1 : s₂.pos ≠ 1 := by have := s₁.pos_ge; omega
  rw [sum_feedbackTransProbRWith_mul lam mu q alpha x₂ hjoin2 f₂ s₂]
  simp only [eq_false hne1, ↓reduceDIte]
  let p₂ := feedbackJoinProb x₂ (s₂.total + 1 : ℤ)
  let r₂ := feedbackJoinProb x₂ (s₂.total : ℤ)
  have hp2_0 : 0 ≤ p₂ := feedbackJoinProb_nonneg x₂ _
  have hp2_1 : p₂ ≤ 1 := feedbackJoinProb_le_one x₂ _
  have hr2_0 : 0 ≤ r₂ := feedbackJoinProb_nonneg x₂ _
  have hr2_1 : r₂ ≤ 1 := feedbackJoinProb_le_one x₂ _
  have hq' : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have harr_le : p₂ * (if h : s₂.total < M then
        f₂ ⟨s₂.pos, s₂.total + 1, s₂.pos_ge, s₂.pos_le.trans (Nat.le_succ _), h⟩ else 0) +
      (1 - p₂) * f₂ s₂ ≤ f₁ s₁ := by
    by_cases hlt2 : s₂.total < M
    · rw [dite_eq_left_of_eq_true (eq_true hlt2)]
      have hrel_up : FeedbackPreorder s₁
          ⟨s₂.pos, s₂.total + 1, s₂.pos_ge, s₂.pos_le.trans (Nat.le_succ _), hlt2⟩ :=
        ⟨hrel.1, by have := s₂.pos_le; have := hrel.2; dsimp; omega⟩
      nlinarith [hanti _ _ hrel_up, hanti s₁ s₂ hrel, hp2_0, sub_nonneg.mpr hp2_1]
    · have htot2 : s₂.total = M := le_antisymm s₂.total_le (not_lt.mp hlt2)
      have hp2_z : p₂ = 0 := by simpa [p₂, htot2] using hjoin2
      rw [hp2_z, zero_mul, zero_add, sub_zero, one_mul]; exact hanti s₁ s₂ hrel
  have hrel_dn1 : FeedbackPreorder s₁
      ⟨s₂.pos - 1, s₂.total - 1, by omega, by have := s₂.pos_le; omega,
        by have := s₂.total_le; omega⟩ :=
    ⟨by dsimp; omega, by have := s₂.pos_le; have := hrel.2; dsimp; omega⟩
  have hrel_dn2 : FeedbackPreorder s₁
      ⟨s₂.pos - 1, s₂.total, by omega, by have := s₂.pos_le; omega, s₂.total_le⟩ :=
    ⟨by dsimp; omega, by have := s₂.pos_le; have := hrel.2; dsimp; omega⟩
  have hsvc_le : mu * (q + (1 - q) * (1 - r₂)) *
        f₂ ⟨s₂.pos - 1, s₂.total - 1, by omega, by have := s₂.pos_le; omega,
          by have := s₂.total_le; omega⟩ +
      mu * (1 - q) * r₂ *
        f₂ ⟨s₂.pos - 1, s₂.total, by omega, by have := s₂.pos_le; omega, s₂.total_le⟩ ≤
      mu * f₁ s₁ := by
    have hc1 : 0 ≤ mu * (q + (1 - q) * (1 - r₂)) :=
      mul_nonneg hmu.le (add_nonneg hq0 (mul_nonneg hq' (sub_nonneg.mpr hr2_1)))
    have hc2 : 0 ≤ mu * (1 - q) * r₂ := mul_nonneg (mul_nonneg hmu.le hq') hr2_0
    nlinarith [hanti _ _ hrel_dn1, hanti _ _ hrel_dn2]
  rw [div_le_iff₀ hden_pos]
  nlinarith [mul_le_mul_of_nonneg_left harr_le hlam, mul_nonneg hα (hf1_nn s₁)]

/-- Core finite-horizon coupling theorem for `visitTailProbN`: for `x₁ ≤ x₂` and `s₁ ≼ s₂`,
`visitTailProbN M x₂ n k s₂ ≤ visitTailProbN M x₁ n k s₁`. -/
theorem visitTailProbN_anti_of_rel_of_le {M : ℕ} {lam mu q alpha x₁ x₂ : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha) (hx : x₁ ≤ x₂)
    (hjoin1 : feedbackJoinProb x₁ (M + 1 : ℤ) = 0) (hjoin2 : feedbackJoinProb x₂ (M + 1 : ℤ) = 0)
    (n k : ℕ) {s₁ s₂ : FeedbackTransient M} (hrel : FeedbackPreorder s₁ s₂) :
    visitTailProbN M lam mu q alpha x₂ n k s₂ ≤
      visitTailProbN M lam mu q alpha x₁ n k s₁ := by
  rw [visitTailProbN_def, visitTailProbN_def]
  have hden_pos : 0 < lam + mu + alpha := by linarith
  have hq' : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have hP1 := feedbackTransProbNWith_nonneg (M := M) (x := x₁) hlam hmu.le hq0 hq1 hα
  have hsingle : ∀ x : ℝ, feedbackJoinProb x (M + 1 : ℤ) = 0 →
      ∀ m j : ℕ, ∀ a b : FeedbackTransient M, FeedbackPreorder a b →
        visitTailProbWith (feedbackTransProbNWith M lam mu q alpha x) m j b ≤
          visitTailProbWith (feedbackTransProbNWith M lam mu q alpha x) m j a := by
    intro x hjoin m
    have hPx := feedbackTransProbNWith_nonneg (M := M) (x := x) hlam hmu.le hq0 hq1 hα
    induction m with
    | zero => intro j a b _; cases j <;> simp
    | succ m ih =>
      intro j a b hab
      cases j with
      | zero => simp
      | succ j =>
        rcases hab.1.eq_or_lt with hpos_eq | hpos_lt
        · rw [visitTailProbWith_succ_succ, visitTailProbWith_succ_succ]
          by_cases ha1 : a.pos = 1
          · have hb1 : b.pos = 1 := hpos_eq ▸ ha1
            by_cases hj0 : j = 0
            · simp [ha1, hb1, hj0]
            · simp only [ha1, hb1, hj0, and_false, ↓reduceIte]
              rw [sum_feedbackTransProbNWith_mul lam mu q alpha x hjoin _ b,
                sum_feedbackTransProbNWith_mul lam mu q alpha x hjoin _ a]
              simp only [eq_true ha1, eq_true hb1, ↓reduceDIte]
              have htot : a.total ≤ b.total := feedbackPreorder_total_le hab
              have harr := arrival_coupled_eq_pos_le (le_refl x) hjoin hjoin (ih j)
                (fun u hlt ↦ ih j u _ ⟨le_rfl, by have := u.pos_le; dsimp; omega⟩) hpos_eq htot
              have hwrap := ih j ⟨a.total, a.total, a.pos_ge.trans a.pos_le, le_rfl, a.total_le⟩
                ⟨b.total, b.total, b.pos_ge.trans b.pos_le, le_rfl, b.total_le⟩ ⟨htot, by simp⟩
              exact div_le_div_of_nonneg_right
                (by nlinarith [mul_le_mul_of_nonneg_left harr hlam, mul_nonneg hmu.le hq'])
                hden_pos.le
          · have hb1 : b.pos ≠ 1 := hpos_eq ▸ ha1
            simp only [ha1, hb1, false_and, ↓reduceIte]
            rw [sum_feedbackTransProbNWith_mul lam mu q alpha x hjoin _ b,
              sum_feedbackTransProbNWith_mul lam mu q alpha x hjoin _ a]
            simp only [eq_false ha1, eq_false hb1, ↓reduceDIte]
            have htot : a.total ≤ b.total := feedbackPreorder_total_le hab
            have harr := arrival_coupled_eq_pos_le (le_refl x) hjoin hjoin (ih (j + 1))
              (fun u hlt ↦ ih (j + 1) u _ ⟨le_rfl, by have := u.pos_le; dsimp; omega⟩)
              hpos_eq htot
            have hdn1 := ih (j + 1)
              ⟨a.pos - 1, a.total - 1, by have := a.pos_ge; omega,
                by have := a.pos_le; omega, by have := a.total_le; omega⟩
              ⟨b.pos - 1, b.total - 1, by have := b.pos_ge; omega,
                by have := b.pos_le; omega, by have := b.total_le; omega⟩
              ⟨by dsimp; omega, by have := a.pos_le; have := b.pos_le; dsimp; omega⟩
            have hdn2 := ih (j + 1)
              ⟨a.pos - 1, a.total, by have := a.pos_ge; omega,
                by have := a.pos_le; omega, a.total_le⟩
              ⟨b.pos - 1, b.total, by have := b.pos_ge; omega,
                by have := b.pos_le; omega, b.total_le⟩
              ⟨by dsimp; omega, by have := a.pos_le; have := b.pos_le; dsimp; omega⟩
            exact div_le_div_of_nonneg_right
              (by nlinarith [mul_le_mul_of_nonneg_left harr hlam, mul_nonneg hmu.le hq0,
                mul_nonneg hmu.le hq']) hden_pos.le
        · have hb1 : b.pos ≠ 1 := by have := a.pos_ge; omega
          have hstep :
              visitTailProbWith (feedbackTransProbNWith M lam mu q alpha x) (m + 1) (j + 1) b ≤
                visitTailProbWith (feedbackTransProbNWith M lam mu q alpha x) m (j + 1) a := by
            rw [visitTailProbWith_succ_succ]; simp only [hb1, false_and, ↓reduceIte]
            exact freeze_step_NWith_le hlam hmu hq0 hq1 hα hjoin
              (fun u ↦ visitTailProbWith_nonneg hPx m (j + 1) u) (ih (j + 1)) hab hpos_lt
          exact hstep.trans (visitTailProbWith_mono_steps hPx m (j + 1) a)
  induction n generalizing k s₁ s₂ with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rcases hrel.1.eq_or_lt with hpos_eq | hpos_lt
      · rw [visitTailProbWith_succ_succ, visitTailProbWith_succ_succ]
        by_cases hs1 : s₁.pos = 1
        · have hs2 : s₂.pos = 1 := hpos_eq ▸ hs1
          by_cases hk0 : k = 0
          · simp [hs1, hs2, hk0]
          · simp only [hs1, hs2, hk0, and_false, ↓reduceIte]
            rw [sum_feedbackTransProbNWith_mul lam mu q alpha x₂ hjoin2 _ s₂,
              sum_feedbackTransProbNWith_mul lam mu q alpha x₁ hjoin1 _ s₁]
            simp only [eq_true hs1, eq_true hs2, ↓reduceDIte]
            have htot : s₁.total ≤ s₂.total := feedbackPreorder_total_le hrel
            have harr := arrival_coupled_eq_pos_le hx hjoin1 hjoin2 (fun a b hab ↦ ih k hab)
              (fun u hlt ↦ hsingle x₂ hjoin2 n k u _ ⟨le_rfl, by have := u.pos_le; dsimp; omega⟩)
              hpos_eq htot
            have hwrap := ih k (s₁ := ⟨s₁.total, s₁.total, s₁.pos_ge.trans s₁.pos_le, le_rfl,
                s₁.total_le⟩) (s₂ := ⟨s₂.total, s₂.total, s₂.pos_ge.trans s₂.pos_le, le_rfl,
                s₂.total_le⟩) ⟨htot, by simp⟩
            exact div_le_div_of_nonneg_right
              (by nlinarith [mul_le_mul_of_nonneg_left harr hlam, mul_nonneg hmu.le hq'])
              hden_pos.le
        · have hs2 : s₂.pos ≠ 1 := hpos_eq ▸ hs1
          simp only [hs1, hs2, false_and, ↓reduceIte]
          rw [sum_feedbackTransProbNWith_mul lam mu q alpha x₂ hjoin2 _ s₂,
            sum_feedbackTransProbNWith_mul lam mu q alpha x₁ hjoin1 _ s₁]
          simp only [eq_false hs1, eq_false hs2, ↓reduceDIte]
          have htot : s₁.total ≤ s₂.total := feedbackPreorder_total_le hrel
          have harr := arrival_coupled_eq_pos_le hx hjoin1 hjoin2 (fun a b hab ↦ ih (k + 1) hab)
            (fun u hlt ↦
              hsingle x₂ hjoin2 n (k + 1) u _ ⟨le_rfl, by have := u.pos_le; dsimp; omega⟩)
            hpos_eq htot
          have hdn1 := ih (k + 1)
            (s₁ := ⟨s₁.pos - 1, s₁.total - 1, by have := s₁.pos_ge; omega,
              by have := s₁.pos_le; omega, by have := s₁.total_le; omega⟩)
            (s₂ := ⟨s₂.pos - 1, s₂.total - 1, by have := s₂.pos_ge; omega,
              by have := s₂.pos_le; omega, by have := s₂.total_le; omega⟩)
            ⟨by dsimp; omega, by have := s₁.pos_le; have := s₂.pos_le; dsimp; omega⟩
          have hdn2 := ih (k + 1)
            (s₁ := ⟨s₁.pos - 1, s₁.total, by have := s₁.pos_ge; omega,
              by have := s₁.pos_le; omega, s₁.total_le⟩)
            (s₂ := ⟨s₂.pos - 1, s₂.total, by have := s₂.pos_ge; omega,
              by have := s₂.pos_le; omega, s₂.total_le⟩)
            ⟨by dsimp; omega, by have := s₁.pos_le; have := s₂.pos_le; dsimp; omega⟩
          exact div_le_div_of_nonneg_right
            (by nlinarith [mul_le_mul_of_nonneg_left harr hlam, mul_nonneg hmu.le hq0,
              mul_nonneg hmu.le hq']) hden_pos.le
      · have hs2 : s₂.pos ≠ 1 := by have := s₁.pos_ge; omega
        have hstep :
            visitTailProbWith (feedbackTransProbNWith M lam mu q alpha x₂) (n + 1) (k + 1) s₂ ≤
              visitTailProbWith (feedbackTransProbNWith M lam mu q alpha x₁) n (k + 1) s₁ := by
          rw [visitTailProbWith_succ_succ]; simp only [hs2, false_and, ↓reduceIte]
          exact freeze_step_NWith_le hlam hmu hq0 hq1 hα hjoin2
            (fun u ↦ visitTailProbWith_nonneg hP1 n (k + 1) u)
            (fun a b hab ↦ ih (k + 1) hab) hrel hpos_lt
        exact hstep.trans (visitTailProbWith_mono_steps hP1 n (k + 1) s₁)

private lemma isStochasticallyDominated_map_cast_of_tail_le {p q : PMF ℕ}
    (htail : ∀ k : ℕ, p.toMeasure (Set.Ici k) ≤ q.toMeasure (Set.Ici k)) :
    IsStochasticallyDominated (p.toMeasure.map (Nat.cast : ℕ → ℝ))
      (q.toMeasure.map (Nat.cast : ℕ → ℝ)) := by
  rw [isStochasticallyDominated_iff_Ici_le]
  intro y
  rw [Measure.map_apply Measurable.of_discrete measurableSet_Ici,
    Measure.map_apply Measurable.of_discrete measurableSet_Ici]
  by_cases hy : y ≤ 0
  · have hpre : ((Nat.cast : ℕ → ℝ) ⁻¹' Set.Ici y) = Set.univ := by
      ext k; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_univ, iff_true]
      exact hy.trans (Nat.cast_nonneg k)
    rw [hpre, measure_univ, measure_univ]
  · push Not at hy
    have hpre : ((Nat.cast : ℕ → ℝ) ⁻¹' Set.Ici y) = Set.Ici ⌈y⌉₊ := by
      ext k; simp [Nat.ceil_le]
    rw [hpre]
    exact htail ⌈y⌉₊

/-- **Lemma 1**: For $1 \le i_1 < i_2 \le \lfloor x \rfloor + 1$, the visit
count $N_{i_1, i_1}^{(x)}$ stochastically dominates $N_{i_2, i_2}^{(x)}$
(`IsStochasticallyDominated` from $(i_2, i_2)$ to $(i_1, i_1)$). -/
theorem isStochasticallyDominated_feedbackVisitCount_diag {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha) (hx : 0 ≤ x)
    {i₁ i₂ : ℕ} (hi1 : 1 ≤ i₁) (hlt : i₁ < i₂) (hi2 : i₂ ≤ feedbackCutoff x) :
    IsStochasticallyDominated
      (feedbackVisitCountMeasureN hlam hmu hq0 hq1 hα hx
        ⟨i₂, i₂, hi1.trans hlt.le, le_rfl, hi2⟩)
      (feedbackVisitCountMeasureN hlam hmu hq0 hq1 hα hx
        ⟨i₁, i₁, hi1, le_rfl, hlt.le.trans hi2⟩) := by
  let s₁ : FeedbackTransient (feedbackCutoff x) := ⟨i₁, i₁, hi1, le_rfl, hlt.le.trans hi2⟩
  let s₂ : FeedbackTransient (feedbackCutoff x) := ⟨i₂, i₂, hi1.trans hlt.le, le_rfl, hi2⟩
  refine isStochasticallyDominated_map_cast_of_tail_le fun k ↦ ?_
  rw [feedbackVisitCountPMF_toMeasure_Ici, feedbackVisitCountPMF_toMeasure_Ici]
  refine ENNReal.ofReal_le_ofReal ?_
  have hjoin := feedbackJoinProb_add_one_eq_zero_of_le hx le_rfl
  exact le_of_tendsto_of_tendsto
    (tendsto_visitTailProbN_feedbackVisitTailN hlam hmu hq0.le hq1 hα hx s₂ k)
    (tendsto_visitTailProbN_feedbackVisitTailN hlam hmu hq0.le hq1 hα hx s₁ k)
    (Eventually.of_forall fun n ↦ visitTailProbN_anti_of_rel_of_le hlam hmu hq0.le hq1 hα
      le_rfl hjoin hjoin n k ⟨hlt.le, by simp [s₁, s₂]⟩)

/-- **Lemma 2**: For $1 \le i \le n$ with $n + 1 \le \lfloor x \rfloor + 1$,
the visit count $N_{i, n}^{(x)}$ stochastically dominates $N_{i, n + 1}^{(x)}$. -/
theorem isStochasticallyDominated_feedbackVisitCount_total {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha) (hx : 0 ≤ x)
    {i n : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (hn1 : n + 1 ≤ feedbackCutoff x) :
    IsStochasticallyDominated
      (feedbackVisitCountMeasureN hlam hmu hq0 hq1 hα hx
        ⟨i, n + 1, hi, hin.trans (Nat.le_succ n), hn1⟩)
      (feedbackVisitCountMeasureN hlam hmu hq0 hq1 hα hx
        ⟨i, n, hi, hin, (Nat.le_succ n).trans hn1⟩) := by
  let s₁ : FeedbackTransient (feedbackCutoff x) := ⟨i, n, hi, hin, (Nat.le_succ n).trans hn1⟩
  let s₂ : FeedbackTransient (feedbackCutoff x) := ⟨i, n + 1, hi, hin.trans (Nat.le_succ n), hn1⟩
  refine isStochasticallyDominated_map_cast_of_tail_le fun k ↦ ?_
  rw [feedbackVisitCountPMF_toMeasure_Ici, feedbackVisitCountPMF_toMeasure_Ici]
  refine ENNReal.ofReal_le_ofReal ?_
  have hjoin := feedbackJoinProb_add_one_eq_zero_of_le hx le_rfl
  exact le_of_tendsto_of_tendsto
    (tendsto_visitTailProbN_feedbackVisitTailN hlam hmu hq0.le hq1 hα hx s₂ k)
    (tendsto_visitTailProbN_feedbackVisitTailN hlam hmu hq0.le hq1 hα hx s₁ k)
    (Eventually.of_forall fun m ↦ visitTailProbN_anti_of_rel_of_le hlam hmu hq0.le hq1 hα
      le_rfl hjoin hjoin m k ⟨le_rfl, by dsimp [s₁, s₂]; omega⟩)

/-- Resolvent visit-sum antitonicity along `FeedbackPreorder` and `x₁ ≤ x₂` on
`FeedbackTransient M`. -/
theorem feedbackVisitSumNWith_anti_of_rel_of_le {M : ℕ} {lam mu q alpha x₁ x₂ : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha) (hx : x₁ ≤ x₂)
    (hjoin1 : feedbackJoinProb x₁ (M + 1 : ℤ) = 0) (hjoin2 : feedbackJoinProb x₂ (M + 1 : ℤ) = 0)
    {s₁ s₂ : FeedbackTransient M} (hrel : FeedbackPreorder s₁ s₂) :
    ((((1 : Matrix _ _ ℝ) - feedbackTransProbNWith M lam mu q alpha x₂)⁻¹ *ᵥ
        feedbackPosOneIndicator M) s₂) ≤
      ((((1 : Matrix _ _ ℝ) - feedbackTransProbNWith M lam mu q alpha x₁)⁻¹ *ᵥ
        feedbackPosOneIndicator M) s₁) := by
  have hρ₁ := perronRoot_feedbackTransProbNWith_lt_one hlam hmu hq0 hq1 hα hjoin1
  have hρ₂ := perronRoot_feedbackTransProbNWith_lt_one hlam hmu hq0 hq1 hα hjoin2
  have hs₁ := hasSum_mulVec_of_perronRoot_lt_one hρ₁ (feedbackPosOneIndicator M) s₁
  have hs₂ := hasSum_mulVec_of_perronRoot_lt_one hρ₂ (feedbackPosOneIndicator M) s₂
  refine le_of_tendsto_of_tendsto hs₂.tendsto_sum_nat hs₁.tendsto_sum_nat
    (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [← sum_visitTailProbWith_eq_sum_pow, ← sum_visitTailProbWith_eq_sum_pow]
  exact Finset.sum_le_sum fun k _ ↦
    visitTailProbN_anti_of_rel_of_le hlam hmu hq0.le hq1 hα hx hjoin1 hjoin2 n k hrel

/-- **Corollary 1** (`\label{corollary:1}`, visit-sum part):
$((I - P_\alpha^{(x)})^{-1} \bm{d})_{i_2, i_2} \le ((I - P_\alpha^{(x)})^{-1} \bm{d})_{i_1, i_1}$
for $1 \le i_1 \le i_2 \le \lfloor x \rfloor + 1$. -/
theorem feedbackVisitSumN_diag_antitone {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha) (hx : 0 ≤ x)
    {i₁ i₂ : ℕ} (hi1 : 1 ≤ i₁) (hle : i₁ ≤ i₂) (hi2 : i₂ ≤ feedbackCutoff x) :
    ((((1 : Matrix _ _ ℝ) - feedbackTransProbN lam mu q alpha x)⁻¹ *ᵥ
        feedbackPosOneIndicator (feedbackCutoff x)) ⟨i₂, i₂, hi1.trans hle, le_rfl, hi2⟩) ≤
      ((((1 : Matrix _ _ ℝ) - feedbackTransProbN lam mu q alpha x)⁻¹ *ᵥ
        feedbackPosOneIndicator (feedbackCutoff x)) ⟨i₁, i₁, hi1, le_rfl, hle.trans hi2⟩) := by
  rw [← feedbackTransProbNWith_cutoff]
  have hjoin := feedbackJoinProb_add_one_eq_zero_of_le hx le_rfl
  exact feedbackVisitSumNWith_anti_of_rel_of_le hlam hmu hq0 hq1 hα le_rfl hjoin hjoin
    ⟨hle, by simp⟩

/-- **Corollary 2** (`\label{corollary:2}`, visit-sum part):
$((I - P_\alpha^{(x)})^{-1} \bm{d})_{i, n + 1} \le ((I - P_\alpha^{(x)})^{-1} \bm{d})_{i, n}$
for $1 \le i \le n$ and $n + 1 \le \lfloor x \rfloor + 1$. -/
theorem feedbackVisitSumN_total_antitone {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha) (hx : 0 ≤ x)
    {i n : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (hn1 : n + 1 ≤ feedbackCutoff x) :
    ((((1 : Matrix _ _ ℝ) - feedbackTransProbN lam mu q alpha x)⁻¹ *ᵥ
        feedbackPosOneIndicator (feedbackCutoff x))
          ⟨i, n + 1, hi, hin.trans (Nat.le_succ n), hn1⟩) ≤
      ((((1 : Matrix _ _ ℝ) - feedbackTransProbN lam mu q alpha x)⁻¹ *ᵥ
        feedbackPosOneIndicator (feedbackCutoff x))
          ⟨i, n, hi, hin, (Nat.le_succ n).trans hn1⟩) := by
  rw [← feedbackTransProbNWith_cutoff]
  have hjoin := feedbackJoinProb_add_one_eq_zero_of_le hx le_rfl
  exact feedbackVisitSumNWith_anti_of_rel_of_le hlam hmu hq0 hq1 hα le_rfl hjoin hjoin
    ⟨le_rfl, by dsimp; omega⟩

lemma feedbackGammaNWith_anti_of_rel_of_le {M : ℕ} {lam mu q alpha x₁ x₂ : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha) (hx : x₁ ≤ x₂)
    (hjoin1 : feedbackJoinProb x₁ (M + 1 : ℤ) = 0) (hjoin2 : feedbackJoinProb x₂ (M + 1 : ℤ) = 0)
    {s₁ s₂ : FeedbackTransient M} (hrel : FeedbackPreorder s₁ s₂) :
    feedbackGammaNWith M lam mu q alpha x₂ s₂ ≤ feedbackGammaNWith M lam mu q alpha x₁ s₁ := by
  have hden : 0 < lam + mu + alpha := by linarith
  have hc : 0 ≤ mu * q / (lam + mu + alpha) := div_nonneg (mul_nonneg hmu.le hq0.le) hden.le
  have hscale : ∀ x s, feedbackGammaNWith M lam mu q alpha x s =
      (mu * q / (lam + mu + alpha)) *
        ((((1 : Matrix _ _ ℝ) - feedbackTransProbNWith M lam mu q alpha x)⁻¹ *ᵥ
          feedbackPosOneIndicator M) s) := fun x s ↦ by
    rw [feedbackGammaNWith_def]
    have heq : feedbackExitRewardVec lam mu q alpha M =
        (mu * q / (lam + mu + alpha)) • feedbackPosOneIndicator M := by
      ext t; rw [feedbackExitRewardVec_def, Pi.smul_apply, smul_eq_mul]
    rw [heq, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  rw [hscale, hscale]
  exact mul_le_mul_of_nonneg_left
    (feedbackVisitSumNWith_anti_of_rel_of_le hlam hmu hq0 hq1 hα hx hjoin1 hjoin2 hrel) hc

/-- **Corollary 1** (`\label{corollary:1}`, discount-factor part):
$\mathbb{E}[e^{-\alpha W_{i_2, i_2}^{(x)}}] \le \mathbb{E}[e^{-\alpha W_{i_1, i_1}^{(x)}}]$
for $1 \le i_1 \le i_2$. -/
theorem feedbackGammaEntryN_diag_antitone {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha) (hx : 0 ≤ x)
    {i₁ i₂ : ℕ} (hi1 : 1 ≤ i₁) (hle : i₁ ≤ i₂) :
    feedbackGammaEntryN lam mu q alpha x i₂ i₂ ≤ feedbackGammaEntryN lam mu q alpha x i₁ i₁ := by
  let M := max (feedbackCutoff x) i₂
  have hjoin := feedbackJoinProb_add_one_eq_zero_of_le hx (le_max_left _ i₂)
  rw [feedbackGammaEntryN_eq_feedbackGammaNWith hlam hmu hq0 hq1 hα hx hjoin
      (hi1.trans hle) le_rfl (le_max_right _ _),
    feedbackGammaEntryN_eq_feedbackGammaNWith hlam hmu hq0 hq1 hα hx hjoin
      hi1 le_rfl (hle.trans (le_max_right _ _))]
  exact feedbackGammaNWith_anti_of_rel_of_le hlam hmu hq0 hq1 hα le_rfl hjoin hjoin ⟨hle, by simp⟩

/-- **Corollary 2** (`\label{corollary:2}`, discount-factor part):
$\mathbb{E}[e^{-\alpha W_{i, n + 1}^{(x)}}] \le \mathbb{E}[e^{-\alpha W_{i, n}^{(x)}}]$
for $1 \le i \le n$. -/
theorem feedbackGammaEntryN_total_antitone {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha) (hx : 0 ≤ x)
    {i n : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    feedbackGammaEntryN lam mu q alpha x i (n + 1) ≤ feedbackGammaEntryN lam mu q alpha x i n := by
  let M := max (feedbackCutoff x) (n + 1)
  have hjoin := feedbackJoinProb_add_one_eq_zero_of_le hx (le_max_left _ (n + 1))
  rw [feedbackGammaEntryN_eq_feedbackGammaNWith hlam hmu hq0 hq1 hα hx hjoin
      hi (hin.trans (Nat.le_succ n)) (le_max_right _ _),
    feedbackGammaEntryN_eq_feedbackGammaNWith hlam hmu hq0 hq1 hα hx hjoin
      hi hin ((Nat.le_succ n).trans (le_max_right _ _))]
  exact feedbackGammaNWith_anti_of_rel_of_le hlam hmu hq0 hq1 hα le_rfl hjoin hjoin
    ⟨le_rfl, by dsimp; omega⟩

/-- **Threshold antitonicity** (Section 3, line 333): for $0 \le x_1 \le x_2$ and $1 \le i \le j$,
$\mathbb{E}[e^{-\alpha W_{i,j}^{(x_2)}}] \le \mathbb{E}[e^{-\alpha W_{i,j}^{(x_1)}}]$. -/
theorem feedbackGammaEntryN_anti_threshold {lam mu q alpha x₁ x₂ : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hx1 : 0 ≤ x₁) (hx : x₁ ≤ x₂) (i j : ℕ) :
    feedbackGammaEntryN lam mu q alpha x₂ i j ≤ feedbackGammaEntryN lam mu q alpha x₁ i j := by
  by_cases hij : 1 ≤ i ∧ i ≤ j
  · have hx2 : 0 ≤ x₂ := hx1.trans hx
    let M := max (feedbackCutoff x₂) j
    have hM1 : feedbackCutoff x₁ ≤ M := (feedbackCutoff_mono hx).trans (le_max_left _ j)
    have hjoin1 := feedbackJoinProb_add_one_eq_zero_of_le hx1 hM1
    have hjoin2 := feedbackJoinProb_add_one_eq_zero_of_le hx2 (le_max_left _ j)
    rw [feedbackGammaEntryN_eq_feedbackGammaNWith hlam hmu hq0 hq1 hα hx2 hjoin2
        hij.1 hij.2 (le_max_right _ j),
      feedbackGammaEntryN_eq_feedbackGammaNWith hlam hmu hq0 hq1 hα hx1 hjoin1
        hij.1 hij.2 (le_max_right _ j)]
    exact feedbackGammaNWith_anti_of_rel_of_le hlam hmu hq0 hq1 hα hx hjoin1 hjoin2
      (feedbackPreorder_refl _)
  · rw [feedbackGammaEntryN_def, feedbackGammaEntryN_def,
      dite_eq_right_of_eq_false (eq_false hij), dite_eq_right_of_eq_false (eq_false hij)]

private lemma service_coupled_RWith_le {M : ℕ} {q x₁ x₂ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hx : x₁ ≤ x₂) {f₁ f₂ : FeedbackTransient M → ℝ}
    (hanti : ∀ u v : FeedbackTransient M, FeedbackPreorder u v → f₂ v ≤ f₁ u)
    (hself : ∀ (u : FeedbackTransient M) (hlt : u.total < M),
      f₂ ⟨u.pos, u.total + 1, u.pos_ge, u.pos_le.trans (Nat.le_succ _), hlt⟩ ≤ f₂ u)
    {a b : FeedbackTransient M} (ha1 : a.pos ≠ 1) (hpos : a.pos = b.pos)
    (htot : a.total ≤ b.total) :
    (q + (1 - q) * (1 - feedbackJoinProb x₂ (b.total : ℤ))) *
        f₂ ⟨b.pos - 1, b.total - 1, by have := b.pos_ge; omega,
          by have := b.pos_le; omega, by have := b.total_le; omega⟩ +
      (1 - q) * feedbackJoinProb x₂ (b.total : ℤ) *
        f₂ ⟨b.pos - 1, b.total, by have := b.pos_ge; omega,
          by have := b.pos_le; omega, b.total_le⟩ ≤
    (q + (1 - q) * (1 - feedbackJoinProb x₁ (a.total : ℤ))) *
        f₁ ⟨a.pos - 1, a.total - 1, by have := a.pos_ge; omega,
          by have := a.pos_le; omega, by have := a.total_le; omega⟩ +
      (1 - q) * feedbackJoinProb x₁ (a.total : ℤ) *
        f₁ ⟨a.pos - 1, a.total, by have := a.pos_ge; omega,
          by have := a.pos_le; omega, a.total_le⟩ := by
  have hq' : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  let a_dn1 : FeedbackTransient M := ⟨a.pos - 1, a.total - 1, by have := a.pos_ge; omega,
    by have := a.pos_le; omega, by have := a.total_le; omega⟩
  let a_dn2 : FeedbackTransient M := ⟨a.pos - 1, a.total, by have := a.pos_ge; omega,
    by have := a.pos_le; omega, a.total_le⟩
  let b_dn1 : FeedbackTransient M := ⟨b.pos - 1, b.total - 1, by have := b.pos_ge; omega,
    by have := b.pos_le; omega, by have := b.total_le; omega⟩
  let b_dn2 : FeedbackTransient M := ⟨b.pos - 1, b.total, by have := b.pos_ge; omega,
    by have := b.pos_le; omega, b.total_le⟩
  have h1 : f₂ b_dn1 ≤ f₁ a_dn1 :=
    hanti a_dn1 b_dn1 ⟨by dsimp [a_dn1, b_dn1]; omega,
      by dsimp [a_dn1, b_dn1]; have := a.pos_le; have := b.pos_le; omega⟩
  have h2 : f₂ b_dn2 ≤ f₁ a_dn2 :=
    hanti a_dn2 b_dn2 ⟨by dsimp [a_dn2, b_dn2]; omega,
      by dsimp [a_dn2, b_dn2]; have := a.pos_le; have := b.pos_le; omega⟩
  have hb_step : f₂ b_dn2 ≤ f₂ b_dn1 := by
    have hlt_b : b_dn1.total < M := by
      dsimp [b_dn1]; have := b.pos_ge; have := b.pos_le; have := b.total_le; omega
    have heq_b : (⟨b_dn1.pos, b_dn1.total + 1, b_dn1.pos_ge,
        b_dn1.pos_le.trans (Nat.le_succ _), hlt_b⟩ : FeedbackTransient M) = b_dn2 :=
      FeedbackTransient.ext rfl (by dsimp [b_dn1, b_dn2]; have := b.pos_ge; have := b.pos_le; omega)
    simpa [heq_b] using hself b_dn1 hlt_b
  let r₁ := feedbackJoinProb x₁ (a.total : ℤ)
  let r₂ := feedbackJoinProb x₂ (b.total : ℤ)
  have hr1_0 : 0 ≤ r₁ := feedbackJoinProb_nonneg x₁ _
  have hr1_1 : r₁ ≤ 1 := feedbackJoinProb_le_one x₁ _
  have hr2_0 : 0 ≤ r₂ := feedbackJoinProb_nonneg x₂ _
  have hr2_1 : r₂ ≤ 1 := feedbackJoinProb_le_one x₂ _
  have hpart1 : q * f₂ b_dn1 ≤ q * f₁ a_dn1 := mul_le_mul_of_nonneg_left h1 hq0
  rcases htot.eq_or_lt with htot_eq | htot_lt
  · have hr_le : r₁ ≤ r₂ := by
      dsimp [r₁, r₂]; rw [htot_eq]; exact feedbackJoinProb_monotone_threshold hx _
    have hpart2 : (1 - r₂) * f₂ b_dn1 + r₂ * f₂ b_dn2 ≤ (1 - r₁) * f₁ a_dn1 + r₁ * f₁ a_dn2 :=
      (by nlinarith [sub_nonneg.mpr hr_le, sub_nonneg.mpr hb_step] :
        (1 - r₂) * f₂ b_dn1 + r₂ * f₂ b_dn2 ≤ (1 - r₁) * f₂ b_dn1 + r₁ * f₂ b_dn2).trans
        (by nlinarith [hr1_0, sub_nonneg.mpr hr1_1])
    nlinarith [mul_le_mul_of_nonneg_left hpart2 hq']
  · have hcross : f₂ b_dn1 ≤ f₁ a_dn2 :=
      hanti a_dn2 b_dn1 ⟨by dsimp [a_dn2, b_dn1]; omega,
        by dsimp [a_dn2, b_dn1]; have := a.pos_le; have := b.pos_le; omega⟩
    have hpart2 : (1 - r₂) * f₂ b_dn1 + r₂ * f₂ b_dn2 ≤ (1 - r₁) * f₁ a_dn1 + r₁ * f₁ a_dn2 :=
      (by nlinarith [hr2_0, sub_nonneg.mpr hr2_1, sub_nonneg.mpr hb_step] :
        (1 - r₂) * f₂ b_dn1 + r₂ * f₂ b_dn2 ≤ f₂ b_dn1).trans
        (by nlinarith [hr1_0, sub_nonneg.mpr hr1_1])
    nlinarith [mul_le_mul_of_nonneg_left hpart2 hq']

private lemma visitTailProbR_anti_of_rel_of_le {M : ℕ} {lam mu q alpha x₁ x₂ : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha) (hx : x₁ ≤ x₂)
    (hjoin1 : feedbackJoinProb x₁ (M + 1 : ℤ) = 0) (hjoin2 : feedbackJoinProb x₂ (M + 1 : ℤ) = 0)
    (n k : ℕ) {s₁ s₂ : FeedbackTransient M} (hrel : FeedbackPreorder s₁ s₂) :
    visitTailProbWith (feedbackTransProbRWith M lam mu q alpha x₂) n k s₂ ≤
      visitTailProbWith (feedbackTransProbRWith M lam mu q alpha x₁) n k s₁ := by
  have hden_pos : 0 < lam + mu + alpha := by linarith
  have hq' : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have hP1 := feedbackTransProbRWith_nonneg (M := M) (x := x₁) hlam hmu.le hq0 hq1 hα
  have hsingle : ∀ x : ℝ, feedbackJoinProb x (M + 1 : ℤ) = 0 →
      ∀ m j : ℕ, ∀ a b : FeedbackTransient M, FeedbackPreorder a b →
        visitTailProbWith (feedbackTransProbRWith M lam mu q alpha x) m j b ≤
          visitTailProbWith (feedbackTransProbRWith M lam mu q alpha x) m j a := by
    intro x hjoin m
    have hPx := feedbackTransProbRWith_nonneg (M := M) (x := x) hlam hmu.le hq0 hq1 hα
    induction m with
    | zero => intro j a b _; cases j <;> simp
    | succ m ih =>
      intro j a b hab
      cases j with
      | zero => simp
      | succ j =>
        rcases hab.1.eq_or_lt with hpos_eq | hpos_lt
        · rw [visitTailProbWith_succ_succ, visitTailProbWith_succ_succ]
          by_cases ha1 : a.pos = 1
          · have hb1 : b.pos = 1 := hpos_eq ▸ ha1
            by_cases hj0 : j = 0
            · simp [ha1, hb1, hj0]
            · simp only [ha1, hb1, hj0, and_false, ↓reduceIte]
              rw [sum_feedbackTransProbRWith_mul lam mu q alpha x hjoin _ b,
                sum_feedbackTransProbRWith_mul lam mu q alpha x hjoin _ a]
              simp only [eq_true ha1, eq_true hb1, ↓reduceDIte]
              have htot : a.total ≤ b.total := feedbackPreorder_total_le hab
              have harr := arrival_coupled_eq_pos_le (le_refl x) hjoin hjoin (ih j)
                (fun u hlt ↦ ih j u _ ⟨le_rfl, by have := u.pos_le; dsimp; omega⟩) hpos_eq htot
              have hwrap := ih j ⟨a.total, a.total, a.pos_ge.trans a.pos_le, le_rfl, a.total_le⟩
                ⟨b.total, b.total, b.pos_ge.trans b.pos_le, le_rfl, b.total_le⟩ ⟨htot, by simp⟩
              exact div_le_div_of_nonneg_right
                (by nlinarith [mul_le_mul_of_nonneg_left harr hlam, mul_nonneg hmu.le hq'])
                hden_pos.le
          · have hb1 : b.pos ≠ 1 := hpos_eq ▸ ha1
            simp only [ha1, hb1, false_and, ↓reduceIte]
            rw [sum_feedbackTransProbRWith_mul lam mu q alpha x hjoin _ b,
              sum_feedbackTransProbRWith_mul lam mu q alpha x hjoin _ a]
            simp only [eq_false ha1, eq_false hb1, ↓reduceDIte]
            have htot : a.total ≤ b.total := feedbackPreorder_total_le hab
            have harr := arrival_coupled_eq_pos_le (le_refl x) hjoin hjoin (ih (j + 1))
              (fun u hlt ↦ ih (j + 1) u _ ⟨le_rfl, by have := u.pos_le; dsimp; omega⟩)
              hpos_eq htot
            have hsvc := service_coupled_RWith_le hq0 hq1 (le_refl x) (ih (j + 1))
              (fun u hlt ↦ ih (j + 1) u _ ⟨le_rfl, by have := u.pos_le; dsimp; omega⟩)
              ha1 hpos_eq htot
            exact div_le_div_of_nonneg_right
              (by nlinarith [mul_le_mul_of_nonneg_left hsvc hmu.le,
                mul_le_mul_of_nonneg_left harr hlam]) hden_pos.le
        · have hb1 : b.pos ≠ 1 := by have := a.pos_ge; omega
          have hstep :
              visitTailProbWith (feedbackTransProbRWith M lam mu q alpha x) (m + 1) (j + 1) b ≤
                visitTailProbWith (feedbackTransProbRWith M lam mu q alpha x) m (j + 1) a := by
            rw [visitTailProbWith_succ_succ]; simp only [hb1, false_and, ↓reduceIte]
            exact freeze_step_RWith_le hlam hmu hq0 hq1 hα hjoin
              (fun u ↦ visitTailProbWith_nonneg hPx m (j + 1) u) (ih (j + 1)) hab hpos_lt
          exact hstep.trans (visitTailProbWith_mono_steps hPx m (j + 1) a)
  induction n generalizing k s₁ s₂ with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rcases hrel.1.eq_or_lt with hpos_eq | hpos_lt
      · rw [visitTailProbWith_succ_succ, visitTailProbWith_succ_succ]
        by_cases hs1 : s₁.pos = 1
        · have hs2 : s₂.pos = 1 := hpos_eq ▸ hs1
          by_cases hk0 : k = 0
          · simp [hs1, hs2, hk0]
          · simp only [hs1, hs2, hk0, and_false, ↓reduceIte]
            rw [sum_feedbackTransProbRWith_mul lam mu q alpha x₂ hjoin2 _ s₂,
              sum_feedbackTransProbRWith_mul lam mu q alpha x₁ hjoin1 _ s₁]
            simp only [eq_true hs1, eq_true hs2, ↓reduceDIte]
            have htot : s₁.total ≤ s₂.total := feedbackPreorder_total_le hrel
            have harr := arrival_coupled_eq_pos_le hx hjoin1 hjoin2 (fun a b hab ↦ ih k hab)
              (fun u hlt ↦ hsingle x₂ hjoin2 n k u _ ⟨le_rfl, by have := u.pos_le; dsimp; omega⟩)
              hpos_eq htot
            have hwrap := ih k (s₁ := ⟨s₁.total, s₁.total, s₁.pos_ge.trans s₁.pos_le, le_rfl,
                s₁.total_le⟩) (s₂ := ⟨s₂.total, s₂.total, s₂.pos_ge.trans s₂.pos_le, le_rfl,
                s₂.total_le⟩) ⟨htot, by simp⟩
            exact div_le_div_of_nonneg_right
              (by nlinarith [mul_le_mul_of_nonneg_left harr hlam, mul_nonneg hmu.le hq'])
              hden_pos.le
        · have hs2 : s₂.pos ≠ 1 := hpos_eq ▸ hs1
          simp only [hs1, hs2, false_and, ↓reduceIte]
          rw [sum_feedbackTransProbRWith_mul lam mu q alpha x₂ hjoin2 _ s₂,
            sum_feedbackTransProbRWith_mul lam mu q alpha x₁ hjoin1 _ s₁]
          simp only [eq_false hs1, eq_false hs2, ↓reduceDIte]
          have htot : s₁.total ≤ s₂.total := feedbackPreorder_total_le hrel
          have harr := arrival_coupled_eq_pos_le hx hjoin1 hjoin2 (fun a b hab ↦ ih (k + 1) hab)
            (fun u hlt ↦
              hsingle x₂ hjoin2 n (k + 1) u _ ⟨le_rfl, by have := u.pos_le; dsimp; omega⟩)
            hpos_eq htot
          have hsvc := service_coupled_RWith_le hq0 hq1 hx (fun a b hab ↦ ih (k + 1) hab)
            (fun u hlt ↦
              hsingle x₂ hjoin2 n (k + 1) u _ ⟨le_rfl, by have := u.pos_le; dsimp; omega⟩)
            hs1 hpos_eq htot
          exact div_le_div_of_nonneg_right
            (by nlinarith [mul_le_mul_of_nonneg_left hsvc hmu.le,
              mul_le_mul_of_nonneg_left harr hlam]) hden_pos.le
      · have hs2 : s₂.pos ≠ 1 := by have := s₁.pos_ge; omega
        have hstep :
            visitTailProbWith (feedbackTransProbRWith M lam mu q alpha x₂) (n + 1) (k + 1) s₂ ≤
              visitTailProbWith (feedbackTransProbRWith M lam mu q alpha x₁) n (k + 1) s₁ := by
          rw [visitTailProbWith_succ_succ]; simp only [hs2, false_and, ↓reduceIte]
          exact freeze_step_RWith_le hlam hmu hq0 hq1 hα hjoin2
            (fun u ↦ visitTailProbWith_nonneg hP1 n (k + 1) u)
            (fun a b hab ↦ ih (k + 1) hab) hrel hpos_lt
        exact hstep.trans (visitTailProbWith_mono_steps hP1 n (k + 1) s₁)

/-- $R$-case discount-factor antitonicity along `FeedbackPreorder` and `x₁ ≤ x₂` on a common
tagged cutoff `M`. -/
theorem feedbackGammaRWith_anti_of_rel_of_le {M : ℕ} {lam mu q alpha x₁ x₂ : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha) (hx : x₁ ≤ x₂)
    (hjoin1 : feedbackJoinProb x₁ (M + 1 : ℤ) = 0) (hjoin2 : feedbackJoinProb x₂ (M + 1 : ℤ) = 0)
    {s₁ s₂ : FeedbackTransient M} (hrel : FeedbackPreorder s₁ s₂) :
    feedbackGammaRWith M lam mu q alpha x₂ s₂ ≤ feedbackGammaRWith M lam mu q alpha x₁ s₁ := by
  have hden : 0 < lam + mu + alpha := by linarith
  have hc : 0 ≤ mu * q / (lam + mu + alpha) := div_nonneg (mul_nonneg hmu.le hq0.le) hden.le
  have hρ₁ := perronRoot_feedbackTransProbRWith_lt_one hlam hmu hq0 hq1 hα hjoin1
  have hρ₂ := perronRoot_feedbackTransProbRWith_lt_one hlam hmu hq0 hq1 hα hjoin2
  have hs₁ := hasSum_mulVec_of_perronRoot_lt_one hρ₁ (feedbackPosOneIndicator M) s₁
  have hs₂ := hasSum_mulVec_of_perronRoot_lt_one hρ₂ (feedbackPosOneIndicator M) s₂
  have hsum_le : ((((1 : Matrix _ _ ℝ) - feedbackTransProbRWith M lam mu q alpha x₂)⁻¹ *ᵥ
      feedbackPosOneIndicator M) s₂) ≤
      ((((1 : Matrix _ _ ℝ) - feedbackTransProbRWith M lam mu q alpha x₁)⁻¹ *ᵥ
      feedbackPosOneIndicator M) s₁) := by
    refine le_of_tendsto_of_tendsto hs₂.tendsto_sum_nat hs₁.tendsto_sum_nat
      (Eventually.of_forall fun n ↦ ?_)
    dsimp only
    rw [← sum_visitTailProbWith_eq_sum_pow, ← sum_visitTailProbWith_eq_sum_pow]
    exact Finset.sum_le_sum fun k _ ↦
      visitTailProbR_anti_of_rel_of_le hlam hmu hq0.le hq1 hα hx hjoin1 hjoin2 n k hrel
  have hscale : ∀ x s, feedbackGammaRWith M lam mu q alpha x s =
      (mu * q / (lam + mu + alpha)) *
        ((((1 : Matrix _ _ ℝ) - feedbackTransProbRWith M lam mu q alpha x)⁻¹ *ᵥ
          feedbackPosOneIndicator M) s) := fun x s ↦ by
    rw [feedbackGammaRWith_def]
    have heq : feedbackExitRewardVec lam mu q alpha M =
        (mu * q / (lam + mu + alpha)) • feedbackPosOneIndicator M := by
      ext t; rw [feedbackExitRewardVec_def, Pi.smul_apply, smul_eq_mul]
    rw [heq, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  rw [hscale, hscale]
  exact mul_le_mul_of_nonneg_left hsum_le hc

/-- Diagonal position antitonicity for `feedbackGammaEntryR` at fixed tagged threshold `M`. -/
theorem feedbackGammaEntryR_diag_antitone {M : ℕ} {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0)
    {i₁ i₂ : ℕ} (hi1 : 1 ≤ i₁) (hle : i₁ ≤ i₂) (hi2 : i₂ ≤ M) :
    feedbackGammaEntryR lam mu q alpha x M i₂ i₂ ≤
      feedbackGammaEntryR lam mu q alpha x M i₁ i₁ := by
  rw [feedbackGammaEntryR_def, feedbackGammaEntryR_def,
    dite_eq_left_of_eq_true (eq_true ⟨hi1.trans hle, le_rfl, hi2⟩),
    dite_eq_left_of_eq_true (eq_true ⟨hi1, le_rfl, hle.trans hi2⟩)]
  exact feedbackGammaRWith_anti_of_rel_of_le hlam hmu hq0 hq1 hα le_rfl hjoin hjoin ⟨hle, by simp⟩

/-- Threshold antitonicity on $[m, m + 1]$ for `feedbackGammaEntryR (m + 1)`. -/
theorem feedbackGammaEntryR_anti_Icc {m : ℕ} {lam mu q alpha x₁ x₂ : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hx1 : x₁ ∈ Set.Icc (m : ℝ) (m + 1 : ℝ)) (hx2 : x₂ ∈ Set.Icc (m : ℝ) (m + 1 : ℝ))
    (hx : x₁ ≤ x₂) (i j : ℕ) :
    feedbackGammaEntryR lam mu q alpha x₂ (m + 1) i j ≤
      feedbackGammaEntryR lam mu q alpha x₁ (m + 1) i j := by
  by_cases hij : 1 ≤ i ∧ i ≤ j ∧ j ≤ m + 1
  · rw [feedbackGammaEntryR_def, feedbackGammaEntryR_def,
      dite_eq_left_of_eq_true (eq_true hij), dite_eq_left_of_eq_true (eq_true hij)]
    have hjoin_Icc : ∀ {y : ℝ}, y ∈ Set.Icc (m : ℝ) (m + 1 : ℝ) →
        feedbackJoinProb y (((m + 1 : ℕ) : ℤ) + 1) = 0 := by
      intro y hy
      rcases hy.2.lt_or_eq with hlt | rfl
      · have hy0 : 0 ≤ y := (Nat.cast_nonneg m).trans hy.1
        have hcut : feedbackCutoff y = m + 1 := by
          rw [feedbackCutoff_def]
          exact congrArg (· + 1) ((Nat.floor_eq_iff hy0).mpr ⟨hy.1, by exact_mod_cast hlt⟩)
        exact feedbackJoinProb_add_one_eq_zero_of_le hy0 hcut.le
      · rw [show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring, feedbackJoinProb_natCast_eq]
        simp
    exact feedbackGammaRWith_anti_of_rel_of_le hlam hmu hq0 hq1 hα hx
      (hjoin_Icc hx1) (hjoin_Icc hx2) (feedbackPreorder_refl _)
  · rw [feedbackGammaEntryR_def, feedbackGammaEntryR_def,
      dite_eq_right_of_eq_false (eq_false hij), dite_eq_right_of_eq_false (eq_false hij)]

end MonotonicityAndCoupling


end Papers.arxiv_2507_11263
