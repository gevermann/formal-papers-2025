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

public import Papers.arxiv_2507_11263.Gamma

/-!
# Finite-Horizon Visit Counts and Discrete Visit-Count Measures

Coupling preorder, finite-horizon visit-tail probabilities, and genuine discrete probability
distributions for the number of service visits $N_{i,j}^{(x)}$ before absorption or killing in
Taylor and Wang, *Strategic Customer Behavior in an M/M/1 Feedback Queue with General Payoffs*
(`arXiv:2507.11263`), Section 3:

  1. **Coupling preorder and one-step operators** (`FeedbackPreorder`,
  `sum_feedbackTransProbNWith_mul`):
   establishes the state monotonicity preorder $a \preceq b$ ($a.\mathrm{pos} \le b.\mathrm{pos}$
   and $a.\mathrm{total} - a.\mathrm{pos} \le b.\mathrm{total} - b.\mathrm{pos}$) and single-step
   expectation identities for $P_\alpha^{(M, x)}$.
2. **Visit-count distributions and expectation identity** (`visitTailProbWith`,
   `visitTailProbN`, `feedbackVisitCountPMF`, `feedbackVisitCountMeasureN`,
   `tsum_mul_feedbackVisitCountPMF_eq_visitSum`): constructs the discrete `PMF ℕ` and Borel
   `Measure ℝ` of $N_{i,j}^{(x)}$ and proves its expectation equals
   $((I - P_\alpha^{(x)})^{-1} \bm{d})_{i,j}$.

## Main declarations

- `Papers.arxiv_2507_11263.FeedbackPreorder`, `Papers.arxiv_2507_11263.visitTailProbWith`,
  `Papers.arxiv_2507_11263.visitTailProbN`.
- `Papers.arxiv_2507_11263.feedbackVisitCountPMF`,
  `Papers.arxiv_2507_11263.feedbackVisitCountMeasureN`,
  `Papers.arxiv_2507_11263.tsum_mul_feedbackVisitCountPMF_eq_visitSum`.

## Source correspondence

- Section 3: equation `\label{eq:d}` (line 239) and visit-count random
  variables $N_{i,j}^{(x)}$ (line 268).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix Topology

namespace Papers.arxiv_2507_11263


section CouplingAndVisitCount

/-- Monotonicity preorder on transient states: `a ≼ b` iff the tagged customer is at a weakly
earlier queue position (`a.pos ≤ b.pos`) and has at most as many customers behind her
(`a.total - a.pos ≤ b.total - b.pos`). -/
def FeedbackPreorder {M : ℕ} (a b : FeedbackTransient M) : Prop :=
  a.pos ≤ b.pos ∧ a.total - a.pos ≤ b.total - b.pos

lemma feedbackPreorder_def {M : ℕ} (a b : FeedbackTransient M) :
    FeedbackPreorder a b ↔ a.pos ≤ b.pos ∧ a.total - a.pos ≤ b.total - b.pos := Iff.rfl

@[simp]
lemma feedbackPreorder_refl {M : ℕ} (a : FeedbackTransient M) : FeedbackPreorder a a :=
  ⟨le_rfl, le_rfl⟩

lemma feedbackPreorder_trans {M : ℕ} {a b c : FeedbackTransient M}
    (hab : FeedbackPreorder a b) (hbc : FeedbackPreorder b c) : FeedbackPreorder a c :=
  ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩

lemma feedbackPreorder_total_le {M : ℕ} {a b : FeedbackTransient M}
    (hab : FeedbackPreorder a b) : a.total ≤ b.total := by
  have := a.pos_le; have := b.pos_le; have := hab.1; have := hab.2; omega

/-- Single-step action of `feedbackTransProbNWith` on any vector `v : FeedbackTransient M → ℝ`. -/
lemma sum_feedbackTransProbNWith_mul {M : ℕ} (lam mu q alpha x : ℝ)
    (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0)
    (v : FeedbackTransient M → ℝ) (s : FeedbackTransient M) :
    (∑ s' : FeedbackTransient M, feedbackTransProbNWith M lam mu q alpha x s s' * v s') =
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
  simp only [feedbackTransProbNWith_def, add_mul, Finset.sum_add_distrib]
  have hA1 := sum_arr_ite_mul_feedback lam mu alpha x v hjoin s
  have hA2 := sum_ite_mul_of_mem_feedback
    (fun s' : FeedbackTransient M ↦ s'.pos = s.pos ∧ s'.total = s.total)
    (lam * (1 - feedbackJoinProb x (s.total + 1 : ℤ)) / (lam + mu + alpha)) v s ⟨rfl, rfl⟩
    (fun b ⟨h1, h2⟩ ↦ FeedbackTransient.ext h1 h2)
  rw [hA1, hA2]
  by_cases h1 : s.pos = 1
  · simp only [eq_true h1, ↓reduceIte, ↓reduceDIte]
    have hS := sum_ite_mul_of_mem_feedback
      (fun s' : FeedbackTransient M ↦ s'.pos = s.total ∧ s'.total = s.total)
      (mu * (1 - q) / (lam + mu + alpha)) v
      ⟨s.total, s.total, s.pos_ge.trans s.pos_le, le_rfl, s.total_le⟩ ⟨rfl, rfl⟩
      (fun b ⟨h1', h2'⟩ ↦ FeedbackTransient.ext h1' h2')
    rw [hS]; ring
  · have hp2 : 2 ≤ s.pos := by have := s.pos_ge; omega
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
    simp only [eq_false h1, ↓reduceIte, ↓reduceDIte, add_mul, Finset.sum_add_distrib]
    rw [hs1, hs2]; ring

/-- Single-step action of `feedbackTransProbRWith` on any vector `v : FeedbackTransient M → ℝ`. -/
lemma sum_feedbackTransProbRWith_mul {M : ℕ} (lam mu q alpha x : ℝ)
    (hjoin : feedbackJoinProb x (M + 1 : ℤ) = 0)
    (v : FeedbackTransient M → ℝ) (s : FeedbackTransient M) :
    (∑ s' : FeedbackTransient M, feedbackTransProbRWith M lam mu q alpha x s s' * v s') =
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
  simp only [feedbackTransProbRWith_def, add_mul, Finset.sum_add_distrib]
  have hA1 := sum_arr_ite_mul_feedback lam mu alpha x v hjoin s
  have hA2 := sum_ite_mul_of_mem_feedback
    (fun s' : FeedbackTransient M ↦ s'.pos = s.pos ∧ s'.total = s.total)
    (lam * (1 - feedbackJoinProb x (s.total + 1 : ℤ)) / (lam + mu + alpha)) v s ⟨rfl, rfl⟩
    (fun b ⟨h1, h2⟩ ↦ FeedbackTransient.ext h1 h2)
  rw [hA1, hA2]
  by_cases h1 : s.pos = 1
  · simp only [eq_true h1, ↓reduceIte, ↓reduceDIte]
    have hS := sum_ite_mul_of_mem_feedback
      (fun s' : FeedbackTransient M ↦ s'.pos = s.total ∧ s'.total = s.total)
      (mu * (1 - q) / (lam + mu + alpha)) v
      ⟨s.total, s.total, s.pos_ge.trans s.pos_le, le_rfl, s.total_le⟩ ⟨rfl, rfl⟩
      (fun b ⟨h1', h2'⟩ ↦ FeedbackTransient.ext h1' h2')
    rw [hS]; ring
  · have hp2 : 2 ≤ s.pos := by have := s.pos_ge; omega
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
    simp only [eq_false h1, ↓reduceIte, ↓reduceDIte, add_mul, Finset.sum_add_distrib]
    rw [hs1, hs2]; ring

/-- Parametric finite-horizon upper-tail probability $\mathbb{P}_s(\text{visits to } \{1\}
\text{ in } n \text{ steps} \ge k)$ for any substochastic matrix `P` on `FeedbackTransient M`. -/
def visitTailProbWith {M : ℕ} (P : Matrix (FeedbackTransient M) (FeedbackTransient M) ℝ) :
    ℕ → ℕ → FeedbackTransient M → ℝ
  | 0, 0, _ => 1
  | 0, _ + 1, _ => 0
  | _ + 1, 0, _ => 1
  | n + 1, k + 1, s =>
    if s.pos = 1 ∧ k = 0 then 1
    else ∑ s' : FeedbackTransient M,
      P s s' * visitTailProbWith P n (if s.pos = 1 then k else k + 1) s'

@[simp]
lemma visitTailProbWith_zero_eq {M : ℕ} (P : Matrix (FeedbackTransient M) (FeedbackTransient M) ℝ)
    (n : ℕ) (s : FeedbackTransient M) : visitTailProbWith P n 0 s = 1 := by cases n <;> rfl

@[simp]
lemma visitTailProbWith_zero_succ {M : ℕ} (P : Matrix (FeedbackTransient M) (FeedbackTransient M) ℝ)
    (k : ℕ) (s : FeedbackTransient M) : visitTailProbWith P 0 (k + 1) s = 0 := rfl

lemma visitTailProbWith_succ_succ {M : ℕ} (P : Matrix (FeedbackTransient M) (FeedbackTransient M) ℝ)
    (n k : ℕ) (s : FeedbackTransient M) :
    visitTailProbWith P (n + 1) (k + 1) s =
      if s.pos = 1 ∧ k = 0 then 1
      else ∑ s' : FeedbackTransient M,
        P s s' * visitTailProbWith P n (if s.pos = 1 then k else k + 1) s' := rfl

lemma visitTailProbWith_eq_zero_of_lt {M : ℕ}
    (P : Matrix (FeedbackTransient M) (FeedbackTransient M) ℝ) {n k : ℕ}
    (hnk : n < k) (s : FeedbackTransient M) : visitTailProbWith P n k s = 0 := by
  induction n generalizing k s with
  | zero => cases k with | zero => omega | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      dsimp only [visitTailProbWith]
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
      refine Finset.sum_eq_zero fun s' _ ↦ ?_
      by_cases hs1 : s.pos = 1
      · simp only [eq_true hs1, ↓reduceIte]; rw [ih (by omega) s', mul_zero]
      · simp only [eq_false hs1, ↓reduceIte]; rw [ih (by omega) s', mul_zero]

lemma visitTailProbWith_nonneg {M : ℕ} {P : Matrix (FeedbackTransient M) (FeedbackTransient M) ℝ}
    (hP : ∀ s s', 0 ≤ P s s') (n k : ℕ) (s : FeedbackTransient M) :
    0 ≤ visitTailProbWith P n k s := by
  induction n generalizing k s with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      dsimp only [visitTailProbWith]
      by_cases h1 : s.pos = 1 ∧ k = 0
      · simp [h1]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim)]
        exact Finset.sum_nonneg fun s' _ ↦ mul_nonneg (hP s s') (ih _ s')

lemma visitTailProbWith_le_one {M : ℕ} {P : Matrix (FeedbackTransient M) (FeedbackTransient M) ℝ}
    (hP : P.IsRowSubstochastic) (n k : ℕ) (s : FeedbackTransient M) :
    visitTailProbWith P n k s ≤ 1 := by
  induction n generalizing k s with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      dsimp only [visitTailProbWith]
      by_cases h1 : s.pos = 1 ∧ k = 0
      · simp [h1]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim)]
        calc (∑ s', P s s' * visitTailProbWith P n _ s')
            ≤ ∑ s', P s s' * 1 :=
              Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (ih _ s') (hP.nonneg s s')
          _ = ∑ s', P s s' := by simp
          _ ≤ 1 := hP.rowSum_le_one s

lemma visitTailProbWith_mono_steps {M : ℕ}
    {P : Matrix (FeedbackTransient M) (FeedbackTransient M) ℝ}
    (hP : ∀ s s', 0 ≤ P s s') (n k : ℕ) (s : FeedbackTransient M) :
    visitTailProbWith P n k s ≤ visitTailProbWith P (n + 1) k s := by
  induction n generalizing k s with
  | zero =>
    cases k with
    | zero => simp
    | succ k => exact visitTailProbWith_nonneg hP 1 (k + 1) s
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      dsimp only [visitTailProbWith]
      by_cases h1 : s.pos = 1 ∧ k = 0
      · simp [h1]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim)]
        exact Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (ih _ s') (hP s s')

lemma visitTailProbWith_anti_k {M : ℕ}
    {P : Matrix (FeedbackTransient M) (FeedbackTransient M) ℝ}
    (hP : P.IsRowSubstochastic) (n k : ℕ) (s : FeedbackTransient M) :
    visitTailProbWith P n (k + 1) s ≤ visitTailProbWith P n k s := by
  induction n generalizing k s with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [visitTailProbWith_zero_eq]
      exact visitTailProbWith_le_one hP (n + 1) 1 s
    | succ k =>
      have hhi := visitTailProbWith_le_one hP (n + 1) (k + 2) s
      dsimp only [visitTailProbWith]
      have hne : ¬ (s.pos = 1 ∧ k + 1 = 0) := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)]
      by_cases hs1 : s.pos = 1
      · by_cases hk0 : k = 0
        · have ht : s.pos = 1 ∧ k = 0 := ⟨hs1, hk0⟩
          rw [ite_eq_left_iff.mpr (fun h ↦ (h ht).elim)]
          dsimp only [visitTailProbWith] at hhi
          rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)] at hhi
          exact hhi
        · have hne' : ¬ (s.pos = 1 ∧ k = 0) := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ (hne' h).elim)]
          simp only [eq_true hs1, ↓reduceIte]
          exact Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (ih k s') (hP.nonneg s s')
      · have hne' : ¬ (s.pos = 1 ∧ k = 0) := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ (hne' h).elim)]
        simp only [eq_false hs1, ↓reduceIte]
        exact Finset.sum_le_sum fun s' _ ↦
          mul_le_mul_of_nonneg_left (ih (k + 1) s') (hP.nonneg s s')

lemma sum_visitTailProbWith_eq_sum_pow {M : ℕ}
    (P : Matrix (FeedbackTransient M) (FeedbackTransient M) ℝ)
    (n : ℕ) (s : FeedbackTransient M) :
    (∑ k ∈ Finset.Icc 1 n, visitTailProbWith P n k s) =
      ∑ m ∈ Finset.range n, ((P ^ m) *ᵥ feedbackPosOneIndicator M) s := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ', pow_zero, Matrix.one_mulVec]
    have hsplit : Finset.Icc 1 (n + 1) = insert 1 (Finset.Icc 2 (n + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIcc : Finset.Icc 2 (n + 1) = (Finset.Icc 1 n).image (· + 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_image]
      exact ⟨fun ⟨h2, hn⟩ ↦ ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩,
        fun ⟨j, ⟨hj1, hjn⟩, heq⟩ ↦ ⟨by omega, by omega⟩⟩
    rw [hsplit, Finset.sum_insert (by simp), hIcc,
      Finset.sum_image (fun a _ b _ h ↦ Nat.succ_inj.mp h)]
    have hsum_pow : (∑ m ∈ Finset.range n, ((P ^ (m + 1)) *ᵥ feedbackPosOneIndicator M) s) =
        ∑ s' : FeedbackTransient M, P s s' *
          ∑ m ∈ Finset.range n, ((P ^ m) *ᵥ feedbackPosOneIndicator M) s' := by
      have hstep : ∀ m : ℕ, ((P ^ (m + 1)) *ᵥ feedbackPosOneIndicator M) s =
          ∑ s', P s s' * ((P ^ m) *ᵥ feedbackPosOneIndicator M) s' := fun m ↦ by
        rw [pow_succ', ← Matrix.mulVec_mulVec]; rfl
      simp_rw [hstep, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hsum_pow]
    by_cases hs1 : s.pos = 1
    · have h1 : visitTailProbWith P (n + 1) 1 s = 1 := by
        dsimp only [visitTailProbWith]; simp [hs1]
      have hd : feedbackPosOneIndicator M s = 1 := feedbackPosOneIndicator_of_pos_eq_one hs1
      have hrest : (∑ k ∈ Finset.Icc 1 n, visitTailProbWith P (n + 1) (k + 1) s) =
          ∑ s' : FeedbackTransient M, P s s' *
            ∑ k ∈ Finset.Icc 1 n, visitTailProbWith P n k s' := by
        have hterm : ∀ k ∈ Finset.Icc 1 n,
            visitTailProbWith P (n + 1) (k + 1) s =
              ∑ s' : FeedbackTransient M, P s s' * visitTailProbWith P n k s' := by
          intro k hk
          have hk0 : k ≠ 0 := by rw [Finset.mem_Icc] at hk; omega
          dsimp only [visitTailProbWith]
          simp [hs1, hk0]
        rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
        exact Finset.sum_congr rfl fun s' _ ↦ (Finset.mul_sum _ _ _).symm
      rw [h1, hd, hrest]
      simp_rw [ih]
      ring
    · have hd : feedbackPosOneIndicator M s = 0 := feedbackPosOneIndicator_of_pos_ne_one hs1
      have h1 : visitTailProbWith P (n + 1) 1 s =
          ∑ s' : FeedbackTransient M, P s s' * visitTailProbWith P n 1 s' := by
        dsimp only [visitTailProbWith]; simp [hs1]
      have hrest : (∑ k ∈ Finset.Icc 1 n, visitTailProbWith P (n + 1) (k + 1) s) =
          ∑ s' : FeedbackTransient M, P s s' *
            ∑ k ∈ Finset.Icc 1 n, visitTailProbWith P n (k + 1) s' := by
        have hterm : ∀ k ∈ Finset.Icc 1 n,
            visitTailProbWith P (n + 1) (k + 1) s =
              ∑ s' : FeedbackTransient M, P s s' * visitTailProbWith P n (k + 1) s' := by
          intro k _
          dsimp only [visitTailProbWith]
          simp [hs1]
        rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
        exact Finset.sum_congr rfl fun s' _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hd, h1, hrest, add_zero]
      have hreidx : ∀ s' : FeedbackTransient M,
          visitTailProbWith P n 1 s' + ∑ k ∈ Finset.Icc 1 n, visitTailProbWith P n (k + 1) s' =
          ∑ k ∈ Finset.Icc 1 n, visitTailProbWith P n k s' := by
        intro s'
        rw [← Finset.sum_image (f := fun k ↦ visitTailProbWith P n k s')
            (fun a _ b _ h ↦ Nat.succ_inj.mp h), ← hIcc]
        have hdrop : ∑ k ∈ Finset.Icc 2 (n + 1), visitTailProbWith P n k s' =
            ∑ k ∈ Finset.Icc 2 n, visitTailProbWith P n k s' := by
          by_cases hn0 : n = 0
          · subst hn0; simp
          · have hsplit2 : Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsplit2, Finset.sum_insert (by simp),
              visitTailProbWith_eq_zero_of_lt P (Nat.lt_succ_self n) s', zero_add]
        rw [hdrop]
        by_cases hn0 : n = 0
        · subst hn0; simp
        · have hsplit1 : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit1, Finset.sum_insert (by simp)]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      rw [← mul_add, hreidx s', ih s']

/-- Specialization of `visitTailProbWith` to the $N$-case matrix `feedbackTransProbNWith`. -/
def visitTailProbN (M : ℕ) (lam mu q alpha x : ℝ) : ℕ → ℕ → FeedbackTransient M → ℝ :=
  visitTailProbWith (feedbackTransProbNWith M lam mu q alpha x)

lemma visitTailProbN_def (M : ℕ) (lam mu q alpha x : ℝ) (n k : ℕ) (s : FeedbackTransient M) :
    visitTailProbN M lam mu q alpha x n k s =
      visitTailProbWith (feedbackTransProbNWith M lam mu q alpha x) n k s := rfl

/-- Infinite-horizon upper-tail probability $\mathbb{P}_s(N_{i,j}^{(x)} \ge k)$ for the total
number of visits to service states $(1, \ell)$ before absorption or killing. -/
def feedbackVisitTailN (lam mu q alpha x : ℝ) (s : FeedbackTransient (feedbackCutoff x))
    (k : ℕ) : ℝ :=
  ⨆ n : ℕ, visitTailProbN (feedbackCutoff x) lam mu q alpha x n k s

lemma feedbackVisitTailN_def (lam mu q alpha x : ℝ)
    (s : FeedbackTransient (feedbackCutoff x)) (k : ℕ) :
    feedbackVisitTailN lam mu q alpha x s k =
      ⨆ n : ℕ, visitTailProbN (feedbackCutoff x) lam mu q alpha x n k s := rfl

lemma tendsto_visitTailProbN_feedbackVisitTailN {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha) (hx : 0 ≤ x)
    (s : FeedbackTransient (feedbackCutoff x)) (k : ℕ) :
    Tendsto (fun n ↦ visitTailProbN (feedbackCutoff x) lam mu q alpha x n k s) atTop
      (𝓝 (feedbackVisitTailN lam mu q alpha x s k)) := by
  have hP := isRowSubstochastic_feedbackTransProbNWith hlam hmu hq0 hq1 hα
    (feedbackJoinProb_add_one_eq_zero_of_le hx le_rfl)
  exact tendsto_atTop_ciSup
    (monotone_nat_of_le_succ fun n ↦ visitTailProbWith_mono_steps hP.nonneg n k s)
    ⟨1, Set.forall_mem_range.2 fun n ↦ visitTailProbWith_le_one hP n k s⟩

lemma feedbackVisitTailN_zero {lam mu q alpha x : ℝ}
    (s : FeedbackTransient (feedbackCutoff x)) :
    feedbackVisitTailN lam mu q alpha x s 0 = 1 := by
  simp [feedbackVisitTailN_def, visitTailProbN]

lemma feedbackVisitTailN_nonneg {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha) (hx : 0 ≤ x)
    (s : FeedbackTransient (feedbackCutoff x)) (k : ℕ) :
    0 ≤ feedbackVisitTailN lam mu q alpha x s k := by
  have hP := isRowSubstochastic_feedbackTransProbNWith hlam hmu hq0 hq1 hα
    (feedbackJoinProb_add_one_eq_zero_of_le hx le_rfl)
  exact le_ciSup_of_le ⟨1, Set.forall_mem_range.2 fun n ↦ visitTailProbWith_le_one hP n k s⟩ 0
    (visitTailProbWith_nonneg hP.nonneg 0 k s)

lemma feedbackVisitTailN_le_one {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha) (hx : 0 ≤ x)
    (s : FeedbackTransient (feedbackCutoff x)) (k : ℕ) :
    feedbackVisitTailN lam mu q alpha x s k ≤ 1 := by
  have hP := isRowSubstochastic_feedbackTransProbNWith hlam hmu hq0 hq1 hα
    (feedbackJoinProb_add_one_eq_zero_of_le hx le_rfl)
  exact ciSup_le fun n ↦ visitTailProbWith_le_one hP n k s

lemma feedbackVisitTailN_anti {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha) (hx : 0 ≤ x)
    (s : FeedbackTransient (feedbackCutoff x)) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    feedbackVisitTailN lam mu q alpha x s k₂ ≤ feedbackVisitTailN lam mu q alpha x s k₁ := by
  have hP := isRowSubstochastic_feedbackTransProbNWith hlam hmu hq0 hq1 hα
    (feedbackJoinProb_add_one_eq_zero_of_le hx le_rfl)
  refine le_of_tendsto_of_tendsto
    (tendsto_visitTailProbN_feedbackVisitTailN hlam hmu hq0 hq1 hα hx s k₂)
    (tendsto_visitTailProbN_feedbackVisitTailN hlam hmu hq0 hq1 hα hx s k₁)
    (Eventually.of_forall fun n ↦ ?_)
  exact antitone_nat_of_succ_le
    (f := fun j ↦ visitTailProbN (feedbackCutoff x) lam mu q alpha x n j s)
    (fun j ↦ visitTailProbWith_anti_k hP n j s) hk

lemma hasSum_mulVec_of_perronRoot_lt_one {M : ℕ}
    {P : Matrix (FeedbackTransient M) (FeedbackTransient M) ℝ}
    (hρ : P.perronRoot < 1) (d : FeedbackTransient M → ℝ) (s : FeedbackTransient M) :
    HasSum (fun m : ℕ ↦ ((P ^ m) *ᵥ d) s) ((((1 : Matrix _ _ ℝ) - P)⁻¹ *ᵥ d) s) := by
  have hsum_P := Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one hρ
  let act : Matrix (FeedbackTransient M) (FeedbackTransient M) ℝ →+ ℝ :=
    ⟨⟨fun A ↦ (A *ᵥ d) s, by simp⟩, fun A B ↦ by simp [Matrix.add_mulVec]⟩
  have hcont : Continuous act := by
    change Continuous (fun A : Matrix (FeedbackTransient M) (FeedbackTransient M) ℝ ↦
      ∑ u, A s u * d u)
    exact continuous_finsetSum _ fun u _ ↦ (continuous_apply_apply s u).mul continuous_const
  exact (hsum_P.map act hcont).congr_fun fun _ ↦ rfl

private lemma tendsto_finset_sum_real {α : Type*} (u : Finset α) {f : α → ℕ → ℝ} {g : α → ℝ}
    (h : ∀ a ∈ u, Tendsto (f a) atTop (𝓝 (g a))) :
    Tendsto (fun n ↦ ∑ a ∈ u, f a n) atTop (𝓝 (∑ a ∈ u, g a)) := by
  classical
  induction u using Finset.cons_induction with
  | empty => simp
  | cons a u' ha ih =>
    simp only [Finset.sum_cons]
    exact (h a (Finset.mem_cons_self a u')).add
      (ih fun b hb ↦ h b (Finset.mem_cons_of_mem hb))

lemma sum_feedbackVisitTailN_eq_visitSum {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha) (hx : 0 ≤ x)
    (s : FeedbackTransient (feedbackCutoff x)) :
    HasSum (fun k : ℕ ↦ feedbackVisitTailN lam mu q alpha x s (k + 1))
      ((((1 : Matrix _ _ ℝ) - feedbackTransProbN lam mu q alpha x)⁻¹ *ᵥ
        feedbackPosOneIndicator (feedbackCutoff x)) s) := by
  let P := feedbackTransProbN lam mu q alpha x
  let d := feedbackPosOneIndicator (feedbackCutoff x)
  let S : ℝ := (((1 : Matrix _ _ ℝ) - P)⁻¹ *ᵥ d) s
  have hρ := perronRoot_feedbackTransProbN_lt_one hlam hmu hq0 hq1 hα hx
  have hP_sub := isRowSubstochastic_feedbackTransProbNWith hlam hmu hq0.le hq1 hα
    (feedbackJoinProb_add_one_eq_zero_of_le hx le_rfl)
  have hP_nn : ∀ u v, 0 ≤ P u v := feedbackTransProbN_nonneg hlam hmu.le hq0.le hq1 hα
  have hd_nn : ∀ u, 0 ≤ d u := fun u ↦ by
    change 0 ≤ feedbackPosOneIndicator (feedbackCutoff x) u
    rw [feedbackPosOneIndicator_def]; split_ifs <;> positivity
  have hvec_hasSum : HasSum (fun m : ℕ ↦ (P ^ m *ᵥ d) s) S :=
    hasSum_mulVec_of_perronRoot_lt_one hρ d s
  have hvec_nn : ∀ m : ℕ, 0 ≤ (P ^ m *ᵥ d) s := fun m ↦ by
    change 0 ≤ ∑ u, (P ^ m) s u * d u
    exact Finset.sum_nonneg fun u _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hP_nn m s u) (hd_nn u)
  have hvec_sum_le : ∀ N : ℕ, (∑ m ∈ Finset.range N, (P ^ m *ᵥ d) s) ≤ S := fun N ↦ by
    rw [← hvec_hasSum.tsum_eq]
    exact hvec_hasSum.summable.sum_le_tsum (Finset.range N) fun m _ ↦ hvec_nn m
  have hK_le : ∀ K : ℕ, (∑ k ∈ Finset.range K, feedbackVisitTailN lam mu q alpha x s (k + 1)) ≤
      S := by
    intro K
    have htend := tendsto_finset_sum_real (Finset.range K) fun k _ ↦
      tendsto_visitTailProbN_feedbackVisitTailN hlam hmu hq0.le hq1 hα hx s (k + 1)
    refine le_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
    have hn_le : (∑ k ∈ Finset.range K,
        visitTailProbN (feedbackCutoff x) lam mu q alpha x n (k + 1) s) ≤
        ∑ k ∈ Finset.Icc 1 (max K n),
          visitTailProbN (feedbackCutoff x) lam mu q alpha x (max K n) k s := by
      have hreidx : (∑ k ∈ Finset.range K,
          visitTailProbN (feedbackCutoff x) lam mu q alpha x n (k + 1) s) =
          ∑ j ∈ Finset.Icc 1 K,
            visitTailProbN (feedbackCutoff x) lam mu q alpha x n j s := by
        symm
        refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
        · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
        · intro k hk; rw [Finset.mem_range] at hk
          exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj; rw [Finset.mem_Icc] at hj; rw [Nat.sub_add_cancel hj.1]
      rw [hreidx]
      refine (Finset.sum_le_sum fun j _ ↦ monotone_nat_of_le_succ (fun r ↦
        visitTailProbWith_mono_steps hP_sub.nonneg r j s) (le_max_right K n)).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right (le_max_left K n)) fun j _ _ ↦
          visitTailProbWith_nonneg hP_sub.nonneg (max K n) j s
    have hpow := sum_visitTailProbWith_eq_sum_pow
      (feedbackTransProbNWith (feedbackCutoff x) lam mu q alpha x) (max K n) s
    rw [feedbackTransProbNWith_cutoff] at hpow
    exact hn_le.trans (hpow.trans_le (hvec_sum_le (max K n)))
  have hsummable : Summable (fun k : ℕ ↦ feedbackVisitTailN lam mu q alpha x s (k + 1)) :=
    summable_of_sum_range_le
      (fun k ↦ feedbackVisitTailN_nonneg hlam hmu hq0.le hq1 hα hx s (k + 1)) hK_le
  have hS_le : S ≤ ∑' k : ℕ, feedbackVisitTailN lam mu q alpha x s (k + 1) := by
    refine le_of_tendsto hvec_hasSum.tendsto_sum_nat (Eventually.of_forall fun n ↦ ?_)
    have hpow := (sum_visitTailProbWith_eq_sum_pow
      (feedbackTransProbNWith (feedbackCutoff x) lam mu q alpha x) n s).symm
    rw [feedbackTransProbNWith_cutoff] at hpow
    change (∑ m ∈ Finset.range n, (P ^ m *ᵥ d) s) ≤ _
    rw [hpow]
    have hreidx : (∑ k ∈ Finset.Icc 1 n,
        visitTailProbN (feedbackCutoff x) lam mu q alpha x n k s) =
        ∑ k ∈ Finset.range n,
          visitTailProbN (feedbackCutoff x) lam mu q alpha x n (k + 1) s := by
      refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
      · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
      · intro k hk; rw [Finset.mem_range] at hk
        exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [Nat.sub_add_cancel hj.1]
    change (∑ k ∈ Finset.Icc 1 n,
        visitTailProbN (feedbackCutoff x) lam mu q alpha x n k s) ≤ _
    rw [hreidx]
    refine (Finset.sum_le_sum fun k _ ↦ le_ciSup
      ⟨1, Set.forall_mem_range.2 fun r ↦ visitTailProbWith_le_one hP_sub r (k + 1) s⟩ n).trans ?_
    exact hsummable.sum_le_tsum (Finset.range n) fun k _ ↦
      feedbackVisitTailN_nonneg hlam hmu hq0.le hq1 hα hx s (k + 1)
  have htsum_eq : (∑' k : ℕ, feedbackVisitTailN lam mu q alpha x s (k + 1)) = S :=
    le_antisymm (hsummable.tsum_le_of_sum_range_le hK_le) hS_le
  simpa [htsum_eq] using hsummable.hasSum

/-- Genuine `PMF ℕ` of the total number of visits $N_{i,j}^{(x)}$ to service states $(1, \ell)$
before absorption or killing. -/
def feedbackVisitCountPMF {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha) (hx : 0 ≤ x)
    (s : FeedbackTransient (feedbackCutoff x)) : PMF ℕ :=
  ⟨fun k ↦ ENNReal.ofReal
      (feedbackVisitTailN lam mu q alpha x s k - feedbackVisitTailN lam mu q alpha x s (k + 1)),
    by
      have htend0 : Tendsto (fun k : ℕ ↦ feedbackVisitTailN lam mu q alpha x s k) atTop (𝓝 0) :=
        (tendsto_add_atTop_iff_nat 1).mp
          (sum_feedbackVisitTailN_eq_visitSum hlam hmu hq0 hq1 hα hx s).summable.tendsto_atTop_zero
      have hdiff_nn : ∀ k : ℕ,
          0 ≤ feedbackVisitTailN lam mu q alpha x s k -
            feedbackVisitTailN lam mu q alpha x s (k + 1) := fun k ↦
        sub_nonneg.mpr (feedbackVisitTailN_anti hlam hmu hq0.le hq1 hα hx s (Nat.le_succ k))
      have hpart : ∀ K : ℕ, (∑ k ∈ Finset.range K, ENNReal.ofReal
          (feedbackVisitTailN lam mu q alpha x s k -
            feedbackVisitTailN lam mu q alpha x s (k + 1))) =
          ENNReal.ofReal (1 - feedbackVisitTailN lam mu q alpha x s K) := fun K ↦ by
        rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hdiff_nn k]
        congr 1
        induction K with
        | zero => simp [feedbackVisitTailN_zero]
        | succ K ih => rw [Finset.sum_range_succ, ih]; ring
      have htend1 : Tendsto (fun K : ℕ ↦
          ∑ k ∈ Finset.range K, ENNReal.ofReal
            (feedbackVisitTailN lam mu q alpha x s k -
              feedbackVisitTailN lam mu q alpha x s (k + 1))) atTop (𝓝 1) := by
        simp_rw [hpart]
        have hsub : Tendsto (fun K : ℕ ↦ 1 - feedbackVisitTailN lam mu q alpha x s K)
            atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub htend0
        simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 1).comp hsub
      exact (tendsto_nhds_unique (ENNReal.tendsto_nat_tsum _) htend1) ▸
        CompleteLattice.summable.hasSum⟩

lemma feedbackVisitCountPMF_apply {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha) (hx : 0 ≤ x)
    (s : FeedbackTransient (feedbackCutoff x)) (k : ℕ) :
    feedbackVisitCountPMF hlam hmu hq0 hq1 hα hx s k =
      ENNReal.ofReal (feedbackVisitTailN lam mu q alpha x s k -
        feedbackVisitTailN lam mu q alpha x s (k + 1)) := rfl

lemma feedbackVisitCountPMF_toMeasure_Ici {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha) (hx : 0 ≤ x)
    (s : FeedbackTransient (feedbackCutoff x)) (k : ℕ) :
    (feedbackVisitCountPMF hlam hmu hq0 hq1 hα hx s).toMeasure (Set.Ici k) =
      ENNReal.ofReal (feedbackVisitTailN lam mu q alpha x s k) := by
  let μ := (feedbackVisitCountPMF hlam hmu hq0 hq1 hα hx s).toMeasure
  have hcompl : (Finset.range k : Set ℕ)ᶜ = Set.Ici k := by
    ext j; simp [Set.mem_Ici]
  have htele : ∀ K : ℕ, (∑ j ∈ Finset.range K,
      (feedbackVisitTailN lam mu q alpha x s j -
        feedbackVisitTailN lam mu q alpha x s (j + 1))) =
      1 - feedbackVisitTailN lam mu q alpha x s K := fun K ↦ by
    induction K with
    | zero => simp [feedbackVisitTailN_zero]
    | succ K ih => rw [Finset.sum_range_succ, ih]; ring
  have hrange : μ (Finset.range k : Set ℕ) =
      ENNReal.ofReal (1 - feedbackVisitTailN lam mu q alpha x s k) := by
    rw [PMF.toMeasure_apply_finset]
    simp_rw [feedbackVisitCountPMF_apply]
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ sub_nonneg.mpr
      (feedbackVisitTailN_anti hlam hmu hq0.le hq1 hα hx s (Nat.le_succ j)), htele k]
  have hk0 := feedbackVisitTailN_nonneg hlam hmu hq0.le hq1 hα hx s k
  have hk1 := feedbackVisitTailN_le_one hlam hmu hq0.le hq1 hα hx s k
  rw [← hcompl, measure_compl (Finset.finite_toSet _).measurableSet (measure_ne_top μ _),
    measure_univ, hrange]
  have hadd : ENNReal.ofReal (1 - feedbackVisitTailN lam mu q alpha x s k) +
      ENNReal.ofReal (feedbackVisitTailN lam mu q alpha x s k) = 1 := by
    rw [← ENNReal.ofReal_add (by linarith) hk0, sub_add_cancel, ENNReal.ofReal_one]
  rw [← hadd]
  exact ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top

/-- Real-line Borel probability measure of the discrete visit count $N_{i,j}^{(x)}$ pushed forward
along `Nat.cast : ℕ → ℝ`. -/
def feedbackVisitCountMeasureN {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha) (hx : 0 ≤ x)
    (s : FeedbackTransient (feedbackCutoff x)) : Measure ℝ :=
  (feedbackVisitCountPMF hlam hmu hq0 hq1 hα hx s).toMeasure.map Nat.cast

instance instIsProbabilityMeasureFeedbackVisitCountMeasureN {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha) (hx : 0 ≤ x)
    (s : FeedbackTransient (feedbackCutoff x)) :
    IsProbabilityMeasure (feedbackVisitCountMeasureN hlam hmu hq0 hq1 hα hx s) :=
  (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance

/-- Expected value of the visit-count distribution `feedbackVisitCountPMF` equals the resolvent
visit sum $((I - P_\alpha^{(x)})^{-1} \bm{d})_{i,j}$. -/
theorem tsum_mul_feedbackVisitCountPMF_eq_visitSum {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 < q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha) (hx : 0 ≤ x)
    (s : FeedbackTransient (feedbackCutoff x)) :
    (∑' k : ℕ, (k : ℝ) * (feedbackVisitCountPMF hlam hmu hq0 hq1 hα hx s k).toReal) =
      (((1 : Matrix _ _ ℝ) - feedbackTransProbN lam mu q alpha x)⁻¹ *ᵥ
        feedbackPosOneIndicator (feedbackCutoff x)) s := by
  let t := feedbackVisitTailN lam mu q alpha x s
  let S := (((1 : Matrix _ _ ℝ) - feedbackTransProbN lam mu q alpha x)⁻¹ *ᵥ
    feedbackPosOneIndicator (feedbackCutoff x)) s
  have hhas : HasSum (fun k : ℕ ↦ t (k + 1)) S :=
    sum_feedbackVisitTailN_eq_visitSum hlam hmu hq0 hq1 hα hx s
  have hanti : ∀ k, t (k + 1) ≤ t k := fun k ↦
    feedbackVisitTailN_anti hlam hmu hq0.le hq1 hα hx s (Nat.le_succ k)
  have hnn : ∀ k, 0 ≤ t k := fun k ↦
    feedbackVisitTailN_nonneg hlam hmu hq0.le hq1 hα hx s k
  have hp_real : ∀ k : ℕ,
      (feedbackVisitCountPMF hlam hmu hq0 hq1 hα hx s k).toReal = t k - t (k + 1) := fun k ↦
    ENNReal.toReal_ofReal (sub_nonneg.mpr (hanti k))
  simp_rw [hp_real]
  have habel : ∀ K : ℕ, (∑ k ∈ Finset.range (K + 1), (k : ℝ) * (t k - t (k + 1))) =
      (∑ k ∈ Finset.range K, t (k + 1)) - (K : ℝ) * t (K + 1) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      push_cast; ring
  have htend_rem : Tendsto (fun K : ℕ ↦ (K : ℝ) * t (K + 1)) atTop (𝓝 0) := by
    have hblock : Tendsto (fun K : ℕ ↦
        (∑ k ∈ Finset.range (2 * K), t (k + 1)) - ∑ k ∈ Finset.range K, t (k + 1))
        atTop (𝓝 0) := by
      have h2mul : Tendsto (fun K : ℕ ↦ 2 * K) atTop atTop :=
        tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b, fun n hn ↦ by omega⟩
      simpa using (hhas.tendsto_sum_nat.comp h2mul).sub hhas.tendsto_sum_nat
    have hbd : ∀ K : ℕ, (K : ℝ) * t (2 * K + 1) ≤
        (∑ k ∈ Finset.range (2 * K), t (k + 1)) - ∑ k ∈ Finset.range K, t (k + 1) := by
      intro K
      rw [← Finset.sum_Ico_eq_sub _ (by omega : K ≤ 2 * K)]
      calc (K : ℝ) * t (2 * K + 1)
          = ∑ _j ∈ Finset.Ico K (2 * K), t (2 * K + 1) := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
              have : 2 * K - K = K := by omega
              rw [this]
        _ ≤ ∑ j ∈ Finset.Ico K (2 * K), t (j + 1) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              rw [Finset.mem_Ico] at hj
              exact feedbackVisitTailN_anti hlam hmu hq0.le hq1 hα hx s (by omega)
    have h2K : Tendsto (fun K : ℕ ↦ (K : ℝ) * t (2 * K + 1)) atTop (𝓝 0) :=
      squeeze_zero (fun K ↦ mul_nonneg (Nat.cast_nonneg K) (hnn (2 * K + 1))) hbd hblock
    have h2K_shift : Tendsto (fun K : ℕ ↦
        ((K / 2 : ℕ) : ℝ) * t (2 * (K / 2) + 1) + t (K + 1)) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun K : ℕ ↦ K / 2) atTop atTop :=
        tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨2 * b, fun n hn ↦ by omega⟩
      simpa using (h2K.comp hdiv).add hhas.summable.tendsto_atTop_zero
    refine squeeze_zero (fun K ↦ mul_nonneg (Nat.cast_nonneg K) (hnn (K + 1))) (fun K ↦ ?_)
      (by simpa using h2K_shift.const_mul (3 : ℝ))
    rcases le_or_gt K 1 with h1 | hgt
    · interval_cases K
      · linarith [hnn 1]
      · have : (0 : ℝ) ≤ ((1 / 2 : ℕ) : ℝ) * t (2 * (1 / 2) + 1) :=
          mul_nonneg (Nat.cast_nonneg _) (hnn _)
        linarith [hnn 2]
    · have htle : t (K + 1) ≤ t (2 * (K / 2) + 1) :=
        feedbackVisitTailN_anti hlam hmu hq0.le hq1 hα hx s (by omega)
      have hk_le : (K : ℝ) ≤ 3 * ((K / 2 : ℕ) : ℝ) := by
        have : K ≤ 3 * (K / 2) := by omega
        exact_mod_cast this
      calc (K : ℝ) * t (K + 1)
          ≤ (3 * ((K / 2 : ℕ) : ℝ)) * t (K + 1) := mul_le_mul_of_nonneg_right hk_le (hnn _)
        _ ≤ 3 * (((K / 2 : ℕ) : ℝ) * t (2 * (K / 2) + 1)) := by
            nlinarith [mul_le_mul_of_nonneg_left htle (Nat.cast_nonneg (K / 2))]
        _ ≤ 3 * (((K / 2 : ℕ) : ℝ) * t (2 * (K / 2) + 1) + t (K + 1)) := by
            linarith [hnn (K + 1)]
  have htend_sum : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, (k : ℝ) * (t k - t (k + 1)))
      atTop (𝓝 S) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    simp_rw [habel]
    simpa using hhas.tendsto_sum_nat.sub htend_rem
  have hsummable : Summable (fun k : ℕ ↦ (k : ℝ) * (t k - t (k + 1))) :=
    summable_of_sum_range_le (fun k ↦ mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr (hanti k)))
      fun K ↦ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ K))
        fun k _ _ ↦ mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr (hanti k))).trans
        (by
          rw [habel K]
          have hsum_le : (∑ k ∈ Finset.range K, t (k + 1)) ≤ S := by
            rw [← hhas.tsum_eq]
            exact hhas.summable.sum_le_tsum (Finset.range K) fun k _ ↦ hnn (k + 1)
          exact (sub_le_self _ (mul_nonneg (Nat.cast_nonneg K) (hnn (K + 1)))).trans hsum_le)
  exact tendsto_nhds_unique hsummable.hasSum.tendsto_sum_nat htend_sum

end CouplingAndVisitCount

end Papers.arxiv_2507_11263
