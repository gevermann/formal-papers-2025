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
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import TauCeti.Probability.Kernel.Matrix.Basic

import Mathlib.Analysis.Complex.Norm

/-!
# M/M/1 Feedback Queue Model, Threshold Strategies, and QBD Transition Operators

Model foundations for Taylor and Wang, *Strategic Customer Behavior in an M/M/1 Feedback Queue
with General Payoffs* (`arXiv:2507.11263`), covering Sections 2–4 and Appendices A and D:

1. **Threshold strategies** (`feedbackJoinProb`, `feedbackCutoff`, `feedbackFrac`): real-valued
   threshold policy $\mathcal{T}(x)$ joining with probability $1$ at $i \le \lfloor x \rfloor$,
   probability $p = x - \lfloor x \rfloor$ at $i = \lfloor x \rfloor + 1$, and $0$ thereafter.
2. **Triangular state space** (`FeedbackTransient`, `FeedbackState`, `feedbackTriangleEquiv`):
   the transient states $\{(i, j) : 1 \le i \le j \le \lfloor x \rfloor + 1\}$ together with the
   absorbing state $0$ (`none`), ordered lexicographically by $(j, i)$ via
   $j(j - 1)/2 + (i - 1)$.
3. **Substochastic QBD jump matrices** (`feedbackTransProbN`, `feedbackTransProbNC`,
   `feedbackTransProbR`): the killed jump-chain transition matrices $P_\alpha^{(x)}$ (real and
   complex Laplace parameter $\alpha$) and $\widehat{P}_\alpha^{(\lfloor x \rfloor + 1, x)}$,
   verified entrywise against the explicit block-tridiagonal decompositions
   $A_{-1}^{(k)}, A_0^{(k)}, A_1^{(k)}$ and $\widehat{A}_{-1}^{(k)}, \widetilde{A}_0^{(k)}$
   of Appendices A and D.
4. **CTMC generators and discrete jump kernels** (`feedbackGenN`, `feedbackGenR`,
   `feedbackKilledKernelN`, `feedbackKilledKernelR`): conservative Markov generators on
   `FeedbackState`, Poisson uniformization to $P_0^{(x)}$, and canonical `ProbabilityTheory.Kernel`
   instances on `FeedbackState`.

## Main declarations

- `Papers.arxiv_2507_11263.feedbackJoinProb`, `Papers.arxiv_2507_11263.feedbackCutoff`,
  `Papers.arxiv_2507_11263.feedbackFrac`.
- `Papers.arxiv_2507_11263.FeedbackTransient`, `Papers.arxiv_2507_11263.FeedbackState`,
  `Papers.arxiv_2507_11263.feedbackTriangleEquiv`,
  `Papers.arxiv_2507_11263.feedbackPosOneIndicator`,
  `Papers.arxiv_2507_11263.feedbackExitRewardVec`.
- `Papers.arxiv_2507_11263.feedbackTransProbNC`, `Papers.arxiv_2507_11263.feedbackTransProbN`,
  `Papers.arxiv_2507_11263.feedbackTransProbR`, `Papers.arxiv_2507_11263.qbdBlockANegOne`,
  `Papers.arxiv_2507_11263.qbdBlockAZero`, `Papers.arxiv_2507_11263.qbdBlockAOne`,
  `Papers.arxiv_2507_11263.qbdBlockHatANegOne`, `Papers.arxiv_2507_11263.qbdBlockTildeAZero`.
- `Papers.arxiv_2507_11263.feedbackGenN`, `Papers.arxiv_2507_11263.feedbackGenR`,
  `Papers.arxiv_2507_11263.feedbackKilledMatrixN`,
  `Papers.arxiv_2507_11263.feedbackKilledKernelN`,
  `Papers.arxiv_2507_11263.feedbackKilledMatrixR`,
  `Papers.arxiv_2507_11263.feedbackKilledKernelR`.

## Source correspondence

- Section 2: `\label{D1}` (`feedbackJoinProb`).
- Section 3: `\label{eq:state}` (`FeedbackTransient`, `FeedbackState`), `\label{eq:d}`
  (`feedbackTransProbN`, `feedbackPosOneIndicator`, `feedbackExitRewardVec`).
- Section 4: $R$-case transitions and `\label{eq:EPoisson2}`
  (`feedbackTransProbR`).
- Appendices A & D: block-tridiagonal
  identifications `feedbackTransProbN_eq_qbdBlock` and `feedbackTransProbR_eq_qbdBlock`.

## Formalization Notes

- Appendix A, line 986 writes $A_1^{(\lfloor x \rfloor)} = \bm{0}_{\lfloor x \rfloor \times
  (\lfloor x \rfloor + 1)}$ alongside the formula with entries $\lambda p / (\lambda + \mu +
  \alpha)$; the zero identity holds when $x$ is an integer (`qbdBlockAOne_eq_zero_of_natCast`).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2507_11263

/-! ### 1. Threshold Joining Strategies -/

section ThresholdStrategy

/-- Threshold cutoff level $\lfloor x \rfloor_+ + 1$ bounding queue sizes when all other
customers follow threshold $x \ge 0$. -/
def feedbackCutoff (x : ℝ) : ℕ := ⌊x⌋₊ + 1

lemma feedbackCutoff_def (x : ℝ) : feedbackCutoff x = ⌊x⌋₊ + 1 := rfl

@[simp]
lemma feedbackCutoff_pos (x : ℝ) : 0 < feedbackCutoff x := Nat.succ_pos _

lemma feedbackCutoff_mono {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) :
    feedbackCutoff x₁ ≤ feedbackCutoff x₂ :=
  Nat.succ_le_succ (Nat.floor_mono hx)

@[simp, grind =]
lemma feedbackCutoff_natCast (m : ℕ) : feedbackCutoff (m : ℝ) = m + 1 := by
  simp [feedbackCutoff_def]

/-- Fractional part $x - \lfloor x \rfloor_+$, matching $p = x - \lfloor x \rfloor$ for $x \ge 0$.
-/
def feedbackFrac (x : ℝ) : ℝ := x - (⌊x⌋₊ : ℝ)

lemma feedbackFrac_def (x : ℝ) : feedbackFrac x = x - (⌊x⌋₊ : ℝ) := rfl

lemma feedbackFrac_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ feedbackFrac x :=
  sub_nonneg.mpr (Nat.floor_le hx)

lemma feedbackFrac_lt_one (x : ℝ) : feedbackFrac x < 1 := by
  rw [feedbackFrac_def]
  linarith [Nat.lt_floor_add_one x]

@[simp, grind =]
lemma feedbackFrac_natCast (m : ℕ) : feedbackFrac (m : ℝ) = 0 := by
  simp [feedbackFrac_def]

/-- Threshold joining probability function $u^{(x)}(i)$ (Definition 1):
$1$ if $i \le \lfloor x \rfloor$, $x - \lfloor x \rfloor$ if $i = \lfloor x \rfloor + 1$,
and $0$ if $i \ge \lfloor x \rfloor + 2$. -/
def feedbackJoinProb (x : ℝ) (i : ℤ) : ℝ :=
  if i ≤ ⌊x⌋ then 1 else if i = ⌊x⌋ + 1 then x - (⌊x⌋ : ℝ) else 0

lemma feedbackJoinProb_def (x : ℝ) (i : ℤ) :
    feedbackJoinProb x i =
      if i ≤ ⌊x⌋ then 1 else if i = ⌊x⌋ + 1 then x - (⌊x⌋ : ℝ) else 0 := rfl

@[simp, grind =]
lemma feedbackJoinProb_of_le (x : ℝ) {i : ℤ} (hi : i ≤ ⌊x⌋) :
    feedbackJoinProb x i = 1 := by
  simp [feedbackJoinProb_def, hi]

@[simp, grind =]
lemma feedbackJoinProb_floor_add_one (x : ℝ) :
    feedbackJoinProb x (⌊x⌋ + 1) = x - (⌊x⌋ : ℝ) := by
  simp [feedbackJoinProb_def]

@[simp, grind =]
lemma feedbackJoinProb_of_add_two_le (x : ℝ) {i : ℤ} (hi : ⌊x⌋ + 2 ≤ i) :
    feedbackJoinProb x i = 0 := by
  have h1 : ¬ i ≤ ⌊x⌋ := by omega
  have h2 : i ≠ ⌊x⌋ + 1 := by omega
  simp [feedbackJoinProb_def, h1, h2]

lemma feedbackJoinProb_nonneg (x : ℝ) (i : ℤ) : 0 ≤ feedbackJoinProb x i := by
  rw [feedbackJoinProb_def]
  split_ifs
  · exact zero_le_one
  · exact sub_nonneg.mpr (Int.floor_le x)
  · exact le_rfl

lemma feedbackJoinProb_le_one (x : ℝ) (i : ℤ) : feedbackJoinProb x i ≤ 1 := by
  rw [feedbackJoinProb_def]
  split_ifs
  · exact le_rfl
  · linarith [Int.lt_floor_add_one x]
  · exact zero_le_one

/-- For any threshold $x$, $i \mapsto u^{(x)}(i)$ is antitone on $\mathbb{Z}$. -/
theorem feedbackJoinProb_antitone (x : ℝ) : Antitone (feedbackJoinProb x) := by
  intro i₁ i₂ hle
  rw [feedbackJoinProb_def, feedbackJoinProb_def]
  have hlt : x - (⌊x⌋ : ℝ) < 1 := by linarith [Int.lt_floor_add_one x]
  have hnn : 0 ≤ x - (⌊x⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le x)
  by_cases h1 : i₁ ≤ ⌊x⌋ <;> by_cases h2 : i₂ ≤ ⌊x⌋
  · simp [h1, h2]
  · simp only [h1, h2, ↓reduceIte]; split_ifs <;> linarith
  · omega
  · by_cases he1 : i₁ = ⌊x⌋ + 1 <;> by_cases he2 : i₂ = ⌊x⌋ + 1
    · simp [he1, he2]
    · simp [h2, he1, he2]
    · omega
    · simp [h1, h2, he1, he2]

/-- Increasing the threshold $x_1 \le x_2$ increases every joining probability $u^{(x)}(i)$. -/
theorem feedbackJoinProb_monotone_threshold {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) (i : ℤ) :
    feedbackJoinProb x₁ i ≤ feedbackJoinProb x₂ i := by
  have hfl : ⌊x₁⌋ ≤ ⌊x₂⌋ := Int.floor_mono hx
  have hlt1 : x₁ - (⌊x₁⌋ : ℝ) < 1 := by linarith [Int.lt_floor_add_one x₁]
  have hnn2 : 0 ≤ x₂ - (⌊x₂⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le x₂)
  rw [feedbackJoinProb_def, feedbackJoinProb_def]
  by_cases h1 : i ≤ ⌊x₁⌋
  · have h2 : i ≤ ⌊x₂⌋ := h1.trans hfl
    simp [h1, h2]
  · by_cases he1 : i = ⌊x₁⌋ + 1
    · subst he1
      simp only [h1, ↓reduceIte]
      by_cases h2 : ⌊x₁⌋ + 1 ≤ ⌊x₂⌋
      · simp only [h2, ↓reduceIte]; exact hlt1.le
      · have heq : ⌊x₁⌋ = ⌊x₂⌋ := by omega
        rw [← heq]
        simp only [h1, ↓reduceIte]
        linarith
    · simp only [h1, he1, ↓reduceIte]
      split_ifs
      · exact zero_le_one
      · exact hnn2
      · exact le_rfl

private lemma int_floor_eq_nat_floor {x : ℝ} (hx : 0 ≤ x) : ⌊x⌋ = (⌊x⌋₊ : ℤ) :=
  Int.floor_eq_iff.mpr ⟨by exact_mod_cast Nat.floor_le hx, by exact_mod_cast Nat.lt_floor_add_one x⟩

/-- For $x \ge 0$ and $i : \mathbb{N}$, `feedbackJoinProb x (i : ℤ)` reduces to the natural-floor
threshold expression in `feedbackFrac`. -/
lemma feedbackJoinProb_natCast_of_nonneg {x : ℝ} (hx : 0 ≤ x) (i : ℕ) :
    feedbackJoinProb x (i : ℤ) =
      if i ≤ ⌊x⌋₊ then 1 else if i = ⌊x⌋₊ + 1 then feedbackFrac x else 0 := by
  rw [feedbackJoinProb_def, int_floor_eq_nat_floor hx]
  by_cases hi1 : i ≤ ⌊x⌋₊
  · have hi1' : (i : ℤ) ≤ (⌊x⌋₊ : ℤ) := Int.ofNat_le.mpr hi1
    simp [hi1, hi1']
  · have hi1' : ¬ (i : ℤ) ≤ (⌊x⌋₊ : ℤ) := fun h ↦ hi1 (Int.ofNat_le.mp h)
    by_cases hi2 : i = ⌊x⌋₊ + 1
    · subst hi2
      simp [hi1, feedbackFrac_def]
    · have hi2' : (i : ℤ) ≠ (⌊x⌋₊ : ℤ) + 1 := by omega
      simp [hi1, hi1', hi2, hi2']

lemma feedbackJoinProb_natCast_eq (m : ℕ) (i : ℤ) :
    feedbackJoinProb (m : ℝ) i = if i ≤ (m : ℤ) then 1 else 0 := by
  rw [feedbackJoinProb_def, Int.floor_natCast]
  split_ifs <;> simp

end ThresholdStrategy

/-! ### 2. Triangular Transient State Space and Lexicographic Ordering -/

section StateSpace

/-- Transient state $(i, j)$ with $1 \le i \le j \le N$ in the tagged customer's absorbing
continuous-time Markov chain. -/
@[ext]
structure FeedbackTransient (N : ℕ) where
  /-- Current position $i \ge 1$ of the tagged customer in the queue. -/
  pos : ℕ
  /-- Total number $j \ge i$ of customers currently in the system. -/
  total : ℕ
  /-- Lower bound $1 \le i$. -/
  pos_ge : 1 ≤ pos
  /-- Ordering bound $i \le j$. -/
  pos_le : pos ≤ total
  /-- Upper bound $j \le N = \lfloor x \rfloor + 1$. -/
  total_le : total ≤ N
  deriving DecidableEq

/-- Full state space $\mathcal{S} = \{(i, j) : 1 \le i \le j \le N\} \cup \{0\}$, where `none`
represents the absorbing state $0$. -/
abbrev FeedbackState (N : ℕ) : Type := Option (FeedbackTransient N)

/-- Construct a `FeedbackTransient N` from explicit position and total bounds. -/
def feedbackTransientMk {N : ℕ} (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N) :
    FeedbackTransient N :=
  ⟨i, j, hi, hij, hj⟩

@[simp] lemma feedbackTransientMk_pos {N i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N) :
    (feedbackTransientMk i j hi hij hj).pos = i := rfl

@[simp] lemma feedbackTransientMk_total {N i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N) :
    (feedbackTransientMk i j hi hij hj).total = j := rfl

/-- Diagonal transient state $(i, i)$ when $1 \le i \le N$. -/
def feedbackTransientDiag (N : ℕ) {i : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ N) :
    FeedbackTransient N :=
  ⟨i, i, hi1, le_rfl, hiN⟩

@[simp] lemma feedbackTransientDiag_pos (N : ℕ) {i : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ N) :
    (feedbackTransientDiag N hi1 hiN).pos = i := rfl

@[simp] lemma feedbackTransientDiag_total (N : ℕ) {i : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ N) :
    (feedbackTransientDiag N hi1 hiN).total = i := rfl

instance instNonemptyFeedbackTransient {N : ℕ} [NeZero N] : Nonempty (FeedbackTransient N) :=
  ⟨feedbackTransientDiag N (Nat.succ_le_of_lt (NeZero.pos N)) le_rfl⟩

instance instMeasurableSpaceFeedbackTransient (N : ℕ) :
    MeasurableSpace (FeedbackTransient N) := ⊤

instance instMeasurableSingletonClassFeedbackTransient (N : ℕ) :
    MeasurableSingletonClass (FeedbackTransient N) := ⟨fun _ ↦ trivial⟩

instance instMeasurableSpaceFeedbackState (N : ℕ) :
    MeasurableSpace (FeedbackState N) := ⊤

instance instMeasurableSingletonClassFeedbackState (N : ℕ) :
    MeasurableSingletonClass (FeedbackState N) := ⟨fun _ ↦ trivial⟩

/-- Zero-based lexicographic triangle index $j(j - 1)/2 + (i - 1)$ matching the ordering
$[(1,1), (1,2), (2,2), \ldots, (N, N)]$ of Equation \eqref{eq:totalDisFactor1}. -/
def feedbackTriangleIndex (i j : ℕ) : ℕ := j * (j - 1) / 2 + (i - 1)

lemma feedbackTriangleIndex_def (i j : ℕ) :
    feedbackTriangleIndex i j = j * (j - 1) / 2 + (i - 1) := rfl

private lemma tri_two_dvd (j : ℕ) : 2 ∣ j * (j - 1) := by
  rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨k * (2 * k - 1), ?_⟩
    have h2k : k + k = 2 * k := by ring
    rw [h2k, mul_assoc]
  · refine ⟨(2 * k + 1) * k, ?_⟩
    simp only [Nat.add_sub_cancel]; ring

private lemma tri_succ (j : ℕ) : (j + 1) * j / 2 = j * (j - 1) / 2 + j := by
  rcases j with _ | j
  · simp
  · obtain ⟨k, hk⟩ := tri_two_dvd (j + 1)
    have h2 : (j + 1) * j = 2 * k := by simpa only [Nat.add_sub_cancel] using hk
    have h1 : (j + 2) * (j + 1) = 2 * (k + (j + 1)) := by nlinarith
    rw [Nat.add_sub_cancel, h1, h2]
    omega

private lemma tri_mono {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    j₁ * (j₁ - 1) / 2 ≤ j₂ * (j₂ - 1) / 2 := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
      exact ih.trans (by
        rw [Nat.succ_eq_add_one, Nat.add_sub_cancel, tri_succ]
        exact Nat.le_add_right _ _)

lemma feedbackTriangleIndex_lt {N : ℕ} (s : FeedbackTransient N) :
    feedbackTriangleIndex s.pos s.total < N * (N + 1) / 2 := by
  rw [feedbackTriangleIndex_def]
  have hp1 := s.pos_ge
  have hle := s.pos_le
  have h1 : s.total * (s.total - 1) / 2 + (s.pos - 1) < (s.total + 1) * s.total / 2 := by
    rw [tri_succ]; omega
  have h2 : (s.total + 1) * s.total / 2 ≤ (N + 1) * N / 2 := by
    simpa only [Nat.add_sub_cancel] using tri_mono (Nat.add_le_add_right s.total_le 1)
  rw [Nat.mul_comm N (N + 1)]
  exact lt_of_lt_of_le h1 h2

/-- Injectivity of the lexicographic triangle map on `FeedbackTransient N`. -/
lemma feedbackTriangleIndex_injective (N : ℕ) :
    Function.Injective (fun s : FeedbackTransient N ↦
      (⟨feedbackTriangleIndex s.pos s.total, feedbackTriangleIndex_lt s⟩ :
        Fin (N * (N + 1) / 2))) := by
  intro s₁ s₂ heq
  have hidx : feedbackTriangleIndex s₁.pos s₁.total = feedbackTriangleIndex s₂.pos s₂.total :=
    congrArg Fin.val heq
  have htot : s₁.total = s₂.total := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hp1 := s₁.pos_ge; have hle1 := s₁.pos_le
      have h1 : feedbackTriangleIndex s₁.pos s₁.total < (s₁.total + 1) * s₁.total / 2 := by
        rw [feedbackTriangleIndex_def, tri_succ]; omega
      have h2 : (s₁.total + 1) * s₁.total / 2 ≤ s₂.total * (s₂.total - 1) / 2 := by
        simpa only [Nat.add_sub_cancel] using tri_mono (by omega : s₁.total + 1 ≤ s₂.total)
      have h3 : s₂.total * (s₂.total - 1) / 2 ≤ feedbackTriangleIndex s₂.pos s₂.total :=
        Nat.le_add_right _ _
      omega
    · have hp2 := s₂.pos_ge; have hle2 := s₂.pos_le
      have h1 : feedbackTriangleIndex s₂.pos s₂.total < (s₂.total + 1) * s₂.total / 2 := by
        rw [feedbackTriangleIndex_def, tri_succ]; omega
      have h2 : (s₂.total + 1) * s₂.total / 2 ≤ s₁.total * (s₁.total - 1) / 2 := by
        simpa only [Nat.add_sub_cancel] using tri_mono (by omega : s₂.total + 1 ≤ s₁.total)
      have h3 : s₁.total * (s₁.total - 1) / 2 ≤ feedbackTriangleIndex s₁.pos s₁.total :=
        Nat.le_add_right _ _
      omega
  rw [feedbackTriangleIndex_def, feedbackTriangleIndex_def, htot] at hidx
  have hp1 := s₁.pos_ge; have hp2 := s₂.pos_ge
  have hpos : s₁.pos = s₂.pos := by omega
  exact FeedbackTransient.ext hpos htot

/-- Surjectivity of the lexicographic triangle map on `FeedbackTransient N`. -/
lemma feedbackTriangleIndex_surjective (N : ℕ) :
    Function.Surjective (fun s : FeedbackTransient N ↦
      (⟨feedbackTriangleIndex s.pos s.total, feedbackTriangleIndex_lt s⟩ :
        Fin (N * (N + 1) / 2))) := by
  intro ⟨k, hk⟩
  induction N with
  | zero => simp at hk
  | succ N ih =>
    have hsplit : (N + 1) * (N + 2) / 2 = N * (N + 1) / 2 + (N + 1) := by
      have h := tri_succ (N + 1)
      simpa only [Nat.add_sub_cancel, Nat.mul_comm] using h
    by_cases hkN : k < N * (N + 1) / 2
    · obtain ⟨s, hs⟩ := ih hkN
      refine ⟨⟨s.pos, s.total, s.pos_ge, s.pos_le, s.total_le.trans (Nat.le_succ N)⟩, ?_⟩
      ext
      simpa using congrArg Fin.val hs
    · have hk_ge : N * (N + 1) / 2 ≤ k := Nat.le_of_not_lt hkN
      have hk_lt : k < N * (N + 1) / 2 + (N + 1) := hsplit ▸ hk
      let i : ℕ := k - N * (N + 1) / 2 + 1
      have hi1 : 1 ≤ i := by omega
      have hiN : i ≤ N + 1 := by omega
      refine ⟨⟨i, N + 1, hi1, hiN, le_rfl⟩, ?_⟩
      ext
      dsimp only [feedbackTriangleIndex]
      have hmul : (N + 1) * ((N + 1) - 1) / 2 = N * (N + 1) / 2 := by
        simp [Nat.mul_comm]
      rw [hmul]
      omega

/-- Explicit lexicographic equivalence between `FeedbackTransient N` and
`Fin (N * (N + 1) / 2)`. -/
def feedbackTriangleEquiv (N : ℕ) :
    FeedbackTransient N ≃ Fin (N * (N + 1) / 2) :=
  Equiv.ofBijective _ ⟨feedbackTriangleIndex_injective N, feedbackTriangleIndex_surjective N⟩

@[simp, grind =]
lemma feedbackTriangleEquiv_apply (N : ℕ) (s : FeedbackTransient N) :
    (feedbackTriangleEquiv N s).val = feedbackTriangleIndex s.pos s.total := rfl

instance instFintypeFeedbackTransient (N : ℕ) : Fintype (FeedbackTransient N) :=
  Fintype.ofEquiv (Fin (N * (N + 1) / 2)) (feedbackTriangleEquiv N).symm

@[simp, grind =]
theorem card_feedbackTransient (N : ℕ) :
    Fintype.card (FeedbackTransient N) = N * (N + 1) / 2 := by
  rw [Fintype.card_congr (feedbackTriangleEquiv N), Fintype.card_fin]

/-- Indicator vector $\bm{d}$ (Equation \eqref{eq:d}) taking value $1$ on states $(1, \ell)$ where
the tagged customer is currently in service, and $0$ elsewhere. -/
def feedbackPosOneIndicator (N : ℕ) : FeedbackTransient N → ℝ :=
  fun s ↦ if s.pos = 1 then 1 else 0

lemma feedbackPosOneIndicator_def (N : ℕ) (s : FeedbackTransient N) :
    feedbackPosOneIndicator N s = if s.pos = 1 then 1 else 0 := rfl

@[simp, grind =]
lemma feedbackPosOneIndicator_of_pos_eq_one {N : ℕ} {s : FeedbackTransient N} (hs : s.pos = 1) :
    feedbackPosOneIndicator N s = 1 := by
  simp [feedbackPosOneIndicator_def, hs]

@[simp, grind =]
lemma feedbackPosOneIndicator_of_pos_ne_one {N : ℕ} {s : FeedbackTransient N} (hs : s.pos ≠ 1) :
    feedbackPosOneIndicator N s = 0 := by
  simp [feedbackPosOneIndicator_def, hs]

/-- Right-hand side exit vector $\bm{g}_\alpha = \frac{\mu q}{\lambda + \mu + \alpha} \bm{d}$
in Poisson's equation \eqref{eq:EPoisson} and \eqref{eq:EPoisson2}. -/
def feedbackExitRewardVec (lam mu q alpha : ℝ) (N : ℕ) : FeedbackTransient N → ℝ :=
  fun s ↦ (mu * q / (lam + mu + alpha)) * feedbackPosOneIndicator N s

lemma feedbackExitRewardVec_def (lam mu q alpha : ℝ) (N : ℕ) (s : FeedbackTransient N) :
    feedbackExitRewardVec lam mu q alpha N s =
      (mu * q / (lam + mu + alpha)) * feedbackPosOneIndicator N s := rfl

@[simp, grind =]
lemma feedbackExitRewardVec_apply (lam mu q alpha : ℝ) (N : ℕ) (s : FeedbackTransient N) :
    feedbackExitRewardVec lam mu q alpha N s =
      if s.pos = 1 then mu * q / (lam + mu + alpha) else 0 := by
  rw [feedbackExitRewardVec_def, feedbackPosOneIndicator_def]
  split_ifs <;> simp

end StateSpace

/-! ### 3. Substochastic Transition Matrices ($N$-Case and $R$-Case) -/

section TransitionMatrices

/-- Complex-parameter $N$-case substochastic jump matrix $P_\alpha^{(x)}$ on
`FeedbackTransient (feedbackCutoff x)` for arrival rate $\lambda$, service rate $\mu$, success
probability $q$, complex Laplace variable $\alpha$, and threshold $x$. -/
def feedbackTransProbNC (lam mu q : ℝ) (α : ℂ) (x : ℝ) :
    Matrix (FeedbackTransient (feedbackCutoff x)) (FeedbackTransient (feedbackCutoff x)) ℂ :=
  fun s s' ↦
    let denom : ℂ := (lam : ℂ) + (mu : ℂ) + α
    let pJoin : ℂ := (feedbackJoinProb x (s.total + 1 : ℤ) : ℂ)
    let arrTerm : ℂ :=
      (if s'.pos = s.pos ∧ s'.total = s.total + 1 then (lam : ℂ) * pJoin / denom else 0) +
      (if s'.pos = s.pos ∧ s'.total = s.total then (lam : ℂ) * (1 - pJoin) / denom else 0)
    let svcTerm : ℂ :=
      if s.pos = 1 then
        if s'.pos = s.total ∧ s'.total = s.total then
          (mu : ℂ) * (1 - (q : ℂ)) / denom
        else 0
      else
        (if s'.pos = s.pos - 1 ∧ s'.total = s.total - 1 then (mu : ℂ) * (q : ℂ) / denom else 0) +
        (if s'.pos = s.pos - 1 ∧ s'.total = s.total then
          (mu : ℂ) * (1 - (q : ℂ)) / denom else 0)
    arrTerm + svcTerm

/-- Real $N$-case substochastic transition matrix $P_\alpha^{(x)}$ (Equations \eqref{eq:transition1}
and \eqref{eq:EPoisson}, Appendix A). -/
def feedbackTransProbN (lam mu q alpha x : ℝ) :
    Matrix (FeedbackTransient (feedbackCutoff x)) (FeedbackTransient (feedbackCutoff x)) ℝ :=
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

/-- Real $R$-case substochastic transition matrix $\widehat{P}_\alpha^{(\lfloor x \rfloor + 1, x)}$
(Section 4, Equation \eqref{eq:EPoisson2}, Appendix D). -/
def feedbackTransProbR (lam mu q alpha x : ℝ) :
    Matrix (FeedbackTransient (feedbackCutoff x)) (FeedbackTransient (feedbackCutoff x)) ℝ :=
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

lemma feedbackTransProbNC_def (lam mu q : ℝ) (α : ℂ) (x : ℝ)
    (s s' : FeedbackTransient (feedbackCutoff x)) :
    feedbackTransProbNC lam mu q α x s s' =
      let denom : ℂ := (lam : ℂ) + (mu : ℂ) + α
      let pJoin : ℂ := (feedbackJoinProb x (s.total + 1 : ℤ) : ℂ)
      ((if s'.pos = s.pos ∧ s'.total = s.total + 1 then (lam : ℂ) * pJoin / denom else 0) +
        (if s'.pos = s.pos ∧ s'.total = s.total then (lam : ℂ) * (1 - pJoin) / denom else 0)) +
      (if s.pos = 1 then
        if s'.pos = s.total ∧ s'.total = s.total then (mu : ℂ) * (1 - (q : ℂ)) / denom else 0
      else
        (if s'.pos = s.pos - 1 ∧ s'.total = s.total - 1 then (mu : ℂ) * (q : ℂ) / denom else 0) +
        (if s'.pos = s.pos - 1 ∧ s'.total = s.total then
          (mu : ℂ) * (1 - (q : ℂ)) / denom else 0)) := rfl

lemma feedbackTransProbN_def (lam mu q alpha x : ℝ)
    (s s' : FeedbackTransient (feedbackCutoff x)) :
    feedbackTransProbN lam mu q alpha x s s' =
      let denom : ℝ := lam + mu + alpha
      let pJoin : ℝ := feedbackJoinProb x (s.total + 1 : ℤ)
      ((if s'.pos = s.pos ∧ s'.total = s.total + 1 then lam * pJoin / denom else 0) +
        (if s'.pos = s.pos ∧ s'.total = s.total then lam * (1 - pJoin) / denom else 0)) +
      (if s.pos = 1 then
        if s'.pos = s.total ∧ s'.total = s.total then mu * (1 - q) / denom else 0
      else
        (if s'.pos = s.pos - 1 ∧ s'.total = s.total - 1 then mu * q / denom else 0) +
        (if s'.pos = s.pos - 1 ∧ s'.total = s.total then mu * (1 - q) / denom else 0)) := rfl

lemma feedbackTransProbR_def (lam mu q alpha x : ℝ)
    (s s' : FeedbackTransient (feedbackCutoff x)) :
    feedbackTransProbR lam mu q alpha x s s' =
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

lemma feedbackTransProbNC_coe (lam mu q alpha x : ℝ) :
    feedbackTransProbNC lam mu q (alpha : ℂ) x =
      (feedbackTransProbN lam mu q alpha x).map Complex.ofReal := by
  ext s s'
  simp only [feedbackTransProbNC_def, feedbackTransProbN_def, Matrix.map_apply]
  split_ifs <;> push_cast <;> rfl

lemma feedbackTransProbN_nonneg {lam mu q alpha x : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (s s' : FeedbackTransient (feedbackCutoff x)) :
    0 ≤ feedbackTransProbN lam mu q alpha x s s' := by
  rw [feedbackTransProbN_def]
  have hden : 0 ≤ lam + mu + alpha := by linarith
  have hp0 : 0 ≤ feedbackJoinProb x (s.total + 1 : ℤ) := feedbackJoinProb_nonneg x _
  have hp1 : 0 ≤ 1 - feedbackJoinProb x (s.total + 1 : ℤ) :=
    sub_nonneg.mpr (feedbackJoinProb_le_one x _)
  have hq' : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · split_ifs <;> positivity
  · split_ifs <;> positivity
  · split_ifs <;> positivity

lemma feedbackTransProbR_nonneg {lam mu q alpha x : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (s s' : FeedbackTransient (feedbackCutoff x)) :
    0 ≤ feedbackTransProbR lam mu q alpha x s s' := by
  rw [feedbackTransProbR_def]
  have hden : 0 ≤ lam + mu + alpha := by linarith
  have hp0 : 0 ≤ feedbackJoinProb x (s.total + 1 : ℤ) := feedbackJoinProb_nonneg x _
  have hp1 : 0 ≤ 1 - feedbackJoinProb x (s.total + 1 : ℤ) :=
    sub_nonneg.mpr (feedbackJoinProb_le_one x _)
  have hr0 : 0 ≤ feedbackJoinProb x (s.total : ℤ) := feedbackJoinProb_nonneg x _
  have hr1 : 0 ≤ 1 - feedbackJoinProb x (s.total : ℤ) :=
    sub_nonneg.mpr (feedbackJoinProb_le_one x _)
  have hq' : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · split_ifs <;> positivity
  · split_ifs <;> positivity
  · split_ifs <;> positivity

lemma norm_feedbackTransProbNC_le {lam mu q x : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {α : ℂ} (hx_denom : 0 < lam + mu + α.re)
    (s s' : FeedbackTransient (feedbackCutoff x)) :
    ‖feedbackTransProbNC lam mu q α x s s'‖ ≤ feedbackTransProbN lam mu q α.re x s s' := by
  have hden_le : lam + mu + α.re ≤ ‖(lam : ℂ) + (mu : ℂ) + α‖ := by
    have hre : ((lam : ℂ) + (mu : ℂ) + α).re = lam + mu + α.re := by simp
    rw [← hre]
    exact Complex.re_le_norm _
  have hdiv_le : ∀ r : ℝ, 0 ≤ r →
      ‖(r : ℂ) / ((lam : ℂ) + (mu : ℂ) + α)‖ ≤ r / (lam + mu + α.re) := fun r hr ↦ by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr]
    exact div_le_div_of_nonneg_left hr hx_denom hden_le
  have hp0 : 0 ≤ feedbackJoinProb x (s.total + 1 : ℤ) := feedbackJoinProb_nonneg x _
  have hp1 : 0 ≤ 1 - feedbackJoinProb x (s.total + 1 : ℤ) :=
    sub_nonneg.mpr (feedbackJoinProb_le_one x _)
  have hq' : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  rw [feedbackTransProbNC_def, feedbackTransProbN_def]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · by_cases h : s'.pos = s.pos ∧ s'.total = s.total + 1
    · simpa [h, Complex.ofReal_mul] using hdiv_le _ (mul_nonneg hlam hp0)
    · simp [h]
  · by_cases h : s'.pos = s.pos ∧ s'.total = s.total
    · simpa [h, Complex.ofReal_mul, Complex.ofReal_sub] using hdiv_le _ (mul_nonneg hlam hp1)
    · simp [h]
  · by_cases h1 : s.pos = 1
    · by_cases h2 : s'.pos = s.total ∧ s'.total = s.total
      · simpa [h1, h2, Complex.ofReal_mul, Complex.ofReal_sub] using hdiv_le _ (mul_nonneg hmu hq')
      · simp [h1, h2]
    · simp only [h1, ↓reduceIte]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · by_cases h2 : s'.pos = s.pos - 1 ∧ s'.total = s.total - 1
        · simpa [h2, Complex.ofReal_mul] using hdiv_le _ (mul_nonneg hmu hq0)
        · simp [h2]
      · by_cases h2 : s'.pos = s.pos - 1 ∧ s'.total = s.total
        · simpa [h2, Complex.ofReal_mul, Complex.ofReal_sub] using hdiv_le _ (mul_nonneg hmu hq')
        · simp [h2]

private lemma sum_eq_ite_of_mem {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] (c : ℝ) (huniq : ∃ a : α, p a ∧ ∀ b, p b → b = a) :
    (∑ a : α, if p a then c else 0) = c := by
  classical
  obtain ⟨a, ha, huniq⟩ := huniq
  rw [Finset.sum_eq_single a
    (fun b _ hb ↦ ite_eq_right_iff.mpr fun h ↦ (hb (huniq b h)).elim)
    (fun h ↦ (h (Finset.mem_univ a)).elim)]
  simp [ha]

private lemma sum_eq_ite_of_le {N : ℕ} (lam mu alpha x : ℝ) (s : FeedbackTransient N)
    (hx : 0 ≤ x) (hN : N = feedbackCutoff x) :
    (∑ s' : FeedbackTransient N,
      if s'.pos = s.pos ∧ s'.total = s.total + 1 then
        lam * feedbackJoinProb x (s.total + 1 : ℤ) / (lam + mu + alpha)
      else 0) = lam * feedbackJoinProb x (s.total + 1 : ℤ) / (lam + mu + alpha) := by
  by_cases hlt : s.total < N
  · refine sum_eq_ite_of_mem _ _
      ⟨⟨s.pos, s.total + 1, s.pos_ge, s.pos_le.trans (Nat.le_succ _), hlt⟩,
        ⟨rfl, rfl⟩, fun b ⟨h1, h2⟩ ↦ FeedbackTransient.ext h1 h2⟩
  · have htot : s.total = N := le_antisymm s.total_le (not_lt.mp hlt)
    have hp : feedbackJoinProb x (s.total + 1 : ℤ) = 0 := by
      have hge : ⌊x⌋ + 2 ≤ (s.total + 1 : ℤ) := by
        rw [int_floor_eq_nat_floor hx, htot, hN, feedbackCutoff_def]
        omega
      exact feedbackJoinProb_of_add_two_le x hge
    simp [hp]

/-- Exact row sum of `feedbackTransProbN` from any transient state `s`. -/
theorem feedbackTransProbN_rowSum {lam mu q alpha x : ℝ} (hx : 0 ≤ x)
    (hden : lam + mu + alpha ≠ 0) (s : FeedbackTransient (feedbackCutoff x)) :
    (∑ s' : FeedbackTransient (feedbackCutoff x), feedbackTransProbN lam mu q alpha x s s') =
      1 - (alpha + (if s.pos = 1 then mu * q else 0)) / (lam + mu + alpha) := by
  simp only [feedbackTransProbN_def, Finset.sum_add_distrib]
  have harr1 := sum_eq_ite_of_le lam mu alpha x s hx rfl
  have harr2 : (∑ s' : FeedbackTransient (feedbackCutoff x),
      if s'.pos = s.pos ∧ s'.total = s.total then
        lam * (1 - feedbackJoinProb x (s.total + 1 : ℤ)) / (lam + mu + alpha)
      else 0) = lam * (1 - feedbackJoinProb x (s.total + 1 : ℤ)) / (lam + mu + alpha) :=
    sum_eq_ite_of_mem _ _ ⟨s, ⟨rfl, rfl⟩, fun b ⟨h1, h2⟩ ↦ FeedbackTransient.ext h1 h2⟩
  rw [harr1, harr2]
  by_cases hpos1 : s.pos = 1
  · have hsvc : (∑ s' : FeedbackTransient (feedbackCutoff x),
        if s.pos = 1 then
          if s'.pos = s.total ∧ s'.total = s.total then mu * (1 - q) / (lam + mu + alpha) else 0
        else
          (if s'.pos = s.pos - 1 ∧ s'.total = s.total - 1 then mu * q / (lam + mu + alpha) else 0) +
          (if s'.pos = s.pos - 1 ∧ s'.total = s.total then
            mu * (1 - q) / (lam + mu + alpha) else 0)) =
        mu * (1 - q) / (lam + mu + alpha) := by
      simp only [hpos1, ↓reduceIte]
      exact sum_eq_ite_of_mem _ _ ⟨⟨s.total, s.total, s.pos_ge.trans s.pos_le, le_rfl, s.total_le⟩,
        ⟨rfl, rfl⟩, fun b ⟨h1, h2⟩ ↦ FeedbackTransient.ext h1 h2⟩
    rw [hsvc]; simp only [hpos1, ↓reduceIte]
    field_simp [hden]
    ring
  · have hge2 : 2 ≤ s.pos := by have := s.pos_ge; omega
    have hsvc1 : (∑ s' : FeedbackTransient (feedbackCutoff x),
        if s'.pos = s.pos - 1 ∧ s'.total = s.total - 1 then mu * q / (lam + mu + alpha) else 0) =
        mu * q / (lam + mu + alpha) :=
      sum_eq_ite_of_mem _ _
        ⟨⟨s.pos - 1, s.total - 1, by omega,
          by have := s.pos_le; omega, by have := s.total_le; omega⟩,
          ⟨rfl, rfl⟩, fun b ⟨h1, h2⟩ ↦ FeedbackTransient.ext h1 h2⟩
    have hsvc2 : (∑ s' : FeedbackTransient (feedbackCutoff x),
        if s'.pos = s.pos - 1 ∧ s'.total = s.total then
          mu * (1 - q) / (lam + mu + alpha) else 0) =
        mu * (1 - q) / (lam + mu + alpha) :=
      sum_eq_ite_of_mem _ _
        ⟨⟨s.pos - 1, s.total, by omega, by have := s.pos_le; omega, s.total_le⟩,
          ⟨rfl, rfl⟩, fun b ⟨h1, h2⟩ ↦ FeedbackTransient.ext h1 h2⟩
    have hsvc : (∑ s' : FeedbackTransient (feedbackCutoff x),
        if s.pos = 1 then
          if s'.pos = s.total ∧ s'.total = s.total then mu * (1 - q) / (lam + mu + alpha) else 0
        else
          (if s'.pos = s.pos - 1 ∧ s'.total = s.total - 1 then mu * q / (lam + mu + alpha) else 0) +
          (if s'.pos = s.pos - 1 ∧ s'.total = s.total then
            mu * (1 - q) / (lam + mu + alpha) else 0)) =
        mu * q / (lam + mu + alpha) + mu * (1 - q) / (lam + mu + alpha) := by
      simp only [hpos1, ↓reduceIte, Finset.sum_add_distrib, hsvc1, hsvc2]
    rw [hsvc]; simp only [hpos1, ↓reduceIte]
    field_simp [hden]
    ring

/-- Exact row sum of `feedbackTransProbR` from any transient state `s`. -/
theorem feedbackTransProbR_rowSum {lam mu q alpha x : ℝ} (hx : 0 ≤ x)
    (hden : lam + mu + alpha ≠ 0) (s : FeedbackTransient (feedbackCutoff x)) :
    (∑ s' : FeedbackTransient (feedbackCutoff x), feedbackTransProbR lam mu q alpha x s s') =
      1 - (alpha + (if s.pos = 1 then mu * q else 0)) / (lam + mu + alpha) := by
  simp only [feedbackTransProbR_def, Finset.sum_add_distrib]
  have harr1 := sum_eq_ite_of_le lam mu alpha x s hx rfl
  have harr2 : (∑ s' : FeedbackTransient (feedbackCutoff x),
      if s'.pos = s.pos ∧ s'.total = s.total then
        lam * (1 - feedbackJoinProb x (s.total + 1 : ℤ)) / (lam + mu + alpha)
      else 0) = lam * (1 - feedbackJoinProb x (s.total + 1 : ℤ)) / (lam + mu + alpha) :=
    sum_eq_ite_of_mem _ _ ⟨s, ⟨rfl, rfl⟩, fun b ⟨h1, h2⟩ ↦ FeedbackTransient.ext h1 h2⟩
  rw [harr1, harr2]
  by_cases hpos1 : s.pos = 1
  · have hsvc : (∑ s' : FeedbackTransient (feedbackCutoff x),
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
      exact sum_eq_ite_of_mem _ _ ⟨⟨s.total, s.total, s.pos_ge.trans s.pos_le, le_rfl, s.total_le⟩,
        ⟨rfl, rfl⟩, fun b ⟨h1, h2⟩ ↦ FeedbackTransient.ext h1 h2⟩
    rw [hsvc]; simp only [hpos1, ↓reduceIte]
    field_simp [hden]
    ring
  · have hge2 : 2 ≤ s.pos := by have := s.pos_ge; omega
    have hsvc1 : (∑ s' : FeedbackTransient (feedbackCutoff x),
        if s'.pos = s.pos - 1 ∧ s'.total = s.total - 1 then
          mu * (q + (1 - q) * (1 - feedbackJoinProb x (s.total : ℤ))) / (lam + mu + alpha)
        else 0) =
        mu * (q + (1 - q) * (1 - feedbackJoinProb x (s.total : ℤ))) / (lam + mu + alpha) :=
      sum_eq_ite_of_mem _ _
        ⟨⟨s.pos - 1, s.total - 1, by omega,
          by have := s.pos_le; omega, by have := s.total_le; omega⟩,
          ⟨rfl, rfl⟩, fun b ⟨h1, h2⟩ ↦ FeedbackTransient.ext h1 h2⟩
    have hsvc2 : (∑ s' : FeedbackTransient (feedbackCutoff x),
        if s'.pos = s.pos - 1 ∧ s'.total = s.total then
          mu * (1 - q) * feedbackJoinProb x (s.total : ℤ) / (lam + mu + alpha) else 0) =
        mu * (1 - q) * feedbackJoinProb x (s.total : ℤ) / (lam + mu + alpha) :=
      sum_eq_ite_of_mem _ _
        ⟨⟨s.pos - 1, s.total, by omega, by have := s.pos_le; omega, s.total_le⟩,
          ⟨rfl, rfl⟩, fun b ⟨h1, h2⟩ ↦ FeedbackTransient.ext h1 h2⟩
    have hsvc : (∑ s' : FeedbackTransient (feedbackCutoff x),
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
    rw [hsvc]; simp only [hpos1, ↓reduceIte]
    field_simp [hden]
    ring

/-! ### 4. Explicit QBD Block-Tridiagonal Matrices (Appendices A and D) -/

/-- Subdiagonal QBD block $A_{-1}^{(k)} \in \mathbb{R}^{k \times (k - 1)}$ for the $N$-case
(Appendix A). -/
def qbdBlockANegOne (lam mu q alpha : ℝ) (k : ℕ) : Matrix (Fin k) (Fin (k - 1)) ℝ :=
  fun i j ↦ if i.val = j.val + 1 then mu * q / (lam + mu + alpha) else 0

lemma qbdBlockANegOne_def (lam mu q alpha : ℝ) (k : ℕ) :
    qbdBlockANegOne lam mu q alpha k =
      fun i j ↦ if i.val = j.val + 1 then mu * q / (lam + mu + alpha) else 0 := rfl

/-- Diagonal QBD block $A_0^{(k)} \in \mathbb{R}^{k \times k}$ for the $N$-case (Appendix A,
covering levels $1 \le k \le \lfloor x \rfloor + 1$). -/
def qbdBlockAZero (lam mu q alpha x : ℝ) (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j ↦
    (if i = j then lam * (1 - feedbackJoinProb x (k + 1 : ℤ)) / (lam + mu + alpha) else 0) +
    (if (i.val = 0 ∧ j.val + 1 = k) ∨ i.val = j.val + 1 then
      mu * (1 - q) / (lam + mu + alpha) else 0)

lemma qbdBlockAZero_def (lam mu q alpha x : ℝ) (k : ℕ) :
    qbdBlockAZero lam mu q alpha x k = fun i j ↦
      (if i = j then lam * (1 - feedbackJoinProb x (k + 1 : ℤ)) / (lam + mu + alpha) else 0) +
      (if (i.val = 0 ∧ j.val + 1 = k) ∨ i.val = j.val + 1 then
        mu * (1 - q) / (lam + mu + alpha) else 0) := rfl

/-- Superdiagonal QBD block $A_1^{(k)} \in \mathbb{R}^{k \times (k + 1)}$ for the $N$-case
(Appendix A). -/
def qbdBlockAOne (lam mu alpha x : ℝ) (k : ℕ) : Matrix (Fin k) (Fin (k + 1)) ℝ :=
  fun i j ↦ if i.val = j.val then lam * feedbackJoinProb x (k + 1 : ℤ) / (lam + mu + alpha) else 0

lemma qbdBlockAOne_def (lam mu alpha x : ℝ) (k : ℕ) :
    qbdBlockAOne lam mu alpha x k = fun i j ↦
      if i.val = j.val then lam * feedbackJoinProb x (k + 1 : ℤ) / (lam + mu + alpha) else 0 := rfl

/-- $R$-case boundary subdiagonal block $\widehat{A}_{-1}^{(\lfloor x \rfloor + 1)}$ (Appendix
D). -/
def qbdBlockHatANegOne (lam mu q alpha x : ℝ) (k : ℕ) : Matrix (Fin k) (Fin (k - 1)) ℝ :=
  fun i j ↦
    if i.val = j.val + 1 then
      (mu * q + mu * (1 - q) * (1 - feedbackJoinProb x (k : ℤ))) / (lam + mu + alpha)
    else 0

lemma qbdBlockHatANegOne_def (lam mu q alpha x : ℝ) (k : ℕ) :
    qbdBlockHatANegOne lam mu q alpha x k = fun i j ↦
      if i.val = j.val + 1 then
        (mu * q + mu * (1 - q) * (1 - feedbackJoinProb x (k : ℤ))) / (lam + mu + alpha)
      else 0 := rfl

/-- $R$-case boundary diagonal block $\widetilde{A}_0^{(\lfloor x \rfloor + 1)}$ (Appendix D). -/
def qbdBlockTildeAZero (lam mu q alpha x : ℝ) (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j ↦
    (if i = j then lam * (1 - feedbackJoinProb x (k + 1 : ℤ)) / (lam + mu + alpha) else 0) +
    (if i.val = 0 ∧ j.val + 1 = k then mu * (1 - q) / (lam + mu + alpha)
      else if i.val = j.val + 1 then
        mu * (1 - q) * feedbackJoinProb x (k : ℤ) / (lam + mu + alpha)
      else 0)

lemma qbdBlockTildeAZero_def (lam mu q alpha x : ℝ) (k : ℕ) :
    qbdBlockTildeAZero lam mu q alpha x k = fun i j ↦
      (if i = j then lam * (1 - feedbackJoinProb x (k + 1 : ℤ)) / (lam + mu + alpha) else 0) +
      (if i.val = 0 ∧ j.val + 1 = k then mu * (1 - q) / (lam + mu + alpha)
        else if i.val = j.val + 1 then
          mu * (1 - q) * feedbackJoinProb x (k : ℤ) / (lam + mu + alpha)
        else 0) := rfl

/-- At an integer threshold $x = m$, $A_1^{(\lfloor x \rfloor)} = 0$ (matching Appendix A, line 986,
which holds specifically in the integer-threshold case $p = 0$). -/
theorem qbdBlockAOne_eq_zero_of_natCast (lam mu alpha : ℝ) (m : ℕ) :
    qbdBlockAOne lam mu alpha (m : ℝ) m = 0 := by
  ext i j
  simp [qbdBlockAOne, feedbackJoinProb_natCast_eq]

/-- Block-tridiagonal identification of `feedbackTransProbN` with Appendix A blocks
$A_{-1}^{(k)}, A_0^{(k)}, A_1^{(k)}$. -/
theorem feedbackTransProbN_eq_qbdBlock (lam mu q alpha x : ℝ)
    (s s' : FeedbackTransient (feedbackCutoff x)) :
    feedbackTransProbN lam mu q alpha x s s' =
      if hprev : s'.total + 1 = s.total then
        qbdBlockANegOne lam mu q alpha s.total
          ⟨s.pos - 1, by have := s.pos_ge; have := s.pos_le; omega⟩
          ⟨s'.pos - 1, by have := s'.pos_ge; have := s'.pos_le; omega⟩
      else if hsame : s'.total = s.total then
        qbdBlockAZero lam mu q alpha x s.total
          ⟨s.pos - 1, by have := s.pos_ge; have := s.pos_le; omega⟩
          ⟨s'.pos - 1, by have := s'.pos_ge; have := s'.pos_le; omega⟩
      else if hnext : s'.total = s.total + 1 then
        qbdBlockAOne lam mu alpha x s.total
          ⟨s.pos - 1, by have := s.pos_ge; have := s.pos_le; omega⟩
          ⟨s'.pos - 1, by have := s'.pos_ge; have := s'.pos_le; omega⟩
      else 0 := by
  rw [feedbackTransProbN_def]
  dsimp only
  have hp1 : 1 ≤ s.pos := s.pos_ge
  have hp2 : 1 ≤ s'.pos := s'.pos_ge
  have hle1 : s.pos ≤ s.total := s.pos_le
  have hle2 : s'.pos ≤ s'.total := s'.pos_le
  by_cases hprev : s'.total + 1 = s.total
  · rw [dite_eq_left_of_eq_true (eq_true hprev), qbdBlockANegOne]
    have ha1 : ¬ (s'.pos = s.pos ∧ s'.total = s.total + 1) := fun h ↦ by omega
    have ha2 : ¬ (s'.pos = s.pos ∧ s'.total = s.total) := fun h ↦ by omega
    simp only [ha1, ha2, ↓reduceIte, add_zero, zero_add]
    by_cases hs1 : s.pos = 1
    · have hself : ¬ (s'.pos = s.total ∧ s'.total = s.total) := fun h ↦ by omega
      simp [hs1, hself]
    · have hsvc2 : ¬ (s'.pos = s.pos - 1 ∧ s'.total = s.total) := fun h ↦ by omega
      simp only [hs1, hsvc2, ↓reduceIte, add_zero]
      by_cases hpos : s.pos - 1 = s'.pos - 1 + 1
      · have hs1' : s'.pos = s.pos - 1 ∧ s'.total = s.total - 1 := by omega
        conv_lhs => simp only [hs1', and_self, ↓reduceIte]
        conv_rhs => simp only [hpos, ↓reduceIte]
      · have hs1' : ¬ (s'.pos = s.pos - 1 ∧ s'.total = s.total - 1) := by omega
        simp [hpos, hs1']
  · rw [dite_eq_right_of_eq_false (eq_false hprev)]
    by_cases hsame : s'.total = s.total
    · rw [dite_eq_left_of_eq_true (eq_true hsame), qbdBlockAZero]
      have ha1 : ¬ (s'.pos = s.pos ∧ s'.total = s.total + 1) := fun h ↦ by omega
      have ha2 : s'.pos = s.pos ∧ s'.total = s.total ↔ s'.pos = s.pos :=
        ⟨fun h ↦ h.1, fun h ↦ ⟨h, hsame⟩⟩
      have hdiag :
          (⟨s.pos - 1, by omega⟩ : Fin s.total) = ⟨s'.pos - 1, by omega⟩ ↔ s'.pos = s.pos := by
        simp [Fin.ext_iff]; omega
      simp only [ha1, ha2, hdiag, ↓reduceIte, zero_add]
      by_cases h1 : s.pos = 1
      · have h1' : s'.pos = s.total ∧ s'.total = s.total ↔ s'.pos = s.total :=
          ⟨fun h ↦ h.1, fun h ↦ ⟨h, hsame⟩⟩
        have hwrap : s'.pos - 1 + 1 = s.total ↔ s'.pos = s.total := by omega
        simp [h1, h1', hwrap]
      · have hs1 : ¬ (s'.pos = s.pos - 1 ∧ s'.total = s.total - 1) := by omega
        have hs2 : s'.pos = s.pos - 1 ∧ s'.total = s.total ↔ s'.pos = s.pos - 1 :=
          ⟨fun h ↦ h.1, fun h ↦ ⟨h, hsame⟩⟩
        have hnot0 : ¬ (s.pos - 1 = 0 ∧ s'.pos - 1 + 1 = s.total) := by omega
        have hstep : s.pos - 1 = s'.pos - 1 + 1 ↔ s'.pos = s.pos - 1 := by omega
        simp [h1, hs1, hs2, hnot0, hstep]
    · rw [dite_eq_right_of_eq_false (eq_false hsame)]
      by_cases hnext : s'.total = s.total + 1
      · rw [dite_eq_left_of_eq_true (eq_true hnext), qbdBlockAOne]
        have ha1 : s'.pos = s.pos ∧ s'.total = s.total + 1 ↔ s'.pos = s.pos :=
          ⟨fun h ↦ h.1, fun h ↦ ⟨h, hnext⟩⟩
        have ha2 : ¬ (s'.pos = s.pos ∧ s'.total = s.total) := fun h ↦ hsame h.2
        have h3 : ¬ (s'.pos = s.total ∧ s'.total = s.total) := fun h ↦ hsame h.2
        have h4 : ¬ (s'.pos = s.pos - 1 ∧ s'.total = s.total - 1) := fun h ↦ by omega
        have h5 : ¬ (s'.pos = s.pos - 1 ∧ s'.total = s.total) := fun h ↦ hsame h.2
        have heq : s.pos - 1 = s'.pos - 1 ↔ s'.pos = s.pos := by omega
        simp [ha1, ha2, h3, h4, h5, heq]
      · rw [dite_eq_right_of_eq_false (eq_false hnext)]
        have h1 : ¬ (s'.pos = s.pos ∧ s'.total = s.total + 1) := fun h ↦ hnext h.2
        have h2 : ¬ (s'.pos = s.pos ∧ s'.total = s.total) := fun h ↦ hsame h.2
        have h3 : ¬ (s'.pos = s.total ∧ s'.total = s.total) := fun h ↦ hsame h.2
        have h4 : ¬ (s'.pos = s.pos - 1 ∧ s'.total = s.total - 1) := fun h ↦ by omega
        have h5 : ¬ (s'.pos = s.pos - 1 ∧ s'.total = s.total) := fun h ↦ hsame h.2
        simp [h1, h2, h3, h4, h5]

/-- Block-tridiagonal identification of `feedbackTransProbR` with Appendix D blocks
($\widehat{A}_{-1}^{(\lfloor x \rfloor + 1)}, \widetilde{A}_0^{(\lfloor x \rfloor + 1)}$ at level
$\lfloor x \rfloor + 1$, and Appendix A blocks at interior levels). -/
theorem feedbackTransProbR_eq_qbdBlock (lam mu q alpha x : ℝ)
    (s s' : FeedbackTransient (feedbackCutoff x)) :
    feedbackTransProbR lam mu q alpha x s s' =
      if hprev : s'.total + 1 = s.total then
        qbdBlockHatANegOne lam mu q alpha x s.total
          ⟨s.pos - 1, by have := s.pos_ge; have := s.pos_le; omega⟩
          ⟨s'.pos - 1, by have := s'.pos_ge; have := s'.pos_le; omega⟩
      else if hsame : s'.total = s.total then
        qbdBlockTildeAZero lam mu q alpha x s.total
          ⟨s.pos - 1, by have := s.pos_ge; have := s.pos_le; omega⟩
          ⟨s'.pos - 1, by have := s'.pos_ge; have := s'.pos_le; omega⟩
      else if hnext : s'.total = s.total + 1 then
        qbdBlockAOne lam mu alpha x s.total
          ⟨s.pos - 1, by have := s.pos_ge; have := s.pos_le; omega⟩
          ⟨s'.pos - 1, by have := s'.pos_ge; have := s'.pos_le; omega⟩
      else 0 := by
  rw [feedbackTransProbR_def]
  dsimp only
  have hp1 : 1 ≤ s.pos := s.pos_ge
  have hp2 : 1 ≤ s'.pos := s'.pos_ge
  have hle1 : s.pos ≤ s.total := s.pos_le
  have hle2 : s'.pos ≤ s'.total := s'.pos_le
  by_cases hprev : s'.total + 1 = s.total
  · rw [dite_eq_left_of_eq_true (eq_true hprev), qbdBlockHatANegOne]
    have ha1 : ¬ (s'.pos = s.pos ∧ s'.total = s.total + 1) := fun h ↦ by omega
    have ha2 : ¬ (s'.pos = s.pos ∧ s'.total = s.total) := fun h ↦ by omega
    simp only [ha1, ha2, ↓reduceIte, add_zero, zero_add]
    by_cases hs1 : s.pos = 1
    · have hself : ¬ (s'.pos = s.total ∧ s'.total = s.total) := fun h ↦ by omega
      simp [hs1, hself]
    · have hsvc2 : ¬ (s'.pos = s.pos - 1 ∧ s'.total = s.total) := fun h ↦ by omega
      simp only [hs1, hsvc2, ↓reduceIte, add_zero]
      by_cases hpos : s.pos - 1 = s'.pos - 1 + 1
      · have hs1' : s'.pos = s.pos - 1 ∧ s'.total = s.total - 1 := by omega
        conv_lhs => simp only [hs1', and_self, ↓reduceIte]
        conv_rhs => simp only [hpos, ↓reduceIte]
        ring
      · have hs1' : ¬ (s'.pos = s.pos - 1 ∧ s'.total = s.total - 1) := by omega
        simp [hpos, hs1']
  · rw [dite_eq_right_of_eq_false (eq_false hprev)]
    by_cases hsame : s'.total = s.total
    · rw [dite_eq_left_of_eq_true (eq_true hsame), qbdBlockTildeAZero]
      have ha1 : ¬ (s'.pos = s.pos ∧ s'.total = s.total + 1) := fun h ↦ by omega
      have ha2 : s'.pos = s.pos ∧ s'.total = s.total ↔ s'.pos = s.pos :=
        ⟨fun h ↦ h.1, fun h ↦ ⟨h, hsame⟩⟩
      have hdiag :
          (⟨s.pos - 1, by omega⟩ : Fin s.total) = ⟨s'.pos - 1, by omega⟩ ↔ s'.pos = s.pos := by
        simp [Fin.ext_iff]; omega
      simp only [ha1, ha2, hdiag, ↓reduceIte, zero_add]
      by_cases h1 : s.pos = 1
      · have h1' : s'.pos = s.total ∧ s'.total = s.total ↔ s'.pos = s.total :=
          ⟨fun h ↦ h.1, fun h ↦ ⟨h, hsame⟩⟩
        have hwrap : s'.pos - 1 + 1 = s.total ↔ s'.pos = s.total := by omega
        simp [h1, h1', hwrap]
      · have hs1 : ¬ (s'.pos = s.pos - 1 ∧ s'.total = s.total - 1) := by omega
        have hs2 : s'.pos = s.pos - 1 ∧ s'.total = s.total ↔ s'.pos = s.pos - 1 :=
          ⟨fun h ↦ h.1, fun h ↦ ⟨h, hsame⟩⟩
        have hnot0 : ¬ (s.pos - 1 = 0 ∧ s'.pos - 1 + 1 = s.total) := by omega
        have hstep : s.pos - 1 = s'.pos - 1 + 1 ↔ s'.pos = s.pos - 1 := by omega
        simp [h1, hs1, hs2, hnot0, hstep]
    · rw [dite_eq_right_of_eq_false (eq_false hsame)]
      by_cases hnext : s'.total = s.total + 1
      · rw [dite_eq_left_of_eq_true (eq_true hnext), qbdBlockAOne]
        have ha1 : s'.pos = s.pos ∧ s'.total = s.total + 1 ↔ s'.pos = s.pos :=
          ⟨fun h ↦ h.1, fun h ↦ ⟨h, hnext⟩⟩
        have ha2 : ¬ (s'.pos = s.pos ∧ s'.total = s.total) := fun h ↦ hsame h.2
        have h3 : ¬ (s'.pos = s.total ∧ s'.total = s.total) := fun h ↦ hsame h.2
        have h4 : ¬ (s'.pos = s.pos - 1 ∧ s'.total = s.total - 1) := fun h ↦ by omega
        have h5 : ¬ (s'.pos = s.pos - 1 ∧ s'.total = s.total) := fun h ↦ hsame h.2
        have heq : s.pos - 1 = s'.pos - 1 ↔ s'.pos = s.pos := by omega
        simp [ha1, ha2, h3, h4, h5, heq]
      · rw [dite_eq_right_of_eq_false (eq_false hnext)]
        have h1 : ¬ (s'.pos = s.pos ∧ s'.total = s.total + 1) := fun h ↦ hnext h.2
        have h2 : ¬ (s'.pos = s.pos ∧ s'.total = s.total) := fun h ↦ hsame h.2
        have h3 : ¬ (s'.pos = s.total ∧ s'.total = s.total) := fun h ↦ hsame h.2
        have h4 : ¬ (s'.pos = s.pos - 1 ∧ s'.total = s.total - 1) := fun h ↦ by omega
        have h5 : ¬ (s'.pos = s.pos - 1 ∧ s'.total = s.total) := fun h ↦ hsame h.2
        simp [h1, h2, h3, h4, h5]

end TransitionMatrices

/-! ### 5. Continuous-Time Generators and Discrete Jump Markov Kernels -/

section GeneratorsAndKernels

/-- Off-diagonal jump rate kernel for the $N$-case continuous-time Markov chain on
`FeedbackState (feedbackCutoff x)`. -/
def feedbackJumpRateN (lam mu q x : ℝ) :
    FeedbackState (feedbackCutoff x) → FeedbackState (feedbackCutoff x) → ℝ
  | none, _ => 0
  | some s, none => if s.pos = 1 then mu * q else 0
  | some s, some s' => (lam + mu) * feedbackTransProbN lam mu q 0 x s s'

/-- Off-diagonal jump rate kernel for the $R$-case continuous-time Markov chain on
`FeedbackState (feedbackCutoff x)`. -/
def feedbackJumpRateR (lam mu q x : ℝ) :
    FeedbackState (feedbackCutoff x) → FeedbackState (feedbackCutoff x) → ℝ
  | none, _ => 0
  | some s, none => if s.pos = 1 then mu * q else 0
  | some s, some s' => (lam + mu) * feedbackTransProbR lam mu q 0 x s s'

/-- Conservative continuous-time Markov generator $Q_N^{(x)}$ on `FeedbackState (feedbackCutoff x)`
whose absorption time from `some (i, j)` to `none` is $W_{i,j}^{(x)}$. -/
def feedbackGenN (lam mu q x : ℝ) :
    Matrix (FeedbackState (feedbackCutoff x)) (FeedbackState (feedbackCutoff x)) ℝ :=
  jumpRateMatrix (feedbackJumpRateN lam mu q x)

/-- Conservative continuous-time Markov generator $Q_R^{(\lfloor x \rfloor + 1, x)}$ on
`FeedbackState (feedbackCutoff x)` for the $R$-case. -/
def feedbackGenR (lam mu q x : ℝ) :
    Matrix (FeedbackState (feedbackCutoff x)) (FeedbackState (feedbackCutoff x)) ℝ :=
  jumpRateMatrix (feedbackJumpRateR lam mu q x)

lemma feedbackGenN_def (lam mu q x : ℝ) :
    feedbackGenN lam mu q x = jumpRateMatrix (feedbackJumpRateN lam mu q x) := rfl

lemma feedbackGenR_def (lam mu q x : ℝ) :
    feedbackGenR lam mu q x = jumpRateMatrix (feedbackJumpRateR lam mu q x) := rfl

@[simp, grind =]
lemma feedbackGenN_none (lam mu q x : ℝ) (b : FeedbackState (feedbackCutoff x)) :
    feedbackGenN lam mu q x none b = 0 := by
  rw [feedbackGenN_def]
  by_cases hb : none = b
  · subst hb; rw [jumpRateMatrix_diag]; simp [feedbackJumpRateN]
  · rw [jumpRateMatrix_of_ne _ hb]; rfl

@[simp, grind =]
lemma feedbackGenR_none (lam mu q x : ℝ) (b : FeedbackState (feedbackCutoff x)) :
    feedbackGenR lam mu q x none b = 0 := by
  rw [feedbackGenR_def]
  by_cases hb : none = b
  · subst hb; rw [jumpRateMatrix_diag]; simp [feedbackJumpRateR]
  · rw [jumpRateMatrix_of_ne _ hb]; rfl

lemma feedbackGenN_some_none (lam mu q x : ℝ) (s : FeedbackTransient (feedbackCutoff x)) :
    feedbackGenN lam mu q x (some s) none = if s.pos = 1 then mu * q else 0 := by
  rw [feedbackGenN_def, jumpRateMatrix_of_ne _ (Option.some_ne_none s)]; rfl

lemma feedbackGenR_some_none (lam mu q x : ℝ) (s : FeedbackTransient (feedbackCutoff x)) :
    feedbackGenR lam mu q x (some s) none = if s.pos = 1 then mu * q else 0 := by
  rw [feedbackGenR_def, jumpRateMatrix_of_ne _ (Option.some_ne_none s)]; rfl

lemma feedbackGenN_some_some_ne (lam mu q x : ℝ) {s s' : FeedbackTransient (feedbackCutoff x)}
    (hne : s ≠ s') :
    feedbackGenN lam mu q x (some s) (some s') =
      (lam + mu) * feedbackTransProbN lam mu q 0 x s s' := by
  rw [feedbackGenN_def, jumpRateMatrix_of_ne _ (fun h ↦ hne (Option.some.inj h))]; rfl

lemma feedbackGenR_some_some_ne (lam mu q x : ℝ) {s s' : FeedbackTransient (feedbackCutoff x)}
    (hne : s ≠ s') :
    feedbackGenR lam mu q x (some s) (some s') =
      (lam + mu) * feedbackTransProbR lam mu q 0 x s s' := by
  rw [feedbackGenR_def, jumpRateMatrix_of_ne _ (fun h ↦ hne (Option.some.inj h))]; rfl

lemma feedbackGenN_some_self {lam mu q x : ℝ} (hx : 0 ≤ x) (hpos : 0 < lam + mu)
    (s : FeedbackTransient (feedbackCutoff x)) :
    feedbackGenN lam mu q x (some s) (some s) =
      (lam + mu) * (feedbackTransProbN lam mu q 0 x s s - 1) := by
  rw [feedbackGenN_def, jumpRateMatrix_diag]
  have hsum : (∑ b ∈ Finset.univ.erase (some s), feedbackJumpRateN lam mu q x (some s) b) =
      (if s.pos = 1 then mu * q else 0) +
        (∑ s' ∈ Finset.univ.erase s, (lam + mu) * feedbackTransProbN lam mu q 0 x s s') := by
    have hset : (Finset.univ.erase (some s) : Finset (FeedbackState (feedbackCutoff x))) =
        insert none ((Finset.univ.erase s).image some) := by
      ext b; rcases b with _ | b <;> simp
    rw [hset, Finset.sum_insert (by simp),
      Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
    rfl
  rw [hsum]
  have hrow := feedbackTransProbN_rowSum (lam := lam) (mu := mu) (q := q) (alpha := 0) hx
    (by linarith) s
  rw [add_zero] at hrow
  have hrow' : feedbackTransProbN lam mu q 0 x s s +
      ∑ s' ∈ Finset.univ.erase s, feedbackTransProbN lam mu q 0 x s s' =
      1 - (if s.pos = 1 then mu * q else 0) / (lam + mu) := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ s)]
    simpa [zero_add] using hrow
  rw [← Finset.mul_sum]
  have hmul : (lam + mu) * ((if s.pos = 1 then mu * q else 0) / (lam + mu)) =
      if s.pos = 1 then mu * q else 0 := mul_div_cancel₀ _ hpos.ne'
  have hscale : (lam + mu) * feedbackTransProbN lam mu q 0 x s s +
      (lam + mu) * ∑ s' ∈ Finset.univ.erase s, feedbackTransProbN lam mu q 0 x s s' =
      (lam + mu) - if s.pos = 1 then mu * q else 0 := by
    rw [← mul_add, hrow', mul_sub, mul_one, hmul]
  rw [mul_sub, mul_one]
  linarith

lemma feedbackGenR_some_self {lam mu q x : ℝ} (hx : 0 ≤ x) (hpos : 0 < lam + mu)
    (s : FeedbackTransient (feedbackCutoff x)) :
    feedbackGenR lam mu q x (some s) (some s) =
      (lam + mu) * (feedbackTransProbR lam mu q 0 x s s - 1) := by
  rw [feedbackGenR_def, jumpRateMatrix_diag]
  have hsum : (∑ b ∈ Finset.univ.erase (some s), feedbackJumpRateR lam mu q x (some s) b) =
      (if s.pos = 1 then mu * q else 0) +
        (∑ s' ∈ Finset.univ.erase s, (lam + mu) * feedbackTransProbR lam mu q 0 x s s') := by
    have hset : (Finset.univ.erase (some s) : Finset (FeedbackState (feedbackCutoff x))) =
        insert none ((Finset.univ.erase s).image some) := by
      ext b; rcases b with _ | b <;> simp
    rw [hset, Finset.sum_insert (by simp),
      Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
    rfl
  rw [hsum]
  have hrow := feedbackTransProbR_rowSum (lam := lam) (mu := mu) (q := q) (alpha := 0) hx
    (by linarith) s
  rw [add_zero] at hrow
  have hrow' : feedbackTransProbR lam mu q 0 x s s +
      ∑ s' ∈ Finset.univ.erase s, feedbackTransProbR lam mu q 0 x s s' =
      1 - (if s.pos = 1 then mu * q else 0) / (lam + mu) := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ s)]
    simpa [zero_add] using hrow
  rw [← Finset.mul_sum]
  have hmul : (lam + mu) * ((if s.pos = 1 then mu * q else 0) / (lam + mu)) =
      if s.pos = 1 then mu * q else 0 := mul_div_cancel₀ _ hpos.ne'
  have hscale : (lam + mu) * feedbackTransProbR lam mu q 0 x s s +
      (lam + mu) * ∑ s' ∈ Finset.univ.erase s, feedbackTransProbR lam mu q 0 x s s' =
      (lam + mu) - if s.pos = 1 then mu * q else 0 := by
    rw [← mul_add, hrow', mul_sub, mul_one, hmul]
  rw [mul_sub, mul_one]
  linarith

/-- Off-diagonal nonnegativity and zero row sums: `feedbackGenN` is a `Matrix.IsMarkovGenerator`.
-/
theorem isMarkovGenerator_feedbackGenN {lam mu q x : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (feedbackGenN lam mu q x).IsMarkovGenerator := by
  rw [feedbackGenN_def, Matrix.isMarkovGenerator_jumpRateMatrix_iff]
  rintro (_ | s) (_ | s') hne
  · exact absurd rfl hne
  · dsimp only [feedbackJumpRateN]; exact le_rfl
  · dsimp only [feedbackJumpRateN]; split_ifs <;> positivity
  · exact mul_nonneg (add_nonneg hlam hmu)
      (feedbackTransProbN_nonneg hlam hmu hq0 hq1 le_rfl s s')

/-- Off-diagonal nonnegativity and zero row sums: `feedbackGenR` is a `Matrix.IsMarkovGenerator`.
-/
theorem isMarkovGenerator_feedbackGenR {lam mu q x : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (feedbackGenR lam mu q x).IsMarkovGenerator := by
  rw [feedbackGenR_def, Matrix.isMarkovGenerator_jumpRateMatrix_iff]
  rintro (_ | s) (_ | s') hne
  · exact absurd rfl hne
  · dsimp only [feedbackJumpRateR]; exact le_rfl
  · dsimp only [feedbackJumpRateR]; split_ifs <;> positivity
  · exact mul_nonneg (add_nonneg hlam hmu)
      (feedbackTransProbR_nonneg hlam hmu hq0 hq1 le_rfl s s')

/-- Uniformizing `feedbackGenN` at rate $\Lambda = \lambda + \mu > 0$ recovers $P_0^{(x)}$ on the
transient states. -/
theorem uniformizedChain_feedbackGenN_some_some {lam mu q x : ℝ} (hx : 0 ≤ x)
    (hpos : 0 < lam + mu) (s s' : FeedbackTransient (feedbackCutoff x)) :
    Matrix.uniformizedChain (feedbackGenN lam mu q x) (lam + mu) (some s) (some s') =
      feedbackTransProbN lam mu q 0 x s s' := by
  by_cases hss' : s = s'
  · subst hss'
    rw [Matrix.uniformizedChain_diag, feedbackGenN_some_self hx hpos s]
    field_simp [hpos.ne']
    ring
  · rw [Matrix.uniformizedChain_of_ne _ _ (fun h ↦ hss' (Option.some.inj h)),
      feedbackGenN_some_some_ne _ _ _ _ hss']
    field_simp [hpos.ne']

/-- Uniformizing `feedbackGenR` at rate $\Lambda = \lambda + \mu > 0$ recovers
$\widehat{P}_0^{(\lfloor x \rfloor + 1, x)}$ on the transient states. -/
theorem uniformizedChain_feedbackGenR_some_some {lam mu q x : ℝ} (hx : 0 ≤ x)
    (hpos : 0 < lam + mu) (s s' : FeedbackTransient (feedbackCutoff x)) :
    Matrix.uniformizedChain (feedbackGenR lam mu q x) (lam + mu) (some s) (some s') =
      feedbackTransProbR lam mu q 0 x s s' := by
  by_cases hss' : s = s'
  · subst hss'
    rw [Matrix.uniformizedChain_diag, feedbackGenR_some_self hx hpos s]
    field_simp [hpos.ne']
    ring
  · rw [Matrix.uniformizedChain_of_ne _ _ (fun h ↦ hss' (Option.some.inj h)),
      feedbackGenR_some_some_ne _ _ _ _ hss']
    field_simp [hpos.ne']

/-- Total-mass stochastic extension of $P_\alpha^{(x)}$ to `FeedbackState (feedbackCutoff x)` where
`none` is absorbing (`1` to `none`, `0` elsewhere) and transient rows transfer residual probability
$(\alpha + \mu q \mathbf{1}_{\{i=1\}}) / (\lambda + \mu + \alpha)$ to `none`. -/
def feedbackKilledMatrixN (lam mu q alpha x : ℝ) :
    Matrix (FeedbackState (feedbackCutoff x)) (FeedbackState (feedbackCutoff x)) ℝ≥0
  | none, none => 1
  | none, some _ => 0
  | some s, none =>
      Real.toNNReal ((alpha + if s.pos = 1 then mu * q else 0) / (lam + mu + alpha))
  | some s, some s' =>
      Real.toNNReal (feedbackTransProbN lam mu q alpha x s s')

/-- Total-mass stochastic extension of $\widehat{P}_\alpha^{(\lfloor x \rfloor + 1, x)}$ to
`FeedbackState (feedbackCutoff x)`. -/
def feedbackKilledMatrixR (lam mu q alpha x : ℝ) :
    Matrix (FeedbackState (feedbackCutoff x)) (FeedbackState (feedbackCutoff x)) ℝ≥0
  | none, none => 1
  | none, some _ => 0
  | some s, none =>
      Real.toNNReal ((alpha + if s.pos = 1 then mu * q else 0) / (lam + mu + alpha))
  | some s, some s' =>
      Real.toNNReal (feedbackTransProbR lam mu q alpha x s s')

lemma feedbackKilledMatrixN_mem_rowStochastic {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hx : 0 ≤ x) :
    feedbackKilledMatrixN lam mu q alpha x ∈
      Matrix.rowStochastic ℝ≥0 (FeedbackState (feedbackCutoff x)) := by
  have hden : lam + mu + alpha ≠ 0 := by linarith
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun _ _ ↦ zero_le, fun a ↦ ?_⟩
  rcases a with _ | s
  · simp [feedbackKilledMatrixN]
  · apply NNReal.coe_injective
    push_cast
    rw [Fintype.sum_option]
    have hnone_nn : 0 ≤ (alpha + if s.pos = 1 then mu * q else 0) / (lam + mu + alpha) := by
      have hden_pos : 0 < lam + mu + alpha := by linarith
      split_ifs <;> positivity
    have hsome_nn : ∀ s', 0 ≤ feedbackTransProbN lam mu q alpha x s s' :=
      feedbackTransProbN_nonneg hlam hmu.le hq0 hq1 hα s
    simp only [feedbackKilledMatrixN, Real.coe_toNNReal _ hnone_nn,
      Real.coe_toNNReal _ (hsome_nn _)]
    rw [feedbackTransProbN_rowSum hx hden s]
    ring

lemma feedbackKilledMatrixR_mem_rowStochastic {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hx : 0 ≤ x) :
    feedbackKilledMatrixR lam mu q alpha x ∈
      Matrix.rowStochastic ℝ≥0 (FeedbackState (feedbackCutoff x)) := by
  have hden : lam + mu + alpha ≠ 0 := by linarith
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun _ _ ↦ zero_le, fun a ↦ ?_⟩
  rcases a with _ | s
  · simp [feedbackKilledMatrixR]
  · apply NNReal.coe_injective
    push_cast
    rw [Fintype.sum_option]
    have hnone_nn : 0 ≤ (alpha + if s.pos = 1 then mu * q else 0) / (lam + mu + alpha) := by
      have hden_pos : 0 < lam + mu + alpha := by linarith
      split_ifs <;> positivity
    have hsome_nn : ∀ s', 0 ≤ feedbackTransProbR lam mu q alpha x s s' :=
      feedbackTransProbR_nonneg hlam hmu.le hq0 hq1 hα s
    simp only [feedbackKilledMatrixR, Real.coe_toNNReal _ hnone_nn,
      Real.coe_toNNReal _ (hsome_nn _)]
    rw [feedbackTransProbR_rowSum hx hden s]
    ring

/-- Bundled row-stochastic matrix for the $N$-case killed discrete-time jump chain. -/
def feedbackKilledRowStochasticN {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hx : 0 ≤ x) :
    Matrix.rowStochastic ℝ≥0 (FeedbackState (feedbackCutoff x)) :=
  ⟨feedbackKilledMatrixN lam mu q alpha x,
    feedbackKilledMatrixN_mem_rowStochastic hlam hmu hq0 hq1 hα hx⟩

/-- Bundled row-stochastic matrix for the $R$-case killed discrete-time jump chain. -/
def feedbackKilledRowStochasticR {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hx : 0 ≤ x) :
    Matrix.rowStochastic ℝ≥0 (FeedbackState (feedbackCutoff x)) :=
  ⟨feedbackKilledMatrixR lam mu q alpha x,
    feedbackKilledMatrixR_mem_rowStochastic hlam hmu hq0 hq1 hα hx⟩

/-- Canonical `ProbabilityTheory.Kernel` for the killed $N$-case discrete-time jump chain
on `FeedbackState (feedbackCutoff x)`. -/
def feedbackKilledKernelN {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hx : 0 ≤ x) :
    Kernel (FeedbackState (feedbackCutoff x)) (FeedbackState (feedbackCutoff x)) :=
  Matrix.rowStochastic.toKernel (feedbackKilledRowStochasticN hlam hmu hq0 hq1 hα hx)

/-- Canonical `ProbabilityTheory.Kernel` for the killed $R$-case discrete-time jump chain
on `FeedbackState (feedbackCutoff x)`. -/
def feedbackKilledKernelR {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hx : 0 ≤ x) :
    Kernel (FeedbackState (feedbackCutoff x)) (FeedbackState (feedbackCutoff x)) :=
  Matrix.rowStochastic.toKernel (feedbackKilledRowStochasticR hlam hmu hq0 hq1 hα hx)

instance instIsMarkovKernelFeedbackKilledKernelN {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hx : 0 ≤ x) :
    IsMarkovKernel (feedbackKilledKernelN hlam hmu hq0 hq1 hα hx) :=
  inferInstanceAs (IsMarkovKernel (Matrix.rowStochastic.toKernel _))

instance instIsMarkovKernelFeedbackKilledKernelR {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hx : 0 ≤ x) :
    IsMarkovKernel (feedbackKilledKernelR hlam hmu hq0 hq1 hα hx) :=
  inferInstanceAs (IsMarkovKernel (Matrix.rowStochastic.toKernel _))

@[simp]
lemma feedbackKilledKernelN_apply_none {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hx : 0 ≤ x) :
    feedbackKilledKernelN hlam hmu hq0 hq1 hα hx none = Measure.dirac none := by
  refine Measure.ext_iff_singleton.mpr fun b ↦ ?_
  rcases b with _ | s'
  · simp [feedbackKilledKernelN, feedbackKilledRowStochasticN, feedbackKilledMatrixN]
  · simp [feedbackKilledKernelN, feedbackKilledRowStochasticN, feedbackKilledMatrixN]

@[simp]
lemma feedbackKilledKernelN_apply_some_some {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hx : 0 ≤ x) (s s' : FeedbackTransient (feedbackCutoff x)) :
    (feedbackKilledKernelN hlam hmu hq0 hq1 hα hx (some s) {some s'}).toReal =
      feedbackTransProbN lam mu q alpha x s s' := by
  simp only [feedbackKilledKernelN, Matrix.rowStochastic.toKernel_apply_singleton,
    feedbackKilledRowStochasticN, feedbackKilledMatrixN, ENNReal.coe_toReal]
  exact Real.coe_toNNReal _ (feedbackTransProbN_nonneg hlam hmu.le hq0 hq1 hα s s')

@[simp]
lemma feedbackKilledKernelN_apply_some_none {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hx : 0 ≤ x) (s : FeedbackTransient (feedbackCutoff x)) :
    (feedbackKilledKernelN hlam hmu hq0 hq1 hα hx (some s) {none}).toReal =
      (alpha + if s.pos = 1 then mu * q else 0) / (lam + mu + alpha) := by
  simp only [feedbackKilledKernelN, Matrix.rowStochastic.toKernel_apply_singleton,
    feedbackKilledRowStochasticN, feedbackKilledMatrixN, ENNReal.coe_toReal]
  have hden_pos : 0 < lam + mu + alpha := by linarith
  exact Real.coe_toNNReal _ (by split_ifs <;> positivity)

@[simp]
lemma feedbackKilledKernelR_apply_none {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hx : 0 ≤ x) :
    feedbackKilledKernelR hlam hmu hq0 hq1 hα hx none = Measure.dirac none := by
  refine Measure.ext_iff_singleton.mpr fun b ↦ ?_
  rcases b with _ | s'
  · simp [feedbackKilledKernelR, feedbackKilledRowStochasticR, feedbackKilledMatrixR]
  · simp [feedbackKilledKernelR, feedbackKilledRowStochasticR, feedbackKilledMatrixR]

@[simp]
lemma feedbackKilledKernelR_apply_some_some {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hx : 0 ≤ x) (s s' : FeedbackTransient (feedbackCutoff x)) :
    (feedbackKilledKernelR hlam hmu hq0 hq1 hα hx (some s) {some s'}).toReal =
      feedbackTransProbR lam mu q alpha x s s' := by
  simp only [feedbackKilledKernelR, Matrix.rowStochastic.toKernel_apply_singleton,
    feedbackKilledRowStochasticR, feedbackKilledMatrixR, ENNReal.coe_toReal]
  exact Real.coe_toNNReal _ (feedbackTransProbR_nonneg hlam hmu.le hq0 hq1 hα s s')

@[simp]
lemma feedbackKilledKernelR_apply_some_none {lam mu q alpha x : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 0 ≤ alpha)
    (hx : 0 ≤ x) (s : FeedbackTransient (feedbackCutoff x)) :
    (feedbackKilledKernelR hlam hmu hq0 hq1 hα hx (some s) {none}).toReal =
      (alpha + if s.pos = 1 then mu * q else 0) / (lam + mu + alpha) := by
  simp only [feedbackKilledKernelR, Matrix.rowStochastic.toKernel_apply_singleton,
    feedbackKilledRowStochasticR, feedbackKilledMatrixR, ENNReal.coe_toReal]
  have hden_pos : 0 < lam + mu + alpha := by linarith
  exact Real.coe_toNNReal _ (by split_ifs <;> positivity)

end GeneratorsAndKernels

/-! ### 6. Intended-Domain Non-Vacuity Witness -/

section NonVacuity

/-- Intended-domain witness at $x = 3/2$ ($\lambda = 1, \mu = 1, q = 1/2, \alpha = 1/2$):
`FeedbackTransient` has $3$ states, `feedbackGenN` is a Markov generator, and
`feedbackKilledKernelN` is a genuine Markov kernel. -/
theorem feedbackModel_intendedDomain_witness :
    feedbackCutoff (3 / 2 : ℝ) = 2 ∧
      Fintype.card (FeedbackTransient (feedbackCutoff (3 / 2 : ℝ))) = 3 ∧
      (feedbackGenN 1 1 (1 / 2) (3 / 2)).IsMarkovGenerator ∧
      IsMarkovKernel (feedbackKilledKernelN (lam := 1) (mu := 1) (q := 1 / 2)
        (alpha := 1 / 2) (x := 3 / 2) zero_le_one zero_lt_one (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)) := by
  have hfl : feedbackCutoff (3 / 2 : ℝ) = 2 := by
    rw [feedbackCutoff_def]
    have hnat : ⌊(3 / 2 : ℝ)⌋₊ = 1 :=
      (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
    rw [hnat]
  refine ⟨hfl, ?_,
    isMarkovGenerator_feedbackGenN zero_le_one zero_le_one (by norm_num) (by norm_num),
    inferInstance⟩
  rw [card_feedbackTransient, hfl]

end NonVacuity

end Papers.arxiv_2507_11263
