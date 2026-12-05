module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Bilal, Xiaolong Xu,
   "Network-Optimised Spiking Neural Network (NOS) Scheduling for 6G O-RAN: Spectral Margin and
   Delay-Tail Control", arXiv:2510.11291 (v2), https://arxiv.org/abs/2510.11291. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11291.StabilityAndMargin

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Delay-Aware Characteristic Crossing Threshold, Refutations, and Envelope Verification

Formalization of the exact imaginary-axis characteristic crossing threshold
$k_\star(\Delta) = \inf \{k \ge 0 \mid \exists \omega \in \mathbb{R},\,
\det(\mathrm{i}\omega I_2 - J_{\mathrm{loc}} - k e^{-\mathrm{i}\omega \Delta} E) = 0\}$
for the delay characteristic equation (`\label{eq:delayCE}`, `References.tex:391–396`), together
with explicit counterexamples refuting the two Section IV-B claims (`References.tex:391–428`)
and a concrete verification of Corollary 1 (`\label{cor:envelope}`, `References.tex:407–428`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_11291.HasImagCrossing`,
  `Papers.arxiv_2510_11291.delayCrossingGainSet`,
  `Papers.arxiv_2510_11291.delayCrossingGainThreshold`,
  `Papers.arxiv_2510_11291.zero_mem_delayCrossingGainSet_of_b_sub_eq`,
  `Papers.arxiv_2510_11291.delayCrossingGainThreshold_zero_delay`:
  exact imaginary-axis crossing predicate, admissible crossing gain set, infimum threshold
  $k_\star(\Delta)$, zero-frequency crossing membership at $k = b - \bar{d}$, and identification
  with `kStarZero` at $\Delta = 0$.
* `Papers.arxiv_2510_11291.delayCrossingGainThreshold_eq_kStarZero_at_pos_delay_witness`,
  `Papers.arxiv_2510_11291.not_forall_delayCrossingGainThreshold_eq_kStarZero_imp_delay_eq_zero`:
  refutation of Section IV-B *"with equality only at $\Delta = 0$"* (`References.tex:395–396`)
  at the experimental parameters from Section V (`References.tex:558`),
  $(\bar{d}, a, b, \Delta) = (3/10, 1, 9/10, 1/10)$, where $\Delta > 0$ yet
  $k_\star(\Delta) = k_\star(0) = 3/5$.
* `Papers.arxiv_2510_11291.kStarZero_lt_delayCrossingGainThreshold_witness`,
  `Papers.arxiv_2510_11291.not_forall_delayCrossingGainThreshold_le_kStarZero`:
  refutation of Section IV-B *"One has $k_\star(\Delta) \le k_\star(0)$"*
  (`References.tex:395–396`) at the oscillatory regime
  $(\bar{d}, a, b, \Delta) = (3/10, 1, 2, 1/10)$, where $a \le b$ and $\Delta > 0$ yet
  $k_\star(0) = 7/10 < 71/100 \le k_\star(\Delta)$.
* `Papers.arxiv_2510_11291.kStarPade_lt_delayCrossingGainThreshold_witness`,
  `Papers.arxiv_2510_11291.corollary_envelope_verification_witness`:
  verification of Corollary 1 (`\label{cor:envelope}`, Section IV-B, `References.tex:407–428`),
  including the conservative Padé bound $k_{\star,\mathrm{Pade}}(\Delta) < k_\star(\Delta)$, the
  calibrated exponential envelope bound
  $k_\star^{\mathrm{env}}(\Delta) \le k_{\star,\mathrm{Pade}}(\Delta) < k_\star(\Delta)$, and
  slope matching at $\Delta = 0$.
-/

public section

namespace Papers.arxiv_2510_11291

/-! ### Section 1: Imaginary-Axis Crossing Set and Infimum Gain Threshold -/

/-- Existence of a real frequency $\omega \in \mathbb{R}$ at which the delay characteristic
determinant $\det(\mathrm{i}\omega I_2 - J_{\mathrm{loc}} - k e^{-\mathrm{i}\omega \Delta} E)$
vanishes. -/
@[expose] def HasImagCrossing (dBar a b Δ k : ℝ) : Prop :=
  ∃ ω : ℝ, delayCharDet dBar a b k Δ ((ω : ℂ) * Complex.I) = 0

/-- Definitional equation for `HasImagCrossing`. -/
lemma hasImagCrossing_def (dBar a b Δ k : ℝ) :
    HasImagCrossing dBar a b Δ k =
      (∃ ω : ℝ, delayCharDet dBar a b k Δ ((ω : ℂ) * Complex.I) = 0) := by rfl

/-- Characterization of `HasImagCrossing` via simultaneous vanishing of `delayBoundaryReal` and
`delayBoundaryImag`. -/
@[simp, grind =] theorem hasImagCrossing_iff (dBar a b Δ k : ℝ) :
    HasImagCrossing dBar a b Δ k ↔
      ∃ ω : ℝ, delayBoundaryReal dBar a b k Δ ω = 0 ∧
        delayBoundaryImag dBar a k Δ ω = 0 := by
  simp only [hasImagCrossing_def, delayCharDet_imagAxis_eq_zero_iff]

/-- Even symmetry of the real boundary function $\omega \mapsto \mathrm{delayBoundaryReal}(\omega)$.
-/
theorem delayBoundaryReal_neg (dBar a b k Δ ω : ℝ) :
    delayBoundaryReal dBar a b k Δ (-ω) = delayBoundaryReal dBar a b k Δ ω := by
  rw [delayBoundaryReal_def, delayBoundaryReal_def]
  simp only [neg_mul, Real.cos_neg, Real.sin_neg]
  ring

/-- Odd symmetry of the imaginary boundary function
$\omega \mapsto \mathrm{delayBoundaryImag}(\omega)$. -/
theorem delayBoundaryImag_neg (dBar a k Δ ω : ℝ) :
    delayBoundaryImag dBar a k Δ (-ω) = -delayBoundaryImag dBar a k Δ ω := by
  rw [delayBoundaryImag_def, delayBoundaryImag_def]
  simp only [neg_mul, Real.cos_neg, Real.sin_neg]
  ring

/-- Conjugation symmetry of the imaginary-axis delay characteristic determinant under
$\omega \mapsto -\omega$. -/
theorem delayCharDet_imagAxis_neg_iff (dBar a b k Δ ω : ℝ) :
    delayCharDet dBar a b k Δ (((-ω : ℝ) : ℂ) * Complex.I) = 0 ↔
      delayCharDet dBar a b k Δ ((ω : ℂ) * Complex.I) = 0 := by
  rw [delayCharDet_imagAxis_eq_zero_iff, delayCharDet_imagAxis_eq_zero_iff,
    delayBoundaryReal_neg, delayBoundaryImag_neg, neg_eq_zero]

/-- Reduction of `HasImagCrossing` to non-negative frequencies $\omega \ge 0$ by even/odd
boundary symmetry. -/
theorem hasImagCrossing_iff_nonneg (dBar a b Δ k : ℝ) :
    HasImagCrossing dBar a b Δ k ↔
      ∃ ω : ℝ, 0 ≤ ω ∧ delayBoundaryReal dBar a b k Δ ω = 0 ∧
        delayBoundaryImag dBar a k Δ ω = 0 := by
  rw [hasImagCrossing_iff]
  constructor
  · rintro ⟨ω, hre, him⟩
    rcases le_total 0 ω with hω | hω
    · exact ⟨ω, hω, hre, him⟩
    · refine ⟨-ω, neg_nonneg.mpr hω, ?_, ?_⟩
      · rw [delayBoundaryReal_neg]; exact hre
      · rw [delayBoundaryImag_neg, him, neg_zero]
  · rintro ⟨ω, _, hre, him⟩
    exact ⟨ω, hre, him⟩

/-- Evaluation of `delayBoundaryReal` at zero frequency $\omega = 0$:
$\mathrm{delayBoundaryReal}(\bar{d}, a, b, k, \Delta, 0) = a (b - \bar{d} - k)$. -/
@[simp, grind =] theorem delayBoundaryReal_zero (dBar a b k Δ : ℝ) :
    delayBoundaryReal dBar a b k Δ 0 = a * (b - dBar - k) := by
  rw [delayBoundaryReal_def]
  simp only [zero_mul, Real.cos_zero, Real.sin_zero]
  ring

/-- Evaluation of `delayBoundaryImag` at zero frequency $\omega = 0$:
$\mathrm{delayBoundaryImag}(\bar{d}, a, k, \Delta, 0) = 0$. -/
@[simp, grind =] theorem delayBoundaryImag_zero (dBar a k Δ : ℝ) :
    delayBoundaryImag dBar a k Δ 0 = 0 := by
  rw [delayBoundaryImag_def]
  simp only [zero_mul, Real.cos_zero, Real.sin_zero]
  ring

/-- Set of non-negative feedback gains $k \ge 0$ admitting an imaginary-axis crossing of the delay
characteristic determinant at delay $\Delta$. -/
@[expose] def delayCrossingGainSet (dBar a b Δ : ℝ) : Set ℝ :=
  {k : ℝ | 0 ≤ k ∧ HasImagCrossing dBar a b Δ k}

/-- Definitional equation for `delayCrossingGainSet`. -/
lemma delayCrossingGainSet_def (dBar a b Δ : ℝ) :
    delayCrossingGainSet dBar a b Δ = {k : ℝ | 0 ≤ k ∧ HasImagCrossing dBar a b Δ k} := by rfl

/-- Membership characterization for `delayCrossingGainSet`. -/
@[simp, grind =] theorem mem_delayCrossingGainSet (dBar a b Δ k : ℝ) :
    k ∈ delayCrossingGainSet dBar a b Δ ↔ 0 ≤ k ∧ HasImagCrossing dBar a b Δ k := by
  rw [delayCrossingGainSet_def]
  rfl

/-- The admissible crossing gain set `delayCrossingGainSet` is bounded below by $0$. -/
theorem bddBelow_delayCrossingGainSet (dBar a b Δ : ℝ) :
    BddBelow (delayCrossingGainSet dBar a b Δ) :=
  ⟨0, fun _ hk ↦ (mem_delayCrossingGainSet dBar a b Δ _).mp hk |>.1⟩

/-- Exact delay-aware critical feedback gain threshold
$k_\star(\Delta) = \inf \{k \ge 0 \mid \exists \omega \in \mathbb{R},\,
\det(\mathrm{i}\omega I_2 - J_{\mathrm{loc}} - k e^{-\mathrm{i}\omega \Delta} E) = 0\}$. -/
@[expose] noncomputable def delayCrossingGainThreshold (dBar a b Δ : ℝ) : ℝ :=
  sInf (delayCrossingGainSet dBar a b Δ)

/-- Definitional equation for `delayCrossingGainThreshold`. -/
lemma delayCrossingGainThreshold_def (dBar a b Δ : ℝ) :
    delayCrossingGainThreshold dBar a b Δ = sInf (delayCrossingGainSet dBar a b Δ) := by rfl

/-- The delay-aware critical gain threshold `delayCrossingGainThreshold` is always non-negative. -/
theorem delayCrossingGainThreshold_nonneg (dBar a b Δ : ℝ) :
    0 ≤ delayCrossingGainThreshold dBar a b Δ := by
  rw [delayCrossingGainThreshold_def]
  by_cases hne : (delayCrossingGainSet dBar a b Δ).Nonempty
  · exact le_csInf hne fun _ hk ↦ (mem_delayCrossingGainSet dBar a b Δ _).mp hk |>.1
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- At zero frequency $s = 0$, the delay characteristic determinant vanishes identically at the
static bifurcation gain $k = b - \bar{d}$ for every delay $\Delta \in \mathbb{R}$. -/
theorem delayCharDet_zero_of_b_sub (dBar a b Δ : ℝ) :
    delayCharDet dBar a b (b - dBar) Δ 0 = 0 := by
  rw [delayCharDet_eq]
  simp only [zero_sub, neg_zero, zero_mul, Complex.exp_zero, mul_one, zero_add]
  push_cast
  ring

/-- Zero-frequency bifurcation membership: whenever $0 \le b - \bar{d}$, the static saddle-node
gain $k = b - \bar{d}$ belongs to `delayCrossingGainSet` for every delay $\Delta$, witnessed by
$\omega = 0$ where $\det(0 \cdot I_2 - J_{\mathrm{loc}} - (b - \bar{d}) E) = 0$. -/
theorem zero_mem_delayCrossingGainSet_of_b_sub_eq {dBar a b Δ : ℝ} (h : 0 ≤ b - dBar) :
    b - dBar ∈ delayCrossingGainSet dBar a b Δ := by
  rw [mem_delayCrossingGainSet, hasImagCrossing_def]
  refine ⟨h, 0, ?_⟩
  simpa using delayCharDet_zero_of_b_sub dBar a b Δ

/-- Upper bound on the delay-aware crossing threshold by the zero-frequency bifurcation gain
$b - \bar{d}$ whenever $0 \le b - \bar{d}$. -/
theorem delayCrossingGainThreshold_le_b_sub {dBar a b Δ : ℝ} (h : 0 ≤ b - dBar) :
    delayCrossingGainThreshold dBar a b Δ ≤ b - dBar :=
  csInf_le (bddBelow_delayCrossingGainSet dBar a b Δ)
    (zero_mem_delayCrossingGainSet_of_b_sub_eq h)

/-- Consistency at zero delay: for $a > 0$ and $0 \le k_\star(0, \bar{d}, a, b)$, the infimum
crossing threshold `delayCrossingGainThreshold dBar a b 0` coincides with `kStarZero dBar a b`. -/
theorem delayCrossingGainThreshold_zero_delay {a : ℝ} (ha : 0 < a) {dBar b : ℝ}
    (hk : 0 ≤ kStarZero dBar a b) :
    delayCrossingGainThreshold dBar a b 0 = kStarZero dBar a b := by
  have hmem : kStarZero dBar a b ∈ delayCrossingGainSet dBar a b 0 :=
    (mem_delayCrossingGainSet dBar a b 0 (kStarZero dBar a b)).mpr
      ⟨hk, omegaZero a b, delayCharDet_zero_delay_kStarZero_omegaZero ha.le dBar b⟩
  rw [delayCrossingGainThreshold_def]
  refine le_antisymm (csInf_le (bddBelow_delayCrossingGainSet dBar a b 0) hmem) ?_
  refine le_csInf ⟨kStarZero dBar a b, hmem⟩ fun k hk_mem ↦ ?_
  by_contra! hk_lt
  obtain ⟨_, ω, hdet⟩ := (mem_delayCrossingGainSet dBar a b 0 k).mp hk_mem
  rw [delayCharDet_zero_delay] at hdet
  have hre : ((ω : ℂ) * Complex.I).re < 0 :=
    (hurwitz_charQuadraticZeroDelay_iff ha dBar b k).mpr hk_lt ((ω : ℂ) * Complex.I) hdet
  simp at hre

/-! ### Section 2: Trigonometric Exclusion Bounds on $(0, 2)$ and $[2, \infty)$ -/

private lemma delayBoundaryImag_witness_pos {k ω : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 71 / 100)
    (hω0 : 0 < ω) (hω2 : ω < 2) :
    0 < delayBoundaryImag (3 / 10) 1 k (1 / 10) ω := by
  rw [delayBoundaryImag_def]
  set x : ℝ := ω * (1 / 10) with hx
  have hx0 : 0 < x := by positivity
  have hx_ub : x ≤ 1 / 5 := by linarith [hx]
  have hcos : Real.cos x ≤ 1 := Real.cos_le_one x
  have hsin_cube : x - x ^ 3 / 6 ≤ Real.sin x := Real.sin_ge_sub_cube hx0.le
  have hx3 : x ^ 3 ≤ x / 25 := by
    have hxsq : x ^ 2 ≤ 1 / 25 := by nlinarith
    nlinarith
  have hsin : (9 / 100 : ℝ) * ω ≤ Real.sin x := by
    have h1 : (9 / 10 : ℝ) * x ≤ x - x ^ 3 / 6 := by linarith
    have h2 : (9 / 10 : ℝ) * x = (9 / 100 : ℝ) * ω := by rw [hx]; ring
    linarith
  have hterm : ω * Real.cos x - 1 * Real.sin x ≤ (91 / 100 : ℝ) * ω := by
    have hωcos : ω * Real.cos x ≤ ω := by nlinarith
    linarith
  have hmul :
      k * (ω * Real.cos x - 1 * Real.sin x) ≤ (71 / 100 : ℝ) * ((91 / 100 : ℝ) * ω) := by
    rcases le_total 0 (ω * Real.cos x - 1 * Real.sin x) with hpos | hneg
    · exact mul_le_mul hk1 hterm hpos (by norm_num)
    · have h1 : k * (ω * Real.cos x - 1 * Real.sin x) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hk0 hneg
      have h2 : (0 : ℝ) ≤ (71 / 100 : ℝ) * ((91 / 100 : ℝ) * ω) := by positivity
      linarith
  linarith

private lemma delayBoundaryReal_witness_neg {b k ω : ℝ} (hb : b ≤ 2) (hk0 : 0 ≤ k)
    (hk1 : k ≤ 71 / 100) (hω2 : 2 ≤ ω) :
    delayBoundaryReal (3 / 10) 1 b k (1 / 10) ω < 0 := by
  rw [delayBoundaryReal_def]
  have hcos : -1 ≤ Real.cos (ω * (1 / 10)) := Real.neg_one_le_cos _
  have hsin : -1 ≤ Real.sin (ω * (1 / 10)) := Real.neg_one_le_sin _
  have hωpos : 0 < ω := by linarith
  have hωsin : -ω ≤ ω * Real.sin (ω * (1 / 10)) := by nlinarith
  have hcomb : -(1 + ω) ≤ 1 * Real.cos (ω * (1 / 10)) + ω * Real.sin (ω * (1 / 10)) := by
    linarith
  have hkmul : -((71 / 100 : ℝ) * (1 + ω)) ≤
      k * (1 * Real.cos (ω * (1 / 10)) + ω * Real.sin (ω * (1 / 10))) := by
    have h1 : -(k * (1 + ω)) ≤
        k * (1 * Real.cos (ω * (1 / 10)) + ω * Real.sin (ω * (1 / 10))) := by
      have := mul_le_mul_of_nonneg_left hcomb hk0
      linarith
    have h2 : k * (1 + ω) ≤ (71 / 100 : ℝ) * (1 + ω) :=
      mul_le_mul_of_nonneg_right hk1 (by linarith)
    linarith
  have hquad : (0 : ℝ) ≤ (ω - 2) * (ω + 129 / 100) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

private lemma not_hasImagCrossing_witness {b k : ℝ} (hb : b ≤ 2) (hk0 : 0 ≤ k)
    (hk1 : k ≤ 71 / 100) (hkb : k < b - 3 / 10) :
    ¬ HasImagCrossing (3 / 10) 1 b (1 / 10) k := by
  rw [hasImagCrossing_iff_nonneg]
  rintro ⟨ω, hω0, hre, him⟩
  rcases eq_or_lt_of_le hω0 with rfl | hωpos
  · rw [delayBoundaryReal_zero] at hre
    linarith
  · rcases lt_or_ge ω 2 with hω2 | hω2
    · exact (delayBoundaryImag_witness_pos hk0 hk1 hωpos hω2).ne' him
    · exact (delayBoundaryReal_witness_neg hb hk0 hk1 hω2).ne hre

/-! ### Section 3: Refutation of Section IV-B Uniqueness at Section V Parameters -/

/-- At parameters $(\bar{d}, a, b) = (3/10, 1, 9/10)$ and strictly positive delay
$\Delta = 1/10$, no feedback gain $k \in [0, 3/5)$ admits an imaginary-axis characteristic root. -/
theorem not_hasImagCrossing_sectionV_pos_delay :
    ∀ k ∈ Set.Ico (0 : ℝ) (3 / 5), ¬ HasImagCrossing (3 / 10) 1 (9 / 10) (1 / 10) k := by
  rintro k ⟨hk0, hk1⟩
  exact not_hasImagCrossing_witness (by norm_num) hk0 (by linarith) (by linarith)

/-- Exact value $k_\star(1/10) = 3/5$ of the delay-crossing gain threshold at parameters
$(\bar{d}, a, b) = (3/10, 1, 9/10)$ and positive delay $\Delta = 1/10$. -/
theorem delayCrossingGainThreshold_sectionV_pos_delay_eq :
    delayCrossingGainThreshold (3 / 10) 1 (9 / 10) (1 / 10) = 3 / 5 := by
  have hb_eq : (9 / 10 : ℝ) - 3 / 10 = 3 / 5 := by norm_num
  have hmem : (3 / 5 : ℝ) ∈ delayCrossingGainSet (3 / 10) 1 (9 / 10) (1 / 10) := by
    rw [← hb_eq]
    exact zero_mem_delayCrossingGainSet_of_b_sub_eq (by linarith)
  rw [delayCrossingGainThreshold_def]
  refine le_antisymm (csInf_le (bddBelow_delayCrossingGainSet _ _ _ _) hmem) ?_
  refine le_csInf ⟨3 / 5, hmem⟩ fun k hk_mem ↦ ?_
  by_contra! hk_lt
  obtain ⟨hk0, _⟩ := (mem_delayCrossingGainSet _ _ _ _ _).mp hk_mem
  exact not_hasImagCrossing_sectionV_pos_delay k ⟨hk0, hk_lt⟩ hk_mem.2

/-- Exact zero-delay threshold $k_\star(0) = 3/5$ at parameters
$(\bar{d}, a, b) = (3/10, 1, 9/10)$. -/
theorem kStarZero_sectionV_eq : kStarZero (3 / 10) 1 (9 / 10) = 3 / 5 := by
  rw [kStarZero_eq_sub_right_of_le (by norm_num : (9 / 10 : ℝ) ≤ 1)]
  norm_num

/-- **Equality Witness at Positive Delay**: at parameters
$(\bar{d}, a, b) = (3/10, 1, 9/10)$ and strictly positive delay $\Delta = 1/10 > 0$, the exact
delay-crossing gain threshold equals the zero-delay threshold $k_\star(0) = 3/5$, refuting the
claim *"with equality only at $\Delta = 0$"*. -/
theorem delayCrossingGainThreshold_eq_kStarZero_at_pos_delay_witness :
    delayCrossingGainThreshold (3 / 10) 1 (9 / 10) (1 / 10) =
      kStarZero (3 / 10) 1 (9 / 10) := by
  rw [delayCrossingGainThreshold_sectionV_pos_delay_eq, kStarZero_sectionV_eq]

/-- Coincidence of the positive-delay threshold $k_\star(1/10)$ with the zero-delay threshold
$k_\star(0)$ at parameters $(\bar{d}, a, b) = (3/10, 1, 9/10)$. -/
theorem delayCrossingGainThreshold_pos_delay_eq_zero_delay_witness :
    delayCrossingGainThreshold (3 / 10) 1 (9 / 10) (1 / 10) =
      delayCrossingGainThreshold (3 / 10) 1 (9 / 10) 0 := by
  have hk0 : 0 ≤ kStarZero (3 / 10) 1 (9 / 10) := by
    rw [kStarZero_sectionV_eq]
    norm_num
  rw [delayCrossingGainThreshold_zero_delay (by norm_num) hk0,
    delayCrossingGainThreshold_eq_kStarZero_at_pos_delay_witness]

/-- Direct negation of the universal uniqueness claim *"One has $k_\star(\Delta) \le k_\star(0)$
with equality only at $\Delta = 0$"* over positive parameters with $k_\star(0) > 0$ and
$\Delta \ge 0$. -/
theorem not_forall_delayCrossingGainThreshold_eq_kStarZero_imp_delay_eq_zero :
    ¬ (∀ dBar a b Δ : ℝ, 0 < dBar → 0 < a → 0 < b → 0 < kStarZero dBar a b → 0 ≤ Δ →
      delayCrossingGainThreshold dBar a b Δ = kStarZero dBar a b → Δ = 0) := by
  intro h
  have hk0 : 0 < kStarZero (3 / 10) 1 (9 / 10) := by
    rw [kStarZero_sectionV_eq]
    norm_num
  have hΔ : (1 / 10 : ℝ) = 0 :=
    h (3 / 10) 1 (9 / 10) (1 / 10) (by norm_num) (by norm_num) (by norm_num) hk0 (by norm_num)
      delayCrossingGainThreshold_eq_kStarZero_at_pos_delay_witness
  norm_num at hΔ

/-! ### Section 4: Refutation of Monotonicity $k_\star(\Delta) \le k_\star(0)$ -/

/-- At $(\bar{d}, a, b) = (3/10, 1, 2)$ and positive delay $\Delta = 1/10$, no feedback gain
$k \in [0, 71/100]$ admits an imaginary-axis characteristic root. -/
theorem not_hasImagCrossing_oscillatory_pos_delay :
    ∀ k ∈ Set.Icc (0 : ℝ) (71 / 100), ¬ HasImagCrossing (3 / 10) 1 2 (1 / 10) k := by
  rintro k ⟨hk0, hk1⟩
  exact not_hasImagCrossing_witness le_rfl hk0 hk1 (by linarith)

/-- Lower bound $71/100 \le k_\star(1/10)$ at $(\bar{d}, a, b) = (3/10, 1, 2)$ and positive delay
$\Delta = 1/10$. -/
theorem le_delayCrossingGainThreshold_oscillatory_pos_delay :
    (71 / 100 : ℝ) ≤ delayCrossingGainThreshold (3 / 10) 1 2 (1 / 10) := by
  have hmem : (17 / 10 : ℝ) ∈ delayCrossingGainSet (3 / 10) 1 2 (1 / 10) := by
    have hb_eq : (2 : ℝ) - 3 / 10 = 17 / 10 := by norm_num
    rw [← hb_eq]
    exact zero_mem_delayCrossingGainSet_of_b_sub_eq (by linarith)
  rw [delayCrossingGainThreshold_def]
  refine le_csInf ⟨17 / 10, hmem⟩ fun k hk_mem ↦ ?_
  by_contra! hk_lt
  obtain ⟨hk0, _⟩ := (mem_delayCrossingGainSet _ _ _ _ _).mp hk_mem
  exact not_hasImagCrossing_oscillatory_pos_delay k ⟨hk0, hk_lt.le⟩ hk_mem.2

/-- Exact zero-delay threshold $k_\star(0) = 7/10$ at $(\bar{d}, a, b) = (3/10, 1, 2)$. -/
theorem kStarZero_oscillatory_eq : kStarZero (3 / 10) 1 2 = 7 / 10 := by
  rw [kStarZero_eq_sub_left_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  norm_num

/-- **Strict Increase Witness Under Positive Delay**: at
$(\bar{d}, a, b) = (3/10, 1, 2)$ (satisfying $0 < a \le b$ and $k_\star(0) = 7/10 > 0$) and
strictly positive delay $\Delta = 1/10 > 0$, the exact delay-crossing threshold satisfies
$k_\star(0) = 7/10 < 71/100 \le k_\star(1/10)$, directly refuting the claim
*"One has $k_\star(\Delta) \le k_\star(0)$"*. -/
theorem kStarZero_lt_delayCrossingGainThreshold_witness :
    kStarZero (3 / 10) 1 2 < delayCrossingGainThreshold (3 / 10) 1 2 (1 / 10) := by
  have hlb := le_delayCrossingGainThreshold_oscillatory_pos_delay
  rw [kStarZero_oscillatory_eq]
  linarith

/-- Strict increase $k_\star(0) < k_\star(1/10)$ of the exact delay-crossing gain threshold at
$(\bar{d}, a, b) = (3/10, 1, 2)$. -/
theorem delayCrossingGainThreshold_zero_delay_lt_pos_delay_witness :
    delayCrossingGainThreshold (3 / 10) 1 2 0 <
      delayCrossingGainThreshold (3 / 10) 1 2 (1 / 10) := by
  have hk0 : 0 ≤ kStarZero (3 / 10) 1 2 := by
    rw [kStarZero_oscillatory_eq]
    norm_num
  rw [delayCrossingGainThreshold_zero_delay (by norm_num) hk0]
  exact kStarZero_lt_delayCrossingGainThreshold_witness

/-- Direct negation of the universal monotonicity claim *"One has $k_\star(\Delta) \le k_\star(0)$"*
even when restricted to strictly positive parameters in the oscillatory regime $a \le b$ with
$k_\star(0) > 0$ and $\Delta \ge 0$. -/
theorem not_forall_delayCrossingGainThreshold_le_kStarZero :
    ¬ (∀ dBar a b Δ : ℝ, 0 < dBar → 0 < a → a ≤ b → 0 < kStarZero dBar a b → 0 ≤ Δ →
      delayCrossingGainThreshold dBar a b Δ ≤ kStarZero dBar a b) := by
  intro h
  have hk0 : 0 < kStarZero (3 / 10) 1 2 := by
    rw [kStarZero_oscillatory_eq]
    norm_num
  have hle := h (3 / 10) 1 2 (1 / 10) (by norm_num) (by norm_num) (by norm_num) hk0 (by norm_num)
  linarith [kStarZero_lt_delayCrossingGainThreshold_witness]

/-- Every non-negative feedback gain $k \ge 0$ admitting an imaginary-axis characteristic root at
any real frequency $\omega \in \mathbb{R}$ (in particular, any positive frequency $\omega > 0$) for
$(\bar{d}, a, b, \Delta) = (3/10, 1, 2, 1/10)$ strictly exceeds $k_\star(0) = 7/10$. -/
theorem forall_imagCrossing_gt_kStarZero_oscillatory_witness :
    ∀ k ≥ 0, ∀ ω : ℝ,
      delayCharDet (3 / 10) 1 2 k (1 / 10) ((ω : ℂ) * Complex.I) = 0 →
      kStarZero (3 / 10) 1 2 < k := by
  intro k hk0 ω hdet
  have hk_gt : (71 / 100 : ℝ) < k := by
    by_contra! hk1
    exact not_hasImagCrossing_oscillatory_pos_delay k ⟨hk0, hk1⟩ ⟨ω, hdet⟩
  rw [kStarZero_oscillatory_eq]
  linarith

/-! ### Section 5: Verification of Corollary 1 on the Oscillatory Witness -/

/-- Exact zero-delay crossing frequency $\omega_0(1, 2) = 1$ on the oscillatory witness. -/
theorem omegaZero_oscillatory_eq : omegaZero 1 2 = 1 := by
  rw [omegaZero_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  norm_num

/-- Exact first-order Padé threshold $k_{\star,\mathrm{Pade}}(7/10, 1, 1/10) = 2/3$ on the
oscillatory witness. -/
theorem kStarPade_oscillatory_eq :
    kStarPade (kStarZero (3 / 10) 1 2) (omegaZero 1 2) (1 / 10) = 2 / 3 := by
  rw [kStarZero_oscillatory_eq, omegaZero_oscillatory_eq, kStarPade_def]
  norm_num

/-- Conservative Padé lower bound on the oscillatory witness:
$k_{\star,\mathrm{Pade}}(k_\star(0), \omega_0, \Delta) = 2/3 < k_\star(\Delta)$. -/
theorem kStarPade_lt_delayCrossingGainThreshold_witness :
    kStarPade (kStarZero (3 / 10) 1 2) (omegaZero 1 2) (1 / 10) <
      delayCrossingGainThreshold (3 / 10) 1 2 (1 / 10) := by
  have hlb := le_delayCrossingGainThreshold_oscillatory_pos_delay
  rw [kStarPade_oscillatory_eq]
  linarith

/-- Conservative calibrated exponential envelope bound on the oscillatory witness:
$k_\star^{\mathrm{env}}(k_\star(0), 2/\omega_0, \Delta) < k_\star(\Delta)$. -/
theorem kStarEnvelope_lt_delayCrossingGainThreshold_witness :
    kStarEnvelope (kStarZero (3 / 10) 1 2) (2 / omegaZero 1 2) (1 / 10) <
      delayCrossingGainThreshold (3 / 10) 1 2 (1 / 10) := by
  have hk0 : 0 ≤ kStarZero (3 / 10) 1 2 := by
    rw [kStarZero_oscillatory_eq]
    norm_num
  have hω0 : 0 < omegaZero 1 2 := by
    rw [omegaZero_oscillatory_eq]
    norm_num
  exact lt_of_le_of_lt (kStarEnvelope_le_kStarPade hk0 hω0 (by norm_num))
    kStarPade_lt_delayCrossingGainThreshold_witness

/-- Complete delay-envelope verification on the oscillatory positive-delay witness
$(\bar{d}, a, b, \Delta) = (3/10, 1, 2, 1/10)$:
1. $(k_\star(0), \omega_0)$ solves the zero-delay imaginary-axis characteristic equation;
2. $\tau_{\mathrm{ctrl}} = 2 / \omega_0$ matches the $\Delta = 0$ derivative of the exponential
   envelope and the first-order Padé approximation;
3. the conservative ordering
   $k_\star^{\mathrm{env}}(\Delta) \le k_{\star,\mathrm{Pade}}(\Delta) < k_\star(\Delta)$ holds. -/
theorem corollary_envelope_verification_witness :
    delayCharDet (3 / 10) 1 2 (kStarZero (3 / 10) 1 2) 0
        ((omegaZero 1 2 : ℂ) * Complex.I) = 0 ∧
      deriv (kStarEnvelope (kStarZero (3 / 10) 1 2) (2 / omegaZero 1 2)) 0 =
        deriv (kStarPade (kStarZero (3 / 10) 1 2) (omegaZero 1 2)) 0 ∧
      kStarEnvelope (kStarZero (3 / 10) 1 2) (2 / omegaZero 1 2) (1 / 10) ≤
        kStarPade (kStarZero (3 / 10) 1 2) (omegaZero 1 2) (1 / 10) ∧
      kStarPade (kStarZero (3 / 10) 1 2) (omegaZero 1 2) (1 / 10) <
        delayCrossingGainThreshold (3 / 10) 1 2 (1 / 10) := by
  have hk0 : 0 ≤ kStarZero (3 / 10) 1 2 := by
    rw [kStarZero_oscillatory_eq]
    norm_num
  have hω0 : 0 < omegaZero 1 2 := by
    rw [omegaZero_oscillatory_eq]
    norm_num
  exact ⟨delayCharDet_zero_delay_kStarZero_omegaZero (by norm_num) (3 / 10) 2,
    deriv_kStarEnvelope_zero_eq_deriv_kStarPade_zero _ hω0.ne',
    kStarEnvelope_le_kStarPade hk0 hω0 (by norm_num),
    kStarPade_lt_delayCrossingGainThreshold_witness⟩

end Papers.arxiv_2510_11291
