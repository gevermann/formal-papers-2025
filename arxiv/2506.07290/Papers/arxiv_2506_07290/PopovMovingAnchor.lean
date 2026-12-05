module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Alcala, Yat Tin Chow, Mahesh Sunkula,
   "Stochastic Moving Anchor Algorithms and a Popov's Scheme with Moving Anchor",
   arXiv:2506.07290, https://arxiv.org/abs/2506.07290. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_07290.ClassicalAnchoredPopov
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Popov's Schemes with Moving Anchor (Versions 1 and 2)

This module re-exports `Papers.arxiv_2506_07290.ClassicalAnchoredPopov` (Section 3.3) and
formalizes Popov's schemes with moving anchor from `arXiv:2506.07290` (Section 5) in Lean with
standard axioms on arbitrary real vector spaces `[AddCommGroup E] [Module ℝ E]`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2506_07290`:

- **Popov's scheme with moving anchor (Versions 1 and 2, ascending and descending anchors)**:
  `movingAnchorPopovV1`, `movingAnchorPopovV1Iterate`, `movingAnchorPopovV1Anchor`,
  `movingAnchorPopovV1Extrapolator`, `movingAnchorPopovV1Pos`, `movingAnchorPopovV1Neg`,
  `movingAnchorPopovV2`, `movingAnchorPopovV2Iterate`, `movingAnchorPopovV2Anchor`,
  `movingAnchorPopovV2Extrapolator`, `movingAnchorPopovV2Pos`, `movingAnchorPopovV2Neg`.
- **Structural equivalences, single-evaluation caching, and stationarity**:
  fixed-anchor recovery at $\gamma = 0$ (`movingAnchorPopovV1Iterate_zero_gamma`,
  `movingAnchorPopovV2Iterate_zero_gamma`), single-operator-evaluation caching and
  extrapolator-only oracle invariance of Version 2 (`movingAnchorPopovV2Cached`,
  `movingAnchorPopovV2_eq_cached`, `movingAnchorPopovV2_extrapolator_succ_single_eval`,
  `movingAnchorPopovV2_congr_extrapolators`), generalized moving-anchor two-step extrapolator
  elimination (`movingAnchorPopovV1_extrapolator_two_step`,
  `movingAnchorPopovV2_extrapolator_two_step`, `movingAnchorPopovV2_anchor_succ_eq_of_eta_ne_zero`),
  and fixed-point stationarity at operator zeros $G(z^*) = 0$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2506.07290v1`):

- Section 5, `\eqref{version_1}`–`\eqref{version_2}` (`\label{sec: MAP_section}`, lines 660–686):
  `movingAnchorPopovV1`, `movingAnchorPopovV1Pos`, `movingAnchorPopovV1Neg`,
  `movingAnchorPopovV2`, `movingAnchorPopovV2Pos`, `movingAnchorPopovV2Neg`, and structural
  bridges.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_07290

/-! ### 1. Popov's Scheme with Moving Anchor: Versions 1 and 2 -/

section MovingAnchorPopov

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma convex_self_smul (β : ℝ) (u : E) : β • u + (1 - β) • u = u := by
  rw [← add_smul, add_sub_cancel, one_smul]

private lemma smul_step_elim {ηCurr ηNext : ℝ} (hη : ηCurr ≠ 0) (b zNext g : E)
    (hz : zNext = b - ηCurr • g) :
    ηNext • g = (ηNext / ηCurr) • (b - zNext) := by
  have hsub : b - zNext = ηCurr • g := by rw [hz, sub_sub_cancel]
  rw [hsub, smul_smul, div_mul_cancel₀ ηNext hη]

/-- State trajectory `(z^k, zBar^k, zHat^{k-1})` of **Popov's Scheme with Moving Anchor Version 1
(Last Iterate Direction)** with anchor weights `β : ℕ → ℝ`, step sizes `η : ℕ → ℝ`, signed anchor
step sizes `γ : ℕ → ℝ` (updating $\bar{z}^{k+1} = \bar{z}^k + \gamma_{k+1} G(z^{k+1})$, so `+γ`
gives the ascending variant and `-γ` gives the descending variant), initial iterate `z₀ : E`,
initial anchor `zBar₀ : E`, and initial extrapolator `zHatInit : E`. -/
def movingAnchorPopovV1 (G : E → E) (β η γ : ℕ → ℝ) (z₀ zBar₀ zHatInit : E) :
    ℕ → E × E × E
  | 0 => (z₀, zBar₀, zHatInit)
  | k + 1 =>
    let s := movingAnchorPopovV1 G β η γ z₀ zBar₀ zHatInit k
    let base := β k • s.2.1 + (1 - β k) • s.1
    let zHat := base - η k • G s.2.2
    let zNext := base - η k • G zHat
    let zBarNext := s.2.1 + γ (k + 1) • G zNext
    (zNext, zBarNext, zHat)

/-- Primary iterate $z^k$ of Moving-Anchor Popov Version 1 at step `k`. -/
def movingAnchorPopovV1Iterate (G : E → E) (β η γ : ℕ → ℝ) (z₀ zBar₀ zHatInit : E) (k : ℕ) : E :=
  (movingAnchorPopovV1 G β η γ z₀ zBar₀ zHatInit k).1

/-- Moving anchor $\bar{z}^k$ of Moving-Anchor Popov Version 1 at step `k`. -/
def movingAnchorPopovV1Anchor (G : E → E) (β η γ : ℕ → ℝ) (z₀ zBar₀ zHatInit : E) (k : ℕ) : E :=
  (movingAnchorPopovV1 G β η γ z₀ zBar₀ zHatInit k).2.1

/-- Extrapolator $\hat{z}^k = \beta_k \bar{z}^k + (1 - \beta_k) z^k - \eta_k G(\hat{z}^{k-1})$ of
Moving-Anchor Popov Version 1 at step `k`. -/
def movingAnchorPopovV1Extrapolator (G : E → E) (β η γ : ℕ → ℝ) (z₀ zBar₀ zHatInit : E)
    (k : ℕ) : E :=
  let s := movingAnchorPopovV1 G β η γ z₀ zBar₀ zHatInit k
  β k • s.2.1 + (1 - β k) • s.1 - η k • G s.2.2

/-- Ascending (`+ γ_{k+1}`) variant of Moving-Anchor Popov Version 1. -/
def movingAnchorPopovV1Pos (G : E → E) (β η γ : ℕ → ℝ) (z₀ zBar₀ zHatInit : E) :
    ℕ → E × E × E :=
  movingAnchorPopovV1 G β η γ z₀ zBar₀ zHatInit

/-- Descending (`- γ_{k+1}`) variant of Moving-Anchor Popov Version 1. -/
def movingAnchorPopovV1Neg (G : E → E) (β η γ : ℕ → ℝ) (z₀ zBar₀ zHatInit : E) :
    ℕ → E × E × E :=
  movingAnchorPopovV1 G β η (-γ) z₀ zBar₀ zHatInit

lemma movingAnchorPopovV1Iterate_def (G : E → E) (β η γ : ℕ → ℝ) (z₀ zBar₀ zHatInit : E) (k : ℕ) :
    movingAnchorPopovV1Iterate G β η γ z₀ zBar₀ zHatInit k =
      (movingAnchorPopovV1 G β η γ z₀ zBar₀ zHatInit k).1 := rfl

lemma movingAnchorPopovV1Anchor_def (G : E → E) (β η γ : ℕ → ℝ) (z₀ zBar₀ zHatInit : E) (k : ℕ) :
    movingAnchorPopovV1Anchor G β η γ z₀ zBar₀ zHatInit k =
      (movingAnchorPopovV1 G β η γ z₀ zBar₀ zHatInit k).2.1 := rfl

lemma movingAnchorPopovV1Extrapolator_def (G : E → E) (β η γ : ℕ → ℝ) (z₀ zBar₀ zHatInit : E)
    (k : ℕ) :
    movingAnchorPopovV1Extrapolator G β η γ z₀ zBar₀ zHatInit k =
      β k • (movingAnchorPopovV1 G β η γ z₀ zBar₀ zHatInit k).2.1 +
        (1 - β k) • (movingAnchorPopovV1 G β η γ z₀ zBar₀ zHatInit k).1 -
        η k • G (movingAnchorPopovV1 G β η γ z₀ zBar₀ zHatInit k).2.2 := rfl

lemma movingAnchorPopovV1Pos_def (G : E → E) (β η γ : ℕ → ℝ) (z₀ zBar₀ zHatInit : E) :
    movingAnchorPopovV1Pos G β η γ z₀ zBar₀ zHatInit =
      movingAnchorPopovV1 G β η γ z₀ zBar₀ zHatInit := rfl

lemma movingAnchorPopovV1Neg_def (G : E → E) (β η γ : ℕ → ℝ) (z₀ zBar₀ zHatInit : E) :
    movingAnchorPopovV1Neg G β η γ z₀ zBar₀ zHatInit =
      movingAnchorPopovV1 G β η (-γ) z₀ zBar₀ zHatInit := rfl

@[simp] lemma movingAnchorPopovV1_zero (G : E → E) (β η γ : ℕ → ℝ) (z₀ zBar₀ zHatInit : E) :
    movingAnchorPopovV1 G β η γ z₀ zBar₀ zHatInit 0 = (z₀, zBar₀, zHatInit) := rfl

lemma movingAnchorPopovV1_succ (G : E → E) (β η γ : ℕ → ℝ) (z₀ zBar₀ zHatInit : E) (k : ℕ) :
    movingAnchorPopovV1 G β η γ z₀ zBar₀ zHatInit (k + 1) =
      (movingAnchorPopovV1Iterate G β η γ z₀ zBar₀ zHatInit (k + 1),
        movingAnchorPopovV1Anchor G β η γ z₀ zBar₀ zHatInit (k + 1),
        movingAnchorPopovV1Extrapolator G β η γ z₀ zBar₀ zHatInit k) := rfl

@[simp] lemma movingAnchorPopovV1Iterate_zero (G : E → E) (β η γ : ℕ → ℝ)
    (z₀ zBar₀ zHatInit : E) :
    movingAnchorPopovV1Iterate G β η γ z₀ zBar₀ zHatInit 0 = z₀ := rfl

@[simp] lemma movingAnchorPopovV1Anchor_zero (G : E → E) (β η γ : ℕ → ℝ)
    (z₀ zBar₀ zHatInit : E) :
    movingAnchorPopovV1Anchor G β η γ z₀ zBar₀ zHatInit 0 = zBar₀ := rfl

@[simp] lemma movingAnchorPopovV1Extrapolator_zero (G : E → E) (β η γ : ℕ → ℝ)
    (z₀ zBar₀ zHatInit : E) :
    movingAnchorPopovV1Extrapolator G β η γ z₀ zBar₀ zHatInit 0 =
      β 0 • zBar₀ + (1 - β 0) • z₀ - η 0 • G zHatInit := rfl

/-- Extrapolator recurrence $\hat{z}^{k+1} = \beta_{k+1}\bar{z}^{k+1} + (1 - \beta_{k+1}) z^{k+1}
- \eta_{k+1} G(\hat{z}^k)$ for Moving-Anchor Popov Version 1. -/
@[simp] theorem movingAnchorPopovV1Extrapolator_succ (G : E → E) (β η γ : ℕ → ℝ)
    (z₀ zBar₀ zHatInit : E) (k : ℕ) :
    movingAnchorPopovV1Extrapolator G β η γ z₀ zBar₀ zHatInit (k + 1) =
      β (k + 1) • movingAnchorPopovV1Anchor G β η γ z₀ zBar₀ zHatInit (k + 1) +
        (1 - β (k + 1)) • movingAnchorPopovV1Iterate G β η γ z₀ zBar₀ zHatInit (k + 1) -
        η (k + 1) • G (movingAnchorPopovV1Extrapolator G β η γ z₀ zBar₀ zHatInit k) := rfl

/-- Iterate recurrence $z^{k+1} = \beta_k \bar{z}^k + (1 - \beta_k) z^k - \eta_k G(\hat{z}^k)$ for
Moving-Anchor Popov Version 1. -/
@[simp] theorem movingAnchorPopovV1Iterate_succ (G : E → E) (β η γ : ℕ → ℝ)
    (z₀ zBar₀ zHatInit : E) (k : ℕ) :
    movingAnchorPopovV1Iterate G β η γ z₀ zBar₀ zHatInit (k + 1) =
      β k • movingAnchorPopovV1Anchor G β η γ z₀ zBar₀ zHatInit k +
        (1 - β k) • movingAnchorPopovV1Iterate G β η γ z₀ zBar₀ zHatInit k -
        η k • G (movingAnchorPopovV1Extrapolator G β η γ z₀ zBar₀ zHatInit k) := rfl

/-- Anchor recurrence $\bar{z}^{k+1} = \bar{z}^k + \gamma_{k+1} G(z^{k+1})$ along the last-iterate
direction for Moving-Anchor Popov Version 1. -/
@[simp] theorem movingAnchorPopovV1Anchor_succ (G : E → E) (β η γ : ℕ → ℝ)
    (z₀ zBar₀ zHatInit : E) (k : ℕ) :
    movingAnchorPopovV1Anchor G β η γ z₀ zBar₀ zHatInit (k + 1) =
      movingAnchorPopovV1Anchor G β η γ z₀ zBar₀ zHatInit k +
        γ (k + 1) • G (movingAnchorPopovV1Iterate G β η γ z₀ zBar₀ zHatInit (k + 1)) := rfl

/-- Descending-anchor recurrence $\bar{z}^{k+1} = \bar{z}^k - \gamma_{k+1} G(z^{k+1})$ for
`movingAnchorPopovV1Neg`. -/
theorem movingAnchorPopovV1Neg_anchor_succ (G : E → E) (β η γ : ℕ → ℝ) (z₀ zBar₀ zHatInit : E)
    (k : ℕ) :
    (movingAnchorPopovV1Neg G β η γ z₀ zBar₀ zHatInit (k + 1)).2.1 =
      (movingAnchorPopovV1Neg G β η γ z₀ zBar₀ zHatInit k).2.1 -
        γ (k + 1) • G (movingAnchorPopovV1Neg G β η γ z₀ zBar₀ zHatInit (k + 1)).1 := by
  change movingAnchorPopovV1Anchor G β η (-γ) z₀ zBar₀ zHatInit (k + 1) =
    movingAnchorPopovV1Anchor G β η (-γ) z₀ zBar₀ zHatInit k -
      γ (k + 1) • G (movingAnchorPopovV1Iterate G β η (-γ) z₀ zBar₀ zHatInit (k + 1))
  rw [movingAnchorPopovV1Anchor_succ, Pi.neg_apply, neg_smul, sub_eq_add_neg]

/-- State trajectory `(z^k, zBar^k, zHat^{k-1})` of **Popov's Scheme with Moving Anchor Version 2
(Extrapolator Direction)** with anchor weights `β : ℕ → ℝ`, step sizes `η : ℕ → ℝ`, signed anchor
step sizes `γ : ℕ → ℝ` (updating $\bar{z}^{k+1} = \bar{z}^k + \gamma_{k+1} G(\hat{z}^k)$), initial
iterate `z₀ : E`, initial anchor `zBar₀ : E`, and initial extrapolator `zHatInit : E`. -/
def movingAnchorPopovV2 (G : E → E) (β η γ : ℕ → ℝ) (z₀ zBar₀ zHatInit : E) :
    ℕ → E × E × E
  | 0 => (z₀, zBar₀, zHatInit)
  | k + 1 =>
    let s := movingAnchorPopovV2 G β η γ z₀ zBar₀ zHatInit k
    let base := β k • s.2.1 + (1 - β k) • s.1
    let zHat := base - η k • G s.2.2
    let gzHat := G zHat
    let zNext := base - η k • gzHat
    let zBarNext := s.2.1 + γ (k + 1) • gzHat
    (zNext, zBarNext, zHat)

/-- Primary iterate $z^k$ of Moving-Anchor Popov Version 2 at step `k`. -/
def movingAnchorPopovV2Iterate (G : E → E) (β η γ : ℕ → ℝ) (z₀ zBar₀ zHatInit : E) (k : ℕ) : E :=
  (movingAnchorPopovV2 G β η γ z₀ zBar₀ zHatInit k).1

/-- Moving anchor $\bar{z}^k$ of Moving-Anchor Popov Version 2 at step `k`. -/
def movingAnchorPopovV2Anchor (G : E → E) (β η γ : ℕ → ℝ) (z₀ zBar₀ zHatInit : E) (k : ℕ) : E :=
  (movingAnchorPopovV2 G β η γ z₀ zBar₀ zHatInit k).2.1

/-- Extrapolator $\hat{z}^k = \beta_k \bar{z}^k + (1 - \beta_k) z^k - \eta_k G(\hat{z}^{k-1})$ of
Moving-Anchor Popov Version 2 at step `k`. -/
def movingAnchorPopovV2Extrapolator (G : E → E) (β η γ : ℕ → ℝ) (z₀ zBar₀ zHatInit : E)
    (k : ℕ) : E :=
  let s := movingAnchorPopovV2 G β η γ z₀ zBar₀ zHatInit k
  β k • s.2.1 + (1 - β k) • s.1 - η k • G s.2.2

/-- Ascending (`+ γ_{k+1}`) variant of Moving-Anchor Popov Version 2. -/
def movingAnchorPopovV2Pos (G : E → E) (β η γ : ℕ → ℝ) (z₀ zBar₀ zHatInit : E) :
    ℕ → E × E × E :=
  movingAnchorPopovV2 G β η γ z₀ zBar₀ zHatInit

/-- Descending (`- γ_{k+1}`) variant of Moving-Anchor Popov Version 2. -/
def movingAnchorPopovV2Neg (G : E → E) (β η γ : ℕ → ℝ) (z₀ zBar₀ zHatInit : E) :
    ℕ → E × E × E :=
  movingAnchorPopovV2 G β η (-γ) z₀ zBar₀ zHatInit

lemma movingAnchorPopovV2Iterate_def (G : E → E) (β η γ : ℕ → ℝ) (z₀ zBar₀ zHatInit : E) (k : ℕ) :
    movingAnchorPopovV2Iterate G β η γ z₀ zBar₀ zHatInit k =
      (movingAnchorPopovV2 G β η γ z₀ zBar₀ zHatInit k).1 := rfl

lemma movingAnchorPopovV2Anchor_def (G : E → E) (β η γ : ℕ → ℝ) (z₀ zBar₀ zHatInit : E) (k : ℕ) :
    movingAnchorPopovV2Anchor G β η γ z₀ zBar₀ zHatInit k =
      (movingAnchorPopovV2 G β η γ z₀ zBar₀ zHatInit k).2.1 := rfl

lemma movingAnchorPopovV2Extrapolator_def (G : E → E) (β η γ : ℕ → ℝ) (z₀ zBar₀ zHatInit : E)
    (k : ℕ) :
    movingAnchorPopovV2Extrapolator G β η γ z₀ zBar₀ zHatInit k =
      β k • (movingAnchorPopovV2 G β η γ z₀ zBar₀ zHatInit k).2.1 +
        (1 - β k) • (movingAnchorPopovV2 G β η γ z₀ zBar₀ zHatInit k).1 -
        η k • G (movingAnchorPopovV2 G β η γ z₀ zBar₀ zHatInit k).2.2 := rfl

lemma movingAnchorPopovV2Pos_def (G : E → E) (β η γ : ℕ → ℝ) (z₀ zBar₀ zHatInit : E) :
    movingAnchorPopovV2Pos G β η γ z₀ zBar₀ zHatInit =
      movingAnchorPopovV2 G β η γ z₀ zBar₀ zHatInit := rfl

lemma movingAnchorPopovV2Neg_def (G : E → E) (β η γ : ℕ → ℝ) (z₀ zBar₀ zHatInit : E) :
    movingAnchorPopovV2Neg G β η γ z₀ zBar₀ zHatInit =
      movingAnchorPopovV2 G β η (-γ) z₀ zBar₀ zHatInit := rfl

@[simp] lemma movingAnchorPopovV2_zero (G : E → E) (β η γ : ℕ → ℝ) (z₀ zBar₀ zHatInit : E) :
    movingAnchorPopovV2 G β η γ z₀ zBar₀ zHatInit 0 = (z₀, zBar₀, zHatInit) := rfl

lemma movingAnchorPopovV2_succ (G : E → E) (β η γ : ℕ → ℝ) (z₀ zBar₀ zHatInit : E) (k : ℕ) :
    movingAnchorPopovV2 G β η γ z₀ zBar₀ zHatInit (k + 1) =
      (movingAnchorPopovV2Iterate G β η γ z₀ zBar₀ zHatInit (k + 1),
        movingAnchorPopovV2Anchor G β η γ z₀ zBar₀ zHatInit (k + 1),
        movingAnchorPopovV2Extrapolator G β η γ z₀ zBar₀ zHatInit k) := rfl

@[simp] lemma movingAnchorPopovV2Iterate_zero (G : E → E) (β η γ : ℕ → ℝ)
    (z₀ zBar₀ zHatInit : E) :
    movingAnchorPopovV2Iterate G β η γ z₀ zBar₀ zHatInit 0 = z₀ := rfl

@[simp] lemma movingAnchorPopovV2Anchor_zero (G : E → E) (β η γ : ℕ → ℝ)
    (z₀ zBar₀ zHatInit : E) :
    movingAnchorPopovV2Anchor G β η γ z₀ zBar₀ zHatInit 0 = zBar₀ := rfl

@[simp] lemma movingAnchorPopovV2Extrapolator_zero (G : E → E) (β η γ : ℕ → ℝ)
    (z₀ zBar₀ zHatInit : E) :
    movingAnchorPopovV2Extrapolator G β η γ z₀ zBar₀ zHatInit 0 =
      β 0 • zBar₀ + (1 - β 0) • z₀ - η 0 • G zHatInit := rfl

/-- Extrapolator recurrence $\hat{z}^{k+1} = \beta_{k+1}\bar{z}^{k+1} + (1 - \beta_{k+1}) z^{k+1}
- \eta_{k+1} G(\hat{z}^k)$ for Moving-Anchor Popov Version 2. -/
@[simp] theorem movingAnchorPopovV2Extrapolator_succ (G : E → E) (β η γ : ℕ → ℝ)
    (z₀ zBar₀ zHatInit : E) (k : ℕ) :
    movingAnchorPopovV2Extrapolator G β η γ z₀ zBar₀ zHatInit (k + 1) =
      β (k + 1) • movingAnchorPopovV2Anchor G β η γ z₀ zBar₀ zHatInit (k + 1) +
        (1 - β (k + 1)) • movingAnchorPopovV2Iterate G β η γ z₀ zBar₀ zHatInit (k + 1) -
        η (k + 1) • G (movingAnchorPopovV2Extrapolator G β η γ z₀ zBar₀ zHatInit k) := rfl

/-- Iterate recurrence $z^{k+1} = \beta_k \bar{z}^k + (1 - \beta_k) z^k - \eta_k G(\hat{z}^k)$ for
Moving-Anchor Popov Version 2. -/
@[simp] theorem movingAnchorPopovV2Iterate_succ (G : E → E) (β η γ : ℕ → ℝ)
    (z₀ zBar₀ zHatInit : E) (k : ℕ) :
    movingAnchorPopovV2Iterate G β η γ z₀ zBar₀ zHatInit (k + 1) =
      β k • movingAnchorPopovV2Anchor G β η γ z₀ zBar₀ zHatInit k +
        (1 - β k) • movingAnchorPopovV2Iterate G β η γ z₀ zBar₀ zHatInit k -
        η k • G (movingAnchorPopovV2Extrapolator G β η γ z₀ zBar₀ zHatInit k) := rfl

/-- Anchor recurrence $\bar{z}^{k+1} = \bar{z}^k + \gamma_{k+1} G(\hat{z}^k)$ along the
extrapolator direction for Moving-Anchor Popov Version 2. -/
@[simp] theorem movingAnchorPopovV2Anchor_succ (G : E → E) (β η γ : ℕ → ℝ)
    (z₀ zBar₀ zHatInit : E) (k : ℕ) :
    movingAnchorPopovV2Anchor G β η γ z₀ zBar₀ zHatInit (k + 1) =
      movingAnchorPopovV2Anchor G β η γ z₀ zBar₀ zHatInit k +
        γ (k + 1) • G (movingAnchorPopovV2Extrapolator G β η γ z₀ zBar₀ zHatInit k) := rfl

/-- Descending-anchor recurrence $\bar{z}^{k+1} = \bar{z}^k - \gamma_{k+1} G(\hat{z}^k)$ for
`movingAnchorPopovV2Neg`. -/
theorem movingAnchorPopovV2Neg_anchor_succ (G : E → E) (β η γ : ℕ → ℝ) (z₀ zBar₀ zHatInit : E)
    (k : ℕ) :
    (movingAnchorPopovV2Neg G β η γ z₀ zBar₀ zHatInit (k + 1)).2.1 =
      (movingAnchorPopovV2Neg G β η γ z₀ zBar₀ zHatInit k).2.1 -
        γ (k + 1) •
          G (movingAnchorPopovV2Extrapolator G β η (-γ) z₀ zBar₀ zHatInit k) := by
  change movingAnchorPopovV2Anchor G β η (-γ) z₀ zBar₀ zHatInit (k + 1) =
    movingAnchorPopovV2Anchor G β η (-γ) z₀ zBar₀ zHatInit k -
      γ (k + 1) • G (movingAnchorPopovV2Extrapolator G β η (-γ) z₀ zBar₀ zHatInit k)
  rw [movingAnchorPopovV2Anchor_succ, Pi.neg_apply, neg_smul, sub_eq_add_neg]

/-! ### 2. Structural Bridges: Fixed-Anchor Recovery, Single Evaluation, and Stationarity -/

private lemma movingAnchorPopovV1_zero_gamma_eq (G : E → E) (β η : ℕ → ℝ) (z₀ zHatInit : E)
    (k : ℕ) :
    movingAnchorPopovV1 G β η 0 z₀ z₀ zHatInit k =
      ((anchoredPopovIter G β η z₀ zHatInit k).1, z₀,
        (anchoredPopovIter G β η z₀ zHatInit k).2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [movingAnchorPopovV1, ih, Pi.zero_apply, zero_smul, add_zero]
    rw [anchoredPopovIter_succ, anchoredPopovIterate_succ, anchoredPopovExtrapolator_def,
      anchoredPopovIterate_def]

private lemma movingAnchorPopovV2_zero_gamma_eq (G : E → E) (β η : ℕ → ℝ) (z₀ zHatInit : E)
    (k : ℕ) :
    movingAnchorPopovV2 G β η 0 z₀ z₀ zHatInit k =
      ((anchoredPopovIter G β η z₀ zHatInit k).1, z₀,
        (anchoredPopovIter G β η z₀ zHatInit k).2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [movingAnchorPopovV2, ih, Pi.zero_apply, zero_smul, add_zero]
    rw [anchoredPopovIter_succ, anchoredPopovIterate_succ, anchoredPopovExtrapolator_def,
      anchoredPopovIterate_def]

/-- For $\gamma = 0$, the Version 1 anchor remains constant at its initial value `zBar₀`. -/
theorem movingAnchorPopovV1Anchor_zero_gamma (G : E → E) (β η : ℕ → ℝ) (z₀ zBar₀ zHatInit : E)
    (k : ℕ) :
    movingAnchorPopovV1Anchor G β η 0 z₀ zBar₀ zHatInit k = zBar₀ := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

/-- For $\gamma = 0$, the Version 2 anchor remains constant at its initial value `zBar₀`. -/
theorem movingAnchorPopovV2Anchor_zero_gamma (G : E → E) (β η : ℕ → ℝ) (z₀ zBar₀ zHatInit : E)
    (k : ℕ) :
    movingAnchorPopovV2Anchor G β η 0 z₀ zBar₀ zHatInit k = zBar₀ := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

/-- When $\gamma = 0$, Moving-Anchor Popov Version 1 and Version 2 produce identical state
trajectories for any initial points. -/
theorem movingAnchorPopovV1_eq_V2_of_zero_gamma (G : E → E) (β η : ℕ → ℝ) (z₀ zBar₀ zHatInit : E)
    (k : ℕ) :
    movingAnchorPopovV1 G β η 0 z₀ zBar₀ zHatInit k =
      movingAnchorPopovV2 G β η 0 z₀ zBar₀ zHatInit k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [movingAnchorPopovV1, movingAnchorPopovV2, ih, Pi.zero_apply, zero_smul, add_zero]

/-- **Fixed-anchor recovery for Moving-Anchor Popov Version 1 iterates**: when $\gamma = 0$ and
$\bar{z}^0 = z^0$, `movingAnchorPopovV1Iterate` coincides with `anchoredPopovIterate` at every
step `k`. -/
theorem movingAnchorPopovV1Iterate_zero_gamma (G : E → E) (β η : ℕ → ℝ) (z₀ zHatInit : E)
    (k : ℕ) :
    movingAnchorPopovV1Iterate G β η 0 z₀ z₀ zHatInit k =
      anchoredPopovIterate G β η z₀ zHatInit k := by
  rw [movingAnchorPopovV1Iterate_def, movingAnchorPopovV1_zero_gamma_eq, anchoredPopovIterate_def]

/-- **Fixed-anchor recovery for Moving-Anchor Popov Version 1 extrapolators**: when $\gamma = 0$
and $\bar{z}^0 = z^0$, `movingAnchorPopovV1Extrapolator` coincides with
`anchoredPopovExtrapolator` at every step `k`. -/
theorem movingAnchorPopovV1Extrapolator_zero_gamma (G : E → E) (β η : ℕ → ℝ) (z₀ zHatInit : E)
    (k : ℕ) :
    movingAnchorPopovV1Extrapolator G β η 0 z₀ z₀ zHatInit k =
      anchoredPopovExtrapolator G β η z₀ zHatInit k := by
  rw [movingAnchorPopovV1Extrapolator_def, movingAnchorPopovV1_zero_gamma_eq,
    anchoredPopovExtrapolator_def]

/-- **Fixed-anchor recovery for Moving-Anchor Popov Version 2 iterates**: when $\gamma = 0$ and
$\bar{z}^0 = z^0$, `movingAnchorPopovV2Iterate` coincides with `anchoredPopovIterate` at every
step `k`. -/
theorem movingAnchorPopovV2Iterate_zero_gamma (G : E → E) (β η : ℕ → ℝ) (z₀ zHatInit : E)
    (k : ℕ) :
    movingAnchorPopovV2Iterate G β η 0 z₀ z₀ zHatInit k =
      anchoredPopovIterate G β η z₀ zHatInit k := by
  rw [movingAnchorPopovV2Iterate_def, movingAnchorPopovV2_zero_gamma_eq, anchoredPopovIterate_def]

/-- **Fixed-anchor recovery for Moving-Anchor Popov Version 2 extrapolators**: when $\gamma = 0$
and $\bar{z}^0 = z^0$, `movingAnchorPopovV2Extrapolator` coincides with
`anchoredPopovExtrapolator` at every step `k`. -/
theorem movingAnchorPopovV2Extrapolator_zero_gamma (G : E → E) (β η : ℕ → ℝ) (z₀ zHatInit : E)
    (k : ℕ) :
    movingAnchorPopovV2Extrapolator G β η 0 z₀ z₀ zHatInit k =
      anchoredPopovExtrapolator G β η z₀ zHatInit k := by
  rw [movingAnchorPopovV2Extrapolator_def, movingAnchorPopovV2_zero_gamma_eq,
    anchoredPopovExtrapolator_def]

/-- Single-evaluation cached state trajectory `(z^k, zBar^k, g_{k-1})` for Moving-Anchor Popov
Version 2, storing the cached operator value $g_{k-1} = G(\hat{z}^{k-1})$ and invoking `G` only
once per iteration at $\hat{z}^k$. -/
def movingAnchorPopovV2Cached (G : E → E) (β η γ : ℕ → ℝ) (z₀ zBar₀ zHatInit : E) :
    ℕ → E × E × E
  | 0 => (z₀, zBar₀, G zHatInit)
  | k + 1 =>
    let c := movingAnchorPopovV2Cached G β η γ z₀ zBar₀ zHatInit k
    let base := β k • c.2.1 + (1 - β k) • c.1
    let g := G (base - η k • c.2.2)
    (base - η k • g, c.2.1 + γ (k + 1) • g, g)

/-- **Single-operator-evaluation equivalence for Version 2**: `movingAnchorPopovV2Cached` invokes
`G` once per step after initialization and reproduces `(z^k, zBar^k, G(zHat^{k-1}))` identically
at every step `k`. -/
theorem movingAnchorPopovV2_eq_cached (G : E → E) (β η γ : ℕ → ℝ) (z₀ zBar₀ zHatInit : E)
    (k : ℕ) :
    movingAnchorPopovV2Cached G β η γ z₀ zBar₀ zHatInit k =
      ((movingAnchorPopovV2 G β η γ z₀ zBar₀ zHatInit k).1,
        (movingAnchorPopovV2 G β η γ z₀ zBar₀ zHatInit k).2.1,
        G (movingAnchorPopovV2 G β η γ z₀ zBar₀ zHatInit k).2.2) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [movingAnchorPopovV2Cached, movingAnchorPopovV2, ih]

/-- **Single-operator-evaluation closed form for $\hat{z}^{k+1}$ in Version 2**: at step `k`,
$\hat{z}^{k+1}$ is an explicit linear combination of $\bar{z}^k$, $z^k$, and the single operator
evaluation $G(\hat{z}^k)$, completely avoiding any evaluation of $G(z^{k+1})$. -/
theorem movingAnchorPopovV2_extrapolator_succ_single_eval (G : E → E) (β η γ : ℕ → ℝ)
    (z₀ zBar₀ zHatInit : E) (k : ℕ) :
    movingAnchorPopovV2Extrapolator G β η γ z₀ zBar₀ zHatInit (k + 1) =
      (β (k + 1) + (1 - β (k + 1)) * β k) •
          movingAnchorPopovV2Anchor G β η γ z₀ zBar₀ zHatInit k +
        ((1 - β (k + 1)) * (1 - β k)) •
          movingAnchorPopovV2Iterate G β η γ z₀ zBar₀ zHatInit k +
        (β (k + 1) * γ (k + 1) - (1 - β (k + 1)) * η k - η (k + 1)) •
          G (movingAnchorPopovV2Extrapolator G β η γ z₀ zBar₀ zHatInit k) := by
  rw [movingAnchorPopovV2Extrapolator_succ, movingAnchorPopovV2Anchor_succ,
    movingAnchorPopovV2Iterate_succ]
  simp only [smul_add, smul_sub, smul_smul]
  rw [add_smul (β (k + 1)) ((1 - β (k + 1)) * β k),
    sub_smul (β (k + 1) * γ (k + 1) - (1 - β (k + 1)) * η k) (η (k + 1)),
    sub_smul (β (k + 1) * γ (k + 1)) ((1 - β (k + 1)) * η k)]
  abel

/-- **Extrapolator-only oracle invariance of Moving-Anchor Popov Version 2**: if two operators
`G₁` and `G₂` agree on `zHatInit` and on the Version 2 extrapolators $\hat{z}^j$ for $j < k$
(regardless of their values at the iterates $z^{j+1}$), then Version 2 produces identical states
and extrapolators up to step `k`. -/
theorem movingAnchorPopovV2_congr_extrapolators {G₁ G₂ : E → E} (β η γ : ℕ → ℝ)
    (z₀ zBar₀ zHatInit : E) {k : ℕ} (hInit : G₁ zHatInit = G₂ zHatInit)
    (hExtr : ∀ j < k,
      G₁ (movingAnchorPopovV2Extrapolator G₁ β η γ z₀ zBar₀ zHatInit j) =
        G₂ (movingAnchorPopovV2Extrapolator G₁ β η γ z₀ zBar₀ zHatInit j)) :
    movingAnchorPopovV2 G₁ β η γ z₀ zBar₀ zHatInit k =
        movingAnchorPopovV2 G₂ β η γ z₀ zBar₀ zHatInit k ∧
      movingAnchorPopovV2Extrapolator G₁ β η γ z₀ zBar₀ zHatInit k =
        movingAnchorPopovV2Extrapolator G₂ β η γ z₀ zBar₀ zHatInit k := by
  induction k with
  | zero =>
    refine ⟨rfl, ?_⟩
    simp [hInit]
  | succ k ih =>
    obtain ⟨hState, hHat⟩ := ih (fun j hj ↦ hExtr j (Nat.lt_succ_of_lt hj))
    have hGk :
        G₁ (movingAnchorPopovV2Extrapolator G₁ β η γ z₀ zBar₀ zHatInit k) =
          G₂ (movingAnchorPopovV2Extrapolator G₂ β η γ z₀ zBar₀ zHatInit k) := by
      rw [← hHat]
      exact hExtr k (Nat.lt_succ_self k)
    have hIter :
        movingAnchorPopovV2Iterate G₁ β η γ z₀ zBar₀ zHatInit (k + 1) =
          movingAnchorPopovV2Iterate G₂ β η γ z₀ zBar₀ zHatInit (k + 1) := by
      rw [movingAnchorPopovV2Iterate_succ, movingAnchorPopovV2Iterate_succ,
        movingAnchorPopovV2Anchor_def, movingAnchorPopovV2Iterate_def, hState, hGk]
      rfl
    have hAnc :
        movingAnchorPopovV2Anchor G₁ β η γ z₀ zBar₀ zHatInit (k + 1) =
          movingAnchorPopovV2Anchor G₂ β η γ z₀ zBar₀ zHatInit (k + 1) := by
      rw [movingAnchorPopovV2Anchor_succ, movingAnchorPopovV2Anchor_succ,
        movingAnchorPopovV2Anchor_def, hState, hGk]
      rfl
    refine ⟨?_, ?_⟩
    · rw [movingAnchorPopovV2_succ, movingAnchorPopovV2_succ, hIter, hAnc, hHat]
    · rw [movingAnchorPopovV2Extrapolator_succ, movingAnchorPopovV2Extrapolator_succ, hAnc, hIter,
        hGk]

/-- **Generalized two-step extrapolator elimination for Moving-Anchor Popov Version 1**: whenever
$\eta_k \ne 0$, $\hat{z}^{k+1}$ is expressed purely in terms of $\bar{z}^{k+1}$, $\bar{z}^k$,
$z^{k+1}$, and $z^k$. -/
theorem movingAnchorPopovV1_extrapolator_two_step (G : E → E) (β η γ : ℕ → ℝ)
    (z₀ zBar₀ zHatInit : E) {k : ℕ} (hη : η k ≠ 0) :
    movingAnchorPopovV1Extrapolator G β η γ z₀ zBar₀ zHatInit (k + 1) =
      β (k + 1) • movingAnchorPopovV1Anchor G β η γ z₀ zBar₀ zHatInit (k + 1) -
        (β k * η (k + 1) / η k) • movingAnchorPopovV1Anchor G β η γ z₀ zBar₀ zHatInit k +
        (1 - β (k + 1) + η (k + 1) / η k) •
          movingAnchorPopovV1Iterate G β η γ z₀ zBar₀ zHatInit (k + 1) -
        ((1 - β k) * η (k + 1) / η k) •
          movingAnchorPopovV1Iterate G β η γ z₀ zBar₀ zHatInit k := by
  have helim :=
    smul_step_elim (ηNext := η (k + 1)) hη _ _ _
      (movingAnchorPopovV1Iterate_succ G β η γ z₀ zBar₀ zHatInit k)
  rw [movingAnchorPopovV1Extrapolator_succ, helim, smul_sub, smul_add, smul_smul, smul_smul]
  have hc1 : η (k + 1) / η k * β k = β k * η (k + 1) / η k := by ring
  have hc2 : η (k + 1) / η k * (1 - β k) = (1 - β k) * η (k + 1) / η k := by ring
  rw [hc1, hc2, add_smul]
  abel

/-- **Generalized two-step extrapolator elimination for Moving-Anchor Popov Version 2**: whenever
$\eta_k \ne 0$, $\hat{z}^{k+1}$ is expressed purely in terms of $\bar{z}^{k+1}$, $\bar{z}^k$,
$z^{k+1}$, and $z^k$. -/
theorem movingAnchorPopovV2_extrapolator_two_step (G : E → E) (β η γ : ℕ → ℝ)
    (z₀ zBar₀ zHatInit : E) {k : ℕ} (hη : η k ≠ 0) :
    movingAnchorPopovV2Extrapolator G β η γ z₀ zBar₀ zHatInit (k + 1) =
      β (k + 1) • movingAnchorPopovV2Anchor G β η γ z₀ zBar₀ zHatInit (k + 1) -
        (β k * η (k + 1) / η k) • movingAnchorPopovV2Anchor G β η γ z₀ zBar₀ zHatInit k +
        (1 - β (k + 1) + η (k + 1) / η k) •
          movingAnchorPopovV2Iterate G β η γ z₀ zBar₀ zHatInit (k + 1) -
        ((1 - β k) * η (k + 1) / η k) •
          movingAnchorPopovV2Iterate G β η γ z₀ zBar₀ zHatInit k := by
  have helim :=
    smul_step_elim (ηNext := η (k + 1)) hη _ _ _
      (movingAnchorPopovV2Iterate_succ G β η γ z₀ zBar₀ zHatInit k)
  rw [movingAnchorPopovV2Extrapolator_succ, helim, smul_sub, smul_add, smul_smul, smul_smul]
  have hc1 : η (k + 1) / η k * β k = β k * η (k + 1) / η k := by ring
  have hc2 : η (k + 1) / η k * (1 - β k) = (1 - β k) * η (k + 1) / η k := by ring
  rw [hc1, hc2, add_smul]
  abel

/-- Operator-free anchor-iterate coupling in Moving-Anchor Popov Version 2 when $\eta_k \ne 0$:
$\bar{z}^{k+1}$ is determined linearly by $\bar{z}^k$, $z^k$, and $z^{k+1}$. -/
theorem movingAnchorPopovV2_anchor_succ_eq_of_eta_ne_zero (G : E → E) (β η γ : ℕ → ℝ)
    (z₀ zBar₀ zHatInit : E) {k : ℕ} (hη : η k ≠ 0) :
    movingAnchorPopovV2Anchor G β η γ z₀ zBar₀ zHatInit (k + 1) =
      (1 + β k * γ (k + 1) / η k) • movingAnchorPopovV2Anchor G β η γ z₀ zBar₀ zHatInit k +
        ((1 - β k) * γ (k + 1) / η k) • movingAnchorPopovV2Iterate G β η γ z₀ zBar₀ zHatInit k -
        (γ (k + 1) / η k) • movingAnchorPopovV2Iterate G β η γ z₀ zBar₀ zHatInit (k + 1) := by
  have helim :=
    smul_step_elim (ηNext := γ (k + 1)) hη _ _ _
      (movingAnchorPopovV2Iterate_succ G β η γ z₀ zBar₀ zHatInit k)
  rw [movingAnchorPopovV2Anchor_succ, helim, smul_sub, smul_add, smul_smul, smul_smul]
  have hc1 : γ (k + 1) / η k * β k = β k * γ (k + 1) / η k := by ring
  have hc2 : γ (k + 1) / η k * (1 - β k) = (1 - β k) * γ (k + 1) / η k := by ring
  rw [hc1, hc2, add_smul, one_smul]
  abel

/-- Fixed-point stationarity of `movingAnchorPopovV1` (for arbitrary signed anchor steps `γ`,
hence both ascending `+γ` and descending `-γ` variants) at any zero $G(z^*) = 0$. -/
theorem movingAnchorPopovV1_eq_of_map_eq_zero {G : E → E} {zStar : E} (hz : G zStar = 0)
    (β η γ : ℕ → ℝ) (k : ℕ) :
    movingAnchorPopovV1 G β η γ zStar zStar zStar k = (zStar, zStar, zStar) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [movingAnchorPopovV1, ih, convex_self_smul, hz, smul_zero, sub_zero, add_zero]

/-- Stationarity of Moving-Anchor Popov Version 1 iterates at an operator zero $G(z^*) = 0$. -/
theorem movingAnchorPopovV1Iterate_eq_of_map_eq_zero {G : E → E} {zStar : E} (hz : G zStar = 0)
    (β η γ : ℕ → ℝ) (k : ℕ) :
    movingAnchorPopovV1Iterate G β η γ zStar zStar zStar k = zStar :=
  congrArg Prod.fst (movingAnchorPopovV1_eq_of_map_eq_zero hz β η γ k)

/-- Stationarity of Moving-Anchor Popov Version 1 anchors at an operator zero $G(z^*) = 0$. -/
theorem movingAnchorPopovV1Anchor_eq_of_map_eq_zero {G : E → E} {zStar : E} (hz : G zStar = 0)
    (β η γ : ℕ → ℝ) (k : ℕ) :
    movingAnchorPopovV1Anchor G β η γ zStar zStar zStar k = zStar :=
  congrArg (fun p ↦ p.2.1) (movingAnchorPopovV1_eq_of_map_eq_zero hz β η γ k)

/-- Stationarity of Moving-Anchor Popov Version 1 extrapolators at an operator zero
$G(z^*) = 0$. -/
theorem movingAnchorPopovV1Extrapolator_eq_of_map_eq_zero {G : E → E} {zStar : E}
    (hz : G zStar = 0) (β η γ : ℕ → ℝ) (k : ℕ) :
    movingAnchorPopovV1Extrapolator G β η γ zStar zStar zStar k = zStar :=
  congrArg (fun p ↦ p.2.2) (movingAnchorPopovV1_eq_of_map_eq_zero hz β η γ (k + 1))

/-- Stationarity of both ascending (`Pos`) and descending (`Neg`) Moving-Anchor Popov Version 1
states at an operator zero $G(z^*) = 0$. -/
theorem movingAnchorPopovV1Pos_and_Neg_eq_of_map_eq_zero {G : E → E} {zStar : E}
    (hz : G zStar = 0) (β η γ : ℕ → ℝ) (k : ℕ) :
    movingAnchorPopovV1Pos G β η γ zStar zStar zStar k = (zStar, zStar, zStar) ∧
      movingAnchorPopovV1Neg G β η γ zStar zStar zStar k = (zStar, zStar, zStar) :=
  ⟨movingAnchorPopovV1_eq_of_map_eq_zero hz β η γ k,
    movingAnchorPopovV1_eq_of_map_eq_zero hz β η (-γ) k⟩

/-- Fixed-point stationarity of `movingAnchorPopovV2` (for arbitrary signed anchor steps `γ`,
hence both ascending `+γ` and descending `-γ` variants) at any zero $G(z^*) = 0$. -/
theorem movingAnchorPopovV2_eq_of_map_eq_zero {G : E → E} {zStar : E} (hz : G zStar = 0)
    (β η γ : ℕ → ℝ) (k : ℕ) :
    movingAnchorPopovV2 G β η γ zStar zStar zStar k = (zStar, zStar, zStar) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [movingAnchorPopovV2, ih, convex_self_smul, hz, smul_zero, sub_zero, add_zero]

/-- Stationarity of Moving-Anchor Popov Version 2 iterates at an operator zero $G(z^*) = 0$. -/
theorem movingAnchorPopovV2Iterate_eq_of_map_eq_zero {G : E → E} {zStar : E} (hz : G zStar = 0)
    (β η γ : ℕ → ℝ) (k : ℕ) :
    movingAnchorPopovV2Iterate G β η γ zStar zStar zStar k = zStar :=
  congrArg Prod.fst (movingAnchorPopovV2_eq_of_map_eq_zero hz β η γ k)

/-- Stationarity of Moving-Anchor Popov Version 2 anchors at an operator zero $G(z^*) = 0$. -/
theorem movingAnchorPopovV2Anchor_eq_of_map_eq_zero {G : E → E} {zStar : E} (hz : G zStar = 0)
    (β η γ : ℕ → ℝ) (k : ℕ) :
    movingAnchorPopovV2Anchor G β η γ zStar zStar zStar k = zStar :=
  congrArg (fun p ↦ p.2.1) (movingAnchorPopovV2_eq_of_map_eq_zero hz β η γ k)

/-- Stationarity of Moving-Anchor Popov Version 2 extrapolators at an operator zero
$G(z^*) = 0$. -/
theorem movingAnchorPopovV2Extrapolator_eq_of_map_eq_zero {G : E → E} {zStar : E}
    (hz : G zStar = 0) (β η γ : ℕ → ℝ) (k : ℕ) :
    movingAnchorPopovV2Extrapolator G β η γ zStar zStar zStar k = zStar :=
  congrArg (fun p ↦ p.2.2) (movingAnchorPopovV2_eq_of_map_eq_zero hz β η γ (k + 1))

/-- Stationarity of both ascending (`Pos`) and descending (`Neg`) Moving-Anchor Popov Version 2
states at an operator zero $G(z^*) = 0$. -/
theorem movingAnchorPopovV2Pos_and_Neg_eq_of_map_eq_zero {G : E → E} {zStar : E}
    (hz : G zStar = 0) (β η γ : ℕ → ℝ) (k : ℕ) :
    movingAnchorPopovV2Pos G β η γ zStar zStar zStar k = (zStar, zStar, zStar) ∧
      movingAnchorPopovV2Neg G β η γ zStar zStar zStar k = (zStar, zStar, zStar) :=
  ⟨movingAnchorPopovV2_eq_of_map_eq_zero hz β η γ k,
    movingAnchorPopovV2_eq_of_map_eq_zero hz β η (-γ) k⟩

end MovingAnchorPopov

end Papers.arxiv_2506_07290

end
