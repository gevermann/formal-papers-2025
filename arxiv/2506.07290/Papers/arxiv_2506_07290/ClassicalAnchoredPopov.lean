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

public import Mathlib.Algebra.Module.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Classical Popov's Scheme, Fixed-Anchor Popov's Scheme, and Reflected Gradient Reduction

This module formalizes the deterministic baseline schemes of `arXiv:2506.07290` (Section 3.3) in
Lean with standard axioms on arbitrary real vector spaces `[AddCommGroup E] [Module ℝ E]`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2506_07290`:

- **Classical Popov's scheme**:
  `popovIter`, `popovIterate`, `popovExtrapolator`, their mutual step recurrences
  `popovIterate_succ` and `popovExtrapolator_succ`, and fixed-point stationarity at operator
  zeros $G(z^*) = 0$.
- **Fixed-anchor Popov's scheme, two-step elimination, and reflected gradient reduction**:
  `anchoredPopovIter`, `anchoredPopovIterate`, `anchoredPopovExtrapolator`, specialization to
  classical Popov at $\beta = 0$ (`anchoredPopovIterate_zero_beta`,
  `anchoredPopovExtrapolator_zero_beta`), two-step algebraic elimination of $G(\hat{z}^{k-1})$
  (`anchoredPopov_extrapolator_two_step`, `anchoredPopov_extrapolator_two_step_of_pos`,
  `popov_extrapolator_two_step`), reduction to Malitsky's reflected gradient method
  (`reflectedGradientStep`, `reflectedGradientState`, `reflectedGradientIterate`,
  `anchoredPopovExtrapolator_const_step_eq_two_smul_sub`, `anchoredPopov_eq_reflectedGradient`,
  `anchoredPopovIterate_eq_reflectedGradientIterate`), and fixed-point stationarity.

## Source correspondence

Anchored to `main.tex` (`arXiv:2506.07290v1`):

- Section 3.3 (lines 214–217): `popovIter`, `popovIterate`, `popovExtrapolator`.
- Section 3.3, `\eqref{anch_pop_1}`–`\eqref{anch_pop_2}` (lines 221–226): `anchoredPopovIter`,
  `anchoredPopovIterate`, `anchoredPopovExtrapolator`, `anchoredPopovIterate_zero_beta`,
  `anchoredPopovExtrapolator_zero_beta`.
- Section 3.3 (lines 229–236): `anchoredPopov_extrapolator_two_step`, `reflectedGradientStep`,
  `anchoredPopovExtrapolator_const_step_eq_two_smul_sub`, `anchoredPopov_eq_reflectedGradient`.

## Formalization notes

None. (In Section 3.3 line 232, the displayed two-step formula writes $x_{k-1}$ for the previous
iterate $z^{k-1}$; `anchoredPopov_extrapolator_two_step` and
`anchoredPopov_extrapolator_two_step_of_pos` formalize the intended iterate $z^{k-1}$.)
-/

@[expose] public section

namespace Papers.arxiv_2506_07290

/-! ### 1. Classical Popov's Scheme -/

section ClassicalPopov

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- State trajectory `(z^k, zHat^{k-1})` of classical Popov's scheme for an operator `G : E → E`
with step-size sequence `η : ℕ → ℝ`, initial iterate `z₀ : E`, and initial extrapolator
`zHatInit : E` representing $\hat{z}^{-1}$. -/
def popovIter (G : E → E) (η : ℕ → ℝ) (z₀ zHatInit : E) : ℕ → E × E
  | 0 => (z₀, zHatInit)
  | k + 1 =>
    let s := popovIter G η z₀ zHatInit k
    let zHat := s.1 - η k • G s.2
    (s.1 - η k • G zHat, zHat)

/-- Primary iterate $z^k$ of classical Popov's scheme at step `k`. -/
def popovIterate (G : E → E) (η : ℕ → ℝ) (z₀ zHatInit : E) (k : ℕ) : E :=
  (popovIter G η z₀ zHatInit k).1

/-- Extrapolator $\hat{z}^k = z^k - \eta_k G(\hat{z}^{k-1})$ of classical Popov's scheme at step
`k`. -/
def popovExtrapolator (G : E → E) (η : ℕ → ℝ) (z₀ zHatInit : E) (k : ℕ) : E :=
  let s := popovIter G η z₀ zHatInit k
  s.1 - η k • G s.2

/-- Definitional unfolding of `popovIterate`. -/
lemma popovIterate_def (G : E → E) (η : ℕ → ℝ) (z₀ zHatInit : E) (k : ℕ) :
    popovIterate G η z₀ zHatInit k = (popovIter G η z₀ zHatInit k).1 := rfl

/-- Definitional unfolding of `popovExtrapolator`. -/
lemma popovExtrapolator_def (G : E → E) (η : ℕ → ℝ) (z₀ zHatInit : E) (k : ℕ) :
    popovExtrapolator G η z₀ zHatInit k =
      (popovIter G η z₀ zHatInit k).1 - η k • G (popovIter G η z₀ zHatInit k).2 := rfl

@[simp] lemma popovIter_zero (G : E → E) (η : ℕ → ℝ) (z₀ zHatInit : E) :
    popovIter G η z₀ zHatInit 0 = (z₀, zHatInit) := rfl

lemma popovIter_succ (G : E → E) (η : ℕ → ℝ) (z₀ zHatInit : E) (k : ℕ) :
    popovIter G η z₀ zHatInit (k + 1) =
      (popovIterate G η z₀ zHatInit (k + 1), popovExtrapolator G η z₀ zHatInit k) := rfl

lemma popovIter_snd_succ (G : E → E) (η : ℕ → ℝ) (z₀ zHatInit : E) (k : ℕ) :
    (popovIter G η z₀ zHatInit (k + 1)).2 = popovExtrapolator G η z₀ zHatInit k := rfl

@[simp] lemma popovIterate_zero (G : E → E) (η : ℕ → ℝ) (z₀ zHatInit : E) :
    popovIterate G η z₀ zHatInit 0 = z₀ := rfl

/-- Initial extrapolator recurrence $\hat{z}^0 = z^0 - \eta_0 G(\hat{z}^{-1})$ for classical
Popov's scheme. -/
@[simp] theorem popovExtrapolator_zero (G : E → E) (η : ℕ → ℝ) (z₀ zHatInit : E) :
    popovExtrapolator G η z₀ zHatInit 0 = z₀ - η 0 • G zHatInit := rfl

/-- Extrapolator recurrence $\hat{z}^{k+1} = z^{k+1} - \eta_{k+1} G(\hat{z}^k)$ for classical
Popov's scheme. -/
@[simp] theorem popovExtrapolator_succ (G : E → E) (η : ℕ → ℝ) (z₀ zHatInit : E) (k : ℕ) :
    popovExtrapolator G η z₀ zHatInit (k + 1) =
      popovIterate G η z₀ zHatInit (k + 1) - η (k + 1) • G (popovExtrapolator G η z₀ zHatInit k) :=
  rfl

/-- Iterate recurrence $z^{k+1} = z^k - \eta_k G(\hat{z}^k)$ for classical Popov's scheme. -/
@[simp] theorem popovIterate_succ (G : E → E) (η : ℕ → ℝ) (z₀ zHatInit : E) (k : ℕ) :
    popovIterate G η z₀ zHatInit (k + 1) =
      popovIterate G η z₀ zHatInit k - η k • G (popovExtrapolator G η z₀ zHatInit k) := rfl

end ClassicalPopov

/-! ### 2. Fixed-Anchor Popov's Scheme and Reflected Gradient Reduction -/

section AnchoredPopov

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma convex_self_smul (β : ℝ) (u : E) : β • u + (1 - β) • u = u := by
  rw [← add_smul, add_sub_cancel, one_smul]

private lemma smul_step_elim {ηCurr ηNext : ℝ} (hη : ηCurr ≠ 0) (b zNext g : E)
    (hz : zNext = b - ηCurr • g) :
    ηNext • g = (ηNext / ηCurr) • (b - zNext) := by
  have hsub : b - zNext = ηCurr • g := by rw [hz, sub_sub_cancel]
  rw [hsub, smul_smul, div_mul_cancel₀ ηNext hη]

/-- State trajectory `(z^k, zHat^{k-1})` of the fixed-anchor Popov scheme with anchor weights
`β : ℕ → ℝ`, step sizes `η : ℕ → ℝ`, fixed anchor / initial iterate `z₀ : E`, and initial
extrapolator `zHatInit : E`. -/
def anchoredPopovIter (G : E → E) (β η : ℕ → ℝ) (z₀ zHatInit : E) : ℕ → E × E
  | 0 => (z₀, zHatInit)
  | k + 1 =>
    let s := anchoredPopovIter G β η z₀ zHatInit k
    let base := β k • z₀ + (1 - β k) • s.1
    let zHat := base - η k • G s.2
    (base - η k • G zHat, zHat)

/-- Primary iterate $z^k$ of the fixed-anchor Popov scheme at step `k`. -/
def anchoredPopovIterate (G : E → E) (β η : ℕ → ℝ) (z₀ zHatInit : E) (k : ℕ) : E :=
  (anchoredPopovIter G β η z₀ zHatInit k).1

/-- Extrapolator $\hat{z}^k = \beta_k z^0 + (1 - \beta_k) z^k - \eta_k G(\hat{z}^{k-1})$ of the
fixed-anchor Popov scheme at step `k`. -/
def anchoredPopovExtrapolator (G : E → E) (β η : ℕ → ℝ) (z₀ zHatInit : E) (k : ℕ) : E :=
  let s := anchoredPopovIter G β η z₀ zHatInit k
  β k • z₀ + (1 - β k) • s.1 - η k • G s.2

/-- Definitional unfolding of `anchoredPopovIterate`. -/
lemma anchoredPopovIterate_def (G : E → E) (β η : ℕ → ℝ) (z₀ zHatInit : E) (k : ℕ) :
    anchoredPopovIterate G β η z₀ zHatInit k = (anchoredPopovIter G β η z₀ zHatInit k).1 := rfl

/-- Definitional unfolding of `anchoredPopovExtrapolator`. -/
lemma anchoredPopovExtrapolator_def (G : E → E) (β η : ℕ → ℝ) (z₀ zHatInit : E) (k : ℕ) :
    anchoredPopovExtrapolator G β η z₀ zHatInit k =
      β k • z₀ + (1 - β k) • (anchoredPopovIter G β η z₀ zHatInit k).1 -
        η k • G (anchoredPopovIter G β η z₀ zHatInit k).2 := rfl

@[simp] lemma anchoredPopovIter_zero (G : E → E) (β η : ℕ → ℝ) (z₀ zHatInit : E) :
    anchoredPopovIter G β η z₀ zHatInit 0 = (z₀, zHatInit) := rfl

lemma anchoredPopovIter_succ (G : E → E) (β η : ℕ → ℝ) (z₀ zHatInit : E) (k : ℕ) :
    anchoredPopovIter G β η z₀ zHatInit (k + 1) =
      (anchoredPopovIterate G β η z₀ zHatInit (k + 1),
        anchoredPopovExtrapolator G β η z₀ zHatInit k) := rfl

@[simp] lemma anchoredPopovIterate_zero (G : E → E) (β η : ℕ → ℝ) (z₀ zHatInit : E) :
    anchoredPopovIterate G β η z₀ zHatInit 0 = z₀ := rfl

lemma anchoredPopovExtrapolator_zero_anchor (G : E → E) (β η : ℕ → ℝ) (z₀ zHatInit : E) :
    anchoredPopovExtrapolator G β η z₀ zHatInit 0 =
      β 0 • z₀ + (1 - β 0) • z₀ - η 0 • G zHatInit := rfl

@[simp] lemma anchoredPopovExtrapolator_zero (G : E → E) (β η : ℕ → ℝ) (z₀ zHatInit : E) :
    anchoredPopovExtrapolator G β η z₀ zHatInit 0 = z₀ - η 0 • G zHatInit := by
  rw [anchoredPopovExtrapolator_zero_anchor, convex_self_smul]

/-- Extrapolator recurrence
$\hat{z}^{k+1} = \beta_{k+1} z^0 + (1 - \beta_{k+1}) z^{k+1} - \eta_{k+1} G(\hat{z}^k)$ for the
fixed-anchor Popov scheme. -/
@[simp] theorem anchoredPopovExtrapolator_succ (G : E → E) (β η : ℕ → ℝ) (z₀ zHatInit : E)
    (k : ℕ) :
    anchoredPopovExtrapolator G β η z₀ zHatInit (k + 1) =
      β (k + 1) • z₀ + (1 - β (k + 1)) • anchoredPopovIterate G β η z₀ zHatInit (k + 1) -
        η (k + 1) • G (anchoredPopovExtrapolator G β η z₀ zHatInit k) := rfl

/-- Iterate recurrence $z^{k+1} = \beta_k z^0 + (1 - \beta_k) z^k - \eta_k G(\hat{z}^k)$ for the
fixed-anchor Popov scheme. -/
@[simp] theorem anchoredPopovIterate_succ (G : E → E) (β η : ℕ → ℝ) (z₀ zHatInit : E) (k : ℕ) :
    anchoredPopovIterate G β η z₀ zHatInit (k + 1) =
      β k • z₀ + (1 - β k) • anchoredPopovIterate G β η z₀ zHatInit k -
        η k • G (anchoredPopovExtrapolator G β η z₀ zHatInit k) := rfl

/-- Setting the anchor weight sequence $\beta = 0$ in `anchoredPopovIter` recovers `popovIter` at
every step. -/
theorem anchoredPopovIter_zero_beta (G : E → E) (η : ℕ → ℝ) (z₀ zHatInit : E) (k : ℕ) :
    anchoredPopovIter G 0 η z₀ zHatInit k = popovIter G η z₀ zHatInit k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [anchoredPopovIter, popovIter, ih, Pi.zero_apply, zero_smul, sub_zero, one_smul,
      zero_add]

/-- Setting $\beta = 0$ in `anchoredPopovIterate` recovers classical `popovIterate` at every step
`k`. -/
theorem anchoredPopovIterate_zero_beta (G : E → E) (η : ℕ → ℝ) (z₀ zHatInit : E) (k : ℕ) :
    anchoredPopovIterate G 0 η z₀ zHatInit k = popovIterate G η z₀ zHatInit k :=
  congrArg Prod.fst (anchoredPopovIter_zero_beta G η z₀ zHatInit k)

/-- Setting $\beta = 0$ in `anchoredPopovExtrapolator` recovers classical `popovExtrapolator` at
every step `k`. -/
theorem anchoredPopovExtrapolator_zero_beta (G : E → E) (η : ℕ → ℝ) (z₀ zHatInit : E) (k : ℕ) :
    anchoredPopovExtrapolator G 0 η z₀ zHatInit k = popovExtrapolator G η z₀ zHatInit k := by
  rw [anchoredPopovExtrapolator_def, popovExtrapolator_def, anchoredPopovIter_zero_beta]
  simp

/-- **Two-step algebraic elimination of $G(\hat{z}^k)$ in the fixed-anchor Popov scheme**: whenever
$\eta_k \ne 0$, the extrapolator $\hat{z}^{k+1}$ is an explicit affine combination of the anchor
$z^0$ and the two most recent iterates $z^{k+1}$ and $z^k$. -/
theorem anchoredPopov_extrapolator_two_step (G : E → E) (β η : ℕ → ℝ) (z₀ zHatInit : E)
    {k : ℕ} (hη : η k ≠ 0) :
    anchoredPopovExtrapolator G β η z₀ zHatInit (k + 1) =
      (β (k + 1) - β k * η (k + 1) / η k) • z₀ +
        (1 - β (k + 1) + η (k + 1) / η k) • anchoredPopovIterate G β η z₀ zHatInit (k + 1) -
        ((1 - β k) * η (k + 1) / η k) • anchoredPopovIterate G β η z₀ zHatInit k := by
  have helim :
      η (k + 1) • G (anchoredPopovExtrapolator G β η z₀ zHatInit k) =
        (η (k + 1) / η k) •
          (β k • z₀ + (1 - β k) • anchoredPopovIterate G β η z₀ zHatInit k -
            anchoredPopovIterate G β η z₀ zHatInit (k + 1)) :=
    smul_step_elim hη _ _ _ (anchoredPopovIterate_succ G β η z₀ zHatInit k)
  rw [anchoredPopovExtrapolator_succ, helim]
  simp only [smul_sub, smul_add, smul_smul]
  have hc0 : η (k + 1) / η k * β k = β k * η (k + 1) / η k := by ring
  have hc2 : η (k + 1) / η k * (1 - β k) = (1 - β k) * η (k + 1) / η k := by ring
  rw [hc0, hc2, sub_smul (β (k + 1)) (β k * η (k + 1) / η k),
    add_smul (1 - β (k + 1)) (η (k + 1) / η k)]
  abel

/-- Index-`k` form ($k \ge 1$) of `anchoredPopov_extrapolator_two_step`, expressing $\hat{z}^k$ in
terms of $z^0$, $z^k$, and $z^{k-1}$ when $\eta_{k-1} \ne 0$. -/
theorem anchoredPopov_extrapolator_two_step_of_pos (G : E → E) (β η : ℕ → ℝ) (z₀ zHatInit : E)
    {k : ℕ} (hk : 1 ≤ k) (hη : η (k - 1) ≠ 0) :
    anchoredPopovExtrapolator G β η z₀ zHatInit k =
      (β k - β (k - 1) * η k / η (k - 1)) • z₀ +
        (1 - β k + η k / η (k - 1)) • anchoredPopovIterate G β η z₀ zHatInit k -
        ((1 - β (k - 1)) * η k / η (k - 1)) • anchoredPopovIterate G β η z₀ zHatInit (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa using anchoredPopov_extrapolator_two_step G β η z₀ zHatInit hη

/-- Classical Popov specialization ($\beta = 0$) of the two-step extrapolator identity: for
$\eta_k \ne 0$, $\hat{z}^{k+1} = (1 + \eta_{k+1}/\eta_k) z^{k+1} - (\eta_{k+1}/\eta_k) z^k$. -/
theorem popov_extrapolator_two_step (G : E → E) (η : ℕ → ℝ) (z₀ zHatInit : E) {k : ℕ}
    (hη : η k ≠ 0) :
    popovExtrapolator G η z₀ zHatInit (k + 1) =
      (1 + η (k + 1) / η k) • popovIterate G η z₀ zHatInit (k + 1) -
        (η (k + 1) / η k) • popovIterate G η z₀ zHatInit k := by
  rw [← anchoredPopovExtrapolator_zero_beta, ← anchoredPopovIterate_zero_beta,
    ← anchoredPopovIterate_zero_beta, anchoredPopov_extrapolator_two_step G 0 η z₀ zHatInit hη]
  simp

/-- One step of Malitsky's reflected gradient method:
$z_{\mathrm{curr}} - \eta G(2 z_{\mathrm{curr}} - z_{\mathrm{prev}})$. -/
def reflectedGradientStep (G : E → E) (η : ℝ) (zPrev zCurr : E) : E :=
  zCurr - η • G ((2 : ℝ) • zCurr - zPrev)

/-- Definitional unfolding of `reflectedGradientStep`. -/
lemma reflectedGradientStep_def (G : E → E) (η : ℝ) (zPrev zCurr : E) :
    reflectedGradientStep G η zPrev zCurr = zCurr - η • G ((2 : ℝ) • zCurr - zPrev) := rfl

/-- Two-point state trajectory `(z^k, z^{k-1})` of Malitsky's reflected gradient method with
constant step size `η : ℝ` and initial pair `(z₀, zPrev₀)`. -/
def reflectedGradientState (G : E → E) (η : ℝ) (zPrev₀ z₀ : E) : ℕ → E × E
  | 0 => (z₀, zPrev₀)
  | k + 1 =>
    let s := reflectedGradientState G η zPrev₀ z₀ k
    (reflectedGradientStep G η s.2 s.1, s.1)

/-- Iterate $z^k$ of Malitsky's reflected gradient method at step `k` starting from
$(z^{-1}, z^0) = (\text{`zPrev₀`}, \text{`z₀`})$. -/
def reflectedGradientIterate (G : E → E) (η : ℝ) (zPrev₀ z₀ : E) (k : ℕ) : E :=
  (reflectedGradientState G η zPrev₀ z₀ k).1

/-- Definitional unfolding of `reflectedGradientIterate`. -/
lemma reflectedGradientIterate_def (G : E → E) (η : ℝ) (zPrev₀ z₀ : E) (k : ℕ) :
    reflectedGradientIterate G η zPrev₀ z₀ k = (reflectedGradientState G η zPrev₀ z₀ k).1 := rfl

@[simp] lemma reflectedGradientIterate_zero (G : E → E) (η : ℝ) (zPrev₀ z₀ : E) :
    reflectedGradientIterate G η zPrev₀ z₀ 0 = z₀ := rfl

@[simp] lemma reflectedGradientIterate_one (G : E → E) (η : ℝ) (zPrev₀ z₀ : E) :
    reflectedGradientIterate G η zPrev₀ z₀ 1 = reflectedGradientStep G η zPrev₀ z₀ := rfl

@[simp] lemma reflectedGradientIterate_succ_succ (G : E → E) (η : ℝ) (zPrev₀ z₀ : E) (k : ℕ) :
    reflectedGradientIterate G η zPrev₀ z₀ (k + 2) =
      reflectedGradientStep G η (reflectedGradientIterate G η zPrev₀ z₀ k)
        (reflectedGradientIterate G η zPrev₀ z₀ (k + 1)) := rfl

/-- For $\beta = 0$ and constant nonzero step size $\eta_k = \eta_0 \ne 0$, the anchored Popov
extrapolator satisfies $\hat{z}^{k+1} = 2 z^{k+1} - z^k$ for every $k \in \mathbb{N}$. -/
theorem anchoredPopovExtrapolator_const_step_eq_two_smul_sub (G : E → E) {η₀ : ℝ} (hη₀ : η₀ ≠ 0)
    (z₀ zHatInit : E) (k : ℕ) :
    anchoredPopovExtrapolator G 0 (fun _ ↦ η₀) z₀ zHatInit (k + 1) =
      (2 : ℝ) • anchoredPopovIterate G 0 (fun _ ↦ η₀) z₀ zHatInit (k + 1) -
        anchoredPopovIterate G 0 (fun _ ↦ η₀) z₀ zHatInit k := by
  rw [anchoredPopov_extrapolator_two_step G 0 (fun _ ↦ η₀) z₀ zHatInit hη₀]
  simp only [Pi.zero_apply, zero_mul, zero_div, sub_zero, one_mul, div_self hη₀, one_smul,
    zero_smul, zero_add]
  norm_num

/-- **Reduction of fixed-anchor Popov to Malitsky's reflected gradient method**: when $\beta = 0$
and $\eta_k = \eta_0 \ne 0$ is constant, the iterates satisfy
$z^{k+2} = z^{k+1} - \eta_0 G(2 z^{k+1} - z^k)$ for every $k \in \mathbb{N}$. -/
theorem anchoredPopov_eq_reflectedGradient (G : E → E) {η₀ : ℝ} (hη₀ : η₀ ≠ 0)
    (z₀ zHatInit : E) (k : ℕ) :
    anchoredPopovIterate G 0 (fun _ ↦ η₀) z₀ zHatInit (k + 2) =
      reflectedGradientStep G η₀
        (anchoredPopovIterate G 0 (fun _ ↦ η₀) z₀ zHatInit k)
        (anchoredPopovIterate G 0 (fun _ ↦ η₀) z₀ zHatInit (k + 1)) := by
  rw [anchoredPopovIterate_succ G 0 (fun _ ↦ η₀) z₀ zHatInit (k + 1),
    anchoredPopovExtrapolator_const_step_eq_two_smul_sub G hη₀ z₀ zHatInit k,
    reflectedGradientStep_def]
  simp

/-- At the initial step $k = 0$, `anchoredPopovIterate` with $\beta = 0$ and constant step size
$\eta_0$ equals `reflectedGradientStep` initialized with $z^{-1} = z^0 + \eta_0 G(\hat{z}^{-1})$. -/
theorem anchoredPopovIterate_one_eq_reflectedGradientStep (G : E → E) (η₀ : ℝ)
    (z₀ zHatInit : E) :
    anchoredPopovIterate G 0 (fun _ ↦ η₀) z₀ zHatInit 1 =
      reflectedGradientStep G η₀ (z₀ + η₀ • G zHatInit) z₀ := by
  rw [anchoredPopovIterate_succ, anchoredPopovExtrapolator_zero, anchoredPopovIterate_zero,
    reflectedGradientStep_def]
  have htwo : (2 : ℝ) • z₀ - (z₀ + η₀ • G zHatInit) = z₀ - η₀ • G zHatInit := by
    rw [show (2 : ℝ) • z₀ = z₀ + z₀ from two_smul ℝ z₀]
    abel
  rw [htwo]
  simp

/-- Full-trajectory equivalence between $\beta = 0$, constant-step `anchoredPopovIterate`
($\eta_0 \ne 0$) and Malitsky's `reflectedGradientIterate` initialized at
$z^{-1} = z^0 + \eta_0 G(\hat{z}^{-1})$ for all $k \in \mathbb{N}$. -/
theorem anchoredPopovIterate_eq_reflectedGradientIterate (G : E → E) {η₀ : ℝ} (hη₀ : η₀ ≠ 0)
    (z₀ zHatInit : E) (k : ℕ) :
    anchoredPopovIterate G 0 (fun _ ↦ η₀) z₀ zHatInit k =
      reflectedGradientIterate G η₀ (z₀ + η₀ • G zHatInit) z₀ k := by
  induction k using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | m
    · rfl
    · simpa using anchoredPopovIterate_one_eq_reflectedGradientStep G η₀ z₀ zHatInit
    · rw [anchoredPopov_eq_reflectedGradient G hη₀ z₀ zHatInit m,
        reflectedGradientIterate_succ_succ, ih m (by omega), ih (m + 1) (by omega)]

/-- Shifted trajectory equivalence: for $\eta_0 \ne 0$, the shifted sequence $k \mapsto z^{k+1}$ of
`anchoredPopovIterate` with $\beta = 0$ and constant step $\eta_0$ coincides with
`reflectedGradientIterate` initialized at $(z^0, z^1)$. -/
theorem anchoredPopovIterate_succ_eq_reflectedGradientIterate (G : E → E) {η₀ : ℝ} (hη₀ : η₀ ≠ 0)
    (z₀ zHatInit : E) (k : ℕ) :
    anchoredPopovIterate G 0 (fun _ ↦ η₀) z₀ zHatInit (k + 1) =
      reflectedGradientIterate G η₀ z₀
        (anchoredPopovIterate G 0 (fun _ ↦ η₀) z₀ zHatInit 1) k := by
  induction k using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | m
    · rfl
    · simpa using anchoredPopov_eq_reflectedGradient G hη₀ z₀ zHatInit 0
    · rw [anchoredPopov_eq_reflectedGradient G hη₀ z₀ zHatInit (m + 1),
        reflectedGradientIterate_succ_succ, ih m (by omega), ih (m + 1) (by omega)]

/-- Fixed-point stationarity of `popovIter` at any zero $G(z^*) = 0$. -/
theorem popovIter_eq_of_map_eq_zero {G : E → E} {zStar : E} (hz : G zStar = 0) (η : ℕ → ℝ)
    (k : ℕ) :
    popovIter G η zStar zStar k = (zStar, zStar) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [popovIter, ih, hz]

/-- Stationarity of classical Popov iterates at an operator zero $G(z^*) = 0$. -/
theorem popovIterate_eq_of_map_eq_zero {G : E → E} {zStar : E} (hz : G zStar = 0) (η : ℕ → ℝ)
    (k : ℕ) :
    popovIterate G η zStar zStar k = zStar :=
  congrArg Prod.fst (popovIter_eq_of_map_eq_zero hz η k)

/-- Stationarity of classical Popov extrapolators at an operator zero $G(z^*) = 0$. -/
theorem popovExtrapolator_eq_of_map_eq_zero {G : E → E} {zStar : E} (hz : G zStar = 0)
    (η : ℕ → ℝ) (k : ℕ) :
    popovExtrapolator G η zStar zStar k = zStar :=
  congrArg Prod.snd (popovIter_eq_of_map_eq_zero hz η (k + 1))

/-- Fixed-point stationarity of `anchoredPopovIter` at any zero $G(z^*) = 0$. -/
theorem anchoredPopovIter_eq_of_map_eq_zero {G : E → E} {zStar : E} (hz : G zStar = 0)
    (β η : ℕ → ℝ) (k : ℕ) :
    anchoredPopovIter G β η zStar zStar k = (zStar, zStar) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [anchoredPopovIter, ih, convex_self_smul, hz, smul_zero, sub_zero]

/-- Stationarity of fixed-anchor Popov iterates at an operator zero $G(z^*) = 0$. -/
theorem anchoredPopovIterate_eq_of_map_eq_zero {G : E → E} {zStar : E} (hz : G zStar = 0)
    (β η : ℕ → ℝ) (k : ℕ) :
    anchoredPopovIterate G β η zStar zStar k = zStar :=
  congrArg Prod.fst (anchoredPopovIter_eq_of_map_eq_zero hz β η k)

/-- Stationarity of fixed-anchor Popov extrapolators at an operator zero $G(z^*) = 0$. -/
theorem anchoredPopovExtrapolator_eq_of_map_eq_zero {G : E → E} {zStar : E} (hz : G zStar = 0)
    (β η : ℕ → ℝ) (k : ℕ) :
    anchoredPopovExtrapolator G β η zStar zStar k = zStar :=
  congrArg Prod.snd (anchoredPopovIter_eq_of_map_eq_zero hz β η (k + 1))

/-- Stationarity of Malitsky's reflected gradient iterates at an operator zero $G(z^*) = 0$. -/
theorem reflectedGradientIterate_eq_of_map_eq_zero {G : E → E} {zStar : E} (hz : G zStar = 0)
    (η₀ : ℝ) (k : ℕ) :
    reflectedGradientIterate G η₀ zStar zStar k = zStar := by
  have hstep : reflectedGradientStep G η₀ zStar zStar = zStar := by
    rw [reflectedGradientStep_def, two_smul, add_sub_cancel_right, hz, smul_zero, sub_zero]
  have hstate : ∀ n, reflectedGradientState G η₀ zStar zStar n = (zStar, zStar) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [reflectedGradientState, ih, hstep]
  exact congrArg Prod.fst (hstate k)

end AnchoredPopov

end Papers.arxiv_2506_07290

end
