module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Giblin, Alexander Wettig, "Envelopes
   of lines, unfoldings and breaking symmetry", arXiv:2506.16547,
   https://arxiv.org/abs/2506.16547. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# General Envelopes of Planar Line Families (`GeneralEnvelope`)

General differential-calculus framework for envelopes of one-parameter families of planar lines
$F(t, x, y) = A(t)x + B(t)y + C(t) = 0$, their singular points ($F = F_t = F_{tt} = 0$), and the
third-order condition distinguishing simple cusps from higher singularities.

## Main declarations

* `Papers.arxiv_2506_16547.lineFamily`, `lineFamilyDt`, `lineFamilyDtt`, `lineFamilyDttt`,
  `lineFamilyDtttt`, `lineFamilyDttttt`: a one-parameter family of lines $A(t)x + B(t)y + C(t)$ and
  its partial derivatives in $t$ up to order $5$.
* `Papers.arxiv_2506_16547.envelopeDenom`, `envelopeX`, `envelopeY`, `envelopeCurve`: the
  discriminant determinant $A B' - A' B$ and explicit envelope parametrization.
* `Papers.arxiv_2506_16547.lineFamily_envelopeCurve_eq_zero`,
  `Papers.arxiv_2506_16547.lineFamilyDt_envelopeCurve_eq_zero`: the envelope satisfies
  $F = F_t = 0$ wherever $A B' - A' B \ne 0$.
* `Papers.arxiv_2506_16547.lineFamilyDtt_eq_zero_iff_deriv_eq_zero`: equivalence between
  $F_{tt}(t, X(t), Y(t)) = 0$ and vanishing velocity $(X'(t), Y'(t)) = (0, 0)$.
* `Papers.arxiv_2506_16547.higherCuspDet`,
  `Papers.arxiv_2506_16547.higherCuspDet_eq_zero_of_lineFamilyDttt_eq_zero`,
  `Papers.arxiv_2506_16547.lineFamilyDttt_eq_zero_of_higherCuspDet_eq_zero`,
  `Papers.arxiv_2506_16547.lineFamilyDttt_eq_zero_iff_higherCuspDet_eq_zero`,
  `Papers.arxiv_2506_16547.lineFamilyDttt_envelopeCurve_eq_zero_iff`: the third-order
  criterion $F_{ttt} = 0 \iff X'' Y''' - X''' Y'' = 0$ at singular points of the envelope.

## Source correspondence

* `Wettig-Giblin.tex` (`arXiv:2506.16547`):
  * Equation `\label{eq:Fgeneral}` and envelope formulas (`\S\ref{s:general}`): `lineFamily`,
    `envelopeX`, `envelopeY`, `envelopeCurve`, `lineFamily_envelopeCurve_eq_zero`,
    `lineFamilyDt_envelopeCurve_eq_zero`.
  * Lemma `\label{lemma:Ftt}`: `lineFamilyDtt_eq_zero_iff_deriv_eq_zero` and
    `lineFamilyDtt_envelopeCurve_eq_zero_iff`.
  * Lemma `\label{lemma:swallowtail}`: `higherCuspDet_eq_zero_of_lineFamilyDttt_eq_zero`,
    `lineFamilyDttt_eq_zero_of_higherCuspDet_eq_zero`,
    `lineFamilyDttt_eq_zero_iff_higherCuspDet_eq_zero`, and
    `lineFamilyDttt_envelopeCurve_eq_zero_iff`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2506_16547

/-! ### 1. General family of lines and partial derivatives in `t` -/

/-- One-parameter family of lines $F(t, x, y) = A(t)x + B(t)y + C(t)$ in the plane. -/
noncomputable def lineFamily (A B C : ℝ → ℝ) (t x y : ℝ) : ℝ :=
  A t * x + B t * y + C t

/-- First partial derivative $\partial_t F(t, x, y) = A'(t)x + B'(t)y + C'(t)$. -/
noncomputable def lineFamilyDt (A B C : ℝ → ℝ) (t x y : ℝ) : ℝ :=
  deriv A t * x + deriv B t * y + deriv C t

/-- Second partial derivative $\partial_{tt} F(t, x, y) = A''(t)x + B''(t)y + C''(t)$. -/
noncomputable def lineFamilyDtt (A B C : ℝ → ℝ) (t x y : ℝ) : ℝ :=
  iteratedDeriv 2 A t * x + iteratedDeriv 2 B t * y + iteratedDeriv 2 C t

/-- Third partial derivative $\partial_{ttt} F(t, x, y) = A'''(t)x + B'''(t)y + C'''(t)$. -/
noncomputable def lineFamilyDttt (A B C : ℝ → ℝ) (t x y : ℝ) : ℝ :=
  iteratedDeriv 3 A t * x + iteratedDeriv 3 B t * y + iteratedDeriv 3 C t

/-- Fourth partial derivative $\partial_{tttt} F(t, x, y) = A^{(4)}(t)x + B^{(4)}(t)y + C^{(4)}(t)$.
-/
noncomputable def lineFamilyDtttt (A B C : ℝ → ℝ) (t x y : ℝ) : ℝ :=
  iteratedDeriv 4 A t * x + iteratedDeriv 4 B t * y + iteratedDeriv 4 C t

/-- Fifth partial derivative $\partial_{ttttt} F(t, x, y) = A^{(5)}(t)x + B^{(5)}(t)y + C^{(5)}(t)$.
-/
noncomputable def lineFamilyDttttt (A B C : ℝ → ℝ) (t x y : ℝ) : ℝ :=
  iteratedDeriv 5 A t * x + iteratedDeriv 5 B t * y + iteratedDeriv 5 C t

@[simp]
theorem lineFamily_apply (A B C : ℝ → ℝ) (t x y : ℝ) :
    lineFamily A B C t x y = A t * x + B t * y + C t := rfl

@[simp]
theorem lineFamilyDt_apply (A B C : ℝ → ℝ) (t x y : ℝ) :
    lineFamilyDt A B C t x y = deriv A t * x + deriv B t * y + deriv C t := rfl

@[simp]
theorem lineFamilyDtt_apply (A B C : ℝ → ℝ) (t x y : ℝ) :
    lineFamilyDtt A B C t x y =
      iteratedDeriv 2 A t * x + iteratedDeriv 2 B t * y + iteratedDeriv 2 C t := rfl

@[simp]
theorem lineFamilyDttt_apply (A B C : ℝ → ℝ) (t x y : ℝ) :
    lineFamilyDttt A B C t x y =
      iteratedDeriv 3 A t * x + iteratedDeriv 3 B t * y + iteratedDeriv 3 C t := rfl

@[simp]
theorem lineFamilyDtttt_apply (A B C : ℝ → ℝ) (t x y : ℝ) :
    lineFamilyDtttt A B C t x y =
      iteratedDeriv 4 A t * x + iteratedDeriv 4 B t * y + iteratedDeriv 4 C t := rfl

@[simp]
theorem lineFamilyDttttt_apply (A B C : ℝ → ℝ) (t x y : ℝ) :
    lineFamilyDttttt A B C t x y =
      iteratedDeriv 5 A t * x + iteratedDeriv 5 B t * y + iteratedDeriv 5 C t := rfl

/-! ### 2. Envelope parametrization from `F = 0` and `F_t = 0` -/

/-- Determinant $A(t)B'(t) - A'(t)B(t)$ governing solvability of $F = F_t = 0$. -/
noncomputable def envelopeDenom (A B : ℝ → ℝ) (t : ℝ) : ℝ :=
  A t * deriv B t - deriv A t * B t

/-- First coordinate $X(t) = \frac{B(t)C'(t) - B'(t)C(t)}{A(t)B'(t) - A'(t)B(t)}$ of the envelope.
-/
noncomputable def envelopeX (A B C : ℝ → ℝ) (t : ℝ) : ℝ :=
  (B t * deriv C t - deriv B t * C t) / envelopeDenom A B t

/-- Second coordinate $Y(t) = \frac{A'(t)C(t) - A(t)C'(t)}{A(t)B'(t) - A'(t)B(t)}$ of the envelope.
-/
noncomputable def envelopeY (A B C : ℝ → ℝ) (t : ℝ) : ℝ :=
  (deriv A t * C t - A t * deriv C t) / envelopeDenom A B t

/-- Parametrized envelope curve $t \mapsto (X(t), Y(t))$ of $A(t)x + B(t)y + C(t) = 0$. -/
noncomputable def envelopeCurve (A B C : ℝ → ℝ) (t : ℝ) : ℝ × ℝ :=
  (envelopeX A B C t, envelopeY A B C t)

theorem envelopeDenom_apply (A B : ℝ → ℝ) (t : ℝ) :
    envelopeDenom A B t = A t * deriv B t - deriv A t * B t := rfl

theorem envelopeX_apply (A B C : ℝ → ℝ) (t : ℝ) :
    envelopeX A B C t = (B t * deriv C t - deriv B t * C t) / envelopeDenom A B t := rfl

theorem envelopeY_apply (A B C : ℝ → ℝ) (t : ℝ) :
    envelopeY A B C t = (deriv A t * C t - A t * deriv C t) / envelopeDenom A B t := rfl

@[simp]
theorem envelopeCurve_apply (A B C : ℝ → ℝ) (t : ℝ) :
    envelopeCurve A B C t = (envelopeX A B C t, envelopeY A B C t) := rfl

/-- Wherever $A(t)B'(t) - A'(t)B(t) \ne 0$, the envelope point $(X(t), Y(t))$ lies on the line
$F(t, x, y) = 0$. -/
theorem lineFamily_envelopeCurve_eq_zero {A B C : ℝ → ℝ} {t : ℝ}
    (hdenom : envelopeDenom A B t ≠ 0) :
    lineFamily A B C t (envelopeX A B C t) (envelopeY A B C t) = 0 := by
  simp only [lineFamily_apply, envelopeX_apply, envelopeY_apply]
  rw [envelopeDenom_apply] at hdenom ⊢
  calc
    A t * ((B t * deriv C t - deriv B t * C t) / (A t * deriv B t - deriv A t * B t)) +
        B t * ((deriv A t * C t - A t * deriv C t) / (A t * deriv B t - deriv A t * B t)) +
        C t
      = (A t * (B t * deriv C t - deriv B t * C t) +
          B t * (deriv A t * C t - A t * deriv C t) +
          C t * (A t * deriv B t - deriv A t * B t)) /
          (A t * deriv B t - deriv A t * B t) := by
          rw [add_div, add_div, mul_div_cancel_right₀ _ hdenom]
          ring
    _ = 0 := by
          have hnum :
              A t * (B t * deriv C t - deriv B t * C t) +
                B t * (deriv A t * C t - A t * deriv C t) +
                C t * (A t * deriv B t - deriv A t * B t) = 0 := by ring
          rw [hnum, zero_div]

/-- Wherever $A(t)B'(t) - A'(t)B(t) \ne 0$, the envelope point $(X(t), Y(t))$ satisfies
$\partial_t F(t, X(t), Y(t)) = 0$. -/
theorem lineFamilyDt_envelopeCurve_eq_zero {A B C : ℝ → ℝ} {t : ℝ}
    (hdenom : envelopeDenom A B t ≠ 0) :
    lineFamilyDt A B C t (envelopeX A B C t) (envelopeY A B C t) = 0 := by
  simp only [lineFamilyDt_apply, envelopeX_apply, envelopeY_apply]
  rw [envelopeDenom_apply] at hdenom ⊢
  calc
    deriv A t * ((B t * deriv C t - deriv B t * C t) / (A t * deriv B t - deriv A t * B t)) +
        deriv B t * ((deriv A t * C t - A t * deriv C t) / (A t * deriv B t - deriv A t * B t)) +
        deriv C t
      = (deriv A t * (B t * deriv C t - deriv B t * C t) +
          deriv B t * (deriv A t * C t - A t * deriv C t) +
          deriv C t * (A t * deriv B t - deriv A t * B t)) /
          (A t * deriv B t - deriv A t * B t) := by
          rw [add_div, add_div, mul_div_cancel_right₀ _ hdenom]
          ring
    _ = 0 := by
          have hnum :
              deriv A t * (B t * deriv C t - deriv B t * C t) +
                deriv B t * (deriv A t * C t - A t * deriv C t) +
                deriv C t * (A t * deriv B t - deriv A t * B t) = 0 := by ring
          rw [hnum, zero_div]

/-- Uniqueness of the solution to $F(t, x, y) = 0$ and $\partial_t F(t, x, y) = 0$ when
$A(t)B'(t) - A'(t)B(t) \ne 0$. -/
theorem eq_envelopeCurve_of_lineFamily_eq_zero {A B C : ℝ → ℝ} {t x y : ℝ}
    (hdenom : envelopeDenom A B t ≠ 0)
    (hF : lineFamily A B C t x y = 0)
    (hFt : lineFamilyDt A B C t x y = 0) :
    (x, y) = envelopeCurve A B C t := by
  simp only [lineFamily_apply] at hF
  simp only [lineFamilyDt_apply] at hFt
  rw [envelopeDenom_apply] at hdenom
  ext
  · simp only [envelopeCurve, envelopeX_apply, envelopeDenom_apply]
    rw [eq_div_iff hdenom]
    linear_combination deriv B t * hF - B t * hFt
  · simp only [envelopeCurve, envelopeY_apply, envelopeDenom_apply]
    rw [eq_div_iff hdenom]
    linear_combination -deriv A t * hF + A t * hFt

/-! ### 3. Second-derivative singularity test (`lemma:Ftt`) -/

private lemma deriv_iteratedDeriv_one_eq (f : ℝ → ℝ) (t : ℝ) :
    deriv (deriv f) t = iteratedDeriv 2 f t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

private lemma contDiffAt_deriv_of_succ {f : ℝ → ℝ} {t : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ (n + 1 : ℕ) f t) :
    ContDiffAt ℝ n (deriv f) t :=
  (hf.fderiv_right (by norm_cast)).clm_apply contDiffAt_const

private lemma differentiableAt_deriv_of_two {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ 2 f t) :
    DifferentiableAt ℝ (deriv f) t :=
  (contDiffAt_deriv_of_succ (n := 1) hf).differentiableAt one_ne_zero

private lemma hasDerivAt_lineEval {A B C X Y : ℝ → ℝ} {t : ℝ}
    (hA : DifferentiableAt ℝ A t) (hB : DifferentiableAt ℝ B t) (hC : DifferentiableAt ℝ C t)
    (hX : DifferentiableAt ℝ X t) (hY : DifferentiableAt ℝ Y t) :
    HasDerivAt (fun u ↦ A u * X u + B u * Y u + C u)
      ((deriv A t * X t + A t * deriv X t) +
        (deriv B t * Y t + B t * deriv Y t) + deriv C t) t :=
  ((hA.hasDerivAt.mul hX.hasDerivAt).add (hB.hasDerivAt.mul hY.hasDerivAt)).add hC.hasDerivAt

private lemma ortho_first_order {A B C X Y : ℝ → ℝ} {t : ℝ}
    (hF : ∀ᶠ u in 𝓝 t, lineFamily A B C u (X u) (Y u) = 0)
    (hFt : lineFamilyDt A B C t (X t) (Y t) = 0)
    (hA : DifferentiableAt ℝ A t) (hB : DifferentiableAt ℝ B t) (hC : DifferentiableAt ℝ C t)
    (hX : DifferentiableAt ℝ X t) (hY : DifferentiableAt ℝ Y t) :
    A t * deriv X t + B t * deriv Y t = 0 := by
  have hFeq : (fun u ↦ A u * X u + B u * Y u + C u) =ᶠ[𝓝 t] 0 := hF
  have h0 : deriv (fun u ↦ A u * X u + B u * Y u + C u) t = 0 := by
    rw [hFeq.deriv_eq]
    simp
  rw [(hasDerivAt_lineEval hA hB hC hX hY).deriv] at h0
  simp only [lineFamilyDt_apply] at hFt
  linarith

private lemma ortho_second_order {A B C X Y : ℝ → ℝ} {t : ℝ}
    (hFt : ∀ᶠ u in 𝓝 t, lineFamilyDt A B C u (X u) (Y u) = 0)
    (hA : ContDiffAt ℝ 2 A t) (hB : ContDiffAt ℝ 2 B t) (hC : ContDiffAt ℝ 2 C t)
    (hX : DifferentiableAt ℝ X t) (hY : DifferentiableAt ℝ Y t) :
    lineFamilyDtt A B C t (X t) (Y t) + deriv A t * deriv X t + deriv B t * deriv Y t = 0 := by
  have hAd : DifferentiableAt ℝ (deriv A) t := differentiableAt_deriv_of_two hA
  have hBd : DifferentiableAt ℝ (deriv B) t := differentiableAt_deriv_of_two hB
  have hCd : DifferentiableAt ℝ (deriv C) t := differentiableAt_deriv_of_two hC
  have hFteq : (fun u ↦ deriv A u * X u + deriv B u * Y u + deriv C u) =ᶠ[𝓝 t] 0 := hFt
  have h0 : deriv (fun u ↦ deriv A u * X u + deriv B u * Y u + deriv C u) t = 0 := by
    rw [hFteq.deriv_eq]
    simp
  rw [(hasDerivAt_lineEval hAd hBd hCd hX hY).deriv] at h0
  rw [deriv_iteratedDeriv_one_eq, deriv_iteratedDeriv_one_eq, deriv_iteratedDeriv_one_eq] at h0
  simp only [lineFamilyDtt_apply]
  linarith

/-- **Second-derivative singularity criterion**: if $(X(u), Y(u))$ satisfies
$F(u, X(u), Y(u)) = \partial_t F(u, X(u), Y(u)) = 0$ near $t$ and $A(t)B'(t) - A'(t)B(t) \ne 0$,
then $\partial_{tt} F(t, X(t), Y(t)) = 0$ if and only if $X'(t) = 0$ and $Y'(t) = 0$. -/
theorem lineFamilyDtt_eq_zero_iff_deriv_eq_zero {A B C X Y : ℝ → ℝ} {t : ℝ}
    (hF : ∀ᶠ u in 𝓝 t, lineFamily A B C u (X u) (Y u) = 0)
    (hFt : ∀ᶠ u in 𝓝 t, lineFamilyDt A B C u (X u) (Y u) = 0)
    (hA : ContDiffAt ℝ 2 A t) (hB : ContDiffAt ℝ 2 B t) (hC : ContDiffAt ℝ 2 C t)
    (hX : DifferentiableAt ℝ X t) (hY : DifferentiableAt ℝ Y t)
    (hdenom : envelopeDenom A B t ≠ 0) :
    lineFamilyDtt A B C t (X t) (Y t) = 0 ↔ deriv X t = 0 ∧ deriv Y t = 0 := by
  have hA1 : DifferentiableAt ℝ A t := hA.differentiableAt (by norm_num)
  have hB1 : DifferentiableAt ℝ B t := hB.differentiableAt (by norm_num)
  have hC1 : DifferentiableAt ℝ C t := hC.differentiableAt (by norm_num)
  have h1 : A t * deriv X t + B t * deriv Y t = 0 :=
    ortho_first_order hF hFt.self_of_nhds hA1 hB1 hC1 hX hY
  have h2 : lineFamilyDtt A B C t (X t) (Y t) +
      deriv A t * deriv X t + deriv B t * deriv Y t = 0 :=
    ortho_second_order hFt hA hB hC hX hY
  rw [envelopeDenom_apply] at hdenom
  constructor
  · intro hFtt
    have h2' : deriv A t * deriv X t + deriv B t * deriv Y t = 0 := by linarith
    constructor
    · apply mul_left_cancel₀ hdenom
      linear_combination deriv B t * h1 - B t * h2'
    · apply mul_left_cancel₀ hdenom
      linear_combination -deriv A t * h1 + A t * h2'
  · rintro ⟨hX0, hY0⟩
    rw [hX0, hY0, mul_zero, mul_zero] at h2
    linarith

/-- Specialization of `lineFamilyDtt_eq_zero_iff_deriv_eq_zero` to the explicit envelope
parametrization `(envelopeX A B C, envelopeY A B C)`. -/
theorem lineFamilyDtt_envelopeCurve_eq_zero_iff {A B C : ℝ → ℝ} {t : ℝ}
    (hA : ContDiffAt ℝ 2 A t) (hB : ContDiffAt ℝ 2 B t) (hC : ContDiffAt ℝ 2 C t)
    (hdenom : envelopeDenom A B t ≠ 0) :
    lineFamilyDtt A B C t (envelopeX A B C t) (envelopeY A B C t) = 0 ↔
      deriv (envelopeX A B C) t = 0 ∧ deriv (envelopeY A B C) t = 0 := by
  have hA1 : DifferentiableAt ℝ A t := hA.differentiableAt (by norm_num)
  have hB1 : DifferentiableAt ℝ B t := hB.differentiableAt (by norm_num)
  have hC1 : DifferentiableAt ℝ C t := hC.differentiableAt (by norm_num)
  have hAd : DifferentiableAt ℝ (deriv A) t := differentiableAt_deriv_of_two hA
  have hBd : DifferentiableAt ℝ (deriv B) t := differentiableAt_deriv_of_two hB
  have hCd : DifferentiableAt ℝ (deriv C) t := differentiableAt_deriv_of_two hC
  have hdenCont : ContinuousAt (envelopeDenom A B) t :=
    (hA1.continuousAt.mul hBd.continuousAt).sub (hAd.continuousAt.mul hB1.continuousAt)
  have hdenNhds : ∀ᶠ u in 𝓝 t, envelopeDenom A B u ≠ 0 :=
    hdenCont.eventually_ne hdenom
  have hX : DifferentiableAt ℝ (envelopeX A B C) t := by
    unfold envelopeX envelopeDenom
    exact ((hB1.mul hCd).sub (hBd.mul hC1)).div
      ((hA1.mul hBd).sub (hAd.mul hB1)) hdenom
  have hY : DifferentiableAt ℝ (envelopeY A B C) t := by
    unfold envelopeY envelopeDenom
    exact ((hAd.mul hC1).sub (hA1.mul hCd)).div
      ((hA1.mul hBd).sub (hAd.mul hB1)) hdenom
  exact lineFamilyDtt_eq_zero_iff_deriv_eq_zero
    (hdenNhds.mono fun _ hu ↦ lineFamily_envelopeCurve_eq_zero hu)
    (hdenNhds.mono fun _ hu ↦ lineFamilyDt_envelopeCurve_eq_zero hu)
    hA hB hC hX hY hdenom

/-! ### 4. Third-derivative higher-cusp criterion (`lemma:swallowtail`) -/

/-- Determinant $X''(t)Y'''(t) - X'''(t)Y''(t)$ whose non-vanishing at a singular point
$X'(t) = Y'(t) = 0$ characterizes a simple ($A_2$) cusp. -/
noncomputable def higherCuspDet (X Y : ℝ → ℝ) (t : ℝ) : ℝ :=
  iteratedDeriv 2 X t * iteratedDeriv 3 Y t - iteratedDeriv 3 X t * iteratedDeriv 2 Y t

theorem higherCuspDet_apply (X Y : ℝ → ℝ) (t : ℝ) :
    higherCuspDet X Y t =
      iteratedDeriv 2 X t * iteratedDeriv 3 Y t - iteratedDeriv 3 X t * iteratedDeriv 2 Y t := rfl

private lemma iteratedDeriv_two_mul_apply {f g : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ 2 f t) (hg : ContDiffAt ℝ 2 g t) :
    iteratedDeriv 2 (fun u ↦ f u * g u) t =
      f t * iteratedDeriv 2 g t + 2 * deriv f t * deriv g t + iteratedDeriv 2 f t * g t := by
  rw [iteratedDeriv_fun_mul hf hg]
  simp [Finset.sum_range_succ, Nat.choose]

private lemma iteratedDeriv_three_mul_apply {f g : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ 3 f t) (hg : ContDiffAt ℝ 3 g t) :
    iteratedDeriv 3 (fun u ↦ f u * g u) t =
      f t * iteratedDeriv 3 g t + 3 * deriv f t * iteratedDeriv 2 g t +
        3 * iteratedDeriv 2 f t * deriv g t + iteratedDeriv 3 f t * g t := by
  rw [iteratedDeriv_fun_mul hf hg]
  simp [Finset.sum_range_succ, Nat.choose]

private lemma third_order_relations {A B C X Y : ℝ → ℝ} {t : ℝ}
    (hF : ∀ᶠ u in 𝓝 t, lineFamily A B C u (X u) (Y u) = 0)
    (hFt : ∀ᶠ u in 𝓝 t, lineFamilyDt A B C u (X u) (Y u) = 0)
    (hFtt : lineFamilyDtt A B C t (X t) (Y t) = 0)
    (hA : ContDiffAt ℝ 3 A t) (hB : ContDiffAt ℝ 3 B t) (hC : ContDiffAt ℝ 3 C t)
    (hX : ContDiffAt ℝ 3 X t) (hY : ContDiffAt ℝ 3 Y t)
    (hX1 : deriv X t = 0) (hY1 : deriv Y t = 0) :
    A t * iteratedDeriv 2 X t + B t * iteratedDeriv 2 Y t = 0 ∧
      A t * iteratedDeriv 3 X t + B t * iteratedDeriv 3 Y t =
        2 * lineFamilyDttt A B C t (X t) (Y t) := by
  have hA2 : ContDiffAt ℝ 2 A t := hA.of_le (by norm_num)
  have hB2 : ContDiffAt ℝ 2 B t := hB.of_le (by norm_num)
  have hC2 : ContDiffAt ℝ 2 C t := hC.of_le (by norm_num)
  have hX2 : ContDiffAt ℝ 2 X t := hX.of_le (by norm_num)
  have hY2 : ContDiffAt ℝ 2 Y t := hY.of_le (by norm_num)
  have hAd2 : ContDiffAt ℝ 2 (deriv A) t := contDiffAt_deriv_of_succ (n := 2) hA
  have hBd2 : ContDiffAt ℝ 2 (deriv B) t := contDiffAt_deriv_of_succ (n := 2) hB
  have hCd2 : ContDiffAt ℝ 2 (deriv C) t := contDiffAt_deriv_of_succ (n := 2) hC
  have hFeq : (fun u ↦ A u * X u + B u * Y u + C u) =ᶠ[𝓝 t] 0 := hF
  have hFteq : (fun u ↦ deriv A u * X u + deriv B u * Y u + deriv C u) =ᶠ[𝓝 t] 0 := hFt
  have h_id2 : iteratedDeriv 2 (fun u ↦ A u * X u + B u * Y u + C u) t = 0 := by
    rw [hFeq.iteratedDeriv_eq 2]
    simp
  rw [iteratedDeriv_fun_add ((hA2.mul hX2).add (hB2.mul hY2)) hC2,
    iteratedDeriv_fun_add (hA2.mul hX2) (hB2.mul hY2),
    iteratedDeriv_two_mul_apply hA2 hX2, iteratedDeriv_two_mul_apply hB2 hY2,
    hX1, hY1] at h_id2
  simp only [mul_zero, add_zero] at h_id2
  have h_id3 : iteratedDeriv 3 (fun u ↦ A u * X u + B u * Y u + C u) t = 0 := by
    rw [hFeq.iteratedDeriv_eq 3]
    simp
  rw [iteratedDeriv_fun_add ((hA.mul hX).add (hB.mul hY)) hC,
    iteratedDeriv_fun_add (hA.mul hX) (hB.mul hY),
    iteratedDeriv_three_mul_apply hA hX, iteratedDeriv_three_mul_apply hB hY,
    hX1, hY1] at h_id3
  simp only [mul_zero, add_zero] at h_id3
  have h_dt2 : iteratedDeriv 2 (fun u ↦ deriv A u * X u + deriv B u * Y u + deriv C u) t = 0 := by
    rw [hFteq.iteratedDeriv_eq 2]
    simp
  rw [iteratedDeriv_fun_add ((hAd2.mul hX2).add (hBd2.mul hY2)) hCd2,
    iteratedDeriv_fun_add (hAd2.mul hX2) (hBd2.mul hY2),
    iteratedDeriv_two_mul_apply hAd2 hX2, iteratedDeriv_two_mul_apply hBd2 hY2,
    hX1, hY1] at h_dt2
  simp only [mul_zero, add_zero] at h_dt2
  have hAd_2 : iteratedDeriv 2 (deriv A) t = iteratedDeriv 3 A t :=
    congrFun (iteratedDeriv_succ' (n := 2) (f := A)).symm t
  have hBd_2 : iteratedDeriv 2 (deriv B) t = iteratedDeriv 3 B t :=
    congrFun (iteratedDeriv_succ' (n := 2) (f := B)).symm t
  have hCd_2 : iteratedDeriv 2 (deriv C) t = iteratedDeriv 3 C t :=
    congrFun (iteratedDeriv_succ' (n := 2) (f := C)).symm t
  rw [hAd_2, hBd_2, hCd_2] at h_dt2
  simp only [lineFamilyDtt_apply] at hFtt
  simp only [lineFamilyDttt_apply]
  refine ⟨?_, ?_⟩ <;> linarith

/-- Forward direction of the third-order higher-cusp test: if $F = F_t = F_{tt} = 0$,
$X'(t) = Y'(t) = 0$, $(A(t), B(t)) \ne (0, 0)$, and $\partial_{ttt} F(t, X(t), Y(t)) = 0$, then
$X''(t)Y'''(t) - X'''(t)Y''(t) = 0$. -/
theorem higherCuspDet_eq_zero_of_lineFamilyDttt_eq_zero {A B C X Y : ℝ → ℝ} {t : ℝ}
    (hF : ∀ᶠ u in 𝓝 t, lineFamily A B C u (X u) (Y u) = 0)
    (hFt : ∀ᶠ u in 𝓝 t, lineFamilyDt A B C u (X u) (Y u) = 0)
    (hFtt : lineFamilyDtt A B C t (X t) (Y t) = 0)
    (hA : ContDiffAt ℝ 3 A t) (hB : ContDiffAt ℝ 3 B t) (hC : ContDiffAt ℝ 3 C t)
    (hX : ContDiffAt ℝ 3 X t) (hY : ContDiffAt ℝ 3 Y t)
    (hX1 : deriv X t = 0) (hY1 : deriv Y t = 0)
    (hAB : A t ≠ 0 ∨ B t ≠ 0)
    (hFttt : lineFamilyDttt A B C t (X t) (Y t) = 0) :
    higherCuspDet X Y t = 0 := by
  obtain ⟨h2, h3⟩ := third_order_relations hF hFt hFtt hA hB hC hX hY hX1 hY1
  rw [hFttt, mul_zero] at h3
  rw [higherCuspDet_apply]
  rcases hAB with hA0 | hB0
  · apply mul_left_cancel₀ hA0
    linear_combination iteratedDeriv 3 Y t * h2 - iteratedDeriv 2 Y t * h3
  · apply mul_left_cancel₀ hB0
    linear_combination -iteratedDeriv 3 X t * h2 + iteratedDeriv 2 X t * h3

/-- Converse direction of the third-order higher-cusp test: if $F = F_t = F_{tt} = 0$ and
$X'(t) = Y'(t) = 0$, then $X''(t)Y'''(t) - X'''(t)Y''(t) = 0$ implies
$\partial_{ttt} F(t, X(t), Y(t)) = 0$. -/
theorem lineFamilyDttt_eq_zero_of_higherCuspDet_eq_zero {A B C X Y : ℝ → ℝ} {t : ℝ}
    (hF : ∀ᶠ u in 𝓝 t, lineFamily A B C u (X u) (Y u) = 0)
    (hFt : ∀ᶠ u in 𝓝 t, lineFamilyDt A B C u (X u) (Y u) = 0)
    (hFtt : lineFamilyDtt A B C t (X t) (Y t) = 0)
    (hA : ContDiffAt ℝ 3 A t) (hB : ContDiffAt ℝ 3 B t) (hC : ContDiffAt ℝ 3 C t)
    (hX : ContDiffAt ℝ 3 X t) (hY : ContDiffAt ℝ 3 Y t)
    (hX1 : deriv X t = 0) (hY1 : deriv Y t = 0)
    (hdet : higherCuspDet X Y t = 0) :
    lineFamilyDttt A B C t (X t) (Y t) = 0 := by
  obtain ⟨h2, h3⟩ := third_order_relations hF hFt hFtt hA hB hC hX hY hX1 hY1
  rw [higherCuspDet_apply] at hdet
  by_cases hX2 : iteratedDeriv 2 X t = 0
  · by_cases hY2 : iteratedDeriv 2 Y t = 0
    · have hFeq : (fun u ↦ A u * X u + B u * Y u + C u) =ᶠ[𝓝 t] 0 := hF
      have h_id3 : iteratedDeriv 3 (fun u ↦ A u * X u + B u * Y u + C u) t = 0 := by
        rw [hFeq.iteratedDeriv_eq 3]
        simp
      rw [iteratedDeriv_fun_add ((hA.mul hX).add (hB.mul hY)) hC,
        iteratedDeriv_fun_add (hA.mul hX) (hB.mul hY),
        iteratedDeriv_three_mul_apply hA hX, iteratedDeriv_three_mul_apply hB hY,
        hX1, hY1, hX2, hY2] at h_id3
      simp only [mul_zero, add_zero] at h_id3
      simp only [lineFamilyDttt_apply] at h3 ⊢
      linarith
    · have h2Fttt : 2 * lineFamilyDttt A B C t (X t) (Y t) = 0 := by
        apply mul_left_cancel₀ hY2
        linear_combination iteratedDeriv 3 Y t * h2 - A t * hdet - h3 * iteratedDeriv 2 Y t
      linarith
  · have h2Fttt : 2 * lineFamilyDttt A B C t (X t) (Y t) = 0 := by
      apply mul_left_cancel₀ hX2
      linear_combination iteratedDeriv 3 X t * h2 + B t * hdet - h3 * iteratedDeriv 2 X t
    linarith

/-- Full equivalence of the third-order higher-cusp criterion: at a singular
point $X'(t) = Y'(t) = 0$ of an envelope with $F = F_t = F_{tt} = 0$ and $(A(t), B(t)) \ne (0, 0)$,
$\partial_{ttt} F(t, X(t), Y(t)) = 0$ if and only if $X''(t)Y'''(t) - X'''(t)Y''(t) = 0$. -/
theorem lineFamilyDttt_eq_zero_iff_higherCuspDet_eq_zero {A B C X Y : ℝ → ℝ} {t : ℝ}
    (hF : ∀ᶠ u in 𝓝 t, lineFamily A B C u (X u) (Y u) = 0)
    (hFt : ∀ᶠ u in 𝓝 t, lineFamilyDt A B C u (X u) (Y u) = 0)
    (hFtt : lineFamilyDtt A B C t (X t) (Y t) = 0)
    (hA : ContDiffAt ℝ 3 A t) (hB : ContDiffAt ℝ 3 B t) (hC : ContDiffAt ℝ 3 C t)
    (hX : ContDiffAt ℝ 3 X t) (hY : ContDiffAt ℝ 3 Y t)
    (hX1 : deriv X t = 0) (hY1 : deriv Y t = 0)
    (hAB : A t ≠ 0 ∨ B t ≠ 0) :
    lineFamilyDttt A B C t (X t) (Y t) = 0 ↔ higherCuspDet X Y t = 0 :=
  ⟨higherCuspDet_eq_zero_of_lineFamilyDttt_eq_zero hF hFt hFtt hA hB hC hX hY hX1 hY1 hAB,
    lineFamilyDttt_eq_zero_of_higherCuspDet_eq_zero hF hFt hFtt hA hB hC hX hY hX1 hY1⟩

/-- Specialization of the third-order higher-cusp criterion to the explicit envelope
parametrization `(envelopeX A B C, envelopeY A B C)`. -/
theorem lineFamilyDttt_envelopeCurve_eq_zero_iff {A B C : ℝ → ℝ} {t : ℝ}
    (hA : ContDiffAt ℝ 4 A t) (hB : ContDiffAt ℝ 4 B t) (hC : ContDiffAt ℝ 4 C t)
    (hdenom : envelopeDenom A B t ≠ 0)
    (hFtt : lineFamilyDtt A B C t (envelopeX A B C t) (envelopeY A B C t) = 0) :
    lineFamilyDttt A B C t (envelopeX A B C t) (envelopeY A B C t) = 0 ↔
      higherCuspDet (envelopeX A B C) (envelopeY A B C) t = 0 := by
  have hA3 : ContDiffAt ℝ 3 A t := hA.of_le (by norm_num)
  have hB3 : ContDiffAt ℝ 3 B t := hB.of_le (by norm_num)
  have hC3 : ContDiffAt ℝ 3 C t := hC.of_le (by norm_num)
  have hAd3 : ContDiffAt ℝ 3 (deriv A) t := contDiffAt_deriv_of_succ (n := 3) hA
  have hBd3 : ContDiffAt ℝ 3 (deriv B) t := contDiffAt_deriv_of_succ (n := 3) hB
  have hCd3 : ContDiffAt ℝ 3 (deriv C) t := contDiffAt_deriv_of_succ (n := 3) hC
  have hdenCont : ContinuousAt (envelopeDenom A B) t :=
    (hA3.continuousAt.mul hBd3.continuousAt).sub (hAd3.continuousAt.mul hB3.continuousAt)
  have hdenNhds : ∀ᶠ u in 𝓝 t, envelopeDenom A B u ≠ 0 :=
    hdenCont.eventually_ne hdenom
  have hX3 : ContDiffAt ℝ 3 (envelopeX A B C) t :=
    ((hB3.mul hCd3).sub (hBd3.mul hC3)).div
      ((hA3.mul hBd3).sub (hAd3.mul hB3)) hdenom
  have hY3 : ContDiffAt ℝ 3 (envelopeY A B C) t :=
    ((hAd3.mul hC3).sub (hA3.mul hCd3)).div
      ((hA3.mul hBd3).sub (hAd3.mul hB3)) hdenom
  obtain ⟨hX1, hY1⟩ :=
    (lineFamilyDtt_envelopeCurve_eq_zero_iff
      (hA.of_le (by norm_num)) (hB.of_le (by norm_num)) (hC.of_le (by norm_num)) hdenom).mp hFtt
  have hAB : A t ≠ 0 ∨ B t ≠ 0 := by
    by_cases hA0 : A t = 0
    · right
      intro hB0
      apply hdenom
      rw [envelopeDenom_apply, hA0, hB0]
      ring
    · exact Or.inl hA0
  exact lineFamilyDttt_eq_zero_iff_higherCuspDet_eq_zero
    (hdenNhds.mono fun _ hu ↦ lineFamily_envelopeCurve_eq_zero hu)
    (hdenNhds.mono fun _ hu ↦ lineFamilyDt_envelopeCurve_eq_zero hu)
    hFtt hA3 hB3 hC3 hX3 hY3 hX1 hY1 hAB

end Papers.arxiv_2506_16547
