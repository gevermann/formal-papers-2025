module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dragan Stankov, "Approximation of the
   number of nonunimodular zeros of a self-reciprocal polynomial", arXiv:2509.01015,
   https://arxiv.org/abs/2509.01015. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2509_01015.BivariatePoly

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Envelopes of One-Parameter Curve Families and the Unimodular Function `f₁`

Formalizes the envelope theory and unimodular root analysis from Dragan Stankov's
*Approximation of the number of nonunimodular zeros of a self-reciprocal polynomial*
(`arXiv:2509.01015`), proved under standard Lean axioms:

* `HasSameTangentLine`, `hasSameTangentLine_iff_slope`, `IsEnvelopeOn`, `IsEnvelope`, and the
  differentiability projections `IsEnvelopeOn.differentiableAt_{x,y,g,h}`.
* Widder's envelope theorem (`isEnvelopeOn_of_partial_deriv_eq_zero` and
  `isEnvelope_of_partial_deriv_eq_zero`), unit-circle witness (`isEnvelope_unitCircles`), and
  negative corner-curve witnesses (`not_isEnvelope_abs_corner`,
  `not_isEnvelopeOn_abs_param_corner`).
* The unimodular trigonometric function `f1`, its identity `eval_P23InvC_exp` for
  `P^×_{2,3}(e^{it}, e^{int})`, its parameter derivative `hasDerivAt_f1_param`, the three
  envelopes `envelopeUpper`, `envelopeLower`, and `envelopeThird`, envelope verification
  (`isEnvelopeOn_f1_envelopeUpper`, `isEnvelopeOn_f1_envelopeLower`), and exact zeros on `[0, 2π]`.

## Source correspondence

* `ApproxMahlerCR.tex` (`arXiv:2509.01015`):
  * Section 3.1 (`\label{famCur}`, lines 667–678): `HasSameTangentLine`,
    `IsEnvelopeOn`, `IsEnvelope`.
  * Section 3.1 (Widder Ch. 4 Theorem 6, `\eqref{slope}`, lines 680–715):
    `hasSameTangentLine_iff_slope`, `isEnvelopeOn_of_partial_deriv_eq_zero`,
    `isEnvelope_of_partial_deriv_eq_zero`.
  * Section 3.1 (`\label{eqEnv1}`, lines 730–790): `f1`, `eval_P23InvC_exp`,
    `hasDerivAt_f1_param`, `envelopeUpper`, `envelopeLower`, `envelopeThird`,
    `isEnvelopeOn_f1_envelopeUpper`, `isEnvelopeOn_f1_envelopeLower`,
    `envelopeLower_eq_zero_iff`, `envelopeUpper_eq_zero_iff`, `two_mul_arccos_neg_eq`,
    `envelopeThird_neg`.
-/

public section

namespace Papers.arxiv_2509_01015

open Filter Polynomial Set Topology

section EnvelopeTheory

/-- Two regular plane curves—one given implicitly with normal `(fx, fy)` and one given
parametrically with velocity `(gx, hy)`—have the same tangent line when both vectors are nonzero
and orthogonal (`fx * gx + fy * hy = 0`). -/
def HasSameTangentLine (fx fy gx hy : ℝ) : Prop :=
  fx ^ 2 + fy ^ 2 ≠ 0 ∧ gx ^ 2 + hy ^ 2 ≠ 0 ∧ fx * gx + fy * hy = 0

/-- Unfolding characterization of `HasSameTangentLine`. -/
theorem hasSameTangentLine_iff (fx fy gx hy : ℝ) :
    HasSameTangentLine fx fy gx hy ↔
      fx ^ 2 + fy ^ 2 ≠ 0 ∧ gx ^ 2 + hy ^ 2 ≠ 0 ∧ fx * gx + fy * hy = 0 :=
  Iff.rfl

/-- Slope characterization of tangent-line coincidence for regular implicit and parametric curves:
either both tangents are vertical (`fy = 0 ↔ gx = 0`), or both slopes are finite and equal
(`-(fx / fy) = hy / gx`). -/
theorem hasSameTangentLine_iff_slope {fx fy gx hy : ℝ}
    (hf : fx ^ 2 + fy ^ 2 ≠ 0) (hg : gx ^ 2 + hy ^ 2 ≠ 0) :
    HasSameTangentLine fx fy gx hy ↔
      (fy = 0 ↔ gx = 0) ∧ (fy ≠ 0 → gx ≠ 0 → -(fx / fy) = hy / gx) := by
  rw [hasSameTangentLine_iff]
  refine ⟨fun ⟨_, _, horth⟩ ↦ ?_, fun ⟨hvert, hslope⟩ ↦ ⟨hf, hg, ?_⟩⟩
  · refine ⟨⟨fun hfy ↦ ?_, fun hgx ↦ ?_⟩, fun hfy hgx ↦ ?_⟩
    · have hfx : fx ≠ 0 := fun h ↦ hf (by simp [h, hfy])
      rw [hfy, zero_mul, add_zero] at horth
      exact (mul_eq_zero.mp horth).resolve_left hfx
    · have hhy : hy ≠ 0 := fun h ↦ hg (by simp [hgx, h])
      rw [hgx, mul_zero, zero_add] at horth
      exact (mul_eq_zero.mp horth).resolve_right hhy
    · field_simp [hfy, hgx]; linarith
  · by_cases hfy : fy = 0
    · simp [hfy, hvert.mp hfy]
    · have hgx : gx ≠ 0 := mt hvert.mpr hfy
      have h := hslope hfy hgx
      field_simp [hfy, hgx] at h; linarith

/-- A parameterized curve `α ↦ (g α, h α)` is an envelope on `s` of the family `f x y α = 0` if
for every `α ∈ s`, `(g α, h α)` lies on `f(x, y, α) = 0`, `(x, y) ↦ f x y α` is differentiable
at `(g α, h α)`, `g` and `h` are differentiable at `α`, and both curves share the same tangent
line there. -/
def IsEnvelopeOn (f : ℝ → ℝ → ℝ → ℝ) (g h : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ α ∈ s,
    f (g α) (h α) α = 0 ∧
    DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2 α) (g α, h α) ∧
    DifferentiableAt ℝ g α ∧
    DifferentiableAt ℝ h α ∧
    HasSameTangentLine
      (deriv (fun x ↦ f x (h α) α) (g α))
      (deriv (fun y ↦ f (g α) y α) (h α))
      (deriv g α) (deriv h α)

/-- Unfolding characterization of `IsEnvelopeOn`. -/
theorem isEnvelopeOn_iff (f : ℝ → ℝ → ℝ → ℝ) (g h : ℝ → ℝ) (s : Set ℝ) :
    IsEnvelopeOn f g h s ↔
      ∀ α ∈ s,
        f (g α) (h α) α = 0 ∧
        DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2 α) (g α, h α) ∧
        DifferentiableAt ℝ g α ∧
        DifferentiableAt ℝ h α ∧
        HasSameTangentLine
          (deriv (fun x ↦ f x (h α) α) (g α))
          (deriv (fun y ↦ f (g α) y α) (h α))
          (deriv g α) (deriv h α) :=
  Iff.rfl

/-- A global envelope of a one-parameter family `f x y α = 0` over all `α ∈ ℝ`. -/
def IsEnvelope (f : ℝ → ℝ → ℝ → ℝ) (g h : ℝ → ℝ) : Prop :=
  IsEnvelopeOn f g h Set.univ

/-- Unfolding identity for `IsEnvelope`. -/
theorem isEnvelope_def (f : ℝ → ℝ → ℝ → ℝ) (g h : ℝ → ℝ) :
    IsEnvelope f g h = IsEnvelopeOn f g h Set.univ := by
  rfl

/-- Unfolding characterization of `IsEnvelope`. -/
theorem isEnvelope_iff (f : ℝ → ℝ → ℝ → ℝ) (g h : ℝ → ℝ) :
    IsEnvelope f g h ↔
      ∀ α : ℝ,
        f (g α) (h α) α = 0 ∧
        DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2 α) (g α, h α) ∧
        DifferentiableAt ℝ g α ∧
        DifferentiableAt ℝ h α ∧
        HasSameTangentLine
          (deriv (fun x ↦ f x (h α) α) (g α))
          (deriv (fun y ↦ f (g α) y α) (h α))
          (deriv g α) (deriv h α) := by
  simp [IsEnvelope, IsEnvelopeOn]

/-- Partial differentiability in `x` along an envelope curve. -/
theorem IsEnvelopeOn.differentiableAt_x {f : ℝ → ℝ → ℝ → ℝ} {g h : ℝ → ℝ} {s : Set ℝ}
    (henv : IsEnvelopeOn f g h s) {α : ℝ} (hα : α ∈ s) :
    DifferentiableAt ℝ (fun x ↦ f x (h α) α) (g α) := by
  change DifferentiableAt ℝ ((fun p : ℝ × ℝ ↦ f p.1 p.2 α) ∘ fun x ↦ (x, h α)) (g α)
  exact (henv α hα).2.1.comp (g α) (differentiableAt_id.prodMk (differentiableAt_const _))

/-- Partial differentiability in `y` along an envelope curve. -/
theorem IsEnvelopeOn.differentiableAt_y {f : ℝ → ℝ → ℝ → ℝ} {g h : ℝ → ℝ} {s : Set ℝ}
    (henv : IsEnvelopeOn f g h s) {α : ℝ} (hα : α ∈ s) :
    DifferentiableAt ℝ (fun y ↦ f (g α) y α) (h α) := by
  change DifferentiableAt ℝ ((fun p : ℝ × ℝ ↦ f p.1 p.2 α) ∘ fun y ↦ (g α, y)) (h α)
  exact (henv α hα).2.1.comp (h α) ((differentiableAt_const _).prodMk differentiableAt_id)

/-- Differentiability of the `x`-coordinate parametrization along an envelope curve. -/
theorem IsEnvelopeOn.differentiableAt_g {f : ℝ → ℝ → ℝ → ℝ} {g h : ℝ → ℝ} {s : Set ℝ}
    (henv : IsEnvelopeOn f g h s) {α : ℝ} (hα : α ∈ s) :
    DifferentiableAt ℝ g α :=
  (henv α hα).2.2.1

/-- Differentiability of the `y`-coordinate parametrization along an envelope curve. -/
theorem IsEnvelopeOn.differentiableAt_h {f : ℝ → ℝ → ℝ → ℝ} {g h : ℝ → ℝ} {s : Set ℝ}
    (henv : IsEnvelopeOn f g h s) {α : ℝ} (hα : α ∈ s) :
    DifferentiableAt ℝ h α :=
  (henv α hα).2.2.2.1

/-- Widder's envelope theorem on an open parameter domain `s`: if `f`, `g`, `h` are `C¹`, both
curves are regular along `(g α, h α)`, `f(g α, h α, α) = 0`, and `∂f/∂α(g α, h α, α) = 0`, then
`(g, h)` is an envelope of `f` on `s`. -/
theorem isEnvelopeOn_of_partial_deriv_eq_zero {f : ℝ → ℝ → ℝ → ℝ} {g h : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s)
    (hf : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hg : ContDiffOn ℝ 1 g s) (hh : ContDiffOn ℝ 1 h s)
    (hgrad : ∀ α ∈ s,
      deriv (fun x ↦ f x (h α) α) (g α) ^ 2 + deriv (fun y ↦ f (g α) y α) (h α) ^ 2 ≠ 0)
    (hvel : ∀ α ∈ s, deriv g α ^ 2 + deriv h α ^ 2 ≠ 0)
    (hzero : ∀ α ∈ s, f (g α) (h α) α = 0)
    (hparam : ∀ α ∈ s, deriv (fun a ↦ f (g α) (h α) a) α = 0) :
    IsEnvelopeOn f g h s := by
  intro α hα
  let F : ℝ × ℝ × ℝ → ℝ := fun p ↦ f p.1 p.2.1 p.2.2
  let p₀ : ℝ × ℝ × ℝ := (g α, h α, α)
  let L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := fderiv ℝ F p₀
  have hFL : HasFDerivAt F L p₀ := (hf.differentiable one_ne_zero).differentiableAt.hasFDerivAt
  have hfxy : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2 α) (g α, h α) := by
    change DifferentiableAt ℝ (F ∘ fun p : ℝ × ℝ ↦ (p.1, p.2, α)) (g α, h α)
    exact hFL.differentiableAt.comp (g α, h α)
      (differentiableAt_fst.prodMk (differentiableAt_snd.prodMk (differentiableAt_const _)))
  have hdg : HasDerivAt g (deriv g α) α :=
    ((hg.differentiableOn one_ne_zero).differentiableAt (hs.mem_nhds hα)).hasDerivAt
  have hdh : HasDerivAt h (deriv h α) α :=
    ((hh.differentiableOn one_ne_zero).differentiableAt (hs.mem_nhds hα)).hasDerivAt
  refine ⟨hzero α hα, hfxy, hdg.differentiableAt, hdh.differentiableAt,
    hgrad α hα, hvel α hα, ?_⟩
  have hfx : deriv (fun x ↦ f x (h α) α) (g α) = L (1, 0, 0) := by
    have hc : HasDerivAt (fun x : ℝ ↦ (x, h α, α)) (1, 0, 0) (g α) :=
      (hasDerivAt_id (g α)).prodMk
        ((hasDerivAt_const (g α) (h α)).prodMk (hasDerivAt_const (g α) α))
    exact (hFL.comp_hasDerivAt (g α) hc).deriv
  have hfy : deriv (fun y ↦ f (g α) y α) (h α) = L (0, 1, 0) := by
    have hc : HasDerivAt (fun y : ℝ ↦ (g α, y, α)) (0, 1, 0) (h α) :=
      (hasDerivAt_const (h α) (g α)).prodMk
        ((hasDerivAt_id (h α)).prodMk (hasDerivAt_const (h α) α))
    exact (hFL.comp_hasDerivAt (h α) hc).deriv
  have hfα : deriv (fun a ↦ f (g α) (h α) a) α = L (0, 0, 1) := by
    have hc : HasDerivAt (fun a : ℝ ↦ (g α, h α, a)) (0, 0, 1) α :=
      (hasDerivAt_const α (g α)).prodMk ((hasDerivAt_const α (h α)).prodMk (hasDerivAt_id α))
    exact (hFL.comp_hasDerivAt α hc).deriv
  have hcurve : HasDerivAt (fun a : ℝ ↦ (g a, h a, a)) (deriv g α, deriv h α, 1) α :=
    hdg.prodMk (hdh.prodMk (hasDerivAt_id' α))
  have hcomp := (hFL.comp_hasDerivAt α hcurve).deriv
  have hcomp0 : deriv (fun a ↦ f (g a) (h a) a) α = 0 :=
    ((hasDerivAt_const α (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨s, hs.mem_nhds hα, hzero⟩)).deriv
  have hLzero : L (deriv g α, deriv h α, 1) = 0 := hcomp.symm.trans hcomp0
  have hvec : (deriv g α, deriv h α, (1 : ℝ)) =
      deriv g α • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
        deriv h α • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hvec, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← hfx, ← hfy, ← hfα, hparam α hα, add_zero] at hLzero
  linarith

/-- Global form of Widder's envelope theorem (`Theorem 3`, `ApproxMahlerCR.tex:L680-693`) over all
`α ∈ ℝ`. -/
theorem isEnvelope_of_partial_deriv_eq_zero {f : ℝ → ℝ → ℝ → ℝ} {g h : ℝ → ℝ}
    (hf : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h)
    (hgrad : ∀ α : ℝ,
      deriv (fun x ↦ f x (h α) α) (g α) ^ 2 + deriv (fun y ↦ f (g α) y α) (h α) ^ 2 ≠ 0)
    (hvel : ∀ α : ℝ, deriv g α ^ 2 + deriv h α ^ 2 ≠ 0)
    (hzero : ∀ α : ℝ, f (g α) (h α) α = 0)
    (hparam : ∀ α : ℝ, deriv (fun a ↦ f (g α) (h α) a) α = 0) :
    IsEnvelope f g h :=
  isEnvelopeOn_of_partial_deriv_eq_zero isOpen_univ hf hg.contDiffOn hh.contDiffOn
    (fun α _ ↦ hgrad α) (fun α _ ↦ hvel α) (fun α _ ↦ hzero α) (fun α _ ↦ hparam α)

/-- Non-vacuity witness for Widder's global envelope theorem: the horizontal line `y = 1` is an
envelope of the family of unit circles `(x - α)^2 + y^2 - 1 = 0`. -/
theorem isEnvelope_unitCircles :
    IsEnvelope (fun x y α : ℝ ↦ (x - α) ^ 2 + y ^ 2 - 1) id (fun _ ↦ 1) := by
  refine isEnvelope_of_partial_deriv_eq_zero (by fun_prop) contDiff_id contDiff_const ?_ ?_ ?_ ?_
  · intro α
    simp only [id_eq]
    have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * (1 : ℝ)) 1 := by
      simpa using hasDerivAt_pow 2 (1 : ℝ)
    have hfy : HasDerivAt (fun y : ℝ ↦ (α - α) ^ 2 + y ^ 2 - 1) (2 * (1 : ℝ)) 1 := by
      simpa using ((hasDerivAt_const (1 : ℝ) ((α - α) ^ 2)).fun_add hsq).sub_const (1 : ℝ)
    rw [hfy.deriv]; positivity
  · intro α; rw [deriv_id, deriv_const]; norm_num
  · intro α; simp
  · intro α
    simp only [id_eq]
    have hlin : HasDerivAt (fun a : ℝ ↦ α - a) (-1 : ℝ) α := by
      simpa using (hasDerivAt_const α α).fun_sub (hasDerivAt_id α)
    have hfa : HasDerivAt (fun a : ℝ ↦ (α - a) ^ 2 + (1 : ℝ) ^ 2 - 1) 0 α := by
      simpa using ((hlin.pow 2).add_const ((1 : ℝ) ^ 2)).sub_const (1 : ℝ)
    exact hfa.deriv

private lemma not_differentiableAt_abs_zero' : ¬ DifferentiableAt ℝ (fun y : ℝ ↦ |y|) 0 := by
  intro h
  have h1 : HasDerivWithinAt (fun y : ℝ ↦ |y|) 1 (Set.Ici 0) 0 :=
    (hasDerivWithinAt_id (0 : ℝ) (Set.Ici 0)).congr (fun y hy ↦ abs_of_nonneg hy) abs_zero
  have h2 : HasDerivWithinAt (fun y : ℝ ↦ |y|) (-1) (Set.Iic 0) 0 :=
    (hasDerivWithinAt_id (0 : ℝ) (Set.Iic 0)).neg.congr
      (fun y hy ↦ abs_of_nonpos hy) (by simp)
  have hd1 : derivWithin (fun y : ℝ ↦ |y|) (Set.Ici 0) 0 = 1 :=
    h1.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)
  have hd2 : derivWithin (fun y : ℝ ↦ |y|) (Set.Iic 0) 0 = -1 :=
    h2.derivWithin (uniqueDiffOn_Iic 0 0 le_rfl)
  have heq1 : derivWithin (fun y : ℝ ↦ |y|) (Set.Ici 0) 0 = deriv (fun y : ℝ ↦ |y|) 0 :=
    h.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)
  have heq2 : derivWithin (fun y : ℝ ↦ |y|) (Set.Iic 0) 0 = deriv (fun y : ℝ ↦ |y|) 0 :=
    h.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Iic 0 0 le_rfl)
  linarith

/-- Non-differentiable corner curve families are rejected by `IsEnvelope`: `|y - α| + x = 0`
along `(0, α)` has a corner at `(0, α)` even though the totalized `deriv` of `|y - α|` vanishes
there. -/
theorem not_isEnvelope_abs_corner :
    ¬ IsEnvelope (fun x y α : ℝ ↦ |y - α| + x) (fun _ ↦ 0) id := by
  intro h
  have hy := h.differentiableAt_y (Set.mem_univ 0)
  exact not_differentiableAt_abs_zero' (by simpa using hy)

/-- Non-differentiable parametric curves are rejected by `IsEnvelopeOn`: `(α, |α|)` fails
differentiability at `α = 0` even though the totalized `deriv` of `|α|` vanishes there. -/
theorem not_isEnvelopeOn_abs_param_corner :
    ¬ IsEnvelopeOn (fun _ y _ : ℝ ↦ y) id abs {0} := by
  intro h
  exact not_differentiableAt_abs_zero' (h.differentiableAt_h (Set.mem_singleton 0))

end EnvelopeTheory

section UnimodularEnvelopes

/-- The real trigonometric function `f₁(t, α)` governing unimodular roots of
`P^×_{2,3}(e^{it}, e^{iαt})`. -/
noncomputable def f1 (t α : ℝ) : ℝ :=
  2 * Real.cos ((2 * α + 1) * t) + 2 * Real.cos ((α + 1) * t) + 2 * Real.cos (α * t) + 1

/-- Unfolding identity for `f1`. -/
theorem f1_def (t α : ℝ) :
    f1 t α =
      2 * Real.cos ((2 * α + 1) * t) + 2 * Real.cos ((α + 1) * t) + 2 * Real.cos (α * t) + 1 := by
  rfl

/-- Helper identity expressing `2 * cos θ` in `ℂ` via complex exponentials. -/
private lemma two_mul_cos_eq_exp_add (θ : ℝ) :
    (2 * Real.cos θ : ℂ) = Complex.exp (Complex.I * θ) + Complex.exp (-(Complex.I * θ)) := by
  rw [Complex.ofReal_cos, Complex.cos]
  have h1 : (θ : ℂ) * Complex.I = Complex.I * θ := mul_comm _ _
  have h2 : -(θ : ℂ) * Complex.I = -(Complex.I * θ) := by ring
  rw [h1, h2]; ring

/-- Evaluating `P^×_{2,3}(x, x^n)` on the unit circle at `x = e^{it}` factors out `e^{i(2n+1)t}`
times the real trigonometric sum `f1 t n`. -/
theorem eval_P23InvC_exp (n : ℕ) (t : ℝ) :
    (specializePow n P23InvC).eval (Complex.exp (Complex.I * t)) =
      Complex.exp (Complex.I * ((2 * (n : ℝ) + 1) * t)) * (f1 t n : ℂ) := by
  rw [specializePow_P23InvC, f1_def]
  simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_one]
  simp only [two_mul_cos_eq_exp_add, ← Complex.exp_nat_mul,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_one]
  rw [mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, mul_one]
  simp only [← Complex.exp_add]
  have h0 : Complex.I * ((2 * (n : ℝ) + 1) * t) + -(Complex.I * ((2 * (n : ℝ) + 1) * t)) = 0 := by
    ring
  have h1 : Complex.I * ((2 * (n : ℝ) + 1) * t) + Complex.I * ((2 * (n : ℝ) + 1) * t) =
      ↑(4 * n + 2) * (Complex.I * t) := by push_cast; ring
  have h2 : Complex.I * ((2 * (n : ℝ) + 1) * t) + Complex.I * (((n : ℝ) + 1) * t) =
      ↑(3 * n + 2) * (Complex.I * t) := by push_cast; ring
  have h3 : Complex.I * ((2 * (n : ℝ) + 1) * t) + -(Complex.I * (((n : ℝ) + 1) * t)) =
      ↑n * (Complex.I * t) := by push_cast; ring
  have h4 : Complex.I * ((2 * (n : ℝ) + 1) * t) + Complex.I * ((n : ℝ) * t) =
      ↑(3 * n + 1) * (Complex.I * t) := by push_cast; ring
  have h5 : Complex.I * ((2 * (n : ℝ) + 1) * t) + -(Complex.I * ((n : ℝ) * t)) =
      ↑(n + 1) * (Complex.I * t) := by push_cast; ring
  have h6 : Complex.I * ((2 * (n : ℝ) + 1) * t) = ↑(2 * n + 1) * (Complex.I * t) := by
    push_cast; ring
  rw [h0, h1, h2, h3, h4, h5, h6, Complex.exp_zero]; ring

/-- A point `e^{it}` on the unit circle is a root of `P^×_{2,3}(x, x^n)` if and only if
`f1 t n = 0`. -/
theorem isRoot_specializePow_P23InvC_exp_iff (n : ℕ) (t : ℝ) :
    (specializePow n P23InvC).IsRoot (Complex.exp (Complex.I * t)) ↔ f1 t n = 0 := by
  rw [Polynomial.IsRoot, eval_P23InvC_exp, mul_eq_zero]
  simp [Complex.exp_ne_zero]

/-- Factored partial derivative of `f1 t α` with respect to the parameter `α`. -/
theorem hasDerivAt_f1_param (t α : ℝ) :
    HasDerivAt (fun a ↦ f1 t a)
      (-4 * t * Real.sin ((2 * α + 1) * t / 2) *
        (2 * Real.cos ((2 * α + 1) * t / 2) + Real.cos (t / 2))) α := by
  have h1 : HasDerivAt (fun a : ℝ ↦ 2 * Real.cos ((2 * a + 1) * t))
      (2 * (-Real.sin ((2 * α + 1) * t) * (2 * t))) α := by
    have hlin : HasDerivAt (fun a : ℝ ↦ (2 * a + 1) * t) (2 * t) α := by
      simpa using (((hasDerivAt_id α).const_mul 2).add_const 1).mul_const t
    exact hlin.cos.const_mul 2
  have h2 : HasDerivAt (fun a : ℝ ↦ 2 * Real.cos ((a + 1) * t))
      (2 * (-Real.sin ((α + 1) * t) * t)) α :=
    (HasDerivAt.cos (by simpa using ((hasDerivAt_id α).add_const 1).mul_const t)).const_mul 2
  have h3 : HasDerivAt (fun a : ℝ ↦ 2 * Real.cos (a * t))
      (2 * (-Real.sin (α * t) * t)) α :=
    (HasDerivAt.cos (by simpa using (hasDerivAt_id α).mul_const t)).const_mul 2
  have hsum : HasDerivAt (fun a ↦ f1 t a)
      (2 * (-Real.sin ((2 * α + 1) * t) * (2 * t)) +
        2 * (-Real.sin ((α + 1) * t) * t) + 2 * (-Real.sin (α * t) * t)) α := by
    simpa only [f1_def] using ((h1.fun_add h2).fun_add h3).add_const 1
  refine hsum.congr_deriv ?_
  set u := (2 * α + 1) * t / 2
  set v := t / 2
  have h2u : (2 * α + 1) * t = 2 * u := by simp only [u]; ring
  have huv_add : (α + 1) * t = u + v := by simp only [u, v]; ring
  have huv_sub : α * t = u - v := by simp only [u, v]; ring
  rw [h2u, huv_add, huv_sub, Real.sin_two_mul, Real.sin_add, Real.sin_sub]; ring

/-- The upper envelope curve `E₁(t) = 3 + 4 cos(t / 2)`. -/
noncomputable def envelopeUpper (t : ℝ) : ℝ := 3 + 4 * Real.cos (t / 2)

/-- Unfolding identity for `envelopeUpper`. -/
theorem envelopeUpper_def (t : ℝ) : envelopeUpper t = 3 + 4 * Real.cos (t / 2) := by rfl

/-- The lower envelope curve `E₂(t) = 3 - 4 cos(t / 2)`. -/
noncomputable def envelopeLower (t : ℝ) : ℝ := 3 - 4 * Real.cos (t / 2)

/-- Unfolding identity for `envelopeLower`. -/
theorem envelopeLower_def (t : ℝ) : envelopeLower t = 3 - 4 * Real.cos (t / 2) := by rfl

/-- The third (strictly negative) envelope curve `E₃(t) = -(1 + cos(t / 2)^2)`. -/
noncomputable def envelopeThird (t : ℝ) : ℝ := -(1 + Real.cos (t / 2) ^ 2)

/-- Unfolding identity for `envelopeThird`. -/
theorem envelopeThird_def (t : ℝ) : envelopeThird t = -(1 + Real.cos (t / 2) ^ 2) := by rfl

/-- Quadratic cosine expression for `f1 t α` in terms of `cos((2α + 1)t / 2)` and `cos(t / 2)`. -/
theorem f1_eq_quadratic_cos (t α : ℝ) :
    f1 t α =
      4 * Real.cos ((2 * α + 1) * t / 2) ^ 2 +
        4 * Real.cos ((2 * α + 1) * t / 2) * Real.cos (t / 2) - 1 := by
  rw [f1_def]
  set u := (2 * α + 1) * t / 2
  set v := t / 2
  have h2u : (2 * α + 1) * t = 2 * u := by simp only [u]; ring
  have huv_add : (α + 1) * t = u + v := by simp only [u, v]; ring
  have huv_sub : α * t = u - v := by simp only [u, v]; ring
  rw [h2u, huv_add, huv_sub, Real.cos_two_mul, Real.cos_add, Real.cos_sub]; ring

/-- On the locus `cos((2α + 1)t / 2) = 1`, `f1 t α` equals `envelopeUpper t`. -/
theorem f1_eq_envelopeUpper_of_cos_eq_one {t α : ℝ}
    (hcos : Real.cos ((2 * α + 1) * t / 2) = 1) : f1 t α = envelopeUpper t := by
  rw [f1_eq_quadratic_cos, hcos, envelopeUpper_def]; ring

/-- On the locus `cos((2α + 1)t / 2) = -1`, `f1 t α` equals `envelopeLower t`. -/
theorem f1_eq_envelopeLower_of_cos_eq_neg_one {t α : ℝ}
    (hcos : Real.cos ((2 * α + 1) * t / 2) = -1) : f1 t α = envelopeLower t := by
  rw [f1_eq_quadratic_cos, hcos, envelopeLower_def]; ring

/-- On the locus `2 cos((2α + 1)t / 2) + cos(t / 2) = 0`, `f1 t α` equals `envelopeThird t`. -/
theorem f1_eq_envelopeThird_of_two_cos_add_cos_eq_zero {t α : ℝ}
    (hcos : 2 * Real.cos ((2 * α + 1) * t / 2) + Real.cos (t / 2) = 0) :
    f1 t α = envelopeThird t := by
  rw [f1_eq_quadratic_cos, envelopeThird_def]; nlinarith

/-- The third envelope bounds `f1 t α` from below everywhere. -/
theorem envelopeThird_le_f1 (t α : ℝ) : envelopeThird t ≤ f1 t α := by
  rw [f1_eq_quadratic_cos, envelopeThird_def]
  nlinarith [sq_nonneg (2 * Real.cos ((2 * α + 1) * t / 2) + Real.cos (t / 2))]

/-- The parametric `t`-coordinate `g_k(α) = 2kπ / (2α + 1)` of the `k`-th envelope branch on
`α > -1/2`. -/
noncomputable def envelopeParamCurve (k : ℤ) (α : ℝ) : ℝ :=
  2 * (k : ℝ) * Real.pi / (2 * α + 1)

/-- Unfolding identity for `envelopeParamCurve`. -/
theorem envelopeParamCurve_def (k : ℤ) (α : ℝ) :
    envelopeParamCurve k α = 2 * (k : ℝ) * Real.pi / (2 * α + 1) := by
  rfl

/-- Argument identity `(2α + 1) * g_k(α) / 2 = kπ` on `α > -1/2`. -/
private lemma envelopeParamCurve_arg (k : ℤ) {α : ℝ} (hα : α ∈ Set.Ioi (-1 / 2 : ℝ)) :
    (2 * α + 1) * envelopeParamCurve k α / 2 = (k : ℝ) * Real.pi := by
  have hne : (2 * α + 1 : ℝ) ≠ 0 := by simp only [Set.mem_Ioi] at hα; linarith
  rw [envelopeParamCurve_def]; field_simp [hne]

/-- Shared envelope verification for any `C¹` curve `E : ℝ → ℝ` matching `f1` along
`t = 2kπ / (2α + 1)` (`k ≠ 0`). -/
private lemma isEnvelopeOn_f1_branch {k : ℤ} (hk : k ≠ 0) {E : ℝ → ℝ} (hE : ContDiff ℝ 1 E)
    (hmatch : ∀ α ∈ Set.Ioi (-1 / 2 : ℝ),
      f1 (envelopeParamCurve k α) α = E (envelopeParamCurve k α)) :
    IsEnvelopeOn (fun t z α ↦ f1 t α - z) (envelopeParamCurve k)
      (fun α ↦ E (envelopeParamCurve k α)) (Set.Ioi (-1 / 2 : ℝ)) := by
  have hden_ne : ∀ α ∈ Set.Ioi (-1 / 2 : ℝ), (2 * α + 1 : ℝ) ≠ 0 := fun α hα ↦ by
    simp only [Set.mem_Ioi] at hα; linarith
  have hg_cont : ContDiffOn ℝ 1 (envelopeParamCurve k) (Set.Ioi (-1 / 2 : ℝ)) := by
    rw [show envelopeParamCurve k = fun α : ℝ ↦ 2 * (k : ℝ) * Real.pi / (2 * α + 1) from
      funext (envelopeParamCurve_def k)]
    fun_prop (disch := exact hden_ne)
  refine isEnvelopeOn_of_partial_deriv_eq_zero isOpen_Ioi ?_ hg_cont
    (hE.comp_contDiffOn hg_cont) ?_ ?_ ?_ ?_
  · rw [show (fun p : ℝ × ℝ × ℝ ↦ f1 p.1 p.2.2 - p.2.1) =
        fun p : ℝ × ℝ × ℝ ↦
          2 * Real.cos ((2 * p.2.2 + 1) * p.1) + 2 * Real.cos ((p.2.2 + 1) * p.1) +
            2 * Real.cos (p.2.2 * p.1) + 1 - p.2.1 from funext fun p ↦ by rw [f1_def]]
    fun_prop
  · intro α _
    have hdz : HasDerivAt (fun z : ℝ ↦ f1 (envelopeParamCurve k α) α - z) (-1)
        (E (envelopeParamCurve k α)) := by
      simpa using (hasDerivAt_const (E (envelopeParamCurve k α))
        (f1 (envelopeParamCurve k α) α)).fun_sub (hasDerivAt_id _)
    rw [hdz.deriv]; positivity
  · intro α hα
    have hne : (2 * α + 1 : ℝ) ≠ 0 := hden_ne α hα
    have hlin : HasDerivAt (fun a : ℝ ↦ 2 * a + 1) 2 α := by
      simpa using ((hasDerivAt_id α).const_mul 2).add_const 1
    have hdg : HasDerivAt (envelopeParamCurve k)
        (-(2 * (k : ℝ) * Real.pi * 2) / (2 * α + 1) ^ 2) α := by
      have hdiv := (hasDerivAt_const α (2 * (k : ℝ) * Real.pi)).fun_div hlin hne
      rw [show (fun a : ℝ ↦ 2 * (k : ℝ) * Real.pi / (2 * a + 1)) = envelopeParamCurve k from
        funext fun a ↦ (envelopeParamCurve_def k a).symm, zero_mul, zero_sub] at hdiv
      exact hdiv
    have hdg_ne : deriv (envelopeParamCurve k) α ≠ 0 := by
      simp [hdg.deriv, hk, Real.pi_ne_zero, hne]
    nlinarith [sq_pos_of_ne_zero hdg_ne, sq_nonneg (deriv (fun a ↦ E (envelopeParamCurve k a)) α)]
  · intro α hα; rw [hmatch α hα, sub_self]
  · intro α hα
    have hda := (hasDerivAt_f1_param (envelopeParamCurve k α) α).sub_const
      (E (envelopeParamCurve k α))
    rw [hda.deriv, envelopeParamCurve_arg k hα, Real.sin_int_mul_pi]; ring

/-- For every nonzero even integer `k`, the branch `(2kπ / (2α + 1), E₁(2kπ / (2α + 1)))` is an
envelope of the family `f₁(t, α) - z = 0` on `(-1/2, ∞)`. -/
theorem isEnvelopeOn_f1_envelopeUpper {k : ℤ} (hk : k ≠ 0) (heven : Even k) :
    IsEnvelopeOn (fun t z α ↦ f1 t α - z) (envelopeParamCurve k)
      (fun α ↦ envelopeUpper (envelopeParamCurve k α)) (Set.Ioi (-1 / 2 : ℝ)) := by
  have hE : ContDiff ℝ 1 envelopeUpper := by
    rw [show envelopeUpper = fun t : ℝ ↦ 3 + 4 * Real.cos (t / 2) from funext envelopeUpper_def]
    fun_prop
  refine isEnvelopeOn_f1_branch hk hE fun α hα ↦
    f1_eq_envelopeUpper_of_cos_eq_one ?_
  rw [envelopeParamCurve_arg k hα]
  rcases heven with ⟨m, rfl⟩
  rw [show ((m + m : ℤ) : ℝ) * Real.pi = 0 + (m : ℝ) * (2 * Real.pi) by push_cast; ring,
    Real.cos_add_int_mul_two_pi, Real.cos_zero]

/-- For every nonzero odd integer `k`, the branch `(2kπ / (2α + 1), E₂(2kπ / (2α + 1)))` is an
envelope of the family `f₁(t, α) - z = 0` on `(-1/2, ∞)`. -/
theorem isEnvelopeOn_f1_envelopeLower {k : ℤ} (hk : k ≠ 0) (hodd : Odd k) :
    IsEnvelopeOn (fun t z α ↦ f1 t α - z) (envelopeParamCurve k)
      (fun α ↦ envelopeLower (envelopeParamCurve k α)) (Set.Ioi (-1 / 2 : ℝ)) := by
  have hE : ContDiff ℝ 1 envelopeLower := by
    rw [show envelopeLower = fun t : ℝ ↦ 3 - 4 * Real.cos (t / 2) from funext envelopeLower_def]
    fun_prop
  refine isEnvelopeOn_f1_branch hk hE fun α hα ↦
    f1_eq_envelopeLower_of_cos_eq_neg_one ?_
  rw [envelopeParamCurve_arg k hα]
  rcases hodd with ⟨m, rfl⟩
  rw [show ((2 * m + 1 : ℤ) : ℝ) * Real.pi = Real.pi + (m : ℝ) * (2 * Real.pi) by push_cast; ring,
    Real.cos_add_int_mul_two_pi, Real.cos_pi]

/-- On `[0, 2π]`, the unique zero of `envelopeLower` is `2 arccos(3 / 4)`. -/
theorem envelopeLower_eq_zero_iff {t : ℝ} (ht : t ∈ Set.Icc 0 (2 * Real.pi)) :
    envelopeLower t = 0 ↔ t = 2 * Real.arccos (3 / 4) := by
  rw [envelopeLower_def]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have harc := Real.arccos_cos (by linarith [ht.1] : 0 ≤ t / 2) (by linarith [ht.2])
    rw [show Real.cos (t / 2) = 3 / 4 by linarith] at harc; linarith
  · rw [h, show 2 * Real.arccos (3 / 4) / 2 = Real.arccos (3 / 4) by ring,
      Real.cos_arccos (by norm_num) (by norm_num)]; norm_num

/-- On `[0, 2π]`, the unique zero of `envelopeUpper` is `2 arccos(-3 / 4)`. -/
theorem envelopeUpper_eq_zero_iff {t : ℝ} (ht : t ∈ Set.Icc 0 (2 * Real.pi)) :
    envelopeUpper t = 0 ↔ t = 2 * Real.arccos (-3 / 4) := by
  rw [envelopeUpper_def]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have harc := Real.arccos_cos (by linarith [ht.1] : 0 ≤ t / 2) (by linarith [ht.2])
    rw [show Real.cos (t / 2) = -3 / 4 by linarith] at harc; linarith
  · rw [h, show 2 * Real.arccos (-3 / 4) / 2 = Real.arccos (-3 / 4) by ring,
      Real.cos_arccos (by norm_num) (by norm_num)]; norm_num

/-- Reflection symmetry between the zeros of the two envelopes on `[0, 2π]`. -/
theorem two_mul_arccos_neg_eq :
    2 * Real.arccos (-3 / 4) = 2 * Real.pi - 2 * Real.arccos (3 / 4) := by
  rw [show (-3 / 4 : ℝ) = -(3 / 4 : ℝ) by ring, Real.arccos_neg]; ring

/-- The third envelope is bounded above by `-1` everywhere and therefore never crosses zero. -/
theorem envelopeThird_neg (t : ℝ) : envelopeThird t ≤ -1 := by
  rw [envelopeThird_def]
  nlinarith [sq_nonneg (Real.cos (t / 2))]

end UnimodularEnvelopes

end Papers.arxiv_2509_01015
