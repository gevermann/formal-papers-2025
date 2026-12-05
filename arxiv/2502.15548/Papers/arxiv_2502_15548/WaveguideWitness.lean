module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victorita Dolean, Antoine Tonnoir,
   Pierre-Henri Tournier, "Modal analysis of a domain decomposition method for Maxwell's
   equations in a waveguide", arXiv:2502.15548 (v3), https://arxiv.org/abs/2502.15548v3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2502_15548.WaveguideModes

import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic
import TauCeti.Analysis.Green.Examples.CurveArea.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Circle
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Rectangular Waveguide Non-Vacuity Witness and Dispersion-Relation Disproof

Concrete rectangular waveguide cross section $S = (0, \pi) \times (0, \pi)$ with exact Neumann
and Dirichlet eigenpairs, PEC boundary-flux vanishing for constant-mode elimination (rectangular
and unit-disk witnesses), axial $H_x$ Neumann derivation without smuggled boundary conditions,
Note 1 disproof (`\beta^2 = k^2 - \lambda^2` vs. `\beta^2 = k^2 - \lambda`), and joint
non-vacuity witness for TE and TM modes (`arXiv:2502.15548v3`, Section 2 and Section 3).

## Main declarations

- **Rectangular cross-section eigenpairs and curl flux**: `rectCrossSection`, `rectNormal`,
  `rectNeumannFn`, `rectDirichletFn`, `isNeumannEigenpair_rect`, `isDirichletEigenpair_rect`,
  `rectCrossSection_curl_integral_eq_zero`, `rectCrossSection_te_constant_mode_zero`,
  `disk_te_constant_mode_zero`, `rectCrossSection_pb_hx_modes`.
- **Note 1 disproof and joint witness**: `erratum_eigenvalue_sq_disproof`,
  `waveguideModes_joint_witness`.

## Source correspondence

Corresponds to `paper_SciComp.tex` (`arXiv:2502.15548v3`),
Section 2 (modal definitions, `\eqref{pb:hx-modes}`, `\eqref{eq:ev}`, constant-mode remark) and
Section 3 (`\ref{prop:BC-TE-TM}`), plus `Papers/arxiv_2502_15548/README.md` (`## Formalization
Notes` Note 1).

## Statement notes

Formalizes Note 1 (`paper_SciComp.tex:238, 267, 297, 385-386`) in
`erratum_eigenvalue_sq_disproof` with a concrete counterexample on $S = (0, \pi)^2$ and sharp
repair $\beta^2 = k^2 - \lambda$.
-/

public section

namespace Papers.arxiv_2502_15548

open Electromagnetism
open scoped Matrix

section RectangularWitnessAndErratum

/-- Rectangular waveguide cross section $S = (0, \pi) \times (0, \pi) \subseteq \mathbb{R}^2$. -/
noncomputable def rectCrossSection : Set (ℝ × ℝ) :=
  Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioo (0 : ℝ) Real.pi

/-- Definitional unfolding of `rectCrossSection`. -/
theorem rectCrossSection_def :
    rectCrossSection = Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioo (0 : ℝ) Real.pi := by rfl

/-- Outward normal field on $\partial ((0, \pi) \times (0, \pi))$. -/
noncomputable def rectNormal (p : ℝ × ℝ) : ℝ × ℝ :=
  if p.1 = 0 then (-1, 0) else if p.1 = Real.pi then (1, 0)
  else if p.2 = 0 then (0, -1) else (0, 1)

/-- Definitional unfolding of `rectNormal`. -/
theorem rectNormal_def (p : ℝ × ℝ) :
    rectNormal p = if p.1 = 0 then (-1, 0) else if p.1 = Real.pi then (1, 0)
      else if p.2 = 0 then (0, -1) else (0, 1) := by rfl

/-- Fundamental TE Neumann eigenfunction $\varphi^{\mathcal N}(y, z) = \cos y \cos z$ on
$(0, \pi) \times (0, \pi)$. -/
noncomputable def rectNeumannFn (p : ℝ × ℝ) : ℂ := ((Real.cos p.1 * Real.cos p.2 : ℝ) : ℂ)

/-- Definitional unfolding of `rectNeumannFn`. -/
theorem rectNeumannFn_def (p : ℝ × ℝ) :
    rectNeumannFn p = ((Real.cos p.1 * Real.cos p.2 : ℝ) : ℂ) := by rfl

/-- Fundamental TM Dirichlet eigenfunction $\varphi^{\mathcal D}(y, z) = \sin y \sin z$ on
$(0, \pi) \times (0, \pi)$. -/
noncomputable def rectDirichletFn (p : ℝ × ℝ) : ℂ := ((Real.sin p.1 * Real.sin p.2 : ℝ) : ℂ)

/-- Definitional unfolding of `rectDirichletFn`. -/
theorem rectDirichletFn_def (p : ℝ × ℝ) :
    rectDirichletFn p = ((Real.sin p.1 * Real.sin p.2 : ℝ) : ℂ) := by rfl

private lemma isOpen_rectCrossSection : IsOpen rectCrossSection := by
  rw [rectCrossSection_def]; exact isOpen_Ioo.prod isOpen_Ioo

private lemma closure_rectCrossSection :
    closure rectCrossSection = Set.Icc (0 : ℝ) Real.pi ×ˢ Set.Icc (0 : ℝ) Real.pi := by
  rw [rectCrossSection_def, closure_prod_eq, closure_Ioo Real.pi_pos.ne]

private lemma frontier_rectCrossSection_cases {p : ℝ × ℝ} (hp : p ∈ frontier rectCrossSection) :
    (p.1 = 0 ∨ p.1 = Real.pi ∨ p.2 = 0 ∨ p.2 = Real.pi) ∧
      0 ≤ p.1 ∧ p.1 ≤ Real.pi ∧ 0 ≤ p.2 ∧ p.2 ≤ Real.pi := by
  rw [frontier, isOpen_rectCrossSection.interior_eq, closure_rectCrossSection,
    rectCrossSection_def] at hp
  rcases hp with ⟨⟨⟨h0y, hyπ⟩, ⟨h0z, hzπ⟩⟩, hnot⟩
  refine ⟨?_, h0y, hyπ, h0z, hzπ⟩
  by_contra hn; push Not at hn
  exact hnot ⟨⟨lt_of_le_of_ne h0y (Ne.symm hn.1), lt_of_le_of_ne hyπ hn.2.1⟩,
    ⟨lt_of_le_of_ne h0z (Ne.symm hn.2.2.1), lt_of_le_of_ne hzπ hn.2.2.2⟩⟩

private lemma frontier_rectCrossSection_fourth {p : ℝ × ℝ} (hp : p ∈ frontier rectCrossSection)
    (h0 : p.1 ≠ 0) (hπ : p.1 ≠ Real.pi) (h20 : p.2 ≠ 0) : p.2 = Real.pi := by
  rcases (frontier_rectCrossSection_cases hp).1 with h | h | h | h <;>
    first | exact absurd h h0 | exact absurd h hπ | exact absurd h h20 | exact h

private lemma hasFDerivAt_sep_real {f g : ℝ → ℝ} {f' g' : ℝ} {p : ℝ × ℝ}
    (hf : HasDerivAt f f' p.1) (hg : HasDerivAt g g' p.2) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ ((f q.1 * g q.2 : ℝ) : ℂ))
      (((f' * g p.2 : ℝ) : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
        ((f p.1 * g' : ℝ) : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) p := by
  refine (Complex.ofRealCLM.hasFDerivAt.comp p
    ((hf.comp_hasFDerivAt p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).mul
      (hg.comp_hasFDerivAt p (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt))).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro v; simp [Complex.ofReal_mul]; ring

private lemma partialY_sep_real {f g : ℝ → ℝ} {f' g' : ℝ} {p : ℝ × ℝ}
    (hf : HasDerivAt f f' p.1) (hg : HasDerivAt g g' p.2) :
    partialY (fun q : ℝ × ℝ ↦ ((f q.1 * g q.2 : ℝ) : ℂ)) p = ((f' * g p.2 : ℝ) : ℂ) := by
  rw [partialY_def, (hasFDerivAt_sep_real hf hg).fderiv]; simp

private lemma partialZ_sep_real {f g : ℝ → ℝ} {f' g' : ℝ} {p : ℝ × ℝ}
    (hf : HasDerivAt f f' p.1) (hg : HasDerivAt g g' p.2) :
    partialZ (fun q : ℝ × ℝ ↦ ((f q.1 * g q.2 : ℝ) : ℂ)) p = ((f p.1 * g' : ℝ) : ℂ) := by
  rw [partialZ_def, (hasFDerivAt_sep_real hf hg).fderiv]; simp

private lemma partialY_rectNeumannFn (p : ℝ × ℝ) :
    partialY rectNeumannFn p = -((Real.sin p.1 * Real.cos p.2 : ℝ) : ℂ) := by
  rw [funext rectNeumannFn_def,
    partialY_sep_real (Real.hasDerivAt_cos p.1) (Real.hasDerivAt_cos p.2)]; simp [neg_mul]

private lemma partialZ_rectNeumannFn (p : ℝ × ℝ) :
    partialZ rectNeumannFn p = -((Real.cos p.1 * Real.sin p.2 : ℝ) : ℂ) := by
  rw [funext rectNeumannFn_def,
    partialZ_sep_real (Real.hasDerivAt_cos p.1) (Real.hasDerivAt_cos p.2)]; simp [mul_neg]

private lemma partialY_rectDirichletFn (p : ℝ × ℝ) :
    partialY rectDirichletFn p = ((Real.cos p.1 * Real.sin p.2 : ℝ) : ℂ) := by
  rw [funext rectDirichletFn_def,
    partialY_sep_real (Real.hasDerivAt_sin p.1) (Real.hasDerivAt_sin p.2)]

private lemma partialZ_rectDirichletFn (p : ℝ × ℝ) :
    partialZ rectDirichletFn p = ((Real.sin p.1 * Real.cos p.2 : ℝ) : ℂ) := by
  rw [funext rectDirichletFn_def,
    partialZ_sep_real (Real.hasDerivAt_sin p.1) (Real.hasDerivAt_sin p.2)]

private lemma rect_boundary_vanish {a b : ℂ} {p : ℝ × ℝ}
    (hp : p ∈ frontier rectCrossSection)
    (ha0 : p.1 = 0 → a = 0) (haπ : p.1 = Real.pi → a = 0)
    (hb0 : p.2 = 0 → b = 0) (hbπ : p.2 = Real.pi → b = 0) :
    (rectNormal p).1 • a + (rectNormal p).2 • b = 0 := by
  rw [rectNormal_def]; split_ifs with h0 hπ h20
  · simp [ha0 h0]
  · simp [haπ hπ]
  · simp [hb0 h20]
  · simp [hbπ (frontier_rectCrossSection_fourth hp h0 hπ h20)]

/-- The pair $(\cos y \cos z, 2)$ is a Neumann Laplacian eigenpair on $(0, \pi) \times (0, \pi)$
with outward normal `rectNormal`. -/
theorem isNeumannEigenpair_rect :
    IsNeumannEigenpair rectCrossSection rectNormal rectNeumannFn 2 := by
  have hCinf : ContDiff ℝ 2 rectNeumannFn := Complex.ofRealCLM.contDiff.comp
    ((Real.contDiff_cos.comp contDiff_fst).mul (Real.contDiff_cos.comp contDiff_snd))
  rw [isNeumannEigenpair_def]
  refine ⟨isOpen_rectCrossSection, hCinf.contDiffOn, hCinf.continuous.continuousOn, fun p _ ↦ ?_,
    (hCinf.continuous_fderiv (by norm_num)).continuousOn,
    ⟨(Real.pi / 4, Real.pi / 4), ⟨⟨by positivity, by linarith [Real.pi_pos]⟩,
      ⟨by positivity, by linarith [Real.pi_pos]⟩⟩,
      by simp [rectNeumannFn_def, Real.cos_pi_div_four]⟩, fun p _ ↦ ?_, fun p hp ↦ ?_⟩
  · rw [funext rectNeumannFn_def]
    exact (hasFDerivAt_sep_real (Real.hasDerivAt_cos p.1)
      (Real.hasDerivAt_cos p.2)).differentiableAt
  · have hy : partialY rectNeumannFn =
        fun q : ℝ × ℝ ↦ (((-Real.sin) q.1 * Real.cos q.2 : ℝ) : ℂ) := by
      ext q; rw [partialY_rectNeumannFn]; simp [neg_mul]
    have hz : partialZ rectNeumannFn =
        fun q : ℝ × ℝ ↦ ((Real.cos q.1 * (-Real.sin) q.2 : ℝ) : ℂ) := by
      ext q; rw [partialZ_rectNeumannFn]; simp [mul_neg]
    rw [laplacian2D_apply, hy, hz,
      partialY_sep_real (Real.hasDerivAt_sin p.1).neg (Real.hasDerivAt_cos p.2),
      partialZ_sep_real (Real.hasDerivAt_cos p.1) (Real.hasDerivAt_sin p.2).neg]
    simp [rectNeumannFn_def]; ring
  · rw [partialY_rectNeumannFn, partialZ_rectNeumannFn]
    exact rect_boundary_vanish hp (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
      (fun h ↦ by simp [h]) (fun h ↦ by simp [h])

/-- The pair $(\sin y \sin z, 2)$ is a Dirichlet Laplacian eigenpair on
$(0, \pi) \times (0, \pi)$. -/
theorem isDirichletEigenpair_rect :
    IsDirichletEigenpair rectCrossSection rectDirichletFn 2 := by
  have hCinf : ContDiff ℝ 2 rectDirichletFn := Complex.ofRealCLM.contDiff.comp
    ((Real.contDiff_sin.comp contDiff_fst).mul (Real.contDiff_sin.comp contDiff_snd))
  rw [isDirichletEigenpair_def]
  refine ⟨isOpen_rectCrossSection, hCinf.contDiffOn, hCinf.continuous.continuousOn,
    ⟨(Real.pi / 4, Real.pi / 4), ⟨⟨by positivity, by linarith [Real.pi_pos]⟩,
      ⟨by positivity, by linarith [Real.pi_pos]⟩⟩,
      by simp [rectDirichletFn_def, Real.sin_pi_div_four]⟩, fun p _ ↦ ?_, fun p hp ↦ ?_⟩
  · rw [laplacian2D_apply, funext partialY_rectDirichletFn, funext partialZ_rectDirichletFn,
      partialY_sep_real (Real.hasDerivAt_cos p.1) (Real.hasDerivAt_sin p.2),
      partialZ_sep_real (Real.hasDerivAt_sin p.1) (Real.hasDerivAt_cos p.2)]
    simp [rectDirichletFn_def, neg_mul, mul_neg]; ring
  · rcases (frontier_rectCrossSection_cases hp).1 with h | h | h | h <;>
      simp [rectDirichletFn_def, h]

private lemma rectDirichletFn_tangentialDeriv_eq_zero :
    ∀ p ∈ frontier rectCrossSection,
      (rectNormal p).2 • partialY rectDirichletFn p -
        (rectNormal p).1 • partialZ rectDirichletFn p = 0 := by
  intro p hp; rw [partialY_rectDirichletFn, partialZ_rectDirichletFn, sub_eq_add_neg,
    ← smul_neg, add_comm]
  exact rect_boundary_vanish hp (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
    (fun h ↦ by simp [h]) (fun h ↦ by simp [h])

/-- Boundary-flux cancellation on $(0, \pi)^2$: for any $C^1$ profile $\widehat{E}$ on
$[0, \pi]^2$ satisfying PEC on $\partial((0,\pi)^2)$,
$\int_S (\partial_y \widehat{E}_z - \partial_z \widehat{E}_y)\,dS = 0$, derived directly from
`curl_integral_eq_zero_rect`. -/
theorem rectCrossSection_curl_integral_eq_zero {Ehat : (ℝ × ℝ) → Vec3C}
    (hdiff : ∀ p ∈ closure rectCrossSection, DifferentiableAt ℝ Ehat p)
    (hcont : ContinuousOn (fderiv ℝ Ehat) (closure rectCrossSection))
    (hpec : ∀ p ∈ frontier rectCrossSection,
      Ehat p 1 * ((rectNormal p).2 : ℂ) - Ehat p 2 * ((rectNormal p).1 : ℂ) = 0) :
    ∫ p in rectCrossSection,
      (partialY (fun q ↦ Ehat q 2) p - partialZ (fun q ↦ Ehat q 1) p) = 0 := by
  have hν_h : ∀ y ∈ Set.Ioo 0 Real.pi,
      (rectNormal (y, 0)).1 = 0 ∧ (rectNormal (y, 0)).2 ≠ 0 ∧
        (rectNormal (y, Real.pi)).1 = 0 ∧ (rectNormal (y, Real.pi)).2 ≠ 0 := fun y hy ↦ by
    simp [rectNormal_def, hy.1.ne', hy.2.ne, Real.pi_pos.ne']
  have hν_v : ∀ z ∈ Set.Ioo 0 Real.pi,
      (rectNormal (0, z)).2 = 0 ∧ (rectNormal (0, z)).1 ≠ 0 ∧
        (rectNormal (Real.pi, z)).2 = 0 ∧ (rectNormal (Real.pi, z)).1 ≠ 0 := fun z _ ↦ by
    simp [rectNormal_def, Real.pi_pos.ne']
  rw [closure_rectCrossSection] at hdiff hcont
  rw [rectCrossSection_def] at hpec ⊢
  exact curl_integral_eq_zero_rect Real.pi_pos Real.pi_pos hdiff hcont hν_h hν_v hpec

private lemma teModeProfileE_rect_eq :
    teModeProfileE (2 : ℂ) 1 2 rectNeumannFn = fun q : ℝ × ℝ ↦
      ![0, (-Complex.I) * ((Real.cos q.1 * Real.sin q.2 : ℝ) : ℂ),
        Complex.I * ((Real.sin q.1 * Real.cos q.2 : ℝ) : ℂ)] := by
  ext q i
  match i with
  | 0 => simp [teModeProfileE_zero]
  | 1 => rw [teModeProfileE_one, partialZ_rectNeumannFn]; simp [mul_neg]
  | 2 => rw [teModeProfileE_two, partialY_rectNeumannFn]; simp [mul_neg]

private lemma contDiff_teModeProfileE_rect :
    ContDiff ℝ 2 (teModeProfileE (2 : ℂ) 1 2 rectNeumannFn) := by
  rw [teModeProfileE_rect_eq]
  refine contDiff_pi.mpr fun j ↦ match j with
    | 0 => contDiff_const
    | 1 => contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        ((Real.contDiff_cos.comp contDiff_fst).mul (Real.contDiff_sin.comp contDiff_snd)))
    | 2 => contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        ((Real.contDiff_sin.comp contDiff_fst).mul (Real.contDiff_cos.comp contDiff_snd)))

/-- Concrete rectangular instantiation of `te_constant_mode_amplitude_eq_zero_rect`: for the TE
mode generated by $\varphi^{\mathcal N}(y,z) = \cos y \cos z$ on $S = (0, \pi)^2$, the
constant-mode amplitude integral vanishes: $\int_{(0,\pi)^2} \widehat{H}_x \, dS = 0$. -/
theorem rectCrossSection_te_constant_mode_zero :
    ∫ p in rectCrossSection, rectNeumannFn p * 1 = 0 := by
  let Ehat := teModeProfileE (2 : ℂ) 1 2 rectNeumannFn
  have hE_eq : Ehat = fun q : ℝ × ℝ ↦
      ![0, (-Complex.I) * ((Real.cos q.1 * Real.sin q.2 : ℝ) : ℂ),
        Complex.I * ((Real.sin q.1 * Real.cos q.2 : ℝ) : ℂ)] :=
    teModeProfileE_rect_eq
  have hC2 : ContDiff ℝ 2 Ehat := contDiff_teModeProfileE_rect
  have hdiff : ∀ p ∈ Set.Icc 0 Real.pi ×ˢ Set.Icc 0 Real.pi, DifferentiableAt ℝ Ehat p :=
    fun p _ ↦ hC2.differentiable (by norm_num) p
  have hcont : ContinuousOn (fderiv ℝ Ehat) (Set.Icc 0 Real.pi ×ˢ Set.Icc 0 Real.pi) :=
    (hC2.continuous_fderiv (by norm_num)).continuousOn
  have heq : ∀ p ∈ Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 Real.pi,
      Complex.I * 2 * 1 * rectNeumannFn p =
        partialY (fun q ↦ Ehat q 2) p - partialZ (fun q ↦ Ehat q 1) p := by
    intro p _
    have h2 : (fun q : ℝ × ℝ ↦ Ehat q 2) =
        fun q ↦ Complex.I * ((Real.sin q.1 * Real.cos q.2 : ℝ) : ℂ) := by
      ext q; rw [hE_eq]; rfl
    have h1 : (fun q : ℝ × ℝ ↦ Ehat q 1) =
        fun q ↦ (-Complex.I) * ((Real.cos q.1 * Real.sin q.2 : ℝ) : ℂ) := by
      ext q; rw [hE_eq]; rfl
    have hdf2 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ ((Real.sin q.1 * Real.cos q.2 : ℝ) : ℂ))
        p := (hasFDerivAt_sep_real (Real.hasDerivAt_sin p.1)
      (Real.hasDerivAt_cos p.2)).differentiableAt
    have hdf1 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ ((Real.cos q.1 * Real.sin q.2 : ℝ) : ℂ))
        p := (hasFDerivAt_sep_real (Real.hasDerivAt_cos p.1)
      (Real.hasDerivAt_sin p.2)).differentiableAt
    rw [h2, h1, partialY_const_mul Complex.I hdf2, partialZ_const_mul (-Complex.I) hdf1,
      partialY_sep_real (Real.hasDerivAt_sin p.1) (Real.hasDerivAt_cos p.2),
      partialZ_sep_real (Real.hasDerivAt_cos p.1) (Real.hasDerivAt_sin p.2), rectNeumannFn_def]
    ring
  have hν_h : ∀ y ∈ Set.Ioo 0 Real.pi,
      (rectNormal (y, 0)).1 = 0 ∧ (rectNormal (y, 0)).2 ≠ 0 ∧
        (rectNormal (y, Real.pi)).1 = 0 ∧ (rectNormal (y, Real.pi)).2 ≠ 0 := fun y hy ↦ by
    simp [rectNormal_def, hy.1.ne', hy.2.ne, Real.pi_pos.ne']
  have hν_v : ∀ z ∈ Set.Ioo 0 Real.pi,
      (rectNormal (0, z)).2 = 0 ∧ (rectNormal (0, z)).1 ≠ 0 ∧
        (rectNormal (Real.pi, z)).2 = 0 ∧ (rectNormal (Real.pi, z)).1 ≠ 0 := fun z _ ↦ by
    simp [rectNormal_def, Real.pi_pos.ne']
  have hpec : ∀ p ∈ frontier (Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 Real.pi),
      Ehat p 1 * ((rectNormal p).2 : ℂ) - Ehat p 2 * ((rectNormal p).1 : ℂ) = 0 := by
    intro p hp
    have hpb := teMode_pec_boundary isNeumannEigenpair_rect (β := 0) (ω := 2) (μ₀ := 1)
      (mkVec3R 0 p.1 p.2) (by simpa [rectCrossSection_def] using hp)
    have h0 := congr_fun hpb 0
    simpa [Ehat, waveguideModeField_apply, cross_apply] using h0
  rw [rectCrossSection_def]
  exact te_constant_mode_amplitude_eq_zero_rect Real.pi_pos Real.pi_pos
    (by norm_num : (2 : ℂ) * 1 ≠ 0) hdiff hcont heq hν_h hν_v hpec

/-- Concrete unit-disk witness for `te_constant_mode_amplitude_eq_zero` via
`TauCeti.Green.green_ac_winding_sum` and `TauCeti.Green.Examples.windingWeight_circleMap`:
on $S = \{y^2 + z^2 < 1\}$, the nontrivial $C^1$ field
$\widehat{E}(y,z) = (0, y - (y^2+z^2-1)z, z + (y^2+z^2-1)y)$ satisfies PEC on $\partial S$ and has
$\widehat{H}_x(0,0) \ne 0$, yet $\int_S \widehat{H}_x \, dS = 0$. -/
theorem disk_te_constant_mode_zero :
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1}
    let Hx : (ℝ × ℝ) → ℂ := fun p ↦ ((4 * (p.1 ^ 2 + p.2 ^ 2) - 2 : ℝ) : ℂ) / Complex.I
    let Ehat : (ℝ × ℝ) → Vec3C := fun p ↦
      ![0, ((p.1 - (p.1 ^ 2 + p.2 ^ 2 - 1) * p.2 : ℝ) : ℂ),
        ((p.2 + (p.1 ^ 2 + p.2 ^ 2 - 1) * p.1 : ℝ) : ℂ)]
    Hx (0, 0) ≠ 0 ∧
      (∀ p ∈ frontier S, Ehat p 1 * (p.2 : ℂ) - Ehat p 2 * (p.1 : ℂ) = 0) ∧
      ∫ p in S, Hx p * 1 = 0 := by
  intro S Hx Ehat
  let eCLM := Complex.equivRealProdCLM
  have hr2C : Continuous (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) :=
    (continuous_fst.pow 2).add (continuous_snd.pow 2)
  have hS_open : IsOpen S := isOpen_Iio.preimage hr2C
  have hfr_eq : ∀ p ∈ frontier S, p.1 ^ 2 + p.2 ^ 2 = 1 := by
    intro p hp
    rw [frontier, hS_open.interior_eq] at hp
    have hge : 1 ≤ p.1 ^ 2 + p.2 ^ 2 := not_lt.mp hp.2
    have hle : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := by
      by_contra hlt; push Not at hlt
      obtain ⟨q, hqU, hqS⟩ := mem_closure_iff.mp hp.1 {q : ℝ × ℝ | 1 < q.1 ^ 2 + q.2 ^ 2}
        (isOpen_Ioi.preimage hr2C) hlt
      change 1 < q.1 ^ 2 + q.2 ^ 2 at hqU
      change q.1 ^ 2 + q.2 ^ 2 < 1 at hqS
      linarith
    linarith
  have hpec : ∀ p ∈ frontier S, Ehat p 1 * (p.2 : ℂ) - Ehat p 2 * (p.1 : ℂ) = 0 := by
    intro p hp
    have hp1 := hfr_eq p hp
    simp only [Ehat, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [hp1]; push_cast; ring
  have hHx0 : Hx (0, 0) ≠ 0 := by
    intro h0
    have h1 := congr_arg (· * Complex.I) h0
    simp [Hx] at h1
  refine ⟨hHx0, hpec, ?_⟩
  have hpre_ball : eCLM ⁻¹' S = Metric.ball (0 : ℂ) 1 := by
    ext z
    simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right, eCLM,
      Complex.equivRealProdCLM_apply]
    have hns : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg z), Complex.normSq_apply]; ring
    constructor <;> intro hz
    · rw [← Real.sqrt_sq (norm_nonneg z), hns, Real.sqrt_lt' (by norm_num)]; simpa using hz
    · have := pow_lt_pow_left₀ hz (norm_nonneg z) (by norm_num : 2 ≠ 0)
      rw [hns] at this; simpa using this
  have hcm_norm : ∀ t : ℝ, ‖circleMap 0 1 t‖ = 1 := fun t ↦ by
    simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.norm_exp,
      Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
      Complex.I_im, zero_mul, sub_self, Real.exp_zero]
  have hcm_sq : ∀ t : ℝ, (circleMap 0 1 t).re ^ 2 + (circleMap 0 1 t).im ^ 2 = 1 := fun t ↦ by
    have hns : ‖circleMap 0 1 t‖ ^ 2 =
        (circleMap 0 1 t).re ^ 2 + (circleMap 0 1 t).im ^ 2 := by
      rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _), Complex.normSq_apply]; ring
    rw [← hns, hcm_norm t, one_pow]
  have hbnd_pt : ∀ (_ : Unit) (_ : () ∈ ({()} : Finset Unit))
      (t : ℝ) (_ : t ∈ Set.uIcc 0 (2 * Real.pi)),
      eCLM (circleMap 0 1 t) ∈ frontier S := by
    intro _ _ t _
    rw [frontier, hS_open.interior_eq]
    refine ⟨mem_closure_iff.mpr fun V hV hpV ↦ ?_, ?_⟩
    · let p := eCLM (circleMap 0 1 t)
      have hcont_ray : ContinuousAt (fun r : ℝ ↦ (r * p.1, r * p.2)) 1 :=
        ((continuous_id.mul continuous_const).prodMk
          (continuous_id.mul continuous_const)).continuousAt
      obtain ⟨δ, hδ, hV_ray⟩ := Metric.mem_nhds_iff.mp (hcont_ray.preimage_mem_nhds
        (by simpa [p] using hV.mem_nhds hpV))
      let r : ℝ := 1 - min (1 / 2) (δ / 2)
      have hr_dist : dist r 1 < δ := by
        rw [Real.dist_eq, show r - 1 = -min (1 / 2) (δ / 2) by ring, abs_neg,
          abs_of_nonneg (le_min (by norm_num) (by positivity))]
        exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
      have hr_pos : 0 < r := by
        dsimp [r]; linarith [min_le_left (1 / 2 : ℝ) (δ / 2)]
      have hr_lt : r < 1 := by
        dsimp [r]; linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hδ)]
      refine ⟨(r * p.1, r * p.2), hV_ray hr_dist, ?_⟩
      change (r * p.1) ^ 2 + (r * p.2) ^ 2 < 1
      have hp_sq : p.1 ^ 2 + p.2 ^ 2 = 1 := hcm_sq t
      rw [show (r * p.1) ^ 2 + (r * p.2) ^ 2 = r ^ 2 * (p.1 ^ 2 + p.2 ^ 2) by ring, hp_sq,
        mul_one]
      nlinarith
    · simp only [S, Set.mem_ofPred_eq, eCLM, Complex.equivRealProdCLM_apply, hcm_sq t]
      exact lt_irrefl 1
  have hν_perp : ∀ (_ : Unit) (_ : () ∈ ({()} : Finset Unit)),
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.uIoc 0 (2 * Real.pi))),
        (eCLM (circleMap 0 1 t)).1 * (deriv (circleMap 0 1) t).re +
          (eCLM (circleMap 0 1 t)).2 * (deriv (circleMap 0 1) t).im = 0 := by
    intro _ _
    refine Filter.Eventually.of_forall fun t ↦ ?_
    have hcm_fun : circleMap 0 1 = fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I) := by
      ext s; simp [circleMap]
    have hd_s : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id' t)).mul_const
        Complex.I
    have hd_cm : HasDerivAt (circleMap 0 1) (circleMap 0 1 t * Complex.I) t := by
      rw [hcm_fun]; exact hd_s.cexp
    rw [hd_cm.deriv]
    simp [eCLM]; ring
  have hE_C1 : ContDiff ℝ 1 Ehat := by
    have h1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.1 - (p.1 ^ 2 + p.2 ^ 2 - 1) * p.2) :=
      contDiff_fst.sub
        ((((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).sub contDiff_const).mul contDiff_snd)
    have h2 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.2 + (p.1 ^ 2 + p.2 ^ 2 - 1) * p.1) :=
      contDiff_snd.add
        ((((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).sub contDiff_const).mul contDiff_fst)
    refine contDiff_pi.mpr fun j ↦ match j with
      | 0 => contDiff_const
      | 1 => Complex.ofRealCLM.contDiff.comp h1
      | 2 => Complex.ofRealCLM.contDiff.comp h2
  have heq : ∀ p ∈ S,
      Complex.I * 1 * 1 * Hx p =
        partialY (fun q ↦ Ehat q 2) p - partialZ (fun q ↦ Ehat q 1) p := by
    intro p _
    let proj1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) 1
    let proj2 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) 2
    have hE_diff : DifferentiableAt ℝ Ehat p := (hE_C1.differentiable (by norm_num)) p
    have hE2_diff : DifferentiableAt ℝ (fun q ↦ Ehat q 2) p :=
      (proj2.hasFDerivAt.comp p hE_diff.hasFDerivAt).differentiableAt
    have hE1_diff : DifferentiableAt ℝ (fun q ↦ Ehat q 1) p :=
      (proj1.hasFDerivAt.comp p hE_diff.hasFDerivAt).differentiableAt
    have hdY_comp : HasDerivAt (fun t : ℝ ↦ Ehat (t, p.2) 2)
        (partialY (fun q ↦ Ehat q 2) p) p.1 := by
      rw [partialY_def]
      refine (hE2_diff.hasFDerivAt.comp p.1
        ((hasDerivAt_id' p.1).hasFDerivAt.prodMk
          (hasDerivAt_const p.1 p.2).hasFDerivAt)).hasDerivAt.congr_deriv ?_
      simp
    have hdZ_comp : HasDerivAt (fun t : ℝ ↦ Ehat (p.1, t) 1)
        (partialZ (fun q ↦ Ehat q 1) p) p.2 := by
      rw [partialZ_def]
      refine (hE1_diff.hasFDerivAt.comp p.2
        ((hasDerivAt_const p.2 p.1).hasFDerivAt.prodMk
          (hasDerivAt_id' p.2).hasFDerivAt)).hasDerivAt.congr_deriv ?_
      simp
    have hdY_val : HasDerivAt (fun t : ℝ ↦ Ehat (t, p.2) 2)
        (((3 * p.1 ^ 2 + p.2 ^ 2 - 1 : ℝ) : ℂ)) p.1 := by
      have hpoly : HasDerivAt (fun t : ℝ ↦ p.2 + (t ^ 2 + p.2 ^ 2 - 1) * t)
          (3 * p.1 ^ 2 + p.2 ^ 2 - 1) p.1 := by
        have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 + p.2 ^ 2 - 1) (2 * p.1) p.1 := by
          simpa using ((hasDerivAt_pow 2 p.1).add_const (p.2 ^ 2)).sub_const 1
        exact ((hsq.mul (hasDerivAt_id' p.1)).const_add p.2).congr_deriv (by ring)
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p.1 hpoly).congr_deriv (by simp)
    have hdZ_val : HasDerivAt (fun t : ℝ ↦ Ehat (p.1, t) 1)
        (((1 - p.1 ^ 2 - 3 * p.2 ^ 2 : ℝ) : ℂ)) p.2 := by
      have hpoly : HasDerivAt (fun t : ℝ ↦ p.1 - (p.1 ^ 2 + t ^ 2 - 1) * t)
          (1 - p.1 ^ 2 - 3 * p.2 ^ 2) p.2 := by
        have hsq : HasDerivAt (fun t : ℝ ↦ p.1 ^ 2 + t ^ 2 - 1) (2 * p.2) p.2 := by
          simpa using ((hasDerivAt_pow 2 p.2).const_add (p.1 ^ 2)).sub_const 1
        exact ((hsq.mul (hasDerivAt_id' p.2)).const_sub p.1).congr_deriv (by ring)
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p.2 hpoly).congr_deriv (by simp)
    rw [hdY_comp.unique hdY_val, hdZ_comp.unique hdZ_val]
    simp only [Hx, mul_one, mul_div_cancel₀ _ Complex.I_ne_zero]
    push_cast; ring
  exact te_constant_mode_amplitude_eq_zero (ι := Unit) (s := ({()} : Finset Unit))
    hS_open.measurableSet (γ := fun _ ↦ circleMap 0 1) (a := fun _ ↦ 0)
    (b := fun _ ↦ 2 * Real.pi) (w := fun _ ↦ 1) (U := Metric.ball (0 : ℂ) 2)
    (ν := fun p ↦ p) (ω := 1) (μ₀ := 1) (by norm_num : (1 : ℂ) * 1 ≠ 0)
    (fun _ _ ↦ by positivity)
    (fun _ _ ↦ TauCeti.absolutelyContinuousOnInterval_circleMap 0 1 0 (2 * Real.pi))
    (fun _ _ ↦ by simp [circleMap, Complex.exp_two_pi_mul_I])
    Metric.isOpen_ball
    (by
      rintro _ _ _ ⟨t, _, rfl⟩
      simp only [Metric.mem_ball, dist_zero_right, hcm_norm t]; norm_num)
    (fun z hz ↦ by
      simp only [Metric.mem_ball, dist_zero_right, not_lt] at hz
      simp only [Finset.sum_singleton, Int.cast_one, one_mul]
      exact TauCeti.Contour.windingNumber_circleMap_eq_zero_of_lt_dist (by norm_num)
        (by simpa [dist_zero_right] using lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) hz))
    (fun z hz ↦ by
      rw [hpre_ball, Metric.mem_ball, dist_zero_right] at hz
      simp only [Metric.mem_ball, dist_zero_right]; linarith)
    (Filter.Eventually.of_forall fun z ↦ by
      simp only [Finset.sum_singleton, Int.cast_one, one_mul]
      rw [hpre_ball]
      exact @TauCeti.Green.Examples.windingWeight_circleMap 1 (by norm_num) z)
    hE_C1.contDiffOn
    heq
    hbnd_pt
    (fun p hp ↦ by
      have hp1 := hfr_eq p hp
      by_contra h0; push Not at h0
      rw [h0.1, h0.2] at hp1; norm_num at hp1)
    hν_perp
    hpec

/-- Concrete instantiation of `pb_hx_modes_of_maxwell` on $S = (0, \pi)^2$ for the TE mode
$(\widehat{E}^{\rm TE}, \widehat{H}^{\rm TE})$ generated by $\varphi^{\mathcal N}(y,z) =
\cos y \cos z$, proving $-\Delta \widehat{H}_x - (k^2 - \beta^2) \widehat{H}_x = 0$ on $S$ and
$\partial_{\mathbf{n}} \widehat{H}_x = 0$ on $\partial S$ cleanly from $C^1$ regularity on
$\overline{S}$ and PEC without smuggled boundary conditions. -/
theorem rectCrossSection_pb_hx_modes :
    let S := rectCrossSection
    let β : ℂ := (Real.sqrt 2 : ℂ)
    let Hhat := teModeProfileH β 2 rectNeumannFn
    (∀ p ∈ S, -laplacian2D (fun q ↦ Hhat q 0) p - ((2 : ℂ) ^ 2 - β ^ 2) * Hhat p 0 = 0) ∧
      (∀ p ∈ frontier S,
        (rectNormal p).1 • partialY (fun q ↦ Hhat q 0) p +
          (rectNormal p).2 • partialZ (fun q ↦ Hhat q 0) p = 0) := by
  intro S β Hhat
  let Ehat := teModeProfileE (2 : ℂ) 1 2 rectNeumannFn
  have hE_C2 : ContDiff ℝ 2 Ehat := contDiff_teModeProfileE_rect
  have hH_eq : Hhat = fun q : ℝ × ℝ ↦
      ![((Real.cos q.1 * Real.cos q.2 : ℝ) : ℂ),
        (Complex.I * β / 2) * (-((Real.sin q.1 * Real.cos q.2 : ℝ) : ℂ)),
        (Complex.I * β / 2) * (-((Real.cos q.1 * Real.sin q.2 : ℝ) : ℂ))] := by
    ext q i
    dsimp [Hhat]
    match i with
    | 0 => simp [teModeProfileH_zero, rectNeumannFn_def]
    | 1 => rw [teModeProfileH_one, partialY_rectNeumannFn]; simp
    | 2 => rw [teModeProfileH_two, partialZ_rectNeumannFn]; simp
  have hH_C2 : ContDiff ℝ 2 Hhat := by
    rw [hH_eq]
    refine contDiff_pi.mpr fun j ↦ match j with
      | 0 => Complex.ofRealCLM.contDiff.comp
          ((Real.contDiff_cos.comp contDiff_fst).mul (Real.contDiff_cos.comp contDiff_snd))
      | 1 => contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
          ((Real.contDiff_sin.comp contDiff_fst).mul (Real.contDiff_cos.comp contDiff_snd))).neg
      | 2 => contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
          ((Real.contDiff_cos.comp contDiff_fst).mul (Real.contDiff_sin.comp contDiff_snd))).neg
  have hβ : β ^ 2 = (2 : ℂ) ^ 2 - 2 := by
    dsimp [β]; rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hMax : SatisfiesComplexMaxwellEquations (waveguideDomain S) (fun _ ↦ (1 : ℂ) • 1)
      (fun _ ↦ (1 : ℂ) • 1) 0 (2 : ℝ) (waveguideModeField β Ehat) (waveguideModeField β Hhat) := by
    simpa [Ehat, Hhat] using teMode_satisfiesMaxwell isNeumannEigenpair_rect (by norm_num) (m := 1)
      (by norm_num) hβ (by norm_num : (2 : ℂ) ^ 2 = 1 * 1 * (2 : ℂ) ^ 2)
  have hν : ∀ p ∈ frontier S, (rectNormal p).1 ≠ 0 ∨ (rectNormal p).2 ≠ 0 := by
    intro p _
    rw [rectNormal_def]
    split_ifs <;> simp
  have htan : ∀ p ∈ frontier S,
      (rectNormal p).2 • partialY (fun q ↦ Ehat q 0) p -
        (rectNormal p).1 • partialZ (fun q ↦ Ehat q 0) p = 0 := by
    intro p _
    rw [show (fun q ↦ Ehat q 0) = fun _ ↦ (0 : ℂ) by ext q; simp [Ehat, teModeProfileE_zero],
      partialY_const, partialZ_const, smul_zero, smul_zero, sub_self]
  exact pb_hx_modes_of_maxwell isOpen_rectCrossSection (ε₀ := 1) (μ₀ := 1) (k := 2) (ω := 2)
    hE_C2.contDiffOn hH_C2.contDiffOn
    (fun p _ ↦ hE_C2.differentiable (by norm_num) p)
    (hE_C2.continuous_fderiv (by norm_num)).continuousOn
    (fun p _ ↦ hH_C2.differentiable (by norm_num) p)
    (hH_C2.continuous_fderiv (by norm_num)).continuousOn
    (by norm_num) (by norm_num) hMax hν (teMode_pec_boundary isNeumannEigenpair_rect) htan

private lemma sqrt_two_sq_C : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = (2 : ℂ) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

private lemma mem_rectWaveguide_quarter :
    mkVec3R 0 (Real.pi / 4) (Real.pi / 4) ∈ waveguideDomain rectCrossSection := by
  simp only [mem_waveguideDomain_iff, rectCrossSection_def, mkVec3R_one, mkVec3R_two,
    Set.mem_prod, Set.mem_Ioo]
  exact ⟨⟨by positivity, by linarith [Real.pi_pos]⟩, ⟨by positivity, by linarith [Real.pi_pos]⟩⟩

/-- **Note 1 disproof** (`paper_SciComp.tex:238, 267, 297, 385-386`, `arXiv:2502.15548v3`):
On $S = (0, \pi)^2$ with Neumann eigenpair $(\cos y \cos z, 2)$, $\omega = 2$,
$\varepsilon_0 = \mu_0 = 1$, $k = 2$, the literal formula $\beta^2 = k^2 - \lambda^2$ gives
$\beta = 0$ and fails both second-order and first-order Maxwell equations on the nonzero mode
field, whereas the sharp repair $\beta^2 = k^2 - \lambda$ ($\beta = \sqrt{2}$) solves
Maxwell's equations on $\mathbb{R} \times S$. -/
theorem erratum_eigenvalue_sq_disproof :
    let S := rectCrossSection
    let φ := rectNeumannFn
    let lam : ℂ := 2
    let ω : ℝ := 2
    let ε₀ : ℂ := 1
    let μ₀ : ℂ := 1
    let k : ℂ := 2
    let β_lit : ℂ := 0
    let β_rep : ℂ := (Real.sqrt 2 : ℂ)
    let E_lit := waveguideModeField β_lit (teModeProfileE (ω : ℂ) μ₀ lam φ)
    let E_rep := waveguideModeField β_rep (teModeProfileE (ω : ℂ) μ₀ lam φ)
    let H_rep := waveguideModeField β_rep (teModeProfileH β_rep lam φ)
    IsNeumannEigenpair S rectNormal φ lam ∧
      k ^ 2 = ε₀ * μ₀ * (ω : ℂ) ^ 2 ∧
      β_lit ^ 2 = k ^ 2 - lam ^ 2 ∧
      E_lit ≠ 0 ∧
      (∀ x, (x 1, x 2) ∈ frontier S →
        E_lit x ⨯₃ realToComplexVec (mkVec3R 0 (rectNormal (x 1, x 2)).1
          (rectNormal (x 1, x 2)).2) = 0) ∧
      (¬ ∀ x ∈ waveguideDomain S, maxwellSecondOrderOp k E_lit x = 0) ∧
      (¬ ∃ H, DifferentiableOn ℝ H (waveguideDomain S) ∧
          SatisfiesComplexMaxwellEquations (waveguideDomain S) (fun _ ↦ ε₀ • 1)
            (fun _ ↦ μ₀ • 1) 0 ω E_lit H) ∧
      (β_rep ^ 2 = k ^ 2 - lam ∧
        SatisfiesComplexMaxwellEquations (waveguideDomain S) (fun _ ↦ ε₀ • 1)
          (fun _ ↦ μ₀ • 1) 0 ω E_rep H_rep) := by
  let x₀ := mkVec3R 0 (Real.pi / 4) (Real.pi / 4)
  have hE_nz : waveguideModeField 0 (teModeProfileE (2 : ℂ) 1 2 rectNeumannFn) x₀ 1 ≠ 0 := by
    rw [waveguideModeField_apply, Pi.smul_apply, smul_eq_mul, teModeProfileE_one,
      partialZ_rectNeumannFn]; simp [x₀]
  have hnot2nd : ¬ ∀ x ∈ waveguideDomain rectCrossSection,
      maxwellSecondOrderOp (2 : ℂ)
        (waveguideModeField 0 (teModeProfileE (2 : ℂ) 1 2 rectNeumannFn)) x = 0 := by
    intro h2nd
    have hE_at := teMode_secondOrderMaxwell isNeumannEigenpair_rect (by norm_num) (m := 1)
      (by norm_num) (β := 0) (k := (Real.sqrt 2 : ℂ)) (ε₀ := (1 / 2 : ℂ)) (μ₀ := 1) (ω := 2)
      (by rw [sqrt_two_sq_C]; norm_num) (by rw [sqrt_two_sq_C]; norm_num) x₀
      mem_rectWaveguide_quarter
    have hdiff := congr_fun (sub_eq_zero.mpr
      ((h2nd x₀ mem_rectWaveguide_quarter).trans hE_at.symm)) 1
    simp only [maxwellSecondOrderOp_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, one_mul] at hdiff
    have hcoeff : ((2 : ℂ) ^ 2 - (Real.sqrt 2 : ℂ) ^ 2) *
        waveguideModeField 0 (teModeProfileE (2 : ℂ) 1 2 rectNeumannFn) x₀ 1 = 0 := by
      linear_combination -hdiff
    rw [sqrt_two_sq_C] at hcoeff; exact hE_nz ((mul_eq_zero.mp hcoeff).resolve_left (by norm_num))
  refine ⟨isNeumannEigenpair_rect, by norm_num, by norm_num,
    fun h0 ↦ hE_nz (congr_fun (congr_fun h0 x₀) 1),
    teMode_pec_boundary isNeumannEigenpair_rect, hnot2nd, ?_, ?_⟩
  · rintro ⟨H, hH, hMax⟩
    exact hnot2nd (secondOrderMaxwell_of_firstOrderMaxwell
      (isOpen_waveguideDomain isOpen_rectCrossSection) hMax hH (by norm_num))
  · refine ⟨by rw [sqrt_two_sq_C]; norm_num, ?_⟩
    simpa using teMode_satisfiesMaxwell isNeumannEigenpair_rect (by norm_num) (m := 1)
      (by norm_num) (β := (Real.sqrt 2 : ℂ)) (k := 2) (ε₀ := 1) (μ₀ := 1) (ω := 2)
      (by rw [sqrt_two_sq_C]; norm_num) (by norm_num)

/-- Joint non-vacuity witness on $S = (0, \pi) \times (0, \pi)$: exhibits nontrivial TE and TM
modes jointly solving first-order Maxwell, second-order Maxwell, divergence-free condition, full
PEC boundary conditions, and axial interface diagonalization. -/
theorem waveguideModes_joint_witness :
    let S := rectCrossSection
    let ω : ℝ := 2
    let k : ℂ := 2
    let β : ℂ := (Real.sqrt 2 : ℂ)
    let E_te := waveguideModeField β (teModeProfileE (ω : ℂ) 1 2 rectNeumannFn)
    let H_te := waveguideModeField β (teModeProfileH β 2 rectNeumannFn)
    let E_tm := waveguideModeField β (tmModeProfileE 1 β 2 rectDirichletFn)
    let H_tm := waveguideModeField β (tmModeProfileH 1 (ω : ℂ) 1 2 rectDirichletFn)
    (waveguideDomain S).Nonempty ∧ E_te ≠ 0 ∧ H_te ≠ 0 ∧ E_tm ≠ 0 ∧ H_tm ≠ 0 ∧
      SatisfiesComplexMaxwellEquations (waveguideDomain S) (fun _ ↦ 1) (fun _ ↦ 1) 0 ω E_te H_te ∧
      (∀ x ∈ waveguideDomain S, maxwellSecondOrderOp k E_te x = 0 ∧ div3DC E_te x = 0) ∧
      (∀ x, (x 1, x 2) ∈ frontier S →
        E_te x ⨯₃ realToComplexVec (mkVec3R 0 (rectNormal (x 1, x 2)).1
          (rectNormal (x 1, x 2)).2) = 0) ∧
      (∀ x ∈ waveguideDomain S,
        (curl3DC E_te x ⨯₃ realToComplexVec eXNormal) ⨯₃ realToComplexVec eXNormal =
          (Complex.I * β) • (E_te x ⨯₃ realToComplexVec eXNormal)) ∧
      SatisfiesComplexMaxwellEquations (waveguideDomain S) (fun _ ↦ 1) (fun _ ↦ 1) 0 ω E_tm H_tm ∧
      (∀ x ∈ waveguideDomain S, maxwellSecondOrderOp k E_tm x = 0 ∧ div3DC E_tm x = 0) ∧
      (∀ x, (x 1, x 2) ∈ frontier S →
        E_tm x ⨯₃ realToComplexVec (mkVec3R 0 (rectNormal (x 1, x 2)).1
          (rectNormal (x 1, x 2)).2) = 0) ∧
      (∀ x ∈ waveguideDomain S,
        (curl3DC E_tm x ⨯₃ realToComplexVec eXNormal) ⨯₃ realToComplexVec eXNormal =
          (Complex.I * (k ^ 2 / β)) • (E_tm x ⨯₃ realToComplexVec eXNormal)) := by
  have hβ_nz : (Real.sqrt 2 : ℂ) ≠ 0 := by
    rw [ne_eq, Complex.ofReal_eq_zero]; exact (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hβ : (Real.sqrt 2 : ℂ) ^ 2 = (2 : ℂ) ^ 2 - 2 := by rw [sqrt_two_sq_C]; norm_num
  have hk : (2 : ℂ) ^ 2 = 1 * 1 * (2 : ℂ) ^ 2 := by norm_num
  let x₀ := mkVec3R 0 (Real.pi / 4) (Real.pi / 4)
  refine ⟨⟨x₀, mem_rectWaveguide_quarter⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0; have hx := congr_fun (congr_fun h0 x₀) 1
    rw [waveguideModeField_apply, Pi.smul_apply, smul_eq_mul, teModeProfileE_one,
      partialZ_rectNeumannFn] at hx; simp [x₀] at hx
  · intro h0; have hx := congr_fun (congr_fun h0 x₀) 0
    simp [x₀, waveguideModeField_apply, teModeProfileH_zero, rectNeumannFn_def] at hx
  · intro h0; have hx := congr_fun (congr_fun h0 x₀) 0
    simp [x₀, waveguideModeField_apply, tmModeProfileE_zero, rectDirichletFn_def] at hx
  · intro h0; have hx := congr_fun (congr_fun h0 x₀) 1
    rw [waveguideModeField_apply, Pi.smul_apply, smul_eq_mul, tmModeProfileH_one,
      partialZ_rectDirichletFn] at hx; simp [x₀] at hx
  · simpa using teMode_satisfiesMaxwell isNeumannEigenpair_rect (by norm_num) (m := 1)
      (by norm_num) hβ hk
  · intro x hx
    exact ⟨(by
        simpa using teMode_secondOrderMaxwell isNeumannEigenpair_rect
          (by norm_num) (m := 1) (by norm_num) hβ hk x hx),
      (by simpa using teMode_div3DC_eq_zero (m := 1) isNeumannEigenpair_rect x hx)⟩
  · exact teMode_pec_boundary isNeumannEigenpair_rect
  · intro x hx; simpa using prop_BC_TE_TM_te (s := 1) isNeumannEigenpair_rect hx
  · simpa using tmMode_satisfiesMaxwell isDirichletEigenpair_rect (by norm_num) (s := 1)
      (by norm_num) hβ hk
  · intro x hx
    exact ⟨(by
        simpa using tmMode_secondOrderMaxwell isDirichletEigenpair_rect
          (by norm_num) (s := 1) (by norm_num) hβ hk x hx),
      (by
        simpa using tmMode_div3DC_eq_zero (s := 1) isDirichletEigenpair_rect (by norm_num)
          (by norm_num) x hx)⟩
  · simpa using tmMode_pec_boundary (s := 1) isDirichletEigenpair_rect
      rectDirichletFn_tangentialDeriv_eq_zero
  · intro x hx
    simpa using prop_BC_TE_TM_tm (s := 1) isDirichletEigenpair_rect (by norm_num) hβ_nz hβ hx

end RectangularWitnessAndErratum

end Papers.arxiv_2502_15548
