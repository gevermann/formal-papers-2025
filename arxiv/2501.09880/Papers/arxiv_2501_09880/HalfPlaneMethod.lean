module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Svetlik, "A Strengthening of the
   Harnack Inequality", arXiv:2501.09880 (v1), https://arxiv.org/abs/2501.09880. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Papers.arxiv_2501_09880.HyperbolicMetric
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# The Half-Plane Method, Harmonic Schwarz–Pick Estimate, and Marković's Theorem

This module formalizes the half-plane method, the infinitesimal Schwarz–Pick inequality and its
conformal rigidity for positive harmonic functions on the unit disc, Marković's hyperbolic-distance
contraction theorem on both the unit disc and the upper half-plane, and the equivalence between
Marković's inequality and Harnack's inequality from Section 1 of Marek Svetlik, "A Strengthening of
the Harnack Inequality", `arXiv:2501.09880v1`, under standard Lean axioms.

Every positive harmonic function $u : \mathbb{U} \to (0, +\infty)$ on the open unit disc
$\mathbb{U} = \{z \in \mathbb{C} : |z| < 1\}$ lifts uniquely to a holomorphic function
$f : \mathbb{U} \to \mathbb{K}$ into the open right half-plane
$\mathbb{K} = \{z \in \mathbb{C} : \mathrm{Re}\,z > 0\}$ satisfying $\mathrm{Re}\,f = u$ and
$f(0) = u(0)$. Via the Cauchy–Riemann equations $f' = \overline{\nabla u}$ and the formula
$\rho_{\mathbb{K}}(w) = 1 / \mathrm{Re}\,w$, applying the infinitesimal Schwarz–Pick lemma to $f$
yields $\rho_{\mathbb{K}}(u(z)) |\nabla u(z)| \le \rho_{\mathbb{U}}(z)$, i.e.
$|\nabla u(z)| \le 2 u(z) / (1 - |z|^2)$, with equality at some (equivalently every) point of
$\mathbb{U}$ if and only if $u$ is the real part of a conformal isomorphism from $\mathbb{U}$ onto
$\mathbb{K}$. Integrating this gradient bound along length-minimizing $C^1$ curves yields
Marković's theorem $d_{\mathbb{K}}(u(z_1), u(z_2)) \le d_{\mathbb{U}}(z_1, z_2)$ and its conformal
transfer to the upper half-plane $\mathbb{H}$, from which the classical Harnack inequality follows.

## Main declarations

* `Papers.arxiv_2501_09880.gradient_re_eq_fderiv_one`,
  `Papers.arxiv_2501_09880.gradient_im_eq_fderiv_I`,
  `Papers.arxiv_2501_09880.hasGradientAt_of_hasDerivAt_of_eventuallyEq_re`,
  `Papers.arxiv_2501_09880.gradient_eq_conj_deriv_of_re_eq`,
  `Papers.arxiv_2501_09880.deriv_eq_conj_gradient_of_re_eq`,
  `Papers.arxiv_2501_09880.norm_deriv_eq_norm_gradient_of_re_eq`: coordinate identification
  $\nabla u = (u_x, u_y)$ in $\mathbb{C}$ and Cauchy–Riemann gradient relation
  $f' = \overline{\nabla u}$, $|f'| = |\nabla u|$.
* `Papers.arxiv_2501_09880.exists_unique_holomorphic_of_harmonicOnNhd`,
  `Papers.arxiv_2501_09880.exists_unique_holomorphic_rightHalfPlane_of_harmonicOnNhd`,
  `Papers.arxiv_2501_09880.associatedHolomorphic`: existence, uniqueness, and canonical witness
  for the holomorphic lift $f : \mathbb{U} \to \mathbb{K}$ with $\mathrm{Re}\,f = u$ and
  $f(0) = u(0)$.
* `Papers.arxiv_2501_09880.hyperbolicDensity_rightHalfPlane_mul_norm_gradient_le`,
  `Papers.arxiv_2501_09880.norm_gradient_le_two_mul_div_one_sub_norm_sq`,
  `Papers.arxiv_2501_09880.norm_gradient_zero_le_two_mul`,
  `Papers.arxiv_2501_09880.norm_gradient_eq_two_mul_div_of_re_isConformalIso`,
  `Papers.arxiv_2501_09880.isConformalIso_associatedHolomorphic_of_norm_gradient_eq`,
  `Papers.arxiv_2501_09880.exists_isConformalIso_re_eq_of_norm_gradient_eq`: harmonic
  Schwarz–Pick gradient bound and both directions of equality rigidity.
* `Papers.arxiv_2501_09880.markovic_hyperbolicDist_le`,
  `Papers.arxiv_2501_09880.harmonicOnNhd_comp_differentiableOn`,
  `Papers.arxiv_2501_09880.harmonicOnNhd_comp_discAut`,
  `Papers.arxiv_2501_09880.markovic_upperHalfPlaneSet_hyperbolicDist_le`: Marković's hyperbolic
  contraction inequality for positive harmonic functions on $\mathbb{U}$ and $\mathbb{H}$ via
  holomorphic pullback of harmonic functions.
* `Papers.arxiv_2501_09880.hyperbolicDist_rightHalfPlane_le_ball_zero_iff_harnack`,
  `Papers.arxiv_2501_09880.forall_markovic_iff_forall_discAut_harnack`,
  `Papers.arxiv_2501_09880.classical_harnack_of_markovic`: equivalence between Marković's
  inequality and Möbius-invariant Harnack estimates, and deduction of the classical Harnack
  inequality.

## Source correspondence

* `main.tex` lines 78, 81, 181–184: Euclidean gradient coordinates
  $\nabla u = (u_x, u_y)$ (`gradient_re_eq_fderiv_one`, `gradient_im_eq_fderiv_I`), Cauchy–Riemann
  identity $f' = \overline{\nabla u}$ (`hasGradientAt_of_hasDerivAt_of_eventuallyEq_re`,
  `gradient_eq_conj_deriv_of_re_eq`, `deriv_eq_conj_gradient_of_re_eq`,
  `norm_deriv_eq_norm_gradient_of_re_eq`), and origin bound $|\nabla u(0)| \le 2 u(0)$
  (`norm_gradient_zero_le_two_mul`).
* `main.tex` lines 173–190, 292: half-plane method items 1)–4) and uniqueness of the associated
  holomorphic
  lift (`exists_unique_holomorphic_of_harmonicOnNhd`,
  `exists_unique_holomorphic_rightHalfPlane_of_harmonicOnNhd`, `associatedHolomorphic`,
  `associatedHolomorphic_schwarz_pick`, `hyperbolicDensity_rightHalfPlane_associatedHolomorphic`).
* `main.tex` lines 191–206, Proposition 1: harmonic Schwarz–Pick inequality and equality
  characterization (`hyperbolicDensity_rightHalfPlane_mul_norm_gradient_le`,
  `norm_gradient_le_two_mul_div_one_sub_norm_sq`,
  `norm_gradient_eq_two_mul_div_of_re_isConformalIso`,
  `isConformalIso_associatedHolomorphic_of_norm_gradient_eq`,
  `exists_isConformalIso_re_eq_of_norm_gradient_eq`).
* `main.tex` lines 208–225, Theorem 3,
  Remark 1, Remark 2, and equation `\label{HarnackIneqTheoremIneq}`: Marković's theorem on
  $\mathbb{U}$ (`markovic_hyperbolicDist_le`), conformal invariance of harmonicity and upper
  half-plane version (`harmonicOnNhd_comp_differentiableOn`, `harmonicOnNhd_comp_discAut`,
  `markovic_upperHalfPlaneSet_hyperbolicDist_le`), equivalence with Harnack's inequality
  (`hyperbolicDist_rightHalfPlane_le_ball_zero_iff_harnack`,
  `forall_markovic_iff_forall_discAut_harnack`), and classical Harnack inequality
  (`classical_harnack_of_markovic`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_09880

/-! ### Real Gradient Coordinates and the Cauchy–Riemann Gradient Relation -/

/-- For any real-valued function `u : ℂ → ℝ` and point `z : ℂ`, the real part of the Euclidean
gradient `gradient u z` equals the directional derivative `fderiv ℝ u z 1` ($u_x(z)$). -/
theorem gradient_re_eq_fderiv_one (u : ℂ → ℝ) (z : ℂ) :
    (gradient u z).re = fderiv ℝ u z 1 := by
  rw [← inner_gradient_left, Complex.inner]
  simp

/-- For any real-valued function `u : ℂ → ℝ` and point `z : ℂ`, the imaginary part of the Euclidean
gradient `gradient u z` equals the directional derivative `fderiv ℝ u z Complex.I` ($u_y(z)$). -/
theorem gradient_im_eq_fderiv_I (u : ℂ → ℝ) (z : ℂ) :
    (gradient u z).im = fderiv ℝ u z Complex.I := by
  rw [← inner_gradient_left, Complex.inner]
  simp

/-- If `f : ℂ → ℂ` has complex derivative `f'` at `z` and `u : ℂ → ℝ` agrees with `w ↦ (f w).re`
in a neighborhood of `z`, then `u` has Euclidean gradient `conj f'` at `z`. -/
theorem hasGradientAt_of_hasDerivAt_of_eventuallyEq_re {u : ℂ → ℝ} {f : ℂ → ℂ} {f' z : ℂ}
    (hf : HasDerivAt f f' z) (hu : u =ᶠ[nhds z] fun w ↦ (f w).re) :
    HasGradientAt u (starRingEnd ℂ f') z := by
  refine HasGradientAt.congr_of_eventuallyEq ?_ hu
  rw [hasGradientAt_iff_hasFDerivAt]
  have hf_real : HasFDerivAt f
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) f').restrictScalars ℝ) z :=
    hf.hasFDerivAt.restrictScalars ℝ
  have hre : HasFDerivAt (fun w ↦ (f w).re)
      (Complex.reCLM.comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) f').restrictScalars ℝ))
      z :=
    Complex.reCLM.hasFDerivAt.comp z hf_real
  refine hre.congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply, Complex.inner]

/-- Cauchy–Riemann gradient formula: if `f` is complex-differentiable at `z` and `u` agrees locally
with `w ↦ (f w).re` near `z`, then `gradient u z = conj (deriv f z)`. -/
theorem gradient_eq_conj_deriv_of_re_eq {u : ℂ → ℝ} {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hu : u =ᶠ[nhds z] fun w ↦ (f w).re) :
    gradient u z = starRingEnd ℂ (deriv f z) :=
  (hasGradientAt_of_hasDerivAt_of_eventuallyEq_re hf.hasDerivAt hu).gradient

/-- Cauchy–Riemann derivative formula: if `f` is complex-differentiable at `z` and `u` agrees
locally with `w ↦ (f w).re` near `z`, then `deriv f z = conj (gradient u z)`. -/
theorem deriv_eq_conj_gradient_of_re_eq {u : ℂ → ℝ} {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hu : u =ᶠ[nhds z] fun w ↦ (f w).re) :
    deriv f z = starRingEnd ℂ (gradient u z) := by
  rw [gradient_eq_conj_deriv_of_re_eq hf hu, Complex.conj_conj]

/-- Norm form of the Cauchy–Riemann gradient relation: if `f` is complex-differentiable at `z` and
`u` agrees locally with `w ↦ (f w).re` near `z`, then `‖deriv f z‖ = ‖gradient u z‖`. -/
theorem norm_deriv_eq_norm_gradient_of_re_eq {u : ℂ → ℝ} {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hu : u =ᶠ[nhds z] fun w ↦ (f w).re) :
    ‖deriv f z‖ = ‖gradient u z‖ := by
  rw [deriv_eq_conj_gradient_of_re_eq hf hu, Complex.norm_conj]

/-! ### Holomorphic Lift of Harmonic Functions and the Half-Plane Method -/

/-- Two holomorphic functions on the open unit disc having the same real part on the disc and taking
the same value at the origin agree everywhere on the open unit disc. -/
private theorem eqOn_ball_of_differentiableOn_of_re_eq {u : ℂ → ℝ} {g f : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hgre : ∀ z ∈ Metric.ball (0 : ℂ) 1, (g z).re = u z)
    (hfre : ∀ z ∈ Metric.ball (0 : ℂ) 1, (f z).re = u z)
    (h0 : g 0 = f 0) :
    Set.EqOn g f (Metric.ball (0 : ℂ) 1) := by
  have hmem0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by simp
  refine (convex_ball (0 : ℂ) 1).eqOn_of_fderivWithin_eq (𝕜 := ℝ) (x := 0)
    (hg.restrictScalars ℝ) (hf.restrictScalars ℝ) Metric.isOpen_ball.uniqueDiffOn ?_ hmem0 h0
  intro z hz
  have hnhds : Metric.ball (0 : ℂ) 1 ∈ nhds z := Metric.isOpen_ball.mem_nhds hz
  have hg_at : DifferentiableAt ℂ g z := hg.differentiableAt hnhds
  have hf_at : DifferentiableAt ℂ f z := hf.differentiableAt hnhds
  have hgu : u =ᶠ[nhds z] fun w ↦ (g w).re :=
    Filter.eventuallyEq_of_mem hnhds fun w hw ↦ (hgre w hw).symm
  have hfu : u =ᶠ[nhds z] fun w ↦ (f w).re :=
    Filter.eventuallyEq_of_mem hnhds fun w hw ↦ (hfre w hw).symm
  have hderiv : deriv g z = deriv f z := by
    rw [deriv_eq_conj_gradient_of_re_eq hg_at hgu, deriv_eq_conj_gradient_of_re_eq hf_at hfu]
  have hfderiv_c : fderiv ℂ g z = fderiv ℂ f z := by
    ext
    rw [hg_at.hasDerivAt.hasFDerivAt.fderiv, hf_at.hasDerivAt.hasFDerivAt.fderiv]
    simp [hderiv]
  rw [fderivWithin_eq_fderiv (Metric.isOpen_ball.uniqueDiffWithinAt hz)
      (hg_at.restrictScalars ℝ),
    fderivWithin_eq_fderiv (Metric.isOpen_ball.uniqueDiffWithinAt hz)
      (hf_at.restrictScalars ℝ),
    hg_at.fderiv_restrictScalars ℝ, hf_at.fderiv_restrictScalars ℝ, hfderiv_c]

/-- Existence and uniqueness of a holomorphic lift on the open unit disc for any real-valued
harmonic function `u` on `Metric.ball (0 : ℂ) 1`, normalized by `f 0 = u 0`. -/
theorem exists_unique_holomorphic_of_harmonicOnNhd {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1)) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, (f z).re = u z) ∧
      f 0 = (u 0 : ℂ) ∧
      ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) →
        (∀ z ∈ Metric.ball (0 : ℂ) 1, (g z).re = u z) →
        g 0 = (u 0 : ℂ) → Set.EqOn g f (Metric.ball (0 : ℂ) 1) := by
  obtain ⟨F, hF_an, hF_re⟩ := hu.exists_analyticOnNhd_ball_re_eq
  let f : ℂ → ℂ := fun z ↦ F z - Complex.I * ((F 0).im : ℂ)
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) :=
    hF_an.differentiableOn.sub (differentiableOn_const _)
  have hf_re : ∀ z ∈ Metric.ball (0 : ℂ) 1, (f z).re = u z := by
    intro z hz
    have hre : (f z).re = (F z).re := by simp [f]
    exact hre.trans (hF_re hz)
  have hf0 : f 0 = (u 0 : ℂ) := by
    apply Complex.ext
    · simpa using hf_re 0 (by simp)
    · simp [f]
  refine ⟨f, hf_diff, hf_re, hf0, fun g hg hgre hg0 ↦
    eqOn_ball_of_differentiableOn_of_re_eq hg hf_diff hgre hf_re (hg0.trans hf0.symm)⟩

/-- Every positive harmonic function `u` on the open unit disc lifts uniquely (on the open unit
disc) to a holomorphic function `f` mapping the open unit disc into `rightHalfPlane` with
`(f z).re = u z` for all `z ∈ Metric.ball 0 1` and `f 0 = u 0`. -/
theorem exists_unique_holomorphic_rightHalfPlane_of_harmonicOnNhd {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    (hpos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < u z) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧
      Set.MapsTo f (Metric.ball (0 : ℂ) 1) rightHalfPlane ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, (f z).re = u z) ∧
      f 0 = (u 0 : ℂ) ∧
      ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) →
        (∀ z ∈ Metric.ball (0 : ℂ) 1, (g z).re = u z) →
        g 0 = (u 0 : ℂ) → Set.EqOn g f (Metric.ball (0 : ℂ) 1) := by
  obtain ⟨f, hf_diff, hf_re, hf0, huniq⟩ := exists_unique_holomorphic_of_harmonicOnNhd hu
  have hf_maps : Set.MapsTo f (Metric.ball (0 : ℂ) 1) rightHalfPlane := fun z hz ↦ by
    rw [mem_rightHalfPlane_iff, hf_re z hz]
    exact hpos z hz
  exact ⟨f, hf_diff, hf_maps, hf_re, hf0, huniq⟩

/-- The canonical holomorphic function associated with a harmonic function `u : ℂ → ℝ` on the open
unit disc, normalized so that `(associatedHolomorphic u z).re = u z` on `Metric.ball 0 1` and
`associatedHolomorphic u 0 = u 0`, and defaulting to `z ↦ (u z : ℂ)` when `u` is not harmonic on the
open unit disc. -/
noncomputable def associatedHolomorphic (u : ℂ → ℝ) : ℂ → ℂ := by
  classical
  exact if h : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1) then
    (exists_unique_holomorphic_of_harmonicOnNhd h).choose
  else
    fun z ↦ (u z : ℂ)

/-- Unfolding lemma for `associatedHolomorphic`. -/
theorem associatedHolomorphic_def (u : ℂ → ℝ) :
    associatedHolomorphic u = (by
      classical
      exact if h : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1) then
        (exists_unique_holomorphic_of_harmonicOnNhd h).choose
      else
        fun z ↦ (u z : ℂ)) := by rfl

/-- When `u` is harmonic on the open unit disc, `associatedHolomorphic u` is complex-differentiable
on the open unit disc. -/
theorem differentiableOn_associatedHolomorphic {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1)) :
    DifferentiableOn ℂ (associatedHolomorphic u) (Metric.ball (0 : ℂ) 1) := by
  classical
  rw [associatedHolomorphic_def]
  split_ifs
  exact (exists_unique_holomorphic_of_harmonicOnNhd hu).choose_spec.1

/-- On the open unit disc, the real part of `associatedHolomorphic u z` equals `u z`. -/
theorem associatedHolomorphic_re {u : ℂ → ℝ} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (associatedHolomorphic u z).re = u z := by
  classical
  rw [associatedHolomorphic_def]
  split_ifs with h
  · exact (exists_unique_holomorphic_of_harmonicOnNhd h).choose_spec.2.1 z hz
  · simp

/-- At the origin, `associatedHolomorphic u 0` equals `(u 0 : ℂ)`. -/
theorem associatedHolomorphic_zero (u : ℂ → ℝ) :
    associatedHolomorphic u 0 = (u 0 : ℂ) := by
  classical
  rw [associatedHolomorphic_def]
  split_ifs with h
  · exact (exists_unique_holomorphic_of_harmonicOnNhd h).choose_spec.2.2.1
  · rfl

/-- When `u` is strictly positive on the open unit disc, `associatedHolomorphic u` maps the open
unit disc into `rightHalfPlane`. -/
theorem mapsTo_associatedHolomorphic_rightHalfPlane {u : ℂ → ℝ}
    (hpos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < u z) :
    Set.MapsTo (associatedHolomorphic u) (Metric.ball (0 : ℂ) 1) rightHalfPlane := by
  intro z hz
  rw [mem_rightHalfPlane_iff, associatedHolomorphic_re hz]
  exact hpos z hz

/-- Uniqueness of `associatedHolomorphic u`: any holomorphic function `g` on the open unit disc
whose real part equals `u` on the disc and with `g 0 = u 0` agrees with `associatedHolomorphic u` on
`Metric.ball (0 : ℂ) 1`. -/
theorem eqOn_associatedHolomorphic_of_re_eq {u : ℂ → ℝ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) 1, (g z).re = u z)
    (hg0 : g 0 = (u 0 : ℂ)) :
    Set.EqOn g (associatedHolomorphic u) (Metric.ball (0 : ℂ) 1) := by
  have hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    have hnhds : Metric.ball (0 : ℂ) 1 ∈ nhds z := Metric.isOpen_ball.mem_nhds hz
    have hgan : AnalyticAt ℂ g z := (hg.analyticOnNhd Metric.isOpen_ball) z hz
    have hcongr : (fun w ↦ (g w).re) =ᶠ[nhds z] u :=
      Filter.eventuallyEq_of_mem hnhds fun w hw ↦ hre w hw
    exact (InnerProductSpace.harmonicAt_congr_nhds hcongr).mp hgan.harmonicAt_re
  exact eqOn_ball_of_differentiableOn_of_re_eq hg (differentiableOn_associatedHolomorphic hu)
    hre (fun _ hz ↦ associatedHolomorphic_re hz) (hg0.trans (associatedHolomorphic_zero u).symm)

/-- On the open unit disc, the complex derivative of `associatedHolomorphic u` equals the conjugate
of the Euclidean gradient of `u`. -/
theorem deriv_associatedHolomorphic_eq_conj_gradient {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (associatedHolomorphic u) z = starRingEnd ℂ (gradient u z) := by
  have hnhds : Metric.ball (0 : ℂ) 1 ∈ nhds z := Metric.isOpen_ball.mem_nhds hz
  exact deriv_eq_conj_gradient_of_re_eq
    ((differentiableOn_associatedHolomorphic hu).differentiableAt hnhds)
    (Filter.eventuallyEq_of_mem hnhds fun _ hw ↦ (associatedHolomorphic_re hw).symm)

/-- On the open unit disc, `‖deriv (associatedHolomorphic u) z‖` equals `‖gradient u z‖`. -/
theorem norm_deriv_associatedHolomorphic_eq_norm_gradient {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖deriv (associatedHolomorphic u) z‖ = ‖gradient u z‖ := by
  rw [deriv_associatedHolomorphic_eq_conj_gradient hu hz, Complex.norm_conj]

/-- Infinitesimal Schwarz–Pick inequality applied to `associatedHolomorphic u` for a positive
harmonic function `u` on the open unit disc:
$\rho_{\mathbb{K}}(f(z)) |f'(z)| \le \rho_{\mathbb{U}}(z)$. -/
theorem associatedHolomorphic_schwarz_pick {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    (hpos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < u z)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    hyperbolicDensity rightHalfPlane (associatedHolomorphic u z) *
        ‖deriv (associatedHolomorphic u) z‖ ≤
      hyperbolicDensity (Metric.ball (0 : ℂ) 1) z :=
  schwarz_pick_density isSimplyConnectedHyperbolicDomain_ball_zero_one
    isSimplyConnectedHyperbolicDomain_rightHalfPlane
    (differentiableOn_associatedHolomorphic hu)
    (mapsTo_associatedHolomorphic_rightHalfPlane hpos) hz

/-- Since `hyperbolicDensity rightHalfPlane` depends only on the real part, evaluating it at
`associatedHolomorphic u z` agrees with evaluating it at `(u z : ℂ)` for every `z` in the open unit
disc. -/
theorem hyperbolicDensity_rightHalfPlane_associatedHolomorphic {u : ℂ → ℝ}
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    hyperbolicDensity rightHalfPlane (associatedHolomorphic u z) =
      hyperbolicDensity rightHalfPlane (u z : ℂ) := by
  by_cases huz : 0 < u z
  · have hmem₁ : associatedHolomorphic u z ∈ rightHalfPlane := by
      rw [mem_rightHalfPlane_iff, associatedHolomorphic_re hz]; exact huz
    have hmem₂ : (u z : ℂ) ∈ rightHalfPlane := ofReal_mem_rightHalfPlane huz
    rw [hyperbolicDensity_rightHalfPlane hmem₁, hyperbolicDensity_rightHalfPlane hmem₂,
      associatedHolomorphic_re hz, Complex.ofReal_re]
  · have hnot₁ : associatedHolomorphic u z ∉ rightHalfPlane := by
      rw [mem_rightHalfPlane_iff, associatedHolomorphic_re hz]; exact huz
    have hnot₂ : (u z : ℂ) ∉ rightHalfPlane := by
      rw [mem_rightHalfPlane_iff, Complex.ofReal_re]; exact huz
    rw [hyperbolicDensity_of_notMem hnot₁, hyperbolicDensity_of_notMem hnot₂]

/-! ### Schwarz–Pick Inequality and Conformal Rigidity for Positive Harmonic Functions -/

/-- Density form of the Schwarz–Pick inequality for positive harmonic functions on the open unit
disc: $\rho_{\mathbb{K}}(u(z)) |\nabla u(z)| \le \rho_{\mathbb{U}}(z)$ for every $z \in \mathbb{U}$.
-/
theorem hyperbolicDensity_rightHalfPlane_mul_norm_gradient_le {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    (hpos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < u z)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    hyperbolicDensity rightHalfPlane (u z : ℂ) * ‖gradient u z‖ ≤
      hyperbolicDensity (Metric.ball (0 : ℂ) 1) z := by
  rw [← hyperbolicDensity_rightHalfPlane_associatedHolomorphic hz,
    ← norm_deriv_associatedHolomorphic_eq_norm_gradient hu hz]
  exact associatedHolomorphic_schwarz_pick hu hpos hz

/-- Explicit gradient bound for positive harmonic functions on the open unit disc:
$|\nabla u(z)| \le 2 u(z) / (1 - |z|^2)$ for all $z \in \mathbb{U}$. -/
theorem norm_gradient_le_two_mul_div_one_sub_norm_sq {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    (hpos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < u z)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖gradient u z‖ ≤ 2 * u z / (1 - ‖z‖ ^ 2) := by
  have h := hyperbolicDensity_rightHalfPlane_mul_norm_gradient_le hu hpos hz
  have huz : 0 < u z := hpos z hz
  rw [hyperbolicDensity_rightHalfPlane (ofReal_mem_rightHalfPlane huz), Complex.ofReal_re,
    hyperbolicDensity_ball_zero_one hz] at h
  have hmul := mul_le_mul_of_nonneg_left h huz.le
  have hne : u z ≠ 0 := huz.ne'
  have hLHS : u z * (1 / u z * ‖gradient u z‖) = ‖gradient u z‖ := by field_simp
  have hRHS : u z * (2 / (1 - ‖z‖ ^ 2)) = 2 * u z / (1 - ‖z‖ ^ 2) := by ring
  rwa [hLHS, hRHS] at hmul

/-- Origin specialization of the harmonic Schwarz–Pick gradient bound: for any positive harmonic
function `u` on the open unit disc, `‖gradient u 0‖ ≤ 2 * u 0`. -/
theorem norm_gradient_zero_le_two_mul {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    (hpos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < u z) :
    ‖gradient u 0‖ ≤ 2 * u 0 := by
  simpa using norm_gradient_le_two_mul_div_one_sub_norm_sq hu hpos
    (by simp : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1)

/-- Forward equality case of the harmonic Schwarz–Pick bound: if `u` agrees on the open unit disc
with the real part of a conformal isomorphism `f` from `Metric.ball 0 1` onto `rightHalfPlane`, then
`‖gradient u z‖ = 2 * u z / (1 - ‖z‖ ^ 2)` for every `z ∈ Metric.ball 0 1`. -/
theorem norm_gradient_eq_two_mul_div_of_re_isConformalIso {u : ℂ → ℝ} {f : ℂ → ℂ}
    (hf : IsConformalIso f (Metric.ball (0 : ℂ) 1) rightHalfPlane)
    (hu_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, u z = (f z).re)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖gradient u z‖ = 2 * u z / (1 - ‖z‖ ^ 2) := by
  have hnhds : Metric.ball (0 : ℂ) 1 ∈ nhds z := Metric.isOpen_ball.mem_nhds hz
  have hf_at : DifferentiableAt ℂ f z := hf.differentiableOn.differentiableAt hnhds
  have hu_ev : u =ᶠ[nhds z] fun w ↦ (f w).re := Filter.eventuallyEq_of_mem hnhds hu_eq
  have hgrad : ‖deriv f z‖ = ‖gradient u z‖ := norm_deriv_eq_norm_gradient_of_re_eq hf_at hu_ev
  have hiso := hyperbolicDensity_comp_eq_of_isConformalIso
    isSimplyConnectedHyperbolicDomain_ball_zero_one
    isSimplyConnectedHyperbolicDomain_rightHalfPlane hf hz
  have hfz : f z ∈ rightHalfPlane := hf.mapsTo hz
  have huz : 0 < u z := by rw [hu_eq z hz]; exact mem_rightHalfPlane_iff.mp hfz
  rw [hyperbolicDensity_rightHalfPlane hfz, ← hu_eq z hz, hgrad,
    hyperbolicDensity_ball_zero_one hz] at hiso
  have hne : u z ≠ 0 := huz.ne'
  have hmul := congrArg (fun x ↦ u z * x) hiso
  have hLHS : u z * (1 / u z * ‖gradient u z‖) = ‖gradient u z‖ := by field_simp
  have hRHS : u z * (2 / (1 - ‖z‖ ^ 2)) = 2 * u z / (1 - ‖z‖ ^ 2) := by ring
  rwa [hLHS, hRHS] at hmul

private theorem isConformalIso_congr {f g : ℂ → ℂ} {Ω₁ Ω₂ : Set ℂ}
    (hf : IsConformalIso f Ω₁ Ω₂) (heq : Set.EqOn g f Ω₁) :
    IsConformalIso g Ω₁ Ω₂ :=
  isConformalIso_iff.mpr ⟨hf.differentiableOn.congr heq, hf.bijOn.congr heq.symm⟩

private theorem isConformalIso_mul_of_norm_eq_one {C : ℂ} (hC : ‖C‖ = 1) :
    IsConformalIso (fun w : ℂ ↦ w * C) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
  have hC0 : C ≠ 0 := by intro h; rw [h, norm_zero] at hC; exact zero_ne_one hC
  have hmaps : Set.MapsTo (fun w : ℂ ↦ w * C) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
    intro w hw
    rw [mem_ball_zero_iff, norm_mul, hC, mul_one]
    exact mem_ball_zero_iff.mp hw
  have hmaps_inv :
      Set.MapsTo (fun w : ℂ ↦ w * C⁻¹) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
    intro w hw
    rw [mem_ball_zero_iff, norm_mul, norm_inv, hC, inv_one, mul_one]
    exact mem_ball_zero_iff.mp hw
  have hinv : Set.InvOn (fun w : ℂ ↦ w * C⁻¹) (fun w : ℂ ↦ w * C)
      (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    ⟨fun w _ ↦ mul_inv_cancel_right₀ hC0 w, fun w _ ↦ inv_mul_cancel_right₀ hC0 w⟩
  exact isConformalIso_iff.mpr ⟨differentiableOn_id.mul_const C, hinv.bijOn hmaps hmaps_inv⟩

/-- Converse rigidity in the harmonic Schwarz–Pick bound for `associatedHolomorphic u`: if equality
`‖gradient u z₀‖ = 2 * u z₀ / (1 - ‖z₀‖ ^ 2)` holds at a single point `z₀` of the open unit disc for
a positive harmonic function `u`, then `associatedHolomorphic u` is a conformal isomorphism from the
open unit disc onto `rightHalfPlane`. -/
theorem isConformalIso_associatedHolomorphic_of_norm_gradient_eq {u : ℂ → ℝ} {z₀ : ℂ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    (hpos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < u z)
    (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1)
    (heq : ‖gradient u z₀‖ = 2 * u z₀ / (1 - ‖z₀‖ ^ 2)) :
    IsConformalIso (associatedHolomorphic u) (Metric.ball (0 : ℂ) 1) rightHalfPlane := by
  let f : ℂ → ℂ := associatedHolomorphic u
  let F : ℂ → ℂ := cayleyToDisc ∘ f
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) :=
    differentiableOn_associatedHolomorphic hu
  have hf_maps : Set.MapsTo f (Metric.ball (0 : ℂ) 1) rightHalfPlane :=
    mapsTo_associatedHolomorphic_rightHalfPlane hpos
  have hcay : IsConformalIso cayleyToDisc rightHalfPlane (Metric.ball (0 : ℂ) 1) :=
    isConformalIso_cayleyToDisc
  have hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1) :=
    hcay.differentiableOn.comp hf_diff hf_maps
  have hF_maps : Set.MapsTo F (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    hcay.mapsTo.comp hf_maps
  have hz₀_norm : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  have hFz₀ : F z₀ ∈ Metric.ball (0 : ℂ) 1 := hF_maps hz₀
  have hFz₀_norm : ‖F z₀‖ < 1 := mem_ball_zero_iff.mp hFz₀
  have hf_at : HasDerivAt f (deriv f z₀) z₀ :=
    (hf_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz₀)).hasDerivAt
  have hcay_at : HasDerivAt cayleyToDisc (deriv cayleyToDisc (f z₀)) (f z₀) :=
    (hcay.differentiableOn.differentiableAt
      (isOpen_rightHalfPlane.mem_nhds (hf_maps hz₀))).hasDerivAt
  have hdF : deriv F z₀ = deriv cayleyToDisc (f z₀) * deriv f z₀ :=
    (hcay_at.comp z₀ hf_at).deriv
  have hdens := hyperbolicDensity_eq_of_isConformalIso isOpen_rightHalfPlane hcay (hf_maps hz₀)
  rw [hyperbolicDensity_rightHalfPlane (hf_maps hz₀), associatedHolomorphic_re hz₀,
    unitDiscDensity_def] at hdens
  have hnf : ‖deriv f z₀‖ = 2 * u z₀ / (1 - ‖z₀‖ ^ 2) := by
    dsimp only [f]
    rw [norm_deriv_associatedHolomorphic_eq_norm_gradient hu hz₀, heq]
  have huz₀ : 0 < u z₀ := hpos z₀ hz₀
  have hden_z₀ : 0 < 1 - ‖z₀‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz₀_norm
  have hden_Fz₀ : 0 < 1 - ‖F z₀‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hFz₀_norm
  have hprod : 2 / (1 - ‖F z₀‖ ^ 2) * ‖deriv F z₀‖ = 2 / (1 - ‖z₀‖ ^ 2) := by
    rw [hdF, norm_mul, ← mul_assoc]
    dsimp only [F, Function.comp_apply]
    rw [← hdens, hnf]
    have hne : u z₀ ≠ 0 := huz₀.ne'
    field_simp
  have hF_eq : ‖deriv F z₀‖ * (1 - ‖z₀‖ ^ 2) / (1 - ‖F z₀‖ ^ 2) = 1 := by
    have hne₁ : 1 - ‖z₀‖ ^ 2 ≠ 0 := hden_z₀.ne'
    have hne₂ : 1 - ‖F z₀‖ ^ 2 ≠ 0 := hden_Fz₀.ne'
    rw [div_eq_one_iff_eq hne₂]
    have hmul := congrArg (fun x ↦ x * (1 - ‖F z₀‖ ^ 2) * (1 - ‖z₀‖ ^ 2) / 2) hprod
    have hL : 2 / (1 - ‖F z₀‖ ^ 2) * ‖deriv F z₀‖ * (1 - ‖F z₀‖ ^ 2) * (1 - ‖z₀‖ ^ 2) / 2 =
        ‖deriv F z₀‖ * (1 - ‖z₀‖ ^ 2) := by field_simp
    have hR : 2 / (1 - ‖z₀‖ ^ 2) * (1 - ‖F z₀‖ ^ 2) * (1 - ‖z₀‖ ^ 2) / 2 =
        1 - ‖F z₀‖ ^ 2 := by field_simp
    rwa [hL, hR] at hmul
  let g : ℂ → ℂ := TauCeti.schwarzPickConjugate F z₀
  obtain ⟨hg_diff, hg_maps, hg0⟩ :=
    TauCeti.differentiableOn_and_mapsTo_ball_and_apply_zero_schwarzPickConjugate
      hF_diff hF_maps hz₀_norm
  have hp_outer : (1 : ℂ) - starRingEnd ℂ (F z₀) * F z₀ ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hFz₀_norm.le hFz₀_norm
  have hF_at : HasDerivAt F (deriv F z₀) z₀ :=
    (hF_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz₀)).hasDerivAt
  have hdg_norm : ‖deriv g 0‖ = 1 := by
    dsimp only [g]
    rw [(TauCeti.hasDerivAt_schwarzPickConjugate_zero hp_outer hF_at).deriv, norm_div, norm_mul,
      TauCeti.norm_one_sub_conj_mul_self_of_norm_le_one hz₀_norm.le,
      TauCeti.norm_one_sub_conj_mul_self_of_norm_le_one hFz₀_norm.le, hF_eq]
  have hg0' : g 0 = 0 := hg0
  have hg_closed : Set.MapsTo g (Metric.ball (0 : ℂ) 1) (Metric.closedBall (g 0) 1) := by
    rw [hg0']
    exact fun ξ hξ ↦ Metric.ball_subset_closedBall (hg_maps hξ)
  have hdslope : ‖dslope g 0 0‖ = (1 : ℝ) / 1 := by
    rw [dslope_same, div_one, hdg_norm]
  have hg_aff := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hg_diff hg_closed
    (by simp : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1) hdslope
  let C : ℂ := deriv g 0
  have hg_rot : Set.EqOn g (fun w ↦ w * C) (Metric.ball (0 : ℂ) 1) := by
    intro w hw
    have hw_eq : g w = g 0 + (w - 0) • dslope g 0 0 := hg_aff hw
    simpa [hg0', dslope_same, C] using hw_eq
  have hg_iso : IsConformalIso g (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    isConformalIso_congr (isConformalIso_mul_of_norm_eq_one hdg_norm) hg_rot
  have hnz₀ : -z₀ ∈ Metric.ball (0 : ℂ) 1 := by simpa using hz₀_norm
  have hnFz₀ : -F z₀ ∈ Metric.ball (0 : ℂ) 1 := by simpa using hFz₀_norm
  have hF_comp_iso : IsConformalIso (discAut (F z₀) ∘ g ∘ discAut (-z₀))
      (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    (isConformalIso_discAut hFz₀).comp (hg_iso.comp (isConformalIso_discAut hnz₀))
  have hF_eqOn : Set.EqOn F (discAut (F z₀) ∘ g ∘ discAut (-z₀)) (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    have hsrc : discAut z₀ (discAut (-z₀) z) = z := by
      simpa using leftInvOn_discAut_neg hnz₀ hz
    have hg_eval : g (discAut (-z₀) z) = discAut (-F z₀) (F z) := by
      dsimp only [g]
      rw [TauCeti.schwarzPickConjugate_def]
      simp only [Function.comp_apply]
      have hsrc' : (discAut (-z₀) z - -z₀) / (1 - starRingEnd ℂ (-z₀) * discAut (-z₀) z) =
          discAut z₀ (discAut (-z₀) z) := by simp [discAut_apply, sub_neg_eq_add]
      rw [hsrc', hsrc]
      simp [discAut_apply, sub_eq_add_neg, neg_mul]
    simp only [Function.comp_apply, hg_eval]
    have htgt := leftInvOn_discAut_neg hnFz₀ (hF_maps hz)
    simpa using htgt.symm
  have hF_iso : IsConformalIso F (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    isConformalIso_congr hF_comp_iso hF_eqOn
  have hf_comp_iso : IsConformalIso (cayleyToRightHalfPlane ∘ F)
      (Metric.ball (0 : ℂ) 1) rightHalfPlane :=
    isConformalIso_cayleyToRightHalfPlane.comp hF_iso
  have hf_eqOn : Set.EqOn f (cayleyToRightHalfPlane ∘ F) (Metric.ball (0 : ℂ) 1) := fun z hz ↦
    (leftInvOn_cayleyToRightHalfPlane_cayleyToDisc (hf_maps hz)).symm
  exact isConformalIso_congr hf_comp_iso hf_eqOn

/-- Converse equality case of the harmonic Schwarz–Pick bound: if equality
`‖gradient u z₀‖ = 2 * u z₀ / (1 - ‖z₀‖ ^ 2)` holds at some `z₀ ∈ Metric.ball 0 1` for a positive
harmonic function `u` on the open unit disc, then `u` agrees on `Metric.ball 0 1` with the real part
of a conformal isomorphism from `Metric.ball 0 1` onto `rightHalfPlane`. -/
theorem exists_isConformalIso_re_eq_of_norm_gradient_eq {u : ℂ → ℝ} {z₀ : ℂ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    (hpos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < u z)
    (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1)
    (heq : ‖gradient u z₀‖ = 2 * u z₀ / (1 - ‖z₀‖ ^ 2)) :
    ∃ f : ℂ → ℂ, IsConformalIso f (Metric.ball (0 : ℂ) 1) rightHalfPlane ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, u z = (f z).re :=
  ⟨associatedHolomorphic u,
    isConformalIso_associatedHolomorphic_of_norm_gradient_eq hu hpos hz₀ heq,
    fun _ hz ↦ (associatedHolomorphic_re hz).symm⟩

/-! ### Marković's Theorem, Upper Half-Plane Transfer, and Equivalence with Harnack's Inequality -/

private theorem isC1CurveIn_continuousOn_derivWithin {Ω : Set ℂ} {z₁ z₂ : ℂ} {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsC1CurveIn Ω z₁ z₂ γ a b) :
    ContinuousOn (derivWithin γ (Set.Icc a b)) (Set.Icc a b) :=
  ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hγ.lt)).mp hγ.contDiffOn).2

private theorem isC1CurveIn_hasDerivAt_of_mem_Ioo {Ω : Set ℂ} {z₁ z₂ : ℂ} {γ : ℝ → ℂ}
    {a b t : ℝ} (hγ : IsC1CurveIn Ω z₁ z₂ γ a b) (ht : t ∈ Set.Ioo a b) :
    HasDerivAt γ (derivWithin γ (Set.Icc a b) t) t := by
  have hdiff : DifferentiableOn ℝ γ (Set.Icc a b) :=
    ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hγ.lt)).mp hγ.contDiffOn).1
  have hnhds : Set.Icc a b ∈ nhds t := Icc_mem_nhds ht.1 ht.2
  have hd : DifferentiableAt ℝ γ t :=
    (hdiff t (Set.Ioo_subset_Icc_self ht)).differentiableAt hnhds
  rw [derivWithin_of_mem_nhds hnhds]
  exact hd.hasDerivAt

/-- Marković's theorem on the open unit disc: every positive harmonic function
$u : \mathbb{U} \to (0, +\infty)$ contracts hyperbolic distance into the open right half-plane,
$d_{\mathbb{K}}(u(z_1), u(z_2)) \le d_{\mathbb{U}}(z_1, z_2)$ for all $z_1, z_2 \in \mathbb{U}$. -/
theorem markovic_hyperbolicDist_le {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    (hpos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < u z)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ Metric.ball (0 : ℂ) 1) (hz₂ : z₂ ∈ Metric.ball (0 : ℂ) 1) :
    hyperbolicDist rightHalfPlane (u z₁ : ℂ) (u z₂ : ℂ) ≤
      hyperbolicDist (Metric.ball (0 : ℂ) 1) z₁ z₂ := by
  have hB := isSimplyConnectedHyperbolicDomain_ball_zero_one
  have hK := isSimplyConnectedHyperbolicDomain_rightHalfPlane
  obtain ⟨γ, hγ, hlen⟩ := exists_isC1CurveIn_densityLength_eq_hyperbolicDist hB hz₁ hz₂
  let δ : ℝ → ℂ := fun t ↦ (u (γ t) : ℂ)
  have hu_c1 : ContDiffOn ℝ 1 u (Metric.ball (0 : ℂ) 1) := hu.contDiffOn.of_le one_le_two
  have hδ_c1 : ContDiffOn ℝ 1 δ (Set.Icc 0 1) :=
    Complex.ofRealCLM.contDiff.contDiffOn.comp (hu_c1.comp hγ.contDiffOn hγ.mapsTo)
      (Set.mapsTo_univ _ _)
  have hδ : IsC1CurveIn rightHalfPlane (u z₁ : ℂ) (u z₂ : ℂ) δ 0 1 :=
    isC1CurveIn_iff.mpr
      ⟨zero_lt_one, hδ_c1, fun t ht ↦ ofReal_mem_rightHalfPlane (hpos (γ t) (hγ.mapsTo ht)),
        by simp [δ, hγ.apply_left], by simp [δ, hγ.apply_right]⟩
  refine (hyperbolicDist_le_densityLength hδ).trans (hlen ▸ ?_)
  have hd_γ : ContinuousOn (derivWithin γ (Set.Icc 0 1)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]; exact isC1CurveIn_continuousOn_derivWithin hγ
  have hd_δ : ContinuousOn (derivWithin δ (Set.Icc 0 1)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]; exact isC1CurveIn_continuousOn_derivWithin hδ
  have hcont_γ : ContinuousOn γ (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]; exact hγ.continuousOn
  have hcont_δ : ContinuousOn δ (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]; exact hδ.continuousOn
  have hint₁ : IntervalIntegrable
      (fun t ↦ hyperbolicDensity rightHalfPlane (δ t) * ‖deriv δ t‖)
      MeasureTheory.volume 0 1 := by
    have hcont : ContinuousOn
        (fun t ↦ hyperbolicDensity rightHalfPlane (δ t) * ‖derivWithin δ (Set.Icc 0 1) t‖)
        (Set.uIcc 0 1) :=
      ((continuousOn_hyperbolicDensity hK).comp hcont_δ
        (by rw [Set.uIcc_of_le zero_le_one]; exact hδ.mapsTo)).mul hd_δ.norm
    refine hcont.intervalIntegrable.congr_uIoo fun t ht ↦ ?_
    rw [Set.uIoo_of_le zero_le_one] at ht
    rw [(isC1CurveIn_hasDerivAt_of_mem_Ioo hδ ht).deriv]
  have hint₂ : IntervalIntegrable
      (fun t ↦ hyperbolicDensity (Metric.ball (0 : ℂ) 1) (γ t) * ‖deriv γ t‖)
      MeasureTheory.volume 0 1 := by
    have hcont : ContinuousOn
        (fun t ↦ hyperbolicDensity (Metric.ball (0 : ℂ) 1) (γ t) *
          ‖derivWithin γ (Set.Icc 0 1) t‖)
        (Set.uIcc 0 1) :=
      ((continuousOn_hyperbolicDensity hB).comp hcont_γ
        (by rw [Set.uIcc_of_le zero_le_one]; exact hγ.mapsTo)).mul hd_γ.norm
    refine hcont.intervalIntegrable.congr_uIoo fun t ht ↦ ?_
    rw [Set.uIoo_of_le zero_le_one] at ht
    rw [(isC1CurveIn_hasDerivAt_of_mem_Ioo hγ ht).deriv]
  refine TauCeti.densityLength_le_densityLength hint₁ hint₂ (.of_forall fun t ht ↦ ?_)
  rw [Set.uIoo_of_le zero_le_one] at ht
  have hmem : γ t ∈ Metric.ball (0 : ℂ) 1 := hγ.mapsTo (Set.Ioo_subset_Icc_self ht)
  have hdγ : HasDerivAt γ (deriv γ t) t := by
    have h := isC1CurveIn_hasDerivAt_of_mem_Ioo hγ ht
    rwa [← h.deriv] at h
  have hdu : HasFDerivAt u (InnerProductSpace.toDual ℝ ℂ (gradient u (γ t))) (γ t) :=
    ((hu (γ t) hmem).1.differentiableAt two_ne_zero).hasGradientAt.hasFDerivAt
  have hduγ : HasDerivAt (u ∘ γ)
      ((InnerProductSpace.toDual ℝ ℂ (gradient u (γ t))) (deriv γ t)) t :=
    hdu.comp_hasDerivAt t hdγ
  have hdδ : HasDerivAt δ
      (((InnerProductSpace.toDual ℝ ℂ (gradient u (γ t))) (deriv γ t) : ℝ) : ℂ) t := by
    simpa [δ, Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hduγ
  have hnorm_δ : ‖deriv δ t‖ ≤ ‖gradient u (γ t)‖ * ‖deriv γ t‖ := by
    rw [hdδ.deriv, Complex.norm_real, Real.norm_eq_abs, InnerProductSpace.toDual_apply_apply]
    exact abs_real_inner_le_norm (gradient u (γ t)) (deriv γ t)
  calc
    hyperbolicDensity rightHalfPlane (δ t) * ‖deriv δ t‖
      ≤ hyperbolicDensity rightHalfPlane (u (γ t) : ℂ) * (‖gradient u (γ t)‖ * ‖deriv γ t‖) :=
        mul_le_mul_of_nonneg_left hnorm_δ (hyperbolicDensity_nonneg _ _)
    _ = (hyperbolicDensity rightHalfPlane (u (γ t) : ℂ) * ‖gradient u (γ t)‖) * ‖deriv γ t‖ :=
        (mul_assoc _ _ _).symm
    _ ≤ hyperbolicDensity (Metric.ball (0 : ℂ) 1) (γ t) * ‖deriv γ t‖ :=
        mul_le_mul_of_nonneg_right
          (hyperbolicDensity_rightHalfPlane_mul_norm_gradient_le hu hpos hmem)
          (norm_nonneg _)

/-- Precomposing a harmonic function on an open set `Ω₂ ⊆ ℂ` with a holomorphic map `ψ : Ω₁ → Ω₂`
from an open set `Ω₁ ⊆ ℂ` yields a harmonic function on `Ω₁`. -/
theorem harmonicOnNhd_comp_differentiableOn {u : ℂ → ℝ} {ψ : ℂ → ℂ} {Ω₁ Ω₂ : Set ℂ}
    (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂)
    (hu : InnerProductSpace.HarmonicOnNhd u Ω₂)
    (hψ : DifferentiableOn ℂ ψ Ω₁) (hmaps : Set.MapsTo ψ Ω₁ Ω₂) :
    InnerProductSpace.HarmonicOnNhd (u ∘ ψ) Ω₁ := by
  intro w hw
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ₂ (ψ w) (hmaps hw)
  obtain ⟨G, hG_an, hG_re⟩ := (hu.mono hball).exists_analyticOnNhd_ball_re_eq
  have hψ_an : AnalyticAt ℂ ψ w := (hψ.analyticOnNhd hΩ₁) w hw
  have hG_at : AnalyticAt ℂ G (ψ w) := hG_an (ψ w) (Metric.mem_ball_self hr)
  have hpre : ψ ⁻¹' Metric.ball (ψ w) r ∈ nhds w :=
    hψ_an.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (ψ w) hr)
  have hcongr : (fun ζ ↦ ((G ∘ ψ) ζ).re) =ᶠ[nhds w] (u ∘ ψ) :=
    Filter.eventuallyEq_of_mem hpre fun ζ hζ ↦ hG_re hζ
  exact (InnerProductSpace.harmonicAt_congr_nhds hcongr).mp (hG_at.comp hψ_an).harmonicAt_re

/-- Precomposing a harmonic function on the open unit disc with a disc automorphism `discAut c`
(`c ∈ Metric.ball 0 1`) preserves harmonicity on the open unit disc. -/
theorem harmonicOnNhd_comp_discAut {u : ℂ → ℝ} {c : ℂ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    (hc : c ∈ Metric.ball (0 : ℂ) 1) :
    InnerProductSpace.HarmonicOnNhd (u ∘ discAut c) (Metric.ball (0 : ℂ) 1) :=
  harmonicOnNhd_comp_differentiableOn Metric.isOpen_ball Metric.isOpen_ball hu
    (isConformalIso_discAut hc).differentiableOn (isConformalIso_discAut hc).mapsTo

/-- Marković's theorem on the open upper half-plane $\mathbb{H} = \{z \in \mathbb{C} :
\mathrm{Im}\,z > 0\}$: every positive harmonic function $u : \mathbb{H} \to (0, +\infty)$ satisfies
$d_{\mathbb{K}}(u(z_1), u(z_2)) \le d_{\mathbb{H}}(z_1, z_2)$ for all $z_1, z_2 \in \mathbb{H}$. -/
theorem markovic_upperHalfPlaneSet_hyperbolicDist_le {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u upperHalfPlaneSet)
    (hpos : ∀ z ∈ upperHalfPlaneSet, 0 < u z)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ upperHalfPlaneSet) (hz₂ : z₂ ∈ upperHalfPlaneSet) :
    hyperbolicDist rightHalfPlane (u z₁ : ℂ) (u z₂ : ℂ) ≤
      hyperbolicDist upperHalfPlaneSet z₁ z₂ := by
  let ψ : ℂ → ℂ := fun w ↦ Complex.I * (1 + w) / (1 - w)
  have hψ : IsConformalIso ψ (Metric.ball (0 : ℂ) 1) upperHalfPlaneSet :=
    isConformalIso_discToUpperHalfPlane
  have hψ_symm : IsConformalIso (Function.invFunOn ψ (Metric.ball (0 : ℂ) 1))
      upperHalfPlaneSet (Metric.ball (0 : ℂ) 1) :=
    hψ.symm Metric.isOpen_ball
  have huψ : InnerProductSpace.HarmonicOnNhd (u ∘ ψ) (Metric.ball (0 : ℂ) 1) :=
    harmonicOnNhd_comp_differentiableOn Metric.isOpen_ball isOpen_upperHalfPlaneSet hu
      hψ.differentiableOn hψ.mapsTo
  have hposψ : ∀ w ∈ Metric.ball (0 : ℂ) 1, 0 < (u ∘ ψ) w :=
    fun w hw ↦ hpos (ψ w) (hψ.mapsTo hw)
  let w₁ : ℂ := Function.invFunOn ψ (Metric.ball (0 : ℂ) 1) z₁
  let w₂ : ℂ := Function.invFunOn ψ (Metric.ball (0 : ℂ) 1) z₂
  have hw₁ : w₁ ∈ Metric.ball (0 : ℂ) 1 := hψ_symm.mapsTo hz₁
  have hw₂ : w₂ ∈ Metric.ball (0 : ℂ) 1 := hψ_symm.mapsTo hz₂
  have hmark := markovic_hyperbolicDist_le huψ hposψ hw₁ hw₂
  have hψw₁ : ψ w₁ = z₁ := hψ.rightInvOn_invFunOn hz₁
  have hψw₂ : ψ w₂ = z₂ := hψ.rightInvOn_invFunOn hz₂
  have hiso := hyperbolicDist_map_eq_of_isConformalIso
    isSimplyConnectedHyperbolicDomain_ball_zero_one
    isSimplyConnectedHyperbolicDomain_upperHalfPlaneSet hψ hw₁ hw₂
  simpa only [Function.comp_apply, hψw₁, hψw₂, ← hiso] using hmark

/-- Pointwise equivalence at the origin between the Marković distance bound
$d_{\mathbb{K}}(u(z), u(0)) \le d_{\mathbb{U}}(z, 0)$ and Harnack's two-sided ratio inequality for
any function $u : \mathbb{C} \to \mathbb{R}$ and $z \in \mathbb{U}$ with $u(0) > 0$ and
$u(z) > 0$. -/
theorem hyperbolicDist_rightHalfPlane_le_ball_zero_iff_harnack {u : ℂ → ℝ} {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hu0 : 0 < u 0) (huz : 0 < u z) :
    hyperbolicDist rightHalfPlane (u z : ℂ) (u 0 : ℂ) ≤
        hyperbolicDist (Metric.ball (0 : ℂ) 1) z 0 ↔
      (1 - ‖z‖) / (1 + ‖z‖) ≤ u z / u 0 ∧ u z / u 0 ≤ (1 + ‖z‖) / (1 - ‖z‖) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hsub : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
  have hadd : 0 < 1 + ‖z‖ := by linarith [norm_nonneg z]
  have hquot : 0 < u z / u 0 := div_pos huz hu0
  have hlow_pos : 0 < (1 - ‖z‖) / (1 + ‖z‖) := div_pos hsub hadd
  have hhigh_pos : 0 < (1 + ‖z‖) / (1 - ‖z‖) := div_pos hadd hsub
  have hneg_log : -Real.log ((1 + ‖z‖) / (1 - ‖z‖)) = Real.log ((1 - ‖z‖) / (1 + ‖z‖)) := by
    rw [← Real.log_inv, inv_div]
  rw [hyperbolicDist_rightHalfPlane_ofReal huz hu0, hyperbolicDist_ball_zero_right_eq_log hz,
    abs_le, hneg_log, Real.log_le_log_iff hlow_pos hquot, Real.log_le_log_iff hquot hhigh_pos]

/-- Functional equivalence between Marković's two-point hyperbolic contraction inequality on the
open unit disc and the family of Harnack inequalities along all disc automorphisms `discAut c` for
any positive function `u` on `Metric.ball (0 : ℂ) 1`. -/
theorem forall_markovic_iff_forall_discAut_harnack {u : ℂ → ℝ}
    (hpos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < u z) :
    (∀ z₁ ∈ Metric.ball (0 : ℂ) 1, ∀ z₂ ∈ Metric.ball (0 : ℂ) 1,
        hyperbolicDist rightHalfPlane (u z₁ : ℂ) (u z₂ : ℂ) ≤
          hyperbolicDist (Metric.ball (0 : ℂ) 1) z₁ z₂) ↔
      (∀ c ∈ Metric.ball (0 : ℂ) 1, ∀ w ∈ Metric.ball (0 : ℂ) 1,
        (1 - ‖w‖) / (1 + ‖w‖) ≤ u (discAut c w) / u c ∧
          u (discAut c w) / u c ≤ (1 + ‖w‖) / (1 - ‖w‖)) := by
  have hB := isSimplyConnectedHyperbolicDomain_ball_zero_one
  constructor
  · intro hmark c hc w hw
    have hcw : discAut c w ∈ Metric.ball (0 : ℂ) 1 := discAut_mem_ball hc hw
    have hiso := hyperbolicDist_map_eq_of_isConformalIso hB hB (isConformalIso_discAut hc)
      hw (by simp : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1)
    rw [discAut_zero_right] at hiso
    have hle : hyperbolicDist rightHalfPlane ((u ∘ discAut c) w : ℂ) ((u ∘ discAut c) 0 : ℂ) ≤
        hyperbolicDist (Metric.ball (0 : ℂ) 1) w 0 := by
      simp only [Function.comp_apply, discAut_zero_right, ← hiso]
      exact hmark (discAut c w) hcw c hc
    have hu0 : 0 < (u ∘ discAut c) 0 := by
      rw [Function.comp_apply, discAut_zero_right]; exact hpos c hc
    have huw : 0 < (u ∘ discAut c) w := hpos _ hcw
    have hres := (hyperbolicDist_rightHalfPlane_le_ball_zero_iff_harnack hw hu0 huw).mp hle
    simpa only [Function.comp_apply, discAut_zero_right] using hres
  · intro hharn z₁ hz₁ z₂ hz₂
    have hnz₂ : -z₂ ∈ Metric.ball (0 : ℂ) 1 := by simpa using mem_ball_zero_iff.mp hz₂
    let w : ℂ := discAut (-z₂) z₁
    have hw : w ∈ Metric.ball (0 : ℂ) 1 := discAut_mem_ball hnz₂ hz₁
    have hzw : discAut z₂ w = z₁ := by
      have h := leftInvOn_discAut_neg hnz₂ hz₁
      simpa only [neg_neg] using h
    have hiso := hyperbolicDist_map_eq_of_isConformalIso hB hB (isConformalIso_discAut hz₂)
      hw (by simp : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1)
    rw [hzw, discAut_zero_right] at hiso
    have hu0 : 0 < (u ∘ discAut z₂) 0 := by
      rw [Function.comp_apply, discAut_zero_right]; exact hpos z₂ hz₂
    have huw : 0 < (u ∘ discAut z₂) w := by
      rw [Function.comp_apply, hzw]; exact hpos z₁ hz₁
    have hharn' : (1 - ‖w‖) / (1 + ‖w‖) ≤ (u ∘ discAut z₂) w / (u ∘ discAut z₂) 0 ∧
        (u ∘ discAut z₂) w / (u ∘ discAut z₂) 0 ≤ (1 + ‖w‖) / (1 - ‖w‖) := by
      simp only [Function.comp_apply, discAut_zero_right]
      exact hharn z₂ hz₂ w hw
    have hle := (hyperbolicDist_rightHalfPlane_le_ball_zero_iff_harnack hw hu0 huw).mpr hharn'
    simpa only [Function.comp_apply, hzw, discAut_zero_right, hiso] using hle

/-- Classical Harnack inequality on the open unit disc derived directly from Marković's theorem:
for every positive harmonic function `u` on `Metric.ball 0 1` and every `z ∈ Metric.ball 0 1`,
$(1 - |z|) / (1 + |z|) \le u(z) / u(0) \le (1 + |z|) / (1 - |z|)$. -/
theorem classical_harnack_of_markovic {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    (hpos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < u z)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 - ‖z‖) / (1 + ‖z‖) ≤ u z / u 0 ∧ u z / u 0 ≤ (1 + ‖z‖) / (1 - ‖z‖) :=
  (hyperbolicDist_rightHalfPlane_le_ball_zero_iff_harnack hz
    (hpos 0 (by simp)) (hpos z hz)).mp
    (markovic_hyperbolicDist_le hu hpos hz (by simp))

/-! ### Canonical Poisson-Kernel Benchmark Witness -/

/-- The Poisson kernel $z \mapsto \mathrm{Re}((1 + z)/(1 - z))$ is harmonic on the open unit
disc. -/
theorem harmonicOnNhd_re_cayleyToRightHalfPlane :
    InnerProductSpace.HarmonicOnNhd (fun z ↦ (cayleyToRightHalfPlane z).re)
      (Metric.ball (0 : ℂ) 1) := fun z hz ↦
  ((isConformalIso_cayleyToRightHalfPlane.differentiableOn.analyticOnNhd
    Metric.isOpen_ball) z hz).harmonicAt_re

/-- The Poisson kernel $z \mapsto \mathrm{Re}((1 + z)/(1 - z))$ is strictly positive on the open
unit disc. -/
theorem re_cayleyToRightHalfPlane_pos {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (cayleyToRightHalfPlane z).re :=
  mem_rightHalfPlane_iff.mp (isConformalIso_cayleyToRightHalfPlane.mapsTo hz)

/-- For the Poisson kernel $u(z) = \mathrm{Re}((1 + z)/(1 - z))$, `associatedHolomorphic u` agrees
with `cayleyToRightHalfPlane` on the open unit disc. -/
theorem eqOn_associatedHolomorphic_re_cayleyToRightHalfPlane :
    Set.EqOn cayleyToRightHalfPlane
      (associatedHolomorphic (fun z ↦ (cayleyToRightHalfPlane z).re))
      (Metric.ball (0 : ℂ) 1) :=
  eqOn_associatedHolomorphic_of_re_eq
    isConformalIso_cayleyToRightHalfPlane.differentiableOn
    (fun _ _ ↦ rfl) (by simp)

/-- The Poisson kernel $u(z) = \mathrm{Re}((1 + z)/(1 - z))$ attains equality in the harmonic
Schwarz–Pick gradient bound everywhere on the open unit disc. -/
theorem norm_gradient_re_cayleyToRightHalfPlane {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖gradient (fun w ↦ (cayleyToRightHalfPlane w).re) z‖ =
      2 * (cayleyToRightHalfPlane z).re / (1 - ‖z‖ ^ 2) :=
  norm_gradient_eq_two_mul_div_of_re_isConformalIso
    isConformalIso_cayleyToRightHalfPlane (fun _ _ ↦ rfl) hz

end Papers.arxiv_2501_09880
