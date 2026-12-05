module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haozhe Shu, Mingpei Lin, "Analysis of
   pitchfork bifurcations and symmetry breaking in the elliptic restricted three-body problem",
   arXiv:2503.17838, https://arxiv.org/abs/2503.17838. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17838.Model
public import Papers.arxiv_2503_17838.LinearModes
public import PaperLib.Analysis.Bifurcation.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Pitchfork Bifurcation Analysis for `S_2` Symmetry Breaking

This module formalizes Section 4.2 (`S_2`-type symmetry breaking via `z \to y` and `y \to z`
coupling modifications) of Haozhe Shu and Mingpei Lin, *Analysis of pitchfork bifurcations and
symmetry breaking in the elliptic restricted three-body problem* (`arXiv:2503.17838`). All proofs
hold under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_17838.bifurcationDeltaZ2Y`, `bifurcationEqZ2Y`, `bifurcationSurfaceZ2Y`:
  third-order bifurcation polynomial `\Delta`, full constraint `\eta \Delta = 0`, and critical
  surface for `z \to y` coupling, with `\mathbb{Z}_2` pitchfork symmetry and non-transit
  one-sheet hyperboloid / transit ellipsoid characterizations.
* `Papers.arxiv_2503_17838.centerEllipseZ2Y`, `etaZ2Y`, `bifurcationDeltaZ2Y_center_eq_zero_iff`:
  center-manifold reduction (`\alpha_3 = 0`) showing zero non-zero roots outside/on the critical
  ellipse and the exact pair `\eta = \pm \sqrt{...}` inside the critical ellipse.
* `Papers.arxiv_2503_17838.α2Cri`, `bifurcationDeltaZ2Y_vertical_eq_zero_iff`,
  `isBifurcationPoint_bifurcationEqZ2Y_vertical_iff`: vertical Lyapunov bifurcation (`\alpha_1 =
  \alpha_3 = 0`) at the critical amplitude `|\alpha_2| = \alpha_{2,\mathrm{cri}}`, proved via
  `Bifurcation.IsBifurcationPoint`, and `S_2` symmetry breaking of the bifurcated axial branches.
* `Papers.arxiv_2503_17838.coeffAY2Z`, `coeffBY2Z`, `coeffCY2Z`, `bifurcationDeltaY2Z`,
  `bifurcationEqY2Z`, `bifurcationSurfaceY2Z`: biquadratic bifurcation polynomial `\Delta`, full
  constraint `\eta \Delta = 0`, and critical surfaces for `y \to z` coupling.
* `Papers.arxiv_2503_17838.centerCurveY2Z`, `etaY2ZMinus`, `etaY2ZPlus`, `α1CriY2Z`,
  `bifurcationDeltaY2Z_planar_eq_zero_iff`, `isBifurcationPoint_bifurcationEqY2Z_planar`:
  center-manifold reduction (`\alpha_3 = 0`) and planar Lyapunov bifurcation (`\alpha_2 =
  \alpha_3 = 0`) at `|\alpha_1| = |\alpha_{1,\mathrm{cri}}|`, proved via
  `Bifurcation.IsBifurcationPoint`, together with `S_2` symmetry breaking and `S_3` preservation.

## Source correspondence

* Coupling `z \to y` bifurcation equation `\Delta = 0` (`main.tex:492–498`):
  `bifurcationDeltaZ2Y`, `bifurcationEqZ2Y`,
  `bifurcationDeltaZ2Y_neg_eta`, `bifurcationEqZ2Y_neg_eta`, `isTrivialBranch_bifurcationEqZ2Y`.
* Critical surface for `z \to y` (`main.tex:498–513`):
  `bifurcationSurfaceZ2Y`, `bifurcationSurfaceZ2Y_nonTransit_eq`,
  `bifurcationSurfaceZ2Y_nonTransit_section`, `bifurcationSurfaceZ2Y_transit_eq`,
  `bifurcationSurfaceZ2Y_transit_bounds`.
* Center manifold reduction (`\alpha_3 = 0`) and vertical Lyapunov bifurcation (`\alpha_1 = 0`)
  for `z \to y` (`main.tex:514–533`): `centerEllipseZ2Y`, `etaZ2Y`,
  `no_nonzero_sol_bifurcationDeltaZ2Y_center_of_nonneg`, `bifurcationDeltaZ2Y_center_eq_zero_iff`,
  `α2Cri`, `α2Cri_nonneg`, `bifurcationDeltaZ2Y_vertical_eq_zero_iff`,
  `isBifurcationPoint_bifurcationEqZ2Y_vertical_iff`, `not_isSymS2Traj_modLinearZ2Y_bifurcated`.
* Coupling `y \to z` bifurcation equation and critical surfaces (`main.tex:534–562`):
  `coeffAY2Z`, `coeffBY2Z`, `coeffCY2Z`, `bifurcationDeltaY2Z`,
  `bifurcationEqY2Z`, `bifurcationSurfaceY2Z`, `bifurcationSurfaceY2Z_nonTransit_eq`,
  `bifurcationSurfaceY2Z_transit_eq`.
* Center manifold reduction (`\alpha_3 = 0`) and planar Lyapunov bifurcation (`\alpha_2 = 0`)
  for `y \to z` (`main.tex:564–577`):
  `centerCurveY2Z`, `etaY2ZMinus`, `etaY2ZPlus`, `α1CriY2Z`, `α1CriY2Z_nonneg`,
  `bifurcationDeltaY2Z_planar_eq_zero_iff`, `isBifurcationPoint_bifurcationEqY2Z_planar`,
  `isBifurcationPoint_bifurcationEqY2Z_planar_pos_k5`, `not_isSymS2Traj_modLinearY2Z_bifurcated`.
-/

public section

namespace Papers.arxiv_2503_17838

open Set Filter
open scoped Topology

/-! ### Algebraic quadratic and biquadratic root helpers -/

private lemma quadratic_real_root_iff {a b c u : ℝ} (ha : 0 < a) (hd : 0 ≤ b ^ 2 - 4 * a * c) :
    a * u ^ 2 + b * u + c = 0 ↔
      u = (-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) ∨
        u = (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) := by
  have ha0 : a ≠ 0 := ha.ne'
  have hsq : (Real.sqrt (b ^ 2 - 4 * a * c)) ^ 2 = b ^ 2 - 4 * a * c := Real.sq_sqrt hd
  have hfac : a * u ^ 2 + b * u + c =
      a * (u - (-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)) *
        (u - (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)) := by
    field_simp [ha0]
    rw [show 4 * a * c = a * c * 4 by ring] at hsq
    ring_nf
    rw [show -(a * c * 4) + b ^ 2 = b ^ 2 - a * c * 4 by ring, hsq]
    ring
  rw [hfac, mul_eq_zero, mul_eq_zero, or_iff_right ha0, sub_eq_zero, sub_eq_zero]

private lemma sq_eq_iff_eq_sqrt_or_neg_sqrt {η r : ℝ} (hr : 0 ≤ r) :
    η ^ 2 = r ↔ η = Real.sqrt r ∨ η = -Real.sqrt r := by
  nth_rw 1 [← Real.sq_sqrt hr]
  exact sq_eq_sq_iff_eq_or_eq_neg

/-! ### Section 4.2.1: Coupling `z \to y` bifurcation equation and critical surface -/

/-- Third-order bifurcation polynomial `\Delta` for `S_2` (`z \to y`) coupling, with coefficients
`(h_1, \dots, h_5)` indexed by `Fin 5` and hyperbolic amplitude `\alpha_3 \in \mathbb{R} \cup
i \mathbb{R}`. -/
noncomputable def bifurcationDeltaZ2Y (h : Fin 5 → ℝ) (c2 α1 α2 : ℝ) (α3 : ℂ) (e η : ℝ) : ℝ :=
  h 0 * α2 ^ 2 * η ^ 2 + h 1 * α1 ^ 2 + h 2 * α2 ^ 2 + h 3 * (α3 ^ 2).re + h 4 * e ^ 2 +
    (1 / (2 * outOfPlaneFreq0 c2) - outOfPlaneFreq0 c2 / 2)

theorem bifurcationDeltaZ2Y_def (h : Fin 5 → ℝ) (c2 α1 α2 : ℝ) (α3 : ℂ) (e η : ℝ) :
    bifurcationDeltaZ2Y h c2 α1 α2 α3 e η =
      h 0 * α2 ^ 2 * η ^ 2 + h 1 * α1 ^ 2 + h 2 * α2 ^ 2 + h 3 * (α3 ^ 2).re + h 4 * e ^ 2 +
        (1 / (2 * outOfPlaneFreq0 c2) - outOfPlaneFreq0 c2 / 2) := by rfl

@[simp]
theorem bifurcationDeltaZ2Y_apply (h : Fin 5 → ℝ) (c2 α1 α2 : ℝ) (α3 : ℂ) (e η : ℝ) :
    bifurcationDeltaZ2Y h c2 α1 α2 α3 e η =
      h 0 * α2 ^ 2 * η ^ 2 + h 1 * α1 ^ 2 + h 2 * α2 ^ 2 + h 3 * (α3 ^ 2).re + h 4 * e ^ 2 +
        (1 / (2 * outOfPlaneFreq0 c2) - outOfPlaneFreq0 c2 / 2) := by rfl

/-- Rewriting `bifurcationDeltaZ2Y` using `d_{0000} = 1/(2 \nu_0) - \nu_0/2`. -/
theorem bifurcationDeltaZ2Y_eq_d0000Z2Y (h : Fin 5 → ℝ) (c2 α1 α2 : ℝ) (α3 : ℂ) (e η : ℝ) :
    bifurcationDeltaZ2Y h c2 α1 α2 α3 e η =
      h 0 * α2 ^ 2 * η ^ 2 + h 1 * α1 ^ 2 + h 2 * α2 ^ 2 + h 3 * (α3 ^ 2).re + h 4 * e ^ 2 +
        d0000Z2Y c2 := by
  rw [bifurcationDeltaZ2Y_def, d0000Z2Y_def]

/-- For every admissible hyperbolic amplitude `\alpha_3 \in \mathbb{R} \cup i \mathbb{R}`, the
square `\alpha_3^2` is real, so `((α3 ^ 2).re : ℂ) = α3 ^ 2`. -/
theorem ofReal_re_sq_of_isAdmissible {α3 : ℂ} (hα3 : IsAdmissibleHyperbolicAmp α3) :
    (((α3 ^ 2).re : ℝ) : ℂ) = α3 ^ 2 :=
  Complex.conj_eq_iff_re.mp
    (by rw [Complex.conj_eq_iff_im]; exact im_sq_eq_zero_of_isAdmissible hα3)

/-- Full third-order bifurcation constraint `\eta \Delta = 0` for `S_2` (`z \to y`) coupling. -/
noncomputable def bifurcationEqZ2Y (h : Fin 5 → ℝ) (c2 α1 α2 : ℝ) (α3 : ℂ) (e η : ℝ) : ℝ :=
  η * bifurcationDeltaZ2Y h c2 α1 α2 α3 e η

theorem bifurcationEqZ2Y_def (h : Fin 5 → ℝ) (c2 α1 α2 : ℝ) (α3 : ℂ) (e η : ℝ) :
    bifurcationEqZ2Y h c2 α1 α2 α3 e η = η * bifurcationDeltaZ2Y h c2 α1 α2 α3 e η := by rfl

@[simp]
theorem bifurcationEqZ2Y_apply (h : Fin 5 → ℝ) (c2 α1 α2 : ℝ) (α3 : ℂ) (e η : ℝ) :
    bifurcationEqZ2Y h c2 α1 α2 α3 e η = η * bifurcationDeltaZ2Y h c2 α1 α2 α3 e η := by rfl

/-- Pitchfork `\mathbb{Z}_2` invariance `\Delta(-\eta) = \Delta(\eta)` for `z \to y` coupling. -/
theorem bifurcationDeltaZ2Y_neg_eta (h : Fin 5 → ℝ) (c2 α1 α2 : ℝ) (α3 : ℂ) (e η : ℝ) :
    bifurcationDeltaZ2Y h c2 α1 α2 α3 e (-η) = bifurcationDeltaZ2Y h c2 α1 α2 α3 e η := by
  simp only [bifurcationDeltaZ2Y_def, neg_sq]

/-- Odd pitchfork symmetry `\eta \Delta(-\eta) = -\eta \Delta(\eta)` for `z \to y` coupling. -/
theorem bifurcationEqZ2Y_neg_eta (h : Fin 5 → ℝ) (c2 α1 α2 : ℝ) (α3 : ℂ) (e η : ℝ) :
    bifurcationEqZ2Y h c2 α1 α2 α3 e (-η) = -bifurcationEqZ2Y h c2 α1 α2 α3 e η := by
  simp only [bifurcationEqZ2Y_def, bifurcationDeltaZ2Y_neg_eta, neg_mul]

/-- Factorization of the full bifurcation equation `\eta \Delta = 0` into the trivial branch
`\eta = 0` and the bifurcated branch `\Delta = 0`. -/
theorem bifurcationEqZ2Y_eq_zero_iff (h : Fin 5 → ℝ) (c2 α1 α2 : ℝ) (α3 : ℂ) (e η : ℝ) :
    bifurcationEqZ2Y h c2 α1 α2 α3 e η = 0 ↔
      η = 0 ∨ bifurcationDeltaZ2Y h c2 α1 α2 α3 e η = 0 := by
  rw [bifurcationEqZ2Y_def, mul_eq_zero]

/-- For any parameter map `p`, `\eta = 0` forms a trivial solution branch of `bifurcationEqZ2Y`. -/
theorem isTrivialBranch_bifurcationEqZ2Y {Λ : Type*} (h : Fin 5 → ℝ) (c2 : ℝ)
    (α1 α2 : Λ → ℝ) (α3 : Λ → ℂ) (e : Λ → ℝ) :
    Bifurcation.IsTrivialBranch
      (fun q : Λ × ℝ ↦ bifurcationEqZ2Y h c2 (α1 q.1) (α2 q.1) (α3 q.1) (e q.1) q.2) := by
  rw [Bifurcation.isTrivialBranch_iff]
  intro lam
  simp

/-- Critical surface function `h_2 \alpha_1^2 + h_3 \alpha_2^2 + h_4 \alpha_3^2 + h_5 e^2 +
1/(2\nu_0) - \nu_0/2` for `z \to y` coupling (`\Delta|_{\eta=0}`). -/
noncomputable def bifurcationSurfaceZ2Y (h : Fin 5 → ℝ) (c2 α1 α2 : ℝ) (α3 : ℂ) (e : ℝ) : ℝ :=
  h 1 * α1 ^ 2 + h 2 * α2 ^ 2 + h 3 * (α3 ^ 2).re + h 4 * e ^ 2 + d0000Z2Y c2

theorem bifurcationSurfaceZ2Y_def (h : Fin 5 → ℝ) (c2 α1 α2 : ℝ) (α3 : ℂ) (e : ℝ) :
    bifurcationSurfaceZ2Y h c2 α1 α2 α3 e =
      h 1 * α1 ^ 2 + h 2 * α2 ^ 2 + h 3 * (α3 ^ 2).re + h 4 * e ^ 2 + d0000Z2Y c2 := by rfl

@[simp]
theorem bifurcationSurfaceZ2Y_apply (h : Fin 5 → ℝ) (c2 α1 α2 : ℝ) (α3 : ℂ) (e : ℝ) :
    bifurcationSurfaceZ2Y h c2 α1 α2 α3 e =
      h 1 * α1 ^ 2 + h 2 * α2 ^ 2 + h 3 * (α3 ^ 2).re + h 4 * e ^ 2 + d0000Z2Y c2 := by rfl

/-- Decomposition `\Delta = h_1 \alpha_2^2 \eta^2 + \mathrm{surface}_{z \to y}`. -/
theorem bifurcationDeltaZ2Y_eq_add_surface (h : Fin 5 → ℝ) (c2 α1 α2 : ℝ) (α3 : ℂ) (e η : ℝ) :
    bifurcationDeltaZ2Y h c2 α1 α2 α3 e η =
      h 0 * α2 ^ 2 * η ^ 2 + bifurcationSurfaceZ2Y h c2 α1 α2 α3 e := by
  rw [bifurcationDeltaZ2Y_eq_d0000Z2Y, bifurcationSurfaceZ2Y_def]; ring

/-- Evaluating `\Delta` at `\eta = 0` yields the critical surface function. -/
theorem bifurcationDeltaZ2Y_zero_eta (h : Fin 5 → ℝ) (c2 α1 α2 : ℝ) (α3 : ℂ) (e : ℝ) :
    bifurcationDeltaZ2Y h c2 α1 α2 α3 e 0 = bifurcationSurfaceZ2Y h c2 α1 α2 α3 e := by
  rw [bifurcationDeltaZ2Y_eq_add_surface]; ring

/-- Non-transit critical surface equation (`\alpha_3 \in \mathbb{R}`): in coordinates
`(\alpha_1, \alpha_2, \alpha_3) \in \mathbb{R}^3`, the locus `\mathrm{surface}_{z \to y} = 0`
has standard quadric form `h_2 \alpha_1^2 + h_3 \alpha_2^2 - (-h_4) \alpha_3^2 =
\nu_0/2 - 1/(2\nu_0) - h_5 e^2` (a one-sheet hyperboloid when `h_2, h_3 > 0`, `h_4 < 0`, and the
right-hand side is positive). -/
theorem bifurcationSurfaceZ2Y_nonTransit_eq (h : Fin 5 → ℝ) (c2 α1 α2 α3Re e : ℝ) :
    bifurcationSurfaceZ2Y h c2 α1 α2 (α3Re : ℂ) e = 0 ↔
      h 1 * α1 ^ 2 + h 2 * α2 ^ 2 - (-h 3) * α3Re ^ 2 =
        outOfPlaneFreq0 c2 / 2 - 1 / (2 * outOfPlaneFreq0 c2) - h 4 * e ^ 2 := by
  have hre : (((α3Re : ℂ) ^ 2).re) = α3Re ^ 2 := by norm_cast
  rw [bifurcationSurfaceZ2Y_def, d0000Z2Y_def, hre]
  constructor <;> intro h0 <;> linarith

/-- Every constant-`\alpha_3` plane intersects the non-transit one-sheet hyperboloid in a
non-empty ellipse when `h_2, h_3 > 0`, `h_4 < 0`, and `-d_{0000} - h_5 e^2 > 0`. -/
theorem bifurcationSurfaceZ2Y_nonTransit_section {h : Fin 5 → ℝ} {c2 e : ℝ}
    (hh2 : 0 < h 2) (hh3 : h 3 < 0) (hrhs : 0 < -d0000Z2Y c2 - h 4 * e ^ 2) (α3Re : ℝ) :
    ∃ α2 : ℝ, bifurcationSurfaceZ2Y h c2 0 α2 (α3Re : ℂ) e = 0 := by
  have hnum : 0 < -d0000Z2Y c2 - h 4 * e ^ 2 - h 3 * α3Re ^ 2 := by
    nlinarith [sq_nonneg α3Re]
  refine ⟨Real.sqrt ((-d0000Z2Y c2 - h 4 * e ^ 2 - h 3 * α3Re ^ 2) / h 2), ?_⟩
  have hre : (((α3Re : ℂ) ^ 2).re) = α3Re ^ 2 := by norm_cast
  rw [bifurcationSurfaceZ2Y_def, hre, Real.sq_sqrt (div_nonneg hnum.le hh2.le)]
  field_simp [hh2.ne']
  ring

/-- Transit critical surface equation (`\alpha_3 = i \tilde{\alpha}_3 \in i \mathbb{R}`): replacing
`\alpha_3` with `\tilde{\alpha}_3 = \alpha_3 / i`, the locus `\mathrm{surface}_{z \to y} = 0`
takes the ellipsoid form `h_2 \alpha_1^2 + h_3 \alpha_2^2 + (-h_4) \tilde{\alpha}_3^2 =
\nu_0/2 - 1/(2\nu_0) - h_5 e^2`. -/
theorem bifurcationSurfaceZ2Y_transit_eq (h : Fin 5 → ℝ) (c2 α1 α2 α3Tilde e : ℝ) :
    bifurcationSurfaceZ2Y h c2 α1 α2 (Complex.I * (α3Tilde : ℂ)) e = 0 ↔
      h 1 * α1 ^ 2 + h 2 * α2 ^ 2 + (-h 3) * α3Tilde ^ 2 =
        outOfPlaneFreq0 c2 / 2 - 1 / (2 * outOfPlaneFreq0 c2) - h 4 * e ^ 2 := by
  have hre : ((Complex.I * (α3Tilde : ℂ)) ^ 2).re = -α3Tilde ^ 2 := by
    rw [mul_pow, Complex.I_sq, neg_one_mul, Complex.neg_re]
    norm_cast
  rw [bifurcationSurfaceZ2Y_def, d0000Z2Y_def, hre]
  constructor <;> intro h0 <;> linarith

/-- Boundedness of the transit critical ellipsoid (`h_2, h_3 > 0`, `h_4 < 0`) in
`(\alpha_1, \alpha_2, \tilde{\alpha}_3) \in \mathbb{R}^3`. -/
theorem bifurcationSurfaceZ2Y_transit_bounds {h : Fin 5 → ℝ} {c2 α1 α2 α3Tilde e : ℝ}
    (hh1 : 0 < h 1) (hh2 : 0 < h 2) (hh3 : h 3 < 0)
    (hsurf : bifurcationSurfaceZ2Y h c2 α1 α2 (Complex.I * (α3Tilde : ℂ)) e = 0) :
    let R := outOfPlaneFreq0 c2 / 2 - 1 / (2 * outOfPlaneFreq0 c2) - h 4 * e ^ 2
    α1 ^ 2 ≤ R / h 1 ∧ α2 ^ 2 ≤ R / h 2 ∧ α3Tilde ^ 2 ≤ R / (-h 3) := by
  have heq := (bifurcationSurfaceZ2Y_transit_eq h c2 α1 α2 α3Tilde e).mp hsurf
  have h1 : 0 ≤ h 1 * α1 ^ 2 := mul_nonneg hh1.le (sq_nonneg α1)
  have h2 : 0 ≤ h 2 * α2 ^ 2 := mul_nonneg hh2.le (sq_nonneg α2)
  have h3 : 0 ≤ (-h 3) * α3Tilde ^ 2 := mul_nonneg (neg_nonneg.mpr hh3.le) (sq_nonneg α3Tilde)
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ hh1, mul_comm]; linarith
  · rw [le_div_iff₀ hh2, mul_comm]; linarith
  · rw [le_div_iff₀ (neg_pos.mpr hh3), mul_comm]; linarith

/-! ### Center manifold reduction (`\alpha_3 = 0`) and vertical Lyapunov bifurcation (`z \to y`) -/

/-- Center-manifold critical curve function (`\alpha_3 = 0`) in the `(\alpha_1, \alpha_2)` plane
for `z \to y` coupling. -/
noncomputable def centerEllipseZ2Y (h : Fin 5 → ℝ) (c2 α1 α2 e : ℝ) : ℝ :=
  bifurcationSurfaceZ2Y h c2 α1 α2 0 e

theorem centerEllipseZ2Y_def (h : Fin 5 → ℝ) (c2 α1 α2 e : ℝ) :
    centerEllipseZ2Y h c2 α1 α2 e =
      h 1 * α1 ^ 2 + h 2 * α2 ^ 2 + h 4 * e ^ 2 + d0000Z2Y c2 := by
  simp [centerEllipseZ2Y]

@[simp]
theorem centerEllipseZ2Y_apply (h : Fin 5 → ℝ) (c2 α1 α2 e : ℝ) :
    centerEllipseZ2Y h c2 α1 α2 e =
      h 1 * α1 ^ 2 + h 2 * α2 ^ 2 + h 4 * e ^ 2 + d0000Z2Y c2 :=
  centerEllipseZ2Y_def h c2 α1 α2 e

/-- Center-manifold reduction (`\alpha_3 = 0`) of `\Delta` for `z \to y` coupling. -/
theorem bifurcationDeltaZ2Y_center_eq (h : Fin 5 → ℝ) (c2 α1 α2 e η : ℝ) :
    bifurcationDeltaZ2Y h c2 α1 α2 0 e η =
      h 0 * α2 ^ 2 * η ^ 2 + centerEllipseZ2Y h c2 α1 α2 e := by
  rw [bifurcationDeltaZ2Y_eq_add_surface, centerEllipseZ2Y]

/-- Positive bifurcated coupling amplitude `\eta_{z \to y}` on the center manifold (`\alpha_3 = 0`)
inside the critical ellipse. -/
noncomputable def etaZ2Y (h : Fin 5 → ℝ) (c2 α1 α2 e : ℝ) : ℝ :=
  Real.sqrt (-centerEllipseZ2Y h c2 α1 α2 e / (h 0 * α2 ^ 2))

theorem etaZ2Y_def (h : Fin 5 → ℝ) (c2 α1 α2 e : ℝ) :
    etaZ2Y h c2 α1 α2 e = Real.sqrt (-centerEllipseZ2Y h c2 α1 α2 e / (h 0 * α2 ^ 2)) := by rfl

/-- Strictly outside the critical ellipse (`centerEllipseZ2Y > 0`), `\Delta > 0` for every `\eta \in
\mathbb{R}` when `h_1 > 0`, so no solution exists. -/
theorem no_sol_bifurcationDeltaZ2Y_center_of_pos {h : Fin 5 → ℝ} {c2 α1 α2 e η : ℝ}
    (hh0 : 0 < h 0) (hell : 0 < centerEllipseZ2Y h c2 α1 α2 e) :
    bifurcationDeltaZ2Y h c2 α1 α2 0 e η ≠ 0 := by
  rw [bifurcationDeltaZ2Y_center_eq]
  have hnonneg : 0 ≤ h 0 * α2 ^ 2 * η ^ 2 := by positivity
  linarith

/-- Outside or on the critical ellipse with non-zero vertical amplitude (`\alpha_2 \neq 0`,
`centerEllipseZ2Y \ge 0`, `h_1 > 0`), `\Delta > 0` for every `\eta \neq 0`, so only non-bifurcated
Lyapunov/Lissajous orbits (`\eta = 0`) occur. -/
theorem bifurcationDeltaZ2Y_center_pos_of_nonneg {h : Fin 5 → ℝ} {c2 α1 α2 e η : ℝ}
    (hh0 : 0 < h 0) (hα2 : α2 ≠ 0) (hell : 0 ≤ centerEllipseZ2Y h c2 α1 α2 e) (hη : η ≠ 0) :
    0 < bifurcationDeltaZ2Y h c2 α1 α2 0 e η := by
  rw [bifurcationDeltaZ2Y_center_eq]
  have hpos : 0 < h 0 * α2 ^ 2 * η ^ 2 := by positivity
  linarith

/-- Outside or on the critical ellipse with `\alpha_2 \neq 0` (`centerEllipseZ2Y \ge 0`, `h_1 > 0`),
`\Delta = 0` has no non-zero solution `\eta` on the center manifold (`\alpha_3 = 0`). -/
theorem no_nonzero_sol_bifurcationDeltaZ2Y_center_of_nonneg {h : Fin 5 → ℝ} {c2 α1 α2 e η : ℝ}
    (hh0 : 0 < h 0) (hα2 : α2 ≠ 0) (hell : 0 ≤ centerEllipseZ2Y h c2 α1 α2 e) (hη : η ≠ 0) :
    bifurcationDeltaZ2Y h c2 α1 α2 0 e η ≠ 0 :=
  (bifurcationDeltaZ2Y_center_pos_of_nonneg hh0 hα2 hell hη).ne'

/-- Strict positivity of the bifurcated coupling amplitude `\eta_{z \to y}` inside the critical
ellipse (`centerEllipseZ2Y < 0`) when `h_1 > 0` and `\alpha_2 \neq 0`. -/
theorem etaZ2Y_pos {h : Fin 5 → ℝ} {c2 α1 α2 e : ℝ}
    (hh0 : 0 < h 0) (hα2 : α2 ≠ 0) (hell : centerEllipseZ2Y h c2 α1 α2 e < 0) :
    0 < etaZ2Y h c2 α1 α2 e := by
  rw [etaZ2Y_def, Real.sqrt_pos]
  exact div_pos (neg_pos.mpr hell) (by positivity)

/-- Inside the critical ellipse (`centerEllipseZ2Y < 0`, `h_1 > 0`, `\alpha_2 \neq 0`), the
center-manifold bifurcation equation `\Delta = 0` has the exact pair of distinct non-zero
solutions `\eta = \pm \eta_{z \to y}`, corresponding to the two families of axial and
quasi-axial orbits. -/
theorem bifurcationDeltaZ2Y_center_eq_zero_iff {h : Fin 5 → ℝ} {c2 α1 α2 e : ℝ}
    (hh0 : 0 < h 0) (hα2 : α2 ≠ 0) (hell : centerEllipseZ2Y h c2 α1 α2 e < 0) (η : ℝ) :
    bifurcationDeltaZ2Y h c2 α1 α2 0 e η = 0 ↔
      η = etaZ2Y h c2 α1 α2 e ∨ η = -etaZ2Y h c2 α1 α2 e := by
  have hden : 0 < h 0 * α2 ^ 2 := by positivity
  have hrad : 0 ≤ -centerEllipseZ2Y h c2 α1 α2 e / (h 0 * α2 ^ 2) :=
    div_nonneg (neg_nonneg.mpr hell.le) hden.le
  rw [bifurcationDeltaZ2Y_center_eq, etaZ2Y_def, ← sq_eq_iff_eq_sqrt_or_neg_sqrt hrad]
  constructor
  · intro h0
    field_simp [hden.ne']
    linarith
  · intro hsq
    have hmul : h 0 * α2 ^ 2 * η ^ 2 = -centerEllipseZ2Y h c2 α1 α2 e := by
      rw [hsq]; field_simp [hden.ne']
    linarith

/-- Critical vertical Lyapunov amplitude `\alpha_{2,\mathrm{cri}} =
\sqrt{-(h_5 e^2 + 1/(2\nu_0) - \nu_0/2)/h_3}` (`\alpha_1 = \alpha_3 = 0`). -/
noncomputable def α2Cri (h : Fin 5 → ℝ) (c2 e : ℝ) : ℝ :=
  Real.sqrt (-(h 4 * e ^ 2 + d0000Z2Y c2) / h 2)

theorem α2Cri_def (h : Fin 5 → ℝ) (c2 e : ℝ) :
    α2Cri h c2 e = Real.sqrt (-(h 4 * e ^ 2 + d0000Z2Y c2) / h 2) := by rfl

theorem α2Cri_nonneg (h : Fin 5 → ℝ) (c2 e : ℝ) : 0 ≤ α2Cri h c2 e :=
  Real.sqrt_nonneg _

theorem α2Cri_pos {h : Fin 5 → ℝ} {c2 e : ℝ} (hh2 : 0 < h 2)
    (hconst : h 4 * e ^ 2 + d0000Z2Y c2 < 0) : 0 < α2Cri h c2 e := by
  rw [α2Cri_def, Real.sqrt_pos]
  exact div_pos (neg_pos.mpr hconst) hh2

theorem α2Cri_sq {h : Fin 5 → ℝ} {c2 e : ℝ} (hh2 : 0 < h 2)
    (hconst : h 4 * e ^ 2 + d0000Z2Y c2 ≤ 0) :
    (α2Cri h c2 e) ^ 2 = -(h 4 * e ^ 2 + d0000Z2Y c2) / h 2 :=
  Real.sq_sqrt (div_nonneg (neg_nonneg.mpr hconst) hh2.le)

/-- Along the vertical Lyapunov family (`\alpha_1 = \alpha_3 = 0`), lying strictly inside the
critical ellipse is equivalent to `|\alpha_2| < \alpha_{2,\mathrm{cri}}`. -/
theorem centerEllipseZ2Y_vertical_lt_zero_iff {h : Fin 5 → ℝ} {c2 e : ℝ} (hh2 : 0 < h 2)
    (hconst : h 4 * e ^ 2 + d0000Z2Y c2 ≤ 0) (α2 : ℝ) :
    centerEllipseZ2Y h c2 0 α2 e < 0 ↔ |α2| < α2Cri h c2 e := by
  have hsq : (α2Cri h c2 e) ^ 2 = -(h 4 * e ^ 2 + d0000Z2Y c2) / h 2 := α2Cri_sq hh2 hconst
  rw [← abs_of_nonneg (α2Cri_nonneg h c2 e), ← sq_lt_sq, hsq, centerEllipseZ2Y_def]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
  rw [lt_div_iff₀ hh2]
  constructor <;> intro hlt <;> linarith

/-- Along the vertical Lyapunov family (`\alpha_1 = \alpha_3 = 0`), lying inside or on the
critical ellipse is equivalent to `|\alpha_2| \le \alpha_{2,\mathrm{cri}}`. -/
theorem centerEllipseZ2Y_vertical_le_zero_iff {h : Fin 5 → ℝ} {c2 e : ℝ} (hh2 : 0 < h 2)
    (hconst : h 4 * e ^ 2 + d0000Z2Y c2 ≤ 0) (α2 : ℝ) :
    centerEllipseZ2Y h c2 0 α2 e ≤ 0 ↔ |α2| ≤ α2Cri h c2 e := by
  have hsq : (α2Cri h c2 e) ^ 2 = -(h 4 * e ^ 2 + d0000Z2Y c2) / h 2 := α2Cri_sq hh2 hconst
  rw [← abs_of_nonneg (α2Cri_nonneg h c2 e), ← sq_le_sq, hsq, centerEllipseZ2Y_def]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
  rw [le_div_iff₀ hh2]
  constructor <;> intro hle <;> linarith

/-- For `0 < |\alpha_2| < \alpha_{2,\mathrm{cri}}`, two distinct non-zero axial-orbit branches
`\eta = \pm \eta_{z \to y}` bifurcate from the vertical Lyapunov family
(`\alpha_1 = \alpha_3 = 0`). -/
theorem bifurcationDeltaZ2Y_vertical_eq_zero_iff {h : Fin 5 → ℝ} {c2 e α2 : ℝ}
    (hh0 : 0 < h 0) (hh2 : 0 < h 2) (hconst : h 4 * e ^ 2 + d0000Z2Y c2 ≤ 0)
    (hα2pos : 0 < |α2|) (hα2lt : |α2| < α2Cri h c2 e) (η : ℝ) :
    bifurcationDeltaZ2Y h c2 0 α2 0 e η = 0 ↔
      η = etaZ2Y h c2 0 α2 e ∨ η = -etaZ2Y h c2 0 α2 e :=
  bifurcationDeltaZ2Y_center_eq_zero_iff hh0 (abs_pos.mp hα2pos)
    ((centerEllipseZ2Y_vertical_lt_zero_iff hh2 hconst α2).mpr hα2lt) η

/-- At the critical amplitude `|\alpha_2| = \alpha_{2,\mathrm{cri}}`
(`\alpha_{2,\mathrm{cri}} > 0`), the bifurcated coupling parameter collapses to
`\eta = 0`. -/
theorem bifurcationDeltaZ2Y_vertical_at_cri_iff {h : Fin 5 → ℝ} {c2 e α2 : ℝ}
    (hh0 : 0 < h 0) (hh2 : 0 < h 2) (hconst : h 4 * e ^ 2 + d0000Z2Y c2 < 0)
    (hα2eq : |α2| = α2Cri h c2 e) (η : ℝ) :
    bifurcationDeltaZ2Y h c2 0 α2 0 e η = 0 ↔ η = 0 := by
  have hα2ne : α2 ≠ 0 := by
    intro h0; subst h0; simp at hα2eq; linarith [α2Cri_pos hh2 hconst]
  have hell : centerEllipseZ2Y h c2 0 α2 e = 0 := by
    have hsq : α2 ^ 2 = (α2Cri h c2 e) ^ 2 := by rw [← sq_abs, hα2eq]
    rw [centerEllipseZ2Y_def]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
    rw [hsq, α2Cri_sq hh2 hconst.le]
    field_simp [hh2.ne']
    ring
  rw [bifurcationDeltaZ2Y_center_eq, hell, add_zero, mul_eq_zero, mul_eq_zero]
  simp [hh0.ne', hα2ne]

/-- Pitchfork bifurcation at `|\alpha_2| = \alpha_{2,\mathrm{cri}}` along the vertical Lyapunov
family (`\alpha_1 = \alpha_3 = 0`): `\alpha_2` is a formal `Bifurcation.IsBifurcationPoint` of
`\eta \Delta(\alpha_2, \eta) = 0` from the trivial branch `\eta = 0`. -/
theorem isBifurcationPoint_bifurcationEqZ2Y_vertical {h : Fin 5 → ℝ} {c2 e α2₀ : ℝ}
    (hh0 : 0 < h 0) (hh2 : 0 < h 2) (hconst : h 4 * e ^ 2 + d0000Z2Y c2 < 0)
    (hα2₀ : |α2₀| = α2Cri h c2 e) :
    Bifurcation.IsBifurcationPoint
      (fun p : ℝ × ℝ ↦ bifurcationEqZ2Y h c2 0 p.1 0 e p.2) α2₀ := by
  set sgn : ℝ := if 0 ≤ α2₀ then 1 else -1
  have hsgn_mul : sgn * α2Cri h c2 e = α2₀ := by
    rcases le_or_gt 0 α2₀ with hge | hlt
    · simp [sgn, hge, ← hα2₀, abs_of_nonneg hge]
    · simp [sgn, not_le.mpr hlt, ← hα2₀, abs_of_neg hlt]
  have hsgn_sq : sgn ^ 2 = 1 := by
    by_cases hge : 0 ≤ α2₀ <;> simp [sgn, hge]
  let μ : ℝ → ℝ := fun s ↦ sgn * α2Cri h c2 e * Real.sqrt (h 2 / (h 2 + h 0 * s ^ 2))
  have hden_pos : ∀ s : ℝ, 0 < h 2 + h 0 * s ^ 2 := fun s ↦ by positivity
  refine Bifurcation.IsBifurcationPoint.of_real_curve (μ := μ) (x := fun s ↦ s)
    (by simp) ?_ continuousAt_id ?_ rfl ?_
  · exact Continuous.continuousAt (continuous_const.mul
      ((continuous_const.div (continuous_const.add (continuous_const.mul (continuous_pow 2)))
        (fun s ↦ (hden_pos s).ne')).sqrt))
  · simp [μ, hh2.ne', hsgn_mul]
  · filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
    refine ⟨?_, hs⟩
    rw [bifurcationEqZ2Y_def, mul_eq_zero]
    right
    have hμsq : (μ s) ^ 2 = -(h 4 * e ^ 2 + d0000Z2Y c2) / (h 2 + h 0 * s ^ 2) := by
      dsimp only [μ]
      rw [mul_pow, mul_pow, hsgn_sq, one_mul, α2Cri_sq hh2 hconst.le,
        Real.sq_sqrt (div_nonneg hh2.le (hden_pos s).le)]
      field_simp [hh2.ne', (hden_pos s).ne']
    rw [bifurcationDeltaZ2Y_center_eq, centerEllipseZ2Y_def]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
    have hsum : (h 2 + h 0 * s ^ 2) * (μ s) ^ 2 + h 4 * e ^ 2 + d0000Z2Y c2 = 0 := by
      rw [hμsq]; field_simp [(hden_pos s).ne']; ring
    linarith

/-- Complete classification of bifurcation points along the vertical Lyapunov family:
`\alpha_{2,0}` is a bifurcation point iff `|\alpha_{2,0}| = \alpha_{2,\mathrm{cri}}`. -/
theorem isBifurcationPoint_bifurcationEqZ2Y_vertical_iff {h : Fin 5 → ℝ} {c2 e α2₀ : ℝ}
    (hh0 : 0 < h 0) (hh2 : 0 < h 2) (hconst : h 4 * e ^ 2 + d0000Z2Y c2 < 0) :
    Bifurcation.IsBifurcationPoint
      (fun p : ℝ × ℝ ↦ bifurcationEqZ2Y h c2 0 p.1 0 e p.2) α2₀ ↔
      |α2₀| = α2Cri h c2 e := by
  refine ⟨fun hbif ↦ ?_, isBifurcationPoint_bifurcationEqZ2Y_vertical hh0 hh2 hconst⟩
  by_contra hne
  rw [Bifurcation.isBifurcationPoint_iff_forall_prod_nhds] at hbif
  obtain ⟨_, hnear⟩ := hbif
  have hCpos : 0 < -(h 4 * e ^ 2 + d0000Z2Y c2) := neg_pos.mpr hconst
  rcases eq_or_ne α2₀ 0 with rfl | hα2₀
  · set δ : ℝ := Real.sqrt (-(h 4 * e ^ 2 + d0000Z2Y c2) / (h 0 + h 2))
    have hδ : 0 < δ := Real.sqrt_pos.mpr (div_pos hCpos (by positivity))
    obtain ⟨α2, hα2U, η, hηV, hsol, hη0⟩ := hnear (Metric.ball 0 δ) (Metric.ball_mem_nhds 0 hδ)
      (Metric.ball 0 1) (Metric.ball_mem_nhds 0 zero_lt_one)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hα2U hηV
    have hΔ0 : bifurcationDeltaZ2Y h c2 0 α2 0 e η = 0 :=
      (bifurcationEqZ2Y_eq_zero_iff h c2 0 α2 0 e η).mp hsol |>.resolve_left hη0
    have hα2sq : α2 ^ 2 < δ ^ 2 := by
      rw [← sq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg α2]) hα2U
    have hηsq : η ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg η]
    have hδsq : δ ^ 2 = -(h 4 * e ^ 2 + d0000Z2Y c2) / (h 0 + h 2) :=
      Real.sq_sqrt (div_nonneg hCpos.le (by positivity))
    rw [bifurcationDeltaZ2Y_center_eq, centerEllipseZ2Y_def] at hΔ0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at hΔ0
    have hcoeff : h 0 * η ^ 2 + h 2 ≤ h 0 + h 2 := by
      linarith [mul_le_mul_of_nonneg_left hηsq hh0.le]
    have hbound : (h 0 * η ^ 2 + h 2) * α2 ^ 2 < -(h 4 * e ^ 2 + d0000Z2Y c2) := by
      calc (h 0 * η ^ 2 + h 2) * α2 ^ 2 ≤ (h 0 + h 2) * α2 ^ 2 :=
            mul_le_mul_of_nonneg_right hcoeff (sq_nonneg α2)
        _ < (h 0 + h 2) * δ ^ 2 := mul_lt_mul_of_pos_left hα2sq (by positivity)
        _ = -(h 4 * e ^ 2 + d0000Z2Y c2) := by
            rw [hδsq]; field_simp [(by positivity : h 0 + h 2 ≠ 0)]
    have hexp : h 0 * α2 ^ 2 * η ^ 2 + h 2 * α2 ^ 2 = (h 0 * η ^ 2 + h 2) * α2 ^ 2 := by ring
    rw [← add_assoc, ← add_assoc, hexp] at hΔ0
    linarith
  · have hsurf0 : centerEllipseZ2Y h c2 0 α2₀ e ≠ 0 := by
      intro h0
      apply hne
      have hsq : α2₀ ^ 2 = (α2Cri h c2 e) ^ 2 := by
        rw [centerEllipseZ2Y_def] at h0
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          zero_add] at h0
        rw [α2Cri_sq hh2 hconst.le]; field_simp [hh2.ne']; linarith
      rw [← abs_of_nonneg (α2Cri_nonneg h c2 e), ← sq_eq_sq_iff_abs_eq_abs]
      exact hsq
    have hcont : ContinuousAt
        (fun p : ℝ × ℝ ↦ bifurcationDeltaZ2Y h c2 0 p.1 0 e p.2) (α2₀, 0) := by
      unfold bifurcationDeltaZ2Y
      fun_prop
    have hval : bifurcationDeltaZ2Y h c2 0 α2₀ 0 e 0 ≠ 0 := by
      rw [bifurcationDeltaZ2Y_zero_eta]; exact hsurf0
    have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (α2₀, (0 : ℝ)),
        bifurcationDeltaZ2Y h c2 0 p.1 0 e p.2 ≠ 0 :=
      hcont.eventually_ne hval
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := hev
    obtain ⟨α2, hα2P, η, hηQ, hsol, hη0⟩ := hnear {x | P x} hP {y | Q y} hQ
    have hΔ0 : bifurcationDeltaZ2Y h c2 0 α2 0 e η = 0 :=
      (bifurcationEqZ2Y_eq_zero_iff h c2 0 α2 0 e η).mp hsol |>.resolve_left hη0
    exact hPQ hα2P hηQ hΔ0

/-- Symmetry breaking and branch exchange on the bifurcated vertical Lyapunov branches:
for `1 < c_2` and `0 < |\alpha_2| < \alpha_{2,\mathrm{cri}}`, the two non-zero solutions
`\eta_\pm = \pm \eta_{z \to y}` break `S_2` time-reversal symmetry and are exchanged by `S_2`. -/
theorem not_isSymS2Traj_modLinearZ2Y_bifurcated {h : Fin 5 → ℝ} {c2 e α2 : ℝ} (hc2 : 1 < c2)
    (hh0 : 0 < h 0) (hh2 : 0 < h 2) (hconst : h 4 * e ^ 2 + d0000Z2Y c2 ≤ 0)
    (hα2pos : 0 < |α2|) (hα2lt : |α2| < α2Cri h c2 e) :
    let η₀ := etaZ2Y h c2 0 α2 e
    ¬ IsSymS2Traj (modLinearZ2YX c2 0 α2 0 0 ((Real.pi : ℂ) / 2) 0 η₀)
        (modLinearZ2YY c2 0 α2 0 0 ((Real.pi : ℂ) / 2) 0 η₀)
        (modLinearZ2YZ c2 α2 ((Real.pi : ℂ) / 2)) ∧
      ¬ IsSymS2Traj (modLinearZ2YX c2 0 α2 0 0 ((Real.pi : ℂ) / 2) 0 (-η₀))
        (modLinearZ2YY c2 0 α2 0 0 ((Real.pi : ℂ) / 2) 0 (-η₀))
        (modLinearZ2YZ c2 α2 ((Real.pi : ℂ) / 2)) ∧
      symS2Traj (modLinearZ2YX c2 0 α2 0 0 ((Real.pi : ℂ) / 2) 0 η₀)
        (modLinearZ2YY c2 0 α2 0 0 ((Real.pi : ℂ) / 2) 0 η₀)
        (modLinearZ2YZ c2 α2 ((Real.pi : ℂ) / 2)) =
        (modLinearZ2YX c2 0 α2 0 0 ((Real.pi : ℂ) / 2) 0 (-η₀),
          modLinearZ2YY c2 0 α2 0 0 ((Real.pi : ℂ) / 2) 0 (-η₀),
          modLinearZ2YZ c2 α2 ((Real.pi : ℂ) / 2)) := by
  have hα2ne : α2 ≠ 0 := abs_pos.mp hα2pos
  have hell : centerEllipseZ2Y h c2 0 α2 e < 0 :=
    (centerEllipseZ2Y_vertical_lt_zero_iff hh2 hconst α2).mpr hα2lt
  have hηpos : 0 < etaZ2Y h c2 0 α2 e := etaZ2Y_pos hh0 hα2ne hell
  refine ⟨?_, ?_, symS2Traj_modLinearZ2Y_neg_eta c2 0 α2 0 (etaZ2Y h c2 0 α2 e)⟩
  · rw [isSymS2Traj_modLinearZ2Y_iff hc2 hα2ne]; exact hηpos.ne'
  · rw [isSymS2Traj_modLinearZ2Y_iff hc2 hα2ne]; exact neg_ne_zero.mpr hηpos.ne'

/-! ### Section 4.2.2: Coupling `y \to z` biquadratic bifurcation equation -/

/-- Quartic coefficient `k_1 \alpha_1^2 + k_2 \alpha_3^2` of `\eta^4` in the `y \to z`
bifurcation equation, with `(k_1, \dots, k_9)` indexed by `Fin 9`. -/
def coeffAY2Z (k : Fin 9 → ℝ) (α1 : ℝ) (α3 : ℂ) : ℝ :=
  k 0 * α1 ^ 2 + k 1 * (α3 ^ 2).re

theorem coeffAY2Z_def (k : Fin 9 → ℝ) (α1 : ℝ) (α3 : ℂ) :
    coeffAY2Z k α1 α3 = k 0 * α1 ^ 2 + k 1 * (α3 ^ 2).re := by rfl

@[simp]
theorem coeffAY2Z_apply (k : Fin 9 → ℝ) (α1 : ℝ) (α3 : ℂ) :
    coeffAY2Z k α1 α3 = k 0 * α1 ^ 2 + k 1 * (α3 ^ 2).re := by rfl

/-- Quadratic coefficient `k_3 \alpha_1^2 + k_4 \alpha_2^2 + k_5 \alpha_3^2` of `\eta^2` in the
`y \to z` bifurcation equation. -/
def coeffBY2Z (k : Fin 9 → ℝ) (α1 α2 : ℝ) (α3 : ℂ) : ℝ :=
  k 2 * α1 ^ 2 + k 3 * α2 ^ 2 + k 4 * (α3 ^ 2).re

theorem coeffBY2Z_def (k : Fin 9 → ℝ) (α1 α2 : ℝ) (α3 : ℂ) :
    coeffBY2Z k α1 α2 α3 = k 2 * α1 ^ 2 + k 3 * α2 ^ 2 + k 4 * (α3 ^ 2).re := by rfl

@[simp]
theorem coeffBY2Z_apply (k : Fin 9 → ℝ) (α1 α2 : ℝ) (α3 : ℂ) :
    coeffBY2Z k α1 α2 α3 = k 2 * α1 ^ 2 + k 3 * α2 ^ 2 + k 4 * (α3 ^ 2).re := by rfl

/-- Constant term `k_6 \alpha_1^2 + k_7 \alpha_2^2 + k_8 \alpha_3^2 + k_9 e^2 +
(\nu_0^2 - \omega_0^2) / \kappa_1` in the `y \to z` bifurcation equation. -/
noncomputable def coeffCY2Z (k : Fin 9 → ℝ) (c2 α1 α2 : ℝ) (α3 : ℂ) (e : ℝ) : ℝ :=
  k 5 * α1 ^ 2 + k 6 * α2 ^ 2 + k 7 * (α3 ^ 2).re + k 8 * e ^ 2 +
    ((outOfPlaneFreq0 c2) ^ 2 - (inPlaneFreq0 c2) ^ 2) / kappa1 c2

theorem coeffCY2Z_def (k : Fin 9 → ℝ) (c2 α1 α2 : ℝ) (α3 : ℂ) (e : ℝ) :
    coeffCY2Z k c2 α1 α2 α3 e =
      k 5 * α1 ^ 2 + k 6 * α2 ^ 2 + k 7 * (α3 ^ 2).re + k 8 * e ^ 2 +
        ((outOfPlaneFreq0 c2) ^ 2 - (inPlaneFreq0 c2) ^ 2) / kappa1 c2 := by rfl

@[simp]
theorem coeffCY2Z_apply (k : Fin 9 → ℝ) (c2 α1 α2 : ℝ) (α3 : ℂ) (e : ℝ) :
    coeffCY2Z k c2 α1 α2 α3 e =
      k 5 * α1 ^ 2 + k 6 * α2 ^ 2 + k 7 * (α3 ^ 2).re + k 8 * e ^ 2 +
        ((outOfPlaneFreq0 c2) ^ 2 - (inPlaneFreq0 c2) ^ 2) / kappa1 c2 := by rfl

/-- Rewriting `coeffCY2Z` using `d_{0000} = (\nu_0^2 - \omega_0^2) / \kappa_1`. -/
theorem coeffCY2Z_eq_d0000Y2Z (k : Fin 9 → ℝ) (c2 α1 α2 : ℝ) (α3 : ℂ) (e : ℝ) :
    coeffCY2Z k c2 α1 α2 α3 e =
      k 5 * α1 ^ 2 + k 6 * α2 ^ 2 + k 7 * (α3 ^ 2).re + k 8 * e ^ 2 + d0000Y2Z c2 := by
  rw [coeffCY2Z_def, d0000Y2Z_def]

/-- Biquadratic third-order bifurcation polynomial `\Delta` for `S_2` (`y \to z`) coupling. -/
noncomputable def bifurcationDeltaY2Z (k : Fin 9 → ℝ) (c2 α1 α2 : ℝ) (α3 : ℂ) (e η : ℝ) : ℝ :=
  coeffAY2Z k α1 α3 * η ^ 4 + coeffBY2Z k α1 α2 α3 * η ^ 2 + coeffCY2Z k c2 α1 α2 α3 e

theorem bifurcationDeltaY2Z_def (k : Fin 9 → ℝ) (c2 α1 α2 : ℝ) (α3 : ℂ) (e η : ℝ) :
    bifurcationDeltaY2Z k c2 α1 α2 α3 e η =
      coeffAY2Z k α1 α3 * η ^ 4 + coeffBY2Z k α1 α2 α3 * η ^ 2 + coeffCY2Z k c2 α1 α2 α3 e := by
  rfl

@[simp]
theorem bifurcationDeltaY2Z_apply (k : Fin 9 → ℝ) (c2 α1 α2 : ℝ) (α3 : ℂ) (e η : ℝ) :
    bifurcationDeltaY2Z k c2 α1 α2 α3 e η =
      coeffAY2Z k α1 α3 * η ^ 4 + coeffBY2Z k α1 α2 α3 * η ^ 2 + coeffCY2Z k c2 α1 α2 α3 e := by
  rfl

/-- Full third-order bifurcation constraint `\eta \Delta = 0` for `S_2` (`y \to z`) coupling. -/
noncomputable def bifurcationEqY2Z (k : Fin 9 → ℝ) (c2 α1 α2 : ℝ) (α3 : ℂ) (e η : ℝ) : ℝ :=
  η * bifurcationDeltaY2Z k c2 α1 α2 α3 e η

theorem bifurcationEqY2Z_def (k : Fin 9 → ℝ) (c2 α1 α2 : ℝ) (α3 : ℂ) (e η : ℝ) :
    bifurcationEqY2Z k c2 α1 α2 α3 e η = η * bifurcationDeltaY2Z k c2 α1 α2 α3 e η := by rfl

@[simp]
theorem bifurcationEqY2Z_apply (k : Fin 9 → ℝ) (c2 α1 α2 : ℝ) (α3 : ℂ) (e η : ℝ) :
    bifurcationEqY2Z k c2 α1 α2 α3 e η = η * bifurcationDeltaY2Z k c2 α1 α2 α3 e η := by rfl

/-- Pitchfork `\mathbb{Z}_2` invariance `\Delta(-\eta) = \Delta(\eta)` for `y \to z` coupling. -/
theorem bifurcationDeltaY2Z_neg_eta (k : Fin 9 → ℝ) (c2 α1 α2 : ℝ) (α3 : ℂ) (e η : ℝ) :
    bifurcationDeltaY2Z k c2 α1 α2 α3 e (-η) = bifurcationDeltaY2Z k c2 α1 α2 α3 e η := by
  have h4 : (-η) ^ 4 = η ^ 4 := by ring
  simp only [bifurcationDeltaY2Z_def, neg_sq, h4]

/-- Odd pitchfork symmetry `\eta \Delta(-\eta) = -\eta \Delta(\eta)` for `y \to z` coupling. -/
theorem bifurcationEqY2Z_neg_eta (k : Fin 9 → ℝ) (c2 α1 α2 : ℝ) (α3 : ℂ) (e η : ℝ) :
    bifurcationEqY2Z k c2 α1 α2 α3 e (-η) = -bifurcationEqY2Z k c2 α1 α2 α3 e η := by
  simp only [bifurcationEqY2Z_def, bifurcationDeltaY2Z_neg_eta, neg_mul]

/-- Factorization of `\eta \Delta = 0` into the trivial branch `\eta = 0` and `\Delta = 0`
for `y \to z` coupling. -/
theorem bifurcationEqY2Z_eq_zero_iff (k : Fin 9 → ℝ) (c2 α1 α2 : ℝ) (α3 : ℂ) (e η : ℝ) :
    bifurcationEqY2Z k c2 α1 α2 α3 e η = 0 ↔
      η = 0 ∨ bifurcationDeltaY2Z k c2 α1 α2 α3 e η = 0 := by
  rw [bifurcationEqY2Z_def, mul_eq_zero]

/-- For any parameter map `p`, `\eta = 0` forms a trivial solution branch of `bifurcationEqY2Z`. -/
theorem isTrivialBranch_bifurcationEqY2Z {Λ : Type*} (k : Fin 9 → ℝ) (c2 : ℝ)
    (α1 α2 : Λ → ℝ) (α3 : Λ → ℂ) (e : Λ → ℝ) :
    Bifurcation.IsTrivialBranch
      (fun q : Λ × ℝ ↦ bifurcationEqY2Z k c2 (α1 q.1) (α2 q.1) (α3 q.1) (e q.1) q.2) := by
  rw [Bifurcation.isTrivialBranch_iff]
  intro lam
  simp

/-- Critical surface function `c = \Delta|_{\eta=0}` for `y \to z` coupling. -/
noncomputable def bifurcationSurfaceY2Z (k : Fin 9 → ℝ) (c2 α1 α2 : ℝ) (α3 : ℂ) (e : ℝ) : ℝ :=
  coeffCY2Z k c2 α1 α2 α3 e

theorem bifurcationSurfaceY2Z_def (k : Fin 9 → ℝ) (c2 α1 α2 : ℝ) (α3 : ℂ) (e : ℝ) :
    bifurcationSurfaceY2Z k c2 α1 α2 α3 e = coeffCY2Z k c2 α1 α2 α3 e := by rfl

/-- Evaluating `\Delta` at `\eta = 0` yields the critical surface function for `y \to z`
coupling. -/
theorem bifurcationDeltaY2Z_zero_eta (k : Fin 9 → ℝ) (c2 α1 α2 : ℝ) (α3 : ℂ) (e : ℝ) :
    bifurcationDeltaY2Z k c2 α1 α2 α3 e 0 = bifurcationSurfaceY2Z k c2 α1 α2 α3 e := by
  rw [bifurcationDeltaY2Z_def, bifurcationSurfaceY2Z_def]; ring

/-- Non-transit critical surface equation (`\alpha_3 \in \mathbb{R}`) for `y \to z` coupling. -/
theorem bifurcationSurfaceY2Z_nonTransit_eq (k : Fin 9 → ℝ) (c2 α1 α2 α3Re e : ℝ) :
    bifurcationSurfaceY2Z k c2 α1 α2 (α3Re : ℂ) e = 0 ↔
      k 5 * α1 ^ 2 + k 6 * α2 ^ 2 + k 7 * α3Re ^ 2 + k 8 * e ^ 2 + d0000Y2Z c2 = 0 := by
  have hre : (((α3Re : ℂ) ^ 2).re) = α3Re ^ 2 := by norm_cast
  rw [bifurcationSurfaceY2Z_def, coeffCY2Z_eq_d0000Y2Z, hre]

/-- Transit critical surface equation (`\alpha_3 = i \tilde{\alpha}_3 \in i \mathbb{R}`) for
`y \to z` coupling. -/
theorem bifurcationSurfaceY2Z_transit_eq (k : Fin 9 → ℝ) (c2 α1 α2 α3Tilde e : ℝ) :
    bifurcationSurfaceY2Z k c2 α1 α2 (Complex.I * (α3Tilde : ℂ)) e = 0 ↔
      k 5 * α1 ^ 2 + k 6 * α2 ^ 2 - k 7 * α3Tilde ^ 2 + k 8 * e ^ 2 + d0000Y2Z c2 = 0 := by
  have hre : ((Complex.I * (α3Tilde : ℂ)) ^ 2).re = -α3Tilde ^ 2 := by
    rw [mul_pow, Complex.I_sq, neg_one_mul, Complex.neg_re]
    norm_cast
  rw [bifurcationSurfaceY2Z_def, coeffCY2Z_eq_d0000Y2Z, hre]
  constructor <;> intro h0 <;> linarith

/-! ### Center manifold reduction (`\alpha_3 = 0`) and planar Lyapunov bifurcation (`y \to z`) -/

/-- Center-manifold critical curve function (`\alpha_3 = 0`) in the `(\alpha_1, \alpha_2)` plane
for `y \to z` coupling. -/
noncomputable def centerCurveY2Z (k : Fin 9 → ℝ) (c2 α1 α2 e : ℝ) : ℝ :=
  coeffCY2Z k c2 α1 α2 0 e

theorem centerCurveY2Z_def (k : Fin 9 → ℝ) (c2 α1 α2 e : ℝ) :
    centerCurveY2Z k c2 α1 α2 e =
      k 5 * α1 ^ 2 + k 6 * α2 ^ 2 + k 8 * e ^ 2 + d0000Y2Z c2 := by
  rw [centerCurveY2Z, coeffCY2Z_eq_d0000Y2Z]
  simp

@[simp]
theorem centerCurveY2Z_apply (k : Fin 9 → ℝ) (c2 α1 α2 e : ℝ) :
    centerCurveY2Z k c2 α1 α2 e =
      k 5 * α1 ^ 2 + k 6 * α2 ^ 2 + k 8 * e ^ 2 + d0000Y2Z c2 :=
  centerCurveY2Z_def k c2 α1 α2 e

/-- Center-manifold reduction (`\alpha_3 = 0`) of the `y \to z` bifurcation equation:
`\Delta = k_1 \alpha_1^2 \eta^4 + (k_3 \alpha_1^2 + k_4 \alpha_2^2) \eta^2 +
(k_6 \alpha_1^2 + k_7 \alpha_2^2 + k_9 e^2 + (\nu_0^2 - \omega_0^2)/\kappa_1)`. -/
theorem bifurcationDeltaY2Z_center_eq (k : Fin 9 → ℝ) (c2 α1 α2 e η : ℝ) :
    bifurcationDeltaY2Z k c2 α1 α2 0 e η =
      k 0 * α1 ^ 2 * η ^ 4 + (k 2 * α1 ^ 2 + k 3 * α2 ^ 2) * η ^ 2 +
        centerCurveY2Z k c2 α1 α2 e := by
  rw [bifurcationDeltaY2Z_def, centerCurveY2Z]
  simp only [coeffAY2Z_apply, coeffBY2Z_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Complex.zero_re, mul_zero, add_zero]

private lemma coeffAY2Z_zero_pos {k : Fin 9 → ℝ} (hk0 : 0 < k 0) {α1 : ℝ} (hα1 : α1 ≠ 0) :
    0 < coeffAY2Z k α1 0 := by
  simp only [coeffAY2Z_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Complex.zero_re, mul_zero, add_zero]
  positivity

/-- Inner biquadratic root amplitude `\eta_- = \sqrt{(-b - \sqrt{b^2 - 4ac}) / (2a)}` on the
center manifold (`\alpha_3 = 0`) for `y \to z` coupling. -/
noncomputable def etaY2ZMinus (k : Fin 9 → ℝ) (c2 α1 α2 e : ℝ) : ℝ :=
  let a := coeffAY2Z k α1 0
  let b := coeffBY2Z k α1 α2 0
  let c := centerCurveY2Z k c2 α1 α2 e
  Real.sqrt ((-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a))

theorem etaY2ZMinus_def (k : Fin 9 → ℝ) (c2 α1 α2 e : ℝ) :
    etaY2ZMinus k c2 α1 α2 e =
      let a := coeffAY2Z k α1 0
      let b := coeffBY2Z k α1 α2 0
      let c := centerCurveY2Z k c2 α1 α2 e
      Real.sqrt ((-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)) := by rfl

/-- Outer biquadratic root amplitude `\eta_+ = \sqrt{(-b + \sqrt{b^2 - 4ac}) / (2a)}` on the
center manifold (`\alpha_3 = 0`) for `y \to z` coupling. -/
noncomputable def etaY2ZPlus (k : Fin 9 → ℝ) (c2 α1 α2 e : ℝ) : ℝ :=
  let a := coeffAY2Z k α1 0
  let b := coeffBY2Z k α1 α2 0
  let c := centerCurveY2Z k c2 α1 α2 e
  Real.sqrt ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a))

theorem etaY2ZPlus_def (k : Fin 9 → ℝ) (c2 α1 α2 e : ℝ) :
    etaY2ZPlus k c2 α1 α2 e =
      let a := coeffAY2Z k α1 0
      let b := coeffBY2Z k α1 α2 0
      let c := centerCurveY2Z k c2 α1 α2 e
      Real.sqrt ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)) := by rfl

/-- General center-manifold root classification (`\alpha_3 = 0`, `\alpha_1 \neq 0`, `k_1 > 0`,
non-negative discriminant): `\Delta = 0` iff `\eta^2` equals one of the two quadratic roots. -/
theorem bifurcationDeltaY2Z_center_sq_iff {k : Fin 9 → ℝ} {c2 α1 α2 e : ℝ}
    (hk0 : 0 < k 0) (hα1 : α1 ≠ 0)
    (hdisc : 0 ≤ (coeffBY2Z k α1 α2 0) ^ 2 -
      4 * coeffAY2Z k α1 0 * centerCurveY2Z k c2 α1 α2 e) (η : ℝ) :
    bifurcationDeltaY2Z k c2 α1 α2 0 e η = 0 ↔
      η ^ 2 = (-coeffBY2Z k α1 α2 0 -
        Real.sqrt ((coeffBY2Z k α1 α2 0) ^ 2 -
          4 * coeffAY2Z k α1 0 * centerCurveY2Z k c2 α1 α2 e)) / (2 * coeffAY2Z k α1 0) ∨
      η ^ 2 = (-coeffBY2Z k α1 α2 0 +
        Real.sqrt ((coeffBY2Z k α1 α2 0) ^ 2 -
          4 * coeffAY2Z k α1 0 * centerCurveY2Z k c2 α1 α2 e)) / (2 * coeffAY2Z k α1 0) := by
  have ha : 0 < coeffAY2Z k α1 0 := coeffAY2Z_zero_pos hk0 hα1
  have h4 : η ^ 4 = (η ^ 2) ^ 2 := by ring
  rw [bifurcationDeltaY2Z_def, h4, ← centerCurveY2Z]
  exact quadratic_real_root_iff ha hdisc

/-- Whenever the radicand of `\eta_-` is non-negative (with `k_1 > 0`, `\alpha_1 \neq 0`), both
`+\eta_-` and `-\eta_-` solve the center-manifold bifurcation equation `\Delta = 0`. -/
theorem bifurcationDeltaY2Z_center_etaY2ZMinus {k : Fin 9 → ℝ} {c2 α1 α2 e : ℝ}
    (hk0 : 0 < k 0) (hα1 : α1 ≠ 0)
    (hdisc : 0 ≤ (coeffBY2Z k α1 α2 0) ^ 2 -
      4 * coeffAY2Z k α1 0 * centerCurveY2Z k c2 α1 α2 e)
    (hrad : 0 ≤ (-coeffBY2Z k α1 α2 0 -
      Real.sqrt ((coeffBY2Z k α1 α2 0) ^ 2 -
        4 * coeffAY2Z k α1 0 * centerCurveY2Z k c2 α1 α2 e)) / (2 * coeffAY2Z k α1 0)) :
    bifurcationDeltaY2Z k c2 α1 α2 0 e (etaY2ZMinus k c2 α1 α2 e) = 0 ∧
      bifurcationDeltaY2Z k c2 α1 α2 0 e (-etaY2ZMinus k c2 α1 α2 e) = 0 := by
  have hsq : (etaY2ZMinus k c2 α1 α2 e) ^ 2 =
      (-coeffBY2Z k α1 α2 0 -
        Real.sqrt ((coeffBY2Z k α1 α2 0) ^ 2 -
          4 * coeffAY2Z k α1 0 * centerCurveY2Z k c2 α1 α2 e)) / (2 * coeffAY2Z k α1 0) :=
    Real.sq_sqrt hrad
  have hpos : bifurcationDeltaY2Z k c2 α1 α2 0 e (etaY2ZMinus k c2 α1 α2 e) = 0 :=
    (bifurcationDeltaY2Z_center_sq_iff hk0 hα1 hdisc _).mpr (Or.inl hsq)
  exact ⟨hpos, by rw [bifurcationDeltaY2Z_neg_eta]; exact hpos⟩

/-- Critical planar Lyapunov amplitude `|\alpha_{1,\mathrm{cri}}| =
\sqrt{-(k_9 e^2 + (\nu_0^2 - \omega_0^2)/\kappa_1) / k_6}` (`\alpha_2 = \alpha_3 = 0`). -/
noncomputable def α1CriY2Z (k : Fin 9 → ℝ) (c2 e : ℝ) : ℝ :=
  Real.sqrt (-(k 8 * e ^ 2 + d0000Y2Z c2) / k 5)

theorem α1CriY2Z_def (k : Fin 9 → ℝ) (c2 e : ℝ) :
    α1CriY2Z k c2 e = Real.sqrt (-(k 8 * e ^ 2 + d0000Y2Z c2) / k 5) := by rfl

theorem α1CriY2Z_nonneg (k : Fin 9 → ℝ) (c2 e : ℝ) : 0 ≤ α1CriY2Z k c2 e :=
  Real.sqrt_nonneg _

theorem α1CriY2Z_pos_of_neg {k : Fin 9 → ℝ} {c2 e : ℝ} (hk5 : k 5 < 0)
    (hconst : 0 < k 8 * e ^ 2 + d0000Y2Z c2) : 0 < α1CriY2Z k c2 e := by
  rw [α1CriY2Z_def, Real.sqrt_pos]
  exact div_pos_of_neg_of_neg (neg_neg_of_pos hconst) hk5

theorem α1CriY2Z_sq_of_neg {k : Fin 9 → ℝ} {c2 e : ℝ} (hk5 : k 5 < 0)
    (hconst : 0 ≤ k 8 * e ^ 2 + d0000Y2Z c2) :
    (α1CriY2Z k c2 e) ^ 2 = -(k 8 * e ^ 2 + d0000Y2Z c2) / k 5 :=
  Real.sq_sqrt (div_nonneg_of_nonpos (neg_nonpos.mpr hconst) hk5.le)

theorem α1CriY2Z_pos_of_pos {k : Fin 9 → ℝ} {c2 e : ℝ} (hk5 : 0 < k 5)
    (hconst : k 8 * e ^ 2 + d0000Y2Z c2 < 0) : 0 < α1CriY2Z k c2 e := by
  rw [α1CriY2Z_def, Real.sqrt_pos]
  exact div_pos (neg_pos.mpr hconst) hk5

theorem α1CriY2Z_sq_of_pos {k : Fin 9 → ℝ} {c2 e : ℝ} (hk5 : 0 < k 5)
    (hconst : k 8 * e ^ 2 + d0000Y2Z c2 ≤ 0) :
    (α1CriY2Z k c2 e) ^ 2 = -(k 8 * e ^ 2 + d0000Y2Z c2) / k 5 :=
  Real.sq_sqrt (div_nonneg (neg_nonneg.mpr hconst) hk5.le)

/-- For `k_6 < 0` and `k_9 e^2 + d_{0000} \ge 0` (the physical regime for `1 < c_2` and small
eccentricity `e`, since `d_{0000} > 0`), `|\alpha_1| < |\alpha_{1,\mathrm{cri}}|` is equivalent to
strict positivity `c > 0` of the planar constant term (`\alpha_2 = \alpha_3 = 0`). -/
theorem centerCurveY2Z_planar_pos_iff {k : Fin 9 → ℝ} {c2 e : ℝ} (hk5 : k 5 < 0)
    (hconst : 0 ≤ k 8 * e ^ 2 + d0000Y2Z c2) (α1 : ℝ) :
    0 < centerCurveY2Z k c2 α1 0 e ↔ |α1| < α1CriY2Z k c2 e := by
  have hsq : (α1CriY2Z k c2 e) ^ 2 = -(k 8 * e ^ 2 + d0000Y2Z c2) / k 5 :=
    α1CriY2Z_sq_of_neg hk5 hconst
  rw [← abs_of_nonneg (α1CriY2Z_nonneg k c2 e), ← sq_lt_sq, hsq, centerCurveY2Z_def]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
  rw [lt_div_iff_of_neg hk5]
  constructor <;> intro hlt <;> linarith

/-- Explicit planar Lyapunov bifurcation theorem (`\alpha_2 = \alpha_3 = 0`, `k_1 > 0`, `k_3 < 0`,
`k_6 < 0`, `k_9 e^2 + d_{0000} \ge 0`): for `0 < |\alpha_1| < |\alpha_{1,\mathrm{cri}}|` and
positive discriminant, `0 < \eta_-` and `\eta = \pm \eta_-` form a pair of distinct non-zero
axial-orbit solutions bifurcating from the planar Lyapunov family. -/
theorem bifurcationDeltaY2Z_planar_etaY2ZMinus_sol {k : Fin 9 → ℝ} {c2 e α1 : ℝ}
    (hk0 : 0 < k 0) (hk2 : k 2 < 0) (hk5 : k 5 < 0)
    (hconst : 0 ≤ k 8 * e ^ 2 + d0000Y2Z c2)
    (hα1pos : 0 < |α1|) (hα1lt : |α1| < α1CriY2Z k c2 e)
    (hdisc : 0 < (k 2 * α1 ^ 2) ^ 2 - 4 * (k 0 * α1 ^ 2) * centerCurveY2Z k c2 α1 0 e) :
    0 < etaY2ZMinus k c2 α1 0 e ∧
      bifurcationDeltaY2Z k c2 α1 0 0 e (etaY2ZMinus k c2 α1 0 e) = 0 ∧
      bifurcationDeltaY2Z k c2 α1 0 0 e (-etaY2ZMinus k c2 α1 0 e) = 0 := by
  have hα1ne : α1 ≠ 0 := abs_pos.mp hα1pos
  have ha : 0 < coeffAY2Z k α1 0 := coeffAY2Z_zero_pos hk0 hα1ne
  have hb : coeffBY2Z k α1 0 0 < 0 := by
    simp only [coeffBY2Z_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero, Complex.zero_re]
    exact mul_neg_of_neg_of_pos hk2 (sq_pos_of_ne_zero hα1ne)
  have hc : 0 < centerCurveY2Z k c2 α1 0 e :=
    (centerCurveY2Z_planar_pos_iff hk5 hconst α1).mpr hα1lt
  have hdisc' : 0 < (coeffBY2Z k α1 0 0) ^ 2 -
      4 * coeffAY2Z k α1 0 * centerCurveY2Z k c2 α1 0 e := by
    simpa [coeffAY2Z_def, coeffBY2Z_def] using hdisc
  have hsqrt_lt : Real.sqrt ((coeffBY2Z k α1 0 0) ^ 2 -
      4 * coeffAY2Z k α1 0 * centerCurveY2Z k c2 α1 0 e) < -coeffBY2Z k α1 0 0 := by
    rw [← Real.sqrt_sq (neg_nonneg.mpr hb.le)]
    exact Real.sqrt_lt_sqrt hdisc'.le (by nlinarith)
  have hrad : 0 < (-coeffBY2Z k α1 0 0 -
      Real.sqrt ((coeffBY2Z k α1 0 0) ^ 2 -
        4 * coeffAY2Z k α1 0 * centerCurveY2Z k c2 α1 0 e)) / (2 * coeffAY2Z k α1 0) :=
    div_pos (sub_pos.mpr hsqrt_lt) (mul_pos two_pos ha)
  obtain ⟨hpos, hneg⟩ := bifurcationDeltaY2Z_center_etaY2ZMinus hk0 hα1ne hdisc'.le hrad.le
  exact ⟨Real.sqrt_pos.mpr hrad, hpos, hneg⟩

/-- Complete classification of all four biquadratic roots `\eta = \pm \eta_-, \pm \eta_+` along
the planar Lyapunov family (`\alpha_2 = \alpha_3 = 0`) when
`0 < |\alpha_1| < |\alpha_{1,\mathrm{cri}}|` and the discriminant is positive (`k_1 > 0`,
`k_3 < 0`, `k_6 < 0`). -/
theorem bifurcationDeltaY2Z_planar_eq_zero_iff {k : Fin 9 → ℝ} {c2 e α1 : ℝ}
    (hk0 : 0 < k 0) (hk2 : k 2 < 0) (hk5 : k 5 < 0)
    (hconst : 0 ≤ k 8 * e ^ 2 + d0000Y2Z c2)
    (hα1pos : 0 < |α1|) (hα1lt : |α1| < α1CriY2Z k c2 e)
    (hdisc : 0 < (k 2 * α1 ^ 2) ^ 2 - 4 * (k 0 * α1 ^ 2) * centerCurveY2Z k c2 α1 0 e) (η : ℝ) :
    bifurcationDeltaY2Z k c2 α1 0 0 e η = 0 ↔
      η = etaY2ZMinus k c2 α1 0 e ∨ η = -etaY2ZMinus k c2 α1 0 e ∨
        η = etaY2ZPlus k c2 α1 0 e ∨ η = -etaY2ZPlus k c2 α1 0 e := by
  have hα1ne : α1 ≠ 0 := abs_pos.mp hα1pos
  have ha : 0 < coeffAY2Z k α1 0 := coeffAY2Z_zero_pos hk0 hα1ne
  have hb : coeffBY2Z k α1 0 0 < 0 := by
    simp only [coeffBY2Z_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero, Complex.zero_re]
    exact mul_neg_of_neg_of_pos hk2 (sq_pos_of_ne_zero hα1ne)
  have hc : 0 < centerCurveY2Z k c2 α1 0 e :=
    (centerCurveY2Z_planar_pos_iff hk5 hconst α1).mpr hα1lt
  have hdisc' : 0 < (coeffBY2Z k α1 0 0) ^ 2 -
      4 * coeffAY2Z k α1 0 * centerCurveY2Z k c2 α1 0 e := by
    simpa [coeffAY2Z_def, coeffBY2Z_def] using hdisc
  have hsqrt_lt : Real.sqrt ((coeffBY2Z k α1 0 0) ^ 2 -
      4 * coeffAY2Z k α1 0 * centerCurveY2Z k c2 α1 0 e) < -coeffBY2Z k α1 0 0 := by
    rw [← Real.sqrt_sq (neg_nonneg.mpr hb.le)]
    exact Real.sqrt_lt_sqrt hdisc'.le (by nlinarith)
  have hr1 : 0 ≤ (-coeffBY2Z k α1 0 0 -
      Real.sqrt ((coeffBY2Z k α1 0 0) ^ 2 -
        4 * coeffAY2Z k α1 0 * centerCurveY2Z k c2 α1 0 e)) / (2 * coeffAY2Z k α1 0) :=
    (div_pos (sub_pos.mpr hsqrt_lt) (mul_pos two_pos ha)).le
  have hr2 : 0 ≤ (-coeffBY2Z k α1 0 0 +
      Real.sqrt ((coeffBY2Z k α1 0 0) ^ 2 -
        4 * coeffAY2Z k α1 0 * centerCurveY2Z k c2 α1 0 e)) / (2 * coeffAY2Z k α1 0) :=
    div_nonneg (by linarith [Real.sqrt_nonneg ((coeffBY2Z k α1 0 0) ^ 2 -
      4 * coeffAY2Z k α1 0 * centerCurveY2Z k c2 α1 0 e)]) (mul_pos two_pos ha).le
  rw [bifurcationDeltaY2Z_center_sq_iff hk0 hα1ne hdisc'.le,
    sq_eq_iff_eq_sqrt_or_neg_sqrt hr1, sq_eq_iff_eq_sqrt_or_neg_sqrt hr2,
    etaY2ZMinus_def, etaY2ZPlus_def, or_assoc]

/-- Pitchfork bifurcation at `|\alpha_1| = |\alpha_{1,\mathrm{cri}}|` along the planar Lyapunov
family (`\alpha_2 = \alpha_3 = 0`, `k_6 < 0`, `k_9 e^2 + d_{0000} > 0`): `\alpha_1` is a formal
`Bifurcation.IsBifurcationPoint` of `\eta \Delta(\alpha_1, \eta) = 0` from `\eta = 0`. -/
theorem isBifurcationPoint_bifurcationEqY2Z_planar {k : Fin 9 → ℝ} {c2 e α1₀ : ℝ}
    (hk5 : k 5 < 0) (hconst : 0 < k 8 * e ^ 2 + d0000Y2Z c2)
    (hα1₀ : |α1₀| = α1CriY2Z k c2 e) :
    Bifurcation.IsBifurcationPoint
      (fun p : ℝ × ℝ ↦ bifurcationEqY2Z k c2 p.1 0 0 e p.2) α1₀ := by
  set sgn : ℝ := if 0 ≤ α1₀ then 1 else -1
  have hsgn_mul : sgn * α1CriY2Z k c2 e = α1₀ := by
    rcases le_or_gt 0 α1₀ with hge | hlt
    · simp [sgn, hge, ← hα1₀, abs_of_nonneg hge]
    · simp [sgn, not_le.mpr hlt, ← hα1₀, abs_of_neg hlt]
  have hsgn_sq : sgn ^ 2 = 1 := by
    by_cases hge : 0 ≤ α1₀ <;> simp [sgn, hge]
  let denom : ℝ → ℝ := fun s ↦ -k 5 - k 2 * s ^ 2 - k 0 * s ^ 4
  let μ : ℝ → ℝ := fun s ↦ sgn * α1CriY2Z k c2 e * Real.sqrt (-k 5 / denom s)
  have hden0 : 0 < denom 0 := by simp [denom, hk5]
  have hden_cont : Continuous denom := by
    dsimp only [denom]; fun_prop
  refine Bifurcation.IsBifurcationPoint.of_real_curve (μ := μ) (x := fun s ↦ s)
    (by simp) ?_ continuousAt_id ?_ rfl ?_
  · have hdiv_cont : ContinuousAt (fun s ↦ -k 5 / denom s) 0 :=
      continuousAt_const.div hden_cont.continuousAt hden0.ne'
    exact ContinuousAt.mul continuousAt_const hdiv_cont.sqrt
  · simp [μ, denom, hk5.ne, hsgn_mul]
  · filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hden_cont.continuousAt.eventually (lt_mem_nhds hden0))] with s hs hpos
    refine ⟨?_, hs⟩
    rw [bifurcationEqY2Z_def, mul_eq_zero]
    right
    have hμsq : (μ s) ^ 2 = (k 8 * e ^ 2 + d0000Y2Z c2) / denom s := by
      dsimp only [μ]
      rw [mul_pow, mul_pow, hsgn_sq, one_mul, α1CriY2Z_sq_of_neg hk5 hconst.le,
        Real.sq_sqrt (div_nonneg (neg_pos.mpr hk5).le hpos.le)]
      field_simp [hk5.ne, hpos.ne']
    rw [bifurcationDeltaY2Z_center_eq, centerCurveY2Z_def]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
    have hsum : -(denom s) * (μ s) ^ 2 + k 8 * e ^ 2 + d0000Y2Z c2 = 0 := by
      rw [hμsq]; field_simp [hpos.ne']; ring
    dsimp only [denom] at hsum
    linarith

/-- Companion planar Lyapunov bifurcation theorem in the regime `k_1 > 0`, `k_6 > 0`,
`k_9 e^2 + d_{0000} < 0`: for `0 < |\alpha_1| < |\alpha_{1,\mathrm{cri}}|`, the outer root
`\eta = \pm \eta_+` yields the pair of non-zero bifurcated branches meeting `\eta = 0` at
`|\alpha_1| = |\alpha_{1,\mathrm{cri}}|`. -/
theorem bifurcationDeltaY2Z_planar_pos_k5_sol {k : Fin 9 → ℝ} {c2 e α1 : ℝ}
    (hk0 : 0 < k 0) (hk5 : 0 < k 5) (hconst : k 8 * e ^ 2 + d0000Y2Z c2 < 0)
    (hα1pos : 0 < |α1|) (hα1lt : |α1| < α1CriY2Z k c2 e) :
    0 < etaY2ZPlus k c2 α1 0 e ∧
      bifurcationDeltaY2Z k c2 α1 0 0 e (etaY2ZPlus k c2 α1 0 e) = 0 ∧
      bifurcationDeltaY2Z k c2 α1 0 0 e (-etaY2ZPlus k c2 α1 0 e) = 0 := by
  have hα1ne : α1 ≠ 0 := abs_pos.mp hα1pos
  have ha : 0 < coeffAY2Z k α1 0 := coeffAY2Z_zero_pos hk0 hα1ne
  have hc : centerCurveY2Z k c2 α1 0 e < 0 := by
    have hsq : α1 ^ 2 < (α1CriY2Z k c2 e) ^ 2 := by
      rw [← sq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg α1]) hα1lt
    rw [α1CriY2Z_sq_of_pos hk5 hconst.le, lt_div_iff₀ hk5] at hsq
    rw [centerCurveY2Z_def]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
    linarith
  have hdisc : 0 < (coeffBY2Z k α1 0 0) ^ 2 -
      4 * coeffAY2Z k α1 0 * centerCurveY2Z k c2 α1 0 e := by
    nlinarith [sq_nonneg (coeffBY2Z k α1 0 0)]
  have hsqrt_gt : |coeffBY2Z k α1 0 0| <
      Real.sqrt ((coeffBY2Z k α1 0 0) ^ 2 -
        4 * coeffAY2Z k α1 0 * centerCurveY2Z k c2 α1 0 e) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  have hnum : 0 < -coeffBY2Z k α1 0 0 +
      Real.sqrt ((coeffBY2Z k α1 0 0) ^ 2 -
        4 * coeffAY2Z k α1 0 * centerCurveY2Z k c2 α1 0 e) := by
    have hle : coeffBY2Z k α1 0 0 ≤ |coeffBY2Z k α1 0 0| := le_abs_self _
    linarith
  have hrad : 0 < (-coeffBY2Z k α1 0 0 +
      Real.sqrt ((coeffBY2Z k α1 0 0) ^ 2 -
        4 * coeffAY2Z k α1 0 * centerCurveY2Z k c2 α1 0 e)) / (2 * coeffAY2Z k α1 0) :=
    div_pos hnum (mul_pos two_pos ha)
  have hsq : (etaY2ZPlus k c2 α1 0 e) ^ 2 =
      (-coeffBY2Z k α1 0 0 +
        Real.sqrt ((coeffBY2Z k α1 0 0) ^ 2 -
          4 * coeffAY2Z k α1 0 * centerCurveY2Z k c2 α1 0 e)) / (2 * coeffAY2Z k α1 0) :=
    Real.sq_sqrt hrad.le
  have hpos : bifurcationDeltaY2Z k c2 α1 0 0 e (etaY2ZPlus k c2 α1 0 e) = 0 :=
    (bifurcationDeltaY2Z_center_sq_iff hk0 hα1ne hdisc.le _).mpr (Or.inr hsq)
  exact ⟨Real.sqrt_pos.mpr hrad, hpos, by rw [bifurcationDeltaY2Z_neg_eta]; exact hpos⟩

/-- Companion pitchfork bifurcation theorem at `|\alpha_1| = |\alpha_{1,\mathrm{cri}}|` when
`k_6 > 0` and `k_9 e^2 + d_{0000} < 0`. -/
theorem isBifurcationPoint_bifurcationEqY2Z_planar_pos_k5 {k : Fin 9 → ℝ} {c2 e α1₀ : ℝ}
    (hk5 : 0 < k 5) (hconst : k 8 * e ^ 2 + d0000Y2Z c2 < 0)
    (hα1₀ : |α1₀| = α1CriY2Z k c2 e) :
    Bifurcation.IsBifurcationPoint
      (fun p : ℝ × ℝ ↦ bifurcationEqY2Z k c2 p.1 0 0 e p.2) α1₀ := by
  set sgn : ℝ := if 0 ≤ α1₀ then 1 else -1
  have hsgn_mul : sgn * α1CriY2Z k c2 e = α1₀ := by
    rcases le_or_gt 0 α1₀ with hge | hlt
    · simp [sgn, hge, ← hα1₀, abs_of_nonneg hge]
    · simp [sgn, not_le.mpr hlt, ← hα1₀, abs_of_neg hlt]
  have hsgn_sq : sgn ^ 2 = 1 := by
    by_cases hge : 0 ≤ α1₀ <;> simp [sgn, hge]
  let denom : ℝ → ℝ := fun s ↦ k 5 + k 2 * s ^ 2 + k 0 * s ^ 4
  let μ : ℝ → ℝ := fun s ↦ sgn * α1CriY2Z k c2 e * Real.sqrt (k 5 / denom s)
  have hden0 : 0 < denom 0 := by simp [denom, hk5]
  have hden_cont : Continuous denom := by
    dsimp only [denom]; fun_prop
  refine Bifurcation.IsBifurcationPoint.of_real_curve (μ := μ) (x := fun s ↦ s)
    (by simp) ?_ continuousAt_id ?_ rfl ?_
  · have hdiv_cont : ContinuousAt (fun s ↦ k 5 / denom s) 0 :=
      continuousAt_const.div hden_cont.continuousAt hden0.ne'
    exact ContinuousAt.mul continuousAt_const hdiv_cont.sqrt
  · simp [μ, denom, hk5.ne', hsgn_mul]
  · filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hden_cont.continuousAt.eventually (lt_mem_nhds hden0))] with s hs hpos
    refine ⟨?_, hs⟩
    rw [bifurcationEqY2Z_def, mul_eq_zero]
    right
    have hμsq : (μ s) ^ 2 = -(k 8 * e ^ 2 + d0000Y2Z c2) / denom s := by
      dsimp only [μ]
      rw [mul_pow, mul_pow, hsgn_sq, one_mul, α1CriY2Z_sq_of_pos hk5 hconst.le,
        Real.sq_sqrt (div_nonneg hk5.le hpos.le)]
      field_simp [hk5.ne', hpos.ne']
    rw [bifurcationDeltaY2Z_center_eq, centerCurveY2Z_def]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
    have hsum : denom s * (μ s) ^ 2 + k 8 * e ^ 2 + d0000Y2Z c2 = 0 := by
      rw [hμsq]; field_simp [hpos.ne']; ring
    dsimp only [denom] at hsum
    linarith

/-- Symmetry breaking (`S_2`), composed symmetry preservation (`S_3`), and branch exchange
(`S_1` and `S_2`) on the bifurcated planar Lyapunov branches (`\alpha_2 = \alpha_3 = 0`) for
`1 < c_2` and `0 < |\alpha_1| < |\alpha_{1,\mathrm{cri}}|`. -/
theorem not_isSymS2Traj_modLinearY2Z_bifurcated {k : Fin 9 → ℝ} {c2 e α1 : ℝ} (hc2 : 1 < c2)
    (hk0 : 0 < k 0) (hk2 : k 2 < 0) (hk5 : k 5 < 0)
    (hconst : 0 ≤ k 8 * e ^ 2 + d0000Y2Z c2)
    (hα1pos : 0 < |α1|) (hα1lt : |α1| < α1CriY2Z k c2 e)
    (hdisc : 0 < (k 2 * α1 ^ 2) ^ 2 - 4 * (k 0 * α1 ^ 2) * centerCurveY2Z k c2 α1 0 e) :
    let η₀ := etaY2ZMinus k c2 α1 0 e
    ¬ IsSymS2Traj (modLinearY2ZX c2 α1 0 0 0) (modLinearY2ZY c2 α1 0 0 0)
        (modLinearY2ZZ c2 α1 0 0 0 ((Real.pi : ℂ) / 2) 0 η₀) ∧
      ¬ IsSymS2Traj (modLinearY2ZX c2 α1 0 0 0) (modLinearY2ZY c2 α1 0 0 0)
        (modLinearY2ZZ c2 α1 0 0 0 ((Real.pi : ℂ) / 2) 0 (-η₀)) ∧
      IsSymS3Traj (modLinearY2ZX c2 α1 0 0 0) (modLinearY2ZY c2 α1 0 0 0)
        (modLinearY2ZZ c2 α1 0 0 0 ((Real.pi : ℂ) / 2) 0 η₀) ∧
      symS2Traj (modLinearY2ZX c2 α1 0 0 0) (modLinearY2ZY c2 α1 0 0 0)
        (modLinearY2ZZ c2 α1 0 0 0 ((Real.pi : ℂ) / 2) 0 η₀) =
        (modLinearY2ZX c2 α1 0 0 0, modLinearY2ZY c2 α1 0 0 0,
          modLinearY2ZZ c2 α1 0 0 0 ((Real.pi : ℂ) / 2) 0 (-η₀)) := by
  have hα1c : (α1 : ℂ) ≠ 0 := by exact_mod_cast abs_pos.mp hα1pos
  have hηpos : 0 < etaY2ZMinus k c2 α1 0 e :=
    (bifurcationDeltaY2Z_planar_etaY2ZMinus_sol hk0 hk2 hk5 hconst hα1pos hα1lt hdisc).1
  refine ⟨?_, ?_, isSymS3Traj_modLinearY2Z_planar c2 α1 0 ((Real.pi : ℂ) / 2) _,
    symS2Traj_modLinearY2Z_neg_eta c2 α1 0 0 _⟩
  · rw [isSymS2Traj_modLinearY2Z_iff hc2 (Or.inl hα1c)]; exact hηpos.ne'
  · rw [isSymS2Traj_modLinearY2Z_iff hc2 (Or.inl hα1c)]; exact neg_ne_zero.mpr hηpos.ne'

end Papers.arxiv_2503_17838
