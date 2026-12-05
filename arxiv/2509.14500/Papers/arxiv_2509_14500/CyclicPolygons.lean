module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Coyle, Nilima Nigam, "The whys and
   hows of conditioning of DG plane wave Trefftz methods: a single element", arXiv:2509.14500v1,
   https://arxiv.org/abs/2509.14500. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Toeplitz.Basic
public import Papers.arxiv_2509_14500.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.LeftRightNhds
import Papers.arxiv_2509_14500.BesselAndCirculant

/-!
# Plane-Wave Mass Matrices on Cyclic and Regular Polygons

Formalization of the polygonal boundary carriers, polar chord-to-edge integral representation,
and sharp non-Toeplitz characterization of mass matrices on cyclic and regular polygons from
Section 4.1 of Joseph Coyle and Nilima Nigam, *"The whys and hows of conditioning of DG plane
wave Trefftz methods: a single element"*, `arXiv:2509.14500v1`, under standard Lean axioms.

## Main declarations

- **Polygonal and cyclic-polygon boundaries and polar integral representation**:
  `polygonBoundary`, `CyclicPolygon`, `CyclicPolygon.nextAngle`, `CyclicPolygon.vertex`,
  `CyclicPolygon.boundary`, `cyclicMassMatrix`, `regularPolygon`, `regMassMatrix`,
  `CyclicPolygon.edgeRadius`, `CyclicPolygon.edgeArcLength`, `CyclicPolygon.edgeRadius_pos_on`,
  `CyclicPolygon.curveSpeed_polarVec_edgeRadius`, `cyclicMassMatrix_apply`,
  `isHermitian_cyclicMassMatrix`.
- **Sharp Toeplitz and circulant structure of polygonal mass matrices**:
  `regMassMatrix_isCirculant_of_dvd`, `regMassMatrix_isToeplitz_of_dvd`,
  `cyclicMassMatrix_isToeplitz_of_le_two`, `regMassMatrix_four_eight_not_isToeplitz`.

## Source correspondence

- `CoyleNigamArxiv_2025.tex`, Section 4.1 (`\label{eq:g}`,
  Lemma 4.1, lines 737–801): all declarations above.

## Formalization Notes

- Lemma 4.1 (`CoyleNigamArxiv_2025.tex`, lines 791–800) asserts without qualification on `p` or
  `L` that the mass matrix on a cyclic or regular polygon is not Toeplitz and hence not circulant.
  Whenever `p ∣ L`, `regMassMatrix` is in fact circulant and Toeplitz for all `κ`
  (`regMassMatrix_isCirculant_of_dvd`), and whenever `p ≤ 2`, `cyclicMassMatrix` is Toeplitz on
  every cyclic polygon (`cyclicMassMatrix_isToeplitz_of_le_two`). Conversely, for all `3 ≤ L` and
  `3 ≤ p` with `¬ (p ∣ L)`, `regMassMatrix` is neither Toeplitz nor circulant for all sufficiently
  small `κ > 0` (`regMassMatrix_not_isToeplitz_eventually`), with an explicit closed-form witness
  at `L = 4`, `p = 8`, `h = 1`, `κ = π` (`regMassMatrix_four_eight_not_isToeplitz`).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_14500

open Complex InnerProductSpace MeasureTheory
open scoped BigOperators ComplexConjugate Matrix Matrix.Norms.Frobenius RealInnerProductSpace

/-! ### 1. Polygonal and Cyclic-Polygon Boundaries and Polar Integral Representation -/

/-- Counterclockwise piecewise-linear boundary of a polygon with ordered vertices `v : Fin L → ℝ²`,
parameterizing each straight edge on `[0, 1]` (`[]` when `L = 0`). -/
def polygonBoundary {L : ℕ} (v : Fin L → EuclideanSpace ℝ (Fin 2)) : List BoundaryArc :=
  if hL : 0 < L then
    List.ofFn fun j : Fin L ↦
      ⟨0, 1, zero_lt_one,
        fun s ↦ (1 - s) • v j + s • v ⟨(j.1 + 1) % L, Nat.mod_lt _ hL⟩⟩
  else []

/-- Definitional expansion of `polygonBoundary`. -/
theorem polygonBoundary_def {L : ℕ} (v : Fin L → EuclideanSpace ℝ (Fin 2)) :
    polygonBoundary v =
      if hL : 0 < L then
        List.ofFn fun j : Fin L ↦
          ⟨0, 1, zero_lt_one,
            fun s ↦ (1 - s) • v j + s • v ⟨(j.1 + 1) % L, Nat.mod_lt _ hL⟩⟩
      else [] := by rfl

private lemma curveSpeed_segment (v₀ v₁ : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    curveSpeed (fun u ↦ (1 - u) • v₀ + u • v₁) s = ‖v₁ - v₀‖ := by
  have hd (i : Fin 2) :
      deriv (fun u : ℝ ↦ ((1 - u) • v₀ + u • v₁).ofLp i) s = v₁.ofLp i - v₀.ofLp i := by
    have hfun : (fun u : ℝ ↦ ((1 - u) • v₀ + u • v₁).ofLp i) =
        fun u : ℝ ↦ (1 - u) * v₀.ofLp i + u * v₁.ofLp i := by ext u; simp
    have hderiv : HasDerivAt (fun u : ℝ ↦ (1 - u) * v₀.ofLp i + u * v₁.ofLp i)
        ((0 - 1) * v₀.ofLp i + 1 * v₁.ofLp i) s :=
      (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const (v₀.ofLp i)).add
        ((hasDerivAt_id s).mul_const (v₁.ofLp i))
    rw [hfun, hderiv.deriv]; ring
  rw [curveSpeed_def, hd 0, hd 1, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma boundaryLineIntegral_polygonBoundary {L : ℕ} (hL : 0 < L)
    (v : Fin L → EuclideanSpace ℝ (Fin 2)) (g : EuclideanSpace ℝ (Fin 2) → ℂ) :
    boundaryLineIntegral (polygonBoundary v) (fun x _ ↦ g x) =
      ∑ j : Fin L, ∫ s in (0 : ℝ)..1,
        g ((1 - s) • v j + s • v ⟨(j.1 + 1) % L, Nat.mod_lt _ hL⟩) *
          (‖v ⟨(j.1 + 1) % L, Nat.mod_lt _ hL⟩ - v j‖ : ℂ) := by
  rw [boundaryLineIntegral_def, polygonBoundary_def]
  simp only [hL, ↓reduceDIte, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
  exact Finset.sum_congr rfl fun j _ ↦
    intervalIntegral.integral_congr fun s _ ↦ by rw [curveSpeed_segment]

/-- An `L`-sided cyclic polygon inscribed in the origin-centered circle of radius `h > 0`, with
strictly increasing vertex angles `0 ≤ θ_0 < ⋯ < θ_{L-1} < 2π` and each angular step `< π`. -/
structure CyclicPolygon (L : ℕ) where
  /-- Circumradius `h` of the cyclic polygon. -/
  h : ℝ
  /-- Strict positivity `0 < h` of the circumradius. -/
  h_pos : 0 < h
  /-- Nondegeneracy `3 ≤ L` of the number of polygon sides. -/
  three_le : 3 ≤ L
  /-- Strictly increasing polar angles `θ : Fin L → [0, 2π)` of the vertices. -/
  θ : Fin L → ℝ
  /-- Nonnegativity `0 ≤ θ_j` of all vertex angles. -/
  θ_nonneg : ∀ j, 0 ≤ θ j
  /-- Upper bound `θ_j < 2π` on all vertex angles. -/
  θ_lt_two_pi : ∀ j, θ j < 2 * Real.pi
  /-- Strict monotonicity `θ_0 < θ_1 < ⋯ < θ_{L-1}`. -/
  θ_strictMono : StrictMono θ
  /-- Every consecutive angular increment (including wraparound to `θ_0 + 2π`) is `< π`. -/
  angle_step_lt_pi : ∀ j : Fin L,
    (if hlast : j.1 + 1 < L then θ ⟨j.1 + 1, hlast⟩
      else θ ⟨0, Nat.lt_of_lt_of_le (by decide) three_le⟩ + 2 * Real.pi) - θ j < Real.pi

/-- Upper angular endpoint $\theta_{j+1}$ of the `j`-th edge of `P`, wrapping around to
$\theta_0 + 2\pi$ when `j = L - 1`. -/
def CyclicPolygon.nextAngle {L : ℕ} (P : CyclicPolygon L) (j : Fin L) : ℝ :=
  if hlast : j.1 + 1 < L then P.θ ⟨j.1 + 1, hlast⟩
  else P.θ ⟨0, Nat.lt_of_lt_of_le (by decide) P.three_le⟩ + 2 * Real.pi

/-- Definitional expansion of `CyclicPolygon.nextAngle`. -/
theorem CyclicPolygon.nextAngle_def {L : ℕ} (P : CyclicPolygon L) (j : Fin L) :
    P.nextAngle j =
      if hlast : j.1 + 1 < L then P.θ ⟨j.1 + 1, hlast⟩
      else P.θ ⟨0, Nat.lt_of_lt_of_le (by decide) P.three_le⟩ + 2 * Real.pi := by rfl

/-- Strict angular ordering `P.θ j < P.nextAngle j` on every edge of a cyclic polygon. -/
theorem CyclicPolygon.θ_lt_nextAngle {L : ℕ} (P : CyclicPolygon L) (j : Fin L) :
    P.θ j < P.nextAngle j := by
  rw [CyclicPolygon.nextAngle_def]
  split_ifs with hlast
  · exact P.θ_strictMono (Fin.lt_def.mpr (Nat.lt_succ_self j.1))
  · linarith [P.θ_lt_two_pi j, P.θ_nonneg ⟨0, Nat.lt_of_lt_of_le (by decide) P.three_le⟩]

/-- Every edge of `P` subtends a central angle strictly smaller than `π`. -/
theorem CyclicPolygon.nextAngle_sub_θ_lt_pi {L : ℕ} (P : CyclicPolygon L) (j : Fin L) :
    P.nextAngle j - P.θ j < Real.pi := P.angle_step_lt_pi j

/-- The `j`-th vertex $\mathbf{x}_j = h(\cos \theta_j, \sin \theta_j)$ of a cyclic polygon `P`. -/
def CyclicPolygon.vertex {L : ℕ} (P : CyclicPolygon L) (j : Fin L) : EuclideanSpace ℝ (Fin 2) :=
  polarVec P.h (P.θ j)

/-- Unapplied definitional expansion of `CyclicPolygon.vertex`. -/
theorem CyclicPolygon.vertex_def {L : ℕ} (P : CyclicPolygon L) :
    P.vertex = fun j ↦ polarVec P.h (P.θ j) := by rfl

/-- Pointwise evaluation of `CyclicPolygon.vertex`. -/
@[simp]
theorem CyclicPolygon.vertex_apply {L : ℕ} (P : CyclicPolygon L) (j : Fin L) :
    P.vertex j = polarVec P.h (P.θ j) := by rfl

/-- Counterclockwise polygonal boundary $\partial K$ of a cyclic polygon `P`. -/
def CyclicPolygon.boundary {L : ℕ} (P : CyclicPolygon L) : List BoundaryArc :=
  polygonBoundary P.vertex

/-- Definitional expansion of `CyclicPolygon.boundary`. -/
theorem CyclicPolygon.boundary_def {L : ℕ} (P : CyclicPolygon L) :
    P.boundary = polygonBoundary P.vertex := by rfl

/-- Single-element plane-wave mass matrix $\mathtt{M}^{\mathrm{cyclic}}$ on a cyclic polygon `P`. -/
def cyclicMassMatrix {L : ℕ} (P : CyclicPolygon L) (κ : ℝ) (p : ℕ) : Matrix (Fin p) (Fin p) ℂ :=
  massMatrix P.boundary κ 0 (evenDirFin p)

/-- Definitional expansion of `cyclicMassMatrix`. -/
theorem cyclicMassMatrix_def {L : ℕ} (P : CyclicPolygon L) (κ : ℝ) (p : ℕ) :
    cyclicMassMatrix P κ p = massMatrix P.boundary κ 0 (evenDirFin p) := by rfl

/-- Regular `L`-gon inscribed in the origin-centered circle of radius `h > 0`, with equally spaced
vertex angles $\theta_j = \frac{2\pi j}{L}$. -/
def regularPolygon (h : ℝ) (hh : 0 < h) (L : ℕ) (hL : 3 ≤ L) : CyclicPolygon L where
  h := h
  h_pos := hh
  three_le := hL
  θ j := 2 * Real.pi * (j.1 : ℝ) / (L : ℝ)
  θ_nonneg _ := by positivity
  θ_lt_two_pi j := by
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_lt_iff₀ hLpos]
    nlinarith [Real.pi_pos, show (j.1 : ℝ) < (L : ℝ) from Nat.cast_lt.mpr j.isLt]
  θ_strictMono i j hij := by
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    exact div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hij) Real.two_pi_pos) hLpos
  angle_step_lt_pi j := by
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hL3 : (3 : ℝ) ≤ (L : ℝ) := Nat.ofNat_le_cast.mpr hL
    split_ifs with hlast
    · have hsub : 2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) / (L : ℝ) -
          2 * Real.pi * (j.1 : ℝ) / (L : ℝ) = 2 * Real.pi / (L : ℝ) := by push_cast; ring
      rw [hsub, div_lt_iff₀ hLpos]; nlinarith [Real.pi_pos]
    · have hjR : (j.1 : ℝ) = (L : ℝ) - 1 := by
        have hc : ((j.1 + 1 : ℕ) : ℝ) = (L : ℝ) := by exact_mod_cast (by omega : j.1 + 1 = L)
        push_cast at hc; linarith
      have hsub : (2 * Real.pi * ((0 : ℕ) : ℝ) / (L : ℝ) + 2 * Real.pi) -
          2 * Real.pi * (j.1 : ℝ) / (L : ℝ) = 2 * Real.pi / (L : ℝ) := by
        rw [hjR]; field_simp [hLpos.ne']; ring
      rw [hsub, div_lt_iff₀ hLpos]; nlinarith [Real.pi_pos]

/-- Circumradius of `regularPolygon`. -/
@[simp]
theorem regularPolygon_h (h : ℝ) (hh : 0 < h) (L : ℕ) (hL : 3 ≤ L) :
    (regularPolygon h hh L hL).h = h := by rfl

/-- Vertex angle formula $\theta_j = \frac{2\pi j}{L}$ for `regularPolygon`. -/
@[simp]
theorem regularPolygon_θ (h : ℝ) (hh : 0 < h) (L : ℕ) (hL : 3 ≤ L) (j : Fin L) :
    (regularPolygon h hh L hL).θ j = 2 * Real.pi * (j.1 : ℝ) / (L : ℝ) := by rfl

/-- Next-angle formula $\theta_{j+1} = \frac{2\pi (j + 1)}{L}$ for `regularPolygon`. -/
@[simp]
theorem regularPolygon_nextAngle (h : ℝ) (hh : 0 < h) (L : ℕ) (hL : 3 ≤ L) (j : Fin L) :
    (regularPolygon h hh L hL).nextAngle j = 2 * Real.pi * ((j.1 : ℝ) + 1) / (L : ℝ) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [CyclicPolygon.nextAngle_def]
  split_ifs with hlast
  · simp [Nat.cast_add]
  · have hjR : (j.1 : ℝ) + 1 = (L : ℝ) := by exact_mod_cast (by omega : j.1 + 1 = L)
    simp only [regularPolygon_θ, Nat.cast_zero, mul_zero, zero_div, zero_add, hjR]
    field_simp [hLpos.ne']

/-- Single-element plane-wave mass matrix $\mathtt{M}^{\mathrm{reg}}$ on the regular `L`-gon of
circumradius `h > 0`. -/
def regMassMatrix (h : ℝ) (hh : 0 < h) (L : ℕ) (hL : 3 ≤ L) (κ : ℝ) (p : ℕ) :
    Matrix (Fin p) (Fin p) ℂ :=
  cyclicMassMatrix (regularPolygon h hh L hL) κ p

/-- Definitional expansion of `regMassMatrix`. -/
theorem regMassMatrix_def (h : ℝ) (hh : 0 < h) (L : ℕ) (hL : 3 ≤ L) (κ : ℝ) (p : ℕ) :
    regMassMatrix h hh L hL κ p = cyclicMassMatrix (regularPolygon h hh L hL) κ p := by rfl

/-- Polar radial coordinate $r_j(t) = h \cos(\frac{\theta_{j+1} - \theta_j}{2})
\sec(\frac{\theta_{j+1} + \theta_j}{2} - t)$ along the `j`-th edge of `P`. -/
def CyclicPolygon.edgeRadius {L : ℕ} (P : CyclicPolygon L) (j : Fin L) (t : ℝ) : ℝ :=
  P.h * Real.cos ((P.nextAngle j - P.θ j) / 2) /
    Real.cos ((P.nextAngle j + P.θ j) / 2 - t)

/-- Definitional expansion of `CyclicPolygon.edgeRadius`. -/
theorem CyclicPolygon.edgeRadius_def {L : ℕ} (P : CyclicPolygon L) (j : Fin L) (t : ℝ) :
    P.edgeRadius j t =
      P.h * Real.cos ((P.nextAngle j - P.θ j) / 2) /
        Real.cos ((P.nextAngle j + P.θ j) / 2 - t) := by rfl

/-- Polar arc-length density $g_j(t) = h |\cos(\frac{\theta_{j+1} - \theta_j}{2})|
\sec^2(\frac{\theta_{j+1} + \theta_j}{2} - t)$ along the `j`-th edge of `P`. -/
def CyclicPolygon.edgeArcLength {L : ℕ} (P : CyclicPolygon L) (j : Fin L) (t : ℝ) : ℝ :=
  P.h * |Real.cos ((P.nextAngle j - P.θ j) / 2)| /
    (Real.cos ((P.nextAngle j + P.θ j) / 2 - t)) ^ 2

/-- Definitional expansion of `CyclicPolygon.edgeArcLength`. -/
theorem CyclicPolygon.edgeArcLength_def {L : ℕ} (P : CyclicPolygon L) (j : Fin L) (t : ℝ) :
    P.edgeArcLength j t =
      P.h * |Real.cos ((P.nextAngle j - P.θ j) / 2)| /
        (Real.cos ((P.nextAngle j + P.θ j) / 2 - t)) ^ 2 := by rfl

private lemma CyclicPolygon.cos_half_step_pos {L : ℕ} (P : CyclicPolygon L) (j : Fin L) :
    0 < Real.cos ((P.nextAngle j - P.θ j) / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [P.θ_lt_nextAngle j, Real.pi_pos],
    by linarith [P.nextAngle_sub_θ_lt_pi j]⟩

private lemma CyclicPolygon.cos_mid_sub_pos_on {L : ℕ} (P : CyclicPolygon L) (j : Fin L)
    {t : ℝ} (ht : t ∈ Set.Icc (P.θ j) (P.nextAngle j)) :
    0 < Real.cos ((P.nextAngle j + P.θ j) / 2 - t) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.2, P.nextAngle_sub_θ_lt_pi j],
    by linarith [ht.1, P.nextAngle_sub_θ_lt_pi j]⟩

/-- Strict positivity `0 < r_j(t)` of the polar edge radius on `[θ_j, θ_{j+1}]`. -/
theorem CyclicPolygon.edgeRadius_pos_on {L : ℕ} (P : CyclicPolygon L) (j : Fin L)
    {t : ℝ} (ht : t ∈ Set.Icc (P.θ j) (P.nextAngle j)) :
    0 < P.edgeRadius j t :=
  div_pos (mul_pos P.h_pos (P.cos_half_step_pos j)) (P.cos_mid_sub_pos_on j ht)

/-- The parametric speed of the polar chord parameterization $t \mapsto r_j(t)(\cos t, \sin t)$ on
`[θ_j, θ_{j+1}]` equals `P.edgeArcLength j t`. -/
theorem CyclicPolygon.curveSpeed_polarVec_edgeRadius {L : ℕ} (P : CyclicPolygon L) (j : Fin L)
    {t : ℝ} (ht : t ∈ Set.Icc (P.θ j) (P.nextAngle j)) :
    curveSpeed (fun u ↦ polarVec (P.edgeRadius j u) u) t = P.edgeArcLength j t := by
  let Δ := (P.nextAngle j - P.θ j) / 2
  let μ := (P.nextAngle j + P.θ j) / 2
  let c := P.h * Real.cos Δ
  have hcos_pos : 0 < Real.cos (μ - t) := P.cos_mid_sub_pos_on j ht
  have hcos_Δ : 0 < Real.cos Δ := P.cos_half_step_pos j
  have hc_pos : 0 < c := mul_pos P.h_pos hcos_Δ
  have hμ : HasDerivAt (fun u : ℝ ↦ Real.cos (μ - u)) (Real.sin (μ - t)) t :=
    ((Real.hasDerivAt_cos (μ - t)).comp t
      ((hasDerivAt_const t μ).sub (hasDerivAt_id t))).congr_deriv (by ring)
  have hd0 : deriv (fun u : ℝ ↦ (polarVec (P.edgeRadius j u) u).ofLp 0) t =
      -c * Real.sin μ / (Real.cos (μ - t)) ^ 2 := by
    have hfun : (fun u : ℝ ↦ (polarVec (P.edgeRadius j u) u).ofLp 0) =
        fun u : ℝ ↦ c * (Real.cos u / Real.cos (μ - u)) := by
      ext u; simp only [polarVec_ofLp_zero, CyclicPolygon.edgeRadius_def, c, Δ, μ]; ring
    have hq : HasDerivAt (fun u : ℝ ↦ c * (Real.cos u / Real.cos (μ - u)))
        (c * ((-Real.sin t * Real.cos (μ - t) - Real.cos t * Real.sin (μ - t)) /
          Real.cos (μ - t) ^ 2)) t :=
      (((Real.hasDerivAt_cos t).div hμ hcos_pos.ne').const_mul c)
    rw [hfun, hq.deriv, show -Real.sin t * Real.cos (μ - t) - Real.cos t * Real.sin (μ - t) =
      -Real.sin μ by rw [show -Real.sin t * Real.cos (μ - t) - Real.cos t * Real.sin (μ - t) =
        -(Real.sin t * Real.cos (μ - t) + Real.cos t * Real.sin (μ - t)) by ring,
        ← Real.sin_add, add_sub_cancel]]
    ring
  have hd1 : deriv (fun u : ℝ ↦ (polarVec (P.edgeRadius j u) u).ofLp 1) t =
      c * Real.cos μ / (Real.cos (μ - t)) ^ 2 := by
    have hfun : (fun u : ℝ ↦ (polarVec (P.edgeRadius j u) u).ofLp 1) =
        fun u : ℝ ↦ c * (Real.sin u / Real.cos (μ - u)) := by
      ext u; simp only [polarVec_ofLp_one, CyclicPolygon.edgeRadius_def, c, Δ, μ]; ring
    have hq : HasDerivAt (fun u : ℝ ↦ c * (Real.sin u / Real.cos (μ - u)))
        (c * ((Real.cos t * Real.cos (μ - t) - Real.sin t * Real.sin (μ - t)) /
          Real.cos (μ - t) ^ 2)) t :=
      (((Real.hasDerivAt_sin t).div hμ hcos_pos.ne').const_mul c)
    rw [hfun, hq.deriv, ← Real.cos_add, add_sub_cancel]
    ring
  have hsq : (-c * Real.sin μ / Real.cos (μ - t) ^ 2) ^ 2 +
      (c * Real.cos μ / Real.cos (μ - t) ^ 2) ^ 2 = (c / Real.cos (μ - t) ^ 2) ^ 2 := by
    linear_combination (c / Real.cos (μ - t) ^ 2) ^ 2 * Real.cos_sq_add_sin_sq μ
  rw [curveSpeed_def, hd0, hd1, hsq, Real.sqrt_sq (by positivity),
    CyclicPolygon.edgeArcLength_def, abs_of_pos hcos_Δ]

private lemma CyclicPolygon.vertex_next_eq {L : ℕ} (P : CyclicPolygon L) (j : Fin L) :
    P.vertex ⟨(j.1 + 1) % L, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) P.three_le)⟩ =
      polarVec P.h (P.nextAngle j) := by
  rw [CyclicPolygon.vertex_apply, CyclicPolygon.nextAngle_def]
  split_ifs with hlast
  · exact congrArg (polarVec P.h ∘ P.θ) (Fin.ext (Nat.mod_eq_of_lt hlast))
  · have hfin : (⟨(j.1 + 1) % L, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) P.three_le)⟩ :
        Fin L) = ⟨0, Nat.lt_of_lt_of_le (by decide) P.three_le⟩ :=
      Fin.ext (by dsimp; rw [show j.1 + 1 = L by omega, Nat.mod_self])
    rw [hfin]; ext i; fin_cases i <;> simp [polarVec_def, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Polar edge-sum integral formula for the mass matrix $\mathtt{M}^{\mathrm{cyclic}}$ on any
cyclic polygon `P`. -/
theorem cyclicMassMatrix_apply {L : ℕ} (P : CyclicPolygon L) (κ : ℝ) {p : ℕ} (m ℓ : Fin p) :
    cyclicMassMatrix P κ p m ℓ =
      ∑ j : Fin L, ∫ t in P.θ j..P.nextAngle j,
        Complex.exp (Complex.I * (κ : ℂ) * (P.edgeRadius j t : ℂ) *
          (aCoeff p ((m.1 : ℤ) - ℓ.1) : ℂ) * (bCoeff p ((m.1 : ℤ) + ℓ.1) t : ℂ)) *
          (P.edgeArcLength j t : ℂ) := by
  have hL0 : 0 < L := Nat.lt_of_lt_of_le (by decide) P.three_le
  rw [cyclicMassMatrix_def, massMatrix_apply, CyclicPolygon.boundary_def,
    boundaryLineIntegral_polygonBoundary hL0]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [P.vertex_next_eq j, CyclicPolygon.vertex_apply]
  let θ₀ := P.θ j
  let θ₁ := P.nextAngle j
  let Δ := (θ₁ - θ₀) / 2
  let μ := (θ₁ + θ₀) / 2
  have hlt : θ₀ < θ₁ := P.θ_lt_nextAngle j
  have hΔ_pos : 0 < Δ := by dsimp [Δ, θ₀, θ₁]; linarith
  have hsin_Δ : 0 < Real.sin Δ := Real.sin_pos_of_pos_of_lt_pi hΔ_pos
    (by dsimp [Δ, θ₀, θ₁]; linarith [P.nextAngle_sub_θ_lt_pi j, Real.pi_pos])
  have hcos_Δ : 0 < Real.cos Δ := P.cos_half_step_pos j
  have htan_Δ : 0 < Real.tan Δ := by rw [Real.tan_eq_sin_div_cos]; positivity
  have hnorm : ‖polarVec P.h (P.nextAngle j) - polarVec P.h (P.θ j)‖ =
      2 * P.h * Real.sin Δ := by
    rw [EuclideanSpace.norm_eq]
    have hc0 : P.h * Real.cos θ₁ - P.h * Real.cos θ₀ = -2 * P.h * Real.sin μ * Real.sin Δ := by
      linear_combination P.h * Real.cos_sub_cos θ₁ θ₀
    have hc1 : P.h * Real.sin θ₁ - P.h * Real.sin θ₀ = 2 * P.h * Real.cos μ * Real.sin Δ := by
      linear_combination P.h * Real.sin_sub_sin θ₁ θ₀
    have hsq : (-2 * P.h * Real.sin μ * Real.sin Δ) ^ 2 +
        (2 * P.h * Real.cos μ * Real.sin Δ) ^ 2 = (2 * P.h * Real.sin Δ) ^ 2 := by
      linear_combination (2 * P.h * Real.sin Δ) ^ 2 * Real.cos_sq_add_sin_sq μ
    simp only [Fin.sum_univ_two, PiLp.sub_apply, polarVec_ofLp_zero, polarVec_ofLp_one,
      Real.norm_eq_abs, sq_abs]
    change √((P.h * Real.cos θ₁ - P.h * Real.cos θ₀) ^ 2 +
      (P.h * Real.sin θ₁ - P.h * Real.sin θ₀) ^ 2) = 2 * P.h * Real.sin Δ
    rw [hc0, hc1, hsq, Real.sqrt_sq (mul_nonneg (mul_nonneg zero_le_two P.h_pos.le) hsin_Δ.le)]
  let f : ℝ → ℝ := fun t ↦ (1 + Real.tan (t - μ) / Real.tan Δ) / 2
  let f' : ℝ → ℝ := fun t ↦ 1 / (2 * Real.tan Δ * (Real.cos (t - μ)) ^ 2)
  let G : ℝ → ℂ := fun s ↦
    (planeWave κ 0 (evenDirFin p m) ((1 - s) • polarVec P.h θ₀ + s • polarVec P.h θ₁) *
      star (planeWave κ 0 (evenDirFin p ℓ) ((1 - s) • polarVec P.h θ₀ + s • polarVec P.h θ₁))) *
      ((2 * P.h * Real.sin Δ : ℝ) : ℂ)
  have hf_deriv : ∀ t ∈ Set.uIcc θ₀ θ₁, HasDerivAt f (f' t) t := by
    intro t ht
    rw [Set.uIcc_of_le hlt.le] at ht
    have hcos_ne : Real.cos (t - μ) ≠ 0 := by
      rw [show Real.cos (t - μ) = Real.cos (μ - t) by rw [← Real.cos_neg]; ring_nf]
      exact (P.cos_mid_sub_pos_on j ht).ne'
    have h1 := (Real.hasDerivAt_tan hcos_ne).comp t ((hasDerivAt_id t).sub_const μ)
    have h2 : HasDerivAt f ((0 + 1 / Real.cos (t - μ) ^ 2 * 1 / Real.tan Δ) / 2) t :=
      (((hasDerivAt_const t (1 : ℝ)).add (h1.div_const (Real.tan Δ))).div_const 2)
    exact h2.congr_deriv (by dsimp [f']; field_simp [htan_Δ.ne', hcos_ne]; ring)
  have hf0 : f θ₀ = 0 := by
    dsimp [f]; rw [show θ₀ - μ = -Δ by dsimp [μ, Δ]; ring, Real.tan_neg, neg_div,
      div_self htan_Δ.ne']; ring
  have hf1 : f θ₁ = 1 := by
    dsimp [f]; rw [show θ₁ - μ = Δ by dsimp [μ, Δ]; ring, div_self htan_Δ.ne']; ring
  have hsub_int : ∫ s in (0 : ℝ)..1, G s = ∫ t in θ₀..θ₁, f' t • (G ∘ f) t := by
    rw [← hf0, ← hf1]
    exact (intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
      (fun t ht ↦ (hf_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hf_deriv t (Set.Ioo_subset_Icc_self (by
        simpa [Set.uIcc_of_le hlt.le, min_eq_left hlt.le, max_eq_right hlt.le] using ht)))
      (fun t _ ↦ by dsimp [f']; positivity)).symm
  simp_rw [hnorm]
  change (∫ s in (0 : ℝ)..1, G s) = _
  rw [hsub_int]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le hlt.le] at ht
  have hcos_t : 0 < Real.cos (μ - t) := P.cos_mid_sub_pos_on j ht
  have hcos_symm : Real.cos (t - μ) = Real.cos (μ - t) := by rw [← Real.cos_neg]; ring_nf
  have hpt : (1 - f t) • polarVec P.h θ₀ + f t • polarVec P.h θ₁ =
      polarVec (P.edgeRadius j t) t := by
    have h1m2 : 1 - 2 * f t = -(Real.sin (t - μ) * Real.cos Δ) /
        (Real.cos (μ - t) * Real.sin Δ) := by
      dsimp [f]; rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, hcos_symm]
      field_simp [hcos_t.ne', hcos_Δ.ne', hsin_Δ.ne']; ring
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, polarVec_ofLp_zero,
        CyclicPolygon.edgeRadius_def]
      have hlin : (1 - f t) * (P.h * Real.cos θ₀) + f t * (P.h * Real.cos θ₁) =
          P.h * (Real.cos μ * Real.cos Δ + (1 - 2 * f t) * Real.sin μ * Real.sin Δ) := by
        rw [show θ₀ = μ - Δ by dsimp [μ, Δ]; ring, show θ₁ = μ + Δ by dsimp [μ, Δ]; ring,
          Real.cos_sub, Real.cos_add]; ring
      rw [hlin, h1m2, show Real.cos t = Real.cos (μ + (t - μ)) by ring_nf, Real.cos_add]
      change P.h * (Real.cos μ * Real.cos Δ +
          -(Real.sin (t - μ) * Real.cos Δ) / (Real.cos (μ - t) * Real.sin Δ) *
            Real.sin μ * Real.sin Δ) =
        P.h * Real.cos Δ / Real.cos (μ - t) *
          (Real.cos μ * Real.cos (t - μ) - Real.sin μ * Real.sin (t - μ))
      rw [hcos_symm]; field_simp [hcos_t.ne', hsin_Δ.ne']; ring
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, polarVec_ofLp_one,
        CyclicPolygon.edgeRadius_def]
      have hlin : (1 - f t) * (P.h * Real.sin θ₀) + f t * (P.h * Real.sin θ₁) =
          P.h * (Real.sin μ * Real.cos Δ - (1 - 2 * f t) * Real.cos μ * Real.sin Δ) := by
        rw [show θ₀ = μ - Δ by dsimp [μ, Δ]; ring, show θ₁ = μ + Δ by dsimp [μ, Δ]; ring,
          Real.sin_sub, Real.sin_add]; ring
      rw [hlin, h1m2, show Real.sin t = Real.sin (μ + (t - μ)) by ring_nf, Real.sin_add]
      change P.h * (Real.sin μ * Real.cos Δ -
          -(Real.sin (t - μ) * Real.cos Δ) / (Real.cos (μ - t) * Real.sin Δ) *
            Real.cos μ * Real.sin Δ) =
        P.h * Real.cos Δ / Real.cos (μ - t) *
          (Real.sin μ * Real.cos (t - μ) + Real.cos μ * Real.sin (t - μ))
      rw [hcos_symm]; field_simp [hcos_t.ne', hsin_Δ.ne']; ring
  have hjac : (f' t : ℂ) * ((2 * P.h * Real.sin Δ : ℝ) : ℂ) = (P.edgeArcLength j t : ℂ) := by
    have hR : f' t * (2 * P.h * Real.sin Δ) = P.edgeArcLength j t := by
      dsimp [f']
      rw [CyclicPolygon.edgeArcLength_def, abs_of_pos hcos_Δ, Real.tan_eq_sin_div_cos, hcos_symm]
      change 1 / (2 * (Real.sin Δ / Real.cos Δ) * Real.cos (μ - t) ^ 2) *
          (2 * P.h * Real.sin Δ) = P.h * Real.cos Δ / Real.cos (μ - t) ^ 2
      field_simp [hcos_t.ne', hcos_Δ.ne', hsin_Δ.ne']
    exact_mod_cast hR
  dsimp only [Function.comp_apply, G]
  rw [hpt, evenDirFin_apply, evenDirFin_apply, planeWave_mul_star, sub_zero, real_inner_comm,
    polarVec_inner_evenDir_sub, Complex.real_smul]
  have hexp : Complex.exp (Complex.I * (κ : ℂ) *
      ((P.edgeRadius j t * aCoeff p ((m.1 : ℤ) - ℓ.1) * bCoeff p ((m.1 : ℤ) + ℓ.1) t : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (κ : ℂ) * (P.edgeRadius j t : ℂ) *
        (aCoeff p ((m.1 : ℤ) - ℓ.1) : ℂ) * (bCoeff p ((m.1 : ℤ) + ℓ.1) t : ℂ)) := by
    congr 1; push_cast; ring
  rw [hexp]
  linear_combination Complex.exp (Complex.I * (κ : ℂ) * (P.edgeRadius j t : ℂ) *
    (aCoeff p ((m.1 : ℤ) - ℓ.1) : ℂ) * (bCoeff p ((m.1 : ℤ) + ℓ.1) t : ℂ)) * hjac

/-- The cyclic-polygon mass matrix $\mathtt{M}^{\mathrm{cyclic}}$ is Hermitian for every real wave
number `κ`. -/
theorem isHermitian_cyclicMassMatrix {L : ℕ} (P : CyclicPolygon L) (κ : ℝ) (p : ℕ) :
    (cyclicMassMatrix P κ p).IsHermitian := by
  rw [cyclicMassMatrix_def]
  exact isHermitian_massMatrix P.boundary κ 0 (evenDirFin p)

/-! ### 2. Sharp Characterization of Toeplitz and Circulant Polygonal Mass Matrices -/

private lemma polarVec_sub_nat_mul_two_pi (r α : ℝ) :
    ∀ n : ℕ, polarVec r (α - (n : ℝ) * (2 * Real.pi)) = polarVec r α
  | 0 => by simp
  | n + 1 => by
    have hsub : α - ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) =
        (α - (n : ℝ) * (2 * Real.pi)) - 2 * Real.pi := by push_cast; ring
    rw [hsub]
    ext i
    fin_cases i
    · have ih := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0)
        (polarVec_sub_nat_mul_two_pi r α n)
      simp only [Fin.zero_eta, polarVec_ofLp_zero] at ih ⊢
      rw [Real.cos_sub_two_pi]
      exact ih
    · have ih := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1)
        (polarVec_sub_nat_mul_two_pi r α n)
      simp only [Fin.mk_one, polarVec_ofLp_one] at ih ⊢
      rw [Real.sin_sub_two_pi]
      exact ih

/-- Whenever `p ∣ L`, the regular-polygon mass matrix `regMassMatrix h hh L hL κ p` is circulant
for every wave number `κ`. -/
theorem regMassMatrix_isCirculant_of_dvd (h : ℝ) (hh : 0 < h) {L p : ℕ} (hL : 3 ≤ L)
    (hdvd : p ∣ L) (κ : ℝ) : IsCirculantMatrix (regMassMatrix h hh L hL κ p) := by
  rcases hdvd with ⟨k, hLk⟩
  have hL0 : 0 < L := by omega
  have hp0 : 0 < p := Nat.pos_of_ne_zero fun hpz ↦ by
    simp [hpz] at hLk
    omega
  have : NeZero p := ⟨hp0.ne'⟩
  have : NeZero L := ⟨hL0.ne'⟩
  let A := regMassMatrix h hh L hL κ p
  refine (isCirculantMatrix_iff _).mpr ⟨A 0, Matrix.ext fun m ℓ ↦ ?_⟩
  rw [Matrix.rowCirculant_apply]
  let P := regularPolygon h hh L hL
  let q : Fin p := ℓ - m
  let φ : ℝ := 2 * Real.pi * (m.1 : ℝ) / (p : ℝ)
  let u₀ : Fin L := ⟨(k * m.1) % L, Nat.mod_lt _ hL0⟩
  have hdir (a : Fin p) : evenDirFin p (a + m) = polarVec 1 (dirAngle p a.1 + φ) := by
    rw [evenDirFin_apply, evenDir_def]
    let n : ℕ := (a.1 + m.1) / p
    have hdiv : (a + m).1 + p * n = a.1 + m.1 := by
      simpa [Fin.val_add, n] using Nat.mod_add_div (a.1 + m.1) p
    have hdivR : (((a + m).1 : ℕ) : ℝ) = (a.1 : ℝ) + (m.1 : ℝ) - (p : ℝ) * (n : ℝ) := by
      have hc : (((a + m).1 + p * n : ℕ) : ℝ) = ((a.1 + m.1 : ℕ) : ℝ) := by exact_mod_cast hdiv
      push_cast at hc; linarith
    have hang : dirAngle p ((a + m).1 : ℤ) = (dirAngle p a.1 + φ) - (n : ℝ) * (2 * Real.pi) := by
      simp only [dirAngle_def, Int.cast_natCast, hdivR, φ]
      have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp0.ne'
      field_simp [hpR]
    rw [hang, polarVec_sub_nat_mul_two_pi]
  have hvert (u : Fin L) : P.vertex (u + u₀) = polarVec h (P.θ u + φ) := by
    rw [CyclicPolygon.vertex_apply, regularPolygon_h]
    have hval : (u + u₀).1 = (u.1 + k * m.1) % L := by
      rw [Fin.val_add]; dsimp [u₀]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    let n : ℕ := (u.1 + k * m.1) / L
    have hdiv : (u + u₀).1 + L * n = u.1 + k * m.1 := by
      rw [hval]; exact Nat.mod_add_div (u.1 + k * m.1) L
    have hdivR : (((u + u₀).1 : ℕ) : ℝ) = (u.1 : ℝ) + (k : ℝ) * (m.1 : ℝ) - (L : ℝ) * (n : ℝ) := by
      have hc : (((u + u₀).1 + L * n : ℕ) : ℝ) = ((u.1 + k * m.1 : ℕ) : ℝ) := by
        exact_mod_cast hdiv
      push_cast at hc; linarith
    have hLR : (L : ℝ) = (p : ℝ) * (k : ℝ) := by exact_mod_cast hLk
    have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp0.ne'
    have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL0.ne'
    have hang : P.θ (u + u₀) = (P.θ u + φ) - (n : ℝ) * (2 * Real.pi) := by
      simp only [P, regularPolygon_θ, hdivR, φ]
      field_simp [hLne, hpR]
      rw [hLR]; ring
    rw [hang, polarVec_sub_nat_mul_two_pi]
  have hm0 : (0 : Fin p) + m = m := zero_add m
  have hqm : q + m = ℓ := sub_add_cancel ℓ m
  have hsub_q : q + m - (0 + m) = q := by rw [add_sub_add_right_eq_sub, sub_zero]
  dsimp only [A]
  rw [← hm0, ← hqm]
  simp only [regMassMatrix_def, cyclicMassMatrix_def, massMatrix_apply,
    CyclicPolygon.boundary_def, boundaryLineIntegral_polygonBoundary hL0]
  symm
  refine Fintype.sum_equiv (Equiv.addRight u₀) _ _ fun u ↦ ?_
  let u' : Fin L := ⟨(u.1 + 1) % L, Nat.mod_lt _ hL0⟩
  have hu'_shift : (⟨((u + u₀).1 + 1) % L, Nat.mod_lt _ hL0⟩ : Fin L) = u' + u₀ := by
    apply Fin.ext
    change ((u + u₀).1 + 1) % L = (u'.1 + u₀.1) % L
    rw [Fin.val_add]
    dsimp [u', u₀]
    conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    simp only [add_right_comm]
  have hvert' (v : Fin L) :
      (regularPolygon h hh L hL).vertex (v + u₀) = polarVec h (P.θ v + φ) := hvert v
  have hvert₀ (v : Fin L) : (regularPolygon h hh L hL).vertex v = polarVec h (P.θ v) := rfl
  simp only [Equiv.coe_addRight, hu'_shift]
  rw [hsub_q, hvert' u', hvert' u, hvert₀ u', hvert₀ u, hdir 0, hdir q]
  have hnorm_eq : ‖polarVec h (P.θ u' + φ) - polarVec h (P.θ u + φ)‖ =
      ‖polarVec h (P.θ u') - polarVec h (P.θ u)‖ := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
    congr 1
    simp only [inner_sub_left, inner_sub_right, polarVec_inner]
    congr 2 <;> ring_nf
  rw [hnorm_eq]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  congr 1
  rw [planeWave_mul_star, planeWave_mul_star]
  congr 2
  simp only [evenDirFin_apply, evenDir_def, sub_zero, inner_add_right, inner_smul_right,
    inner_sub_left, polarVec_inner]
  have hcos_shift (α β : ℝ) : Real.cos (α - β) = Real.cos (α + φ - (β + φ)) := by
    congr 1; ring
  simp_rw [← hcos_shift]

/-- Whenever `p ∣ L`, the regular-polygon mass matrix `regMassMatrix h hh L hL κ p` is Toeplitz
for every wave number `κ`. -/
theorem regMassMatrix_isToeplitz_of_dvd (h : ℝ) (hh : 0 < h) {L p : ℕ} (hL : 3 ≤ L)
    (hdvd : p ∣ L) (κ : ℝ) : (regMassMatrix h hh L hL κ p).IsToeplitz :=
  (regMassMatrix_isCirculant_of_dvd h hh hL hdvd κ).isToeplitz

/-- For `p ≤ 2` plane-wave directions, `cyclicMassMatrix P κ p` is Toeplitz on every cyclic
polygon `P`. -/
theorem cyclicMassMatrix_isToeplitz_of_le_two {L : ℕ} (P : CyclicPolygon L) (κ : ℝ)
    {p : ℕ} (hp : p ≤ 2) : (cyclicMassMatrix P κ p).IsToeplitz := by
  intro i j i' j' hij
  by_cases hdiag : i = j
  · subst hdiag
    have hdiag' : i' = j' := Fin.ext (by omega)
    subst hdiag'
    simp only [cyclicMassMatrix_def, massMatrix_apply, planeWave_mul_star_self]
  · have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hdiag
    have hi : i = i' := Fin.ext (by omega)
    have hj : j = j' := Fin.ext (by omega)
    rw [hi, hj]

private lemma integral_cos_affine (a b : ℝ) (ha : a ≠ 0) :
    ∫ s in (0 : ℝ)..1, Real.cos (a * s + b) = (Real.sin (a + b) - Real.sin b) / a := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ Real.sin (a * u + b) / a) (Real.cos (a * s + b)) s := by
    intro s _
    have hlin : HasDerivAt (fun u : ℝ ↦ a * u + b) (a * 1) s :=
      ((hasDerivAt_id' s).const_mul a).add_const b
    have h1 := (Real.hasDerivAt_sin (a * s + b)).comp s hlin
    exact (h1.div_const a).congr_deriv (by field_simp [ha])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun s : ℝ ↦ Real.cos (a * s + b)).intervalIntegrable 0 1)]
  ring_nf

/-- Explicit closed-form witness on the unit-circumradius square (`L = 4`, `h = 1`, `κ = π`,
`p = 8`) where the regular-polygon mass matrix is not Toeplitz. -/
theorem regMassMatrix_four_eight_not_isToeplitz :
    ¬ (regMassMatrix 1 zero_lt_one 4 (by decide) Real.pi 8).IsToeplitz := by
  intro hT
  have heq := congrArg Complex.re (hT 2 0 3 1 (by decide))
  let P := regularPolygon 1 zero_lt_one 4 (by decide)
  have hv0 : P.vertex 0 = WithLp.toLp 2 ![1, 0] := by
    ext i; fin_cases i <;> simp [P, polarVec_def]
  have hv1 : P.vertex 1 = WithLp.toLp 2 ![0, 1] := by
    have h1 : P.θ 1 = Real.pi / 2 := by simp [P]; ring
    rw [CyclicPolygon.vertex_apply, h1, regularPolygon_h]
    ext i; fin_cases i <;> simp [polarVec_def]
  have hv2 : P.vertex 2 = WithLp.toLp 2 ![-1, 0] := by
    have h2 : P.θ 2 = Real.pi := by simp [P]; ring
    rw [CyclicPolygon.vertex_apply, h2, regularPolygon_h]
    ext i; fin_cases i <;> simp [polarVec_def]
  have hv3 : P.vertex 3 = WithLp.toLp 2 ![0, -1] := by
    have h3 : P.θ 3 = Real.pi + Real.pi / 2 := by simp [P]; ring
    rw [CyclicPolygon.vertex_apply, h3, regularPolygon_h]
    ext i; fin_cases i <;> simp [polarVec_def, Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two]
  have hre (m ℓ : Fin 8) :
      (regMassMatrix 1 zero_lt_one 4 (by decide) Real.pi 8 m ℓ).re =
        ∑ j : Fin 4, ∫ s in (0 : ℝ)..1,
          Real.cos (Real.pi * ⟪evenDir 8 m.1 - evenDir 8 ℓ.1,
            (1 - s) • P.vertex j + s • P.vertex ⟨(j.1 + 1) % 4, by omega⟩⟫_ℝ) *
            ‖P.vertex ⟨(j.1 + 1) % 4, by omega⟩ - P.vertex j‖ := by
    rw [regMassMatrix_def, cyclicMassMatrix_def, massMatrix_apply, CyclicPolygon.boundary_def,
      boundaryLineIntegral_polygonBoundary (by decide)]
    rw [← Complex.reCLM_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hint : IntervalIntegrable (fun s : ℝ ↦
        (planeWave Real.pi 0 (evenDirFin 8 m)
            ((1 - s) • P.vertex j + s • P.vertex ⟨(j.1 + 1) % 4, by omega⟩) *
          star (planeWave Real.pi 0 (evenDirFin 8 ℓ)
            ((1 - s) • P.vertex j + s • P.vertex ⟨(j.1 + 1) % 4, by omega⟩))) *
          (‖P.vertex ⟨(j.1 + 1) % 4, by omega⟩ - P.vertex j‖ : ℂ)) volume 0 1 := by
      refine Continuous.intervalIntegrable ?_ 0 1
      simp only [planeWave_def]
      fun_prop
    rw [← Complex.reCLM.intervalIntegral_comp_comm hint]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [evenDirFin_apply, evenDirFin_apply, planeWave_mul_star, sub_zero]
    have hexp : Complex.I * (Real.pi : ℂ) *
        ((⟪evenDir 8 m.1 - evenDir 8 ℓ.1,
            (1 - s) • P.vertex j + s • P.vertex ⟨(j.1 + 1) % 4, by omega⟩⟫_ℝ : ℝ) : ℂ) =
        ((Real.pi * ⟪evenDir 8 m.1 - evenDir 8 ℓ.1,
            (1 - s) • P.vertex j + s • P.vertex ⟨(j.1 + 1) % 4, by omega⟩⟫_ℝ : ℝ) : ℂ) *
          Complex.I := by push_cast; ring
    rw [hexp, Complex.reCLM_apply, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hlen0 : ‖P.vertex 1 - P.vertex 0‖ = √2 := by
    rw [hv1, hv0, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]; norm_num
  have hlen1 : ‖P.vertex 2 - P.vertex 1‖ = √2 := by
    rw [hv2, hv1, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]; norm_num
  have hlen2 : ‖P.vertex 3 - P.vertex 2‖ = √2 := by
    rw [hv3, hv2, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]; norm_num
  have hlen3 : ‖P.vertex 0 - P.vertex 3‖ = √2 := by
    rw [hv0, hv3, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]; norm_num
  have hd20 : evenDir 8 (2 : Fin 8).1 - evenDir 8 (0 : Fin 8).1 = WithLp.toLp 2 ![-1, 1] := by
    have ha2 : dirAngle 8 ((2 : Fin 8).1 : ℤ) = Real.pi / 2 := by
      simp [dirAngle_def]; ring
    rw [evenDir_def, evenDir_def, ha2]
    ext i; fin_cases i <;> simp [polarVec_def]
  have hd31 : evenDir 8 (3 : Fin 8).1 - evenDir 8 (1 : Fin 8).1 = WithLp.toLp 2 ![-√2, 0] := by
    have ha1 : dirAngle 8 ((1 : Fin 8).1 : ℤ) = Real.pi / 4 := by
      simp [dirAngle_def]; ring
    have ha3 : dirAngle 8 ((3 : Fin 8).1 : ℤ) = Real.pi - Real.pi / 4 := by
      simp [dirAngle_def]; ring
    ext i; fin_cases i
    · simp only [Fin.zero_eta, PiLp.sub_apply, evenDir_def, ha3, ha1, polarVec_ofLp_zero, one_mul,
        Real.cos_pi_sub, Real.cos_pi_div_four, Matrix.cons_val_zero]
      ring
    · simp only [Fin.mk_one, PiLp.sub_apply, evenDir_def, ha3, ha1, polarVec_ofLp_one, one_mul,
        Real.sin_pi_sub, Real.sin_pi_div_four, Matrix.cons_val_one, Matrix.cons_val_zero]
      ring
  have hM20 : (regMassMatrix 1 zero_lt_one 4 (by decide) Real.pi 8 2 0).re = -2 * √2 := by
    rw [hre 2 0, Fin.sum_univ_four]
    change (∫ s in (0 : ℝ)..1, Real.cos (Real.pi * ⟪evenDir 8 (2 : Fin 8).1 -
          evenDir 8 (0 : Fin 8).1, (1 - s) • P.vertex 0 + s • P.vertex 1⟫_ℝ) *
        ‖P.vertex 1 - P.vertex 0‖) +
      (∫ s in (0 : ℝ)..1, Real.cos (Real.pi * ⟪evenDir 8 (2 : Fin 8).1 -
          evenDir 8 (0 : Fin 8).1, (1 - s) • P.vertex 1 + s • P.vertex 2⟫_ℝ) *
        ‖P.vertex 2 - P.vertex 1‖) +
      (∫ s in (0 : ℝ)..1, Real.cos (Real.pi * ⟪evenDir 8 (2 : Fin 8).1 -
          evenDir 8 (0 : Fin 8).1, (1 - s) • P.vertex 2 + s • P.vertex 3⟫_ℝ) *
        ‖P.vertex 3 - P.vertex 2‖) +
      (∫ s in (0 : ℝ)..1, Real.cos (Real.pi * ⟪evenDir 8 (2 : Fin 8).1 -
          evenDir 8 (0 : Fin 8).1, (1 - s) • P.vertex 3 + s • P.vertex 0⟫_ℝ) *
        ‖P.vertex 0 - P.vertex 3‖) = -2 * √2
    rw [hlen0, hlen1, hlen2, hlen3, hd20, hv0, hv1, hv2, hv3]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, Pi.star_apply,
      star_trivial, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, intervalIntegral.integral_mul_const]
    have hi0 : ∫ s in (0 : ℝ)..1, Real.cos (Real.pi * (((1 - s) * 1 + s * 0) * -1 +
        ((1 - s) * 0 + s * 1) * 1)) = 0 := by
      have hcongr : (fun s : ℝ ↦ Real.cos (Real.pi * (((1 - s) * 1 + s * 0) * -1 +
          ((1 - s) * 0 + s * 1) * 1))) = fun s : ℝ ↦ Real.cos (2 * Real.pi * s + (-Real.pi)) := by
        ext s; congr 1; ring
      rw [hcongr, integral_cos_affine _ _ Real.two_pi_pos.ne']
      simp [show 2 * Real.pi + -Real.pi = Real.pi by ring]
    have hi1 : ∫ s in (0 : ℝ)..1, Real.cos (Real.pi * (((1 - s) * 0 + s * -1) * -1 +
        ((1 - s) * 1 + s * 0) * 1)) = -1 := by
      have hcongr : (fun s : ℝ ↦ Real.cos (Real.pi * (((1 - s) * 0 + s * -1) * -1 +
          ((1 - s) * 1 + s * 0) * 1))) = fun _ : ℝ ↦ (-1 : ℝ) := by
        ext s; rw [show Real.pi * (((1 - s) * 0 + s * -1) * -1 +
          ((1 - s) * 1 + s * 0) * 1) = Real.pi by ring, Real.cos_pi]
      rw [hcongr]; simp
    have hi2 : ∫ s in (0 : ℝ)..1, Real.cos (Real.pi * (((1 - s) * -1 + s * 0) * -1 +
        ((1 - s) * 0 + s * -1) * 1)) = 0 := by
      have hcongr : (fun s : ℝ ↦ Real.cos (Real.pi * (((1 - s) * -1 + s * 0) * -1 +
          ((1 - s) * 0 + s * -1) * 1))) = fun s : ℝ ↦ Real.cos ((-2 * Real.pi) * s + Real.pi) := by
        ext s; congr 1; ring
      rw [hcongr, integral_cos_affine _ _ (by linarith [Real.pi_pos])]
      rw [show -2 * Real.pi + Real.pi = -Real.pi by ring, Real.sin_neg, Real.sin_pi, neg_zero,
        sub_zero, zero_div]
    have hi3 : ∫ s in (0 : ℝ)..1, Real.cos (Real.pi * (((1 - s) * 0 + s * 1) * -1 +
        ((1 - s) * -1 + s * 0) * 1)) = -1 := by
      have hcongr : (fun s : ℝ ↦ Real.cos (Real.pi * (((1 - s) * 0 + s * 1) * -1 +
          ((1 - s) * -1 + s * 0) * 1))) = fun _ : ℝ ↦ (-1 : ℝ) := by
        ext s; rw [show Real.pi * (((1 - s) * 0 + s * 1) * -1 +
          ((1 - s) * -1 + s * 0) * 1) = -Real.pi by ring, Real.cos_neg, Real.cos_pi]
      rw [hcongr]; simp
    rw [hi0, hi1, hi2, hi3]; ring
  have hM31 : (regMassMatrix 1 zero_lt_one 4 (by decide) Real.pi 8 3 1).re =
      4 * Real.sin (√2 * Real.pi) / Real.pi := by
    rw [hre 3 1, Fin.sum_univ_four]
    change (∫ s in (0 : ℝ)..1, Real.cos (Real.pi * ⟪evenDir 8 (3 : Fin 8).1 -
          evenDir 8 (1 : Fin 8).1, (1 - s) • P.vertex 0 + s • P.vertex 1⟫_ℝ) *
        ‖P.vertex 1 - P.vertex 0‖) +
      (∫ s in (0 : ℝ)..1, Real.cos (Real.pi * ⟪evenDir 8 (3 : Fin 8).1 -
          evenDir 8 (1 : Fin 8).1, (1 - s) • P.vertex 1 + s • P.vertex 2⟫_ℝ) *
        ‖P.vertex 2 - P.vertex 1‖) +
      (∫ s in (0 : ℝ)..1, Real.cos (Real.pi * ⟪evenDir 8 (3 : Fin 8).1 -
          evenDir 8 (1 : Fin 8).1, (1 - s) • P.vertex 2 + s • P.vertex 3⟫_ℝ) *
        ‖P.vertex 3 - P.vertex 2‖) +
      (∫ s in (0 : ℝ)..1, Real.cos (Real.pi * ⟪evenDir 8 (3 : Fin 8).1 -
          evenDir 8 (1 : Fin 8).1, (1 - s) • P.vertex 3 + s • P.vertex 0⟫_ℝ) *
        ‖P.vertex 0 - P.vertex 3‖) = 4 * Real.sin (√2 * Real.pi) / Real.pi
    rw [hlen0, hlen1, hlen2, hlen3, hd31, hv0, hv1, hv2, hv3]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, Pi.star_apply,
      star_trivial, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, intervalIntegral.integral_mul_const]
    have hcpos : 0 < √2 * Real.pi := by positivity
    have hj0 : ∫ s in (0 : ℝ)..1, Real.cos (Real.pi * (((1 - s) * 1 + s * 0) * -√2 +
        ((1 - s) * 0 + s * 1) * 0)) = Real.sin (√2 * Real.pi) / (√2 * Real.pi) := by
      have hcongr : (fun s : ℝ ↦ Real.cos (Real.pi * (((1 - s) * 1 + s * 0) * -√2 +
          ((1 - s) * 0 + s * 1) * 0))) =
          fun s : ℝ ↦ Real.cos ((√2 * Real.pi) * s + (-(√2 * Real.pi))) := by
        ext s; congr 1; ring
      rw [hcongr, integral_cos_affine _ _ hcpos.ne']
      simp [Real.sin_neg]
    have hj1 : ∫ s in (0 : ℝ)..1, Real.cos (Real.pi * (((1 - s) * 0 + s * -1) * -√2 +
        ((1 - s) * 1 + s * 0) * 0)) = Real.sin (√2 * Real.pi) / (√2 * Real.pi) := by
      have hcongr : (fun s : ℝ ↦ Real.cos (Real.pi * (((1 - s) * 0 + s * -1) * -√2 +
          ((1 - s) * 1 + s * 0) * 0))) = fun s : ℝ ↦ Real.cos ((√2 * Real.pi) * s + 0) := by
        ext s; congr 1; ring
      rw [hcongr, integral_cos_affine _ _ hcpos.ne']
      simp
    have hj2 : ∫ s in (0 : ℝ)..1, Real.cos (Real.pi * (((1 - s) * -1 + s * 0) * -√2 +
        ((1 - s) * 0 + s * -1) * 0)) = Real.sin (√2 * Real.pi) / (√2 * Real.pi) := by
      have hcongr : (fun s : ℝ ↦ Real.cos (Real.pi * (((1 - s) * -1 + s * 0) * -√2 +
          ((1 - s) * 0 + s * -1) * 0))) =
          fun s : ℝ ↦ Real.cos ((-(√2 * Real.pi)) * s + √2 * Real.pi) := by
        ext s; congr 1; ring
      rw [hcongr, integral_cos_affine _ _ (neg_ne_zero.mpr hcpos.ne')]
      simp [div_neg, neg_div]
    have hj3 : ∫ s in (0 : ℝ)..1, Real.cos (Real.pi * (((1 - s) * 0 + s * 1) * -√2 +
        ((1 - s) * -1 + s * 0) * 0)) = Real.sin (√2 * Real.pi) / (√2 * Real.pi) := by
      have hcongr : (fun s : ℝ ↦ Real.cos (Real.pi * (((1 - s) * 0 + s * 1) * -√2 +
          ((1 - s) * -1 + s * 0) * 0))) = fun s : ℝ ↦ Real.cos ((-(√2 * Real.pi)) * s + 0) := by
        ext s; congr 1; ring
      rw [hcongr, integral_cos_affine _ _ (neg_ne_zero.mpr hcpos.ne')]
      rw [add_zero, Real.sin_neg, Real.sin_zero, sub_zero, neg_div_neg_eq]
    rw [hj0, hj1, hj2, hj3]
    have hsqrt2_ne : (√2 : ℝ) ≠ 0 := by positivity
    field_simp [hsqrt2_ne, Real.pi_pos.ne']
    ring
  rw [hM20, hM31] at heq
  have hsqrt2 : (1 : ℝ) < √2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  have hlow : -4 / Real.pi ≤ 4 * Real.sin (√2 * Real.pi) / Real.pi := by
    refine div_le_div_of_nonneg_right ?_ Real.pi_pos.le
    linarith [Real.neg_one_le_sin (√2 * Real.pi)]
  have hpi : -2 < -4 / Real.pi := by
    rw [lt_div_iff₀ Real.pi_pos]
    linarith [Real.pi_gt_three]
  linarith

end Papers.arxiv_2509_14500
