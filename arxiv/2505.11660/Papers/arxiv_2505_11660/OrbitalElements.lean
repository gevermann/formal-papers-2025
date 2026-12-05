module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Lifset and Ryan P. Russell,
   "Advancing Averaged Primer Vector Theory with Bang-Bang Control and Eclipsing",
   arXiv:2505.11660 (v1), https://arxiv.org/abs/2505.11660, DOI:
   https://doi.org/10.2514/1.G009348. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Modified Equinoctial Orbital Elements, Conical Shadow Eclipsing, and Unaveraged Dynamics

Formalizes the orbital mechanics and dynamics foundations of Lifset and Russell (2026),
*Advancing Averaged Primer Vector Theory with Bang-Bang Control and Eclipsing*
(`arXiv:2505.11660v1`):

* Transformation from classical Keplerian orbital elements $(a, e, i, \omega, \Omega, \nu)$ to
  modified equinoctial orbital elements $(p, f, g, h, k, L)$ and algebraic singularity-removal
  identities (`sec:optimal_control`, Eq. 1).
* Geocentric position vector $\mathbf{r}$ and orthonormal radial-transverse-normal (RTN) frame.
* Expanded 8-state vector $\mathbf{x} = [p, f, g, h, k, L, t, \alpha]^T$, normalized time
  $\tau = t/\alpha$, and chain-rule derivative $d/d\tau = \alpha \, d/dt$ (Eqs. 2–4).
* Conical shadow eclipsing function $E(\mathbf{r}_S, \mathbf{r}) = \Theta_S + \Theta_E - \Psi$ and
  discontinuous eclipsing indicator $k_e(E)$ (Eqs. 5–6).
* Gauss variational matrices $\mathbf{A}(\mathbf{x}), \mathbf{B}(\mathbf{x})$ (Appendix),
  unaveraged equations of motion for $(m, \mathbf{x})$ (Eqs. 7–9), and $J_2$ perturbation in the
  RTN frame (`sec:GTOtoGEO`, Eq. 47).

## Main declarations

* `equinoctialOfKeplerian`: Keplerian-to-modified-equinoctial coordinate map (Eq. 1).
* `equinoctialW`, `equinoctialS2`, `equinoctialRadius`: auxiliary orbital quantities $w$, $s^2$,
  and orbital radius $r = p/w$.
* `geocentricPosition`, `rtnRadial`, `rtnTransverse`, `rtnNormal`: inertial position vector and
  orthonormal RTN basis.
* `eclipsingFunction`, `discontinuousEclipseFactor`: conical shadow function $E$ and indicator
  $k_e$ (Eqs. 5–6).
* `gaussMatrixA`, `gaussMatrixB`, `unaveragedMassDeriv`, `unaveragedStateDeriv`: unaveraged
  perturbed two-body equations of motion (Eqs. 7–9 and Appendix).
* `j2PerturbationRTN`, `j2PerturbationRTNPaper`, `eq47_j2_perturbation_counterexample`: RTN
  $J_2$ perturbation and counterexample to Eq. (47).

## Source correspondence

* `sec:optimal_control`, Eqs. (1)–(9), `fig:shadow`, `sec:GTOtoGEO`, Eq. (47), and Appendix
  matrices $\mathbf{A}, \mathbf{B}$ in `main_updated.tex`.
-/

namespace Papers.arxiv_2505_11660

noncomputable section

public section

/-! ### 1. Modified Equinoctial Orbital Elements (Eq. 1) -/

/-- Transformation from classical Keplerian orbital elements `(a, e, i, ω, Ω, ν)` to modified
equinoctial orbital elements `(p, f, g, h, k, L)` (Eq. 1). -/
def equinoctialOfKeplerian (a e i ω Ω ν : ℝ) : Fin 6 → ℝ :=
  fun idx ↦
    match idx with
    | 0 => a * (1 - e ^ 2)
    | 1 => e * Real.cos (ω + Ω)
    | 2 => e * Real.sin (ω + Ω)
    | 3 => Real.tan (i / 2) * Real.cos Ω
    | 4 => Real.tan (i / 2) * Real.sin Ω
    | 5 => ν + ω + Ω

@[simp]
theorem equinoctialOfKeplerian_zero (a e i ω Ω ν : ℝ) :
    equinoctialOfKeplerian a e i ω Ω ν 0 = a * (1 - e ^ 2) := by
  unfold equinoctialOfKeplerian; rfl

@[simp]
theorem equinoctialOfKeplerian_one (a e i ω Ω ν : ℝ) :
    equinoctialOfKeplerian a e i ω Ω ν 1 = e * Real.cos (ω + Ω) := by
  unfold equinoctialOfKeplerian; rfl

@[simp]
theorem equinoctialOfKeplerian_two (a e i ω Ω ν : ℝ) :
    equinoctialOfKeplerian a e i ω Ω ν 2 = e * Real.sin (ω + Ω) := by
  unfold equinoctialOfKeplerian; rfl

@[simp]
theorem equinoctialOfKeplerian_three (a e i ω Ω ν : ℝ) :
    equinoctialOfKeplerian a e i ω Ω ν 3 = Real.tan (i / 2) * Real.cos Ω := by
  unfold equinoctialOfKeplerian; rfl

@[simp]
theorem equinoctialOfKeplerian_four (a e i ω Ω ν : ℝ) :
    equinoctialOfKeplerian a e i ω Ω ν 4 = Real.tan (i / 2) * Real.sin Ω := by
  unfold equinoctialOfKeplerian; rfl

@[simp]
theorem equinoctialOfKeplerian_five (a e i ω Ω ν : ℝ) :
    equinoctialOfKeplerian a e i ω Ω ν 5 = ν + ω + Ω := by
  unfold equinoctialOfKeplerian; rfl

/-- Eccentricity squared recovered from modified equinoctial elements: `f² + g² = e²`. -/
theorem equinoctial_eccentricity_sq (a e i ω Ω ν : ℝ) :
    let q := equinoctialOfKeplerian a e i ω Ω ν
    q 1 ^ 2 + q 2 ^ 2 = e ^ 2 := by
  simp only [equinoctialOfKeplerian_one, equinoctialOfKeplerian_two]
  calc
    (e * Real.cos (ω + Ω)) ^ 2 + (e * Real.sin (ω + Ω)) ^ 2
        = e ^ 2 * (Real.cos (ω + Ω) ^ 2 + Real.sin (ω + Ω) ^ 2) := by ring
    _ = e ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
    _ = e ^ 2 := mul_one _

/-- Inclination factor `1 + h² + k² = (cos(i/2))⁻²` away from the retrograde singularity `i = π`. -/
theorem equinoctial_inclination_factor (a e i ω Ω ν : ℝ) (hcos : Real.cos (i / 2) ≠ 0) :
    let q := equinoctialOfKeplerian a e i ω Ω ν
    1 + q 3 ^ 2 + q 4 ^ 2 = (Real.cos (i / 2))⁻¹ ^ 2 := by
  simp only [equinoctialOfKeplerian_three, equinoctialOfKeplerian_four, Real.tan_eq_sin_div_cos]
  have h1 :
      1 + (Real.sin (i / 2) / Real.cos (i / 2) * Real.cos Ω) ^ 2 +
        (Real.sin (i / 2) / Real.cos (i / 2) * Real.sin Ω) ^ 2 =
      1 + (Real.sin (i / 2) / Real.cos (i / 2)) ^ 2 * (Real.cos Ω ^ 2 + Real.sin Ω ^ 2) := by ring
  rw [h1, Real.cos_sq_add_sin_sq, mul_one]
  field_simp [hcos]
  have hsc := Real.sin_sq_add_cos_sq (i / 2)
  linarith

/-! ### 2. Auxiliary Quantities, Geocentric Position, and RTN Orthonormal Frame -/

/-- Auxiliary orbital factor `w = 1 + f cos L + g sin L` (Appendix). -/
def equinoctialW (f g L : ℝ) : ℝ :=
  1 + f * Real.cos L + g * Real.sin L

theorem equinoctialW_def (f g L : ℝ) :
    equinoctialW f g L = 1 + f * Real.cos L + g * Real.sin L := by
  unfold equinoctialW; rfl

/-- Auxiliary inclination factor `s² = 1 + h² + k²` (Appendix). -/
def equinoctialS2 (h k : ℝ) : ℝ :=
  1 + h ^ 2 + k ^ 2

theorem equinoctialS2_def (h k : ℝ) :
    equinoctialS2 h k = 1 + h ^ 2 + k ^ 2 := by
  unfold equinoctialS2; rfl

/-- Geocentric orbital radius `r = p / w`. -/
def equinoctialRadius (p f g L : ℝ) : ℝ :=
  p / equinoctialW f g L

theorem equinoctialRadius_def (p f g L : ℝ) :
    equinoctialRadius p f g L = p / equinoctialW f g L := by
  unfold equinoctialRadius; rfl

/-- In Keplerian coordinates, `w = 1 + e cos ν`. -/
theorem equinoctialW_keplerian (a e i ω Ω ν : ℝ) :
    let q := equinoctialOfKeplerian a e i ω Ω ν
    equinoctialW (q 1) (q 2) (q 5) = 1 + e * Real.cos ν := by
  simp only [equinoctialW_def, equinoctialOfKeplerian_one, equinoctialOfKeplerian_two,
    equinoctialOfKeplerian_five]
  have hν : ν = (ν + ω + Ω) - (ω + Ω) := by ring
  conv_rhs => rw [hν, Real.cos_sub]
  ring

/-- For bound elliptical orbits (`f² + g² < 1`), `w = 1 + f cos L + g sin L` is strictly
positive. -/
theorem equinoctialW_pos_of_ecc_lt_one {f g : ℝ} (he : f ^ 2 + g ^ 2 < 1) (L : ℝ) :
    0 < equinoctialW f g L := by
  rw [equinoctialW_def]
  have hcs : (f * Real.cos L + g * Real.sin L) ^ 2 ≤
      (f ^ 2 + g ^ 2) * (Real.cos L ^ 2 + Real.sin L ^ 2) := by
    have hsq : 0 ≤ (f * Real.sin L - g * Real.cos L) ^ 2 := sq_nonneg _
    linarith [show (f * Real.cos L + g * Real.sin L) ^ 2 +
      (f * Real.sin L - g * Real.cos L) ^ 2 =
      (f ^ 2 + g ^ 2) * (Real.cos L ^ 2 + Real.sin L ^ 2) by ring]
  rw [Real.cos_sq_add_sin_sq, mul_one] at hcs
  have hlt : (f * Real.cos L + g * Real.sin L) ^ 2 < 1 ^ 2 := by linarith
  have habs : |f * Real.cos L + g * Real.sin L| < 1 := by
    nlinarith [abs_nonneg (f * Real.cos L + g * Real.sin L),
      sq_abs (f * Real.cos L + g * Real.sin L)]
  linarith [(abs_lt.mp habs).1]

theorem one_le_equinoctialS2 (h k : ℝ) : 1 ≤ equinoctialS2 h k := by
  rw [equinoctialS2_def]
  nlinarith [sq_nonneg h, sq_nonneg k]

theorem equinoctialS2_pos (h k : ℝ) : 0 < equinoctialS2 h k := by
  linarith [one_le_equinoctialS2 h k]

theorem equinoctialRadius_pos {p f g L : ℝ} (hp : 0 < p) (hw : 0 < equinoctialW f g L) :
    0 < equinoctialRadius p f g L := by
  rw [equinoctialRadius_def]
  exact div_pos hp hw

/-- Unit radial vector `\hat{r}` of the RTN frame in inertial coordinates. -/
def rtnRadial (h k L : ℝ) : Fin 3 → ℝ :=
  fun i ↦
    let s2 := equinoctialS2 h k
    match i with
    | 0 => ((1 + h ^ 2 - k ^ 2) * Real.cos L + 2 * h * k * Real.sin L) / s2
    | 1 => ((1 - h ^ 2 + k ^ 2) * Real.sin L + 2 * h * k * Real.cos L) / s2
    | 2 => (2 * (h * Real.sin L - k * Real.cos L)) / s2

/-- Unit transverse vector `\hat{t}` of the RTN frame in inertial coordinates. -/
def rtnTransverse (h k L : ℝ) : Fin 3 → ℝ :=
  fun i ↦
    let s2 := equinoctialS2 h k
    match i with
    | 0 => (-(1 + h ^ 2 - k ^ 2) * Real.sin L + 2 * h * k * Real.cos L) / s2
    | 1 => ((1 - h ^ 2 + k ^ 2) * Real.cos L - 2 * h * k * Real.sin L) / s2
    | 2 => (2 * (h * Real.cos L + k * Real.sin L)) / s2

/-- Unit orbit-normal vector `\hat{n}` of the RTN frame in inertial coordinates. -/
def rtnNormal (h k : ℝ) : Fin 3 → ℝ :=
  fun i ↦
    let s2 := equinoctialS2 h k
    match i with
    | 0 => (2 * k) / s2
    | 1 => (-2 * h) / s2
    | 2 => (1 - h ^ 2 - k ^ 2) / s2

@[simp]
theorem rtnRadial_zero (h k L : ℝ) :
    rtnRadial h k L 0 =
      ((1 + h ^ 2 - k ^ 2) * Real.cos L + 2 * h * k * Real.sin L) / equinoctialS2 h k := by
  unfold rtnRadial; rfl

@[simp]
theorem rtnRadial_one (h k L : ℝ) :
    rtnRadial h k L 1 =
      ((1 - h ^ 2 + k ^ 2) * Real.sin L + 2 * h * k * Real.cos L) / equinoctialS2 h k := by
  unfold rtnRadial; rfl

@[simp]
theorem rtnRadial_two (h k L : ℝ) :
    rtnRadial h k L 2 =
      (2 * (h * Real.sin L - k * Real.cos L)) / equinoctialS2 h k := by
  unfold rtnRadial; rfl

@[simp]
theorem rtnTransverse_zero (h k L : ℝ) :
    rtnTransverse h k L 0 =
      (-(1 + h ^ 2 - k ^ 2) * Real.sin L + 2 * h * k * Real.cos L) / equinoctialS2 h k := by
  unfold rtnTransverse; rfl

@[simp]
theorem rtnTransverse_one (h k L : ℝ) :
    rtnTransverse h k L 1 =
      ((1 - h ^ 2 + k ^ 2) * Real.cos L - 2 * h * k * Real.sin L) / equinoctialS2 h k := by
  unfold rtnTransverse; rfl

@[simp]
theorem rtnTransverse_two (h k L : ℝ) :
    rtnTransverse h k L 2 =
      (2 * (h * Real.cos L + k * Real.sin L)) / equinoctialS2 h k := by
  unfold rtnTransverse; rfl

/-- Geocentric spacecraft position `\mathbf{r} = r \hat{r}` in inertial coordinates. -/
def geocentricPosition (p f g h k L : ℝ) : Fin 3 → ℝ :=
  fun i ↦ equinoctialRadius p f g L * rtnRadial h k L i

theorem geocentricPosition_apply (p f g h k L : ℝ) (i : Fin 3) :
    geocentricPosition p f g h k L i = equinoctialRadius p f g L * rtnRadial h k L i := by
  unfold geocentricPosition; rfl

/-- Euclidean inner product on `Fin 3 → ℝ`. -/
def vecDot3 (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

theorem vecDot3_def (u v : Fin 3 → ℝ) :
    vecDot3 u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  unfold vecDot3; rfl

/-- Euclidean squared norm on `Fin 3 → ℝ`. -/
def vecNormSq3 (u : Fin 3 → ℝ) : ℝ :=
  vecDot3 u u

theorem vecNormSq3_def (u : Fin 3 → ℝ) : vecNormSq3 u = vecDot3 u u := by
  unfold vecNormSq3; rfl

/-- Euclidean norm on `Fin 3 → ℝ`. -/
def vecNorm3 (u : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (vecNormSq3 u)

theorem vecNorm3_def (u : Fin 3 → ℝ) : vecNorm3 u = Real.sqrt (vecNormSq3 u) := by
  unfold vecNorm3; rfl

theorem vecNormSq3_nonneg (u : Fin 3 → ℝ) : 0 ≤ vecNormSq3 u := by
  unfold vecNormSq3 vecDot3
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

theorem vecNorm3_nonneg (u : Fin 3 → ℝ) : 0 ≤ vecNorm3 u :=
  Real.sqrt_nonneg _

theorem vecNorm3_sq (u : Fin 3 → ℝ) : vecNorm3 u ^ 2 = vecNormSq3 u :=
  Real.sq_sqrt (vecNormSq3_nonneg u)

/-- Orthonormality of the RTN basis: `\hat{r}` is a unit vector. -/
theorem rtnRadial_normSq (h k L : ℝ) : vecNormSq3 (rtnRadial h k L) = 1 := by
  unfold vecNormSq3 vecDot3 rtnRadial equinoctialS2
  have hs : 1 + h ^ 2 + k ^ 2 ≠ 0 := by nlinarith [sq_nonneg h, sq_nonneg k]
  field_simp [hs]
  trans (1 + h ^ 2 + k ^ 2) ^ 2 * (Real.cos L ^ 2 + Real.sin L ^ 2)
  · ring
  · rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Orthonormality of the RTN basis: `\hat{t}` is a unit vector. -/
theorem rtnTransverse_normSq (h k L : ℝ) : vecNormSq3 (rtnTransverse h k L) = 1 := by
  unfold vecNormSq3 vecDot3 rtnTransverse equinoctialS2
  have hs : 1 + h ^ 2 + k ^ 2 ≠ 0 := by nlinarith [sq_nonneg h, sq_nonneg k]
  field_simp [hs]
  trans (1 + h ^ 2 + k ^ 2) ^ 2 * (Real.cos L ^ 2 + Real.sin L ^ 2)
  · ring
  · rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Orthonormality of the RTN basis: `\hat{n}` is a unit vector. -/
theorem rtnNormal_normSq (h k : ℝ) : vecNormSq3 (rtnNormal h k) = 1 := by
  unfold vecNormSq3 vecDot3 rtnNormal equinoctialS2
  have hs : 1 + h ^ 2 + k ^ 2 ≠ 0 := by nlinarith [sq_nonneg h, sq_nonneg k]
  field_simp [hs]
  ring

/-- Orthogonality of `\hat{r}` and `\hat{t}`. -/
theorem rtnRadial_dot_rtnTransverse (h k L : ℝ) :
    vecDot3 (rtnRadial h k L) (rtnTransverse h k L) = 0 := by
  unfold vecDot3 rtnRadial rtnTransverse equinoctialS2
  have hs : 1 + h ^ 2 + k ^ 2 ≠ 0 := by nlinarith [sq_nonneg h, sq_nonneg k]
  field_simp [hs]
  ring

/-- Orthogonality of `\hat{r}` and `\hat{n}`. -/
theorem rtnRadial_dot_rtnNormal (h k L : ℝ) :
    vecDot3 (rtnRadial h k L) (rtnNormal h k) = 0 := by
  unfold vecDot3 rtnRadial rtnNormal equinoctialS2
  have hs : 1 + h ^ 2 + k ^ 2 ≠ 0 := by nlinarith [sq_nonneg h, sq_nonneg k]
  field_simp [hs]
  ring

/-- Orthogonality of `\hat{t}` and `\hat{n}`. -/
theorem rtnTransverse_dot_rtnNormal (h k L : ℝ) :
    vecDot3 (rtnTransverse h k L) (rtnNormal h k) = 0 := by
  unfold vecDot3 rtnTransverse rtnNormal equinoctialS2
  have hs : 1 + h ^ 2 + k ^ 2 ≠ 0 := by nlinarith [sq_nonneg h, sq_nonneg k]
  field_simp [hs]
  ring

/-- The Euclidean norm of `geocentricPosition p f g h k L` equals `r = p / w` when `0 ≤ r`. -/
theorem geocentricPosition_norm {p f g h k L : ℝ} (hr : 0 ≤ equinoctialRadius p f g L) :
    vecNorm3 (geocentricPosition p f g h k L) = equinoctialRadius p f g L := by
  unfold vecNorm3 vecNormSq3 vecDot3 geocentricPosition
  have hsq :
      (equinoctialRadius p f g L * rtnRadial h k L 0) *
          (equinoctialRadius p f g L * rtnRadial h k L 0) +
        (equinoctialRadius p f g L * rtnRadial h k L 1) *
          (equinoctialRadius p f g L * rtnRadial h k L 1) +
        (equinoctialRadius p f g L * rtnRadial h k L 2) *
          (equinoctialRadius p f g L * rtnRadial h k L 2) =
      equinoctialRadius p f g L ^ 2 * vecNormSq3 (rtnRadial h k L) := by
    unfold vecNormSq3 vecDot3
    ring
  rw [hsq, rtnRadial_normSq, mul_one, Real.sqrt_sq hr]

/-! ### 3. Expanded 8-State Vector and Normalized Time (Eqs. 2–4) -/

/-- Expanded 8-dimensional state vector `\mathbf{x} = [p, f, g, h, k, L, t, \alpha]^T` (Eq. 2). -/
def expandedState (p f g h k L t α : ℝ) : Fin 8 → ℝ :=
  fun i ↦
    match i with
    | 0 => p
    | 1 => f
    | 2 => g
    | 3 => h
    | 4 => k
    | 5 => L
    | 6 => t
    | 7 => α

@[simp]
theorem expandedState_zero (p f g h k L t α : ℝ) :
    expandedState p f g h k L t α 0 = p := by
  unfold expandedState; rfl

@[simp]
theorem expandedState_one (p f g h k L t α : ℝ) :
    expandedState p f g h k L t α 1 = f := by
  unfold expandedState; rfl

@[simp]
theorem expandedState_two (p f g h k L t α : ℝ) :
    expandedState p f g h k L t α 2 = g := by
  unfold expandedState; rfl

@[simp]
theorem expandedState_three (p f g h k L t α : ℝ) :
    expandedState p f g h k L t α 3 = h := by
  unfold expandedState; rfl

@[simp]
theorem expandedState_four (p f g h k L t α : ℝ) :
    expandedState p f g h k L t α 4 = k := by
  unfold expandedState; rfl

@[simp]
theorem expandedState_five (p f g h k L t α : ℝ) :
    expandedState p f g h k L t α 5 = L := by
  unfold expandedState; rfl

@[simp]
theorem expandedState_six (p f g h k L t α : ℝ) :
    expandedState p f g h k L t α 6 = t := by
  unfold expandedState; rfl

@[simp]
theorem expandedState_seven (p f g h k L t α : ℝ) :
    expandedState p f g h k L t α 7 = α := by
  unfold expandedState; rfl

/-- Normalized time variable `\tau = t / \alpha` running from `0` to `1` (Eq. 3). -/
def normalizedTime (t α : ℝ) : ℝ :=
  t / α

theorem normalizedTime_def (t α : ℝ) : normalizedTime t α = t / α := by
  unfold normalizedTime; rfl

/-- Chain rule for normalized time differentiation: `d/d\tau = \alpha \, d/dt` (Eq. 4). -/
theorem hasDerivAt_tau_chain {y : ℝ → ℝ} {y' α τ : ℝ} (hy : HasDerivAt y y' (α * τ)) :
    HasDerivAt (fun s ↦ y (α * s)) (α * y') τ := by
  have hlin : HasDerivAt (fun s ↦ α * s) α τ := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hzero : (fun h : ℝ ↦ α * (τ + h) - α * τ - h • α) = fun _ ↦ (0 : ℝ) := by
      ext h; simp [smul_eq_mul]; ring
    rw [hzero]
    exact Asymptotics.isLittleO_zero _ _
  simpa [Function.comp_def, mul_comm] using hy.comp τ hlin

/-! ### 4. Conical Shadow Eclipsing Function and Indicator (Eqs. 5–6, Fig. 1) -/

/-- Apparent angular radius `\Theta_S = \arcsin(R_S / \|\mathbf{r}_S - \mathbf{r}\|)` of the Sun
seen from the spacecraft (Eq. 5). -/
def eclipsingThetaS (R_S : ℝ) (r_S r : Fin 3 → ℝ) : ℝ :=
  Real.arcsin (R_S / vecNorm3 (r_S - r))

/-- Apparent angular radius `\Theta_E = \arcsin(R_E / \|\mathbf{r}\|)` of the Earth seen from
the spacecraft (Eq. 5). -/
def eclipsingThetaE (R_E : ℝ) (r : Fin 3 → ℝ) : ℝ :=
  Real.arcsin (R_E / vecNorm3 r)

/-- Angular separation `\Psi = \arccos(-\hat{\mathbf{r}} \cdot (\mathbf{r}_S - \mathbf{r}) /
\|\mathbf{r}_S - \mathbf{r}\|)` between Earth and Sun centers as seen from the spacecraft
(Eq. 5). -/
def eclipsingPsi (r_S r : Fin 3 → ℝ) : ℝ :=
  Real.arccos (-(vecDot3 r (r_S - r) / (vecNorm3 r * vecNorm3 (r_S - r))))

/-- Conical shadow eclipsing function `E(\mathbf{r}_S, \mathbf{r}) = \Theta_S + \Theta_E - \Psi`
(Eq. 5): `E < 0` in full sunlight, `E > 0` in umbra, penumbra, or antumbra. -/
def eclipsingFunction (R_S R_E : ℝ) (r_S r : Fin 3 → ℝ) : ℝ :=
  eclipsingThetaS R_S r_S r + eclipsingThetaE R_E r - eclipsingPsi r_S r

theorem eclipsingFunction_def (R_S R_E : ℝ) (r_S r : Fin 3 → ℝ) :
    eclipsingFunction R_S R_E r_S r =
      eclipsingThetaS R_S r_S r + eclipsingThetaE R_E r - eclipsingPsi r_S r := by
  unfold eclipsingFunction; rfl

/-- Discontinuous eclipsing thrust-enabling factor `k_e(E)` (Eq. 6): `1` when `E < 0` (sunlight)
and `0` otherwise (eclipse). -/
def discontinuousEclipseFactor (E : ℝ) : ℝ :=
  if E < 0 then 1 else 0

theorem discontinuousEclipseFactor_def (E : ℝ) :
    discontinuousEclipseFactor E = if E < 0 then 1 else 0 := by
  unfold discontinuousEclipseFactor; rfl

@[simp]
theorem discontinuousEclipseFactor_of_neg {E : ℝ} (hE : E < 0) :
    discontinuousEclipseFactor E = 1 := by
  simp [discontinuousEclipseFactor, hE]

@[simp]
theorem discontinuousEclipseFactor_of_nonneg {E : ℝ} (hE : 0 ≤ E) :
    discontinuousEclipseFactor E = 0 := by
  simp [discontinuousEclipseFactor, not_lt.mpr hE]

theorem discontinuousEclipseFactor_mem_Icc (E : ℝ) :
    discontinuousEclipseFactor E ∈ Set.Icc (0 : ℝ) 1 := by
  unfold discontinuousEclipseFactor
  split_ifs <;> simp

/-- When the spacecraft is on the sunward side
(`\mathbf{r} \cdot (\mathbf{r}_S - \mathbf{r}) \ge 0`) and `\Theta_S + \Theta_E < \pi / 2`,
the conical eclipsing function `E` is strictly negative. -/
theorem eclipsingFunction_neg_of_sunward {R_S R_E : ℝ} {r_S r : Fin 3 → ℝ}
    (hr : 0 < vecNorm3 r) (hsr : 0 < vecNorm3 (r_S - r))
    (hsun : 0 ≤ vecDot3 r (r_S - r))
    (hang : eclipsingThetaS R_S r_S r + eclipsingThetaE R_E r < Real.pi / 2) :
    eclipsingFunction R_S R_E r_S r < 0 := by
  rw [eclipsingFunction_def]
  have hnonpos : -(vecDot3 r (r_S - r) / (vecNorm3 r * vecNorm3 (r_S - r))) ≤ 0 := by
    have hdiv : 0 ≤ vecDot3 r (r_S - r) / (vecNorm3 r * vecNorm3 (r_S - r)) :=
      div_nonneg hsun (mul_nonneg hr.le hsr.le)
    linarith
  have hpsi : Real.pi / 2 ≤ eclipsingPsi r_S r := by
    unfold eclipsingPsi
    exact Real.pi_div_two_le_arccos.mpr hnonpos
  linarith

/-! ### 5. Gauss Variational Matrices and Unaveraged Equations of Motion (Eqs. 7–9, Appendix) -/

/-- Drift vector `\mathbf{A}(\mathbf{x}) \in \mathbb{R}^8` for the expanded modified equinoctial
state (Appendix). -/
def gaussMatrixA (μ : ℝ) (x : Fin 8 → ℝ) : Fin 8 → ℝ :=
  fun i ↦
    match i with
    | 5 => Real.sqrt (μ * x 0) * equinoctialW (x 1) (x 2) (x 5) ^ 2 / x 0 ^ 2
    | 6 => 1
    | _ => 0

@[simp]
theorem gaussMatrixA_zero (μ : ℝ) (x : Fin 8 → ℝ) : gaussMatrixA μ x 0 = 0 := by
  unfold gaussMatrixA; rfl

@[simp]
theorem gaussMatrixA_one (μ : ℝ) (x : Fin 8 → ℝ) : gaussMatrixA μ x 1 = 0 := by
  unfold gaussMatrixA; rfl

@[simp]
theorem gaussMatrixA_two (μ : ℝ) (x : Fin 8 → ℝ) : gaussMatrixA μ x 2 = 0 := by
  unfold gaussMatrixA; rfl

@[simp]
theorem gaussMatrixA_three (μ : ℝ) (x : Fin 8 → ℝ) : gaussMatrixA μ x 3 = 0 := by
  unfold gaussMatrixA; rfl

@[simp]
theorem gaussMatrixA_four (μ : ℝ) (x : Fin 8 → ℝ) : gaussMatrixA μ x 4 = 0 := by
  unfold gaussMatrixA; rfl

@[simp]
theorem gaussMatrixA_five (μ : ℝ) (x : Fin 8 → ℝ) :
    gaussMatrixA μ x 5 =
      Real.sqrt (μ * x 0) * equinoctialW (x 1) (x 2) (x 5) ^ 2 / x 0 ^ 2 := by
  unfold gaussMatrixA; rfl

@[simp]
theorem gaussMatrixA_six (μ : ℝ) (x : Fin 8 → ℝ) : gaussMatrixA μ x 6 = 1 := by
  unfold gaussMatrixA; rfl

@[simp]
theorem gaussMatrixA_seven (μ : ℝ) (x : Fin 8 → ℝ) : gaussMatrixA μ x 7 = 0 := by
  unfold gaussMatrixA; rfl

/-- Control-influence matrix `\mathbf{B}(\mathbf{x}) \in \mathbb{R}^{8 \times 3}` in the RTN
frame for the expanded modified equinoctial state (Appendix). -/
def gaussMatrixB (μ : ℝ) (x : Fin 8 → ℝ) : Matrix (Fin 8) (Fin 3) ℝ :=
  let p := x 0
  let f := x 1
  let g := x 2
  let h := x 3
  let k := x 4
  let L := x 5
  let w := equinoctialW f g L
  let s2 := equinoctialS2 h k
  let c := Real.sqrt (p / μ)
  let hk := h * Real.sin L - k * Real.cos L
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => c * (2 * p / w)
    | 0, 2 => 0
    | 1, 0 => c * Real.sin L
    | 1, 1 => c * (((w + 1) * Real.cos L + f) / w)
    | 1, 2 => -c * (g * hk / w)
    | 2, 0 => -c * Real.cos L
    | 2, 1 => c * (((w + 1) * Real.sin L + g) / w)
    | 2, 2 => c * (f * hk / w)
    | 3, 0 => 0
    | 3, 1 => 0
    | 3, 2 => c * (s2 * Real.cos L / (2 * w))
    | 4, 0 => 0
    | 4, 1 => 0
    | 4, 2 => c * (s2 * Real.sin L / (2 * w))
    | 5, 0 => 0
    | 5, 1 => 0
    | 5, 2 => c * (hk / w)
    | 6, _ => 0
    | 7, _ => 0

@[simp]
theorem gaussMatrixB_apply (μ : ℝ) (x : Fin 8 → ℝ) (i : Fin 8) (j : Fin 3) :
    gaussMatrixB μ x i j =
      let p := x 0
      let f := x 1
      let g := x 2
      let h := x 3
      let k := x 4
      let L := x 5
      let w := equinoctialW f g L
      let s2 := equinoctialS2 h k
      let c := Real.sqrt (p / μ)
      let hk := h * Real.sin L - k * Real.cos L
      match i, j with
      | 0, 0 => 0
      | 0, 1 => c * (2 * p / w)
      | 0, 2 => 0
      | 1, 0 => c * Real.sin L
      | 1, 1 => c * (((w + 1) * Real.cos L + f) / w)
      | 1, 2 => -c * (g * hk / w)
      | 2, 0 => -c * Real.cos L
      | 2, 1 => c * (((w + 1) * Real.sin L + g) / w)
      | 2, 2 => c * (f * hk / w)
      | 3, 0 => 0
      | 3, 1 => 0
      | 3, 2 => c * (s2 * Real.cos L / (2 * w))
      | 4, 0 => 0
      | 4, 1 => 0
      | 4, 2 => c * (s2 * Real.sin L / (2 * w))
      | 5, 0 => 0
      | 5, 1 => 0
      | 5, 2 => c * (hk / w)
      | 6, _ => 0
      | 7, _ => 0 := by
  unfold gaussMatrixB; rfl

/-- Effective exhaust velocity `c = g_0 I_{\mathrm{SP}}` (Eq. 7). -/
def exhaustVelocity (g₀ isp : ℝ) : ℝ :=
  g₀ * isp

theorem exhaustVelocity_def (g₀ isp : ℝ) : exhaustVelocity g₀ isp = g₀ * isp := by
  unfold exhaustVelocity; rfl

/-- Thrust magnitude `T = T_{\min} + (T_{\max} - T_{\min}) k_e \sigma` (Eq. 9). -/
def thrustMagnitude (tMin tMax ke σ : ℝ) : ℝ :=
  tMin + (tMax - tMin) * ke * σ

theorem thrustMagnitude_def (tMin tMax ke σ : ℝ) :
    thrustMagnitude tMin tMax ke σ = tMin + (tMax - tMin) * ke * σ := by
  unfold thrustMagnitude; rfl

/-- Unaveraged mass rate of change `dm / d\tau = -\alpha T / c` (Eq. 7). -/
def unaveragedMassDeriv (α tMin tMax g₀ isp ke σ : ℝ) : ℝ :=
  -α * (thrustMagnitude tMin tMax ke σ / exhaustVelocity g₀ isp)

theorem unaveragedMassDeriv_def (α tMin tMax g₀ isp ke σ : ℝ) :
    unaveragedMassDeriv α tMin tMax g₀ isp ke σ =
      -α * (thrustMagnitude tMin tMax ke σ / exhaustVelocity g₀ isp) := by
  unfold unaveragedMassDeriv; rfl

/-- Unaveraged expanded-state dynamics `d\mathbf{x} / d\tau = \alpha \mathbf{A}(\mathbf{x}) +
\alpha \mathbf{B}(\mathbf{x}) (\hat{\mathbf{u}} T / m + \bm{\gamma})` (Eq. 8). -/
def unaveragedStateDeriv (μ α tMin tMax ke σ m : ℝ) (x : Fin 8 → ℝ)
    (uHat γ : Fin 3 → ℝ) : Fin 8 → ℝ :=
  let T := thrustMagnitude tMin tMax ke σ
  fun i ↦ α * gaussMatrixA μ x i +
    α * ∑ j : Fin 3, gaussMatrixB μ x i j * (uHat j * (T / m) + γ j)

theorem unaveragedStateDeriv_apply (μ α tMin tMax ke σ m : ℝ) (x : Fin 8 → ℝ)
    (uHat γ : Fin 3 → ℝ) (i : Fin 8) :
    unaveragedStateDeriv μ α tMin tMax ke σ m x uHat γ i =
      α * gaussMatrixA μ x i +
        α * ∑ j : Fin 3, gaussMatrixB μ x i j *
          (uHat j * (thrustMagnitude tMin tMax ke σ / m) + γ j) := by
  unfold unaveragedStateDeriv; rfl

/-- Oblateness `J_2` perturbation acceleration `\bm{\gamma}_{J_2}` in the RTN frame expressed in
modified equinoctial elements (`sec:GTOtoGEO`, Eq. 47). -/
def j2PerturbationRTN (μ J2 R_E p f g h k L : ℝ) : Fin 3 → ℝ :=
  fun i ↦
    let r := equinoctialRadius p f g L
    let s2 := equinoctialS2 h k
    let hkSin := h * Real.sin L - k * Real.cos L
    let hkCos := h * Real.cos L + k * Real.sin L
    match i with
    | 0 => -(3 * μ * J2 * R_E ^ 2) / (2 * r ^ 4) * (1 - 12 * hkSin ^ 2 / s2 ^ 2)
    | 1 => -(12 * μ * J2 * R_E ^ 2) / r ^ 4 * (hkSin * hkCos / s2 ^ 2)
    | 2 => -(6 * μ * J2 * R_E ^ 2) / r ^ 4 * (hkSin * (1 - h ^ 2 - k ^ 2) / s2 ^ 2)

@[simp]
theorem j2PerturbationRTN_zero (μ J2 R_E p f g h k L : ℝ) :
    j2PerturbationRTN μ J2 R_E p f g h k L 0 =
      -(3 * μ * J2 * R_E ^ 2) / (2 * equinoctialRadius p f g L ^ 4) *
        (1 - 12 * (h * Real.sin L - k * Real.cos L) ^ 2 / equinoctialS2 h k ^ 2) := by
  unfold j2PerturbationRTN; rfl

@[simp]
theorem j2PerturbationRTN_one (μ J2 R_E p f g h k L : ℝ) :
    j2PerturbationRTN μ J2 R_E p f g h k L 1 =
      -(12 * μ * J2 * R_E ^ 2) / equinoctialRadius p f g L ^ 4 *
        ((h * Real.sin L - k * Real.cos L) * (h * Real.cos L + k * Real.sin L) /
          equinoctialS2 h k ^ 2) := by
  unfold j2PerturbationRTN; rfl

@[simp]
theorem j2PerturbationRTN_two (μ J2 R_E p f g h k L : ℝ) :
    j2PerturbationRTN μ J2 R_E p f g h k L 2 =
      -(6 * μ * J2 * R_E ^ 2) / equinoctialRadius p f g L ^ 4 *
        ((h * Real.sin L - k * Real.cos L) * (1 - h ^ 2 - k ^ 2) /
          equinoctialS2 h k ^ 2) := by
  unfold j2PerturbationRTN; rfl

/-- Verbatim `J_2` perturbation acceleration as printed in Section 5.2, Eq. (47)
(`main_updated.tex`, lines 505–507), with missing square in `\gamma_R` and swapped `(h, k)` in
`\gamma_N` (for errata verification). -/
def j2PerturbationRTNPaper (μ J2 R_E p f g h k L : ℝ) : Fin 3 → ℝ :=
  fun i ↦
    let r := equinoctialRadius p f g L
    let s2 := equinoctialS2 h k
    let hkSin := h * Real.sin L - k * Real.cos L
    let hkCos := h * Real.cos L + k * Real.sin L
    let khSin := k * Real.sin L - h * Real.cos L
    match i with
    | 0 => -(3 * μ * J2 * R_E ^ 2) / (2 * r ^ 4) * (1 - 12 * hkSin / s2 ^ 2)
    | 1 => -(12 * μ * J2 * R_E ^ 2) / r ^ 4 * (hkSin * hkCos / s2 ^ 2)
    | 2 => -(6 * μ * J2 * R_E ^ 2) / r ^ 4 * (khSin * (-h ^ 2 - k ^ 2 + 1) / s2 ^ 2)

/-- Compiling counterexample showing both discrepancies in printed Eq. (47)
(`j2PerturbationRTNPaper`) on an inclined circular orbit (`p = 1, f = g = 0, h = 1/2, k = 0`):
(1) at the ascending node `L = 0` (latitude `0`), the true normal `J_2` acceleration vanishes
(`γ_N = 0`), whereas `j2PerturbationRTNPaper ... 2 = 36 / 25 ≠ 0`;
(2) at `L = π / 2`, reversing `(h, k) ↦ (-h, -k)` preserves the true radial `J_2` acceleration
(`γ_R = 69 / 50`), whereas `j2PerturbationRTNPaper ... 0` changes from `213 / 50` to `-363 / 50`. -/
theorem eq47_j2_perturbation_counterexample :
    j2PerturbationRTN 1 1 1 1 0 0 (1 / 2) 0 0 2 = 0 ∧
      j2PerturbationRTNPaper 1 1 1 1 0 0 (1 / 2) 0 0 2 = 36 / 25 ∧
      j2PerturbationRTN 1 1 1 1 0 0 (1 / 2) 0 (Real.pi / 2) 0 =
        j2PerturbationRTN 1 1 1 1 0 0 (-(1 / 2)) 0 (Real.pi / 2) 0 ∧
      j2PerturbationRTNPaper 1 1 1 1 0 0 (1 / 2) 0 (Real.pi / 2) 0 = 213 / 50 ∧
      j2PerturbationRTNPaper 1 1 1 1 0 0 (-(1 / 2)) 0 (Real.pi / 2) 0 = -363 / 50 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [equinoctialRadius_def, equinoctialW_def, equinoctialS2_def]
  · unfold j2PerturbationRTNPaper
    simp only [equinoctialRadius_def, equinoctialW_def, equinoctialS2_def, Real.sin_zero,
      Real.cos_zero]
    norm_num
  · simp only [j2PerturbationRTN_zero, equinoctialRadius_def, equinoctialW_def, equinoctialS2_def,
      Real.sin_pi_div_two, Real.cos_pi_div_two]
    norm_num
  · unfold j2PerturbationRTNPaper
    simp only [equinoctialRadius_def, equinoctialW_def, equinoctialS2_def, Real.sin_pi_div_two,
      Real.cos_pi_div_two]
    norm_num
  · unfold j2PerturbationRTNPaper
    simp only [equinoctialRadius_def, equinoctialW_def, equinoctialS2_def, Real.sin_pi_div_two,
      Real.cos_pi_div_two]
    norm_num

end

end

end Papers.arxiv_2505_11660
