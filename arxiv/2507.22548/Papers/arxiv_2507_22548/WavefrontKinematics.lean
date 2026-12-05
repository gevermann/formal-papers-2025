module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gavin R. Putland, "The cycloid as
   brachistochrone: A one-page proof, from first principles, without calculus", arXiv:2507.22548
   (v1), https://arxiv.org/abs/2507.22548v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22548.CycloidGeometry
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Wavefront Kinematics, Gravitational Energy Conservation, and Optical Refraction

Formalizes the kinematic equations (1)–(5), the wavefront crossing-time fields $t_\pm(x, y)$
and their eikonal gradient bounds, and the optical interpretation (Snell's law in a horizontally
stratified medium) from Putland (`arXiv:2507.22548v1`).

## Main declarations

- `Papers.arxiv_2507_22548.normalWaveSpeed` and `Papers.arxiv_2507_22548.normal_speed_ratio`:
  Normal speed $v = u \cos\phi$ of a horizontally translating cycloid (Equation 1).
- `Papers.arxiv_2507_22548.invertedCycloid_y_eq_neg_two_a_cos_sq`: Depth relation
  $y = -2a \cos^2\phi$ along the inverted cycloid (Equation 2).
- `Papers.arxiv_2507_22548.wavefront_kinematic_identity`: Elimination of $\cos\phi$ giving
  $\frac{1}{2}v^2 + \frac{u^2}{4a}y = 0$ (Equation 3).
- `Papers.arxiv_2507_22548.gravitationalSpeed` and
  `Papers.arxiv_2507_22548.gravitational_energy_conservation`: Conservation of energy
  $\frac{1}{2}v^2 + gy = 0$ under uniform gravity $g$ (Equation 4).
- `Papers.arxiv_2507_22548.matchingHorizontalSpeed` and
  `Papers.arxiv_2507_22548.wavefront_matches_gravitational_speed`: Matching horizontal wavefront
  speed $u = \sqrt{4ga}$ (Equation 5).
- `Papers.arxiv_2507_22548.wavefrontTimeRight` and `Papers.arxiv_2507_22548.wavefrontTimeLeft`:
  Global wavefront crossing-time potentials on $\{y \le 0\}$ with eikonal gradient bound
  $\|\nabla t_\pm\| \le 1 / \sqrt{-2gy}$.
- `Papers.arxiv_2507_22548.snells_law_stratified_medium`: Snell's law $v / \sin\alpha = u$ in a
  horizontally stratified medium.

## Source correspondence

- `brach2.tex` lines 91–180 (Equations (1)–(5) and Optical
  interpretation) and diagram `fbrach.pdf` (`fbrach.png`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_22548

/-- Normal speed $v = \langle (u, 0), \hat{n}_{PG} \rangle$ of the cycloid $HPF$ translating
horizontally in the $+x$ direction at speed $u$. -/
noncomputable def normalWaveSpeed (u ϕ : ℝ) : ℝ :=
  inner ℝ (vec2 u 0) (waveNormalUnit ϕ)

/-- Explicit formula $v = u \cos\phi$ for the normal speed of the traveling cycloid $HPF$. -/
theorem normalWaveSpeed_eq (u ϕ : ℝ) : normalWaveSpeed u ϕ = u * Real.cos ϕ := by
  unfold normalWaveSpeed
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, vec2_zero, vec2_one,
    waveNormalUnit_zero_coord, waveNormalUnit_one_coord]
  ring

/-- **Equation (1)** (`e-v-u`): ratio $v / u = \cos\phi$ of the normal speed $v$ of cycloid $HPF$
to its horizontal speed $u$. -/
theorem normal_speed_ratio {u : ℝ} (hu : u ≠ 0) (ϕ : ℝ) :
    normalWaveSpeed u ϕ / u = Real.cos ϕ := by
  rw [normalWaveSpeed_eq, mul_div_cancel_left₀ _ hu]

/-- **Equation (2)** (`e-y-ph`): depth $y = -2a \cos^2\phi$ at point $P(\theta)$ of the
inverted cycloid, where $\phi = (\pi - \theta)/2$. -/
theorem invertedCycloid_y_eq_neg_two_a_cos_sq (a θ : ℝ) :
    invertedCycloid a θ 1 = -2 * a * (Real.cos (chordAngle θ)) ^ 2 := by
  rw [cos_chordAngle, invertedCycloid_one_coord]
  have hθ2 : 2 * (θ / 2) = θ := by ring
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (θ / 2)
    have h2 := Real.sin_sq_add_cos_sq (θ / 2)
    rw [hθ2] at h1
    linarith
  rw [hcos]
  ring

/-- **Equation (3)** (`e-kine`): eliminating $\cos\phi$ between Equations (1) and (2) yields
$\frac{1}{2}v^2 + \frac{u^2}{4a}y = 0$. -/
theorem wavefront_kinematic_identity {a : ℝ} (ha : a ≠ 0) (u θ : ℝ) :
    1 / 2 * (normalWaveSpeed u (chordAngle θ)) ^ 2 +
      (u ^ 2 / (4 * a)) * (invertedCycloid a θ 1) = 0 := by
  rw [normalWaveSpeed_eq, invertedCycloid_y_eq_neg_two_a_cos_sq]
  field_simp
  ring

/-- Gravitational speed $v(y) = \sqrt{-2gy}$ of a particle released from rest at $y = 0$ in a
uniform downward gravitational field $g \ge 0$ at height $y \le 0$. -/
noncomputable def gravitationalSpeed (g y : ℝ) : ℝ := Real.sqrt (-2 * g * y)

theorem gravitationalSpeed_eq (g y : ℝ) :
    gravitationalSpeed g y = Real.sqrt (-2 * g * y) := by
  simp [gravitationalSpeed]

lemma gravitationalSpeed_nonneg (g y : ℝ) : 0 ≤ gravitationalSpeed g y :=
  Real.sqrt_nonneg _

/-- **Equation (4)** (`e-energy`): conservation of mechanical energy per unit mass
$\frac{1}{2}v^2 + gy = 0$ for a particle released from rest at $y = 0$. -/
theorem gravitational_energy_conservation {g y : ℝ} (hg : 0 ≤ g) (hy : y ≤ 0) :
    1 / 2 * (gravitationalSpeed g y) ^ 2 + g * y = 0 := by
  unfold gravitationalSpeed
  have hnonneg : 0 ≤ -2 * g * y := by nlinarith
  rw [Real.sq_sqrt hnonneg]
  ring

/-- Equivalence between the energy equation $\frac{1}{2}v^2 + gy = 0$ and $v = \sqrt{-2gy}$ for
nonnegative speed $v \ge 0$ and $y \le 0$. -/
theorem gravitational_energy_iff_speed {g y v : ℝ} (hg : 0 ≤ g) (hy : y ≤ 0) (hv : 0 ≤ v) :
    1 / 2 * v ^ 2 + g * y = 0 ↔ v = gravitationalSpeed g y := by
  have hnonneg : 0 ≤ -2 * g * y := by nlinarith
  constructor
  · intro he
    have hsq : v ^ 2 = -2 * g * y := by linarith
    unfold gravitationalSpeed
    rw [← hsq, Real.sqrt_sq hv]
  · rintro rfl
    exact gravitational_energy_conservation hg hy

/-- **Equation (5)** (`e-u-a`): horizontal speed $u = \sqrt{4ga}$ matching the wavefront
kinematic identity (3) with gravitational energy conservation (4). -/
noncomputable def matchingHorizontalSpeed (g a : ℝ) : ℝ := Real.sqrt (4 * g * a)

theorem matchingHorizontalSpeed_eq (g a : ℝ) :
    matchingHorizontalSpeed g a = Real.sqrt (4 * g * a) := by
  simp [matchingHorizontalSpeed]

theorem matchingHorizontalSpeed_pos {g a : ℝ} (hg : 0 < g) (ha : 0 < a) :
    0 < matchingHorizontalSpeed g a :=
  Real.sqrt_pos.mpr (by positivity)

theorem matchingHorizontalSpeed_sq {g a : ℝ} (hg : 0 ≤ g) (ha : 0 ≤ a) :
    (matchingHorizontalSpeed g a) ^ 2 = 4 * g * a :=
  Real.sq_sqrt (by positivity)

/-- With $u = \sqrt{4ga}$, the normal speed $v = u \cos\phi$ of the traveling cycloid $HPF$ at
$P(\theta)$ equals the gravitational speed $v(y) = \sqrt{-2gy}$ for all $\theta \in [0, 2\pi]$. -/
theorem wavefront_matches_gravitational_speed {g a θ : ℝ} (hg : 0 ≤ g) (ha : 0 < a)
    (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2 * Real.pi) :
    normalWaveSpeed (matchingHorizontalSpeed g a) (chordAngle θ) =
      gravitationalSpeed g (invertedCycloid a θ 1) := by
  have hu_nonneg : 0 ≤ matchingHorizontalSpeed g a := Real.sqrt_nonneg _
  have hcos_nonneg : 0 ≤ Real.cos (chordAngle θ) := by
    rw [cos_chordAngle]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hv_nonneg : 0 ≤ normalWaveSpeed (matchingHorizontalSpeed g a) (chordAngle θ) := by
    rw [normalWaveSpeed_eq]
    positivity
  have hy_nonpos : invertedCycloid a θ 1 ≤ 0 := by
    rw [invertedCycloid_y_eq_neg_two_a_cos_sq]
    have : 0 ≤ Real.cos (chordAngle θ) ^ 2 := sq_nonneg _
    nlinarith
  refine (gravitational_energy_iff_speed hg hy_nonpos hv_nonneg).mp ?_
  have hkin := wavefront_kinematic_identity (ne_of_gt ha) (matchingHorizontalSpeed g a) θ
  rw [matchingHorizontalSpeed_sq hg (le_of_lt ha)] at hkin
  have hcancel : 4 * g * a / (4 * a) = g := by
    have ha_ne : a ≠ 0 := ne_of_gt ha
    field_simp
  rwa [hcancel] at hkin

/-- Angle $\alpha = \pi/2 - \phi$ between the wave-normal $PG$ and the downward vertical normal
$(0, -1)$ to the horizontal strata $y = \mathrm{const}$. -/
noncomputable def strataWaveAngle (ϕ : ℝ) : ℝ := Real.pi / 2 - ϕ

theorem inner_waveNormalUnit_strataNormal (ϕ : ℝ) :
    inner ℝ (waveNormalUnit ϕ) (vec2 0 (-1)) = Real.cos (strataWaveAngle ϕ) := by
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_two, strataWaveAngle, Real.cos_pi_div_two_sub]

theorem sin_strataWaveAngle (ϕ : ℝ) : Real.sin (strataWaveAngle ϕ) = Real.cos ϕ := by
  simp [strataWaveAngle, Real.sin_pi_div_two_sub]

/-- **Optical interpretation (Snell's law in a stratified medium)**: $v / \sin\alpha = u$, so
$v / \sin\alpha$ is constant across all horizontal strata. -/
theorem snells_law_stratified_medium {u ϕ : ℝ} (hsin : Real.sin (strataWaveAngle ϕ) ≠ 0) :
    normalWaveSpeed u ϕ / Real.sin (strataWaveAngle ϕ) = u := by
  rw [normalWaveSpeed_eq, sin_strataWaveAngle]
  rw [sin_strataWaveAngle] at hsin
  exact mul_div_cancel_right₀ u hsin

/-- Along the cycloidal wavefront with $u = \sqrt{4ga}$, the gravitational propagation speed
$v(y) = \sqrt{-2gy}$ satisfies Snell's law $v(y) / \sin\alpha = \sqrt{4ga}$. -/
theorem snells_law_cycloid_wavefront {g a θ : ℝ} (hg : 0 < g) (ha : 0 < a)
    (hθ0 : 0 < θ) (hθ2 : θ < 2 * Real.pi) :
    gravitationalSpeed g (invertedCycloid a θ 1) /
      Real.sin (strataWaveAngle (chordAngle θ)) = matchingHorizontalSpeed g a := by
  rw [← wavefront_matches_gravitational_speed (le_of_lt hg) ha (le_of_lt hθ0) (le_of_lt hθ2)]
  apply snells_law_stratified_medium
  rw [sin_strataWaveAngle, cos_chordAngle]
  exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

/-- Local rolling angle $\psi(y) = \arccos(-1 - y/a) \in [0, \pi]$ on the bottom-rolling
cycloid $HPF$ at height $y \in [-2a, 0]$. -/
noncomputable def wavefrontAngle (a y : ℝ) : ℝ := Real.arccos (-1 - y / a)

theorem wavefrontAngle_eq (a y : ℝ) :
    wavefrontAngle a y = Real.arccos (-1 - y / a) := by
  simp [wavefrontAngle]

lemma wavefrontAngle_nonneg (a y : ℝ) : 0 ≤ wavefrontAngle a y :=
  Real.arccos_nonneg _

lemma wavefrontAngle_le_pi (a y : ℝ) : wavefrontAngle a y ≤ Real.pi :=
  Real.arccos_le_pi _

lemma cos_wavefrontAngle {a y : ℝ} (ha : 0 < a) (hy_low : -2 * a ≤ y) (hy_high : y ≤ 0) :
    Real.cos (wavefrontAngle a y) = -1 - y / a := by
  have ha_ne : a ≠ 0 := ne_of_gt ha
  apply Real.cos_arccos
  · have h1 : y / a ≤ 0 / a := div_le_div_of_nonneg_right hy_high (le_of_lt ha)
    rw [zero_div] at h1
    linarith
  · have h1 : (-2 * a) / a ≤ y / a := div_le_div_of_nonneg_right hy_low (le_of_lt ha)
    have h2 : (-2 * a) / a = -2 := by field_simp
    linarith

lemma wavefrontAngle_at_zero (a : ℝ) : wavefrontAngle a 0 = Real.pi := by
  simp [wavefrontAngle]

lemma wavefrontAngle_at_bottom {a : ℝ} (ha : 0 < a) : wavefrontAngle a (-2 * a) = 0 := by
  unfold wavefrontAngle
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have h1 : -1 - -2 * a / a = 1 := by field_simp; ring
  rw [h1, Real.arccos_one]

/-- Horizontal cycloid profile $f_{\mathrm{ext}}(y)$ equal to $a(\psi(y) - \sin\psi(y))$ for
$-2a \le y$ and $0$ for $y \le -2a$. -/
noncomputable def wavefrontProfile (a y : ℝ) : ℝ :=
  if -2 * a ≤ y then a * (wavefrontAngle a y - Real.sin (wavefrontAngle a y)) else 0

theorem wavefrontProfile_eq (a y : ℝ) :
    wavefrontProfile a y =
      if -2 * a ≤ y then a * (wavefrontAngle a y - Real.sin (wavefrontAngle a y)) else 0 := by
  simp [wavefrontProfile]

/-- Wavefront crossing-time field $t_+(x, y)$ for the rightward-advancing branch
($\psi \in [0, \pi]$) of the cycloidal wavefront $HPF$ moving horizontally at speed
$u = \sqrt{4ga}$. -/
noncomputable def wavefrontTimeRight (a g : ℝ) (p : Plane) : ℝ :=
  (p 0 - wavefrontProfile a (p 1)) / matchingHorizontalSpeed g a

theorem wavefrontTimeRight_eq (a g : ℝ) (p : Plane) :
    wavefrontTimeRight a g p =
      (p 0 - wavefrontProfile a (p 1)) / matchingHorizontalSpeed g a := by
  simp [wavefrontTimeRight]

/-- Wavefront crossing-time field $t_-(x, y)$ for the leftward-facing branch
($\psi \in [-\pi, 0]$) of the cycloidal wavefront $HPF$ moving horizontally at speed
$u = \sqrt{4ga}$. -/
noncomputable def wavefrontTimeLeft (a g : ℝ) (p : Plane) : ℝ :=
  (p 0 + wavefrontProfile a (p 1)) / matchingHorizontalSpeed g a

theorem wavefrontTimeLeft_eq (a g : ℝ) (p : Plane) :
    wavefrontTimeLeft a g p =
      (p 0 + wavefrontProfile a (p 1)) / matchingHorizontalSpeed g a := by
  simp [wavefrontTimeLeft]

lemma wavefrontProfile_at_zero {a : ℝ} (ha : 0 < a) :
    wavefrontProfile a 0 = a * Real.pi := by
  unfold wavefrontProfile
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith : -2 * a ≤ 0) h),
    wavefrontAngle_at_zero, Real.sin_pi, sub_zero]

lemma wavefrontProfile_of_le_bottom {a y : ℝ} (ha : 0 < a) (hy : y ≤ -2 * a) :
    wavefrontProfile a y = 0 := by
  unfold wavefrontProfile
  split_ifs with h
  · have heq : y = -2 * a := le_antisymm hy h
    subst heq
    rw [wavefrontAngle_at_bottom ha, Real.sin_zero, sub_zero, mul_zero]
  · rfl

/-- At the origin $O = (0, 0)$, the rightward wavefront passes at time $t_+(O) = -a\pi / u$. -/
theorem wavefrontTimeRight_origin {a g : ℝ} (ha : 0 < a) :
    wavefrontTimeRight a g origin2 = -(a * Real.pi) / matchingHorizontalSpeed g a := by
  unfold wavefrontTimeRight
  rw [origin2_zero, origin2_one, wavefrontProfile_at_zero ha, zero_sub]

/-- On the bottom line $y = -2a$, both crossing times equal $x / u$. -/
theorem wavefrontTimeRight_at_bottom {a g : ℝ} (ha : 0 < a) (x : ℝ) :
    wavefrontTimeRight a g (vec2 x (-2 * a)) = x / matchingHorizontalSpeed g a := by
  unfold wavefrontTimeRight
  rw [vec2_zero, vec2_one, wavefrontProfile_of_le_bottom ha le_rfl, sub_zero]

theorem wavefrontTimeLeft_at_bottom {a g : ℝ} (ha : 0 < a) (x : ℝ) :
    wavefrontTimeLeft a g (vec2 x (-2 * a)) = x / matchingHorizontalSpeed g a := by
  unfold wavefrontTimeLeft
  rw [vec2_zero, vec2_one, wavefrontProfile_of_le_bottom ha le_rfl, add_zero]

/-- On the descending half-arch $\theta \in [0, \pi]$ of the inverted cycloid $OPB$, the
wavefront crossing time is $t_+(P(\theta)) - t_+(O) = \theta \sqrt{a / g}$. -/
theorem wavefrontTimeRight_invertedCycloid {a g θ : ℝ} (ha : 0 < a) (hg : 0 < g)
    (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) :
    wavefrontTimeRight a g (invertedCycloid a θ) - wavefrontTimeRight a g origin2 =
      θ * Real.sqrt (a / g) := by
  have ha_ne0 : a ≠ 0 := ne_of_gt ha
  have hcos_ge : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hy_low : -2 * a ≤ invertedCycloid a θ 1 := by
    rw [invertedCycloid_one_coord]; nlinarith
  have hang : wavefrontAngle a (invertedCycloid a θ 1) = Real.pi - θ := by
    unfold wavefrontAngle
    rw [invertedCycloid_one_coord]
    have hval : -1 - -a * (1 - Real.cos θ) / a = Real.cos (Real.pi - θ) := by
      rw [Real.cos_pi_sub]
      field_simp
      ring
    rw [hval]
    exact Real.arccos_cos (by linarith) (by linarith)
  have hprof : wavefrontProfile a (invertedCycloid a θ 1) =
      a * (Real.pi - θ - Real.sin θ) := by
    unfold wavefrontProfile
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy_low h), hang, Real.sin_pi_sub]
  rw [wavefrontTimeRight_origin ha]
  unfold wavefrontTimeRight
  rw [invertedCycloid_zero_coord, hprof]
  have hu_pos : 0 < matchingHorizontalSpeed g a := matchingHorizontalSpeed_pos hg ha
  have hu_eq : matchingHorizontalSpeed g a = 2 * Real.sqrt g * Real.sqrt a := by
    unfold matchingHorizontalSpeed
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num),
      Real.sqrt_mul (le_of_lt hg)]
    ring
  rw [Real.sqrt_div (le_of_lt ha), hu_eq]
  have hg_ne : Real.sqrt g ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hg)
  have ha_ne : Real.sqrt a ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ha)
  have ha_sq : Real.sqrt a ^ 2 = a := Real.sq_sqrt (le_of_lt ha)
  field_simp
  nlinarith

/-- On the ascending half-arch $\theta \in [\pi, 2\pi]$ of the inverted cycloid $OPB$, the
leftward wavefront branch gives $t_-(P(\theta)) + a\pi / u = \theta \sqrt{a / g}$. -/
theorem wavefrontTimeLeft_invertedCycloid {a g θ : ℝ} (ha : 0 < a) (hg : 0 < g)
    (hθpi : Real.pi ≤ θ) (hθ2pi : θ ≤ 2 * Real.pi) :
    wavefrontTimeLeft a g (invertedCycloid a θ) +
      (a * Real.pi) / matchingHorizontalSpeed g a = θ * Real.sqrt (a / g) := by
  have ha_ne0 : a ≠ 0 := ne_of_gt ha
  have hcos_ge : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hy_low : -2 * a ≤ invertedCycloid a θ 1 := by
    rw [invertedCycloid_one_coord]; nlinarith
  have hang : wavefrontAngle a (invertedCycloid a θ 1) = θ - Real.pi := by
    unfold wavefrontAngle
    rw [invertedCycloid_one_coord]
    have hval : -1 - -a * (1 - Real.cos θ) / a = Real.cos (θ - Real.pi) := by
      have hper : θ - Real.pi = -(Real.pi - θ) := by ring
      rw [hper, Real.cos_neg, Real.cos_pi_sub]
      field_simp
      ring
    rw [hval]
    exact Real.arccos_cos (by linarith) (by linarith)
  have hprof : wavefrontProfile a (invertedCycloid a θ 1) =
      a * (θ - Real.pi + Real.sin θ) := by
    unfold wavefrontProfile
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy_low h), hang]
    have hsin_eq : Real.sin (θ - Real.pi) = -Real.sin θ := by
      have hper : θ - Real.pi = -(Real.pi - θ) := by ring
      rw [hper, Real.sin_neg, Real.sin_pi_sub]
    rw [hsin_eq]
    ring
  unfold wavefrontTimeLeft
  rw [invertedCycloid_zero_coord, hprof]
  have hu_pos : 0 < matchingHorizontalSpeed g a := matchingHorizontalSpeed_pos hg ha
  have hu_eq : matchingHorizontalSpeed g a = 2 * Real.sqrt g * Real.sqrt a := by
    unfold matchingHorizontalSpeed
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num),
      Real.sqrt_mul (le_of_lt hg)]
    ring
  rw [Real.sqrt_div (le_of_lt ha), hu_eq]
  have hg_ne : Real.sqrt g ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hg)
  have ha_ne : Real.sqrt a ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ha)
  have ha_sq : Real.sqrt a ^ 2 = a := Real.sq_sqrt (le_of_lt ha)
  field_simp
  nlinarith

private lemma psi_sub_sin_bounds {ψ : ℝ} (h0 : 0 ≤ ψ) (hpi : ψ ≤ Real.pi) :
    0 ≤ ψ - Real.sin ψ ∧ ψ - Real.sin ψ ≤ ψ * (1 - Real.cos ψ) := by
  constructor
  · let k₁ : ℝ → ℝ := fun t ↦ t - Real.sin t
    have hk₁_deriv : ∀ t, HasDerivAt k₁ (1 - Real.cos t) t := fun t ↦
      (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
    have hk₁_mono : MonotoneOn k₁ (Set.Icc 0 Real.pi) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 Real.pi) (by fun_prop)
        (fun x _ ↦ (hk₁_deriv x).differentiableAt.differentiableWithinAt)
        (fun x _ ↦ by
          rw [(hk₁_deriv x).deriv]
          exact sub_nonneg.mpr (Real.cos_le_one x))
    have hk₁0 : k₁ 0 = 0 := by simp [k₁]
    have hle := hk₁_mono ⟨le_refl 0, Real.pi_pos.le⟩ ⟨h0, hpi⟩ h0
    simp only [k₁, hk₁0] at hle
    exact hle
  · let k₂ : ℝ → ℝ := fun t ↦ t * (1 - Real.cos t) - (t - Real.sin t)
    have hk₂_deriv : ∀ t, HasDerivAt k₂ (t * Real.sin t) t := by
      intro t
      have h1 : HasDerivAt (fun x : ℝ ↦ x * (1 - Real.cos x))
          (1 * (1 - Real.cos t) + t * (0 - (-Real.sin t))) t :=
        (hasDerivAt_id t).mul ((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t))
      have h2 : HasDerivAt (fun x : ℝ ↦ x - Real.sin x) (1 - Real.cos t) t :=
        (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
      convert h1.sub h2 using 1
      ring
    have hk₂_mono : MonotoneOn k₂ (Set.Icc 0 Real.pi) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 Real.pi) (by fun_prop)
        (fun x _ ↦ (hk₂_deriv x).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          rw [interior_Icc] at hx
          rw [(hk₂_deriv x).deriv]
          exact mul_nonneg (le_of_lt hx.1) (Real.sin_nonneg_of_nonneg_of_le_pi
            (le_of_lt hx.1) (le_of_lt hx.2)))
    have hk₂0 : k₂ 0 = 0 := by simp [k₂]
    have hle := hk₂_mono ⟨le_refl 0, Real.pi_pos.le⟩ ⟨h0, hpi⟩ h0
    simp only [k₂, hk₂0] at hle
    linarith

/-- Continuity of `wavefrontProfile a` everywhere on $\mathbb{R}$. -/
theorem continuous_wavefrontProfile {a : ℝ} (ha : 0 < a) :
    Continuous (wavefrontProfile a) := by
  have heq : wavefrontProfile a = fun y ↦
      a * (wavefrontAngle a (max (-2 * a) y) -
        Real.sin (wavefrontAngle a (max (-2 * a) y))) := by
    ext y
    unfold wavefrontProfile
    split_ifs with h
    · rw [max_eq_right h]
    · push Not at h
      rw [max_eq_left (le_of_lt h), wavefrontAngle_at_bottom ha, Real.sin_zero, sub_zero, mul_zero]
  rw [heq]
  unfold wavefrontAngle
  fun_prop

/-- Derivative $f'_{\mathrm{ext}}(y)$ of `wavefrontProfile a` on $(-\infty, 0)$. -/
noncomputable def wavefrontProfileDeriv (a y : ℝ) : ℝ :=
  if -2 * a < y then Real.sqrt ((2 * a + y) / (-y)) else 0

theorem wavefrontProfileDeriv_eq (a y : ℝ) :
    wavefrontProfileDeriv a y =
      if -2 * a < y then Real.sqrt ((2 * a + y) / (-y)) else 0 := by
  simp [wavefrontProfileDeriv]

/-- Differentiability of `wavefrontProfile a` at every $y < 0$ (including across $y = -2a$). -/
theorem hasDerivAt_wavefrontProfile {a y : ℝ} (ha : 0 < a) (hy : y < 0) :
    HasDerivAt (wavefrontProfile a) (wavefrontProfileDeriv a y) y := by
  have ha_ne : a ≠ 0 := ne_of_gt ha
  unfold wavefrontProfileDeriv
  split_ifs with hgt
  · let s : ℝ → ℝ := fun t ↦ -1 - t / a
    have hs_deriv : HasDerivAt s (-(1 / a)) y := by
      have hd : HasDerivAt (fun t : ℝ ↦ (-1 : ℝ) - t * a⁻¹) (0 - 1 * a⁻¹) y :=
        (hasDerivAt_const y (-1 : ℝ)).sub ((hasDerivAt_id y).mul_const a⁻¹)
      convert hd using 1
      · ext t; simp [s, div_eq_mul_inv]
      · ring
    have hs_gt : -1 < s y := by
      dsimp only [s]
      have h1 : y / a < 0 / a := div_lt_div_of_pos_right hy ha
      rw [zero_div] at h1
      linarith
    have hs_lt : s y < 1 := by
      dsimp only [s]
      have h1 : (-2 * a) / a < y / a := div_lt_div_of_pos_right hgt ha
      have h2 : (-2 * a) / a = -2 := by field_simp
      linarith
    have h1_sub_sq : 1 - (s y) ^ 2 = (-y * (2 * a + y)) / a ^ 2 := by
      dsimp only [s]; field_simp; ring
    have hsqrt_pos : 0 < Real.sqrt (1 - (s y) ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith [sq_abs (s y)])
    have hψ_deriv : HasDerivAt (wavefrontAngle a) (1 / (a * Real.sqrt (1 - (s y) ^ 2))) y := by
      have harc : HasDerivAt (wavefrontAngle a) (-(1 / Real.sqrt (1 - (s y) ^ 2)) * -(1 / a)) y :=
        (Real.hasDerivAt_arccos (ne_of_gt hs_gt) (ne_of_lt hs_lt)).comp y hs_deriv
      convert harc using 1
      dsimp only [s]
      have hs_ne : Real.sqrt (1 - (-1 - y / a) ^ 2) ≠ 0 := by
        simpa [s] using ne_of_gt hsqrt_pos
      field_simp
    have hsin_deriv : HasDerivAt (fun t ↦ Real.sin (wavefrontAngle a t))
        (Real.cos (wavefrontAngle a y) * (1 / (a * Real.sqrt (1 - (s y) ^ 2)))) y :=
      (Real.hasDerivAt_sin (wavefrontAngle a y)).comp y hψ_deriv
    have hdiff_deriv : HasDerivAt (fun t ↦ a * (wavefrontAngle a t - Real.sin (wavefrontAngle a t)))
        (a * ((1 - Real.cos (wavefrontAngle a y)) * (1 / (a * Real.sqrt (1 - (s y) ^ 2))))) y := by
      convert (hψ_deriv.sub hsin_deriv).const_mul a using 1
      ring
    have hev : wavefrontProfile a =ᶠ[nhds y]
        (fun t ↦ a * (wavefrontAngle a t - Real.sin (wavefrontAngle a t))) := by
      filter_upwards [eventually_gt_nhds hgt] with t ht
      unfold wavefrontProfile
      exact ite_eq_left_iff.mpr (fun h ↦ absurd (le_of_lt ht) h)
    refine (hdiff_deriv.congr_of_eventuallyEq hev).congr_deriv ?_
    have hcos_eq : Real.cos (wavefrontAngle a y) = s y :=
      cos_wavefrontAngle ha (le_of_lt hgt) (le_of_lt hy)
    rw [hcos_eq]
    have h1_sub_s : 1 - s y = (2 * a + y) / a := by dsimp only [s]; field_simp; ring
    have hsqrt_eq : Real.sqrt (1 - (s y) ^ 2) = Real.sqrt (-y * (2 * a + y)) / a := by
      rw [h1_sub_sq, Real.sqrt_div (by nlinarith), Real.sqrt_sq (le_of_lt ha)]
    rw [h1_sub_s, hsqrt_eq]
    have hy_neg : 0 < -y := by linarith
    have h2ay_pos : 0 < 2 * a + y := by linarith
    have hprod_ne : Real.sqrt (-y * (2 * a + y)) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (mul_pos hy_neg h2ay_pos))
    have h_alg : a * ((2 * a + y) / a * (1 / (a * (Real.sqrt (-y * (2 * a + y)) / a)))) =
        (2 * a + y) / Real.sqrt (-y * (2 * a + y)) := by
      field_simp
    rw [h_alg, Real.sqrt_mul (le_of_lt hy_neg), Real.sqrt_div (le_of_lt h2ay_pos)]
    have h2ay_sq : Real.sqrt (2 * a + y) ^ 2 = 2 * a + y := Real.sq_sqrt (le_of_lt h2ay_pos)
    have h2ay_ne : Real.sqrt (2 * a + y) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h2ay_pos)
    field_simp
    linarith
  · push Not at hgt
    rcases lt_or_eq_of_le hgt with hlt | rfl
    · have hev : wavefrontProfile a =ᶠ[nhds y] (fun _ : ℝ ↦ (0 : ℝ)) := by
        filter_upwards [eventually_lt_nhds hlt] with t ht
        unfold wavefrontProfile
        exact ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht))
      exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hev
    · rw [hasDerivAt_iff_tendsto_slope_zero]
      have h_bound : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
          ‖t⁻¹ • (wavefrontProfile a (-2 * a + t) - wavefrontProfile a (-2 * a))‖ ≤
            wavefrontAngle a (-2 * a + t) := by
        filter_upwards [nhdsWithin_le_nhds
          (eventually_lt_nhds (by linarith : (0 : ℝ) < 2 * a))] with t ht2a
        rw [wavefrontProfile_of_le_bottom ha le_rfl, sub_zero, smul_eq_mul, Real.norm_eq_abs,
          abs_mul, abs_inv]
        rcases le_or_gt t 0 with htle | htgt
        · rw [wavefrontProfile_of_le_bottom ha (by linarith), abs_zero, mul_zero]
          exact wavefrontAngle_nonneg _ _
        · have hy_low : -2 * a ≤ -2 * a + t := by linarith
          have hy_high : -2 * a + t ≤ 0 := by linarith
          have hpsi_bounds := psi_sub_sin_bounds
            (wavefrontAngle_nonneg a (-2 * a + t)) (wavefrontAngle_le_pi a (-2 * a + t))
          have hcos := cos_wavefrontAngle ha hy_low hy_high
          have h1_sub : 1 - Real.cos (wavefrontAngle a (-2 * a + t)) = t / a := by
            rw [hcos]; field_simp; ring
          have hprof_eq : wavefrontProfile a (-2 * a + t) =
              a * (wavefrontAngle a (-2 * a + t) -
                Real.sin (wavefrontAngle a (-2 * a + t))) := by
            unfold wavefrontProfile
            exact ite_eq_left_iff.mpr (fun h ↦ absurd hy_low h)
          rw [hprof_eq, abs_of_nonneg (mul_nonneg (le_of_lt ha) hpsi_bounds.1),
            abs_of_pos htgt]
          have hle1 : a * (wavefrontAngle a (-2 * a + t) -
              Real.sin (wavefrontAngle a (-2 * a + t))) ≤
              a * (wavefrontAngle a (-2 * a + t) * (t / a)) := by
            rw [← h1_sub]
            exact mul_le_mul_of_nonneg_left hpsi_bounds.2 (le_of_lt ha)
          have hsimp : a * (wavefrontAngle a (-2 * a + t) * (t / a)) =
              t * wavefrontAngle a (-2 * a + t) := by
            field_simp
          rw [hsimp] at hle1
          calc t⁻¹ * (a * (wavefrontAngle a (-2 * a + t) -
                Real.sin (wavefrontAngle a (-2 * a + t))))
              ≤ t⁻¹ * (t * wavefrontAngle a (-2 * a + t)) :=
                mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr (le_of_lt htgt))
            _ = wavefrontAngle a (-2 * a + t) := inv_mul_cancel_left₀ (ne_of_gt htgt) _
      have htend_psi : Filter.Tendsto (fun t ↦ wavefrontAngle a (-2 * a + t))
          (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
        have hcont : Continuous (fun t ↦ wavefrontAngle a (-2 * a + t)) := by
          unfold wavefrontAngle; fun_prop
        have htend0 : Filter.Tendsto (fun t ↦ wavefrontAngle a (-2 * a + t)) (nhds 0) (nhds 0) := by
          have ht := hcont.tendsto 0
          simp only [add_zero] at ht
          rwa [wavefrontAngle_at_bottom ha] at ht
        exact tendsto_nhdsWithin_of_tendsto_nhds htend0
      exact squeeze_zero_norm' h_bound htend_psi

/-- Key eikonal slope identity on the wavefront strip $-2a \le y < 0$:
$(1 + (f'_{\mathrm{ext}}(y))^2) / u^2 = 1 / (-2gy)$. -/
theorem wavefrontProfileDeriv_eikonal_eq {a g y : ℝ} (ha : 0 < a) (hg : 0 < g)
    (hy_low : -2 * a ≤ y) (hy : y < 0) :
    (1 + (wavefrontProfileDeriv a y) ^ 2) / (matchingHorizontalSpeed g a) ^ 2 =
      1 / (-2 * g * y) := by
  rw [matchingHorizontalSpeed_sq (le_of_lt hg) (le_of_lt ha)]
  have hy_pos : 0 < -y := by linarith
  unfold wavefrontProfileDeriv
  split_ifs with hgt
  · have h2ay_nonneg : 0 ≤ 2 * a + y := by linarith
    rw [Real.sq_sqrt (div_nonneg h2ay_nonneg (le_of_lt hy_pos))]
    have hy_ne : y ≠ 0 := ne_of_lt hy
    field_simp
    ring
  · push Not at hgt
    have hy_eq : y = -2 * a := le_antisymm hgt hy_low
    subst hy_eq
    have ha_ne : a ≠ 0 := ne_of_gt ha
    have hg_ne : g ≠ 0 := ne_of_gt hg
    field_simp
    ring

/-- **Cauchy–Schwarz wavefront speed bound**: along any curve $\gamma$ differentiable at $t$ in
the strip $-2a \le \gamma(t)_1 < 0$ with speed $\|\gamma'(t)\| = \sqrt{-2g\,\gamma(t)_1}$,
the rightward wavefront crossing time satisfies $\frac{d}{dt} t_+(\gamma(t)) \le 1$. -/
theorem hasDerivAt_wavefrontTimeRight_le_one {a g t : ℝ} {γ γ' : ℝ → Plane}
    (ha : 0 < a) (hg : 0 < g) (hy_low : -2 * a ≤ γ t 1) (hy : γ t 1 < 0)
    (hγ : HasDerivAt γ (γ' t) t)
    (hspeed : ‖γ' t‖ = gravitationalSpeed g (γ t 1)) :
    HasDerivAt (fun s ↦ wavefrontTimeRight a g (γ s))
      ((γ' t 0 - wavefrontProfileDeriv a (γ t 1) * γ' t 1) /
        matchingHorizontalSpeed g a) t ∧
    (γ' t 0 - wavefrontProfileDeriv a (γ t 1) * γ' t 1) /
      matchingHorizontalSpeed g a ≤ 1 := by
  have h0 : HasDerivAt (fun s ↦ γ s 0) (γ' t 0) t :=
    (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hγ
  have h1 : HasDerivAt (fun s ↦ γ s 1) (γ' t 1) t :=
    (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hγ
  have hprof : HasDerivAt (fun s ↦ wavefrontProfile a (γ s 1))
      (wavefrontProfileDeriv a (γ t 1) * γ' t 1) t :=
    HasDerivAt.comp (h₂ := wavefrontProfile a) t (hasDerivAt_wavefrontProfile ha hy) h1
  have hd : HasDerivAt (fun s ↦ wavefrontTimeRight a g (γ s))
      ((γ' t 0 - wavefrontProfileDeriv a (γ t 1) * γ' t 1) /
        matchingHorizontalSpeed g a) t :=
    (h0.sub hprof).div_const _
  refine ⟨hd, ?_⟩
  let u := matchingHorizontalSpeed g a
  have hu_pos : 0 < u := matchingHorizontalSpeed_pos hg ha
  let w : Plane := vec2 (1 / u) (-wavefrontProfileDeriv a (γ t 1) / u)
  have hinner : (γ' t 0 - wavefrontProfileDeriv a (γ t 1) * γ' t 1) / u = inner ℝ w (γ' t) := by
    rw [PiLp.inner_apply]
    simp only [Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, w, vec2_zero, vec2_one]
    ring
  rw [hinner]
  have hcs : inner ℝ w (γ' t) ≤ ‖w‖ * ‖γ' t‖ := real_inner_le_norm w (γ' t)
  have hw_norm_sq : ‖w‖ ^ 2 = 1 / (-2 * g * γ t 1) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, w, vec2_zero, vec2_one]
    have h_alg : (1 / u) ^ 2 + (-wavefrontProfileDeriv a (γ t 1) / u) ^ 2 =
        (1 + (wavefrontProfileDeriv a (γ t 1)) ^ 2) / u ^ 2 := by ring
    rw [h_alg]
    exact wavefrontProfileDeriv_eikonal_eq ha hg hy_low hy
  have hy_pos : 0 < -2 * g * γ t 1 := by nlinarith
  have hv_pos : 0 < gravitationalSpeed g (γ t 1) := Real.sqrt_pos.mpr hy_pos
  have hv_sq : gravitationalSpeed g (γ t 1) ^ 2 = -2 * g * γ t 1 :=
    Real.sq_sqrt (le_of_lt hy_pos)
  have hw_eq : ‖w‖ = 1 / gravitationalSpeed g (γ t 1) := by
    have h1' : ‖w‖ ^ 2 = (1 / gravitationalSpeed g (γ t 1)) ^ 2 := by
      rw [div_pow, one_pow, hv_sq]; exact hw_norm_sq
    nlinarith [norm_nonneg w, div_nonneg zero_le_one (le_of_lt hv_pos)]
  calc inner ℝ w (γ' t)
      ≤ ‖w‖ * ‖γ' t‖ := hcs
    _ = (1 / gravitationalSpeed g (γ t 1)) * gravitationalSpeed g (γ t 1) := by
        rw [hw_eq, hspeed]
    _ = 1 := one_div_mul_cancel (ne_of_gt hv_pos)

/-- Symmetric derivative and Cauchy–Schwarz speed bound for the leftward wavefront branch
`wavefrontTimeLeft` on the strip $-2a \le \gamma(t)_1 < 0$. -/
theorem hasDerivAt_wavefrontTimeLeft_le_one {a g t : ℝ} {γ γ' : ℝ → Plane}
    (ha : 0 < a) (hg : 0 < g) (hy_low : -2 * a ≤ γ t 1) (hy : γ t 1 < 0)
    (hγ : HasDerivAt γ (γ' t) t)
    (hspeed : ‖γ' t‖ = gravitationalSpeed g (γ t 1)) :
    HasDerivAt (fun s ↦ wavefrontTimeLeft a g (γ s))
      ((γ' t 0 + wavefrontProfileDeriv a (γ t 1) * γ' t 1) /
        matchingHorizontalSpeed g a) t ∧
    (γ' t 0 + wavefrontProfileDeriv a (γ t 1) * γ' t 1) /
      matchingHorizontalSpeed g a ≤ 1 := by
  have h0 : HasDerivAt (fun s ↦ γ s 0) (γ' t 0) t :=
    (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hγ
  have h1 : HasDerivAt (fun s ↦ γ s 1) (γ' t 1) t :=
    (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hγ
  have hprof : HasDerivAt (fun s ↦ wavefrontProfile a (γ s 1))
      (wavefrontProfileDeriv a (γ t 1) * γ' t 1) t :=
    HasDerivAt.comp (h₂ := wavefrontProfile a) t (hasDerivAt_wavefrontProfile ha hy) h1
  have hd : HasDerivAt (fun s ↦ wavefrontTimeLeft a g (γ s))
      ((γ' t 0 + wavefrontProfileDeriv a (γ t 1) * γ' t 1) /
        matchingHorizontalSpeed g a) t :=
    (h0.add hprof).div_const _
  refine ⟨hd, ?_⟩
  let u := matchingHorizontalSpeed g a
  have hu_pos : 0 < u := matchingHorizontalSpeed_pos hg ha
  let w : Plane := vec2 (1 / u) (wavefrontProfileDeriv a (γ t 1) / u)
  have hinner : (γ' t 0 + wavefrontProfileDeriv a (γ t 1) * γ' t 1) / u = inner ℝ w (γ' t) := by
    rw [PiLp.inner_apply]
    simp only [Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, w, vec2_zero, vec2_one]
    ring
  rw [hinner]
  have hcs : inner ℝ w (γ' t) ≤ ‖w‖ * ‖γ' t‖ := real_inner_le_norm w (γ' t)
  have hw_norm_sq : ‖w‖ ^ 2 = 1 / (-2 * g * γ t 1) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, w, vec2_zero, vec2_one]
    have h_alg : (1 / u) ^ 2 + (wavefrontProfileDeriv a (γ t 1) / u) ^ 2 =
        (1 + (wavefrontProfileDeriv a (γ t 1)) ^ 2) / u ^ 2 := by ring
    rw [h_alg]
    exact wavefrontProfileDeriv_eikonal_eq ha hg hy_low hy
  have hy_pos : 0 < -2 * g * γ t 1 := by nlinarith
  have hv_pos : 0 < gravitationalSpeed g (γ t 1) := Real.sqrt_pos.mpr hy_pos
  have hv_sq : gravitationalSpeed g (γ t 1) ^ 2 = -2 * g * γ t 1 :=
    Real.sq_sqrt (le_of_lt hy_pos)
  have hw_eq : ‖w‖ = 1 / gravitationalSpeed g (γ t 1) := by
    have h1' : ‖w‖ ^ 2 = (1 / gravitationalSpeed g (γ t 1)) ^ 2 := by
      rw [div_pow, one_pow, hv_sq]; exact hw_norm_sq
    nlinarith [norm_nonneg w, div_nonneg zero_le_one (le_of_lt hv_pos)]
  calc inner ℝ w (γ' t)
      ≤ ‖w‖ * ‖γ' t‖ := hcs
    _ = (1 / gravitationalSpeed g (γ t 1)) * gravitationalSpeed g (γ t 1) := by
        rw [hw_eq, hspeed]
    _ = 1 := one_div_mul_cancel (ne_of_gt hv_pos)

end Papers.arxiv_2507_22548
