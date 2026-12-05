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

public import Papers.arxiv_2507_22548.WavefrontScaling
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The Inverted Cycloid as Brachistochrone (Path of Least Time)

Formalizes the main least-time theorems of Putland (`arXiv:2507.22548v1`, "Path of least time"):
given an origin $O = (0, 0)$ and a destination point $Z = P_a(\theta_Z)$ ($\theta_Z \in (0, 2\pi]$)
no higher than $O$, every admissible frictionless gravitational trajectory from $O$ to $Z$ takes
time $T \ge T_{\mathrm{cyc}} = \theta_Z \sqrt{a / g}$, without any a priori strip or
bottom-contact constraints.

## Main declarations

- `Papers.arxiv_2507_22548.cycloidTrajectory`: Time-parametrized motion along the inverted
  cycloid under uniform gravity $g > 0$.
- `Papers.arxiv_2507_22548.cycloidTrajectory_on_traveling_wavefront`: Exact synchronization
  between the particle on the inverted cycloid and the orthogonally intersecting traveling
  cycloid $HPF$ moving horizontally at speed $u = \sqrt{4ga}$.
- `Papers.arxiv_2507_22548.IsGravitationalPath`: Admissible frictionless path from $O$ to $Z$
  in time $T$ satisfying conservation of energy $\frac{1}{2}\|\gamma'(t)\|^2 + g y(\gamma(t)) = 0$.
- `Papers.arxiv_2507_22548.brachistochrone_least_time_of_cycloid`: Unconditional least-time
  bound $T \ge \theta_Z \sqrt{a / g}$ for every admissible gravitational path from $O$ to
  $P_a(\theta_Z)$ across the full arch $\theta_Z \in (0, 2\pi]$.
- `Papers.arxiv_2507_22548.brachistochrone_least_time_descending` and
  `Papers.arxiv_2507_22548.brachistochrone_least_time_ascending`: Unconditional least-time
  bounds specialized to the descending ($\theta_Z \in (0, \pi]$) and ascending
  ($\theta_Z \in [\pi, 2\pi]$) half-arches.

## Source correspondence

- `brach2.tex` lines 81–84 and 126–154 (Path of least time).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_22548

/-- Time-parametrized inverted cycloid trajectory $\gamma_{\mathrm{cyc}}(t) =
P(t\sqrt{g/a})$ for a circle of radius $a$ under uniform gravity $g$. -/
noncomputable def cycloidTrajectory (a g t : ℝ) : Plane :=
  invertedCycloid a (t * Real.sqrt (g / a))

theorem cycloidTrajectory_eq (a g t : ℝ) :
    cycloidTrajectory a g t = invertedCycloid a (t * Real.sqrt (g / a)) := by
  simp [cycloidTrajectory]

/-- Velocity vector $\gamma'_{\mathrm{cyc}}(t) = \sqrt{g/a}\,P'(t\sqrt{g/a})$ along the
time-parametrized inverted cycloid. -/
noncomputable def cycloidTrajectoryDeriv (a g t : ℝ) : Plane :=
  Real.sqrt (g / a) • invertedCycloidDeriv a (t * Real.sqrt (g / a))

/-- Differentiability of `cycloidTrajectory a g` with derivative `cycloidTrajectoryDeriv a g t`. -/
theorem hasDerivAt_cycloidTrajectory (a g t : ℝ) :
    HasDerivAt (cycloidTrajectory a g) (cycloidTrajectoryDeriv a g t) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ s * Real.sqrt (g / a)) (Real.sqrt (g / a)) t := by
    simpa using (hasDerivAt_id t).mul_const (Real.sqrt (g / a))
  exact (hasDerivAt_invertedCycloid a (t * Real.sqrt (g / a))).scomp t hlin

/-- At $t = 0$, the cycloid trajectory starts at the origin $O = (0, 0)$. -/
theorem cycloidTrajectory_at_zero (a g : ℝ) : cycloidTrajectory a g 0 = origin2 := by
  unfold cycloidTrajectory
  rw [zero_mul, invertedCycloid_at_zero]

/-- At $T_{\mathrm{cyc}} = \theta_Z \sqrt{a / g}$, the cycloid trajectory reaches
$P(\theta_Z)$. -/
theorem cycloidTrajectory_at_end {a g : ℝ} (ha : 0 < a) (hg : 0 < g) (θZ : ℝ) :
    cycloidTrajectory a g (θZ * Real.sqrt (a / g)) = invertedCycloid a θZ := by
  unfold cycloidTrajectory
  have hmul : θZ * Real.sqrt (a / g) * Real.sqrt (g / a) = θZ := by
    rw [mul_assoc, ← Real.sqrt_mul (div_nonneg (le_of_lt ha) (le_of_lt hg))]
    have ha_ne : a ≠ 0 := ne_of_gt ha
    have hg_ne : g ≠ 0 := ne_of_gt hg
    have h1 : a / g * (g / a) = 1 := by field_simp
    rw [h1, Real.sqrt_one, mul_one]
  rw [hmul]

/-- The cycloid trajectory stays within the horizontal strip $-2a \le y \le 0$. -/
theorem cycloidTrajectory_height_bounds {a : ℝ} (ha : 0 < a) (g t : ℝ) :
    -2 * a ≤ cycloidTrajectory a g t 1 ∧ cycloidTrajectory a g t 1 ≤ 0 := by
  unfold cycloidTrajectory
  rw [invertedCycloid_one_coord]
  have hcos1 : -1 ≤ Real.cos (t * Real.sqrt (g / a)) := Real.neg_one_le_cos _
  have hcos2 : Real.cos (t * Real.sqrt (g / a)) ≤ 1 := Real.cos_le_one _
  constructor <;> nlinarith

/-- Speed along the time-parametrized inverted cycloid equals the gravitational speed
$v(y) = \sqrt{-2gy}$ (so mechanical energy $\frac{1}{2}v^2 + gy = 0$ is conserved). -/
theorem norm_cycloidTrajectoryDeriv {a g : ℝ} (ha : 0 < a) (hg : 0 < g) (t : ℝ) :
    ‖cycloidTrajectoryDeriv a g t‖ = gravitationalSpeed g (cycloidTrajectory a g t 1) := by
  set θ := t * Real.sqrt (g / a)
  have hsq_lhs : ‖cycloidTrajectoryDeriv a g t‖ ^ 2 =
      2 * g * a * (1 - Real.cos θ) := by
    unfold cycloidTrajectoryDeriv
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (div_nonneg (le_of_lt hg) (le_of_lt ha)), EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
      invertedCycloidDeriv_zero_coord, invertedCycloidDeriv_one_coord]
    have hsc := Real.sin_sq_add_cos_sq θ
    have ha_ne : a ≠ 0 := ne_of_gt ha
    have h_inner : (a * (1 - Real.cos θ)) ^ 2 + (-a * Real.sin θ) ^ 2 =
        2 * a ^ 2 * (1 - Real.cos θ) := by
      linear_combination a ^ 2 * hsc
    rw [h_inner]
    field_simp
  have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hy_nonpos : cycloidTrajectory a g t 1 ≤ 0 := by
    unfold cycloidTrajectory
    rw [invertedCycloid_one_coord]
    nlinarith
  have hsq_rhs : gravitationalSpeed g (cycloidTrajectory a g t 1) ^ 2 =
      2 * g * a * (1 - Real.cos θ) := by
    rw [gravitationalSpeed_eq, cycloidTrajectory, invertedCycloid_one_coord,
      Real.sq_sqrt (by nlinarith)]
    ring
  nlinarith [norm_nonneg (cycloidTrajectoryDeriv a g t),
    gravitationalSpeed_nonneg g (cycloidTrajectory a g t 1)]

/-- **Wavefront synchronization**: released from $O$ at $t = 0$ when the traveling cycloid $HPF$
(moving horizontally at speed $u = \sqrt{4ga}$) crosses $O$, the particle moving along the
inverted cycloid $OPB$ remains on $HPF$ and moves orthogonal to $HPF$ at every instant $t$. -/
theorem cycloidTrajectory_on_traveling_wavefront {a g : ℝ} (ha : 0 < a) (hg : 0 < g) (t : ℝ) :
    let θ := t * Real.sqrt (g / a)
    let u := matchingHorizontalSpeed g a
    cycloidTrajectory a g t = normalCycloid a (u * t - a * Real.pi) (Real.pi - θ) ∧
    inner ℝ (cycloidTrajectoryDeriv a g t) (normalCycloidDeriv a (Real.pi - θ)) = 0 := by
  intro θ u
  have hu_eq : u * t = 2 * a * θ := by
    have ha_ne : a ≠ 0 := ne_of_gt ha
    have ha_sq : Real.sqrt a ^ 2 = a := Real.sq_sqrt (le_of_lt ha)
    have h1 : u = 2 * Real.sqrt g * Real.sqrt a := by
      dsimp only [u]
      rw [matchingHorizontalSpeed_eq]
      have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [h4, mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num),
        Real.sqrt_mul (le_of_lt hg)]
      ring
    have h2 : Real.sqrt (g / a) = Real.sqrt g / Real.sqrt a :=
      Real.sqrt_div (le_of_lt hg) a
    dsimp only [θ]
    rw [h1, h2]
    have ha_sqrt_ne : Real.sqrt a ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ha)
    field_simp
    rw [ha_sq]
    ring
  constructor
  · have hshift : u * t - a * Real.pi = a * (2 * θ - Real.pi) := by linarith
    rw [hshift]
    unfold cycloidTrajectory
    exact (normalCycloid_intersects_invertedCycloid a θ).symm
  · unfold cycloidTrajectoryDeriv
    rw [inner_smul_left, RCLike.conj_to_real, normal_cycloids_orthogonal, mul_zero]

/-- Admissible frictionless gravitational trajectory $\gamma : [0, T] \to \mathbb{R}^2$ from
$O = (0, 0)$ to $Z$ in time $T > 0$ under uniform gravity $g > 0$:
- continuous on $[0, T]$ with $\gamma(0) = O$ and $\gamma(T) = Z$,
- remaining at or below the release height ($\gamma(t)_1 \le 0$),
- differentiable on $(0, T)$ with speed $\|\gamma'(t)\| = \sqrt{-2g\,\gamma(t)_1}$ given by
  conservation of mechanical energy $\frac{1}{2}v^2 + gy = 0$. -/
def IsGravitationalPath (g T : ℝ) (Z : Plane) (γ : ℝ → Plane) : Prop :=
  0 < T ∧
  ContinuousOn γ (Set.Icc 0 T) ∧
  γ 0 = origin2 ∧
  γ T = Z ∧
  (∀ t ∈ Set.Icc 0 T, γ t 1 ≤ 0) ∧
  (∀ t ∈ Set.Ioo 0 T, HasDerivAt γ (deriv γ t) t ∧ ‖deriv γ t‖ = gravitationalSpeed g (γ t 1))

theorem isGravitationalPath_iff (g T : ℝ) (Z : Plane) (γ : ℝ → Plane) :
    IsGravitationalPath g T Z γ ↔
      0 < T ∧
      ContinuousOn γ (Set.Icc 0 T) ∧
      γ 0 = origin2 ∧
      γ T = Z ∧
      (∀ t ∈ Set.Icc 0 T, γ t 1 ≤ 0) ∧
      (∀ t ∈ Set.Ioo 0 T,
        HasDerivAt γ (deriv γ t) t ∧ ‖deriv γ t‖ = gravitationalSpeed g (γ t 1)) := by
  simp [IsGravitationalPath]

/-- The inverted cycloid trajectory from $O$ to $P(\theta_Z)$ in time
$T_{\mathrm{cyc}} = \theta_Z \sqrt{a / g}$ is an admissible gravitational path. -/
theorem cycloidTrajectory_isGravitationalPath {a g θZ : ℝ} (ha : 0 < a) (hg : 0 < g)
    (hθ : 0 < θZ) :
    IsGravitationalPath g (θZ * Real.sqrt (a / g)) (invertedCycloid a θZ)
      (cycloidTrajectory a g) := by
  have hT_pos : 0 < θZ * Real.sqrt (a / g) :=
    mul_pos hθ (Real.sqrt_pos.mpr (div_pos ha hg))
  refine ⟨hT_pos, ?_, cycloidTrajectory_at_zero a g, cycloidTrajectory_at_end ha hg θZ, ?_, ?_⟩
  · exact (continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_cycloidTrajectory a g t).continuousAt).continuousOn
  · intro t _
    exact (cycloidTrajectory_height_bounds ha g t).2
  · intro t _
    have hd := hasDerivAt_cycloidTrajectory a g t
    rw [hd.deriv]
    exact ⟨hd, norm_cycloidTrajectoryDeriv ha hg t⟩

lemma horizontal_displacement_le_speed_time {a g T t₀ : ℝ} {γ : ℝ → Plane}
    (hg : 0 < g) (ht₀0 : 0 ≤ t₀) (ht₀T : t₀ ≤ T)
    (hcont : ContinuousOn γ (Set.Icc 0 T))
    (hstrip : ∀ t ∈ Set.Icc 0 T, -2 * a ≤ γ t 1 ∧ γ t 1 ≤ 0)
    (hderiv : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt γ (deriv γ t) t ∧ ‖deriv γ t‖ = gravitationalSpeed g (γ t 1)) :
    γ t₀ 0 - γ 0 0 ≤ matchingHorizontalSpeed g a * t₀ := by
  let f : ℝ → ℝ := fun t ↦ γ t 0 - matchingHorizontalSpeed g a * t
  have hf_cont : ContinuousOn f (Set.Icc 0 t₀) := by
    have h0 : ContinuousOn (fun t ↦ γ t 0) (Set.Icc 0 T) :=
      (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).continuous.comp_continuousOn hcont
    exact (h0.mono (Set.Icc_subset_Icc_right ht₀T)).sub
      (continuous_const.mul continuous_id).continuousOn
  have hf_deriv : ∀ t ∈ Set.Ioo 0 t₀,
      HasDerivAt f (deriv γ t 0 - matchingHorizontalSpeed g a) t := by
    intro t ht
    have ht_in : t ∈ Set.Ioo 0 T := ⟨ht.1, lt_of_lt_of_le ht.2 ht₀T⟩
    have hd0 : HasDerivAt (fun s ↦ γ s 0) (deriv γ t 0) t :=
      (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
        t (hderiv t ht_in).1
    have hlin : HasDerivAt (fun s : ℝ ↦ matchingHorizontalSpeed g a * s)
        (matchingHorizontalSpeed g a) t := by
      simpa using (hasDerivAt_id t).const_mul (matchingHorizontalSpeed g a)
    exact hd0.sub hlin
  have hf_anti : AntitoneOn f (Set.Icc 0 t₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t₀) hf_cont
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht
      exact (hf_deriv t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      have ht_in : t ∈ Set.Ioo 0 T := ⟨ht.1, lt_of_lt_of_le ht.2 ht₀T⟩
      rw [(hf_deriv t ht).deriv, sub_nonpos]
      have hcoord_le : deriv γ t 0 ≤ ‖deriv γ t‖ := by
        calc deriv γ t 0 ≤ |deriv γ t 0| := le_abs_self _
          _ = ‖deriv γ t 0‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖deriv γ t‖ := PiLp.norm_apply_le (deriv γ t) 0
      have hb := hstrip t ⟨le_of_lt ht_in.1, le_of_lt ht_in.2⟩
      have hv_le : gravitationalSpeed g (γ t 1) ≤ matchingHorizontalSpeed g a := by
        rw [gravitationalSpeed_eq, matchingHorizontalSpeed_eq]
        exact Real.sqrt_le_sqrt (by nlinarith)
      linarith [(hderiv t ht_in).2]
  have hle := hf_anti ⟨le_refl 0, ht₀0⟩ ⟨ht₀0, le_refl t₀⟩ ht₀0
  dsimp only [f] at hle
  linarith

lemma wavefrontTimeRight_interval_bound {a g T t₁ t₂ : ℝ} {γ : ℝ → Plane}
    (ha : 0 < a) (hg : 0 < g) (ht₁0 : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂T : t₂ ≤ T)
    (hcont : ContinuousOn γ (Set.Icc 0 T))
    (hlow : ∀ t ∈ Set.Icc t₁ t₂, -2 * a ≤ γ t 1)
    (hneg : ∀ t ∈ Set.Ioo t₁ t₂, γ t 1 < 0)
    (hderiv : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt γ (deriv γ t) t ∧ ‖deriv γ t‖ = gravitationalSpeed g (γ t 1)) :
    wavefrontTimeRight a g (γ t₂) - wavefrontTimeRight a g (γ t₁) ≤ t₂ - t₁ := by
  let f : ℝ → ℝ := fun t ↦ wavefrontTimeRight a g (γ t) - t
  have hf_cont : ContinuousOn f (Set.Icc t₁ t₂) := by
    have h0 : ContinuousOn (fun t ↦ γ t 0) (Set.Icc t₁ t₂) :=
      ((EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).continuous.comp_continuousOn hcont).mono
        (Set.Icc_subset_Icc ht₁0 ht₂T)
    have h1 : ContinuousOn (fun t ↦ γ t 1) (Set.Icc t₁ t₂) :=
      ((EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).continuous.comp_continuousOn hcont).mono
        (Set.Icc_subset_Icc ht₁0 ht₂T)
    have hp : ContinuousOn (fun t ↦ wavefrontProfile a (γ t 1)) (Set.Icc t₁ t₂) :=
      (continuous_wavefrontProfile ha).comp_continuousOn h1
    have hfeq : Set.EqOn f (fun t ↦ (γ t 0 - wavefrontProfile a (γ t 1)) /
        matchingHorizontalSpeed g a - t) (Set.Icc t₁ t₂) := fun t _ ↦ by
      dsimp only [f]; rw [wavefrontTimeRight_eq]
    exact (((h0.sub hp).div_const _).sub continuousOn_id).congr hfeq
  have hf_anti : AntitoneOn f (Set.Icc t₁ t₂) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc t₁ t₂) hf_cont
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht
      have ht_in : t ∈ Set.Ioo 0 T :=
        ⟨lt_of_le_of_lt ht₁0 ht.1, lt_of_lt_of_le ht.2 ht₂T⟩
      have hwf := hasDerivAt_wavefrontTimeRight_le_one ha hg
        (hlow t ⟨le_of_lt ht.1, le_of_lt ht.2⟩) (hneg t ht)
        (hderiv t ht_in).1 (hderiv t ht_in).2
      have hdf : HasDerivAt f ((deriv γ t 0 - wavefrontProfileDeriv a (γ t 1) * deriv γ t 1) /
          matchingHorizontalSpeed g a - 1) t := hwf.1.sub (hasDerivAt_id t)
      exact hdf.differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      have ht_in : t ∈ Set.Ioo 0 T :=
        ⟨lt_of_le_of_lt ht₁0 ht.1, lt_of_lt_of_le ht.2 ht₂T⟩
      have hwf := hasDerivAt_wavefrontTimeRight_le_one ha hg
        (hlow t ⟨le_of_lt ht.1, le_of_lt ht.2⟩) (hneg t ht)
        (hderiv t ht_in).1 (hderiv t ht_in).2
      have hdf : HasDerivAt f ((deriv γ t 0 - wavefrontProfileDeriv a (γ t 1) * deriv γ t 1) /
          matchingHorizontalSpeed g a - 1) t := hwf.1.sub (hasDerivAt_id t)
      rw [hdf.deriv, sub_nonpos]
      exact hwf.2
  have hle := hf_anti ⟨le_refl t₁, ht₁₂⟩ ⟨ht₁₂, le_refl t₂⟩ ht₁₂
  dsimp only [f] at hle
  linarith

lemma wavefrontTimeLeft_interval_bound {a g T t₁ t₂ : ℝ} {γ : ℝ → Plane}
    (ha : 0 < a) (hg : 0 < g) (ht₁0 : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂T : t₂ ≤ T)
    (hcont : ContinuousOn γ (Set.Icc 0 T))
    (hlow : ∀ t ∈ Set.Icc t₁ t₂, -2 * a ≤ γ t 1)
    (hneg : ∀ t ∈ Set.Ioo t₁ t₂, γ t 1 < 0)
    (hderiv : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt γ (deriv γ t) t ∧ ‖deriv γ t‖ = gravitationalSpeed g (γ t 1)) :
    wavefrontTimeLeft a g (γ t₂) - wavefrontTimeLeft a g (γ t₁) ≤ t₂ - t₁ := by
  let f : ℝ → ℝ := fun t ↦ wavefrontTimeLeft a g (γ t) - t
  have hf_cont : ContinuousOn f (Set.Icc t₁ t₂) := by
    have h0 : ContinuousOn (fun t ↦ γ t 0) (Set.Icc t₁ t₂) :=
      ((EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).continuous.comp_continuousOn hcont).mono
        (Set.Icc_subset_Icc ht₁0 ht₂T)
    have h1 : ContinuousOn (fun t ↦ γ t 1) (Set.Icc t₁ t₂) :=
      ((EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).continuous.comp_continuousOn hcont).mono
        (Set.Icc_subset_Icc ht₁0 ht₂T)
    have hp : ContinuousOn (fun t ↦ wavefrontProfile a (γ t 1)) (Set.Icc t₁ t₂) :=
      (continuous_wavefrontProfile ha).comp_continuousOn h1
    have hfeq : Set.EqOn f (fun t ↦ (γ t 0 + wavefrontProfile a (γ t 1)) /
        matchingHorizontalSpeed g a - t) (Set.Icc t₁ t₂) := fun t _ ↦ by
      dsimp only [f]; rw [wavefrontTimeLeft_eq]
    exact (((h0.add hp).div_const _).sub continuousOn_id).congr hfeq
  have hf_anti : AntitoneOn f (Set.Icc t₁ t₂) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc t₁ t₂) hf_cont
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht
      have ht_in : t ∈ Set.Ioo 0 T :=
        ⟨lt_of_le_of_lt ht₁0 ht.1, lt_of_lt_of_le ht.2 ht₂T⟩
      have hwf := hasDerivAt_wavefrontTimeLeft_le_one ha hg
        (hlow t ⟨le_of_lt ht.1, le_of_lt ht.2⟩) (hneg t ht)
        (hderiv t ht_in).1 (hderiv t ht_in).2
      have hdf : HasDerivAt f ((deriv γ t 0 + wavefrontProfileDeriv a (γ t 1) * deriv γ t 1) /
          matchingHorizontalSpeed g a - 1) t := hwf.1.sub (hasDerivAt_id t)
      exact hdf.differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      have ht_in : t ∈ Set.Ioo 0 T :=
        ⟨lt_of_le_of_lt ht₁0 ht.1, lt_of_lt_of_le ht.2 ht₂T⟩
      have hwf := hasDerivAt_wavefrontTimeLeft_le_one ha hg
        (hlow t ⟨le_of_lt ht.1, le_of_lt ht.2⟩) (hneg t ht)
        (hderiv t ht_in).1 (hderiv t ht_in).2
      have hdf : HasDerivAt f ((deriv γ t 0 + wavefrontProfileDeriv a (γ t 1) * deriv γ t 1) /
          matchingHorizontalSpeed g a - 1) t := hwf.1.sub (hasDerivAt_id t)
      rw [hdf.deriv, sub_nonpos]
      exact hwf.2
  have hle := hf_anti ⟨le_refl t₁, ht₁₂⟩ ⟨ht₁₂, le_refl t₂⟩ ht₁₂
  dsimp only [f] at hle
  linarith

private lemma descending_in_strip_bound {g a θZ T : ℝ} {γ : ℝ → Plane}
    (hg : 0 < g) (ha : 0 < a) (hθ0 : 0 < θZ) (hθpi : θZ ≤ Real.pi)
    (hpath : IsGravitationalPath g T (invertedCycloid a θZ) γ)
    (hstrip : ∀ t ∈ Set.Icc 0 T, -2 * a ≤ γ t 1) :
    θZ * Real.sqrt (a / g) ≤ T := by
  obtain ⟨hT_pos, hcont, hγ0, hγT, hnonpos, hderiv⟩ := hpath
  have hu_pos : 0 < matchingHorizontalSpeed g a := matchingHorizontalSpeed_pos hg ha
  have hyZ_neg : invertedCycloid a θZ 1 < 0 := by
    rw [invertedCycloid_one_coord]
    have hcos_lt : Real.cos θZ < 1 := by
      have hθ2 : 2 * (θZ / 2) = θZ := by ring
      have hcos : Real.cos θZ = 1 - 2 * Real.sin (θZ / 2) ^ 2 := by
        have h1 := Real.cos_two_mul (θZ / 2)
        have h2 := Real.sin_sq_add_cos_sq (θZ / 2)
        rw [hθ2] at h1
        linarith
      have hsin : 0 < Real.sin (θZ / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      rw [hcos]
      nlinarith [sq_pos_of_pos hsin]
    nlinarith
  let S : Set ℝ := {t ∈ Set.Icc 0 T | γ t 1 = 0}
  have hS_ne : S.Nonempty := ⟨0, ⟨le_refl 0, le_of_lt hT_pos⟩, by rw [hγ0, origin2_one]⟩
  have hS_bdd : BddAbove S := ⟨T, fun t ht ↦ ht.1.2⟩
  have hS_closed : IsClosed S := by
    have h1 : ContinuousOn (fun t ↦ γ t 1) (Set.Icc 0 T) :=
      (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).continuous.comp_continuousOn hcont
    exact h1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  let t₀ : ℝ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ht₀_lt_T : t₀ < T := by
    rcases lt_or_eq_of_le ht₀_mem.1.2 with hlt | heq
    · exact hlt
    · exfalso
      have h1 := ht₀_mem.2
      rw [heq, hγT] at h1
      linarith
  have hneg_after : ∀ t ∈ Set.Ioo t₀ T, γ t 1 < 0 := by
    intro t ht
    have hle := hnonpos t ⟨le_trans ht₀_mem.1.1 (le_of_lt ht.1), le_of_lt ht.2⟩
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      have hmem : t ∈ S := ⟨⟨le_trans ht₀_mem.1.1 (le_of_lt ht.1), le_of_lt ht.2⟩, heq⟩
      have hle_sup := le_csSup hS_bdd hmem
      linarith [ht.1]
  have hbound1 : wavefrontTimeRight a g (γ t₀) - wavefrontTimeRight a g origin2 ≤ t₀ := by
    have hx_le := horizontal_displacement_le_speed_time hg ht₀_mem.1.1 ht₀_mem.1.2 hcont
      (fun t ht ↦ ⟨hstrip t ht, hnonpos t ht⟩) hderiv
    rw [hγ0, origin2_zero] at hx_le
    have hwf_t₀ : wavefrontTimeRight a g (γ t₀) =
        (γ t₀ 0 - a * Real.pi) / matchingHorizontalSpeed g a := by
      rw [wavefrontTimeRight_eq, ht₀_mem.2, wavefrontProfile_at_zero ha]
    rw [hwf_t₀, wavefrontTimeRight_origin ha]
    have hdiff : (γ t₀ 0 - a * Real.pi) / matchingHorizontalSpeed g a -
        -(a * Real.pi) / matchingHorizontalSpeed g a =
        γ t₀ 0 / matchingHorizontalSpeed g a := by ring
    rw [hdiff, div_le_iff₀ hu_pos]
    linarith
  have hbound2 : wavefrontTimeRight a g (invertedCycloid a θZ) -
      wavefrontTimeRight a g (γ t₀) ≤ T - t₀ := by
    rw [← hγT]
    exact wavefrontTimeRight_interval_bound ha hg ht₀_mem.1.1 (le_of_lt ht₀_lt_T) le_rfl
      hcont (fun t ht ↦ hstrip t ⟨le_trans ht₀_mem.1.1 ht.1, ht.2⟩) hneg_after hderiv
  rw [← wavefrontTimeRight_invertedCycloid ha hg (le_of_lt hθ0) hθpi]
  linarith

lemma two_branch_wavefront_lower_bound {g a' T : ℝ} {Z : Plane} {γ : ℝ → Plane}
    (hg : 0 < g) (ha' : 0 < a')
    (hpath : IsGravitationalPath g T Z γ)
    (hstrip : ∀ t ∈ Set.Icc 0 T, -2 * a' ≤ γ t 1)
    (hreach_bottom : ∃ tB ∈ Set.Icc 0 T, γ tB 1 = -2 * a') :
    scaledWavefrontTime g (Z 0) (Z 1) a' ≤ T := by
  obtain ⟨hT_pos, hcont, hγ0, hγT, hnonpos, hderiv⟩ := hpath
  obtain ⟨tB, htB_mem, htB_eq⟩ := hreach_bottom
  have hu_pos : 0 < matchingHorizontalSpeed g a' := matchingHorizontalSpeed_pos hg ha'
  let S₀ : Set ℝ := {t ∈ Set.Icc 0 tB | γ t 1 = 0}
  have hS₀_ne : S₀.Nonempty := ⟨0, ⟨le_refl 0, htB_mem.1⟩, by rw [hγ0, origin2_one]⟩
  have hS₀_bdd : BddAbove S₀ := ⟨tB, fun t ht ↦ ht.1.2⟩
  have hS₀_closed : IsClosed S₀ := by
    have h1 : ContinuousOn (fun t ↦ γ t 1) (Set.Icc 0 tB) :=
      ((EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).continuous.comp_continuousOn hcont).mono
        (Set.Icc_subset_Icc_right htB_mem.2)
    exact h1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  let t₀ : ℝ := sSup S₀
  have ht₀_mem : t₀ ∈ S₀ := hS₀_closed.csSup_mem hS₀_ne hS₀_bdd
  have ht₀_le_tB : t₀ ≤ tB := ht₀_mem.1.2
  have hneg_seg1 : ∀ t ∈ Set.Ioo t₀ tB, γ t 1 < 0 := by
    intro t ht
    have hle := hnonpos t ⟨le_trans ht₀_mem.1.1 (le_of_lt ht.1),
      le_trans (le_of_lt ht.2) htB_mem.2⟩
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      have hmem : t ∈ S₀ := ⟨⟨le_trans ht₀_mem.1.1 (le_of_lt ht.1), le_of_lt ht.2⟩, heq⟩
      have hle_sup := le_csSup hS₀_bdd hmem
      linarith [ht.1]
  have hseg1_a : wavefrontTimeRight a' g (γ t₀) +
      a' * Real.pi / matchingHorizontalSpeed g a' ≤ t₀ := by
    have hx_le := horizontal_displacement_le_speed_time hg ht₀_mem.1.1
      (le_trans ht₀_le_tB htB_mem.2) hcont (fun t ht ↦ ⟨hstrip t ht, hnonpos t ht⟩) hderiv
    rw [hγ0, origin2_zero] at hx_le
    have hwf_t₀ : wavefrontTimeRight a' g (γ t₀) =
        (γ t₀ 0 - a' * Real.pi) / matchingHorizontalSpeed g a' := by
      rw [wavefrontTimeRight_eq, ht₀_mem.2, wavefrontProfile_at_zero ha']
    rw [hwf_t₀, sub_div, sub_add_cancel, div_le_iff₀ hu_pos]
    linarith
  have hseg1_b : wavefrontTimeRight a' g (γ tB) - wavefrontTimeRight a' g (γ t₀) ≤ tB - t₀ :=
    wavefrontTimeRight_interval_bound ha' hg ht₀_mem.1.1 ht₀_le_tB htB_mem.2
      hcont (fun t ht ↦ hstrip t ⟨le_trans ht₀_mem.1.1 ht.1, le_trans ht.2 htB_mem.2⟩)
      hneg_seg1 hderiv
  let S₁ : Set ℝ := {t ∈ Set.Icc tB T | γ t 1 = 0}
  have hseg2 : wavefrontTimeLeft a' g Z - wavefrontTimeLeft a' g (γ tB) ≤ T - tB := by
    by_cases hS₁_ne : S₁.Nonempty
    · have hS₁_bdd : BddBelow S₁ := ⟨tB, fun t ht ↦ ht.1.1⟩
      have hS₁_closed : IsClosed S₁ := by
        have h1 : ContinuousOn (fun t ↦ γ t 1) (Set.Icc tB T) :=
          ((EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).continuous.comp_continuousOn
            hcont).mono (Set.Icc_subset_Icc_left htB_mem.1)
        exact h1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
      let t₁ : ℝ := sInf S₁
      have ht₁_mem : t₁ ∈ S₁ := hS₁_closed.csInf_mem hS₁_ne hS₁_bdd
      have hneg_seg2 : ∀ t ∈ Set.Ioo tB t₁, γ t 1 < 0 := by
        intro t ht
        have hle := hnonpos t ⟨le_trans htB_mem.1 (le_of_lt ht.1),
          le_trans (le_of_lt ht.2) ht₁_mem.1.2⟩
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact hlt
        · exfalso
          have hmem : t ∈ S₁ := ⟨⟨le_of_lt ht.1, le_trans (le_of_lt ht.2) ht₁_mem.1.2⟩, heq⟩
          have hge_inf := csInf_le hS₁_bdd hmem
          linarith [ht.2]
      have hseg2_a : wavefrontTimeLeft a' g (γ t₁) - wavefrontTimeLeft a' g (γ tB) ≤ t₁ - tB :=
        wavefrontTimeLeft_interval_bound ha' hg htB_mem.1 ht₁_mem.1.1 ht₁_mem.1.2
          hcont (fun t ht ↦ hstrip t ⟨le_trans htB_mem.1 ht.1, le_trans ht.2 ht₁_mem.1.2⟩)
          hneg_seg2 hderiv
      have hseg2_b : wavefrontTimeLeft a' g Z - wavefrontTimeLeft a' g (γ t₁) ≤ T - t₁ := by
        have hdx_t₁_T : γ T 0 - γ t₁ 0 ≤ matchingHorizontalSpeed g a' * (T - t₁) := by
          let f : ℝ → ℝ := fun t ↦ γ t 0 - matchingHorizontalSpeed g a' * t
          have hf_cont : ContinuousOn f (Set.Icc t₁ T) := by
            have h0 : ContinuousOn (fun t ↦ γ t 0) (Set.Icc t₁ T) :=
              ((EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).continuous.comp_continuousOn
                hcont).mono (Set.Icc_subset_Icc_left (le_trans htB_mem.1 ht₁_mem.1.1))
            exact h0.sub (continuous_const.mul continuous_id).continuousOn
          have hf_deriv : ∀ t ∈ Set.Ioo t₁ T,
              HasDerivAt f (deriv γ t 0 - matchingHorizontalSpeed g a') t := by
            intro t ht
            have ht_in : t ∈ Set.Ioo 0 T :=
              ⟨lt_of_le_of_lt (le_trans htB_mem.1 ht₁_mem.1.1) ht.1, ht.2⟩
            have hd0 : HasDerivAt (fun s ↦ γ s 0) (deriv γ t 0) t :=
              (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
                t (hderiv t ht_in).1
            have hlin : HasDerivAt (fun s : ℝ ↦ matchingHorizontalSpeed g a' * s)
                (matchingHorizontalSpeed g a') t := by
              simpa using (hasDerivAt_id t).const_mul (matchingHorizontalSpeed g a')
            exact hd0.sub hlin
          have hf_anti : AntitoneOn f (Set.Icc t₁ T) := by
            refine antitoneOn_of_deriv_nonpos (convex_Icc t₁ T) hf_cont
              (fun t ht ↦ ?_) (fun t ht ↦ ?_)
            · rw [interior_Icc] at ht
              exact (hf_deriv t ht).differentiableAt.differentiableWithinAt
            · rw [interior_Icc] at ht
              have ht_in : t ∈ Set.Ioo 0 T :=
                ⟨lt_of_le_of_lt (le_trans htB_mem.1 ht₁_mem.1.1) ht.1, ht.2⟩
              rw [(hf_deriv t ht).deriv, sub_nonpos]
              have hcoord_le : deriv γ t 0 ≤ ‖deriv γ t‖ := by
                calc deriv γ t 0 ≤ |deriv γ t 0| := le_abs_self _
                  _ = ‖deriv γ t 0‖ := (Real.norm_eq_abs _).symm
                  _ ≤ ‖deriv γ t‖ := PiLp.norm_apply_le (deriv γ t) 0
              have hb1 := hstrip t ⟨le_of_lt ht_in.1, le_of_lt ht_in.2⟩
              have hb2 := hnonpos t ⟨le_of_lt ht_in.1, le_of_lt ht_in.2⟩
              have hv_le : gravitationalSpeed g (γ t 1) ≤ matchingHorizontalSpeed g a' := by
                rw [gravitationalSpeed_eq, matchingHorizontalSpeed_eq]
                exact Real.sqrt_le_sqrt (by nlinarith)
              linarith [(hderiv t ht_in).2]
          have hle := hf_anti ⟨le_refl t₁, ht₁_mem.1.2⟩ ⟨ht₁_mem.1.2, le_rfl⟩ ht₁_mem.1.2
          dsimp only [f] at hle
          linarith
        rw [hγT] at hdx_t₁_T
        have hprof_Z_le : wavefrontProfile a' (Z 1) ≤ a' * Real.pi := by
          have hang_le : wavefrontAngle a' (Z 1) ≤ Real.pi := wavefrontAngle_le_pi _ _
          have hang_nonneg : 0 ≤ wavefrontAngle a' (Z 1) := wavefrontAngle_nonneg _ _
          have hsub_le :
              wavefrontAngle a' (Z 1) - Real.sin (wavefrontAngle a' (Z 1)) ≤ Real.pi := by
            have hsin_nonneg : 0 ≤ Real.sin (wavefrontAngle a' (Z 1)) :=
              Real.sin_nonneg_of_nonneg_of_le_pi hang_nonneg hang_le
            linarith
          have hy_low : -2 * a' ≤ Z 1 := by
            rw [← hγT]; exact hstrip T ⟨le_of_lt hT_pos, le_rfl⟩
          rw [wavefrontProfile_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hy_low h)]
          exact mul_le_mul_of_nonneg_left hsub_le (le_of_lt ha')
        have hwf_t₁ : wavefrontTimeLeft a' g (γ t₁) =
            (γ t₁ 0 + a' * Real.pi) / matchingHorizontalSpeed g a' := by
          rw [wavefrontTimeLeft_eq, ht₁_mem.2, wavefrontProfile_at_zero ha']
        rw [hwf_t₁, wavefrontTimeLeft_eq, div_sub_div_same, div_le_iff₀ hu_pos]
        linarith
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hS₁_ne
      have hneg_seg2 : ∀ t ∈ Set.Ioo tB T, γ t 1 < 0 := by
        intro t ht
        have hle := hnonpos t ⟨le_trans htB_mem.1 (le_of_lt ht.1), le_of_lt ht.2⟩
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact hlt
        · exfalso
          have hmem : t ∈ S₁ := ⟨⟨le_of_lt ht.1, le_of_lt ht.2⟩, heq⟩
          rw [hS₁_ne] at hmem
          exact hmem
      rw [← hγT]
      exact wavefrontTimeLeft_interval_bound ha' hg htB_mem.1 htB_mem.2 le_rfl
        hcont (fun t ht ↦ hstrip t ⟨le_trans htB_mem.1 ht.1, ht.2⟩) hneg_seg2 hderiv
  have hbot_eq : wavefrontTimeRight a' g (γ tB) = wavefrontTimeLeft a' g (γ tB) := by
    have hpt : γ tB = vec2 (γ tB 0) (-2 * a') := plane_ext rfl htB_eq
    rw [hpt, wavefrontTimeRight_at_bottom ha', wavefrontTimeLeft_at_bottom ha']
  rw [scaledWavefrontTime_eq]
  rw [wavefrontTimeLeft_eq, wavefrontTimeLeft_eq] at hseg2
  rw [wavefrontTimeLeft_eq] at hbot_eq
  have hsum_eq : (Z 0 + wavefrontProfile a' (Z 1)) / matchingHorizontalSpeed g a' +
      a' * Real.pi / matchingHorizontalSpeed g a' =
      (Z 0 + a' * Real.pi + wavefrontProfile a' (Z 1)) / matchingHorizontalSpeed g a' := by
    ring
  linarith

private lemma exists_min_height_neg {g a θZ T : ℝ} {γ : ℝ → Plane}
    (ha : 0 < a) (hθ0 : 0 < θZ)
    (hpath : IsGravitationalPath g T (invertedCycloid a θZ) γ) :
    ∃ tB ∈ Set.Icc 0 T, γ tB 1 < 0 ∧ ∀ t ∈ Set.Icc 0 T, γ tB 1 ≤ γ t 1 := by
  obtain ⟨hT_pos, hcont, hγ0, hγT, hnonpos, hderiv⟩ := hpath
  have hy_cont : ContinuousOn (fun t ↦ γ t 1) (Set.Icc 0 T) :=
    (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).continuous.comp_continuousOn hcont
  obtain ⟨tB, htB_mem, htB_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (le_of_lt hT_pos)) hy_cont
  refine ⟨tB, htB_mem, ?_, fun t ht ↦ htB_min ht⟩
  rcases lt_or_eq_of_le (hnonpos tB htB_mem) with hlt | heq
  · exact hlt
  · exfalso
    have hy_zero : ∀ t ∈ Set.Icc 0 T, γ t 1 = 0 := fun t ht ↦
      le_antisymm (hnonpos t ht) (heq ▸ htB_min ht)
    have hderiv0_zero : ∀ t ∈ Set.Ioo 0 T, deriv γ t 0 = 0 := by
      intro t ht
      have hsp := (hderiv t ht).2
      rw [hy_zero t ⟨le_of_lt ht.1, le_of_lt ht.2⟩, gravitationalSpeed_eq, mul_zero,
        Real.sqrt_zero] at hsp
      have hd0 : deriv γ t = 0 := norm_eq_zero.mp hsp
      simp [hd0]
    have hx_cont : ContinuousOn (fun t ↦ γ t 0) (Set.Icc 0 T) :=
      (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).continuous.comp_continuousOn hcont
    have hx_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt (fun s ↦ γ s 0) (deriv γ t 0) t :=
      fun t ht ↦ (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
        t (hderiv t ht).1
    have hx_mono : MonotoneOn (fun t ↦ γ t 0) (Set.Icc 0 T) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hx_cont
        (fun x hx ↦ by
          rw [interior_Icc] at hx
          exact (hx_deriv x hx).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          rw [interior_Icc] at hx
          rw [(hx_deriv x hx).deriv, hderiv0_zero x hx])
    have hx_anti : AntitoneOn (fun t ↦ γ t 0) (Set.Icc 0 T) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hx_cont
        (fun x hx ↦ by
          rw [interior_Icc] at hx
          exact (hx_deriv x hx).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          rw [interior_Icc] at hx
          rw [(hx_deriv x hx).deriv, hderiv0_zero x hx])
    have hle1 := hx_mono ⟨le_refl 0, le_of_lt hT_pos⟩ ⟨le_of_lt hT_pos, le_rfl⟩ (le_of_lt hT_pos)
    have hle2 := hx_anti ⟨le_refl 0, le_of_lt hT_pos⟩ ⟨le_of_lt hT_pos, le_rfl⟩ (le_of_lt hT_pos)
    have hxT0 : γ T 0 = γ 0 0 := le_antisymm hle2 hle1
    rw [hγT, hγ0, invertedCycloid_zero_coord, origin2_zero] at hxT0
    have hsin_lt : Real.sin θZ < θZ := by
      rcases le_or_gt θZ Real.pi with hle | hgt
      · let k : ℝ → ℝ := fun t ↦ t - Real.sin t
        have hk_mono : StrictMonoOn k (Set.Icc 0 θZ) := by
          refine strictMonoOn_of_deriv_pos (convex_Icc 0 θZ) (by unfold k; fun_prop) (fun t ht ↦ ?_)
          rw [interior_Icc] at ht
          have hd : HasDerivAt k (1 - Real.cos t) t :=
            (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
          rw [hd.deriv]
          have hcos_lt : Real.cos t < 1 := by
            have h1 : Real.cos t < Real.cos 0 :=
              Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
                ⟨le_of_lt ht.1, le_trans (le_of_lt ht.2) hle⟩ ht.1
            rwa [Real.cos_zero] at h1
          linarith
        have hlt := hk_mono ⟨le_rfl, le_of_lt hθ0⟩ ⟨le_of_lt hθ0, le_rfl⟩ hθ0
        dsimp only [k] at hlt
        rw [Real.sin_zero, sub_zero] at hlt
        linarith
      · have h1 := Real.sin_le_one θZ
        have h2 := Real.two_le_pi
        linarith
    nlinarith

/-- **Unconditional brachistochrone theorem across the full cycloid arch $\theta_Z \in (0, 2\pi]$**:
for any destination $Z = P_a(\theta_Z)$ with $a > 0$ and $\theta_Z \in (0, 2\pi]$, every admissible
frictionless gravitational path $\gamma : [0, T] \to \mathbb{R}^2$ from $O = (0, 0)$ to $Z$ takes
time $T \ge T_{\mathrm{cyc}} = \theta_Z \sqrt{a / g}$. -/
theorem brachistochrone_least_time_of_cycloid {g a θZ T : ℝ} {γ : ℝ → Plane}
    (hg : 0 < g) (ha : 0 < a) (hθ0 : 0 < θZ) (hθ2pi : θZ ≤ 2 * Real.pi)
    (hpath : IsGravitationalPath g T (invertedCycloid a θZ) γ) :
    θZ * Real.sqrt (a / g) ≤ T := by
  obtain ⟨tB, htB_mem, hy_neg, hy_min⟩ := exists_min_height_neg ha hθ0 hpath
  set a' : ℝ := -γ tB 1 / 2
  have ha' : 0 < a' := by dsimp only [a']; linarith
  have hstrip' : ∀ t ∈ Set.Icc 0 T, -2 * a' ≤ γ t 1 := by
    intro t ht; dsimp only [a']; linarith [hy_min t ht]
  have hbot' : ∃ tB' ∈ Set.Icc 0 T, γ tB' 1 = -2 * a' :=
    ⟨tB, htB_mem, by dsimp only [a']; ring⟩
  have hwf_bound := two_branch_wavefront_lower_bound hg ha' hpath hstrip' hbot'
  rcases le_total θZ Real.pi with hθpi | hθpi
  · rcases le_total a' a with ha'_le | ha'_ge
    · refine descending_in_strip_bound hg ha hθ0 hθpi hpath (fun t ht ↦ ?_)
      have := hstrip' t ht
      linarith
    · exact le_trans (scaledWavefrontTime_ge_descending hg ha hθ0 hθpi ha'_ge).1 hwf_bound
  · exact le_trans (scaledWavefrontTime_ge_ascending hg ha ha' hθpi hθ2pi
      (by rw [← hpath.2.2.2.1]; exact hstrip' T ⟨le_of_lt hpath.1, le_rfl⟩)).1 hwf_bound

/-- **Brachistochrone theorem (descending half-arch $\theta_Z \in (0, \pi]$)**: every admissible
gravitational path from $O = (0, 0)$ to $Z = P_a(\theta_Z)$ with $\theta_Z \in (0, \pi]$ takes
time $T \ge T_{\mathrm{cyc}} = \theta_Z \sqrt{a / g}$. -/
theorem brachistochrone_least_time_descending {g a θZ T : ℝ} {γ : ℝ → Plane}
    (hg : 0 < g) (ha : 0 < a) (hθ0 : 0 < θZ) (hθpi : θZ ≤ Real.pi)
    (hpath : IsGravitationalPath g T (invertedCycloid a θZ) γ) :
    θZ * Real.sqrt (a / g) ≤ T :=
  brachistochrone_least_time_of_cycloid hg ha hθ0
    (le_trans hθpi (by linarith [Real.pi_pos])) hpath

/-- **Brachistochrone theorem (ascending half-arch $\theta_Z \in [\pi, 2\pi]$)**: every admissible
gravitational path from $O = (0, 0)$ to $Z = P_a(\theta_Z)$ with $\theta_Z \in [\pi, 2\pi]$ takes
time $T \ge T_{\mathrm{cyc}} = \theta_Z \sqrt{a / g}$. -/
theorem brachistochrone_least_time_ascending {g a θZ T : ℝ} {γ : ℝ → Plane}
    (hg : 0 < g) (ha : 0 < a) (hθpi : Real.pi ≤ θZ) (hθ2pi : θZ ≤ 2 * Real.pi)
    (hpath : IsGravitationalPath g T (invertedCycloid a θZ) γ) :
    θZ * Real.sqrt (a / g) ≤ T :=
  brachistochrone_least_time_of_cycloid hg ha
    (lt_of_lt_of_le Real.pi_pos hθpi) hθ2pi hpath

/-- Any admissible gravitational path to $Z = P_a(\theta_Z)$ ($\theta_Z \in (0, 2\pi]$) achieving
the minimum time $T = \theta_Z \sqrt{a / g}$ remains inside the strip $-2a \le y \le 0$, and if
$\theta_Z \ge \pi$ it reaches the bottom generating line $y = -2a$ at some instant $t_B \in [0, T]$.
-/
theorem strip_and_bottom_of_least_time {g a θZ T : ℝ} {γ : ℝ → Plane}
    (hg : 0 < g) (ha : 0 < a) (hθ0 : 0 < θZ) (hθ2pi : θZ ≤ 2 * Real.pi)
    (hpath : IsGravitationalPath g T (invertedCycloid a θZ) γ)
    (heq_time : T = θZ * Real.sqrt (a / g)) :
    (∀ t ∈ Set.Icc 0 T, -2 * a ≤ γ t 1) ∧
    (Real.pi ≤ θZ → ∃ tB ∈ Set.Icc 0 T, γ tB 1 = -2 * a) := by
  obtain ⟨tB, htB_mem, hy_neg, hy_min⟩ := exists_min_height_neg ha hθ0 hpath
  set a' : ℝ := -γ tB 1 / 2
  have ha' : 0 < a' := by dsimp only [a']; linarith
  have hstrip' : ∀ t ∈ Set.Icc 0 T, -2 * a' ≤ γ t 1 := by
    intro t ht; dsimp only [a']; linarith [hy_min t ht]
  have hbot' : ∃ tB' ∈ Set.Icc 0 T, γ tB' 1 = -2 * a' :=
    ⟨tB, htB_mem, by dsimp only [a']; ring⟩
  have hwf_bound := two_branch_wavefront_lower_bound hg ha' hpath hstrip' hbot'
  rcases le_total θZ Real.pi with hθpi | hθpi
  · have ha'_le : a' ≤ a := by
      rcases le_total a' a with hle | hge
      · exact hle
      · have hdesc := scaledWavefrontTime_ge_descending hg ha hθ0 hθpi hge
        have ha'_eq := hdesc.2 (le_antisymm (heq_time ▸ hwf_bound) hdesc.1)
        exact le_of_eq ha'_eq
    refine ⟨fun t ht ↦ by have := hstrip' t ht; linarith, fun hpi ↦ ?_⟩
    have hθ_eq : θZ = Real.pi := le_antisymm hθpi hpi
    subst hθ_eq
    have h_asc := scaledWavefrontTime_ge_ascending hg ha ha' le_rfl hθ2pi
      (by rw [← hpath.2.2.2.1]; exact hstrip' T ⟨le_of_lt hpath.1, le_rfl⟩)
    have ha'_eq : a' = a := h_asc.2.mp (le_antisymm (heq_time ▸ hwf_bound) h_asc.1)
    exact ⟨tB, htB_mem, by dsimp only [a'] at ha'_eq; linarith⟩
  · have h_asc := scaledWavefrontTime_ge_ascending hg ha ha' hθpi hθ2pi
      (by rw [← hpath.2.2.2.1]; exact hstrip' T ⟨le_of_lt hpath.1, le_rfl⟩)
    have ha'_eq : a' = a := h_asc.2.mp (le_antisymm (heq_time ▸ hwf_bound) h_asc.1)
    refine ⟨fun t ht ↦ ?_, fun _ ↦ ⟨tB, htB_mem, by dsimp only [a'] at ha'_eq; linarith⟩⟩
    have := hstrip' t ht
    linarith

end Papers.arxiv_2507_22548
