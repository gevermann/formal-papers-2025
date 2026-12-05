module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Walsken, Matthias Ehrhardt, Pavel
   Petrov, "A Spectral Split-Step Padé Method for Guided Wave Propagation", arXiv:2511.03343
   (v1), https://arxiv.org/abs/2511.03343. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Sound Speed Profiles for Guided Wave Propagation

Lean 4 formalization of the ocean-acoustic sound speed profiles, wavenumber perturbations, and
synoptic eddy benchmark parameters from Daniel Walsken, Matthias Ehrhardt, and Pavel Petrov,
*A Spectral Split-Step Padé Method for Guided Wave Propagation* (`arXiv:2511.03343v1`,
<https://arxiv.org/abs/2511.03343>). All proofs rely only on standard Lean axioms.

## Main declarations

- **Munk Sound Speed Profile and Wavenumber Perturbation**:
  - `Papers.«arxiv-2511.03343».munkEta`, `Papers.«arxiv-2511.03343».munkProfile`,
    `Papers.«arxiv-2511.03343».munkProfile_1300`, `Papers.«arxiv-2511.03343».le_munkProfile`,
    `Papers.«arxiv-2511.03343».munkProfile_eq_1500_iff`,
    `Papers.«arxiv-2511.03343».strictAntiOn_munkProfile_Iic`,
    `Papers.«arxiv-2511.03343».strictMonoOn_munkProfile_Ici`,
    `Papers.«arxiv-2511.03343».contDiff_munkProfile`,
    `Papers.«arxiv-2511.03343».munkProfile_le_on_Icc`: canonical deep-water Munk channel profile
    with unique SOFAR minimum $1500\;\mathrm{m\,s}^{-1}$ at $z = 1300\;\mathrm{m}$ and upper
    bound $1555\;\mathrm{m\,s}^{-1}$ on $[0, 4000]$.
  - `Papers.«arxiv-2511.03343».wavenumber`, `Papers.«arxiv-2511.03343».deltaKSq`,
    `Papers.«arxiv-2511.03343».wavenumber_pos`,
    `Papers.«arxiv-2511.03343».wavenumber_munkProfile_pos`,
    `Papers.«arxiv-2511.03343».deltaKSq_munkProfile_bounds`,
    `Papers.«arxiv-2511.03343».abs_deltaKSq_munkProfile_le`,
    `Papers.«arxiv-2511.03343».deltaKSq_munkProfile_pos`,
    `Papers.«arxiv-2511.03343».deltaKSq_munkProfile_nonpos_of_ref1500`: positivity and two-sided
    bounds on the wavenumber perturbation $\delta k^2$ for the Munk profile on $[0, 4000]$.
- **Synoptic Eddy Sound Speed Perturbation and Table Parameters**:
  - `Papers.«arxiv-2511.03343».eddyProfile`, `Papers.«arxiv-2511.03343».eddyProfile2D`,
    `Papers.«arxiv-2511.03343».eddyProfile_self_z`,
    `Papers.«arxiv-2511.03343».eddyProfile_antisymm_z`,
    `Papers.«arxiv-2511.03343».eddyProfile_nonpos_of_ge`,
    `Papers.«arxiv-2511.03343».eddyProfile_nonneg_of_le`,
    `Papers.«arxiv-2511.03343».abs_eddyProfile_le`,
    `Papers.«arxiv-2511.03343».abs_eddyProfile_attained`: parameterized synoptic eddy perturbation,
    depth antisymmetry, sign structure, and sharp global bound
    $|c_{\mathrm{Eddy}}| \le |c_m| / \sqrt{2 e \beta}$ with attainment witness.
  - `Papers.«arxiv-2511.03343».table1Eddy`, `Papers.«arxiv-2511.03343».table1TotalSpeed`,
    `Papers.«arxiv-2511.03343».abs_table1Eddy_lt_fifteen`,
    `Papers.«arxiv-2511.03343».abs_table1Eddy_le_twenty`,
    `Papers.«arxiv-2511.03343».table1TotalSpeed_pos`: global bounds $|c_{\mathrm{Eddy}}| < 15$
    (hence $\le 20$) and $1480 < c_{\mathrm{Munk}} + c_{\mathrm{Eddy}}$ for the synoptic eddy
    benchmark parameters.

## Source correspondence

- Section 4.1 (`\label{eq:Munk}`): `munkEta`, `munkProfile`, `wavenumber`, `deltaKSq`.
- Section 4.2 (`\label{eq:Eddy}`, total sound speed $c(r,z)$, and `\label{tab:eddy}`):
  `eddyProfile`, `eddyProfile2D`, `table1Eddy`, `table1TotalSpeed`. The source writes
  $c_{\mathrm{Eddy}}(r, z)$ on the left-hand side with $(x, y, z)$ on the right-hand side;
  `eddyProfile` formalizes the three-dimensional formula and `eddyProfile2D` evaluates the slice
  $x = r$, $y = y_0$.
-/

public section

namespace Papers.arxiv_2511_03343

/-! ### Munk Sound Speed Profile and Wavenumber Perturbation -/

/-- Dimensionless depth coordinate `\eta(z) = 2 * (z - 1300) / 1300` for the Munk profile. -/
noncomputable def munkEta (z : ℝ) : ℝ := 2 * (z - 1300) / 1300

/-- Function-level unfolding equation for `munkEta`. -/
theorem munkEta_def : munkEta = fun z ↦ 2 * (z - 1300) / 1300 := by rfl

@[simp, grind =]
theorem munkEta_apply (z : ℝ) : munkEta z = 2 * (z - 1300) / 1300 := by rfl

/-- Deep-water Munk sound speed profile `1500 * (1 + 0.00737 * (\eta(z) + \exp(-\eta(z)) - 1))`. -/
noncomputable def munkProfile (z : ℝ) : ℝ :=
  1500 * (1 + 0.00737 * (munkEta z + Real.exp (-munkEta z) - 1))

/-- Function-level unfolding equation for `munkProfile`. -/
theorem munkProfile_def :
    munkProfile = fun z ↦ 1500 * (1 + 0.00737 * (munkEta z + Real.exp (-munkEta z) - 1)) := by
  rfl

@[simp, grind =]
theorem munkProfile_apply (z : ℝ) :
    munkProfile z = 1500 * (1 + 0.00737 * (munkEta z + Real.exp (-munkEta z) - 1)) := by
  rfl

/-- At the SOFAR channel axis `z = 1300`, the Munk sound speed equals `1500`. -/
theorem munkProfile_1300 : munkProfile 1300 = 1500 := by simp

/-- Global lower bound `1500 ≤ munkProfile z` for all `z : ℝ`. -/
theorem le_munkProfile (z : ℝ) : 1500 ≤ munkProfile z := by
  have h := Real.add_one_le_exp (-munkEta z)
  rw [munkProfile_apply]
  linarith

/-- The Munk profile attains its minimum `1500` exclusively at the channel axis `z = 1300`. -/
theorem munkProfile_eq_1500_iff (z : ℝ) : munkProfile z = 1500 ↔ z = 1300 := by
  constructor
  · intro h
    rw [munkProfile_apply] at h
    have hexp : Real.exp (-munkEta z) = -munkEta z + 1 := by linarith
    have hη : -munkEta z = 0 := by
      by_contra hne
      linarith [Real.add_one_lt_exp hne]
    rw [munkEta_apply] at hη
    linarith
  · intro hz
    rw [hz, munkProfile_1300]

private theorem hasDerivAt_munkProfile (z : ℝ) :
    HasDerivAt munkProfile (1500 * 0.00737 * (2 / 1300) * (1 - Real.exp (-munkEta z))) z := by
  have hη : HasDerivAt munkEta (2 / 1300) z := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 / 1300 * (x - 1300)) (2 / 1300 * 1) z :=
      ((hasDerivAt_id z).sub_const 1300).const_mul (2 / 1300)
    have h2 : (fun x : ℝ ↦ 2 / 1300 * (x - 1300)) = munkEta := by
      ext x; simp only [munkEta_apply]; ring
    rw [h2, mul_one] at h1
    exact h1
  have hexp : HasDerivAt (fun x ↦ Real.exp (-munkEta x)) (Real.exp (-munkEta z) * -(2 / 1300)) z :=
    hη.neg.exp
  have hinner :
      HasDerivAt (fun x ↦ munkEta x + Real.exp (-munkEta x) - 1)
        (2 / 1300 * (1 - Real.exp (-munkEta z))) z := by
    convert (hη.add hexp).sub_const 1 using 1; ring
  have hfull :
      HasDerivAt (fun x ↦ 1500 * (1 + 0.00737 * (munkEta x + Real.exp (-munkEta x) - 1)))
        (1500 * 0.00737 * (2 / 1300) * (1 - Real.exp (-munkEta z))) z := by
    convert ((hinner.const_mul 0.00737).const_add 1).const_mul 1500 using 1; ring
  simpa only [← munkProfile_def] using hfull

private theorem continuous_munkProfile : Continuous munkProfile :=
  continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_munkProfile z).continuousAt

/-- The Munk profile is strictly decreasing above the channel axis (`z ≤ 1300`). -/
theorem strictAntiOn_munkProfile_Iic : StrictAntiOn munkProfile (Set.Iic 1300) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic 1300) continuous_munkProfile.continuousOn ?_
  intro z hz
  rw [interior_Iic, Set.mem_Iio] at hz
  rw [(hasDerivAt_munkProfile z).deriv]
  have hη_neg : munkEta z < 0 := by rw [munkEta_apply]; linarith
  have h1_lt : 1 < Real.exp (-munkEta z) := Real.one_lt_exp_iff.mpr (neg_pos.mpr hη_neg)
  nlinarith

/-- The Munk profile is strictly increasing below the channel axis (`1300 ≤ z`). -/
theorem strictMonoOn_munkProfile_Ici : StrictMonoOn munkProfile (Set.Ici 1300) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1300) continuous_munkProfile.continuousOn ?_
  intro z hz
  rw [interior_Ici, Set.mem_Ioi] at hz
  rw [(hasDerivAt_munkProfile z).deriv]
  have hη_pos : 0 < munkEta z := by rw [munkEta_apply]; linarith
  have hlt_1 : Real.exp (-munkEta z) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hη_pos)
  nlinarith

section MunkSmoothness

open scoped ContDiff

/-- The Munk profile is infinitely differentiable on `ℝ`. -/
theorem contDiff_munkProfile : ContDiff ℝ ∞ munkProfile := by
  rw [munkProfile_def]
  have hsub : ContDiff ℝ ∞ (fun z : ℝ ↦ z - 1300) := contDiff_id.sub contDiff_const
  have hη : ContDiff ℝ ∞ munkEta := by
    rw [munkEta_def]
    exact (contDiff_const.mul hsub).div_const 1300
  exact contDiff_const.mul
    (contDiff_const.add (contDiff_const.mul ((hη.add (Real.contDiff_exp.comp hη.neg)).sub
      contDiff_const)))

end MunkSmoothness

/-- On the 4 km depth interval `[0, 4000]`, the Munk sound speed never exceeds `1555`. -/
theorem munkProfile_le_on_Icc : ∀ z ∈ Set.Icc 0 4000, munkProfile z ≤ 1555 := by
  have hm0 : munkProfile 0 ≤ 1555 := by
    have hexp2 : Real.exp 2 < 2.72 ^ 2 := by
      have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h2]
      nlinarith [Real.exp_pos 1]
    have hη0 : munkEta 0 = -2 := by rw [munkEta_apply]; norm_num
    rw [munkProfile_apply, hη0]
    norm_num at hexp2 ⊢
    linarith
  have hm4000 : munkProfile 4000 ≤ 1555 := by
    have hη4000 : munkEta 4000 = 54 / 13 := by rw [munkEta_apply]; norm_num
    have hexp_le : Real.exp (-(54 / 13 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    rw [munkProfile_apply, hη4000]
    linarith
  intro z hz
  rcases le_total z 1300 with hz1 | hz2
  · exact (strictAntiOn_munkProfile_Iic.antitoneOn (Set.mem_Iic.mpr (by norm_num))
      (Set.mem_Iic.mpr hz1) hz.1).trans hm0
  · exact (strictMonoOn_munkProfile_Ici.monotoneOn (Set.mem_Ici.mpr hz2)
      (Set.mem_Ici.mpr (by norm_num)) hz.2).trans hm4000

/-- Acoustic wavenumber `k = \omega / c` for angular frequency `\omega` and sound speed `c`. -/
noncomputable def wavenumber (ω c : ℝ) : ℝ := ω / c

/-- Curried unfolding equation for `wavenumber`. -/
theorem wavenumber_def (ω : ℝ) : wavenumber ω = fun c ↦ ω / c := by rfl

@[simp, grind =]
theorem wavenumber_apply (ω c : ℝ) : wavenumber ω c = ω / c := by rfl

/-- Positivity of `wavenumber ω c` for positive angular frequency and positive sound speed. -/
theorem wavenumber_pos {ω c : ℝ} (hω : 0 < ω) (hc : 0 < c) : 0 < wavenumber ω c :=
  div_pos hω hc

/-- Positivity of the Munk-profile wavenumber for positive angular frequency. -/
theorem wavenumber_munkProfile_pos {ω : ℝ} (hω : 0 < ω) (z : ℝ) :
    0 < wavenumber ω (munkProfile z) :=
  wavenumber_pos hω (lt_of_lt_of_le (by norm_num) (le_munkProfile z))

/-- Squared wavenumber perturbation `\delta k^2 = (\omega / c)^2 - k_0^2` relative to a
reference wavenumber `k_0`. -/
noncomputable def deltaKSq (k₀ ω c : ℝ) : ℝ := (ω / c) ^ 2 - k₀ ^ 2

/-- Curried unfolding equation for `deltaKSq`. -/
theorem deltaKSq_def (k₀ ω : ℝ) : deltaKSq k₀ ω = fun c ↦ (ω / c) ^ 2 - k₀ ^ 2 := by rfl

@[simp, grind =]
theorem deltaKSq_apply (k₀ ω c : ℝ) : deltaKSq k₀ ω c = (ω / c) ^ 2 - k₀ ^ 2 := by rfl

/-- Two-sided uniform bounds on `deltaKSq k₀ ω (munkProfile z)` over `z ∈ Set.Icc 0 4000`. -/
theorem deltaKSq_munkProfile_bounds (k₀ ω : ℝ) {z : ℝ} (hz : z ∈ Set.Icc 0 4000) :
    (ω / 1555) ^ 2 - k₀ ^ 2 ≤ deltaKSq k₀ ω (munkProfile z) ∧
      deltaKSq k₀ ω (munkProfile z) ≤ (ω / 1500) ^ 2 - k₀ ^ 2 := by
  have hlo : 1500 ≤ munkProfile z := le_munkProfile z
  have hhi : munkProfile z ≤ 1555 := munkProfile_le_on_Icc z hz
  have hpos : 0 < munkProfile z := lt_of_lt_of_le (by norm_num) hlo
  have hinv_lo : (1555 : ℝ)⁻¹ ≤ (munkProfile z)⁻¹ :=
    (inv_le_inv₀ (by norm_num) hpos).mpr hhi
  have hinv_hi : (munkProfile z)⁻¹ ≤ (1500 : ℝ)⁻¹ :=
    (inv_le_inv₀ hpos (by norm_num)).mpr hlo
  have hsq_lo : (ω / 1555) ^ 2 ≤ (ω / munkProfile z) ^ 2 := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left
      (sq_le_sq' (by linarith [inv_pos.mpr hpos]) hinv_lo) (sq_nonneg ω)
  have hsq_hi : (ω / munkProfile z) ^ 2 ≤ (ω / 1500) ^ 2 := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left
      (sq_le_sq' (by linarith [inv_pos.mpr hpos]) hinv_hi) (sq_nonneg ω)
  rw [deltaKSq_apply]
  exact ⟨sub_le_sub_right hsq_lo _, sub_le_sub_right hsq_hi _⟩

/-- Uniform absolute bound on `deltaKSq k₀ ω (munkProfile z)` over `z ∈ Set.Icc 0 4000`. -/
theorem abs_deltaKSq_munkProfile_le (k₀ ω : ℝ) {z : ℝ} (hz : z ∈ Set.Icc 0 4000) :
    |deltaKSq k₀ ω (munkProfile z)| ≤ max |(ω / 1500) ^ 2 - k₀ ^ 2| |(ω / 1555) ^ 2 - k₀ ^ 2| := by
  have ⟨hlo, hhi⟩ := deltaKSq_munkProfile_bounds k₀ ω hz
  rw [abs_le]
  constructor
  · have h1 : -|(ω / 1555) ^ 2 - k₀ ^ 2| ≤ (ω / 1555) ^ 2 - k₀ ^ 2 := neg_abs_le _
    linarith [le_max_right |(ω / 1500) ^ 2 - k₀ ^ 2| |(ω / 1555) ^ 2 - k₀ ^ 2|]
  · have h2 : (ω / 1500) ^ 2 - k₀ ^ 2 ≤ |(ω / 1500) ^ 2 - k₀ ^ 2| := le_abs_self _
    linarith [le_max_left |(ω / 1500) ^ 2 - k₀ ^ 2| |(ω / 1555) ^ 2 - k₀ ^ 2|]

/-- Strict positivity of `deltaKSq k₀ ω (munkProfile z)` on `Set.Icc 0 4000` whenever
`0 < ω` and `|k₀| < ω / 1555`. -/
theorem deltaKSq_munkProfile_pos {k₀ ω : ℝ} (hω : 0 < ω) (hk₀ : |k₀| < ω / 1555)
    {z : ℝ} (hz : z ∈ Set.Icc 0 4000) :
    0 < deltaKSq k₀ ω (munkProfile z) := by
  have hlo := (deltaKSq_munkProfile_bounds k₀ ω hz).1
  have hsq : k₀ ^ 2 < (ω / 1555) ^ 2 := by
    have h0 : 0 ≤ ω / 1555 := by positivity
    simpa [abs_of_nonneg h0] using sq_lt_sq.mpr (by simpa [abs_of_nonneg h0] using hk₀)
  linarith

/-- With reference speed `1500` (`k₀ = wavenumber ω 1500`), the Munk wavenumber perturbation is
everywhere nonpositive. -/
theorem deltaKSq_munkProfile_nonpos_of_ref1500 (ω z : ℝ) :
    deltaKSq (wavenumber ω 1500) ω (munkProfile z) ≤ 0 := by
  have hlo : 1500 ≤ munkProfile z := le_munkProfile z
  have hinv : (munkProfile z)⁻¹ ≤ (1500 : ℝ)⁻¹ :=
    (inv_le_inv₀ (lt_of_lt_of_le (by norm_num) hlo) (by norm_num)).mpr hlo
  have hsq : (ω / munkProfile z) ^ 2 ≤ (ω / 1500) ^ 2 := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left
      (sq_le_sq' (by linarith [inv_pos.mpr (lt_of_lt_of_le (by norm_num) hlo)]) hinv) (sq_nonneg ω)
  rw [deltaKSq_apply, wavenumber_apply]
  linarith

/-! ### Synoptic Eddy Sound Speed Perturbation and Table Parameters -/

/-- Three-dimensional parameterized synoptic eddy sound speed perturbation. -/
noncomputable def eddyProfile (β rx ry rz x₀ y₀ z₀ cm x y z : ℝ) : ℝ :=
  -cm * Real.exp (-((x - x₀) ^ 2 / rx ^ 2)) * Real.exp (-((y - y₀) ^ 2 / ry ^ 2)) *
    ((z - z₀) / rz) * Real.exp (-(β * (z - z₀) ^ 2 / rz ^ 2))

/-- Unfolding equation for `eddyProfile`. -/
theorem eddyProfile_def (β rx ry rz x₀ y₀ z₀ cm x y : ℝ) :
    eddyProfile β rx ry rz x₀ y₀ z₀ cm x y =
      fun z ↦ -cm * Real.exp (-((x - x₀) ^ 2 / rx ^ 2)) *
        Real.exp (-((y - y₀) ^ 2 / ry ^ 2)) * ((z - z₀) / rz) *
        Real.exp (-(β * (z - z₀) ^ 2 / rz ^ 2)) := by
  rfl

@[simp, grind =]
theorem eddyProfile_apply (β rx ry rz x₀ y₀ z₀ cm x y z : ℝ) :
    eddyProfile β rx ry rz x₀ y₀ z₀ cm x y z =
      -cm * Real.exp (-((x - x₀) ^ 2 / rx ^ 2)) * Real.exp (-((y - y₀) ^ 2 / ry ^ 2)) *
        ((z - z₀) / rz) * Real.exp (-(β * (z - z₀) ^ 2 / rz ^ 2)) := by
  rfl

/-- Two-dimensional `(r, z)` slice of `eddyProfile` along `x = r`, `y = y₀`. -/
noncomputable def eddyProfile2D (β rx ry rz x₀ y₀ z₀ cm r z : ℝ) : ℝ :=
  eddyProfile β rx ry rz x₀ y₀ z₀ cm r y₀ z

/-- Unfolding equation for `eddyProfile2D`. -/
theorem eddyProfile2D_def (β rx ry rz x₀ y₀ z₀ cm r : ℝ) :
    eddyProfile2D β rx ry rz x₀ y₀ z₀ cm r =
      fun z ↦ eddyProfile β rx ry rz x₀ y₀ z₀ cm r y₀ z := by
  rfl

@[simp, grind =]
theorem eddyProfile2D_apply (β rx ry rz x₀ y₀ z₀ cm r z : ℝ) :
    eddyProfile2D β rx ry rz x₀ y₀ z₀ cm r z =
      eddyProfile β rx ry rz x₀ y₀ z₀ cm r y₀ z := by
  rfl

/-- The synoptic eddy perturbation vanishes at the eddy core depth `z = z₀`. -/
theorem eddyProfile_self_z (β rx ry rz x₀ y₀ z₀ cm x y : ℝ) :
    eddyProfile β rx ry rz x₀ y₀ z₀ cm x y z₀ = 0 := by
  simp

/-- Antisymmetry of the synoptic eddy perturbation in depth about `z = z₀`. -/
theorem eddyProfile_antisymm_z (β rx ry rz x₀ y₀ z₀ cm x y δ : ℝ) :
    eddyProfile β rx ry rz x₀ y₀ z₀ cm x y (z₀ - δ) =
      -eddyProfile β rx ry rz x₀ y₀ z₀ cm x y (z₀ + δ) := by
  simp only [eddyProfile_apply]
  have h1 : z₀ - δ - z₀ = -δ := by ring
  have h2 : z₀ + δ - z₀ = δ := by ring
  rw [h1, h2, neg_sq]
  ring

/-- Below the eddy core depth (`z₀ ≤ z`), the perturbation is nonpositive when `0 ≤ cm` and
`0 < rz`. -/
theorem eddyProfile_nonpos_of_ge {β rx ry rz x₀ y₀ z₀ cm x y z : ℝ} (hcm : 0 ≤ cm) (hrz : 0 < rz)
    (hz : z₀ ≤ z) :
    eddyProfile β rx ry rz x₀ y₀ z₀ cm x y z ≤ 0 := by
  rw [eddyProfile_apply]
  have hx : 0 ≤ Real.exp (-((x - x₀) ^ 2 / rx ^ 2)) := (Real.exp_pos _).le
  have hy : 0 ≤ Real.exp (-((y - y₀) ^ 2 / ry ^ 2)) := (Real.exp_pos _).le
  have hze : 0 ≤ Real.exp (-(β * (z - z₀) ^ 2 / rz ^ 2)) := (Real.exp_pos _).le
  have hzr : 0 ≤ (z - z₀) / rz := div_nonneg (sub_nonneg.mpr hz) hrz.le
  have hprod : 0 ≤ cm * Real.exp (-((x - x₀) ^ 2 / rx ^ 2)) *
      Real.exp (-((y - y₀) ^ 2 / ry ^ 2)) * ((z - z₀) / rz) *
      Real.exp (-(β * (z - z₀) ^ 2 / rz ^ 2)) := by positivity
  linarith

/-- Above the eddy core depth (`z ≤ z₀`), the perturbation is nonnegative when `0 ≤ cm` and
`0 < rz`. -/
theorem eddyProfile_nonneg_of_le {β rx ry rz x₀ y₀ z₀ cm x y z : ℝ} (hcm : 0 ≤ cm) (hrz : 0 < rz)
    (hz : z ≤ z₀) :
    0 ≤ eddyProfile β rx ry rz x₀ y₀ z₀ cm x y z := by
  rw [eddyProfile_apply]
  have hx : 0 ≤ Real.exp (-((x - x₀) ^ 2 / rx ^ 2)) := (Real.exp_pos _).le
  have hy : 0 ≤ Real.exp (-((y - y₀) ^ 2 / ry ^ 2)) := (Real.exp_pos _).le
  have hze : 0 ≤ Real.exp (-(β * (z - z₀) ^ 2 / rz ^ 2)) := (Real.exp_pos _).le
  have hzr : 0 ≤ (z₀ - z) / rz := div_nonneg (sub_nonneg.mpr hz) hrz.le
  have hrewrite :
      -cm * Real.exp (-((x - x₀) ^ 2 / rx ^ 2)) * Real.exp (-((y - y₀) ^ 2 / ry ^ 2)) *
        ((z - z₀) / rz) * Real.exp (-(β * (z - z₀) ^ 2 / rz ^ 2)) =
      cm * Real.exp (-((x - x₀) ^ 2 / rx ^ 2)) * Real.exp (-((y - y₀) ^ 2 / ry ^ 2)) *
        ((z₀ - z) / rz) * Real.exp (-(β * (z - z₀) ^ 2 / rz ^ 2)) := by
    ring
  rw [hrewrite]
  positivity

/-- Sharp global amplitude bound on the synoptic eddy perturbation:
`|eddyProfile β rx ry rz x₀ y₀ z₀ cm x y z| ≤ |cm| / \sqrt(2 * e * \beta)` for `0 < \beta` and
`rz ≠ 0`. -/
theorem abs_eddyProfile_le {β : ℝ} (hβ : 0 < β) (rx ry : ℝ) {rz : ℝ} (hrz : rz ≠ 0)
    (x₀ y₀ z₀ cm x y z : ℝ) :
    |eddyProfile β rx ry rz x₀ y₀ z₀ cm x y z| ≤ |cm| / Real.sqrt (2 * Real.exp 1 * β) := by
  let t : ℝ := (z - z₀) / rz
  have htsq : (z - z₀) ^ 2 / rz ^ 2 = t ^ 2 := by
    simp only [t]
    field_simp [hrz]
  have hexp_x : Real.exp (-((x - x₀) ^ 2 / rx ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hexp_y : Real.exp (-((y - y₀) ^ 2 / ry ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hlin : 2 * β * t ^ 2 ≤ Real.exp (2 * β * t ^ 2 - 1) := by
    linarith [Real.add_one_le_exp (2 * β * t ^ 2 - 1)]
  have hexp_sub : Real.exp (2 * β * t ^ 2 - 1) = Real.exp (2 * β * t ^ 2) / Real.exp 1 :=
    Real.exp_sub _ _
  have hprod_le : 2 * Real.exp 1 * β * (t * Real.exp (-(β * t ^ 2))) ^ 2 ≤ 1 := by
    have hmul : 2 * Real.exp 1 * β * t ^ 2 ≤ Real.exp (2 * β * t ^ 2) := by
      rw [hexp_sub] at hlin
      have he1 : 0 < Real.exp 1 := Real.exp_pos 1
      have h' : 2 * β * t ^ 2 * Real.exp 1 ≤ Real.exp (2 * β * t ^ 2) :=
        (le_div_iff₀ he1).mp hlin
      linarith
    have hexp_inv :
        Real.exp (2 * β * t ^ 2) * Real.exp (-(β * t ^ 2)) ^ 2 = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      have hzero : 2 * β * t ^ 2 + ↑(2 : ℕ) * -(β * t ^ 2) = 0 := by norm_num; ring
      rw [hzero, Real.exp_zero]
    calc
      2 * Real.exp 1 * β * (t * Real.exp (-(β * t ^ 2))) ^ 2
          = (2 * Real.exp 1 * β * t ^ 2) * Real.exp (-(β * t ^ 2)) ^ 2 := by ring
      _ ≤ Real.exp (2 * β * t ^ 2) * Real.exp (-(β * t ^ 2)) ^ 2 :=
          mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
      _ = 1 := hexp_inv
  have hden_pos : 0 < 2 * Real.exp 1 * β := by positivity
  have hsq_bound :
      (t * Real.exp (-(β * t ^ 2))) ^ 2 ≤ (1 / Real.sqrt (2 * Real.exp 1 * β)) ^ 2 := by
    rw [div_pow (1 : ℝ), one_pow, Real.sq_sqrt hden_pos.le]
    exact (le_div_iff₀' hden_pos).mpr hprod_le
  have ht_bound : |t * Real.exp (-(β * t ^ 2))| ≤ 1 / Real.sqrt (2 * Real.exp 1 * β) := by
    have hrhs_nonneg : 0 ≤ 1 / Real.sqrt (2 * Real.exp 1 * β) := by positivity
    simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg hrhs_nonneg] using
      Real.sqrt_le_sqrt hsq_bound
  have hrewrite :
      eddyProfile β rx ry rz x₀ y₀ z₀ cm x y z =
        (-cm * Real.exp (-((x - x₀) ^ 2 / rx ^ 2)) * Real.exp (-((y - y₀) ^ 2 / ry ^ 2))) *
          (t * Real.exp (-(β * t ^ 2))) := by
    rw [eddyProfile_apply]
    have hdiv : -(β * (z - z₀) ^ 2 / rz ^ 2) = -(β * t ^ 2) := by
      rw [mul_div_assoc, htsq]
    rw [hdiv]
    simp only [t]
    ring
  rw [hrewrite, abs_mul, abs_mul, abs_mul, abs_neg]
  have h1 : |cm| * |Real.exp (-((x - x₀) ^ 2 / rx ^ 2))| *
      |Real.exp (-((y - y₀) ^ 2 / ry ^ 2))| ≤ |cm| := by
    rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    calc
      |cm| * Real.exp (-((x - x₀) ^ 2 / rx ^ 2)) * Real.exp (-((y - y₀) ^ 2 / ry ^ 2))
          ≤ |cm| * 1 * 1 := by gcongr
      _ = |cm| := by ring
  calc
    |cm| * |Real.exp (-((x - x₀) ^ 2 / rx ^ 2))| * |Real.exp (-((y - y₀) ^ 2 / ry ^ 2))| *
        |t * Real.exp (-(β * t ^ 2))|
        ≤ |cm| * (1 / Real.sqrt (2 * Real.exp 1 * β)) := by
          gcongr
    _ = |cm| / Real.sqrt (2 * Real.exp 1 * β) := by ring

/-- Sharpness of `abs_eddyProfile_le`: the global amplitude bound
`|cm| / \sqrt(2 * e * \beta)` is attained at `(x₀, y₀, z₀ + rz / \sqrt(2 * \beta))`. -/
theorem abs_eddyProfile_attained {β : ℝ} (hβ : 0 < β) (rx ry : ℝ) {rz : ℝ} (hrz : rz ≠ 0)
    (x₀ y₀ z₀ cm : ℝ) :
    |eddyProfile β rx ry rz x₀ y₀ z₀ cm x₀ y₀ (z₀ + rz / Real.sqrt (2 * β))| =
      |cm| / Real.sqrt (2 * Real.exp 1 * β) := by
  have h2β_pos : 0 < 2 * β := by positivity
  have hsqrt2β_pos : 0 < Real.sqrt (2 * β) := Real.sqrt_pos.mpr h2β_pos
  have hdz : z₀ + rz / Real.sqrt (2 * β) - z₀ = rz / Real.sqrt (2 * β) := by ring
  have ht : (rz / Real.sqrt (2 * β)) / rz = (Real.sqrt (2 * β))⁻¹ := by
    field_simp [hrz, hsqrt2β_pos.ne']
  have hexp_arg : -(β * (rz / Real.sqrt (2 * β)) ^ 2 / rz ^ 2) = -(1 / 2 : ℝ) := by
    rw [div_pow, Real.sq_sqrt h2β_pos.le]
    field_simp [hrz, hβ.ne']
  have hexp_half : Real.exp (-(1 / 2 : ℝ)) = (Real.sqrt (Real.exp 1))⁻¹ := by
    rw [Real.exp_neg, inv_inj]
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]
  have hsqrt_prod :
      Real.sqrt (2 * Real.exp 1 * β) = Real.sqrt (2 * β) * Real.sqrt (Real.exp 1) := by
    rw [← Real.sqrt_mul h2β_pos.le]
    congr 1
    ring
  rw [eddyProfile_apply, sub_self, sub_self, hdz, ht, hexp_arg, hexp_half]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
    Real.exp_zero, mul_one]
  rw [abs_mul, abs_mul, abs_neg, abs_inv, abs_inv, abs_of_pos hsqrt2β_pos,
    abs_of_pos (Real.sqrt_pos.mpr (Real.exp_pos 1)), hsqrt_prod, div_eq_mul_inv, mul_inv, mul_assoc]

/-- Two-dimensional synoptic eddy perturbation with the benchmark synoptic eddy parameters
`\beta = 1.7125`, `r_x = 32000`, `r_y = 18000`, `r_z = 250`, `x_0 = 50000`, `y_0 = 0`,
`z_0 = 1100`, `c_m = 40`. -/
noncomputable def table1Eddy (r z : ℝ) : ℝ :=
  eddyProfile2D 1.7125 32000 18000 250 50000 0 1100 40 r z

/-- Curried unfolding equation for `table1Eddy`. -/
theorem table1Eddy_def (r : ℝ) :
    table1Eddy r = fun z ↦ eddyProfile2D 1.7125 32000 18000 250 50000 0 1100 40 r z := by
  rfl

@[simp, grind =]
theorem table1Eddy_apply (r z : ℝ) :
    table1Eddy r z = eddyProfile2D 1.7125 32000 18000 250 50000 0 1100 40 r z := by
  rfl

/-- Total sound speed profile `c(r, z) = c_{\mathrm{Munk}}(z) + c_{\mathrm{Eddy}}(r, z)` for
the synoptic eddy benchmark parameters. -/
noncomputable def table1TotalSpeed (r z : ℝ) : ℝ := munkProfile z + table1Eddy r z

/-- Curried unfolding equation for `table1TotalSpeed`. -/
theorem table1TotalSpeed_def (r : ℝ) :
    table1TotalSpeed r = fun z ↦ munkProfile z + table1Eddy r z := by rfl

@[simp, grind =]
theorem table1TotalSpeed_apply (r z : ℝ) :
    table1TotalSpeed r z = munkProfile z + table1Eddy r z := by rfl

/-- Strict global amplitude bound `|table1Eddy r z| < 15` for the benchmark eddy perturbation. -/
theorem abs_table1Eddy_lt_fifteen (r z : ℝ) : |table1Eddy r z| < 15 := by
  have hle : |table1Eddy r z| ≤ |(40 : ℝ)| / Real.sqrt (2 * Real.exp 1 * 1.7125) := by
    rw [table1Eddy_apply, eddyProfile2D_apply]
    exact abs_eddyProfile_le (by norm_num) 32000 18000 (by norm_num) 50000 0 1100 40 r 0 z
  have hgt3 : 3 < Real.sqrt (2 * Real.exp 1 * 1.7125) := by
    have he : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h9 : (3 : ℝ) ^ 2 < 2 * Real.exp 1 * 1.7125 := by linarith
    exact (Real.lt_sqrt (by norm_num)).mpr h9
  have hdiv : |(40 : ℝ)| / Real.sqrt (2 * Real.exp 1 * 1.7125) < 15 := by
    rw [abs_of_pos (by norm_num), div_lt_iff₀ (lt_trans (by norm_num) hgt3)]
    linarith
  exact lt_of_le_of_lt hle hdiv

/-- Global amplitude bound `|table1Eddy r z| ≤ 20` for the benchmark eddy perturbation. -/
theorem abs_table1Eddy_le_twenty (r z : ℝ) : |table1Eddy r z| ≤ 20 :=
  (abs_table1Eddy_lt_fifteen r z).le.trans (by norm_num)

/-- Global positivity lower bound `1480 < table1TotalSpeed r z` across all `(r, z) : ℝ × ℝ`. -/
theorem table1TotalSpeed_pos (r z : ℝ) : 1480 < table1TotalSpeed r z := by
  have hm := le_munkProfile z
  have he := (abs_lt.mp (abs_table1Eddy_lt_fifteen r z)).1
  rw [table1TotalSpeed_apply]
  linarith

end Papers.arxiv_2511_03343
