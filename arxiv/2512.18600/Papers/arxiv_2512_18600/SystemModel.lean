module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juha Park, Seokho Kim, Wonjae Shin, H.
   Vincent Poor, "Embracing Beam-Squint Effects for Wideband LEO Satellite Communications: A 3D
   Rainbow Beamforming Approach", arXiv:2512.18600 (v1), https://arxiv.org/abs/2512.18600.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2512_18600/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Moments.Variance

/-!
# Section II: LEO SATCOM System, UV-Plane, and JPTA Channel Model

This module formalizes Section II of Juha Park, Seokho Kim, Wonjae Shin, and H. Vincent Poor,
*Embracing Beam-Squint Effects for Wideband LEO Satellite Communications: A 3D Rainbow
Beamforming Approach* (`arXiv:2512.18600v1`), covering:

1. **OFDMA Subcarrier Frequencies**: Uniformly spaced subcarriers `subcarrierFreq fc df M m`
   centered at `fc` with spacing `df`, together with spacing differences, strict monotonicity,
   injectivity, positivity under sub-half-bandwidth center frequency, and midpoint symmetry.
2. **UV-Plane 3D Angular Representation**: Spherical off-nadir and azimuth projection
   `uvOfSpherical` onto the unit disk `InUVDisk`, norm-squared identity, surjectivity from
   `[0, π / 2] × (-π, π]`, and injectivity on `(0, π / 2) × (-π, π]`.
3. **URA Kronecker Array Response & Rician Fading Channel**: Axis steering vectors `axisSteering`,
   planar uniform rectangular array steering vectors `uraSteering` formed via the Kronecker
   product `Matrix.kronecker` of column vectors, `Fin (Nx * Ny)` flattening `uraSteeringVec`,
   channel vector `channelVec`, Rician fading predicate `IsRicianGain`, and exact second-moment
   identity `ricianGain_secondMoment_eq`.
4. **JPTA Beamformer & Uplink Sum Throughput**: Frequency-dependent joint phase-time array matrix
   `jptaMatrix` and vectorized beamformer `jptaBeamformer`, unit-modulus entrywise norms, array
   norm-squared identities, beamforming gain `beamGain` with Cauchy-Schwarz upper bound
   `beamGain_le` and equality characterization `beamGain_eq_max_iff`, single-slot sum throughput
   `slotSumThroughput`, and multi-slot time-averaged sum throughput `timeAvgSumThroughput`.

## Main declarations

- `Papers.arxiv_2512_18600.subcarrierFreq`: $m$-th OFDMA subcarrier frequency.
- `Papers.arxiv_2512_18600.uvOfSpherical`, `Papers.arxiv_2512_18600.InUVDisk`: UV-plane
  coordinates and unit disk constraint.
- `Papers.arxiv_2512_18600.axisSteering`, `Papers.arxiv_2512_18600.uraSteering`,
  `Papers.arxiv_2512_18600.uraSteeringVec`, `Papers.arxiv_2512_18600.channelVec`: URA
  Kronecker array response and uplink channel vector.
- `Papers.arxiv_2512_18600.IsRicianGain`,
  `Papers.arxiv_2512_18600.ricianGain_secondMoment_eq`: Rician channel gain law and second moment
  `\mathbb{E}[\|g\|^2] = \eta`.
- `Papers.arxiv_2512_18600.jptaMatrix`, `Papers.arxiv_2512_18600.jptaBeamformer`,
  `Papers.arxiv_2512_18600.jptaBeamformerVec`: JPTA phase-time beamforming matrix and vectorized
  beamformers.
- `Papers.arxiv_2512_18600.beamGain`, `Papers.arxiv_2512_18600.beamGain_le`,
  `Papers.arxiv_2512_18600.beamGain_eq_max_iff`: beamforming gain, upper bound
  `N_{\mathrm{rx}}^2`, and unit-modulus colinearity characterization.
- `Papers.arxiv_2512_18600.slotSumThroughput`,
  `Papers.arxiv_2512_18600.timeAvgSumThroughput`: uplink sum throughput per slot and averaged
  over $L$ slots.

## Source correspondence

- Subcarrier frequencies, UV-plane mapping, URA Kronecker steering vectors, Rician fading, JPTA
  beamformer, and uplink throughput correspond to Section II of
  `arXiv:2512.18600v1`.

## Formalization Notes

- None.
-/

@[expose] public section

namespace Papers.arxiv_2512_18600

open scoped ComplexConjugate InnerProductSpace Kronecker

/-! ### 1. OFDMA Subcarrier Frequencies -/

/-- The $m$-th OFDMA subcarrier frequency $f_m = f_{\mathrm{c}} + (m + 1 - (M + 1)/2)\Delta f$
for $0$-based index `m : Fin M`. -/
noncomputable def subcarrierFreq (fc df : ℝ) (M : ℕ) (m : Fin M) : ℝ :=
  fc + ((m : ℝ) + 1 - ((M : ℝ) + 1) / 2) * df

/-- Definitional unfolding of `subcarrierFreq`. -/
lemma subcarrierFreq_def (fc df : ℝ) (M : ℕ) (m : Fin M) :
    subcarrierFreq fc df M m = fc + ((m : ℝ) + 1 - ((M : ℝ) + 1) / 2) * df :=
  rfl

/-- Difference between two subcarrier frequencies equals the index difference times `df`. -/
theorem subcarrierFreq_sub_subcarrierFreq (fc df : ℝ) (M : ℕ) (m₁ m₂ : Fin M) :
    subcarrierFreq fc df M m₁ - subcarrierFreq fc df M m₂ = ((m₁ : ℝ) - (m₂ : ℝ)) * df := by
  rw [subcarrierFreq_def, subcarrierFreq_def]
  ring

/-- Subcarrier frequencies are strictly increasing in the subcarrier index when `0 < df`. -/
theorem subcarrierFreq_strictMono (fc : ℝ) {df : ℝ} (hdf : 0 < df) (M : ℕ) :
    StrictMono (subcarrierFreq fc df M) := by
  intro m₁ m₂ hm
  rw [← sub_pos, subcarrierFreq_sub_subcarrierFreq]
  exact mul_pos (sub_pos.mpr (Nat.cast_lt.mpr hm)) hdf

/-- Subcarrier frequencies are injective whenever `df ≠ 0`. -/
theorem subcarrierFreq_injective (fc : ℝ) {df : ℝ} (hdf : df ≠ 0) (M : ℕ) :
    Function.Injective (subcarrierFreq fc df M) := by
  intro m₁ m₂ hm
  have hsub : ((m₁ : ℝ) - (m₂ : ℝ)) * df = 0 := by
    rw [← subcarrierFreq_sub_subcarrierFreq fc df M m₁ m₂, hm, sub_self]
  have hcast : (m₁ : ℝ) = (m₂ : ℝ) := sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hdf)
  exact Fin.ext (Nat.cast_injective hcast)

/-- Every subcarrier frequency is positive when `0 ≤ df` and `((M : ℝ) - 1) * df / 2 < fc`. -/
theorem subcarrierFreq_pos {fc df : ℝ} {M : ℕ} (hdf : 0 ≤ df)
    (hfc : ((M : ℝ) - 1) * df / 2 < fc) (m : Fin M) :
    0 < subcarrierFreq fc df M m := by
  rw [subcarrierFreq_def]
  have hm : (0 : ℝ) ≤ (m : ℝ) * df := mul_nonneg (Nat.cast_nonneg _) hdf
  have hdecomp : fc + ((m : ℝ) + 1 - ((M : ℝ) + 1) / 2) * df =
      (fc - ((M : ℝ) - 1) * df / 2) + (m : ℝ) * df := by
    ring
  rw [hdecomp]
  linarith

/-- For an odd number `2 * k + 1` of subcarriers, the center subcarrier has frequency `fc`. -/
theorem subcarrierFreq_center_odd (fc df : ℝ) (k : ℕ) :
    subcarrierFreq fc df (2 * k + 1) ⟨k, by omega⟩ = fc := by
  rw [subcarrierFreq_def]
  push_cast
  ring

/-- Subcarrier frequencies are symmetric about the center frequency `fc`. -/
theorem subcarrierFreq_add_rev (fc df : ℝ) (M : ℕ) (m : Fin M) :
    subcarrierFreq fc df M m + subcarrierFreq fc df M m.rev = 2 * fc := by
  rw [subcarrierFreq_def, subcarrierFreq_def, Fin.val_rev, Nat.cast_sub m.isLt]
  push_cast
  ring

/-! ### 2. UV-Plane 3D Angular Representation -/

/-- UV-plane projection `(u, v) = (\sin \theta^{\mathrm{na}} \cos \theta^{\mathrm{az}},
\sin \theta^{\mathrm{na}} \sin \theta^{\mathrm{az}})` of spherical off-nadir angle `thetaNa` and
azimuth angle `thetaAz`. -/
noncomputable def uvOfSpherical (thetaNa thetaAz : ℝ) : ℝ × ℝ :=
  (Real.sin thetaNa * Real.cos thetaAz, Real.sin thetaNa * Real.sin thetaAz)

/-- Definitional unfolding of `uvOfSpherical`. -/
lemma uvOfSpherical_def (thetaNa thetaAz : ℝ) :
    uvOfSpherical thetaNa thetaAz =
      (Real.sin thetaNa * Real.cos thetaAz, Real.sin thetaNa * Real.sin thetaAz) :=
  rfl

@[simp, grind =]
lemma uvOfSpherical_fst (thetaNa thetaAz : ℝ) :
    (uvOfSpherical thetaNa thetaAz).1 = Real.sin thetaNa * Real.cos thetaAz :=
  rfl

@[simp, grind =]
lemma uvOfSpherical_snd (thetaNa thetaAz : ℝ) :
    (uvOfSpherical thetaNa thetaAz).2 = Real.sin thetaNa * Real.sin thetaAz :=
  rfl

/-- Unit disk predicate `u ^ 2 + v ^ 2 ≤ 1` characterizing valid UV-plane coordinates. -/
def InUVDisk (u v : ℝ) : Prop :=
  u ^ 2 + v ^ 2 ≤ 1

/-- Definitional unfolding of `InUVDisk`. -/
lemma inUVDisk_def (u v : ℝ) : InUVDisk u v = (u ^ 2 + v ^ 2 ≤ 1) :=
  rfl

@[simp, grind =]
lemma inUVDisk_iff (u v : ℝ) : InUVDisk u v ↔ u ^ 2 + v ^ 2 ≤ 1 :=
  Iff.rfl

/-- Euclidean norm squared of the UV-plane projection equals `\sin^2 \theta^{\mathrm{na}}`. -/
theorem uvOfSpherical_norm_sq (thetaNa thetaAz : ℝ) :
    (uvOfSpherical thetaNa thetaAz).1 ^ 2 + (uvOfSpherical thetaNa thetaAz).2 ^ 2 =
      Real.sin thetaNa ^ 2 := by
  rw [uvOfSpherical_fst, uvOfSpherical_snd]
  calc
    (Real.sin thetaNa * Real.cos thetaAz) ^ 2 + (Real.sin thetaNa * Real.sin thetaAz) ^ 2
      = Real.sin thetaNa ^ 2 * (Real.cos thetaAz ^ 2 + Real.sin thetaAz ^ 2) := by ring
    _ = Real.sin thetaNa ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
    _ = Real.sin thetaNa ^ 2 := mul_one _

/-- Every spherical pair `(thetaNa, thetaAz)` projects into the unit UV disk. -/
theorem uvOfSpherical_inUVDisk (thetaNa thetaAz : ℝ) :
    InUVDisk (uvOfSpherical thetaNa thetaAz).1 (uvOfSpherical thetaNa thetaAz).2 := by
  rw [inUVDisk_iff, uvOfSpherical_norm_sq]
  exact Real.sin_sq_le_one thetaNa

/-- Any `(u, v)` in the UV disk satisfies `|u| ≤ 1` and `|v| ≤ 1`. -/
theorem abs_le_one_of_inUVDisk {u v : ℝ} (h : InUVDisk u v) : |u| ≤ 1 ∧ |v| ≤ 1 := by
  rw [inUVDisk_iff] at h
  have hu : u ^ 2 ≤ 1 := by nlinarith [sq_nonneg v]
  have hv : v ^ 2 ≤ 1 := by nlinarith [sq_nonneg u]
  exact ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩

/-- Every `(u, v)` in the UV disk arises from spherical coordinates with
`\theta^{\mathrm{na}} \in [0, \pi / 2]` and `\theta^{\mathrm{az}} \in (-\pi, \pi]`. -/
theorem exists_spherical_of_inUVDisk {u v : ℝ} (h : InUVDisk u v) :
    ∃ thetaNa ∈ Set.Icc 0 (Real.pi / 2), ∃ thetaAz ∈ Set.Ioc (-Real.pi) Real.pi,
      uvOfSpherical thetaNa thetaAz = (u, v) := by
  rw [inUVDisk_iff] at h
  let z : ℂ := ⟨u, v⟩
  have hz_sq : ‖z‖ ^ 2 ≤ 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  have hz_nonneg : 0 ≤ ‖z‖ := norm_nonneg z
  have hz_le : ‖z‖ ≤ 1 := by nlinarith
  refine ⟨Real.arcsin ‖z‖, ⟨Real.arcsin_nonneg.mpr hz_nonneg, Real.arcsin_le_pi_div_two ‖z‖⟩,
    Complex.arg z, Complex.arg_mem_Ioc z, ?_⟩
  have hsin : Real.sin (Real.arcsin ‖z‖) = ‖z‖ := Real.sin_arcsin (by linarith) hz_le
  ext <;> simp [uvOfSpherical_def, hsin, z]

/-- The spherical-to-UV mapping is injective on `(0, \pi / 2] \times (-\pi, \pi]`. -/
theorem uvOfSpherical_injOn_Ioc :
    Set.InjOn (fun p : ℝ × ℝ ↦ uvOfSpherical p.1 p.2)
      (Set.Ioc 0 (Real.pi / 2) ×ˢ Set.Ioc (-Real.pi) Real.pi) := by
  rintro ⟨θ₁, φ₁⟩ ⟨hθ₁, hφ₁⟩ ⟨θ₂, φ₂⟩ ⟨hθ₂, hφ₂⟩ huv
  dsimp only at huv
  have hsin_sq : Real.sin θ₁ ^ 2 = Real.sin θ₂ ^ 2 := by
    rw [← uvOfSpherical_norm_sq θ₁ φ₁, ← uvOfSpherical_norm_sq θ₂ φ₂, huv]
  have hsin₁_pos : 0 < Real.sin θ₁ :=
    Real.sin_pos_of_pos_of_lt_pi hθ₁.1 (by linarith [hθ₁.2, Real.pi_pos])
  have hsin₂_pos : 0 < Real.sin θ₂ :=
    Real.sin_pos_of_pos_of_lt_pi hθ₂.1 (by linarith [hθ₂.2, Real.pi_pos])
  have hsin_eq : Real.sin θ₁ = Real.sin θ₂ := by
    nlinarith
  have hθ_eq : θ₁ = θ₂ := by
    have h1 : Real.arcsin (Real.sin θ₁) = θ₁ :=
      Real.arcsin_sin (by linarith [hθ₁.1, Real.pi_pos]) hθ₁.2
    have h2 : Real.arcsin (Real.sin θ₂) = θ₂ :=
      Real.arcsin_sin (by linarith [hθ₂.1, Real.pi_pos]) hθ₂.2
    rw [← h1, ← h2, hsin_eq]
  have hfst : Real.sin θ₁ * Real.cos φ₁ = Real.sin θ₂ * Real.cos φ₂ :=
    congrArg Prod.fst huv
  have hsnd : Real.sin θ₁ * Real.sin φ₁ = Real.sin θ₂ * Real.sin φ₂ :=
    congrArg Prod.snd huv
  have hcos_eq : Real.cos φ₁ = Real.cos φ₂ :=
    mul_left_cancel₀ hsin₁_pos.ne' (by rw [hfst, hθ_eq])
  have hsinφ_eq : Real.sin φ₁ = Real.sin φ₂ :=
    mul_left_cancel₀ hsin₁_pos.ne' (by rw [hsnd, hθ_eq])
  have hφ_eq : φ₁ = φ₂ := by
    have hz : (Complex.cos φ₁ + Complex.sin φ₁ * Complex.I : ℂ) =
        Complex.cos φ₂ + Complex.sin φ₂ * Complex.I := by
      simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos_eq, hsinφ_eq]
    have harg := congrArg Complex.arg hz
    rwa [Complex.arg_cos_add_sin_mul_I hφ₁, Complex.arg_cos_add_sin_mul_I hφ₂] at harg
  exact Prod.ext hθ_eq hφ_eq

/-- The spherical-to-UV mapping is injective on `(0, \pi / 2) \times (-\pi, \pi]`. -/
theorem uvOfSpherical_injOn :
    Set.InjOn (fun p : ℝ × ℝ ↦ uvOfSpherical p.1 p.2)
      (Set.Ioo 0 (Real.pi / 2) ×ˢ Set.Ioc (-Real.pi) Real.pi) :=
  uvOfSpherical_injOn_Ioc.mono (Set.prod_mono Set.Ioo_subset_Ioc_self Set.Subset.rfl)

/-! ### 3. URA Kronecker Array Response & Rician Fading Channel -/

/-- One-dimensional uniform linear array steering vector along an axis of length `N` at
subcarrier `m` and directional cosine `coord`. -/
noncomputable def axisSteering (N : ℕ) (fc df : ℝ) (M : ℕ) (m : Fin M) (coord : ℝ) :
    EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun n : Fin N ↦
    Complex.exp (-Complex.I * ((n : ℝ) * Real.pi * (subcarrierFreq fc df M m / fc) * coord))

/-- Definitional unfolding of `axisSteering`. -/
lemma axisSteering_def (N : ℕ) (fc df : ℝ) (M : ℕ) (m : Fin M) (coord : ℝ) :
    axisSteering N fc df M m coord = WithLp.toLp 2 fun n : Fin N ↦
      Complex.exp (-Complex.I * ((n : ℝ) * Real.pi * (subcarrierFreq fc df M m / fc) * coord)) :=
  rfl

@[simp, grind =]
lemma axisSteering_apply (N : ℕ) (fc df : ℝ) (M : ℕ) (m : Fin M) (coord : ℝ) (n : Fin N) :
    axisSteering N fc df M m coord n =
      Complex.exp (-Complex.I * ((n : ℝ) * Real.pi * (subcarrierFreq fc df M m / fc) * coord)) :=
  rfl

/-- Uniform rectangular array (URA) steering vector on `Fin Nx × Fin Ny`, defined via the
Kronecker product `⊗ₖ` of the $x$- and $y$-axis steering column vectors. -/
noncomputable def uraSteering (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ) (u v : ℝ) (m : Fin M) :
    EuclideanSpace ℂ (Fin Nx × Fin Ny) :=
  WithLp.toLp 2 fun ij : Fin Nx × Fin Ny ↦
    (Matrix.replicateCol (Fin 1) (axisSteering Nx fc df M m u) ⊗ₖ
      Matrix.replicateCol (Fin 1) (axisSteering Ny fc df M m v)) ij (0, 0)

/-- Definitional unfolding of `uraSteering`. -/
lemma uraSteering_def (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ) (u v : ℝ) (m : Fin M) :
    uraSteering Nx Ny fc df M u v m = WithLp.toLp 2 fun ij : Fin Nx × Fin Ny ↦
      (Matrix.replicateCol (Fin 1) (axisSteering Nx fc df M m u) ⊗ₖ
        Matrix.replicateCol (Fin 1) (axisSteering Ny fc df M m v)) ij (0, 0) :=
  rfl

/-- Column-matrix Kronecker factorization of the URA array response vector. -/
theorem uraSteering_eq_kronecker (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ) (u v : ℝ) (m : Fin M) :
    Matrix.replicateCol (Fin 1 × Fin 1) (uraSteering Nx Ny fc df M u v m) =
      Matrix.replicateCol (Fin 1) (axisSteering Nx fc df M m u) ⊗ₖ
        Matrix.replicateCol (Fin 1) (axisSteering Ny fc df M m v) := by
  ext ⟨ix, iy⟩ ⟨cx, cy⟩
  fin_cases cx
  fin_cases cy
  rfl

/-- Entrywise factorization of `uraSteering` as the product of $x$- and $y$-axis responses. -/
theorem uraSteering_apply_eq_mul (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ) (u v : ℝ) (m : Fin M)
    (ij : Fin Nx × Fin Ny) :
    uraSteering Nx Ny fc df M u v m ij =
      axisSteering Nx fc df M m u ij.1 * axisSteering Ny fc df M m v ij.2 :=
  rfl

@[simp, grind =]
lemma uraSteering_apply (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ) (u v : ℝ) (m : Fin M)
    (ij : Fin Nx × Fin Ny) :
    uraSteering Nx Ny fc df M u v m ij =
      Complex.exp (-Complex.I *
        (Real.pi * (subcarrierFreq fc df M m / fc) * ((ij.1 : ℝ) * u + (ij.2 : ℝ) * v))) := by
  rw [uraSteering_apply_eq_mul, axisSteering_apply, axisSteering_apply, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Flattened `Fin (Nx * Ny)` representation of the URA steering vector via the canonical linear
isometric equivalence `LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ finProdFinEquiv`. -/
noncomputable def uraSteeringVec (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ) (u v : ℝ) (m : Fin M) :
    EuclideanSpace ℂ (Fin (Nx * Ny)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ finProdFinEquiv (uraSteering Nx Ny fc df M u v m)

/-- Definitional unfolding of `uraSteeringVec`. -/
lemma uraSteeringVec_def (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ) (u v : ℝ) (m : Fin M) :
    uraSteeringVec Nx Ny fc df M u v m =
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ finProdFinEquiv
        (uraSteering Nx Ny fc df M u v m) :=
  rfl

@[simp, grind =]
lemma uraSteeringVec_apply (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ) (u v : ℝ) (m : Fin M)
    (k : Fin (Nx * Ny)) :
    uraSteeringVec Nx Ny fc df M u v m k =
      Complex.exp (-Complex.I * (Real.pi * (subcarrierFreq fc df M m / fc) *
        (((finProdFinEquiv.symm k).1 : ℝ) * u + ((finProdFinEquiv.symm k).2 : ℝ) * v))) := by
  rw [uraSteeringVec_def, LinearIsometryEquiv.piLpCongrLeft_apply]
  exact uraSteering_apply Nx Ny fc df M u v m (finProdFinEquiv.symm k)

/-- Evaluating `uraSteeringVec` at `finProdFinEquiv ij` recovers `uraSteering` at `ij`. -/
theorem uraSteeringVec_finProdFinEquiv (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ) (u v : ℝ) (m : Fin M)
    (ij : Fin Nx × Fin Ny) :
    uraSteeringVec Nx Ny fc df M u v m (finProdFinEquiv ij) =
      uraSteering Nx Ny fc df M u v m ij := by
  rw [uraSteeringVec_def, LinearIsometryEquiv.piLpCongrLeft_apply]
  exact congrArg (uraSteering Nx Ny fc df M u v m) (finProdFinEquiv.symm_apply_apply ij)

/-- Uplink channel vector `\mathbf{h}_k^{(m)} = g_k^{(m)} \mathbf{a}^{(m)}(u_k, v_k)` between a
single-antenna user at UV coordinates `(u, v)` and the satellite URA at subcarrier `m`. -/
noncomputable def channelVec (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ) (g : ℂ) (u v : ℝ) (m : Fin M) :
    EuclideanSpace ℂ (Fin Nx × Fin Ny) :=
  g • uraSteering Nx Ny fc df M u v m

/-- Definitional unfolding of `channelVec`. -/
lemma channelVec_def (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ) (g : ℂ) (u v : ℝ) (m : Fin M) :
    channelVec Nx Ny fc df M g u v m = g • uraSteering Nx Ny fc df M u v m :=
  rfl

/-- Entrywise scaling characterization of `channelVec`. -/
theorem channelVec_apply_eq_mul (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ) (g : ℂ) (u v : ℝ) (m : Fin M)
    (ij : Fin Nx × Fin Ny) :
    channelVec Nx Ny fc df M g u v m ij = g * uraSteering Nx Ny fc df M u v m ij :=
  rfl

@[simp, grind =]
lemma channelVec_apply (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ) (g : ℂ) (u v : ℝ) (m : Fin M)
    (ij : Fin Nx × Fin Ny) :
    channelVec Nx Ny fc df M g u v m ij = g * Complex.exp (-Complex.I *
      (Real.pi * (subcarrierFreq fc df M m / fc) * ((ij.1 : ℝ) * u + (ij.2 : ℝ) * v))) := by
  rw [channelVec_apply_eq_mul, uraSteering_apply]

/-- A complex random variable `g : Ω → ℂ` follows a Rician fading distribution with Rician factor
`κ` and average channel power `η` under `μ` when its real and imaginary parts are independent and
identically distributed with law
`\mathcal{N}(\sqrt{\kappa \eta / (2(\kappa + 1))}, \eta / (2(\kappa + 1)))`. -/
def IsRicianGain {Ω : Type*} [MeasurableSpace Ω]
    (g : Ω → ℂ) (κ η : ℝ) (μ : MeasureTheory.Measure Ω) : Prop :=
  ProbabilityTheory.HasLaw (fun ω ↦ (g ω).re)
      (ProbabilityTheory.gaussianReal (√(κ * η / (2 * (κ + 1))))
        ((η / (2 * (κ + 1))).toNNReal)) μ ∧
    ProbabilityTheory.HasLaw (fun ω ↦ (g ω).im)
      (ProbabilityTheory.gaussianReal (√(κ * η / (2 * (κ + 1))))
        ((η / (2 * (κ + 1))).toNNReal)) μ ∧
    ProbabilityTheory.IndepFun (fun ω ↦ (g ω).re) (fun ω ↦ (g ω).im) μ

/-- Definitional unfolding of `IsRicianGain`. -/
lemma isRicianGain_def {Ω : Type*} [MeasurableSpace Ω]
    (g : Ω → ℂ) (κ η : ℝ) (μ : MeasureTheory.Measure Ω) :
    IsRicianGain g κ η μ =
      (ProbabilityTheory.HasLaw (fun ω ↦ (g ω).re)
          (ProbabilityTheory.gaussianReal (√(κ * η / (2 * (κ + 1))))
            ((η / (2 * (κ + 1))).toNNReal)) μ ∧
        ProbabilityTheory.HasLaw (fun ω ↦ (g ω).im)
          (ProbabilityTheory.gaussianReal (√(κ * η / (2 * (κ + 1))))
            ((η / (2 * (κ + 1))).toNNReal)) μ ∧
        ProbabilityTheory.IndepFun (fun ω ↦ (g ω).re) (fun ω ↦ (g ω).im) μ) :=
  rfl

@[simp, grind =]
theorem isRicianGain_iff {Ω : Type*} [MeasurableSpace Ω]
    (g : Ω → ℂ) (κ η : ℝ) (μ : MeasureTheory.Measure Ω) :
    IsRicianGain g κ η μ ↔
      ProbabilityTheory.HasLaw (fun ω ↦ (g ω).re)
        (ProbabilityTheory.gaussianReal (√(κ * η / (2 * (κ + 1))))
          ((η / (2 * (κ + 1))).toNNReal)) μ ∧
      ProbabilityTheory.HasLaw (fun ω ↦ (g ω).im)
        (ProbabilityTheory.gaussianReal (√(κ * η / (2 * (κ + 1))))
          ((η / (2 * (κ + 1))).toNNReal)) μ ∧
      ProbabilityTheory.IndepFun (fun ω ↦ (g ω).re) (fun ω ↦ (g ω).im) μ :=
  Iff.rfl

/-- Law of the real part of a Rician channel gain. -/
lemma IsRicianGain.hasLaw_re {Ω : Type*} [MeasurableSpace Ω]
    {g : Ω → ℂ} {κ η : ℝ} {μ : MeasureTheory.Measure Ω} (hg : IsRicianGain g κ η μ) :
    ProbabilityTheory.HasLaw (fun ω ↦ (g ω).re)
      (ProbabilityTheory.gaussianReal (√(κ * η / (2 * (κ + 1))))
        ((η / (2 * (κ + 1))).toNNReal)) μ :=
  hg.1

/-- Law of the imaginary part of a Rician channel gain. -/
lemma IsRicianGain.hasLaw_im {Ω : Type*} [MeasurableSpace Ω]
    {g : Ω → ℂ} {κ η : ℝ} {μ : MeasureTheory.Measure Ω} (hg : IsRicianGain g κ η μ) :
    ProbabilityTheory.HasLaw (fun ω ↦ (g ω).im)
      (ProbabilityTheory.gaussianReal (√(κ * η / (2 * (κ + 1))))
        ((η / (2 * (κ + 1))).toNNReal)) μ :=
  hg.2.1

/-- Independence of the real and imaginary parts of a Rician channel gain. -/
lemma IsRicianGain.indepFun {Ω : Type*} [MeasurableSpace Ω]
    {g : Ω → ℂ} {κ η : ℝ} {μ : MeasureTheory.Measure Ω} (hg : IsRicianGain g κ η μ) :
    ProbabilityTheory.IndepFun (fun ω ↦ (g ω).re) (fun ω ↦ (g ω).im) μ :=
  hg.2.2

/-- Canonical realization of `IsRicianGain` on `ℝ × ℝ` equipped with the product of two
real Gaussian measures. -/
theorem isRicianGain_prod (κ η : ℝ) :
    IsRicianGain (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) κ η
      ((ProbabilityTheory.gaussianReal (√(κ * η / (2 * (κ + 1))))
        ((η / (2 * (κ + 1))).toNNReal)).prod
      (ProbabilityTheory.gaussianReal (√(κ * η / (2 * (κ + 1))))
        ((η / (2 * (κ + 1))).toNNReal))) := by
  set ν := ProbabilityTheory.gaussianReal (√(κ * η / (2 * (κ + 1))))
    ((η / (2 * (κ + 1))).toNNReal)
  have hfst : ProbabilityTheory.HasLaw Prod.fst ν (ν.prod ν) :=
    { aemeasurable := measurable_fst.aemeasurable
      map_eq := by simp [MeasureTheory.Measure.map_fst_prod] }
  have hsnd : ProbabilityTheory.HasLaw Prod.snd ν (ν.prod ν) :=
    { aemeasurable := measurable_snd.aemeasurable
      map_eq := by simp [MeasureTheory.Measure.map_snd_prod] }
  refine ⟨hfst, hsnd, ?_⟩
  rw [ProbabilityTheory.indepFun_iff_hasLaw_prodMk_prod hfst hsnd]
  exact ProbabilityTheory.HasLaw.id

private lemma gaussianReal_secondMoment {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {m : ℝ} {v : NNReal} {μ : MeasureTheory.Measure Ω}
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal m v) μ) :
    MeasureTheory.Integrable (fun ω ↦ X ω ^ 2) μ ∧ ∫ ω, X ω ^ 2 ∂μ = (v : ℝ) + m ^ 2 := by
  have hprob : MeasureTheory.IsProbabilityMeasure μ := hX.isProbabilityMeasure
  have hLp : MeasureTheory.MemLp X 2 μ :=
    hX.memLp (ProbabilityTheory.memLp_id_gaussianReal 2)
  have hint : MeasureTheory.Integrable (fun ω ↦ X ω ^ 2) μ := hLp.integrable_sq
  have hvar : ProbabilityTheory.variance X μ = (∫ ω, X ω ^ 2 ∂μ) - (∫ ω, X ω ∂μ) ^ 2 :=
    ProbabilityTheory.variance_eq_sub hLp
  rw [hX.variance_eq, ProbabilityTheory.variance_id_gaussianReal, hX.integral_eq,
    ProbabilityTheory.integral_id_gaussianReal] at hvar
  exact ⟨hint, by linarith⟩

/-- For any Rician channel gain `g` with `0 ≤ κ` and `0 ≤ η`, the second moment
`\mathbb{E}[\|g\|^2]` equals `η`. -/
theorem ricianGain_secondMoment_eq {Ω : Type*} [MeasurableSpace Ω]
    {g : Ω → ℂ} {κ η : ℝ} {μ : MeasureTheory.Measure Ω}
    (hg : IsRicianGain g κ η μ) (hκ : 0 ≤ κ) (hη : 0 ≤ η) :
    ∫ ω, ‖g ω‖ ^ 2 ∂μ = η := by
  obtain ⟨hint_re, hmom_re⟩ := gaussianReal_secondMoment hg.hasLaw_re
  obtain ⟨hint_im, hmom_im⟩ := gaussianReal_secondMoment hg.hasLaw_im
  have hnorm : (fun ω ↦ ‖g ω‖ ^ 2) = fun ω ↦ (g ω).re ^ 2 + (g ω).im ^ 2 := by
    ext ω
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hnorm, MeasureTheory.integral_add hint_re hint_im, hmom_re, hmom_im]
  have hden : (0 : ℝ) < 2 * (κ + 1) := by linarith
  have hv_nonneg : 0 ≤ η / (2 * (κ + 1)) := div_nonneg hη hden.le
  have hm_nonneg : 0 ≤ κ * η / (2 * (κ + 1)) := div_nonneg (mul_nonneg hκ hη) hden.le
  rw [Real.coe_toNNReal _ hv_nonneg, Real.sq_sqrt hm_nonneg]
  field_simp
  ring

/-! ### 4. JPTA Beamformer, Beamforming Gain, and Uplink Throughput -/

/-- Joint phase-time array (JPTA) beamforming matrix
`\mathbf{W}^{(m)}(\mathbf{T}, \boldsymbol{\Phi})` at subcarrier `m`, with `(ix, iy)` entry
`\exp(j(\phi_{ix, iy} - 2\pi f_m \tau_{ix, iy}))`. -/
noncomputable def jptaMatrix (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (m : Fin M) : Matrix (Fin Nx) (Fin Ny) ℂ :=
  Matrix.of fun ix iy ↦
    Complex.exp (Complex.I * (Phi ix iy - 2 * Real.pi * subcarrierFreq fc df M m * T ix iy))

/-- Definitional unfolding of `jptaMatrix`. -/
lemma jptaMatrix_def (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (m : Fin M) :
    jptaMatrix Nx Ny fc df M T Phi m = Matrix.of fun ix iy ↦
      Complex.exp (Complex.I * (Phi ix iy - 2 * Real.pi * subcarrierFreq fc df M m * T ix iy)) :=
  rfl

@[simp, grind =]
lemma jptaMatrix_apply (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (m : Fin M) (ix : Fin Nx) (iy : Fin Ny) :
    jptaMatrix Nx Ny fc df M T Phi m ix iy =
      Complex.exp (Complex.I * (Phi ix iy - 2 * Real.pi * subcarrierFreq fc df M m * T ix iy)) :=
  rfl

/-- Vectorized JPTA beamformer `\mathbf{w}^{(m)}(\mathbf{T}, \boldsymbol{\Phi}) =
\mathrm{vec}(\mathbf{W}^{(m)}(\mathbf{T}, \boldsymbol{\Phi})^{\sf T})` in
`EuclideanSpace ℂ (Fin Nx × Fin Ny)`. -/
noncomputable def jptaBeamformer (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (m : Fin M) :
    EuclideanSpace ℂ (Fin Nx × Fin Ny) :=
  WithLp.toLp 2 (Matrix.vec (Matrix.transpose (jptaMatrix Nx Ny fc df M T Phi m)))

/-- Definitional unfolding of `jptaBeamformer`. -/
lemma jptaBeamformer_def (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (m : Fin M) :
    jptaBeamformer Nx Ny fc df M T Phi m =
      WithLp.toLp 2 (Matrix.vec (Matrix.transpose (jptaMatrix Nx Ny fc df M T Phi m))) :=
  rfl

@[simp, grind =]
lemma jptaBeamformer_apply (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (m : Fin M) (ij : Fin Nx × Fin Ny) :
    jptaBeamformer Nx Ny fc df M T Phi m ij =
      Complex.exp
        (Complex.I * (Phi ij.1 ij.2 - 2 * Real.pi * subcarrierFreq fc df M m * T ij.1 ij.2)) := by
  rw [jptaBeamformer_def, PiLp.toLp_apply, Matrix.vec_transpose, Function.comp_apply,
    Matrix.vec]
  dsimp only
  rw [jptaMatrix_apply, Prod.fst_swap, Prod.snd_swap]

/-- Flattened `Fin (Nx * Ny)` representation of the vectorized JPTA beamformer. -/
noncomputable def jptaBeamformerVec (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (m : Fin M) :
    EuclideanSpace ℂ (Fin (Nx * Ny)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ finProdFinEquiv
    (jptaBeamformer Nx Ny fc df M T Phi m)

/-- Definitional unfolding of `jptaBeamformerVec`. -/
lemma jptaBeamformerVec_def (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (m : Fin M) :
    jptaBeamformerVec Nx Ny fc df M T Phi m =
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ finProdFinEquiv
        (jptaBeamformer Nx Ny fc df M T Phi m) :=
  rfl

@[simp, grind =]
lemma jptaBeamformerVec_apply (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (m : Fin M) (k : Fin (Nx * Ny)) :
    jptaBeamformerVec Nx Ny fc df M T Phi m k =
      Complex.exp (Complex.I * (Phi (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 -
        2 * Real.pi * subcarrierFreq fc df M m *
          T (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)) := by
  rw [jptaBeamformerVec_def, LinearIsometryEquiv.piLpCongrLeft_apply]
  exact jptaBeamformer_apply Nx Ny fc df M T Phi m (finProdFinEquiv.symm k)

/-- Every entry of `uraSteering` has unit modulus. -/
theorem norm_uraSteering_apply (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ) (u v : ℝ) (m : Fin M)
    (ij : Fin Nx × Fin Ny) :
    ‖uraSteering Nx Ny fc df M u v m ij‖ = 1 := by
  rw [uraSteering_apply, Complex.norm_exp]
  simp

/-- Every entry of `jptaBeamformer` has unit modulus. -/
theorem norm_jptaBeamformer_apply (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (m : Fin M) (ij : Fin Nx × Fin Ny) :
    ‖jptaBeamformer Nx Ny fc df M T Phi m ij‖ = 1 := by
  rw [jptaBeamformer_apply, Complex.norm_exp]
  simp

/-- The squared Euclidean norm of `uraSteering` equals `Nx * Ny`. -/
theorem norm_sq_uraSteering (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ) (u v : ℝ) (m : Fin M) :
    ‖uraSteering Nx Ny fc df M u v m‖ ^ 2 = ((Nx * Ny : ℕ) : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [norm_uraSteering_apply, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- The squared Euclidean norm of `jptaBeamformer` equals `Nx * Ny`. -/
theorem norm_sq_jptaBeamformer (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (m : Fin M) :
    ‖jptaBeamformer Nx Ny fc df M T Phi m‖ ^ 2 = ((Nx * Ny : ℕ) : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [norm_jptaBeamformer_apply, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Array beamforming gain `|\langle \mathbf{w}^{(m)}(\mathbf{T}, \boldsymbol{\Phi}),
\mathbf{a}^{(m)}(u, v) \rangle|^2` at subcarrier `m` toward UV direction `(u, v)`. -/
noncomputable def beamGain (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (u v : ℝ) (m : Fin M) : ℝ :=
  ‖(⟪jptaBeamformer Nx Ny fc df M T Phi m, uraSteering Nx Ny fc df M u v m⟫_ℂ)‖ ^ 2

/-- Definitional unfolding of `beamGain`. -/
lemma beamGain_def (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (u v : ℝ) (m : Fin M) :
    beamGain Nx Ny fc df M T Phi u v m =
      ‖(⟪jptaBeamformer Nx Ny fc df M T Phi m, uraSteering Nx Ny fc df M u v m⟫_ℂ)‖ ^ 2 :=
  rfl

/-- Beamforming gain is invariant under flattening from `Fin Nx × Fin Ny` to `Fin (Nx * Ny)`. -/
theorem beamGain_eq_vec (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (u v : ℝ) (m : Fin M) :
    beamGain Nx Ny fc df M T Phi u v m =
      ‖(⟪jptaBeamformerVec Nx Ny fc df M T Phi m,
        uraSteeringVec Nx Ny fc df M u v m⟫_ℂ)‖ ^ 2 := by
  rw [beamGain_def, jptaBeamformerVec_def, uraSteeringVec_def, LinearIsometryEquiv.inner_map_map]

/-- Beamforming gain is always nonnegative. -/
theorem beamGain_nonneg (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (u v : ℝ) (m : Fin M) :
    0 ≤ beamGain Nx Ny fc df M T Phi u v m := by
  rw [beamGain_def]
  exact sq_nonneg _

/-- Cauchy-Schwarz upper bound: `beamGain` is at most `(Nx * Ny) ^ 2`. -/
theorem beamGain_le (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (u v : ℝ) (m : Fin M) :
    beamGain Nx Ny fc df M T Phi u v m ≤ ((Nx * Ny : ℕ) : ℝ) ^ 2 := by
  rw [beamGain_def]
  set w := jptaBeamformer Nx Ny fc df M T Phi m
  set a := uraSteering Nx Ny fc df M u v m
  have hcs : ‖(⟪w, a⟫_ℂ)‖ ≤ ‖w‖ * ‖a‖ := norm_inner_le_norm w a
  have hsq : ‖(⟪w, a⟫_ℂ)‖ ^ 2 ≤ (‖w‖ * ‖a‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (⟪w, a⟫_ℂ), mul_nonneg (norm_nonneg w) (norm_nonneg a)]) hcs
  calc
    ‖(⟪w, a⟫_ℂ)‖ ^ 2 ≤ (‖w‖ * ‖a‖) ^ 2 := hsq
    _ = ‖w‖ ^ 2 * ‖a‖ ^ 2 := mul_pow ‖w‖ ‖a‖ 2
    _ = ((Nx * Ny : ℕ) : ℝ) * ((Nx * Ny : ℕ) : ℝ) := by
      rw [norm_sq_jptaBeamformer, norm_sq_uraSteering]
    _ = ((Nx * Ny : ℕ) : ℝ) ^ 2 := (sq _).symm

/-- For a nonempty URA (`0 < Nx` and `0 < Ny`), `beamGain` achieves its maximum `(Nx * Ny) ^ 2` if
and only if `jptaBeamformer` equals a unit-modulus scalar multiple of `uraSteering`. -/
theorem beamGain_eq_max_iff {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    (fc df : ℝ) (M : ℕ) (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (u v : ℝ) (m : Fin M) :
    beamGain Nx Ny fc df M T Phi u v m = ((Nx * Ny : ℕ) : ℝ) ^ 2 ↔
      ∃ α : ℂ, ‖α‖ = 1 ∧
        jptaBeamformer Nx Ny fc df M T Phi m = α • uraSteering Nx Ny fc df M u v m := by
  rw [beamGain_def]
  set w := jptaBeamformer Nx Ny fc df M T Phi m
  set a := uraSteering Nx Ny fc df M u v m
  have hN_pos : (0 : ℝ) < ((Nx * Ny : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hNx hNy)
  have hw_sq : ‖w‖ ^ 2 = ((Nx * Ny : ℕ) : ℝ) := norm_sq_jptaBeamformer Nx Ny fc df M T Phi m
  have ha_sq : ‖a‖ ^ 2 = ((Nx * Ny : ℕ) : ℝ) := norm_sq_uraSteering Nx Ny fc df M u v m
  have hw₀ : w ≠ 0 := by
    rw [← norm_ne_zero_iff]
    intro h0
    rw [h0, zero_pow two_ne_zero] at hw_sq
    linarith
  have ha₀ : a ≠ 0 := by
    rw [← norm_ne_zero_iff]
    intro h0
    rw [h0, zero_pow two_ne_zero] at ha_sq
    linarith
  have hnorm_eq : ‖w‖ = ‖a‖ := by
    nlinarith [norm_nonneg w, norm_nonneg a]
  have hprod : (‖w‖ * ‖a‖) ^ 2 = ((Nx * Ny : ℕ) : ℝ) ^ 2 := by
    rw [mul_pow, hw_sq, ha_sq, sq]
  rw [← hprod, sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    norm_inner_eq_norm_iff hw₀ ha₀]
  constructor
  · rintro ⟨r, hr₀, ha_eq⟩
    have hw_eq : w = r⁻¹ • a := ((inv_smul_eq_iff₀ hr₀).mpr ha_eq).symm
    refine ⟨r⁻¹, ?_, hw_eq⟩
    have hnorm_w : ‖w‖ = ‖r⁻¹‖ * ‖a‖ := by
      rw [hw_eq, norm_smul]
    rw [hnorm_eq] at hnorm_w
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr ha₀) (by linarith)
  · rintro ⟨α, hα, hw_eq⟩
    have hα₀ : α ≠ 0 := norm_ne_zero_iff.mp (by rw [hα]; exact one_ne_zero)
    exact ⟨α⁻¹, inv_ne_zero hα₀, ((inv_smul_eq_iff₀ hα₀).mpr hw_eq).symm⟩

/-- Single-slot uplink OFDMA sum throughput at time slot `(T, Phi)` with subcarrier allocation `b`,
power allocation `p`, channel gains `g`, UV directions `(u, v)`, and noise variance `sigmaSq`. -/
noncomputable def slotSumThroughput (Nx Ny : ℕ) (fc df : ℝ) (M K : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ)
    (g : Fin K → Fin M → ℂ) (u v : Fin K → ℝ)
    (b p : Fin K → Fin M → ℝ) (sigmaSq : ℝ) : ℝ :=
  ∑ m : Fin M, ∑ k : Fin K,
    b k m * df * Real.logb 2
      (1 + p k m *
        ‖(⟪jptaBeamformer Nx Ny fc df M T Phi m,
          channelVec Nx Ny fc df M (g k m) (u k) (v k) m⟫_ℂ)‖ ^ 2 /
        (((Nx * Ny : ℕ) : ℝ) * sigmaSq))

/-- Definitional unfolding of `slotSumThroughput`. -/
lemma slotSumThroughput_def (Nx Ny : ℕ) (fc df : ℝ) (M K : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ)
    (g : Fin K → Fin M → ℂ) (u v : Fin K → ℝ)
    (b p : Fin K → Fin M → ℝ) (sigmaSq : ℝ) :
    slotSumThroughput Nx Ny fc df M K T Phi g u v b p sigmaSq =
      ∑ m : Fin M, ∑ k : Fin K,
        b k m * df * Real.logb 2
          (1 + p k m *
            ‖(⟪jptaBeamformer Nx Ny fc df M T Phi m,
              channelVec Nx Ny fc df M (g k m) (u k) (v k) m⟫_ℂ)‖ ^ 2 /
            (((Nx * Ny : ℕ) : ℝ) * sigmaSq)) :=
  rfl

/-- Time-averaged uplink sum throughput across `L` time slots. -/
noncomputable def timeAvgSumThroughput (L Nx Ny : ℕ) (fc df : ℝ) (M K : ℕ)
    (T Phi : Fin L → Matrix (Fin Nx) (Fin Ny) ℝ)
    (g : Fin K → Fin M → ℂ) (u v : Fin K → ℝ)
    (b p : Fin L → Fin K → Fin M → ℝ) (sigmaSq : ℝ) : ℝ :=
  (1 / (L : ℝ)) * ∑ l : Fin L,
    slotSumThroughput Nx Ny fc df M K (T l) (Phi l) g u v (b l) (p l) sigmaSq

/-- Definitional unfolding of `timeAvgSumThroughput`. -/
lemma timeAvgSumThroughput_def (L Nx Ny : ℕ) (fc df : ℝ) (M K : ℕ)
    (T Phi : Fin L → Matrix (Fin Nx) (Fin Ny) ℝ)
    (g : Fin K → Fin M → ℂ) (u v : Fin K → ℝ)
    (b p : Fin L → Fin K → Fin M → ℝ) (sigmaSq : ℝ) :
    timeAvgSumThroughput L Nx Ny fc df M K T Phi g u v b p sigmaSq =
      (1 / (L : ℝ)) * ∑ l : Fin L,
        slotSumThroughput Nx Ny fc df M K (T l) (Phi l) g u v (b l) (p l) sigmaSq :=
  rfl

/-- Expressing `slotSumThroughput` in terms of channel power `‖g k m‖ ^ 2` and `beamGain`. -/
theorem slotSumThroughput_eq_beamGain (Nx Ny : ℕ) (fc df : ℝ) (M K : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ)
    (g : Fin K → Fin M → ℂ) (u v : Fin K → ℝ)
    (b p : Fin K → Fin M → ℝ) (sigmaSq : ℝ) :
    slotSumThroughput Nx Ny fc df M K T Phi g u v b p sigmaSq =
      ∑ m : Fin M, ∑ k : Fin K,
        b k m * df * Real.logb 2
          (1 + p k m * (‖g k m‖ ^ 2 * beamGain Nx Ny fc df M T Phi (u k) (v k) m) /
            (((Nx * Ny : ℕ) : ℝ) * sigmaSq)) := by
  rw [slotSumThroughput_def]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [channelVec_def, inner_smul_right, norm_mul, mul_pow, beamGain_def]

/-- Under exclusive subcarrier allocation where subcarrier `m` is assigned solely to user `k₀ m`,
`slotSumThroughput` collapses to a single sum over subcarriers `m : Fin M`. -/
theorem slotSumThroughput_exclusive (Nx Ny : ℕ) (fc df : ℝ) (M K : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ)
    (g : Fin K → Fin M → ℂ) (u v : Fin K → ℝ)
    (b p : Fin K → Fin M → ℝ) (sigmaSq : ℝ) (k₀ : Fin M → Fin K)
    (hb_one : ∀ m, b (k₀ m) m = 1)
    (hb_zero : ∀ m k, k ≠ k₀ m → b k m = 0) :
    slotSumThroughput Nx Ny fc df M K T Phi g u v b p sigmaSq =
      ∑ m : Fin M, df * Real.logb 2
        (1 + p (k₀ m) m *
          (‖g (k₀ m) m‖ ^ 2 * beamGain Nx Ny fc df M T Phi (u (k₀ m)) (v (k₀ m)) m) /
          (((Nx * Ny : ℕ) : ℝ) * sigmaSq)) := by
  rw [slotSumThroughput_eq_beamGain]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_eq_single (k₀ m)]
  · rw [hb_one m, one_mul]
  · intro k _ hk
    rw [hb_zero m k hk, zero_mul, zero_mul]
  · intro hmem
    exact (hmem (Finset.mem_univ (k₀ m))).elim

/-- Single-slot sum throughput is nonnegative when `0 ≤ df`, `0 ≤ sigmaSq`, and `b, p ≥ 0`. -/
theorem slotSumThroughput_nonneg (Nx Ny : ℕ) (fc df : ℝ) (M K : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ)
    (g : Fin K → Fin M → ℂ) (u v : Fin K → ℝ)
    (b p : Fin K → Fin M → ℝ) (sigmaSq : ℝ)
    (hdf : 0 ≤ df) (hσ : 0 ≤ sigmaSq)
    (hb : ∀ k m, 0 ≤ b k m) (hp : ∀ k m, 0 ≤ p k m) :
    0 ≤ slotSumThroughput Nx Ny fc df M K T Phi g u v b p sigmaSq := by
  rw [slotSumThroughput_def]
  refine Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun k _ ↦ ?_
  have hsnr : 0 ≤ p k m *
      ‖(⟪jptaBeamformer Nx Ny fc df M T Phi m,
        channelVec Nx Ny fc df M (g k m) (u k) (v k) m⟫_ℂ)‖ ^ 2 /
      (((Nx * Ny : ℕ) : ℝ) * sigmaSq) :=
    div_nonneg (mul_nonneg (hp k m) (sq_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) hσ)
  have hlog : 0 ≤ Real.logb 2 (1 + p k m *
      ‖(⟪jptaBeamformer Nx Ny fc df M T Phi m,
        channelVec Nx Ny fc df M (g k m) (u k) (v k) m⟫_ℂ)‖ ^ 2 /
      (((Nx * Ny : ℕ) : ℝ) * sigmaSq)) :=
    Real.logb_nonneg one_lt_two (by linarith)
  exact mul_nonneg (mul_nonneg (hb k m) hdf) hlog

/-- Time-averaged sum throughput is nonnegative under nonnegativity of `df`, `sigmaSq`, `b`, and
`p`. -/
theorem timeAvgSumThroughput_nonneg (L Nx Ny : ℕ) (fc df : ℝ) (M K : ℕ)
    (T Phi : Fin L → Matrix (Fin Nx) (Fin Ny) ℝ)
    (g : Fin K → Fin M → ℂ) (u v : Fin K → ℝ)
    (b p : Fin L → Fin K → Fin M → ℝ) (sigmaSq : ℝ)
    (hdf : 0 ≤ df) (hσ : 0 ≤ sigmaSq)
    (hb : ∀ l k m, 0 ≤ b l k m) (hp : ∀ l k m, 0 ≤ p l k m) :
    0 ≤ timeAvgSumThroughput L Nx Ny fc df M K T Phi g u v b p sigmaSq := by
  rw [timeAvgSumThroughput_def]
  refine mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg L)) ?_
  exact Finset.sum_nonneg fun l _ ↦
    slotSumThroughput_nonneg Nx Ny fc df M K (T l) (Phi l) g u v (b l) (p l) sigmaSq
      hdf hσ (hb l) (hp l)

/-- When `0 < L` and the beamformer and resource allocation are constant across all `L` time
slots, `timeAvgSumThroughput` reduces to `slotSumThroughput`. -/
theorem timeAvgSumThroughput_const {L : ℕ} (hL : 0 < L) (Nx Ny : ℕ) (fc df : ℝ) (M K : ℕ)
    (T₀ Phi₀ : Matrix (Fin Nx) (Fin Ny) ℝ)
    (g : Fin K → Fin M → ℂ) (u v : Fin K → ℝ)
    (b₀ p₀ : Fin K → Fin M → ℝ) (sigmaSq : ℝ) :
    timeAvgSumThroughput L Nx Ny fc df M K (fun _ ↦ T₀) (fun _ ↦ Phi₀) g u v
      (fun _ ↦ b₀) (fun _ ↦ p₀) sigmaSq =
      slotSumThroughput Nx Ny fc df M K T₀ Phi₀ g u v b₀ p₀ sigmaSq := by
  rw [timeAvgSumThroughput_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  rw [← mul_assoc, one_div_mul_cancel hL_ne, one_mul]

end Papers.arxiv_2512_18600

end
