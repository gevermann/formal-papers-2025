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

public import Papers.arxiv_2512_18600.GreedyJSPA
public import Papers.arxiv_2512_18600.RainbowBeamforming
public import Papers.arxiv_2512_18600.SystemModel

/-!
# Section V: Channel, Baselines, Active User Ratio, Utilized Power & Witnesses

This module formalizes Section V of Juha Park, Seokho Kim, Wonjae Shin, and H. Vincent Poor,
*Embracing Beam-Squint Effects for Wideband LEO Satellite Communications: A 3D Rainbow
Beamforming Approach* (`arXiv:2512.18600v1`), together with concrete intended-domain joint
non-vacuity witnesses:

1. **Channel Power, Thermal Noise, Maximum-Gain Direction & Direction Error (Section V-A)**:
   Free-space path-loss average channel power `freeSpaceChannelPower`, thermal noise power
   `thermalNoisePower` ($\sigma^2 = \mathcal{B}\Delta f T$), maximum-gain UV-plane direction
   predicate `IsMaxGainDirection` and compact existence `exists_isMaxGainDirection`, and Euclidean
   UV-plane direction matching error `beamDirectionError`.
2. **Baseline Beamforming & Allocation Schemes (Section V-B)**:
   Beam hopping with beam-squint `bhSquintBeamformer` and without beam-squint
   `bhNoSquintBeamformer`, multi-beam LNA/PS beam sharing `beamSharingBeamformer` with norm-squared
   and single-user reduction identities, and maximum average channel SNR baseline allocation
   `maxCHAssign` / `maxCHBinary` / `maxCHPower` (`MaxCH`) with discrete feasibility
   `maxCH_discreteFeasible`.
3. **Active User Ratio & Total Utilized Uplink Power (Section I-A & Section V-B)**:
   Active user count `activeUserCount` and ratio `activeUserRatio` with unit-interval bounds,
   exclusive-allocation upper bound `activeUserCount_le_min`, surjectivity unit-ratio theorem
   `activeUserRatio_eq_one_of_surjective`, total utilized uplink power `totalUtilizedPower` with
   unutilized uplink power gap `(K - K') * Put` (`totalUtilizedPower_unutilized_gap`), and exact
   full budget utilization `totalUtilizedPower_greedyJSPA` under Greedy JSPA.
4. **Concrete Intended-Domain Joint Non-Vacuity Witnesses**:
   Joint satisfiability witnesses `intendedDomain_rainbowBF_witness` and
   `intendedDomain_jspa_witness` on non-degenerate multi-user, multi-subcarrier, multi-element
   satellite and OFDMA parameters.

## Main declarations

- `Papers.arxiv_2512_18600.freeSpaceChannelPower`,
  `Papers.arxiv_2512_18600.thermalNoisePower`: free-space path-loss channel power and thermal
  noise power.
- `Papers.arxiv_2512_18600.IsMaxGainDirection`,
  `Papers.arxiv_2512_18600.exists_isMaxGainDirection`,
  `Papers.arxiv_2512_18600.beamDirectionError`: maximum-gain UV direction and direction error.
- `Papers.arxiv_2512_18600.bhSquintBeamformer`,
  `Papers.arxiv_2512_18600.bhNoSquintBeamformer`,
  `Papers.arxiv_2512_18600.beamSharingBeamformer`,
  `Papers.arxiv_2512_18600.maxCHAssign`,
  `Papers.arxiv_2512_18600.maxCH_discreteFeasible`: baseline beamformers and MaxCH resource
  allocation.
- `Papers.arxiv_2512_18600.activeUserCount`,
  `Papers.arxiv_2512_18600.activeUserRatio`,
  `Papers.arxiv_2512_18600.totalUtilizedPower`,
  `Papers.arxiv_2512_18600.totalUtilizedPower_greedyJSPA`: active user ratio and utilized
  uplink power.
- `Papers.arxiv_2512_18600.intendedDomain_rainbowBF_witness`,
  `Papers.arxiv_2512_18600.intendedDomain_jspa_witness`: concrete intended-domain witnesses.

## Source correspondence

- Free-space channel power and thermal noise power (`Arxiv.tex` lines 526–531), maximum-gain UV
  direction and direction matching error (`Arxiv.tex` lines 548–551), beam hopping and beam
  sharing (`Arxiv.tex` lines 576–592), MaxCH and active user ratio (`Arxiv.tex` lines 595–596),
  and utilized uplink power (`Arxiv.tex` lines 109–111) correspond to Section V and Section I-A of
  `arXiv:2512.18600v1`.

## Formalization Notes

- None.
-/

@[expose] public section

namespace Papers.arxiv_2512_18600

/-! ### 1. Section V Channel Power, Thermal Noise, Maximum-Gain Direction & Error -/

/-- Free-space path-loss average channel power
`\eta_k^{(m)} = G_{\mathrm{sat}} G_{\mathrm{ut}} (c / (4\pi f_m d_k))^2`. -/
noncomputable def freeSpaceChannelPower (Gsat Gut c f d : ℝ) : ℝ :=
  Gsat * Gut * (c / (4 * Real.pi * f * d)) ^ 2

/-- Definitional unfolding of `freeSpaceChannelPower`. -/
lemma freeSpaceChannelPower_def (Gsat Gut c f d : ℝ) :
    freeSpaceChannelPower Gsat Gut c f d = Gsat * Gut * (c / (4 * Real.pi * f * d)) ^ 2 :=
  rfl

@[simp, grind =]
lemma freeSpaceChannelPower_apply (Gsat Gut c f d : ℝ) :
    freeSpaceChannelPower Gsat Gut c f d = Gsat * Gut * (c / (4 * Real.pi * f * d)) ^ 2 :=
  rfl

/-- Free-space channel power is nonnegative whenever `0 ≤ Gsat` and `0 ≤ Gut`. -/
theorem freeSpaceChannelPower_nonneg {Gsat Gut : ℝ} (hGsat : 0 ≤ Gsat) (hGut : 0 ≤ Gut)
    (c f d : ℝ) :
    0 ≤ freeSpaceChannelPower Gsat Gut c f d := by
  rw [freeSpaceChannelPower_def]
  exact mul_nonneg (mul_nonneg hGsat hGut) (sq_nonneg _)

/-- Free-space channel power is strictly positive whenever all physical factors are strictly
positive. -/
theorem freeSpaceChannelPower_pos {Gsat Gut c f d : ℝ} (hGsat : 0 < Gsat) (hGut : 0 < Gut)
    (hc : 0 < c) (hf : 0 < f) (hd : 0 < d) :
    0 < freeSpaceChannelPower Gsat Gut c f d := by
  rw [freeSpaceChannelPower_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Thermal noise power `\sigma^2 = \mathcal{B} \Delta f T` for Boltzmann constant `boltzmann`,
subcarrier bandwidth `df`, and noise temperature `temp`. -/
def thermalNoisePower (boltzmann df temp : ℝ) : ℝ :=
  boltzmann * df * temp

/-- Definitional unfolding of `thermalNoisePower`. -/
lemma thermalNoisePower_def (boltzmann df temp : ℝ) :
    thermalNoisePower boltzmann df temp = boltzmann * df * temp :=
  rfl

@[simp, grind =]
lemma thermalNoisePower_apply (boltzmann df temp : ℝ) :
    thermalNoisePower boltzmann df temp = boltzmann * df * temp :=
  rfl

/-- Thermal noise power is strictly positive when `boltzmann`, `df`, and `temp` are positive. -/
theorem thermalNoisePower_pos {boltzmann df temp : ℝ} (hB : 0 < boltzmann) (hdf : 0 < df)
    (hT : 0 < temp) :
    0 < thermalNoisePower boltzmann df temp := by
  rw [thermalNoisePower_def]
  positivity

/-- Maximum-gain UV-plane direction predicate: `(uOpt, vOpt)` lies in the unit UV disk and
maximizes `beamGain Nx Ny fc df M T Phi u v m` over all `(u, v)` in the UV disk. -/
def IsMaxGainDirection (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (m : Fin M) (uOpt vOpt : ℝ) : Prop :=
  InUVDisk uOpt vOpt ∧
    ∀ u v : ℝ, InUVDisk u v →
      beamGain Nx Ny fc df M T Phi u v m ≤ beamGain Nx Ny fc df M T Phi uOpt vOpt m

/-- Definitional unfolding of `IsMaxGainDirection`. -/
lemma isMaxGainDirection_def (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (m : Fin M) (uOpt vOpt : ℝ) :
    IsMaxGainDirection Nx Ny fc df M T Phi m uOpt vOpt =
      (InUVDisk uOpt vOpt ∧
        ∀ u v : ℝ, InUVDisk u v →
          beamGain Nx Ny fc df M T Phi u v m ≤ beamGain Nx Ny fc df M T Phi uOpt vOpt m) :=
  rfl

@[simp, grind =]
lemma isMaxGainDirection_iff (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (m : Fin M) (uOpt vOpt : ℝ) :
    IsMaxGainDirection Nx Ny fc df M T Phi m uOpt vOpt ↔
      InUVDisk uOpt vOpt ∧
        ∀ u v : ℝ, InUVDisk u v →
          beamGain Nx Ny fc df M T Phi u v m ≤ beamGain Nx Ny fc df M T Phi uOpt vOpt m :=
  Iff.rfl

/-- Any UV-disk direction attaining the Cauchy-Schwarz upper bound `(Nx * Ny) ^ 2` is a
maximum-gain direction. -/
theorem isMaxGainDirection_of_beamGain_eq (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (m : Fin M) {uOpt vOpt : ℝ}
    (huv : InUVDisk uOpt vOpt)
    (hgain : beamGain Nx Ny fc df M T Phi uOpt vOpt m = ((Nx * Ny : ℕ) : ℝ) ^ 2) :
    IsMaxGainDirection Nx Ny fc df M T Phi m uOpt vOpt :=
  ⟨huv, fun u v _ ↦ (beamGain_le Nx Ny fc df M T Phi u v m).trans_eq hgain.symm⟩

/-- Existence of a maximum-gain UV direction for any JPTA configuration `(T, Phi)` and
subcarrier `m` via compactness of the closed unit UV disk. -/
theorem exists_isMaxGainDirection (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (m : Fin M) :
    ∃ uOpt vOpt : ℝ, IsMaxGainDirection Nx Ny fc df M T Phi m uOpt vOpt := by
  let kScale : ℝ := Real.pi * (subcarrierFreq fc df M m / fc)
  let f : ℂ → ℝ := fun z ↦
    ‖∑ ij : Fin Nx × Fin Ny,
      starRingEnd ℂ (jptaBeamformer Nx Ny fc df M T Phi m ij) *
        Complex.exp (-Complex.I *
          ((kScale * ((ij.1 : ℝ) * z.re + (ij.2 : ℝ) * z.im) : ℝ) : ℂ))‖ ^ 2
  have hf_eq : ∀ z : ℂ, f z = beamGain Nx Ny fc df M T Phi z.re z.im m := by
    intro z
    dsimp only [f]
    rw [beamGain_def, PiLp.inner_apply]
    refine congrArg (· ^ 2) (congrArg norm (Finset.sum_congr rfl fun ij _ ↦ ?_))
    rw [uraSteering_apply, RCLike.inner_apply]
    have hexp :
        Complex.exp (-Complex.I *
          ((kScale * ((ij.1 : ℝ) * z.re + (ij.2 : ℝ) * z.im) : ℝ) : ℂ)) =
        Complex.exp (-Complex.I *
          (Real.pi * (subcarrierFreq fc df M m / fc) *
            ((ij.1 : ℝ) * z.re + (ij.2 : ℝ) * z.im))) := by
      congr 2
      dsimp only [kScale]
      push_cast
      ring
    rw [hexp, mul_comm]
  have hf_cont : Continuous f := by
    dsimp only [f]
    fun_prop
  have hmem0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := Metric.mem_closedBall_self zero_le_one
  obtain ⟨zStar, hz_mem, hz_max⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn ⟨0, hmem0⟩ hf_cont.continuousOn
  have hdisk_iff : ∀ z : ℂ, z ∈ Metric.closedBall (0 : ℂ) 1 ↔ InUVDisk z.re z.im := by
    intro z
    rw [Metric.mem_closedBall, dist_zero_right, inUVDisk_iff, sq, sq, ← Complex.normSq_apply,
      Complex.normSq_eq_norm_sq]
    exact ⟨fun h ↦ by nlinarith [norm_nonneg z], fun h ↦ by nlinarith [norm_nonneg z]⟩
  refine ⟨zStar.re, zStar.im, (hdisk_iff zStar).mp hz_mem, fun u v huv ↦ ?_⟩
  rw [← hf_eq ⟨u, v⟩, ← hf_eq zStar]
  exact hz_max ((hdisk_iff ⟨u, v⟩).mpr huv)

/-- Euclidean UV-plane beam direction matching error
`\sqrt{(u_{\mathrm{opt}} - u_{\mathrm{des}})^2 + (v_{\mathrm{opt}} - v_{\mathrm{des}})^2}`. -/
noncomputable def beamDirectionError (uOpt vOpt uDes vDes : ℝ) : ℝ :=
  Real.sqrt ((uOpt - uDes) ^ 2 + (vOpt - vDes) ^ 2)

/-- Definitional unfolding of `beamDirectionError`. -/
lemma beamDirectionError_def (uOpt vOpt uDes vDes : ℝ) :
    beamDirectionError uOpt vOpt uDes vDes =
      Real.sqrt ((uOpt - uDes) ^ 2 + (vOpt - vDes) ^ 2) :=
  rfl

@[simp, grind =]
lemma beamDirectionError_apply (uOpt vOpt uDes vDes : ℝ) :
    beamDirectionError uOpt vOpt uDes vDes =
      Real.sqrt ((uOpt - uDes) ^ 2 + (vOpt - vDes) ^ 2) :=
  rfl

/-- Beam direction matching error is always nonnegative. -/
theorem beamDirectionError_nonneg (uOpt vOpt uDes vDes : ℝ) :
    0 ≤ beamDirectionError uOpt vOpt uDes vDes :=
  Real.sqrt_nonneg _

/-- Beam direction matching error vanishes if and only if the optimal and desired UV
coordinates coincide. -/
theorem beamDirectionError_eq_zero_iff (uOpt vOpt uDes vDes : ℝ) :
    beamDirectionError uOpt vOpt uDes vDes = 0 ↔ uOpt = uDes ∧ vOpt = vDes := by
  rw [beamDirectionError_def, Real.sqrt_eq_zero (by positivity),
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
  simp [sub_eq_zero]

/-! ### 2. Baseline Beamforming and Allocation Schemes (Section V-B) -/

/-- Phase-shift matrix `\Phi` for conventional beam hopping (BH) with beam-squint steering
toward `(u, v)` at the center frequency. -/
noncomputable def bhSquintPhase (Nx Ny : ℕ) (u v : ℝ) : Matrix (Fin Nx) (Fin Ny) ℝ :=
  Matrix.of fun (ix : Fin Nx) (iy : Fin Ny) ↦ -Real.pi * ((ix : ℝ) * u + (iy : ℝ) * v)

/-- Definitional unfolding of `bhSquintPhase`. -/
lemma bhSquintPhase_def (Nx Ny : ℕ) (u v : ℝ) :
    bhSquintPhase Nx Ny u v =
      Matrix.of fun (ix : Fin Nx) (iy : Fin Ny) ↦ -Real.pi * ((ix : ℝ) * u + (iy : ℝ) * v) :=
  rfl

@[simp, grind =]
lemma bhSquintPhase_apply (Nx Ny : ℕ) (u v : ℝ) (ix : Fin Nx) (iy : Fin Ny) :
    bhSquintPhase Nx Ny u v ix iy = -Real.pi * ((ix : ℝ) * u + (iy : ℝ) * v) :=
  rfl

/-- Conventional beam hopping (BH) beamformer with beam-squint (PS-only array, `T = 0`). -/
noncomputable def bhSquintBeamformer (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ) (u v : ℝ) (m : Fin M) :
    EuclideanSpace ℂ (Fin Nx × Fin Ny) :=
  jptaBeamformer Nx Ny fc df M 0 (bhSquintPhase Nx Ny u v) m

/-- Definitional unfolding of `bhSquintBeamformer`. -/
lemma bhSquintBeamformer_def (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ) (u v : ℝ) (m : Fin M) :
    bhSquintBeamformer Nx Ny fc df M u v m =
      jptaBeamformer Nx Ny fc df M 0 (bhSquintPhase Nx Ny u v) m :=
  rfl

@[simp, grind =]
lemma bhSquintBeamformer_apply (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ) (u v : ℝ) (m : Fin M)
    (ij : Fin Nx × Fin Ny) :
    bhSquintBeamformer Nx Ny fc df M u v m ij =
      Complex.exp (Complex.I * (-Real.pi * ((ij.1 : ℝ) * u + (ij.2 : ℝ) * v))) := by
  rw [bhSquintBeamformer_def, jptaBeamformer_apply, Matrix.zero_apply, bhSquintPhase_apply]
  simp

/-- At any subcarrier `m` whose frequency equals the center frequency `fc` (`fc ≠ 0`),
`bhSquintBeamformer` coincides with `uraSteering` and attains the full array gain
`((Nx * Ny : ℕ) : ℝ) ^ 2`. -/
theorem bhSquintBeamformer_eq_centerSteering (Nx Ny : ℕ) {fc : ℝ} (hfc : fc ≠ 0)
    (df : ℝ) (M : ℕ) (u v : ℝ) (m : Fin M) (hm : subcarrierFreq fc df M m = fc) :
    bhSquintBeamformer Nx Ny fc df M u v m = uraSteering Nx Ny fc df M u v m ∧
      beamGain Nx Ny fc df M 0 (bhSquintPhase Nx Ny u v) u v m = ((Nx * Ny : ℕ) : ℝ) ^ 2 := by
  have hvec : bhSquintBeamformer Nx Ny fc df M u v m = uraSteering Nx Ny fc df M u v m := by
    ext ij
    rw [bhSquintBeamformer_apply, uraSteering_apply, hm]
    simp only [div_self (Complex.ofReal_ne_zero.mpr hfc), mul_one]
    congr 1
    push_cast
    ring
  refine ⟨hvec, ?_⟩
  rw [beamGain_def, ← bhSquintBeamformer_def, hvec, inner_self_eq_norm_sq_to_K]
  simp [norm_sq_uraSteering]

/-- True-time-delay matrix `T` for beam hopping without beam-squint steering toward `(u, v)`. -/
noncomputable def bhNoSquintDelay (Nx Ny : ℕ) (fc u v : ℝ) : Matrix (Fin Nx) (Fin Ny) ℝ :=
  Matrix.of fun (ix : Fin Nx) (iy : Fin Ny) ↦ ((ix : ℝ) * u + (iy : ℝ) * v) / (2 * fc)

/-- Definitional unfolding of `bhNoSquintDelay`. -/
lemma bhNoSquintDelay_def (Nx Ny : ℕ) (fc u v : ℝ) :
    bhNoSquintDelay Nx Ny fc u v =
      Matrix.of fun (ix : Fin Nx) (iy : Fin Ny) ↦ ((ix : ℝ) * u + (iy : ℝ) * v) / (2 * fc) :=
  rfl

@[simp, grind =]
lemma bhNoSquintDelay_apply (Nx Ny : ℕ) (fc u v : ℝ) (ix : Fin Nx) (iy : Fin Ny) :
    bhNoSquintDelay Nx Ny fc u v ix iy = ((ix : ℝ) * u + (iy : ℝ) * v) / (2 * fc) :=
  rfl

/-- Beam hopping (BH) beamformer without beam-squint (TTD-only array, `Phi = 0`). -/
noncomputable def bhNoSquintBeamformer (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ) (u v : ℝ) (m : Fin M) :
    EuclideanSpace ℂ (Fin Nx × Fin Ny) :=
  jptaBeamformer Nx Ny fc df M (bhNoSquintDelay Nx Ny fc u v) 0 m

/-- Definitional unfolding of `bhNoSquintBeamformer`. -/
lemma bhNoSquintBeamformer_def (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ) (u v : ℝ) (m : Fin M) :
    bhNoSquintBeamformer Nx Ny fc df M u v m =
      jptaBeamformer Nx Ny fc df M (bhNoSquintDelay Nx Ny fc u v) 0 m :=
  rfl

@[simp, grind =]
lemma bhNoSquintBeamformer_apply (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ) (u v : ℝ) (m : Fin M)
    (ij : Fin Nx × Fin Ny) :
    bhNoSquintBeamformer Nx Ny fc df M u v m ij =
      Complex.exp (Complex.I * (-2 * Real.pi * subcarrierFreq fc df M m *
        (((ij.1 : ℝ) * u + (ij.2 : ℝ) * v) / (2 * fc)))) := by
  rw [bhNoSquintBeamformer_def, jptaBeamformer_apply, Matrix.zero_apply, bhNoSquintDelay_apply]
  congr 1
  push_cast
  ring

/-- `bhNoSquintBeamformer` matches `uraSteering` across every subcarrier `m`. -/
theorem bhNoSquintBeamformer_eq_steering (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ) (u v : ℝ) (m : Fin M) :
    bhNoSquintBeamformer Nx Ny fc df M u v m = uraSteering Nx Ny fc df M u v m := by
  ext ij
  rw [bhNoSquintBeamformer_apply, uraSteering_apply]
  congr 1
  push_cast
  field_simp

/-- `bhNoSquintBeamformer` attains full beamforming gain `((Nx * Ny : ℕ) : ℝ) ^ 2` across every
subcarrier `m`. -/
theorem bhNoSquintBeamformer_fullGain (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ) (u v : ℝ) (m : Fin M) :
    beamGain Nx Ny fc df M (bhNoSquintDelay Nx Ny fc u v) 0 u v m =
      ((Nx * Ny : ℕ) : ℝ) ^ 2 := by
  rw [beamGain_def, ← bhNoSquintBeamformer_def,
    bhNoSquintBeamformer_eq_steering Nx Ny fc df M u v m, inner_self_eq_norm_sq_to_K]
  simp [norm_sq_uraSteering]

/-- Center-frequency URA array response vector `\mathbf{a}^{(\mathrm{c})}(u, v)`. -/
noncomputable def centerSteering (Nx Ny : ℕ) (u v : ℝ) : EuclideanSpace ℂ (Fin Nx × Fin Ny) :=
  uraSteering Nx Ny 1 0 1 u v ⟨0, Nat.zero_lt_one⟩

/-- Definitional unfolding of `centerSteering`. -/
lemma centerSteering_def (Nx Ny : ℕ) (u v : ℝ) :
    centerSteering Nx Ny u v = uraSteering Nx Ny 1 0 1 u v ⟨0, Nat.zero_lt_one⟩ :=
  rfl

@[simp, grind =]
lemma centerSteering_apply (Nx Ny : ℕ) (u v : ℝ) (ij : Fin Nx × Fin Ny) :
    centerSteering Nx Ny u v ij =
      Complex.exp (-Complex.I * (Real.pi * ((ij.1 : ℝ) * u + (ij.2 : ℝ) * v))) := by
  rw [centerSteering_def, uraSteering_apply, subcarrierFreq_def]
  congr 1
  push_cast
  ring

/-- Across every subcarrier `m`, `bhSquintBeamformer` equals the frequency-independent
center-frequency array response vector `centerSteering Nx Ny u v`. -/
theorem bhSquintBeamformer_eq_centerSteering_all (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ) (u v : ℝ)
    (m : Fin M) :
    bhSquintBeamformer Nx Ny fc df M u v m = centerSteering Nx Ny u v := by
  ext ij
  rw [bhSquintBeamformer_apply, centerSteering_apply]
  congr 1
  ring

/-- Multi-beam LNA/PS beam-sharing beamformer normalized to squared norm `Nx * Ny`. -/
noncomputable def beamSharingBeamformer (Nx Ny K : ℕ) (u v : Fin K → ℝ) :
    EuclideanSpace ℂ (Fin Nx × Fin Ny) :=
  let s := ∑ k : Fin K, centerSteering Nx Ny (u k) (v k)
  ((Real.sqrt ((Nx * Ny : ℕ) : ℝ) / ‖s‖ : ℝ) : ℂ) • s

/-- Definitional unfolding of `beamSharingBeamformer`. -/
lemma beamSharingBeamformer_def (Nx Ny K : ℕ) (u v : Fin K → ℝ) :
    beamSharingBeamformer Nx Ny K u v =
      let s := ∑ k : Fin K, centerSteering Nx Ny (u k) (v k)
      ((Real.sqrt ((Nx * Ny : ℕ) : ℝ) / ‖s‖ : ℝ) : ℂ) • s :=
  rfl

@[simp, grind =]
lemma beamSharingBeamformer_apply (Nx Ny K : ℕ) (u v : Fin K → ℝ) (ij : Fin Nx × Fin Ny) :
    beamSharingBeamformer Nx Ny K u v ij =
      ((Real.sqrt ((Nx * Ny : ℕ) : ℝ) /
        ‖∑ k : Fin K, centerSteering Nx Ny (u k) (v k)‖ : ℝ) : ℂ) *
        (∑ k : Fin K, centerSteering Nx Ny (u k) (v k)) ij :=
  rfl

private lemma sum_centerSteering_ne_zero {Nx Ny K : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    (hK : 0 < K) (u v : Fin K → ℝ) :
    (∑ k : Fin K, centerSteering Nx Ny (u k) (v k)) ≠ 0 := by
  intro hzero
  set ij₀ : Fin Nx × Fin Ny := (⟨0, hNx⟩, ⟨0, hNy⟩)
  have hcoord : ((∑ k : Fin K, centerSteering Nx Ny (u k) (v k)) :
      EuclideanSpace ℂ (Fin Nx × Fin Ny)) ij₀ = 0 := by
    rw [hzero]
    rfl
  rw [WithLp.ofLp_sum, Finset.sum_apply] at hcoord
  have hval : (∑ k : Fin K, centerSteering Nx Ny (u k) (v k) ij₀) = (K : ℂ) := by
    have h1 : ∀ k : Fin K, centerSteering Nx Ny (u k) (v k) ij₀ = 1 := by
      intro k
      rw [centerSteering_apply]
      simp [ij₀]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [hval] at hcoord
  exact Nat.cast_ne_zero.mpr hK.ne' hcoord

/-- Squared Euclidean norm of `beamSharingBeamformer` equals `Nx * Ny` whenever `0 < Nx`,
`0 < Ny`, and `0 < K`. -/
theorem norm_sq_beamSharingBeamformer {Nx Ny K : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    (hK : 0 < K) (u v : Fin K → ℝ) :
    ‖beamSharingBeamformer Nx Ny K u v‖ ^ 2 = ((Nx * Ny : ℕ) : ℝ) := by
  rw [beamSharingBeamformer_def]
  set s := ∑ k : Fin K, centerSteering Nx Ny (u k) (v k)
  have hs_ne : s ≠ 0 := sum_centerSteering_ne_zero hNx hNy hK u v
  have hs_norm_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs_ne
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg
    (div_nonneg (Real.sqrt_nonneg _) (norm_nonneg s)),
    div_mul_cancel₀ _ hs_norm_pos.ne', Real.sq_sqrt (Nat.cast_nonneg _)]

/-- For a single user `K = 1` (`0 < Nx`, `0 < Ny`), `beamSharingBeamformer` reduces to
`bhSquintBeamformer` (center-frequency steering toward `(u 0, v 0)`). -/
theorem beamSharingBeamformer_singleUser {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    (fc df : ℝ) (M : ℕ) (u v : Fin 1 → ℝ) (m : Fin M) :
    beamSharingBeamformer Nx Ny 1 u v =
      bhSquintBeamformer Nx Ny fc df M (u 0) (v 0) m := by
  rw [beamSharingBeamformer_def]
  have hs_eq : (∑ k : Fin 1, centerSteering Nx Ny (u k) (v k)) =
      centerSteering Nx Ny (u 0) (v 0) := by
    simp
  have hnorm_sq : ‖centerSteering Nx Ny (u 0) (v 0)‖ ^ 2 = ((Nx * Ny : ℕ) : ℝ) := by
    rw [centerSteering_def]
    exact norm_sq_uraSteering Nx Ny 1 0 1 (u 0) (v 0) ⟨0, Nat.zero_lt_one⟩
  have hnorm_eq : ‖centerSteering Nx Ny (u 0) (v 0)‖ = Real.sqrt ((Nx * Ny : ℕ) : ℝ) := by
    rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hN_pos : (0 : ℝ) < Real.sqrt ((Nx * Ny : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos hNx hNy))
  dsimp only
  rw [hs_eq, hnorm_eq, div_self hN_pos.ne', Complex.ofReal_one, one_smul]
  ext ij
  rw [centerSteering_apply, bhSquintBeamformer_apply]
  congr 1
  ring

/-- Maximum average channel SNR (`MaxCH`) baseline subcarrier assignment selecting
`k^{\star(m)} = \mathrm{argmax}_k \gamma_k^{(m)}` for each subcarrier `m`. -/
noncomputable def maxCHAssign {K M : ℕ} (hK : 0 < K) (γ : Fin K → Fin M → ℝ) (k : Fin K)
    (m : Fin M) : Bool :=
  decide (k = (Finset.exists_max_image Finset.univ (fun k' : Fin K ↦ γ k' m)
    ⟨⟨0, hK⟩, Finset.mem_univ _⟩).choose)

/-- Definitional unfolding of `maxCHAssign`. -/
lemma maxCHAssign_def {K M : ℕ} (hK : 0 < K) (γ : Fin K → Fin M → ℝ) (k : Fin K)
    (m : Fin M) :
    maxCHAssign hK γ k m =
      decide (k = (Finset.exists_max_image Finset.univ (fun k' : Fin K ↦ γ k' m)
        ⟨⟨0, hK⟩, Finset.mem_univ _⟩).choose) :=
  rfl

@[simp, grind =]
lemma maxCHAssign_apply {K M : ℕ} (hK : 0 < K) (γ : Fin K → Fin M → ℝ) (k : Fin K)
    (m : Fin M) :
    maxCHAssign hK γ k m =
      decide (k = (Finset.exists_max_image Finset.univ (fun k' : Fin K ↦ γ k' m)
        ⟨⟨0, hK⟩, Finset.mem_univ _⟩).choose) :=
  rfl

/-- Binary subcarrier allocation matrix for the `MaxCH` baseline. -/
noncomputable def maxCHBinary {K M : ℕ} (hK : 0 < K) (γ : Fin K → Fin M → ℝ) (k : Fin K)
    (m : Fin M) : ℝ :=
  if maxCHAssign hK γ k m then 1 else 0

/-- Definitional unfolding of `maxCHBinary`. -/
lemma maxCHBinary_def {K M : ℕ} (hK : 0 < K) (γ : Fin K → Fin M → ℝ) (k : Fin K)
    (m : Fin M) :
    maxCHBinary hK γ k m = if maxCHAssign hK γ k m then 1 else 0 :=
  rfl

@[simp, grind =]
lemma maxCHBinary_apply {K M : ℕ} (hK : 0 < K) (γ : Fin K → Fin M → ℝ) (k : Fin K)
    (m : Fin M) :
    maxCHBinary hK γ k m = if maxCHAssign hK γ k m then 1 else 0 :=
  rfl

/-- Water-filling power allocation matrix for the `MaxCH` baseline. -/
noncomputable def maxCHPower {K M : ℕ} (hK : 0 < K) (γ : Fin K → Fin M → ℝ) (P : Fin K → ℝ)
    (k : Fin K) (m : Fin M) : ℝ :=
  waterFillPower (γ k) (maxCHAssign hK γ k) (P k) m

/-- Definitional unfolding of `maxCHPower`. -/
lemma maxCHPower_def {K M : ℕ} (hK : 0 < K) (γ : Fin K → Fin M → ℝ) (P : Fin K → ℝ)
    (k : Fin K) (m : Fin M) :
    maxCHPower hK γ P k m = waterFillPower (γ k) (maxCHAssign hK γ k) (P k) m :=
  rfl

@[simp, grind =]
lemma maxCHPower_apply {K M : ℕ} (hK : 0 < K) (γ : Fin K → Fin M → ℝ) (P : Fin K → ℝ)
    (k : Fin K) (m : Fin M) :
    maxCHPower hK γ P k m = waterFillPower (γ k) (maxCHAssign hK γ k) (P k) m :=
  rfl

/-- Discrete feasibility of the `MaxCH` baseline with water-filling power allocation. -/
theorem maxCH_discreteFeasible {K M : ℕ} (hK : 0 < K) {γ : Fin K → Fin M → ℝ}
    (hγ : ∀ k m, 0 ≤ γ k m) {P : Fin K → ℝ} (hP : ∀ k, 0 ≤ P k) :
    DiscreteJSPAFeasible P (maxCHBinary hK γ) (maxCHPower hK γ P) := by
  rw [discreteJSPAFeasible_iff]
  refine ⟨fun k m ↦ ?_, fun m ↦ ?_, fun k ↦ ?_, fun k m ↦ ?_⟩
  · rw [maxCHBinary_def]
    cases maxCHAssign hK γ k m <;> simp
  · set kStar := (Finset.exists_max_image Finset.univ (fun k' : Fin K ↦ γ k' m)
      ⟨⟨0, hK⟩, Finset.mem_univ _⟩).choose
    have hterm : ∀ k : Fin K, maxCHBinary hK γ k m = if k = kStar then 1 else 0 := by
      intro k
      rw [maxCHBinary_def, maxCHAssign_def]
      by_cases hk : k = kStar <;> simp [hk, kStar]
    simp_rw [hterm]
    simp
  · simp_rw [maxCHPower_def]
    exact sum_waterFillPower_le (hγ k) (maxCHAssign hK γ k) (hP k)
  · rw [maxCHPower_def]
    exact waterFillPower_nonneg (γ k) (maxCHAssign hK γ k) (P k) m

/-! ### 3. Active User Ratio & Total Utilized Uplink Power (Section I-A & Section V-B) -/

/-- Number of active users allocated at least one subcarrier (`∃ m, alloc k m = true`) in a
given time slot. -/
def activeUserCount {K M : ℕ} (alloc : Fin K → Fin M → Bool) : ℕ :=
  (Finset.univ.filter fun k : Fin K ↦ ∃ m : Fin M, alloc k m = true).card

/-- Definitional unfolding of `activeUserCount`. -/
lemma activeUserCount_def {K M : ℕ} (alloc : Fin K → Fin M → Bool) :
    activeUserCount alloc =
      (Finset.univ.filter fun k : Fin K ↦ ∃ m : Fin M, alloc k m = true).card :=
  rfl

/-- Active user ratio `activeUserCount alloc / K`, defined as `0` when `K = 0`. -/
noncomputable def activeUserRatio {K M : ℕ} (alloc : Fin K → Fin M → Bool) : ℝ :=
  if K = 0 then 0 else (activeUserCount alloc : ℝ) / (K : ℝ)

/-- Definitional unfolding of `activeUserRatio`. -/
lemma activeUserRatio_def {K M : ℕ} (alloc : Fin K → Fin M → Bool) :
    activeUserRatio alloc = if K = 0 then 0 else (activeUserCount alloc : ℝ) / (K : ℝ) :=
  rfl

/-- `activeUserCount` never exceeds `K`. -/
theorem activeUserCount_le {K M : ℕ} (alloc : Fin K → Fin M → Bool) :
    activeUserCount alloc ≤ K := by
  rw [activeUserCount_def]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin K)

/-- `activeUserRatio` always lies in `[0, 1]`. -/
theorem activeUserRatio_mem_Icc {K M : ℕ} (alloc : Fin K → Fin M → Bool) :
    activeUserRatio alloc ∈ Set.Icc 0 1 := by
  rw [activeUserRatio_def, Set.mem_Icc]
  split_ifs with hK
  · exact ⟨le_rfl, zero_le_one⟩
  · have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
    exact ⟨div_nonneg (Nat.cast_nonneg _) hK_pos.le,
      (div_le_one hK_pos).mpr (Nat.cast_le.mpr (activeUserCount_le alloc))⟩

/-- Under any exclusive subcarrier assignment `m ↦ kStar m`, `activeUserCount` is bounded above
by `min K M`. -/
theorem activeUserCount_le_min {K M : ℕ} (alloc : Fin K → Fin M → Bool)
    (kStar : Fin M → Fin K) (hexcl : ∀ k m, alloc k m = decide (k = kStar m)) :
    activeUserCount alloc ≤ min K M := by
  refine le_min (activeUserCount_le alloc) ?_
  rw [activeUserCount_def]
  have hsub : (Finset.univ.filter fun k : Fin K ↦ ∃ m : Fin M, alloc k m = true) ⊆
      Finset.univ.image kStar := by
    intro k hk
    rw [Finset.mem_filter] at hk
    obtain ⟨m, hm⟩ := hk.2
    rw [hexcl k m, decide_eq_true_eq] at hm
    exact Finset.mem_image.mpr ⟨m, Finset.mem_univ m, hm.symm⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Finset.card_fin M))

/-- When every user is served by at least one subcarrier (`0 < K`), `activeUserRatio` equals `1`.
-/
theorem activeUserRatio_eq_one_of_surjective {K M : ℕ} (hK : 0 < K)
    (alloc : Fin K → Fin M → Bool) (hsurj : ∀ k : Fin K, ∃ m : Fin M, alloc k m = true) :
    activeUserRatio alloc = 1 := by
  rw [activeUserRatio_def, ite_eq_right_iff.mpr fun h ↦ absurd h hK.ne', activeUserCount_def]
  have huniv : (Finset.univ.filter fun k : Fin K ↦ ∃ m : Fin M, alloc k m = true) =
      Finset.univ :=
    Finset.filter_true_of_mem fun k _ ↦ hsurj k
  rw [huniv, Finset.card_fin]
  exact div_self (Nat.cast_ne_zero.mpr hK.ne')

/-- Total utilized uplink power across all users and subcarriers `\sum_{k, m} p_k^{(m)}`. -/
def totalUtilizedPower {K M : ℕ} (p : Fin K → Fin M → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ m : Fin M, p k m

/-- Definitional unfolding of `totalUtilizedPower`. -/
lemma totalUtilizedPower_def {K M : ℕ} (p : Fin K → Fin M → ℝ) :
    totalUtilizedPower p = ∑ k : Fin K, ∑ m : Fin M, p k m :=
  rfl

/-- **Unutilized uplink power bottleneck in beam hopping**: when only `K'` active users transmit
with identical power budget `P_ut` and the remaining users transmit zero power, the utilized power
is `K' * P_ut` and the unutilized power gap is `(K - K') * P_ut`. -/
theorem totalUtilizedPower_unutilized_gap {K M : ℕ} (alloc : Fin K → Fin M → Bool)
    (p : Fin K → Fin M → ℝ) (Put : ℝ)
    (hact : ∀ k, (∃ m, alloc k m = true) → ∑ m : Fin M, p k m = Put)
    (hinact : ∀ k, ¬ (∃ m, alloc k m = true) → ∀ m : Fin M, p k m = 0) :
    totalUtilizedPower p = (activeUserCount alloc : ℝ) * Put ∧
      (K : ℝ) * Put - totalUtilizedPower p =
        ((K - activeUserCount alloc : ℕ) : ℝ) * Put := by
  classical
  rw [totalUtilizedPower_def, activeUserCount_def]
  have hterm : ∀ k : Fin K, (∑ m : Fin M, p k m) =
      if ∃ m : Fin M, alloc k m = true then Put else 0 := by
    intro k
    split_ifs with hk
    · exact hact k hk
    · exact Finset.sum_eq_zero fun m _ ↦ hinact k hk m
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hle : (Finset.univ.filter fun k : Fin K ↦ ∃ m : Fin M, alloc k m = true).card ≤ K :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_fin K)
  refine ⟨trivial, ?_⟩
  rw [Nat.cast_sub hle]
  ring

/-- **Exact total utilized uplink power under greedy JSPA**: when `0 < K`, `∀ k m, 0 < γ k m`, and
`∀ k, 0 ≤ P k`, every active user utilizes its full power budget `P k` and inactive users transmit
`0`, so `totalUtilizedPower` equals the sum of active users' power budgets. -/
theorem totalUtilizedPower_greedyJSPA {K M : ℕ} (hK : 0 < K)
    {γ : Fin K → Fin M → ℝ} (hγ : ∀ k m, 0 < γ k m)
    {P : Fin K → ℝ} (hP : ∀ k, 0 ≤ P k) (order : Fin M ≃ Fin M) :
    totalUtilizedPower (greedyJSPAPower hK γ P order) =
      ∑ k ∈ Finset.univ.filter
          (fun k : Fin K ↦ ∃ m : Fin M, greedyJSPAAssign hK γ P order k m = true),
        P k := by
  classical
  rw [totalUtilizedPower_def]
  have hterm : ∀ k : Fin K,
      (∑ m : Fin M, greedyJSPAPower hK γ P order k m) =
        if ∃ m : Fin M, greedyJSPAAssign hK γ P order k m = true then P k else 0 := by
    intro k
    simp_rw [greedyJSPAPower_def]
    split_ifs with hk
    · obtain ⟨m₀, hm₀⟩ := hk
      exact sum_waterFillPower_eq (hγ k) hm₀ (hP k)
    · push Not at hk
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hm_false : greedyJSPAAssign hK γ P order k m = false :=
        Bool.eq_false_iff.mpr (hk m)
      exact waterFillPower_eq_zero_of_not_active (γ k) _ (P k) hm_false
  simp_rw [hterm, ← Finset.sum_filter]

/-! ### 4. Concrete Intended-Domain Joint Non-Vacuity Witnesses -/

/-- **Intended-domain witness for 3D rainbow beamforming**: on a non-degenerate `2 × 2` URA with
`M = 3` subcarriers, `fc = 14`, `df = 1`, `τMax = 1`, distinct UV-disk directions `(0, 0)`,
`(1/2, 0)`, `(0, 1/2)`, and unit initialization `α₀ = 1`, `HasFullBeamGain` is not universally
feasible while `algorithm1Iter` produces strictly feasible iterates converging to a valid objective
limit. -/
theorem intendedDomain_rainbowBF_witness :
    let Nx := 2
    let Ny := 2
    let M := 3
    let fc : ℝ := 14
    let df : ℝ := 1
    let τMax : ℝ := 1
    let uDes : Fin 3 → ℝ := ![0, 1 / 2, 0]
    let vDes : Fin 3 → ℝ := ![0, 0, 1 / 2]
    let α₀ : Fin 3 → ℂ := fun _ ↦ 1
    (∀ m, InUVDisk (uDes m) (vDes m)) ∧
      (∀ m, 0 < subcarrierFreq fc df M m) ∧
      (∃ u' v' : Fin 3 → ℝ, (∀ m, InUVDisk (u' m) (v' m)) ∧
        ¬ ∃ (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (α : Fin 3 → ℂ),
          HasFullBeamGain Nx Ny fc df M T Phi u' v' α) ∧
      (∀ t ≥ 1,
        let s := algorithm1Iter Nx Ny fc df M τMax uDes vDes α₀ t
        (∀ m, ‖s.1 m‖ = 1) ∧
          (∀ nx ny, s.2.1 nx ny ∈ Set.Icc 0 τMax) ∧
          (∀ nx ny, s.2.2 nx ny ∈ Set.Ico 0 (2 * Real.pi))) ∧
      ∃ L ≤ ((M * (Nx * Ny) : ℕ) : ℝ),
        Filter.Tendsto
          (fun t ↦
            let s := algorithm1Iter Nx Ny fc df M τMax uDes vDes α₀ t
            rainbowObjectiveF Nx Ny fc df M s.2.1 s.2.2 uDes vDes s.1)
          Filter.atTop (nhds L) := by
  dsimp only
  set uDes : Fin 3 → ℝ := ![0, 1 / 2, 0]
  set vDes : Fin 3 → ℝ := ![0, 0, 1 / 2]
  set α₀ : Fin 3 → ℂ := fun _ ↦ 1
  have hfc : (0 : ℝ) < 14 := by norm_num
  have hdf : (0 : ℝ) < 1 := by norm_num
  have hτ : (0 : ℝ) ≤ 1 := by norm_num
  have huv : ∀ m : Fin 3, InUVDisk (uDes m) (vDes m) := by
    intro m
    fin_cases m <;> (rw [inUVDisk_iff]; norm_num [uDes, vDes])
  have hfreq : ∀ m : Fin 3, 0 < subcarrierFreq 14 1 3 m :=
    fun m ↦ subcarrierFreq_pos hdf.le (by norm_num) m
  have hinfeas := exists_infeasible_desiredMapping (M := 3) (Nx := 2) (Ny := 2)
    le_rfl (by omega) (by omega) (Or.inl le_rfl) hfc hdf
  have hfeas : ∀ t ≥ 1,
      let s := algorithm1Iter 2 2 14 1 3 1 uDes vDes α₀ t
      (∀ m, ‖s.1 m‖ = 1) ∧
        (∀ nx ny, s.2.1 nx ny ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ nx ny, s.2.2 nx ny ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) :=
    fun t ht ↦ algorithm1Iter_feasible 2 2 14 1 3 hτ uDes vDes α₀ ht
  exact ⟨huv, hfreq, hinfeas, hfeas, algorithm1Iter_converges 2 2 14 1 3 hτ uDes vDes α₀⟩

/-- **Intended-domain witness for joint subcarrier and power allocation**: on a non-degenerate
`K = 2` user, `M = 2` subcarrier OFDMA system with `df = 1`, budgets `P = ![1, 1]`, and
diagonal-dominant positive SNRs `γ 0 = ![4, 1]`, `γ 1 = ![1, 4]`, the nonlinear program satisfies
MFCQ everywhere, Algorithm 2 (`greedyJSPA`) produces a discrete feasible allocation serving both
users (`activeUserRatio = 1`), and full power budgets `totalUtilizedPower = 2` are utilized. -/
theorem intendedDomain_jspa_witness :
    let K := 2
    let M := 2
    let df : ℝ := 1
    let P : Fin 2 → ℝ := ![1, 1]
    let γ : Fin 2 → Fin 2 → ℝ := fun k ↦ if k = 0 then ![4, 1] else ![1, 4]
    let B := greedyJSPABinary (by omega : 0 < K) γ P (Equiv.refl (Fin M))
    let p := greedyJSPAPower (by omega : 0 < K) γ P (Equiv.refl (Fin M))
    (∀ x, (jspaNonlinearProgram df γ P).HasMFCQ x) ∧
      DiscreteJSPAFeasible P B p ∧
      sSup {v : ℝ | ∃ B' p', DiscreteJSPAFeasible P B' p' ∧ v = jspaThroughput df γ B' p'} =
        sSup {v : ℝ | ∃ B' p', RelaxedJSPAFeasible P B' p' ∧ v = jspaThroughput df γ B' p'} ∧
      activeUserRatio (greedyJSPAAssign (by omega : 0 < K) γ P (Equiv.refl (Fin M))) = 1 ∧
      totalUtilizedPower p = 2 := by
  dsimp only
  set P : Fin 2 → ℝ := ![1, 1]
  set γ : Fin 2 → Fin 2 → ℝ := fun k ↦ if k = 0 then ![4, 1] else ![1, 4]
  have hK : 0 < (2 : ℕ) := by omega
  have hM : 0 < (2 : ℕ) := by omega
  have hdf : (0 : ℝ) < 1 := by norm_num
  have hP_pos : ∀ k : Fin 2, 0 < P k := by
    intro k
    fin_cases k <;> norm_num [P]
  have hγ_pos : ∀ k m : Fin 2, 0 < γ k m := by
    intro k m
    fin_cases k <;> fin_cases m <;> norm_num [γ]
  have hmfcq : ∀ x, (jspaNonlinearProgram 1 γ P).HasMFCQ x :=
    jspaNonlinearProgram_hasMFCQ hK hM 1 γ hP_pos
  have hdisc := greedyJSPA_discreteFeasible hK (fun k m ↦ (hγ_pos k m).le)
    (fun k ↦ (hP_pos k).le) (Equiv.refl (Fin 2))
  have hsup := sSup_discreteJSPA_eq_sSup_relaxedJSPA hK hdf.le
    (fun k m ↦ (hγ_pos k m).le) (fun k ↦ (hP_pos k).le)
  have hstep0 : greedySelectUser hK γ P (fun _ _ ↦ false) 0 = 0 := by
    refine greedySelectUser_eq_of_strictMax hK γ P (fun _ _ ↦ false) 0 0 fun k hk ↦ ?_
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one] at hk ⊢
    · exact absurd rfl hk
    · have hp0 : waterFillPower (γ 0) (fun m' ↦ false || decide (m' = 0)) (P 0) 0 = 1 := by
        simpa [P] using waterFillPower_singleton_eq (hγ_pos 0) 0 (hP_pos 0).le
      have hp1 : waterFillPower (γ 1) (fun m' ↦ false || decide (m' = 0)) (P 1) 0 = 1 := by
        simpa [P] using waterFillPower_singleton_eq (hγ_pos 1) 0 (hP_pos 1).le
      rw [hp0, hp1]
      norm_num [γ]
  have hassign0 : greedyJSPAAssign hK γ P (Equiv.refl (Fin 2)) 0 0 = true := by
    rw [greedyJSPAAssign_apply, greedyJSPAAssignPrefix_succ]
    simp only [Nat.lt_add_one, ↓reduceDIte, Equiv.refl_apply, greedyJSPAStep_apply,
      greedyJSPAAssignPrefix_succ, greedyJSPAAssignPrefix_zero, Nat.zero_lt_succ,
      Fin.zero_eta, Fin.mk_one, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, hstep0, decide_true]
  have hassign1 : greedyJSPAAssign hK γ P (Equiv.refl (Fin 2)) 1 1 = true := by
    have hstep1 : greedySelectUser hK γ P
        (greedyJSPAAssignPrefix hK γ P (Equiv.refl (Fin 2)) 1) 1 = 1 := by
      refine greedySelectUser_eq_of_strictMax hK γ P _ 1 1 fun k hk ↦ ?_
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one] at hk ⊢
      · have hact0 : (fun m' : Fin 2 ↦
            greedyJSPAAssignPrefix hK γ P (Equiv.refl (Fin 2)) 1 0 m' || decide (m' = 1)) =
            fun _ ↦ true := by
          ext m'
          fin_cases m' <;> simp only [Fin.zero_eta, Fin.mk_one]
          · simp [greedyJSPAAssignPrefix_succ, greedyJSPAStep_apply, hstep0]
          · simp
        have hact1 : (fun m' : Fin 2 ↦
            greedyJSPAAssignPrefix hK γ P (Equiv.refl (Fin 2)) 1 1 m' || decide (m' = 1)) =
            fun m' ↦ decide (m' = 1) := by
          ext m'
          fin_cases m' <;> simp only [Fin.zero_eta, Fin.mk_one]
          · simp [greedyJSPAAssignPrefix_succ, greedyJSPAStep_apply, hstep0]
          · simp
        rw [hact0, hact1]
        have hp1 : waterFillPower (γ 1) (fun m' ↦ decide (m' = 1)) (P 1) 1 = 1 := by
          simpa [P] using waterFillPower_singleton_eq (hγ_pos 1) 1 (hP_pos 1).le
        have hp0_le : waterFillPower (γ 0) (fun _ ↦ true) (P 0) 1 ≤ 1 := by
          have hsum := sum_waterFillPower_le (fun m ↦ (hγ_pos 0 m).le) (fun _ ↦ true) (hP_pos 0).le
          have hnn := waterFillPower_nonneg (γ 0) (fun _ ↦ true) (P 0) 0
          rw [Fin.sum_univ_two] at hsum
          have hP0 : P 0 = 1 := by simp [P]
          linarith
        have hγ01 : γ 0 1 = 1 := by simp [γ]
        have hγ11 : γ 1 1 = 4 := by simp [γ]
        rw [hp1, hγ01, hγ11]
        linarith
      · exact absurd rfl hk
    rw [greedyJSPAAssign_apply, greedyJSPAAssignPrefix_succ]
    simp only [Nat.lt_add_one, ↓reduceDIte, Equiv.refl_apply, greedyJSPAStep_apply,
      Fin.mk_one, ↓reduceIte, hstep1, decide_true]
  have hsurj : ∀ k : Fin 2, ∃ m : Fin 2,
      greedyJSPAAssign hK γ P (Equiv.refl (Fin 2)) k m = true := by
    intro k
    fin_cases k
    · exact ⟨0, hassign0⟩
    · exact ⟨1, hassign1⟩
  have hratio : activeUserRatio (greedyJSPAAssign hK γ P (Equiv.refl (Fin 2))) = 1 :=
    activeUserRatio_eq_one_of_surjective hK _ hsurj
  have hpower : totalUtilizedPower (greedyJSPAPower hK γ P (Equiv.refl (Fin 2))) = 2 := by
    rw [totalUtilizedPower_greedyJSPA hK hγ_pos (fun k ↦ (hP_pos k).le)]
    have huniv : (Finset.univ.filter fun k : Fin 2 ↦
        ∃ m : Fin 2, greedyJSPAAssign hK γ P (Equiv.refl (Fin 2)) k m = true) = Finset.univ :=
      Finset.filter_true_of_mem fun k _ ↦ hsurj k
    rw [huniv, Fin.sum_univ_two]
    norm_num [P]
  exact ⟨hmfcq, hdisc, hsup, hratio, hpower⟩

end Papers.arxiv_2512_18600

end
