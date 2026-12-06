module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianwei Hou, Yuanwei Liu, Arumugam
   Nallanathan, "On the Performance of Uplink Pinching Antenna Systems (PASS)", arXiv:2502.12365
   (v1), https://arxiv.org/abs/2502.12365. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Uplink Pinching Antenna System (PASS): Geometry, Channel, and Stochastic Model

This module formalizes the three-dimensional indoor room geometry, line-of-sight (LoS) free-space
and waveguide channel model, noise-normalized SNR parameterization, and uniform spatial floor
probability measures from Section II of Tianwei Hou, Yuanwei Liu, and Arumugam Nallanathan,
"On the Performance of Uplink Pinching Antenna Systems (PASS)" (`arXiv:2502.12365v1`).

## Main declarations

- `Papers.arxiv_2502_12365.apPoint`, `userPoint`, `paPoint`: points in `EuclideanSpace ℝ (Fin 3)`
  representing the access point `(0, 0, h)`, a floor user `(x_ui, y_ui, 0)`, and a pinching antenna
  `(x_li, 0, h)` along the ceiling waveguide.
- `Papers.arxiv_2502_12365.dist_userPoint_paPoint`: exact Euclidean distance formula
  `dist (userPoint x_u y_u) (paPoint x_l h) = √((x_l - x_u) ^ 2 + y_u ^ 2 + h ^ 2)` (eq. 2).
- `Papers.arxiv_2502_12365.losChannelGain`, `smallScalePhase`, `passChannel`: large-scale
  free-space path loss (eq. 1), composite free-space and waveguide phase shift (eq. 4), and LoS
  channel coefficient (eq. 5).
- `Papers.arxiv_2502_12365.channelGainConst`, `snr_eq_channelGainConst`: noise-normalized channel
  gain constant `γ = (c / (4 * π * f_c * σ)) ^ 2` (eq. 18) and single-PA SNR formula (eq. 25).
- `Papers.arxiv_2502_12365.floorCoordMeasure`, `floorAreaMeasure`: canonical uniform probability
  measures on `[0, D]` and `[0, D] × [0, D]` (eq. 3) with Bochner-to-interval-integral bridge
  lemmas.

## Source correspondence

Compiled source: `Perform_PA_LoS.tex` (`arXiv:2502.12365v1`,
Section II, equations `(1)`–`(5)` at `Perform_PA_LoS.tex:122-153`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_12365

open MeasureTheory Set

/-! ### Three-dimensional indoor PASS geometry -/

/-- Access point (AP) position `[0, 0, h]` at the corner of the ceiling in
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def apPoint (h : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 0, h]

theorem apPoint_def (h : ℝ) : apPoint h = WithLp.toLp 2 ![0, 0, h] := by
  unfold apPoint
  rfl

/-- User position `U_i = [x_{ui}, y_{ui}, 0]` on the indoor floor in
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def userPoint (x_u y_u : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x_u, y_u, 0]

theorem userPoint_def (x_u y_u : ℝ) : userPoint x_u y_u = WithLp.toLp 2 ![x_u, y_u, 0] := by
  unfold userPoint
  rfl

/-- Pinching antenna (PA) position `L_i = [x_{li}, 0, h]` along the ceiling waveguide in
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def paPoint (x_l h : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x_l, 0, h]

theorem paPoint_def (x_l h : ℝ) : paPoint x_l h = WithLp.toLp 2 ![x_l, 0, h] := by
  unfold paPoint
  rfl

/-- Indoor room containment `[0, D] × [0, D] × [0, h]`. -/
def inRoom (D h : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : Prop :=
  p 0 ∈ Icc 0 D ∧ p 1 ∈ Icc 0 D ∧ p 2 ∈ Icc 0 h

theorem inRoom_iff (D h : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    inRoom D h p ↔ p 0 ∈ Icc 0 D ∧ p 1 ∈ Icc 0 D ∧ p 2 ∈ Icc 0 h := by
  unfold inRoom
  rfl

/-- Floor deployment predicate: user coordinates `(x_u, y_u)` lie in `[0, D] × [0, D]`. -/
def onFloor (D : ℝ) (x_u y_u : ℝ) : Prop :=
  x_u ∈ Icc 0 D ∧ y_u ∈ Icc 0 D

theorem onFloor_iff (D x_u y_u : ℝ) :
    onFloor D x_u y_u ↔ x_u ∈ Icc 0 D ∧ y_u ∈ Icc 0 D := by
  unfold onFloor
  rfl

/-- Waveguide deployment predicate: PA coordinate `x_l` lies in `[0, D]`. -/
def onWaveguide (D : ℝ) (x_l : ℝ) : Prop :=
  x_l ∈ Icc 0 D

theorem onWaveguide_iff (D x_l : ℝ) : onWaveguide D x_l ↔ x_l ∈ Icc 0 D := by
  unfold onWaveguide
  rfl

theorem userPoint_inRoom {D h x_u y_u : ℝ} (hh : 0 ≤ h) (hu : onFloor D x_u y_u) :
    inRoom D h (userPoint x_u y_u) := by
  refine ⟨?_, ?_, ?_⟩
  · exact hu.1
  · exact hu.2
  · simp [userPoint, hh]

theorem paPoint_inRoom {D h x_l : ℝ} (hD : 0 ≤ D) (hh : 0 ≤ h) (hl : onWaveguide D x_l) :
    inRoom D h (paPoint x_l h) := by
  refine ⟨?_, ?_, ?_⟩
  · exact hl
  · simp [paPoint, hD]
  · simp [paPoint, hh]

/-- Squared Euclidean distance between user `U_i = [x_{ui}, y_{ui}, 0]` and PA
`L_i = [x_{li}, 0, h]` in `EuclideanSpace ℝ (Fin 3)`. -/
theorem dist_sq_userPoint_paPoint (x_u y_u x_l h : ℝ) :
    dist (userPoint x_u y_u) (paPoint x_l h) ^ 2 = (x_l - x_u) ^ 2 + y_u ^ 2 + h ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
  simp [userPoint, paPoint, Fin.sum_univ_three, Real.norm_eq_abs]
  ring

/-- Equation `(2)` (`Perform_PA_LoS.tex:126`): Euclidean distance
`‖U_i - L_i‖ = √((x_{li} - x_{ui}) ^ 2 + y_{ui} ^ 2 + h ^ 2)`. -/
theorem dist_userPoint_paPoint (x_u y_u x_l h : ℝ) :
    dist (userPoint x_u y_u) (paPoint x_l h) = Real.sqrt ((x_l - x_u) ^ 2 + y_u ^ 2 + h ^ 2) := by
  rw [← dist_sq_userPoint_paPoint, Real.sqrt_sq dist_nonneg]

/-- Reference distance `d_0 = ‖U_i - L_{i,0}‖ = √(y_{ui} ^ 2 + h ^ 2)` when `x_{li,0} = x_{ui}`
(Equation `(19)`, `Perform_PA_LoS.tex:320`). -/
theorem dist_userPoint_paPoint_aligned (x_u y_u h : ℝ) :
    dist (userPoint x_u y_u) (paPoint x_u h) = Real.sqrt (y_u ^ 2 + h ^ 2) := by
  rw [dist_userPoint_paPoint]
  ring_nf

/-- Distance `‖U_i - L‖ = √((D / 2 - x_{ui}) ^ 2 + y_{ui} ^ 2 + h ^ 2)` to a central PA at
`L = [D / 2, 0, h]` (Equation `(33)`, `Perform_PA_LoS.tex:484`). -/
theorem dist_userPoint_paPoint_center (D x_u y_u h : ℝ) :
    dist (userPoint x_u y_u) (paPoint (D / 2) h) =
      Real.sqrt ((D / 2 - x_u) ^ 2 + y_u ^ 2 + h ^ 2) := by
  rw [dist_userPoint_paPoint]

/-- Positive lower bound `h ≤ ‖U_i - L_i‖` for `0 ≤ h`. -/
theorem le_dist_userPoint_paPoint {h : ℝ} (hh : 0 ≤ h) (x_u y_u x_l : ℝ) :
    h ≤ dist (userPoint x_u y_u) (paPoint x_l h) := by
  calc
    h = Real.sqrt (h ^ 2) := (Real.sqrt_sq hh).symm
    _ ≤ Real.sqrt ((x_l - x_u) ^ 2 + y_u ^ 2 + h ^ 2) := by
      apply Real.sqrt_le_sqrt
      nlinarith [sq_nonneg (x_l - x_u), sq_nonneg y_u]
    _ = dist (userPoint x_u y_u) (paPoint x_l h) := (dist_userPoint_paPoint x_u y_u x_l h).symm

/-! ### Large-scale and small-scale LoS channel model -/

/-- Equation `(1)` (`Perform_PA_LoS.tex:122`):
large-scale LoS free-space path gain `c / (4 * π * f_c * d)`. -/
noncomputable def losChannelGain (c f_c d : ℝ) : ℝ :=
  c / (4 * Real.pi * f_c * d)

theorem losChannelGain_def (c f_c d : ℝ) :
    losChannelGain c f_c d = c / (4 * Real.pi * f_c * d) := by
  unfold losChannelGain
  rfl

/-- Equation `(4)` (`Perform_PA_LoS.tex:140`): combined free-space and waveguide phase
factor `exp (-I * 2 * π * (d + x) / λ)`. -/
noncomputable def smallScalePhase (lam d x : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (2 * Real.pi * (d + x) / lam))

theorem smallScalePhase_def (lam d x : ℝ) :
    smallScalePhase lam d x = Complex.exp (-Complex.I * (2 * Real.pi * (d + x) / lam)) := by
  unfold smallScalePhase
  rfl

/-- Factorization identity in Equation `(4)` (`Perform_PA_LoS.tex:140`): product of free-space
phase shift and waveguide phase shift equals `smallScalePhase lam d x`. -/
theorem smallScalePhase_eq_mul {lam : ℝ} (hlam : lam ≠ 0) (d x : ℝ) :
    Complex.exp (-Complex.I * (2 * Real.pi * d / lam)) *
      Complex.exp (-Complex.I * (2 * Real.pi * x / lam)) = smallScalePhase lam d x := by
  rw [← Complex.exp_add, smallScalePhase_def]
  congr 1
  field_simp [hlam]
  ring

/-- Unit modulus of the small-scale phase factor. -/
theorem norm_smallScalePhase (lam d x : ℝ) : ‖smallScalePhase lam d x‖ = 1 := by
  rw [smallScalePhase_def]
  have harg : (-Complex.I * (2 * Real.pi * (d + x) / lam) : ℂ) =
      (-(2 * Real.pi * (d + x) / lam) : ℝ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Equation `(5)` (`Perform_PA_LoS.tex:151`): composite LoS channel coefficient
`(c / (4 * π * f_c * d)) * exp (-I * 2 * π * (d + x) / λ)`. -/
noncomputable def passChannel (c f_c lam d x : ℝ) : ℂ :=
  (losChannelGain c f_c d : ℂ) * smallScalePhase lam d x

theorem passChannel_def (c f_c lam d x : ℝ) :
    passChannel c f_c lam d x = (losChannelGain c f_c d : ℂ) * smallScalePhase lam d x := by
  unfold passChannel
  rfl

theorem norm_passChannel {c f_c d : ℝ} (hc : 0 ≤ c) (hf : 0 ≤ f_c) (hd : 0 ≤ d) (lam x : ℝ) :
    ‖passChannel c f_c lam d x‖ = losChannelGain c f_c d := by
  rw [passChannel, norm_mul, Complex.norm_real, Real.norm_of_nonneg, norm_smallScalePhase, mul_one]
  rw [losChannelGain_def]
  positivity

/-- Equation `(18)` (`Perform_PA_LoS.tex:314`):
noise-normalized channel gain constant `γ = (c / (4 * π * f_c * σ)) ^ 2`. -/
noncomputable def channelGainConst (c f_c sigma : ℝ) : ℝ :=
  (c / (4 * Real.pi * f_c * sigma)) ^ 2

theorem channelGainConst_def (c f_c sigma : ℝ) :
    channelGainConst c f_c sigma = (c / (4 * Real.pi * f_c * sigma)) ^ 2 := by
  unfold channelGainConst
  rfl

theorem channelGainConst_nonneg (c f_c sigma : ℝ) : 0 ≤ channelGainConst c f_c sigma := by
  rw [channelGainConst_def]
  exact sq_nonneg _

theorem channelGainConst_pos {c f_c sigma : ℝ} (hc : 0 < c) (hf : 0 < f_c) (hs : 0 < sigma) :
    0 < channelGainConst c f_c sigma := by
  rw [channelGainConst_def]
  positivity

/-- Single-PA received SNR identity (cf. Equation `(25)`, `Perform_PA_LoS.tex:387`):
`‖passChannel c f_c lam d x‖ ^ 2 * P / σ ^ 2 = channelGainConst c f_c sigma * P / d ^ 2`. -/
theorem snr_eq_channelGainConst {c f_c d sigma : ℝ} (hc : 0 ≤ c) (hf : 0 ≤ f_c) (hd : d ≠ 0)
    (hd0 : 0 ≤ d) (hs : sigma ≠ 0) (lam x P : ℝ) :
    ‖passChannel c f_c lam d x‖ ^ 2 * P / sigma ^ 2 = channelGainConst c f_c sigma * P / d ^ 2 := by
  rw [norm_passChannel hc hf hd0, losChannelGain_def, channelGainConst_def]
  field_simp [hd, hs]

/-! ### Uniform spatial floor probability measures -/

/-- Canonical uniform probability measure on `[0, D]` for a single user coordinate
(Equation `(3)`, `Perform_PA_LoS.tex:132`). -/
noncomputable def floorCoordMeasure (D : ℝ) : Measure ℝ :=
  ENNReal.ofReal D⁻¹ • volume.restrict (Icc 0 D)

theorem floorCoordMeasure_def (D : ℝ) :
    floorCoordMeasure D = ENNReal.ofReal D⁻¹ • volume.restrict (Icc 0 D) := by
  unfold floorCoordMeasure
  rfl

/-- Canonical uniform probability measure on `[0, D] × [0, D]` for two-dimensional floor
user locations (Equation `(3)`, `Perform_PA_LoS.tex:132`). -/
noncomputable def floorAreaMeasure (D : ℝ) : Measure (ℝ × ℝ) :=
  ENNReal.ofReal (D ^ 2)⁻¹ • volume.restrict (Icc 0 D ×ˢ Icc 0 D)

theorem floorAreaMeasure_def (D : ℝ) :
    floorAreaMeasure D = ENNReal.ofReal (D ^ 2)⁻¹ • volume.restrict (Icc 0 D ×ˢ Icc 0 D) := by
  unfold floorAreaMeasure
  rfl

theorem isProbabilityMeasure_floorCoordMeasure {D : ℝ} (hD : 0 < D) :
    IsProbabilityMeasure (floorCoordMeasure D) := by
  refine ⟨?_⟩
  rw [floorCoordMeasure, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (inv_nonneg.mpr hD.le),
    inv_mul_cancel₀ hD.ne', ENNReal.ofReal_one]

theorem isProbabilityMeasure_floorAreaMeasure {D : ℝ} (hD : 0 < D) :
    IsProbabilityMeasure (floorAreaMeasure D) := by
  refine ⟨?_⟩
  rw [floorAreaMeasure, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  have hmul : (D ^ 2)⁻¹ * (D * D) = 1 := by field_simp [hD.ne']
  rw [hmul, ENNReal.ofReal_one]

/-- Expectation with respect to `floorCoordMeasure D` equals `(1 / D) * ∫ y in 0..D, f y`. -/
theorem integral_floorCoordMeasure {D : ℝ} (hD : 0 < D) (f : ℝ → ℝ) :
    ∫ y, f y ∂floorCoordMeasure D = D⁻¹ * ∫ y in (0 : ℝ)..D, f y := by
  rw [floorCoordMeasure, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hD.le),
    smul_eq_mul, intervalIntegral.integral_of_le hD.le, Measure.restrict_congr_set Ioc_ae_eq_Icc]

/-- Expectation with respect to `floorAreaMeasure D` equals
`(D ^ 2)⁻¹ * ∫ p in Ioc 0 D ×ˢ Ioc 0 D, f p`. -/
theorem integral_floorAreaMeasure {D : ℝ} (hD : 0 < D) (f : ℝ × ℝ → ℝ) :
    ∫ p, f p ∂floorAreaMeasure D = (D ^ 2)⁻¹ * ∫ p in Ioc 0 D ×ˢ Ioc 0 D, f p := by
  have h1 : volume.restrict (Icc (0 : ℝ) D) = volume.restrict (Ioc (0 : ℝ) D) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
  have hres : volume.restrict (Icc (0 : ℝ) D ×ˢ Icc (0 : ℝ) D) =
      volume.restrict (Ioc (0 : ℝ) D ×ˢ Ioc (0 : ℝ) D) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict, h1]
  rw [floorAreaMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    hres]

end Papers.arxiv_2502_12365
