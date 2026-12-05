module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonidas Mindrinos, Nikolaos Pallikarakis,
   Nikolaos L Tsitsas, "Inverse Electromagnetic Scattering for Doubly-Connected Cylinders using
   Convolutional Neural Networks", arXiv:2511.20681v2, https://arxiv.org/abs/2511.20681v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Electromagnetism.Basic
public import PaperLib.NumericalAnalysis.BoundaryElement.PlanarKernel
public import PaperLib.NumericalAnalysis.CircularConvolution

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Domain Geometry, Scattering Regimes, and Circular CNN Specifications for Inverse Scattering

Foundational definitions, parameterizations, cylindrical domain geometry, physical scattering
regimes, and circular convolutional neural network specifications for inverse electromagnetic
scattering by doubly-connected impedance-coated magneto-dielectric cylinders.

## Main declarations

* **Paper geometry constants and angular grids** (Section 2.2):
  `Papers.arxiv_2511_20681.exteriorCircleRadius`, `Papers.arxiv_2511_20681.boundaryGridCount`,
  `Papers.arxiv_2511_20681.denseFarFieldCount`, `Papers.arxiv_2511_20681.sparseFarFieldCount`,
  `Papers.arxiv_2511_20681.paperStarModeCount`, `Papers.arxiv_2511_20681.equidistantAngle`,
  `Papers.arxiv_2511_20681.unitDir2D`, `Papers.arxiv_2511_20681.isClosedCurve_radialShift`,
  `Papers.arxiv_2511_20681.exteriorCircle`.
* **Obstacle classes and verbatim boundary curves**:
  `Papers.arxiv_2511_20681.ObstacleClass`, `Papers.arxiv_2511_20681.classCount`,
  `Papers.arxiv_2511_20681.classIndex`, `Papers.arxiv_2511_20681.ofClassIndex`,
  `Papers.arxiv_2511_20681.PeanutParams`, `Papers.arxiv_2511_20681.peanutRadial`,
  `Papers.arxiv_2511_20681.peanutCurve`, `Papers.arxiv_2511_20681.peanutParamVec`,
  `Papers.arxiv_2511_20681.KiteParams`, `Papers.arxiv_2511_20681.kiteCurve`,
  `Papers.arxiv_2511_20681.kiteParamVec`, `Papers.arxiv_2511_20681.kiteCurve_param_shift`,
  `Papers.arxiv_2511_20681.StarParams`, `Papers.arxiv_2511_20681.starRadial`,
  `Papers.arxiv_2511_20681.starCurve`, `Papers.arxiv_2511_20681.starParamVecFixedLam`,
  `starParamVecVarLam`, `starCurve_param_shift_beta`.
* **Three-dimensional cylindrical domains and normals** (Section 2.1):
  `Papers.arxiv_2511_20681.extrudeZ`, `Papers.arxiv_2511_20681.cylinderSurface`,
  `Papers.arxiv_2511_20681.disjoint_cylinderSurface_of_norm_lt`,
  `Papers.arxiv_2511_20681.diskOpen2D`, `Papers.arxiv_2511_20681.exteriorDomain2D`,
  `Papers.arxiv_2511_20681.annulus2D`, `Papers.arxiv_2511_20681.liftNormal3D`.
* **Physical scattering regime** (Sections 2.1--2.2):
  `Papers.arxiv_2511_20681.ScatteringRegime`, `Papers.arxiv_2511_20681.IsPhysicalRegime`,
  `Papers.arxiv_2511_20681.paperRegime`, `Papers.arxiv_2511_20681.paperImpedanceLow`,
  `Papers.arxiv_2511_20681.paperImpedanceHigh`, `Papers.arxiv_2511_20681.paperFixedImpedance`,
  `Papers.arxiv_2511_20681.axialWavenumber`, `Papers.arxiv_2511_20681.extWavenumberSq`,
  `Papers.arxiv_2511_20681.extWavenumber`, `Papers.arxiv_2511_20681.intWavenumberSq`.
* **Circular CNN, MLP, task, confusion, and metric specifications** (Sections 3--4, Appendix A):
  `Papers.arxiv_2511_20681.ConvLayerSpec`, `Papers.arxiv_2511_20681.convSeqOutTime`,
  `Papers.arxiv_2511_20681.convSeqOutChannels`, `Papers.arxiv_2511_20681.ConvStack`,
  `Papers.arxiv_2511_20681.DenseLayerSpec`, `Papers.arxiv_2511_20681.denseSeqOutDim`,
  `Papers.arxiv_2511_20681.DenseHiddenParams`, `Papers.arxiv_2511_20681.DenseStack`,
  `Papers.arxiv_2511_20681.DropoutMasks`, `Papers.arxiv_2511_20681.BottleneckWeights`,
  `Papers.arxiv_2511_20681.CircularCNNSpec`, `Papers.arxiv_2511_20681.CircularCNNWeights`,
  `Papers.arxiv_2511_20681.NetworkRunMode`, `Papers.arxiv_2511_20681.ConfusionCounts`,
  `Papers.arxiv_2511_20681.ExperimentTaskSpec`, `Papers.arxiv_2511_20681.SplitMetricsRow`,
  `Papers.arxiv_2511_20681.NoiseMetricsRow`.

## Source correspondence

Corresponds to `main_v2.tex`:
* Section 2.1 (`sec_formulation`): `extrudeZ`, `cylinderSurface`, `diskOpen2D`,
  `exteriorDomain2D`, `annulus2D`, `liftNormal3D`, `ScatteringRegime`, `IsPhysicalRegime`.
* Section 2.2 (`direct`, Eqs. (4)--(6)):
  `exteriorCircleRadius`, `boundaryGridCount`, `denseFarFieldCount`, `sparseFarFieldCount`,
  `paperStarModeCount`, `equidistantAngle`, `unitDir2D`, `exteriorCircle`, `ObstacleClass`,
  `PeanutParams`, `peanutRadial`, `peanutCurve`, `KiteParams`, `kiteCurve`, `StarParams`,
  `starRadial`, `starCurve`, `paperRegime`, `paperImpedanceLow`, `paperImpedanceHigh`,
  `paperFixedImpedance`, `axialWavenumber`, `extWavenumberSq`, `extWavenumber`, `intWavenumberSq`.
* Sections 3.1--3.5 (`CNNmeth`):
  `ConvLayerSpec`, `convSeqOutTime`, `convSeqOutChannels`, `ConvStack`, `DenseLayerSpec`,
  `denseSeqOutDim`, `DenseHiddenParams`, `DenseStack`, `DropoutMasks`, `BottleneckWeights`,
  `CircularCNNSpec`, `CircularCNNWeights`, `NetworkRunMode`.
* Section 4 and Appendix A (`inverse`, `A`):
  `peanutParamVec`, `kiteParamVec`, `starParamVecFixedLam`, `starParamVecVarLam`,
  `ConfusionCounts`, `ExperimentTaskSpec`, `SplitMetricsRow`, `NoiseMetricsRow`.
-/

@[expose] public section

namespace Papers.arxiv_2511_20681

/-! ### Section 1: Paper Geometry Constants and Angular Grids -/

section GeometryAndGrids

/-- Radius `0.8` of the known exterior circular boundary `\partial\Omega_0`. -/
def exteriorCircleRadius : ℝ := 0.8

/-- Definitional expansion of `exteriorCircleRadius`. -/
lemma exteriorCircleRadius_def : exteriorCircleRadius = 0.8 := rfl

/-- Exact rational value `4 / 5` of `exteriorCircleRadius`. -/
theorem exteriorCircleRadius_eq_four_fifths : exteriorCircleRadius = 4 / 5 := by
  rw [exteriorCircleRadius_def]
  norm_num

/-- Strict positivity of `exteriorCircleRadius`. -/
theorem exteriorCircleRadius_pos : 0 < exteriorCircleRadius := by
  rw [exteriorCircleRadius_eq_four_fifths]
  norm_num

/-- Number of equidistant boundary grid points `\mathcal{T} = 128`. -/
def boundaryGridCount : ℕ := 128

/-- Definitional expansion of `boundaryGridCount`. -/
lemma boundaryGridCount_def : boundaryGridCount = 128 := rfl

/-- Strict positivity of `boundaryGridCount`. -/
theorem boundaryGridCount_pos : 0 < boundaryGridCount := by
  rw [boundaryGridCount_def]
  norm_num

/-- Number of dense far-field measurement angles `T_0 = 128`. -/
def denseFarFieldCount : ℕ := 128

/-- Definitional expansion of `denseFarFieldCount`. -/
lemma denseFarFieldCount_def : denseFarFieldCount = 128 := rfl

/-- Strict positivity of `denseFarFieldCount`. -/
theorem denseFarFieldCount_pos : 0 < denseFarFieldCount := by
  rw [denseFarFieldCount_def]
  norm_num

/-- Number of sparse far-field measurement angles `T_0 = 32`. -/
def sparseFarFieldCount : ℕ := 32

/-- Definitional expansion of `sparseFarFieldCount`. -/
lemma sparseFarFieldCount_def : sparseFarFieldCount = 32 := rfl

/-- Strict positivity of `sparseFarFieldCount`. -/
theorem sparseFarFieldCount_pos : 0 < sparseFarFieldCount := by
  rw [sparseFarFieldCount_def]
  norm_num

/-- Number of Fourier-type modes `Q = 5` used for star-shaped obstacles in the paper. -/
def paperStarModeCount : ℕ := 5

/-- Definitional expansion of `paperStarModeCount`. -/
lemma paperStarModeCount_def : paperStarModeCount = 5 := rfl

/-- Strict positivity of `paperStarModeCount`. -/
theorem paperStarModeCount_pos : 0 < paperStarModeCount := by
  rw [paperStarModeCount_def]
  norm_num

/-- Equidistant angular grid point `2 * π * k / N` on `[0, 2π)` for `k : Fin N`. -/
noncomputable def equidistantAngle (N : ℕ) (k : Fin N) : ℝ :=
  2 * Real.pi * (k.1 : ℝ) / (N : ℝ)

/-- Definitional expansion of `equidistantAngle`. -/
lemma equidistantAngle_def (N : ℕ) (k : Fin N) :
    equidistantAngle N k = 2 * Real.pi * (k.1 : ℝ) / (N : ℝ) := rfl

@[simp, grind =]
lemma equidistantAngle_apply (N : ℕ) (k : Fin N) :
    equidistantAngle N k = 2 * Real.pi * (k.1 : ℝ) / (N : ℝ) := rfl

/-- Every equidistant angle is nonnegative. -/
theorem equidistantAngle_nonneg (N : ℕ) (k : Fin N) : 0 ≤ equidistantAngle N k := by
  rw [equidistantAngle_def]
  positivity

/-- For `0 < N`, every equidistant angle lies strictly below `2 * π`. -/
theorem equidistantAngle_lt_two_pi {N : ℕ} (hN : 0 < N) (k : Fin N) :
    equidistantAngle N k < 2 * Real.pi := by
  rw [equidistantAngle_def]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hk_lt : (k.1 : ℝ) < (N : ℝ) := Nat.cast_lt.mpr k.2
  rw [div_lt_iff₀ hN_pos]
  nlinarith [Real.pi_pos]

/-- The initial equidistant grid angle `k = 0` vanishes whenever `NeZero N`. -/
theorem equidistantAngle_zero (N : ℕ) [NeZero N] : equidistantAngle N 0 = 0 := by
  simp

/-- The equidistant angle map `k ↦ 2 * π * k / N` is strictly increasing on `Fin N`. -/
theorem strictMono_equidistantAngle (N : ℕ) : StrictMono (equidistantAngle N) := by
  intro a b hab
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr a.pos
  have hab_real : (a.1 : ℝ) < (b.1 : ℝ) := Nat.cast_lt.mpr hab
  rw [equidistantAngle_def, equidistantAngle_def]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hab_real Real.two_pi_pos) hN_pos

/-- Unit planar direction `(cos φ, sin φ)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def unitDir2D (φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos φ, Real.sin φ]

/-- Definitional expansion of `unitDir2D`. -/
lemma unitDir2D_def (φ : ℝ) : unitDir2D φ = !₂[Real.cos φ, Real.sin φ] := rfl

@[simp, grind =]
lemma unitDir2D_apply_zero (φ : ℝ) : unitDir2D φ 0 = Real.cos φ := rfl

@[simp, grind =]
lemma unitDir2D_apply_one (φ : ℝ) : unitDir2D φ 1 = Real.sin φ := rfl

/-- `unitDir2D φ` has unit Euclidean norm for every angle `φ`. -/
theorem norm_unitDir2D (φ : ℝ) : ‖unitDir2D φ‖ = 1 := by
  have hsq : ‖unitDir2D φ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.cos_sq_add_sin_sq]
  have hnn : 0 ≤ ‖unitDir2D φ‖ := norm_nonneg _
  nlinarith

/-- `unitDir2D` is continuous on `ℝ`. -/
theorem continuous_unitDir2D : Continuous unitDir2D :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i
    · exact Real.continuous_cos
    · exact Real.continuous_sin)

/-- `unitDir2D` takes equal values at `0` and `2 * π`. -/
lemma unitDir2D_zero_eq_two_pi : unitDir2D 0 = unitDir2D (2 * Real.pi) := by
  ext i
  fin_cases i <;> simp

/-- `unitDir2D` is injective on the half-open interval `[0, 2π)`. -/
theorem unitDir2D_injOn_Ico : Set.InjOn unitDir2D (Set.Ico 0 (2 * Real.pi)) := by
  intro s hs t ht hst
  have hcos : Real.cos s = Real.cos t := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hst
  have hsin : Real.sin s = Real.sin t := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hst
  have hexp :
      Complex.exp (Complex.ofReal s * Complex.I) =
        Complex.exp (Complex.ofReal t * Complex.I) := by
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, hcos]
    · rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, hsin]
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  rcases hexp with ⟨k, hk⟩
  have hk_im := congrArg Complex.im hk
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, sub_zero, Complex.add_im,
    Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at hk_im
  have hst_k : s = t + (k : ℝ) * (2 * Real.pi) := by linarith
  have hk_lt : (k : ℝ) < 1 := by
    nlinarith [hs.2, ht.1, Real.pi_pos]
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by
    nlinarith [hs.1, ht.2, Real.pi_pos]
  have hk_int_lt : k < 1 := by exact_mod_cast hk_lt
  have hk_int_gt : -1 < k := by exact_mod_cast hk_gt
  have hk0 : k = 0 := by omega
  subst hk0
  simpa using hst_k

/-- Any continuous, periodic, strictly positive radial function `ρ` on `[0, 2π]` shifted by `x0`
defines a simple closed Jordan curve on `[0, 2π]`. -/
theorem isClosedCurve_radialShift {ρ : ℝ → ℝ} (x0 : EuclideanSpace ℝ (Fin 2))
    (hcont : ContinuousOn ρ (Set.Icc 0 (2 * Real.pi)))
    (hper : ρ 0 = ρ (2 * Real.pi))
    (hpos : ∀ τ ∈ Set.Icc 0 (2 * Real.pi), 0 < ρ τ) :
    BoundaryElement.IsClosedCurve (fun τ ↦ ρ τ • unitDir2D τ + x0) 0 (2 * Real.pi) := by
  rw [BoundaryElement.isClosedCurve_iff]
  refine ⟨Real.two_pi_pos, ?_, ?_, ?_⟩
  · exact (hcont.smul continuous_unitDir2D.continuousOn).add continuousOn_const
  · rw [hper, unitDir2D_zero_eq_two_pi]
  · intro s hs t ht hst
    have hsmul : ρ s • unitDir2D s = ρ t • unitDir2D t := add_right_cancel hst
    have hs_pos : 0 < ρ s := hpos s (Set.Ico_subset_Icc_self hs)
    have ht_pos : 0 < ρ t := hpos t (Set.Ico_subset_Icc_self ht)
    have hnorm := congrArg norm hsmul
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hs_pos.le, Real.norm_of_nonneg ht_pos.le,
      norm_unitDir2D, norm_unitDir2D, mul_one, mul_one] at hnorm
    rw [hnorm] at hsmul
    have hdir : unitDir2D s = unitDir2D t := smul_right_injective _ ht_pos.ne' hsmul
    exact unitDir2D_injOn_Ico hs ht hdir

/-- Parametrization of the known exterior circular boundary `\partial\Omega_0` of radius `0.8`. -/
noncomputable def exteriorCircle (τ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  exteriorCircleRadius • unitDir2D τ

/-- Definitional expansion of `exteriorCircle`. -/
lemma exteriorCircle_def (τ : ℝ) :
    exteriorCircle τ = exteriorCircleRadius • unitDir2D τ := rfl

@[simp, grind =]
lemma exteriorCircle_apply_zero (τ : ℝ) :
    exteriorCircle τ 0 = exteriorCircleRadius * Real.cos τ := rfl

@[simp, grind =]
lemma exteriorCircle_apply_one (τ : ℝ) :
    exteriorCircle τ 1 = exteriorCircleRadius * Real.sin τ := rfl

/-- Every point on `exteriorCircle` has Euclidean norm equal to `exteriorCircleRadius`. -/
theorem norm_exteriorCircle (τ : ℝ) : ‖exteriorCircle τ‖ = exteriorCircleRadius := by
  rw [exteriorCircle_def, norm_smul, Real.norm_of_nonneg exteriorCircleRadius_pos.le,
    norm_unitDir2D, mul_one]

/-- `exteriorCircle` is a simple closed curve on `[0, 2π]`. -/
theorem isClosedCurve_exteriorCircle :
    BoundaryElement.IsClosedCurve exteriorCircle 0 (2 * Real.pi) := by
  have heq : exteriorCircle = fun τ ↦ exteriorCircleRadius • unitDir2D τ + 0 := by
    ext τ i
    simp [exteriorCircle_def]
  rw [heq]
  exact isClosedCurve_radialShift 0 continuousOn_const rfl fun _ _ ↦ exteriorCircleRadius_pos

end GeometryAndGrids

/-! ### Section 2: Obstacle Classes and Verbatim Boundary Curves -/

section ObstacleCurves

/-- The three cross-sectional impedance obstacle shape categories studied in the paper. -/
inductive ObstacleClass
  | peanut
  | kite
  | star
  deriving DecidableEq

/-- Number of obstacle classes `K_cls = 3`. -/
def classCount : ℕ := 3

/-- Definitional expansion of `classCount`. -/
lemma classCount_def : classCount = 3 := rfl

/-- Canonical 0-based index encoding `ObstacleClass → Fin 3`. -/
def classIndex : ObstacleClass → Fin 3
  | .peanut => 0
  | .kite => 1
  | .star => 2

/-- Inverse decoding `Fin 3 → ObstacleClass`. -/
def ofClassIndex : Fin 3 → ObstacleClass
  | ⟨0, _⟩ => .peanut
  | ⟨1, _⟩ => .kite
  | ⟨2, _⟩ => .star

@[simp, grind =]
theorem ofClassIndex_classIndex (c : ObstacleClass) : ofClassIndex (classIndex c) = c := by
  cases c <;> rfl

@[simp, grind =]
theorem classIndex_ofClassIndex (i : Fin 3) : classIndex (ofClassIndex i) = i := by
  fin_cases i <;> rfl

instance : Fintype ObstacleClass :=
  Fintype.ofEquiv (Fin 3)
    ⟨ofClassIndex, classIndex, classIndex_ofClassIndex, ofClassIndex_classIndex⟩

/-- Cardinality of `ObstacleClass` equals `classCount`. -/
theorem card_obstacleClass : Fintype.card ObstacleClass = classCount := by
  rw [Fintype.card_congr
    ⟨classIndex, ofClassIndex, ofClassIndex_classIndex, classIndex_ofClassIndex⟩,
    Fintype.card_fin, classCount_def]

/-- Parameters `(α, β, x₀, y₀, λ)` of a peanut-shaped impedance obstacle. -/
@[ext]
structure PeanutParams where
  /-- Horizontal squared semi-axis parameter `α`. -/
  alpha : ℝ
  /-- Vertical squared semi-axis parameter `β`. -/
  beta : ℝ
  /-- Horizontal center coordinate `x₀`. -/
  x0 : ℝ
  /-- Vertical center coordinate `y₀`. -/
  y0 : ℝ
  /-- Constant boundary impedance `λ`. -/
  lam : ℝ

/-- Radial function `ρ(τ) = √(α cos² τ + β sin² τ)` for a peanut-shaped boundary. -/
noncomputable def peanutRadial (p : PeanutParams) (τ : ℝ) : ℝ :=
  Real.sqrt (p.alpha * Real.cos τ ^ 2 + p.beta * Real.sin τ ^ 2)

/-- Definitional expansion of `peanutRadial`. -/
lemma peanutRadial_def (p : PeanutParams) (τ : ℝ) :
    peanutRadial p τ = Real.sqrt (p.alpha * Real.cos τ ^ 2 + p.beta * Real.sin τ ^ 2) := rfl

@[simp, grind =]
lemma peanutRadial_apply (p : PeanutParams) (τ : ℝ) :
    peanutRadial p τ = Real.sqrt (p.alpha * Real.cos τ ^ 2 + p.beta * Real.sin τ ^ 2) := rfl

/-- Parametrized peanut-shaped boundary curve `ρ(τ)(cos τ, sin τ) + (x₀, y₀)`. -/
noncomputable def peanutCurve (p : PeanutParams) (τ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  peanutRadial p τ • unitDir2D τ + !₂[p.x0, p.y0]

/-- Definitional expansion of `peanutCurve`. -/
lemma peanutCurve_def (p : PeanutParams) (τ : ℝ) :
    peanutCurve p τ = peanutRadial p τ • unitDir2D τ + !₂[p.x0, p.y0] := rfl

@[simp, grind =]
lemma peanutCurve_apply_zero (p : PeanutParams) (τ : ℝ) :
    peanutCurve p τ 0 = peanutRadial p τ * Real.cos τ + p.x0 := rfl

@[simp, grind =]
lemma peanutCurve_apply_one (p : PeanutParams) (τ : ℝ) :
    peanutCurve p τ 1 = peanutRadial p τ * Real.sin τ + p.y0 := rfl

/-- Five-dimensional parameter vector `(α, β, x₀, y₀, λ)` for peanut regression. -/
def peanutParamVec (p : PeanutParams) : Fin 5 → ℝ :=
  ![p.alpha, p.beta, p.x0, p.y0, p.lam]

/-- Definitional expansion of `peanutParamVec`. -/
lemma peanutParamVec_def (p : PeanutParams) :
    peanutParamVec p = ![p.alpha, p.beta, p.x0, p.y0, p.lam] := rfl

@[simp, grind =]
lemma peanutParamVec_apply (p : PeanutParams) (i : Fin 5) :
    peanutParamVec p i = ![p.alpha, p.beta, p.x0, p.y0, p.lam] i := rfl

/-- For `0 < α` and `0 < β`, `peanutRadial p τ` is strictly positive everywhere. -/
theorem peanutRadial_pos {p : PeanutParams} (hα : 0 < p.alpha) (hβ : 0 < p.beta) (τ : ℝ) :
    0 < peanutRadial p τ := by
  rw [peanutRadial_def, Real.sqrt_pos]
  have hm : 0 < min p.alpha p.beta := lt_min hα hβ
  have h1 : min p.alpha p.beta * Real.cos τ ^ 2 ≤ p.alpha * Real.cos τ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  have h2 : min p.alpha p.beta * Real.sin τ ^ 2 ≤ p.beta * Real.sin τ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  have hsum : min p.alpha p.beta * (Real.cos τ ^ 2 + Real.sin τ ^ 2) ≤
      p.alpha * Real.cos τ ^ 2 + p.beta * Real.sin τ ^ 2 := by
    linarith
  rw [Real.cos_sq_add_sin_sq, mul_one] at hsum
  exact lt_of_lt_of_le hm hsum

/-- For `0 < α` and `0 < β`, `peanutCurve p` is a simple closed curve on `[0, 2π]`. -/
theorem isClosedCurve_peanutCurve {p : PeanutParams} (hα : 0 < p.alpha) (hβ : 0 < p.beta) :
    BoundaryElement.IsClosedCurve (peanutCurve p) 0 (2 * Real.pi) := by
  have heq : peanutCurve p = fun τ ↦ peanutRadial p τ • unitDir2D τ + !₂[p.x0, p.y0] := rfl
  rw [heq]
  refine isClosedCurve_radialShift !₂[p.x0, p.y0] ?_ ?_ fun τ _ ↦ peanutRadial_pos hα hβ τ
  · refine Continuous.continuousOn ?_
    exact Real.continuous_sqrt.comp
      ((continuous_const.mul (Real.continuous_cos.pow 2)).add
        (continuous_const.mul (Real.continuous_sin.pow 2)))
  · simp

/-- Sufficient norm containment bound placing `peanutCurve p τ` strictly inside
`exteriorCircleRadius`. -/
theorem norm_peanutCurve_lt_exteriorCircleRadius {p : PeanutParams}
    (hα : 0 < p.alpha) (hβ : 0 < p.beta)
    (hbound : Real.sqrt (max p.alpha p.beta) + ‖!₂[p.x0, p.y0]‖ < exteriorCircleRadius)
    (τ : ℝ) : ‖peanutCurve p τ‖ < exteriorCircleRadius := by
  have hrad_pos : 0 < peanutRadial p τ := peanutRadial_pos hα hβ τ
  have hrad_le : peanutRadial p τ ≤ Real.sqrt (max p.alpha p.beta) := by
    rw [peanutRadial_def]
    refine Real.sqrt_le_sqrt ?_
    have h1 : p.alpha * Real.cos τ ^ 2 ≤ max p.alpha p.beta * Real.cos τ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    have h2 : p.beta * Real.sin τ ^ 2 ≤ max p.alpha p.beta * Real.sin τ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    have hsum : p.alpha * Real.cos τ ^ 2 + p.beta * Real.sin τ ^ 2 ≤
        max p.alpha p.beta * (Real.cos τ ^ 2 + Real.sin τ ^ 2) := by
      linarith
    simpa [Real.cos_sq_add_sin_sq] using hsum
  calc ‖peanutCurve p τ‖
      = ‖peanutRadial p τ • unitDir2D τ + !₂[p.x0, p.y0]‖ := rfl
    _ ≤ ‖peanutRadial p τ • unitDir2D τ‖ + ‖!₂[p.x0, p.y0]‖ := norm_add_le _ _
    _ = peanutRadial p τ + ‖!₂[p.x0, p.y0]‖ := by
        rw [norm_smul, Real.norm_of_nonneg hrad_pos.le, norm_unitDir2D, mul_one]
    _ ≤ Real.sqrt (max p.alpha p.beta) + ‖!₂[p.x0, p.y0]‖ := by linarith
    _ < exteriorCircleRadius := hbound

/-- Parameters `(α, β, γ, x₀, y₀, λ)` of a kite-shaped impedance obstacle. -/
@[ext]
structure KiteParams where
  /-- First horizontal cosine coefficient `α`. -/
  alpha : ℝ
  /-- Second horizontal cosine coefficient `β`. -/
  beta : ℝ
  /-- Vertical sine coefficient `γ`. -/
  gamma : ℝ
  /-- Horizontal center coordinate `x₀`. -/
  x0 : ℝ
  /-- Vertical center coordinate `y₀`. -/
  y0 : ℝ
  /-- Constant boundary impedance `λ`. -/
  lam : ℝ

/-- Verbatim kite-shaped boundary parametrization `(α cos τ + β cos τ, γ sin τ) + (x₀, y₀)`. -/
noncomputable def kiteCurve (k : KiteParams) (τ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(k.alpha * Real.cos τ + k.beta * Real.cos τ) + k.x0, k.gamma * Real.sin τ + k.y0]

/-- Definitional expansion of `kiteCurve`. -/
lemma kiteCurve_def (k : KiteParams) (τ : ℝ) :
    kiteCurve k τ =
      !₂[(k.alpha * Real.cos τ + k.beta * Real.cos τ) + k.x0, k.gamma * Real.sin τ + k.y0] := rfl

@[simp, grind =]
lemma kiteCurve_apply_zero (k : KiteParams) (τ : ℝ) :
    kiteCurve k τ 0 = (k.alpha * Real.cos τ + k.beta * Real.cos τ) + k.x0 := rfl

@[simp, grind =]
lemma kiteCurve_apply_one (k : KiteParams) (τ : ℝ) :
    kiteCurve k τ 1 = k.gamma * Real.sin τ + k.y0 := rfl

/-- Six-dimensional parameter vector `(α, β, γ, x₀, y₀, λ)` for kite regression. -/
def kiteParamVec (k : KiteParams) : Fin 6 → ℝ :=
  ![k.alpha, k.beta, k.gamma, k.x0, k.y0, k.lam]

/-- Definitional expansion of `kiteParamVec`. -/
lemma kiteParamVec_def (k : KiteParams) :
    kiteParamVec k = ![k.alpha, k.beta, k.gamma, k.x0, k.y0, k.lam] := rfl

@[simp, grind =]
lemma kiteParamVec_apply (k : KiteParams) (i : Fin 6) :
    kiteParamVec k i = ![k.alpha, k.beta, k.gamma, k.x0, k.y0, k.lam] i := rfl

/-- Shift symmetry of the verbatim kite parametrization: replacing `(α, β)` by
`(α + c, β - c)` leaves `kiteCurve` unchanged everywhere. -/
theorem kiteCurve_param_shift (k : KiteParams) (c τ : ℝ) :
    kiteCurve ⟨k.alpha + c, k.beta - c, k.gamma, k.x0, k.y0, k.lam⟩ τ = kiteCurve k τ := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, kiteCurve_apply_zero]
    ring
  · simp

/-- When `α + β ≠ 0` and `γ ≠ 0`, `kiteCurve k` is a simple closed curve on `[0, 2π]`. -/
theorem isClosedCurve_kiteCurve {k : KiteParams} (hab : k.alpha + k.beta ≠ 0) (hg : k.gamma ≠ 0) :
    BoundaryElement.IsClosedCurve (kiteCurve k) 0 (2 * Real.pi) := by
  rw [BoundaryElement.isClosedCurve_iff]
  refine ⟨Real.two_pi_pos, ?_, ?_, ?_⟩
  · refine Continuous.continuousOn ?_
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact (((continuous_const.mul Real.continuous_cos).add
        (continuous_const.mul Real.continuous_cos)).add continuous_const)
    · exact (continuous_const.mul Real.continuous_sin).add continuous_const
  · ext i
    fin_cases i <;> simp
  · intro s hs t ht hst
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hst
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hst
    simp only [kiteCurve_apply_zero, kiteCurve_apply_one] at h0 h1
    have hcos : Real.cos s = Real.cos t := by
      have hmul : (k.alpha + k.beta) * Real.cos s = (k.alpha + k.beta) * Real.cos t := by
        linarith
      exact mul_left_cancel₀ hab hmul
    have hsin : Real.sin s = Real.sin t := by
      have hmul : k.gamma * Real.sin s = k.gamma * Real.sin t := by linarith
      exact mul_left_cancel₀ hg hmul
    have hdir : unitDir2D s = unitDir2D t := by
      ext i
      fin_cases i <;> simp [hcos, hsin]
    exact unitDir2D_injOn_Ico hs ht hdir

/-- Sufficient norm containment bound placing `kiteCurve k τ` strictly inside
`exteriorCircleRadius`. -/
theorem norm_kiteCurve_lt_exteriorCircleRadius {k : KiteParams}
    (hbound : max |k.alpha + k.beta| |k.gamma| + ‖!₂[k.x0, k.y0]‖ < exteriorCircleRadius)
    (τ : ℝ) : ‖kiteCurve k τ‖ < exteriorCircleRadius := by
  let v : EuclideanSpace ℝ (Fin 2) := !₂[(k.alpha + k.beta) * Real.cos τ, k.gamma * Real.sin τ]
  have hsplit : kiteCurve k τ = v + !₂[k.x0, k.y0] := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, kiteCurve_apply_zero, PiLp.add_apply, v]
      change (k.alpha * Real.cos τ + k.beta * Real.cos τ) + k.x0 =
        (k.alpha + k.beta) * Real.cos τ + k.x0
      ring
    · simp [kiteCurve_apply_one, v]
  have hv_sq : ‖v‖ ^ 2 ≤ max |k.alpha + k.beta| |k.gamma| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hm1 : |k.alpha + k.beta| ≤ max |k.alpha + k.beta| |k.gamma| := le_max_left _ _
    have hm2 : |k.gamma| ≤ max |k.alpha + k.beta| |k.gamma| := le_max_right _ _
    have hsq1 : (k.alpha + k.beta) ^ 2 ≤ max |k.alpha + k.beta| |k.gamma| ^ 2 := by
      simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (k.alpha + k.beta)]) hm1
    have hsq2 : k.gamma ^ 2 ≤ max |k.alpha + k.beta| |k.gamma| ^ 2 := by
      simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg k.gamma]) hm2
    have hnorm0 : ‖v 0‖ ^ 2 = (k.alpha + k.beta) ^ 2 * Real.cos τ ^ 2 := by
      simp [v, Real.norm_eq_abs, sq_abs, mul_pow]
    have hnorm1 : ‖v 1‖ ^ 2 = k.gamma ^ 2 * Real.sin τ ^ 2 := by
      simp [v, Real.norm_eq_abs, sq_abs, mul_pow]
    rw [hnorm0, hnorm1]
    have hcos_le := mul_le_mul_of_nonneg_right hsq1 (sq_nonneg (Real.cos τ))
    have hsin_le := mul_le_mul_of_nonneg_right hsq2 (sq_nonneg (Real.sin τ))
    have hsum :
        (k.alpha + k.beta) ^ 2 * Real.cos τ ^ 2 + k.gamma ^ 2 * Real.sin τ ^ 2 ≤
          max |k.alpha + k.beta| |k.gamma| ^ 2 * (Real.cos τ ^ 2 + Real.sin τ ^ 2) := by
      linarith
    simpa [Real.cos_sq_add_sin_sq] using hsum
  have hv_le : ‖v‖ ≤ max |k.alpha + k.beta| |k.gamma| := by
    have hmax_nn : 0 ≤ max |k.alpha + k.beta| |k.gamma| := le_trans (abs_nonneg _) (le_max_left _ _)
    nlinarith [norm_nonneg v]
  calc ‖kiteCurve k τ‖
      = ‖v + !₂[k.x0, k.y0]‖ := by rw [hsplit]
    _ ≤ ‖v‖ + ‖!₂[k.x0, k.y0]‖ := norm_add_le _ _
    _ ≤ max |k.alpha + k.beta| |k.gamma| + ‖!₂[k.x0, k.y0]‖ := by linarith
    _ < exteriorCircleRadius := hbound

/-- Parameters `(α₀, α₁..α_Q, β₁..β_Q, x₀, y₀, λ)` of a `Q`-mode star-shaped obstacle. -/
@[ext]
structure StarParams (Q : ℕ) where
  /-- Mean radius scale `α₀`. -/
  alpha0 : ℝ
  /-- Cosine mode coefficients `α₁, ..., α_Q` (0-indexed over `Fin Q`). -/
  alpha : Fin Q → ℝ
  /-- Sine mode coefficients `β₁, ..., β_Q` (0-indexed over `Fin Q`). -/
  beta : Fin Q → ℝ
  /-- Horizontal center coordinate `x₀`. -/
  x0 : ℝ
  /-- Vertical center coordinate `y₀`. -/
  y0 : ℝ
  /-- Constant boundary impedance `λ`. -/
  lam : ℝ

/-- Verbatim radial function
`α₀ * (1 + (1 / (2Q)) * ∑_{q=1}^Q [α_q cos(qτ) + β_q sin(τ)])` for a star-shaped boundary. -/
noncomputable def starRadial {Q : ℕ} (s : StarParams Q) (τ : ℝ) : ℝ :=
  s.alpha0 * (1 + (1 / (2 * (Q : ℝ))) *
    ∑ q : Fin Q, (s.alpha q * Real.cos ((q.1 + 1 : ℕ) * τ) + s.beta q * Real.sin τ))

/-- Definitional expansion of `starRadial`. -/
lemma starRadial_def {Q : ℕ} (s : StarParams Q) (τ : ℝ) :
    starRadial s τ = s.alpha0 * (1 + (1 / (2 * (Q : ℝ))) *
      ∑ q : Fin Q, (s.alpha q * Real.cos ((q.1 + 1 : ℕ) * τ) + s.beta q * Real.sin τ)) := rfl

@[simp, grind =]
lemma starRadial_apply {Q : ℕ} (s : StarParams Q) (τ : ℝ) :
    starRadial s τ = s.alpha0 * (1 + (1 / (2 * (Q : ℝ))) *
      ∑ q : Fin Q, (s.alpha q * Real.cos ((q.1 + 1 : ℕ) * τ) + s.beta q * Real.sin τ)) := rfl

/-- Parametrized star-shaped boundary curve `starRadial s τ • (cos τ, sin τ) + (x₀, y₀)`. -/
noncomputable def starCurve {Q : ℕ} (s : StarParams Q) (τ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  starRadial s τ • unitDir2D τ + !₂[s.x0, s.y0]

/-- Definitional expansion of `starCurve`. -/
lemma starCurve_def {Q : ℕ} (s : StarParams Q) (τ : ℝ) :
    starCurve s τ = starRadial s τ • unitDir2D τ + !₂[s.x0, s.y0] := rfl

@[simp, grind =]
lemma starCurve_apply_zero {Q : ℕ} (s : StarParams Q) (τ : ℝ) :
    starCurve s τ 0 = starRadial s τ * Real.cos τ + s.x0 := rfl

@[simp, grind =]
lemma starCurve_apply_one {Q : ℕ} (s : StarParams Q) (τ : ℝ) :
    starCurve s τ 1 = starRadial s τ * Real.sin τ + s.y0 := rfl

/-- Thirteen-dimensional parameter vector `(α₀, α₁..α₅, β₁..β₅, x₀, y₀)` for fixed-`λ`
star regression. -/
def starParamVecFixedLam (s : StarParams 5) : Fin 13 → ℝ :=
  ![s.alpha0, s.alpha 0, s.alpha 1, s.alpha 2, s.alpha 3, s.alpha 4,
    s.beta 0, s.beta 1, s.beta 2, s.beta 3, s.beta 4, s.x0, s.y0]

/-- Definitional expansion of `starParamVecFixedLam`. -/
lemma starParamVecFixedLam_def (s : StarParams 5) :
    starParamVecFixedLam s =
      ![s.alpha0, s.alpha 0, s.alpha 1, s.alpha 2, s.alpha 3, s.alpha 4,
        s.beta 0, s.beta 1, s.beta 2, s.beta 3, s.beta 4, s.x0, s.y0] := rfl

@[simp, grind =]
lemma starParamVecFixedLam_apply (s : StarParams 5) (i : Fin 13) :
    starParamVecFixedLam s i =
      ![s.alpha0, s.alpha 0, s.alpha 1, s.alpha 2, s.alpha 3, s.alpha 4,
        s.beta 0, s.beta 1, s.beta 2, s.beta 3, s.beta 4, s.x0, s.y0] i := rfl

/-- Fourteen-dimensional parameter vector `(α₀, α₁..α₅, β₁..β₅, x₀, y₀, λ)` for variable-`λ`
star regression. -/
def starParamVecVarLam (s : StarParams 5) : Fin 14 → ℝ :=
  ![s.alpha0, s.alpha 0, s.alpha 1, s.alpha 2, s.alpha 3, s.alpha 4,
    s.beta 0, s.beta 1, s.beta 2, s.beta 3, s.beta 4, s.x0, s.y0, s.lam]

/-- Definitional expansion of `starParamVecVarLam`. -/
lemma starParamVecVarLam_def (s : StarParams 5) :
    starParamVecVarLam s =
      ![s.alpha0, s.alpha 0, s.alpha 1, s.alpha 2, s.alpha 3, s.alpha 4,
        s.beta 0, s.beta 1, s.beta 2, s.beta 3, s.beta 4, s.x0, s.y0, s.lam] := rfl

@[simp, grind =]
lemma starParamVecVarLam_apply (s : StarParams 5) (i : Fin 14) :
    starParamVecVarLam s i =
      ![s.alpha0, s.alpha 0, s.alpha 1, s.alpha 2, s.alpha 3, s.alpha 4,
        s.beta 0, s.beta 1, s.beta 2, s.beta 3, s.beta 4, s.x0, s.y0, s.lam] i := rfl

/-- Under the verbatim `sin τ` formula, any two `StarParams Q` with equal `α₀`, `α`, `(x₀, y₀)`,
and equal sum `∑ q, β_q` generate the exact same `starCurve`. -/
theorem starCurve_param_shift_beta {Q : ℕ} {s₁ s₂ : StarParams Q}
    (hα₀ : s₁.alpha0 = s₂.alpha0) (hα : s₁.alpha = s₂.alpha)
    (hβ : ∑ q : Fin Q, s₁.beta q = ∑ q : Fin Q, s₂.beta q)
    (hx₀ : s₁.x0 = s₂.x0) (hy₀ : s₁.y0 = s₂.y0) (τ : ℝ) :
    starCurve s₁ τ = starCurve s₂ τ := by
  have hsum : (∑ q : Fin Q, (s₁.alpha q * Real.cos ((q.1 + 1 : ℕ) * τ) + s₁.beta q * Real.sin τ)) =
      ∑ q : Fin Q, (s₂.alpha q * Real.cos ((q.1 + 1 : ℕ) * τ) + s₂.beta q * Real.sin τ) := by
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hα, hβ]
  have hrad : starRadial s₁ τ = starRadial s₂ τ := by
    rw [starRadial_def, starRadial_def, hα₀, hsum]
  rw [starCurve_def, starCurve_def, hrad, hx₀, hy₀]

private lemma abs_starTrigSum_le {Q : ℕ} (s : StarParams Q) (τ : ℝ) :
    |∑ q : Fin Q, (s.alpha q * Real.cos ((q.1 + 1 : ℕ) * τ) + s.beta q * Real.sin τ)| ≤
      ∑ q : Fin Q, (|s.alpha q| + |s.beta q|) := by
  calc |∑ q : Fin Q, (s.alpha q * Real.cos ((q.1 + 1 : ℕ) * τ) + s.beta q * Real.sin τ)|
      ≤ ∑ q : Fin Q, |s.alpha q * Real.cos ((q.1 + 1 : ℕ) * τ) + s.beta q * Real.sin τ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q : Fin Q, (|s.alpha q| + |s.beta q|) := by
        refine Finset.sum_le_sum fun q _ ↦ ?_
        calc |s.alpha q * Real.cos ((q.1 + 1 : ℕ) * τ) + s.beta q * Real.sin τ|
            ≤ |s.alpha q * Real.cos ((q.1 + 1 : ℕ) * τ)| + |s.beta q * Real.sin τ| :=
              abs_add_le _ _
          _ = |s.alpha q| * |Real.cos ((q.1 + 1 : ℕ) * τ)| + |s.beta q| * |Real.sin τ| := by
              rw [abs_mul, abs_mul]
          _ ≤ |s.alpha q| * 1 + |s.beta q| * 1 := by
              gcongr
              · exact Real.abs_cos_le_one _
              · exact Real.abs_sin_le_one _
          _ = |s.alpha q| + |s.beta q| := by ring

/-- Strict positivity of `starRadial s τ` when `0 < Q`, `0 < s.alpha0`, and
`∑ q, (|s.alpha q| + |s.beta q|) < 2 * Q`. -/
theorem starRadial_pos_of_sum_abs_lt {Q : ℕ} (hQ : 0 < Q) {s : StarParams Q} (hα₀ : 0 < s.alpha0)
    (hsum : ∑ q : Fin Q, (|s.alpha q| + |s.beta q|) < 2 * (Q : ℝ)) (τ : ℝ) :
    0 < starRadial s τ := by
  set S : ℝ := ∑ q : Fin Q, (s.alpha q * Real.cos ((q.1 + 1 : ℕ) * τ) + s.beta q * Real.sin τ)
  have hQ_pos : (0 : ℝ) < 2 * (Q : ℝ) := by positivity
  have hS_abs : |S| < 2 * (Q : ℝ) := lt_of_le_of_lt (abs_starTrigSum_le s τ) hsum
  have hS_gt : -(2 * (Q : ℝ)) < S := (abs_lt.mp hS_abs).1
  have hdiv : -1 < (1 / (2 * (Q : ℝ))) * S := by
    rw [one_div, inv_mul_eq_div, lt_div_iff₀ hQ_pos]
    linarith
  have hfac : 0 < 1 + (1 / (2 * (Q : ℝ))) * S := by linarith
  rw [starRadial_def]
  exact mul_pos hα₀ hfac

/-- Under `0 < Q`, `0 < s.alpha0`, and `∑ q, (|s.alpha q| + |s.beta q|) < 2 * Q`, `starCurve s`
is a simple closed curve on `[0, 2π]`. -/
theorem isClosedCurve_starCurve {Q : ℕ} (hQ : 0 < Q) {s : StarParams Q} (hα₀ : 0 < s.alpha0)
    (hsum : ∑ q : Fin Q, (|s.alpha q| + |s.beta q|) < 2 * (Q : ℝ)) :
    BoundaryElement.IsClosedCurve (starCurve s) 0 (2 * Real.pi) := by
  have heq : starCurve s = fun τ ↦ starRadial s τ • unitDir2D τ + !₂[s.x0, s.y0] := rfl
  rw [heq]
  refine isClosedCurve_radialShift !₂[s.x0, s.y0] ?_ ?_
    fun τ _ ↦ starRadial_pos_of_sum_abs_lt hQ hα₀ hsum τ
  · refine Continuous.continuousOn ?_
    refine continuous_const.mul (continuous_const.add (continuous_const.mul ?_))
    refine continuous_finsetSum Finset.univ fun q _ ↦ ?_
    exact (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).add
      (continuous_const.mul Real.continuous_sin)
  · simp only [starRadial_def, mul_zero, Real.cos_zero, Real.sin_zero, mul_one,
      add_zero, Real.sin_two_pi]
    congr 3
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hcos : Real.cos (((q.1 + 1 : ℕ) : ℝ) * (2 * Real.pi)) = 1 := by
      simpa using Real.cos_nat_mul_two_pi (q.1 + 1)
    rw [hcos, mul_one]

/-- Sufficient norm containment bound placing `starCurve s τ` strictly inside
`exteriorCircleRadius`. -/
theorem norm_starCurve_lt_exteriorCircleRadius {Q : ℕ} (hQ : 0 < Q) {s : StarParams Q}
    (hα₀ : 0 < s.alpha0)
    (hbound : s.alpha0 * (1 + (1 / (2 * (Q : ℝ))) * ∑ q : Fin Q, (|s.alpha q| + |s.beta q|)) +
      ‖!₂[s.x0, s.y0]‖ < exteriorCircleRadius)
    (τ : ℝ) : ‖starCurve s τ‖ < exteriorCircleRadius := by
  have hQ_pos : (0 : ℝ) < 2 * (Q : ℝ) := by positivity
  have hrad_abs : |starRadial s τ| ≤
      s.alpha0 * (1 + (1 / (2 * (Q : ℝ))) * ∑ q : Fin Q, (|s.alpha q| + |s.beta q|)) := by
    rw [starRadial_def, abs_mul, abs_of_pos hα₀]
    refine mul_le_mul_of_nonneg_left ?_ hα₀.le
    calc |1 + (1 / (2 * (Q : ℝ))) *
          ∑ q : Fin Q, (s.alpha q * Real.cos ((q.1 + 1 : ℕ) * τ) + s.beta q * Real.sin τ)|
        ≤ |(1 : ℝ)| + |(1 / (2 * (Q : ℝ))) *
            ∑ q : Fin Q, (s.alpha q * Real.cos ((q.1 + 1 : ℕ) * τ) + s.beta q * Real.sin τ)| :=
          abs_add_le _ _
      _ = 1 + (1 / (2 * (Q : ℝ))) *
            |∑ q : Fin Q, (s.alpha q * Real.cos ((q.1 + 1 : ℕ) * τ) + s.beta q * Real.sin τ)| := by
          rw [abs_one, abs_mul, abs_of_nonneg (div_nonneg zero_le_one hQ_pos.le)]
      _ ≤ 1 + (1 / (2 * (Q : ℝ))) * ∑ q : Fin Q, (|s.alpha q| + |s.beta q|) := by
          gcongr
          exact abs_starTrigSum_le s τ
  calc ‖starCurve s τ‖
      = ‖starRadial s τ • unitDir2D τ + !₂[s.x0, s.y0]‖ := rfl
    _ ≤ ‖starRadial s τ • unitDir2D τ‖ + ‖!₂[s.x0, s.y0]‖ := norm_add_le _ _
    _ = |starRadial s τ| + ‖!₂[s.x0, s.y0]‖ := by
        rw [norm_smul, Real.norm_eq_abs, norm_unitDir2D, mul_one]
    _ ≤ s.alpha0 * (1 + (1 / (2 * (Q : ℝ))) * ∑ q : Fin Q, (|s.alpha q| + |s.beta q|)) +
          ‖!₂[s.x0, s.y0]‖ := by linarith
    _ < exteriorCircleRadius := hbound

end ObstacleCurves

/-! ### Section 3: Three-Dimensional Cylindrical Domains and Normals -/

section CylindricalDomains

/-- Extrude a planar subset `U ⊆ EuclideanSpace ℝ (Fin 2)` along the `z`-axis into `ℝ³`. -/
def extrudeZ (U : Set (EuclideanSpace ℝ (Fin 2))) : Set Electromagnetism.Vec3R :=
  {x | !₂[x 0, x 1] ∈ U}

/-- Definitional expansion of `extrudeZ`. -/
lemma extrudeZ_def (U : Set (EuclideanSpace ℝ (Fin 2))) :
    extrudeZ U = {x | !₂[x 0, x 1] ∈ U} := rfl

@[simp, grind =]
theorem mem_extrudeZ {U : Set (EuclideanSpace ℝ (Fin 2))} {x : Electromagnetism.Vec3R} :
    x ∈ extrudeZ U ↔ !₂[x 0, x 1] ∈ U := Iff.rfl

/-- Extruding an open planar set along the `z`-axis yields an open set in `ℝ³`. -/
theorem isOpen_extrudeZ {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) :
    IsOpen (extrudeZ U) := by
  have hcont : Continuous (fun x : Electromagnetism.Vec3R ↦ !₂[x 0, x 1]) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_apply 0
      · exact continuous_apply 1)
  exact hU.preimage hcont

/-- Three-dimensional cylindrical surface extruded from a planar boundary curve `γ` on `[0, 2π]`. -/
noncomputable def cylinderSurface (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    Set Electromagnetism.Vec3R :=
  extrudeZ (γ '' Set.Icc 0 (2 * Real.pi))

/-- Definitional expansion of `cylinderSurface`. -/
lemma cylinderSurface_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    cylinderSurface γ = extrudeZ (γ '' Set.Icc 0 (2 * Real.pi)) := rfl

@[simp, grind =]
theorem mem_cylinderSurface {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {x : Electromagnetism.Vec3R} :
    x ∈ cylinderSurface γ ↔ !₂[x 0, x 1] ∈ γ '' Set.Icc 0 (2 * Real.pi) := Iff.rfl

/-- If `γ` lies strictly inside `exteriorCircleRadius` on `[0, 2π]`, its extruded cylinder
surface is disjoint from the exterior cylinder surface. -/
theorem disjoint_cylinderSurface_of_norm_lt {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : ∀ τ ∈ Set.Icc 0 (2 * Real.pi), ‖γ τ‖ < exteriorCircleRadius) :
    Disjoint (cylinderSurface γ) (cylinderSurface exteriorCircle) := by
  rw [Set.disjoint_left]
  intro x hxγ hxext
  rw [mem_cylinderSurface] at hxγ hxext
  rcases hxγ with ⟨τ₁, hτ₁, hEq₁⟩
  rcases hxext with ⟨τ₂, _, hEq₂⟩
  have hnorm : ‖γ τ₁‖ = exteriorCircleRadius := by
    rw [hEq₁, ← hEq₂, norm_exteriorCircle]
  exact (hγ τ₁ hτ₁).ne hnorm

/-- Open planar disk `{x | ‖x‖ < R}` of radius `R`. -/
def diskOpen2D (R : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ‖x‖ < R}

/-- Definitional expansion of `diskOpen2D`. -/
lemma diskOpen2D_def (R : ℝ) : diskOpen2D R = {x | ‖x‖ < R} := rfl

@[simp, grind =]
theorem mem_diskOpen2D {R : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ diskOpen2D R ↔ ‖x‖ < R := Iff.rfl

/-- `diskOpen2D R` is open for every `R`. -/
theorem isOpen_diskOpen2D (R : ℝ) : IsOpen (diskOpen2D R) :=
  isOpen_lt continuous_norm continuous_const

/-- Unbounded exterior planar domain `{x | exteriorCircleRadius < ‖x‖}`. -/
def exteriorDomain2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | exteriorCircleRadius < ‖x‖}

/-- Definitional expansion of `exteriorDomain2D`. -/
lemma exteriorDomain2D_def : exteriorDomain2D = {x | exteriorCircleRadius < ‖x‖} := rfl

@[simp, grind =]
theorem mem_exteriorDomain2D {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ exteriorDomain2D ↔ exteriorCircleRadius < ‖x‖ := Iff.rfl

/-- `exteriorDomain2D` is open. -/
theorem isOpen_exteriorDomain2D : IsOpen exteriorDomain2D :=
  isOpen_lt continuous_const continuous_norm

/-- Doubly-connected planar annular coating `diskOpen2D exteriorCircleRadius \ closure Uimp`. -/
def annulus2D (Uimp : Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)) :=
  diskOpen2D exteriorCircleRadius \ closure Uimp

/-- Definitional expansion of `annulus2D`. -/
lemma annulus2D_def (Uimp : Set (EuclideanSpace ℝ (Fin 2))) :
    annulus2D Uimp = diskOpen2D exteriorCircleRadius \ closure Uimp := rfl

@[simp, grind =]
theorem mem_annulus2D {Uimp : Set (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ annulus2D Uimp ↔ x ∈ diskOpen2D exteriorCircleRadius ∧ x ∉ closure Uimp := Iff.rfl

/-- `annulus2D Uimp` is open for every subset `Uimp`. -/
theorem isOpen_annulus2D (Uimp : Set (EuclideanSpace ℝ (Fin 2))) : IsOpen (annulus2D Uimp) :=
  (isOpen_diskOpen2D exteriorCircleRadius).sdiff isClosed_closure

/-- Lift a planar normal vector `(ν₀, ν₁)` horizontally to `ℝ³` as `(ν₀, ν₁, 0)`. -/
def liftNormal3D (ν : EuclideanSpace ℝ (Fin 2)) : Electromagnetism.Vec3R :=
  ![ν 0, ν 1, 0]

/-- Definitional expansion of `liftNormal3D`. -/
lemma liftNormal3D_def (ν : EuclideanSpace ℝ (Fin 2)) :
    liftNormal3D ν = ![ν 0, ν 1, 0] := rfl

@[simp, grind =]
lemma liftNormal3D_apply_zero (ν : EuclideanSpace ℝ (Fin 2)) : liftNormal3D ν 0 = ν 0 := rfl

@[simp, grind =]
lemma liftNormal3D_apply_one (ν : EuclideanSpace ℝ (Fin 2)) : liftNormal3D ν 1 = ν 1 := rfl

@[simp, grind =]
lemma liftNormal3D_apply_two (ν : EuclideanSpace ℝ (Fin 2)) : liftNormal3D ν 2 = 0 := rfl

/-- Lifting preserves the squared Euclidean norm: `normSqR (liftNormal3D ν) = ‖ν‖ ^ 2`. -/
theorem normSqR_liftNormal3D (ν : EuclideanSpace ℝ (Fin 2)) :
    Electromagnetism.normSqR (liftNormal3D ν) = ‖ν‖ ^ 2 := by
  rw [Electromagnetism.normSqR_eq_sum_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

end CylindricalDomains

/-! ### Section 4: Physical Scattering Regime and Wavenumber Dispersion -/

section ScatteringRegimeSection

/-- Material and oblique-incidence parameters `(ω, θ, ε₀, μ₀, ε₁, μ₁)` of the scattering
problem. -/
@[ext]
structure ScatteringRegime where
  /-- Angular frequency `ω`. -/
  omega : ℝ
  /-- Oblique incidence angle `θ` relative to the `z`-axis. -/
  theta : ℝ
  /-- Exterior permittivity `ε₀`. -/
  eps0 : ℝ
  /-- Exterior permeability `μ₀`. -/
  mu0 : ℝ
  /-- Interior layer permittivity `ε₁`. -/
  eps1 : ℝ
  /-- Interior layer permeability `μ₁`. -/
  mu1 : ℝ

/-- Physical positivity and angle-range constraints: `ω > 0`, `θ ∈ (0, π)`, and
`ε₀, μ₀, ε₁, μ₁ > 0`. -/
def IsPhysicalRegime (r : ScatteringRegime) : Prop :=
  0 < r.omega ∧ 0 < r.theta ∧ r.theta < Real.pi ∧
    0 < r.eps0 ∧ 0 < r.mu0 ∧ 0 < r.eps1 ∧ 0 < r.mu1

/-- Definitional expansion of `IsPhysicalRegime`. -/
lemma isPhysicalRegime_def (r : ScatteringRegime) :
    IsPhysicalRegime r ↔
      0 < r.omega ∧ 0 < r.theta ∧ r.theta < Real.pi ∧
        0 < r.eps0 ∧ 0 < r.mu0 ∧ 0 < r.eps1 ∧ 0 < r.mu1 := Iff.rfl

@[simp, grind =]
lemma isPhysicalRegime_iff (r : ScatteringRegime) :
    IsPhysicalRegime r ↔
      0 < r.omega ∧ 0 < r.theta ∧ r.theta < Real.pi ∧
        0 < r.eps0 ∧ 0 < r.mu0 ∧ 0 < r.eps1 ∧ 0 < r.mu1 := Iff.rfl

/-- Experimental scattering regime:
`ω = 5`, `θ = π / 6`, `(ε₀, μ₀) = (1, 1)`, `(ε₁, μ₁) = (2, 1)`. -/
noncomputable def paperRegime : ScatteringRegime :=
  { omega := 5
    theta := Real.pi / 6
    eps0 := 1
    mu0 := 1
    eps1 := 2
    mu1 := 1 }

/-- Definitional expansion of `paperRegime`. -/
lemma paperRegime_def :
    paperRegime = { omega := 5, theta := Real.pi / 6, eps0 := 1, mu0 := 1, eps1 := 2, mu1 := 1 } :=
  rfl

/-- Lower bound `0.1` of the variable impedance interval `[0.1, 10]`. -/
def paperImpedanceLow : ℝ := 0.1

/-- Definitional expansion of `paperImpedanceLow`. -/
lemma paperImpedanceLow_def : paperImpedanceLow = 0.1 := rfl

/-- Upper bound `10` of the variable impedance interval `[0.1, 10]`. -/
def paperImpedanceHigh : ℝ := 10

/-- Definitional expansion of `paperImpedanceHigh`. -/
lemma paperImpedanceHigh_def : paperImpedanceHigh = 10 := rfl

/-- Fixed impedance value `λ = 2` used for fixed-impedance star reconstruction. -/
def paperFixedImpedance : ℝ := 2

/-- Definitional expansion of `paperFixedImpedance`. -/
lemma paperFixedImpedance_def : paperFixedImpedance = 2 := rfl

/-- The paper's fixed impedance `2` lies strictly inside `[0.1, 10]`. -/
theorem paperFixedImpedance_mem_Ioo :
    paperImpedanceLow < paperFixedImpedance ∧ paperFixedImpedance < paperImpedanceHigh := by
  rw [paperImpedanceLow_def, paperFixedImpedance_def, paperImpedanceHigh_def]
  norm_num

/-- Axial propagation constant `β = ω √(ε₀ μ₀) cos θ` along the `z`-axis. -/
noncomputable def axialWavenumber (r : ScatteringRegime) : ℝ :=
  r.omega * Real.sqrt (r.eps0 * r.mu0) * Real.cos r.theta

/-- Definitional expansion of `axialWavenumber`. -/
lemma axialWavenumber_def (r : ScatteringRegime) :
    axialWavenumber r = r.omega * Real.sqrt (r.eps0 * r.mu0) * Real.cos r.theta := rfl

@[simp, grind =]
lemma axialWavenumber_apply (r : ScatteringRegime) :
    axialWavenumber r = r.omega * Real.sqrt (r.eps0 * r.mu0) * Real.cos r.theta := rfl

/-- Squared exterior transverse wavenumber `κ₀² = ω² ε₀ μ₀ (1 - cos² θ)`. -/
noncomputable def extWavenumberSq (r : ScatteringRegime) : ℝ :=
  r.omega ^ 2 * r.eps0 * r.mu0 * (1 - Real.cos r.theta ^ 2)

/-- Definitional expansion of `extWavenumberSq`. -/
lemma extWavenumberSq_def (r : ScatteringRegime) :
    extWavenumberSq r = r.omega ^ 2 * r.eps0 * r.mu0 * (1 - Real.cos r.theta ^ 2) := rfl

@[simp, grind =]
lemma extWavenumberSq_apply (r : ScatteringRegime) :
    extWavenumberSq r = r.omega ^ 2 * r.eps0 * r.mu0 * (1 - Real.cos r.theta ^ 2) := rfl

/-- Exterior transverse wavenumber `κ₀ = √(κ₀²)`. -/
noncomputable def extWavenumber (r : ScatteringRegime) : ℝ :=
  Real.sqrt (extWavenumberSq r)

/-- Definitional expansion of `extWavenumber`. -/
lemma extWavenumber_def (r : ScatteringRegime) :
    extWavenumber r = Real.sqrt (extWavenumberSq r) := rfl

@[simp, grind =]
lemma extWavenumber_apply (r : ScatteringRegime) :
    extWavenumber r = Real.sqrt (extWavenumberSq r) := rfl

/-- Squared interior transverse wavenumber `κ₁² = ω² (ε₁ μ₁ - ε₀ μ₀ cos² θ)`. -/
noncomputable def intWavenumberSq (r : ScatteringRegime) : ℝ :=
  r.omega ^ 2 * (r.eps1 * r.mu1 - r.eps0 * r.mu0 * Real.cos r.theta ^ 2)

/-- Definitional expansion of `intWavenumberSq`. -/
lemma intWavenumberSq_def (r : ScatteringRegime) :
    intWavenumberSq r =
      r.omega ^ 2 * (r.eps1 * r.mu1 - r.eps0 * r.mu0 * Real.cos r.theta ^ 2) := rfl

@[simp, grind =]
lemma intWavenumberSq_apply (r : ScatteringRegime) :
    intWavenumberSq r =
      r.omega ^ 2 * (r.eps1 * r.mu1 - r.eps0 * r.mu0 * Real.cos r.theta ^ 2) := rfl

private lemma axialWavenumber_sq_eq {r : ScatteringRegime} (hr : IsPhysicalRegime r) :
    axialWavenumber r ^ 2 = r.omega ^ 2 * (r.eps0 * r.mu0) * Real.cos r.theta ^ 2 := by
  have hprod : 0 ≤ r.eps0 * r.mu0 := (mul_pos hr.2.2.2.1 hr.2.2.2.2.1).le
  rw [axialWavenumber_def, mul_pow, mul_pow, Real.sq_sqrt hprod]

/-- Exterior dispersion identity `κ₀² + β² = ω² ε₀ μ₀`. -/
theorem extWavenumberSq_add_axialWavenumber_sq {r : ScatteringRegime} (hr : IsPhysicalRegime r) :
    extWavenumberSq r + axialWavenumber r ^ 2 = r.omega ^ 2 * r.eps0 * r.mu0 := by
  rw [extWavenumberSq_def, axialWavenumber_sq_eq hr]
  ring

/-- Interior dispersion identity `κ₁² + β² = ω² ε₁ μ₁`. -/
theorem intWavenumberSq_add_axialWavenumber_sq {r : ScatteringRegime} (hr : IsPhysicalRegime r) :
    intWavenumberSq r + axialWavenumber r ^ 2 = r.omega ^ 2 * r.eps1 * r.mu1 := by
  rw [intWavenumberSq_def, axialWavenumber_sq_eq hr]
  ring

/-- Squaring `extWavenumber r` recovers `extWavenumberSq r` for every physical regime. -/
theorem extWavenumber_sq_eq {r : ScatteringRegime} (hr : IsPhysicalRegime r) :
    extWavenumber r ^ 2 = extWavenumberSq r := by
  rw [extWavenumber_def]
  refine Real.sq_sqrt ?_
  have h1 : 1 - Real.cos r.theta ^ 2 = Real.sin r.theta ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq r.theta]
  rw [extWavenumberSq_def, h1]
  have heps : 0 ≤ r.eps0 := hr.2.2.2.1.le
  have hmu : 0 ≤ r.mu0 := hr.2.2.2.2.1.le
  positivity

/-- The paper's experimental scattering parameters satisfy `IsPhysicalRegime`. -/
theorem isPhysicalRegime_paperRegime : IsPhysicalRegime paperRegime := by
  rw [isPhysicalRegime_iff, paperRegime_def]
  refine ⟨by norm_num, by positivity, ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  linarith [Real.pi_pos]

/-- For every physical regime, `extWavenumber r` is strictly positive. -/
theorem extWavenumber_pos {r : ScatteringRegime} (hr : IsPhysicalRegime r) :
    0 < extWavenumber r := by
  rw [extWavenumber_def, Real.sqrt_pos, extWavenumberSq_def]
  have h1 : 1 - Real.cos r.theta ^ 2 = Real.sin r.theta ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq r.theta]
  rw [h1]
  have hsin : 0 < Real.sin r.theta := Real.sin_pos_of_pos_of_lt_pi hr.2.1 hr.2.2.1
  have hω : 0 < r.omega := hr.1
  have hε : 0 < r.eps0 := hr.2.2.2.1
  have hμ : 0 < r.mu0 := hr.2.2.2.2.1
  positivity

end ScatteringRegimeSection

/-! ### Section 5: Circular CNN, MLP, Task, Confusion, and Metric Specifications -/

section ArchitectureAndExperimentSpecs

/-- Architectural specification `(N_f, K, S)` of one strided 1D circular convolutional layer. -/
@[ext]
structure ConvLayerSpec where
  /-- Number of output filters `N_f`. -/
  filters : ℕ
  /-- Kernel width `K`. -/
  kernelSize : ℕ
  /-- Stride `S`. -/
  stride : ℕ

/-- Output angular sequence length `T_L` produced by passing `timeSteps` through a sequence of
circular convolutional layers. -/
def convSeqOutTime (timeSteps : ℕ) : List ConvLayerSpec → ℕ
  | [] => timeSteps
  | layer :: rest => convSeqOutTime (NeuralNetwork.convOutLen timeSteps layer.stride) rest

@[simp, grind =]
lemma convSeqOutTime_nil (timeSteps : ℕ) : convSeqOutTime timeSteps [] = timeSteps := rfl

@[simp, grind =]
lemma convSeqOutTime_cons (timeSteps : ℕ) (layer : ConvLayerSpec) (rest : List ConvLayerSpec) :
    convSeqOutTime timeSteps (layer :: rest) =
      convSeqOutTime (NeuralNetwork.convOutLen timeSteps layer.stride) rest := rfl

/-- Output channel count `C_L` produced by passing `inChannels` through a sequence of circular
convolutional layers. -/
def convSeqOutChannels (inChannels : ℕ) : List ConvLayerSpec → ℕ
  | [] => inChannels
  | layer :: rest => convSeqOutChannels layer.filters rest

@[simp, grind =]
lemma convSeqOutChannels_nil (inChannels : ℕ) : convSeqOutChannels inChannels [] = inChannels := rfl

@[simp, grind =]
lemma convSeqOutChannels_cons (inChannels : ℕ) (layer : ConvLayerSpec)
    (rest : List ConvLayerSpec) :
    convSeqOutChannels inChannels (layer :: rest) = convSeqOutChannels layer.filters rest := rfl

/-- Typed stack of 1D circular convolutional kernels matching a `List ConvLayerSpec`. -/
inductive ConvStack : ℕ → ℕ → List ConvLayerSpec → Type
  /-- Empty convolutional stack preserving channel count. -/
  | nil {channels : ℕ} : ConvStack channels channels []
  /-- Prepend one circular convolutional kernel `(filters, kernelSize, inChannels)`. -/
  | cons {inChannels outChannels : ℕ} (layer : ConvLayerSpec) {rest : List ConvLayerSpec}
      (kernel : NeuralNetwork.ConvKernel layer.filters layer.kernelSize inChannels)
      (tail : ConvStack layer.filters outChannels rest) :
      ConvStack inChannels outChannels (layer :: rest)

/-- Output channels of any `ConvStack` match `convSeqOutChannels`. -/
theorem ConvStack.outChannels_eq {inChannels outChannels : ℕ} {layers : List ConvLayerSpec}
    (stack : ConvStack inChannels outChannels layers) :
    outChannels = convSeqOutChannels inChannels layers := by
  induction stack with
  | nil => rfl
  | cons _ _ _ ih => exact ih

/-- Specification `(d_m, p^(m), λ_reg)` of one hidden dense block in the MLP head. -/
@[ext]
structure DenseLayerSpec where
  /-- Number of hidden nodes `d_m`. -/
  nodes : ℕ
  /-- Dropout probability `p^(m)`. -/
  dropoutRate : ℝ
  /-- L2 weight regularization parameter `λ_reg`. -/
  l2Reg : ℝ

/-- Output dimension `d_M` after passing `inDim` through a sequence of `DenseLayerSpec`s. -/
def denseSeqOutDim (inDim : ℕ) : List DenseLayerSpec → ℕ
  | [] => inDim
  | layer :: rest => denseSeqOutDim layer.nodes rest

@[simp, grind =]
lemma denseSeqOutDim_nil (inDim : ℕ) : denseSeqOutDim inDim [] = inDim := rfl

@[simp, grind =]
lemma denseSeqOutDim_cons (inDim : ℕ) (layer : DenseLayerSpec) (rest : List DenseLayerSpec) :
    denseSeqOutDim inDim (layer :: rest) = denseSeqOutDim layer.nodes rest := rfl

/-- Trainable parameters `(W^(m), b^(m), γ^(m), β^(m))` of one hidden dense block with
affine transformation and LayerNorm scale/shift. -/
@[ext]
structure DenseHiddenParams (inDim : ℕ) (spec : DenseLayerSpec) where
  /-- Affine layer `ℝ^inDim → ℝ^{spec.nodes}`. -/
  affine : NeuralNetwork.AffineLayer inDim spec.nodes
  /-- LayerNorm scale vector `γ`. -/
  normScale : Fin spec.nodes → ℝ
  /-- LayerNorm shift vector `β`. -/
  normShift : Fin spec.nodes → ℝ

/-- Typed stack of hidden dense-block parameters matching a `List DenseLayerSpec`. -/
inductive DenseStack : ℕ → List DenseLayerSpec → Type
  /-- Empty dense stack. -/
  | nil {inDim : ℕ} : DenseStack inDim []
  /-- Prepend one dense hidden block `DenseHiddenParams inDim layer`. -/
  | cons {inDim : ℕ} {layer : DenseLayerSpec} {rest : List DenseLayerSpec}
      (head : DenseHiddenParams inDim layer)
      (tail : DenseStack layer.nodes rest) :
      DenseStack inDim (layer :: rest)

/-- Binary dropout masks matching each hidden layer in a `List DenseLayerSpec`. -/
inductive DropoutMasks : List DenseLayerSpec → Type
  /-- Empty dropout mask sequence. -/
  | nil : DropoutMasks []
  /-- Prepend a Boolean keep/drop mask for one dense hidden layer. -/
  | cons {layer : DenseLayerSpec} {rest : List DenseLayerSpec}
      (mask : Fin layer.nodes → Bool)
      (tail : DropoutMasks rest) :
      DropoutMasks (layer :: rest)

/-- Trainable parameters `(W^(b), b^(b))` of the `1 × 1` bottleneck pointwise convolution. -/
@[ext]
structure BottleneckWeights (inChannels outChannels : ℕ) where
  /-- Pointwise weight matrix `W^(b) ∈ ℝ^{inChannels × outChannels}`. -/
  weight : Matrix (Fin inChannels) (Fin outChannels) ℝ
  /-- Bias vector `b^(b) ∈ ℝ^{outChannels}`. -/
  bias : Fin outChannels → ℝ

/-- Complete hyperparameter and shape specification of a Circular CNN architecture. -/
@[ext]
structure CircularCNNSpec where
  /-- Input angular sequence length `T₀`. -/
  inTime : ℕ
  /-- Input field channel count `C₀`. -/
  inChannels : ℕ
  /-- Sequence of multiscale circular convolutional layers. -/
  convLayers : List ConvLayerSpec
  /-- Whether SE channel attention is enabled after the convolutional stack. -/
  useAttention : Bool
  /-- Spatial-mixing kernel width `K_mix` used inside channel attention. -/
  attnMixKernelSize : ℕ
  /-- SE channel reduction ratio `r`. -/
  attnReduction : ℕ
  /-- LayerNorm numerical stability constant `ε`. -/
  layerNormEps : ℝ
  /-- Bottleneck `1 × 1` output channel count `N_b`. -/
  bottleneckChannels : ℕ
  /-- Sequence of hidden dense blocks in the MLP head. -/
  denseLayers : List DenseLayerSpec
  /-- Final output dimension `d_out`. -/
  outDim : ℕ
  /-- `true` for classification (softmax output), `false` for linear regression output. -/
  isClassification : Bool

namespace CircularCNNSpec

/-- Angular sequence length `T_L` after the circular convolutional stack. -/
def convOutTime (spec : CircularCNNSpec) : ℕ :=
  convSeqOutTime spec.inTime spec.convLayers

lemma convOutTime_def (spec : CircularCNNSpec) :
    spec.convOutTime = convSeqOutTime spec.inTime spec.convLayers := rfl

@[simp, grind =]
lemma convOutTime_eq (spec : CircularCNNSpec) :
    spec.convOutTime = convSeqOutTime spec.inTime spec.convLayers := rfl

/-- Channel count `C_L` after the circular convolutional stack. -/
def convOutChannels (spec : CircularCNNSpec) : ℕ :=
  convSeqOutChannels spec.inChannels spec.convLayers

lemma convOutChannels_def (spec : CircularCNNSpec) :
    spec.convOutChannels = convSeqOutChannels spec.inChannels spec.convLayers := rfl

@[simp, grind =]
lemma convOutChannels_eq (spec : CircularCNNSpec) :
    spec.convOutChannels = convSeqOutChannels spec.inChannels spec.convLayers := rfl

/-- Flattened feature vector dimension `d₀ = T_L * N_b` entering the MLP head. -/
def flattenDim (spec : CircularCNNSpec) : ℕ :=
  spec.convOutTime * spec.bottleneckChannels

lemma flattenDim_def (spec : CircularCNNSpec) :
    spec.flattenDim = spec.convOutTime * spec.bottleneckChannels := rfl

@[simp, grind =]
lemma flattenDim_eq (spec : CircularCNNSpec) :
    spec.flattenDim = spec.convOutTime * spec.bottleneckChannels := rfl

/-- Hidden representation dimension `d_M` entering the final output affine layer. -/
def mlpOutDim (spec : CircularCNNSpec) : ℕ :=
  denseSeqOutDim spec.flattenDim spec.denseLayers

lemma mlpOutDim_def (spec : CircularCNNSpec) :
    spec.mlpOutDim = denseSeqOutDim spec.flattenDim spec.denseLayers := rfl

@[simp, grind =]
lemma mlpOutDim_eq (spec : CircularCNNSpec) :
    spec.mlpOutDim = denseSeqOutDim spec.flattenDim spec.denseLayers := rfl

/-- Reduced SE attention hidden channel width `⌊C_L / r⌋`. -/
def attnHiddenChannels (spec : CircularCNNSpec) : ℕ :=
  spec.convOutChannels / spec.attnReduction

lemma attnHiddenChannels_def (spec : CircularCNNSpec) :
    spec.attnHiddenChannels = spec.convOutChannels / spec.attnReduction := rfl

@[simp, grind =]
lemma attnHiddenChannels_eq (spec : CircularCNNSpec) :
    spec.attnHiddenChannels = spec.convOutChannels / spec.attnReduction := rfl

end CircularCNNSpec

/-- Complete trainable parameter collection `θ` for a `CircularCNNSpec`. -/
@[ext]
structure CircularCNNWeights (spec : CircularCNNSpec) where
  /-- Convolutional layer weights `{W^(ℓ), b^(ℓ)}`. -/
  convStack : ConvStack spec.inChannels spec.convOutChannels spec.convLayers
  /-- Optional SE channel attention block `{W_mix, b_mix, γ, β, W₁, b₁, W₂, b₂}`. -/
  attention : Option (NeuralNetwork.ChannelAttentionBlock
    spec.convOutChannels spec.attnMixKernelSize spec.attnHiddenChannels)
  /-- Bottleneck `1 × 1` convolution weights `{W^(b), b^(b)}`. -/
  bottleneck : BottleneckWeights spec.convOutChannels spec.bottleneckChannels
  /-- Hidden dense layer stack `{W^(m), b^(m), γ^(m), β^(m)}`. -/
  denseStack : DenseStack spec.flattenDim spec.denseLayers
  /-- Final output affine layer `{W^(out), b^(out)}`. -/
  outputLayer : NeuralNetwork.AffineLayer spec.mlpOutDim spec.outDim

/-- Execution mode controlling whether dropout is active (`train`) or bypassed (`eval`). -/
inductive NetworkRunMode
  | eval
  | train
  deriving DecidableEq

instance : Fintype NetworkRunMode :=
  Fintype.ofEquiv Bool
    ⟨fun b ↦ if b then .train else .eval,
     fun m ↦ match m with | .eval => false | .train => true,
     fun b ↦ by cases b <;> rfl,
     fun m ↦ by cases m <;> rfl⟩

/-- Three-class confusion matrix counts `(i, j) ↦ count(true = i, pred = j)`. -/
@[ext]
structure ConfusionCounts where
  /-- Entry `counts i j` counting test samples of true class `i` predicted as class `j`. -/
  counts : Fin 3 → Fin 3 → ℕ

/-- Input-output shape and dataset size specification of an inverse-scattering task. -/
@[ext]
structure ExperimentTaskSpec where
  /-- Input channel count `C₀`. -/
  channels : ℕ
  /-- Input angular sample count `T₀`. -/
  timeSteps : ℕ
  /-- Total dataset sample count `N`. -/
  datasetSize : ℕ
  /-- Target output dimension (`3` for classification, `5`/`6`/`13`/`14` for regression). -/
  outDim : ℕ
  /-- Task indicator (`true` for classification, `false` for regression). -/
  isClassification : Bool

/-- Summary scores across train, validation, and test splits for one metric row. -/
@[ext]
structure SplitMetricsRow where
  /-- Metric score on the training split. -/
  trainScore : ℝ
  /-- Metric score on the validation split. -/
  validScore : ℝ
  /-- Metric score on the test split. -/
  testScore : ℝ

/-- Robustness metrics at one relative Gaussian noise level. -/
@[ext]
structure NoiseMetricsRow where
  /-- Relative Gaussian noise fraction (e.g. `0.005` for `0.5%`). -/
  noiseLevel : ℝ
  /-- Coefficient of determination `R²` in percent. -/
  r2Pct : ℝ
  /-- Root mean squared error `RMSE`. -/
  rmse : ℝ

/-- Concrete non-vacuity witnesses for `NetworkRunMode`, `ConfusionCounts`, `ExperimentTaskSpec`,
`SplitMetricsRow`, `NoiseMetricsRow`, `CircularCNNSpec`, `CircularCNNWeights`,
and `DropoutMasks`. -/
theorem specs_nonempty_witness :
    NetworkRunMode.eval ≠ NetworkRunMode.train ∧
      (∃ c : ConfusionCounts, c.counts 0 0 = 1) ∧
      (∃ t : ExperimentTaskSpec,
        t.channels = 2 ∧ t.timeSteps = 32 ∧ t.datasetSize = 90000 ∧
          t.outDim = 3 ∧ t.isClassification = true) ∧
      (∃ r : SplitMetricsRow, r.trainScore < r.testScore) ∧
      (∃ n : NoiseMetricsRow, 0 < n.noiseLevel ∧ 0 < n.rmse) ∧
      (∃ s : CircularCNNSpec,
        s.convOutTime = s.inTime ∧
          s.convOutChannels = s.inChannels ∧
          s.flattenDim = s.inTime * s.bottleneckChannels ∧
          s.mlpOutDim = s.flattenDim ∧
          s.attnHiddenChannels = s.inChannels / s.attnReduction ∧
          Nonempty (CircularCNNWeights s) ∧
          Nonempty (DropoutMasks s.denseLayers)) := by
  refine ⟨by decide, ⟨⟨fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0⟩, rfl⟩,
    ⟨⟨2, 32, 90000, 3, true⟩, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨⟨0.9, 0.95, 0.98⟩, by norm_num⟩,
    ⟨⟨0.005, 99.9, 0.06⟩, by norm_num, by norm_num⟩, ?_⟩
  let spec : CircularCNNSpec :=
    { inTime := 32
      inChannels := 2
      convLayers := []
      useAttention := false
      attnMixKernelSize := 3
      attnReduction := 1
      layerNormEps := 1e-3
      bottleneckChannels := 16
      denseLayers := []
      outDim := 3
      isClassification := true }
  refine ⟨spec, rfl, rfl, rfl, rfl, rfl, ⟨?_⟩, ⟨DropoutMasks.nil⟩⟩
  exact
    { convStack := ConvStack.nil
      attention := none
      bottleneck := ⟨0, 0⟩
      denseStack := DenseStack.nil
      outputLayer := ⟨0, 0⟩ }

end ArchitectureAndExperimentSpecs

end Papers.arxiv_2511_20681
