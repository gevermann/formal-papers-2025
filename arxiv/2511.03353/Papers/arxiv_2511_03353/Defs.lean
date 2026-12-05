module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Thomas Leblé,
"The hexagonal lattice is universally locally optimal", arXiv:2511.03353 (v1),
https://arxiv.org/abs/2511.03353. Original paper copyright (c) 2025 Thomas Leblé,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Geometry.SpherePacking.PlanarHexCovering
public import PaperLib.NumberTheory.GeometryOfNumbers.VoronoiCovering
public import Papers.arxiv_2511_03353.HexagonDesign
public import TauCeti.Algebra.Module.ZLattice.Covolume
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.OpenHalfLine
public import TauCeti.Analysis.CompletelyMonotone.Power

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Canonical Hexagonal Lattice, Voronoi Domains, Perturbations, Energy, and c.m.s.d. Potentials

Foundational objects for the local universal optimality of the planar covolume-1 hexagonal lattice
`A₂`: the minimal lattice distance `rStar = √(2 / √3)`, the covolume-1 `ℤ`-lattice `hexSubmodule`
and its dual `dualHexSubmodule` (obtained by a 90° rotation), their Voronoi cells `hexVoronoiCell`
and `dualVoronoiCell`, shells and second-shell distance `rStarSecond = rStar * √3`, bounded and
periodic perturbations, the configuration interaction energy `configEnergy` in `EReal`, Gaussian and
Riesz potentials, and completely monotonic functions of square distance (`IsCMSDPotential`) with
their canonical Bernstein measures (`bernsteinMeasure`).

## Main declarations

- **Lattice geometry**: `rStar`, `rStarSecond`, `hexSigma`, `hexTau`, `hexBasis`,
  `hexSubmodule`, `hexLatticeSet`, `planarRot90`, `dualHexSubmodule`, `hexVoronoiCell`,
  `dualVoronoiCell`, `firstHexShell`, `firstDualShell`.
- **Perturbations & energy**: `perturbedLattice`, `perturbationNorm`, `IsLatticePeriodic`,
  `configEnergy`, `gaussianPot`, `gaussianFn`, `gaussianEnergy`, `rieszPot`.
- **c.m.s.d. & Bernstein measure**: `IsCMSDPotential`, `RepresentsGaussianMixture`,
  `bernsteinMeasure`, `existsUnique_representsGaussianMixture_of_isCMSDPotential`,
  `isCMSDPotential_rieszPot`.

## Source correspondence

Corresponds to `localopt_with_CM_all.tex` (`arXiv:2511.03353v1`):
- `Introduction`, `figH`: `rStar`, `hexSigma`, `hexTau`, `hexSubmodule`, `hexVoronoiCell`.
- `def:Ef`: `configEnergy`, `gaussianEnergy`.
- `eq:pp100`, `def:periodic`: `perturbedLattice`, `perturbationNorm`, `IsLatticePeriodic`.
- `def:muf`, `eq:Ws`: `IsCMSDPotential`, `RepresentsGaussianMixture`, `bernsteinMeasure`,
  `rieszPot`.
- `sec:conventionFourier`: `planarRot90`, `dualHexSubmodule`, `dualVoronoiCell`.
- `HighShellsBig`: `rStarSecond`, `firstHexShell`, `firstDualShell`.
-/

@[expose] public section

namespace Papers.arxiv_2511_03353

open MeasureTheory Filter Topology
open scoped InnerProductSpace NNReal ENNReal Pointwise

/-! ### Minimal distance, covolume-1 hexagonal lattice, and `90°` rotation -/

section HexLatticeGeometry

/-- Minimal nonzero distance `r_* = √(2 / √3)` of the covolume-1 planar hexagonal lattice `A₂`. -/
noncomputable def rStar : ℝ := Real.sqrt (2 / Real.sqrt 3)

theorem rStar_def : rStar = Real.sqrt (2 / Real.sqrt 3) := rfl

/-- Positivity of the minimal lattice spacing `rStar`. -/
theorem rStar_pos : 0 < rStar := by
  rw [rStar_def]
  exact Real.sqrt_pos.mpr (by positivity)

/-- Nonzeroness of `rStar`. -/
theorem rStar_ne_zero : rStar ≠ 0 := rStar_pos.ne'

/-- Exact square `rStar ^ 2 = 2 / √3`. -/
theorem rStar_sq : rStar ^ 2 = 2 / Real.sqrt 3 := by
  rw [rStar_def, Real.sq_sqrt (by positivity)]

/-- Fourth power identity `rStar ^ 4 = 4 / 3`. -/
theorem rStar_pow_four : rStar ^ 4 = 4 / 3 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, rStar_sq, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Second smallest nonzero distance `r_{**} = r_* * √3` of `A₂`. -/
noncomputable def rStarSecond : ℝ := rStar * Real.sqrt 3

theorem rStarSecond_def : rStarSecond = rStar * Real.sqrt 3 := rfl

/-- Exact square `rStarSecond ^ 2 = 3 * rStar ^ 2`. -/
theorem rStarSecond_sq : rStarSecond ^ 2 = 3 * rStar ^ 2 := by
  rw [rStarSecond_def, mul_pow, Real.sq_sqrt (by norm_num)]
  ring

/-- Positivity of `rStarSecond`. -/
theorem rStarSecond_pos : 0 < rStarSecond := by
  rw [rStarSecond_def]
  exact mul_pos rStar_pos (Real.sqrt_pos.mpr (by norm_num))

/-- First generator `σ = r_* (1, 0)` of the covolume-1 hexagonal lattice `A₂`. -/
noncomputable def hexSigma : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![rStar, 0]

theorem hexSigma_def : hexSigma = WithLp.toLp 2 ![rStar, 0] := rfl

@[simp, grind =]
theorem hexSigma_apply (i : Fin 2) : hexSigma i = ![rStar, 0] i := rfl

/-- Second generator `τ = r_* (1 / 2, √3 / 2)` of the covolume-1 hexagonal lattice `A₂`. -/
noncomputable def hexTau : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![rStar / 2, rStar * Real.sqrt 3 / 2]

theorem hexTau_def : hexTau = WithLp.toLp 2 ![rStar / 2, rStar * Real.sqrt 3 / 2] := rfl

@[simp, grind =]
theorem hexTau_apply (i : Fin 2) : hexTau i = ![rStar / 2, rStar * Real.sqrt 3 / 2] i := rfl

/-- Norm of `hexSigma`. -/
@[simp, grind =]
theorem norm_hexSigma : ‖hexSigma‖ = rStar := by
  have hsq : ‖hexSigma‖ ^ 2 = rStar ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs]
  nlinarith [norm_nonneg hexSigma, rStar_pos]

/-- Norm of `hexTau`. -/
@[simp, grind =]
theorem norm_hexTau : ‖hexTau‖ = rStar := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : ‖hexTau‖ ^ 2 = rStar ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [hexTau_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith [h3]
  nlinarith [norm_nonneg hexTau, rStar_pos]

/-- Inner product `⟪hexSigma, hexTau⟫_ℝ = rStar ^ 2 / 2`. -/
theorem inner_hexSigma_hexTau : ⟪hexSigma, hexTau⟫_ℝ = rStar ^ 2 / 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [hexSigma_apply, hexTau_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.inner_apply, conj_trivial, mul_zero, add_zero]
  ring

/-- `hexSigma` is nonzero. -/
theorem hexSigma_ne_zero : hexSigma ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_hexSigma]
  exact rStar_ne_zero

/-- `hexTau` is nonzero. -/
theorem hexTau_ne_zero : hexTau ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_hexTau]
  exact rStar_ne_zero

/-- Real basis `(σ, τ)` of `ℝ²` generating the covolume-1 hexagonal lattice `A₂`. -/
noncomputable def hexBasis : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  EuclideanGeometry.planarHexBasis.map
    { toFun := fun v ↦ (rStar / 2) • v
      invFun := fun v ↦ (2 / rStar) • v
      map_add' := fun u v ↦ smul_add _ _ _
      map_smul' := fun c v ↦ smul_comm _ _ _
      left_inv := fun v ↦ by
        dsimp only
        rw [smul_smul, show (2 / rStar) * (rStar / 2) = 1 by field_simp [rStar_ne_zero], one_smul]
      right_inv := fun v ↦ by
        dsimp only
        rw [smul_smul, show (rStar / 2) * (2 / rStar) = 1 by field_simp [rStar_ne_zero], one_smul] }

theorem hexBasis_def :
    hexBasis = EuclideanGeometry.planarHexBasis.map
      { toFun := fun v ↦ (rStar / 2) • v
        invFun := fun v ↦ (2 / rStar) • v
        map_add' := fun u v ↦ smul_add _ _ _
        map_smul' := fun c v ↦ smul_comm _ _ _
        left_inv := fun v ↦ by
          dsimp only
          rw [smul_smul, show (2 / rStar) * (rStar / 2) = 1 by field_simp [rStar_ne_zero],
            one_smul]
        right_inv := fun v ↦ by
          dsimp only
          rw [smul_smul, show (rStar / 2) * (2 / rStar) = 1 by field_simp [rStar_ne_zero],
            one_smul] } := rfl

@[simp, grind =]
theorem hexBasis_zero : hexBasis 0 = hexSigma := by
  ext i
  fin_cases i <;> simp [hexBasis_def, EuclideanGeometry.planarHexBasis_zero]

@[simp, grind =]
theorem hexBasis_one : hexBasis 1 = hexTau := by
  ext i
  fin_cases i
  · simp [hexBasis_def, EuclideanGeometry.planarHexBasis_one]
  · simp [hexBasis_def, EuclideanGeometry.planarHexBasis_one]; ring

/-- The covolume-1 planar hexagonal lattice `A₂ = σ ℤ + τ ℤ` as a `ℤ`-submodule of `ℝ²`. -/
noncomputable def hexSubmodule : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℤ (Set.range hexBasis)

theorem hexSubmodule_def : hexSubmodule = Submodule.span ℤ (Set.range hexBasis) := rfl

/-- Underlying point set of `hexSubmodule` in `ℝ²`. -/
noncomputable def hexLatticeSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  EuclideanGeometry.scaledPlanarHexLattice rStar

theorem hexLatticeSet_def : hexLatticeSet = EuclideanGeometry.scaledPlanarHexLattice rStar := rfl

/-- `hexSubmodule` is discrete in `ℝ²`. -/
instance instDiscreteTopologyHexSubmodule : DiscreteTopology hexSubmodule :=
  inferInstanceAs (DiscreteTopology (Submodule.span ℤ (Set.range hexBasis)))

/-- `hexSubmodule` is a full `ℤ`-lattice in `ℝ²`. -/
instance instIsZLatticeHexSubmodule : IsZLattice ℝ hexSubmodule :=
  inferInstanceAs (IsZLattice ℝ (Submodule.span ℤ (Set.range hexBasis)))

/-- Integer-coordinate characterization of `hexSubmodule`. -/
theorem mem_hexSubmodule_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ hexSubmodule ↔ ∃ z : Fin 2 → ℤ, z 0 • hexSigma + z 1 • hexTau = x := by
  rw [hexSubmodule_def, Submodule.mem_span_range_iff_exists_fun]
  refine exists_congr fun z ↦ ?_
  rw [Fin.sum_univ_two, hexBasis_zero, hexBasis_one]

/-- Exact equality between `(hexSubmodule : Set _)` and
`EuclideanGeometry.scaledPlanarHexLattice rStar`. -/
theorem coe_hexSubmodule_eq_hexLatticeSet :
    (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2))) = hexLatticeSet := by
  ext x
  rw [SetLike.mem_coe, mem_hexSubmodule_iff, hexLatticeSet_def,
    EuclideanGeometry.mem_scaledPlanarHexLattice_iff]
  refine exists_congr fun z ↦ ?_
  constructor <;> intro h <;> ext i <;> fin_cases i
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    change EuclideanGeometry.euclideanLatticePoint (EuclideanGeometry.scaledPlanarHexMatrix rStar)
      z 0 = x 0
    rw [EuclideanGeometry.euclideanLatticePoint_scaledPlanarHexMatrix_apply_zero]
    simp [← Int.cast_smul_eq_zsmul ℝ] at h0
    linarith
  · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    change EuclideanGeometry.euclideanLatticePoint (EuclideanGeometry.scaledPlanarHexMatrix rStar)
      z 1 = x 1
    rw [EuclideanGeometry.euclideanLatticePoint_scaledPlanarHexMatrix_apply_one]
    simp [← Int.cast_smul_eq_zsmul ℝ] at h1
    linarith
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    rw [EuclideanGeometry.euclideanLatticePoint_scaledPlanarHexMatrix_apply_zero] at h0
    change (z 0 • hexSigma + z 1 • hexTau) 0 = x 0
    simp [← Int.cast_smul_eq_zsmul ℝ]
    linarith
  · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    rw [EuclideanGeometry.euclideanLatticePoint_scaledPlanarHexMatrix_apply_one] at h1
    change (z 0 • hexSigma + z 1 • hexTau) 1 = x 1
    simp [← Int.cast_smul_eq_zsmul ℝ]
    linarith

/-- Membership in `hexSubmodule` expressed in basis coordinates `hexBasis.repr`. -/
theorem mem_hexSubmodule_iff_repr {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ hexSubmodule ↔ ∀ i : Fin 2, ∃ m : ℤ, hexBasis.repr x i = m := by
  rw [mem_hexSubmodule_iff]
  constructor
  · rintro ⟨z, rfl⟩ i
    refine ⟨z i, ?_⟩
    rw [map_add, ← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, ← hexBasis_zero,
      ← hexBasis_one]
    simp only [Finsupp.coe_add, Pi.add_apply, map_smul, Module.Basis.repr_self,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> simp
  · intro h
    choose z hz using h
    refine ⟨z, ?_⟩
    have hx := (hexBasis.sum_repr x).symm
    rw [Fin.sum_univ_two, hz 0, hz 1, hexBasis_zero, hexBasis_one,
      Int.cast_smul_eq_zsmul ℝ, Int.cast_smul_eq_zsmul ℝ] at hx
    exact hx.symm

/-- `hexSubmodule` is countable. -/
instance instCountableHexSubmodule : Countable hexSubmodule := by
  have hinj : Function.Injective (fun x : hexSubmodule ↦
      fun i : Fin 2 ↦ ⌊hexBasis.repr (x : EuclideanSpace ℝ (Fin 2)) i⌋) := by
    intro x y hxy
    apply Subtype.ext
    apply hexBasis.repr.injective
    ext i
    obtain ⟨mx, hmx⟩ := mem_hexSubmodule_iff_repr.mp x.2 i
    obtain ⟨my, hmy⟩ := mem_hexSubmodule_iff_repr.mp y.2 i
    have hi := congrFun hxy i
    dsimp only at hi
    rw [hmx, hmy, Int.floor_intCast, Int.floor_intCast] at hi
    rw [hmx, hmy, hi]
  exact hinj.countable

/-- `hexSubmodule` is related to `EuclideanGeometry.planarHexAddSubgroup` by `(rStar / 2)`
scaling. -/
theorem hexSubmodule_eq_smul_planarHex :
    hexSubmodule =
      (rStar / 2) • Submodule.span ℤ (Set.range EuclideanGeometry.planarHexBasis) := by
  ext x
  rw [← SetLike.mem_coe (p := hexSubmodule), coe_hexSubmodule_eq_hexLatticeSet, hexLatticeSet_def,
    EuclideanGeometry.scaledPlanarHexLattice_eq_smul, Set.mem_smul_set,
    Submodule.mem_smul_pointwise_iff_exists]
  exact exists_congr fun u ↦ by
    rw [← SetLike.mem_coe, EuclideanGeometry.coe_span_int_range_planarHexBasis]

/-- The covolume of `hexSubmodule` in `ℝ²` equals `1`. -/
theorem covolume_hexSubmodule : ZLattice.covolume hexSubmodule volume = 1 := by
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : ZLattice.covolume hexSubmodule volume ^ 2 = 1 := by
    rw [hexSubmodule_def, ZLattice.covolume_span_sq_eq_det_gram hexBasis]
    rw [Matrix.det_fin_two]
    simp only [Matrix.gram_apply, hexBasis_zero, hexBasis_one, real_inner_self_eq_norm_sq,
      norm_hexSigma, norm_hexTau]
    have hts : ⟪hexTau, hexSigma⟫_ℝ = rStar ^ 2 / 2 :=
      (real_inner_comm hexSigma hexTau).trans inner_hexSigma_hexTau
    rw [inner_hexSigma_hexTau, hts]
    rw [show rStar ^ 2 * rStar ^ 2 - rStar ^ 2 / 2 * (rStar ^ 2 / 2) = (3 / 4) * rStar ^ 4 by ring,
      rStar_pow_four]
    norm_num
  have hcov_pos : 0 < ZLattice.covolume hexSubmodule volume := ZLattice.covolume_pos _ _
  nlinarith

/-- Norm-squared formula for integer combinations `z 0 • hexSigma + z 1 • hexTau`. -/
theorem norm_sq_hex_combo (z₀ z₁ : ℝ) :
    ‖z₀ • hexSigma + z₁ • hexTau‖ ^ 2 = rStar ^ 2 * (z₀ ^ 2 + z₀ * z₁ + z₁ ^ 2) := by
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hexSigma_apply, hexTau_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  nlinarith [rStar_sq, h3sq]

/-- Every nonzero point of `hexSubmodule` has Euclidean norm at least `rStar`. -/
theorem rStar_le_norm_of_mem_hexSubmodule {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ hexSubmodule) (hx0 : x ≠ 0) : rStar ≤ ‖x‖ := by
  rcases mem_hexSubmodule_iff.mp hx with ⟨z, rfl⟩
  have hz : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hx0
    simp [h.1, h.2]
  have hint : (1 : ℤ) ≤ z 0 ^ 2 + z 0 * z 1 + z 1 ^ 2 := by
    have hpos : (1 : ℤ) ≤ z 0 ^ 2 + z 1 ^ 2 := by
      rcases hz with h0 | h1
      · have := sq_pos_of_ne_zero h0; nlinarith [sq_nonneg (z 1)]
      · have := sq_pos_of_ne_zero h1; nlinarith [sq_nonneg (z 0)]
    nlinarith [sq_nonneg (z 0 + z 1)]
  have hreal : (1 : ℝ) ≤ (z 0 : ℝ) ^ 2 + (z 0 : ℝ) * (z 1 : ℝ) + (z 1 : ℝ) ^ 2 := by
    exact_mod_cast hint
  have hsq : rStar ^ 2 ≤ ‖z 0 • hexSigma + z 1 • hexTau‖ ^ 2 := by
    rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, norm_sq_hex_combo]
    nlinarith [rStar_sq, Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)]
  nlinarith [norm_nonneg (z 0 • hexSigma + z 1 • hexTau), rStar_pos]

/-- Every point of `hexSubmodule` other than `0` and the first shell has norm at least
`rStarSecond = rStar * √3`. -/
theorem rStarSecond_le_norm_of_mem_hexSubmodule {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ hexSubmodule) (hx0 : x ≠ 0) (hne : ‖x‖ ≠ rStar) : rStarSecond ≤ ‖x‖ := by
  rcases mem_hexSubmodule_iff.mp hx with ⟨z, rfl⟩
  have hz : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hx0
    simp [h.1, h.2]
  have h1 : (1 : ℤ) ≤ z 0 ^ 2 + z 0 * z 1 + z 1 ^ 2 := by
    have hpos : (1 : ℤ) ≤ z 0 ^ 2 + z 1 ^ 2 := by
      rcases hz with h0 | h1
      · have := sq_pos_of_ne_zero h0; nlinarith [sq_nonneg (z 1)]
      · have := sq_pos_of_ne_zero h1; nlinarith [sq_nonneg (z 0)]
    nlinarith [sq_nonneg (z 0 + z 1)]
  have hne1 : z 0 ^ 2 + z 0 * z 1 + z 1 ^ 2 ≠ 1 := by
    intro heq
    apply hne
    have hsq : ‖z 0 • hexSigma + z 1 • hexTau‖ ^ 2 = rStar ^ 2 := by
      rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, norm_sq_hex_combo]
      have heqR : (z 0 : ℝ) ^ 2 + (z 0 : ℝ) * (z 1 : ℝ) + (z 1 : ℝ) ^ 2 = 1 := by
        exact_mod_cast heq
      rw [heqR, mul_one]
    nlinarith [norm_nonneg (z 0 • hexSigma + z 1 • hexTau), rStar_pos]
  have hne2 : z 0 ^ 2 + z 0 * z 1 + z 1 ^ 2 ≠ 2 := by
    intro heq
    have hdecomp : (z 0 - z 1) ^ 2 = 2 + 3 * (-(z 0 * z 1)) := by linarith
    have hmod : ((z 0 - z 1) ^ 2) % 3 = 2 := by rw [hdecomp]; omega
    have hsq3 : ∀ k : ℤ, k ^ 2 % 3 ≠ 2 := fun k ↦ by
      have hid : k ^ 2 = (k % 3) ^ 2 + 3 * (2 * (k / 3) * (k % 3) + 3 * (k / 3) ^ 2) := by
        conv_lhs => rw [← Int.emod_add_mul_ediv k 3]
        ring
      rw [hid, Int.add_mul_emod_self_left]
      have hk : 0 ≤ k % 3 := Int.emod_nonneg k (by norm_num : (3 : ℤ) ≠ 0)
      have hk3 : k % 3 < 3 := Int.emod_lt_of_pos k (by norm_num : (0 : ℤ) < 3)
      interval_cases (k % 3) <;> norm_num
    exact hsq3 (z 0 - z 1) hmod
  have h3 : (3 : ℤ) ≤ z 0 ^ 2 + z 0 * z 1 + z 1 ^ 2 := by omega
  have h3R : (3 : ℝ) ≤ (z 0 : ℝ) ^ 2 + (z 0 : ℝ) * (z 1 : ℝ) + (z 1 : ℝ) ^ 2 := by
    exact_mod_cast h3
  have hsq : rStarSecond ^ 2 ≤ ‖z 0 • hexSigma + z 1 • hexTau‖ ^ 2 := by
    rw [rStarSecond_sq, ← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, norm_sq_hex_combo]
    nlinarith [sq_nonneg rStar]
  nlinarith [norm_nonneg (z 0 • hexSigma + z 1 • hexTau), rStarSecond_pos]

/-- Counterclockwise `90°` rotation `(x₀, x₁) ↦ (-x₁, x₀)` on `ℝ²` as a linear isometry. -/
noncomputable def planarRot90 : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := WithLp.toLp 2 ![-v 1, v 0]
  invFun v := WithLp.toLp 2 ![v 1, -v 0]
  map_add' u v := by
    ext i
    fin_cases i
    · simp; ring
    · simp
  map_smul' c v := by ext i; fin_cases i <;> simp
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  norm_map' v := by
    change ‖WithLp.toLp 2 ![-v 1, v 0]‖ = ‖v‖
    have hsq : ‖WithLp.toLp 2 ![-v 1, v 0]‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [Real.norm_eq_abs]; ring
    nlinarith [norm_nonneg v, norm_nonneg (WithLp.toLp 2 ![-v 1, v 0])]

theorem planarRot90_def (v : EuclideanSpace ℝ (Fin 2)) :
    planarRot90 v = WithLp.toLp 2 ![-v 1, v 0] := rfl

@[simp, grind =]
theorem planarRot90_apply (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    planarRot90 v i = ![-v 1, v 0] i := rfl

@[simp, grind =]
theorem planarRot90_symm_apply (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    planarRot90.symm v i = ![v 1, -v 0] i := rfl

/-- `planarRot90 v` is orthogonal to `v`. -/
@[simp]
theorem inner_planarRot90_self (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪planarRot90 v, v⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [planarRot90_apply, mul_comm]

/-- Skew-symmetry of `planarRot90` with respect to the Euclidean inner product. -/
theorem inner_planarRot90_left (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪planarRot90 u, v⟫_ℝ = -⟪u, planarRot90 v⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [planarRot90_apply, mul_comm]

/-- Dual lattice `Â₂ = ZLattice.dual hexSubmodule` of the covolume-1 hexagonal lattice. -/
noncomputable abbrev dualHexSubmodule : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
  ZLattice.dual hexSubmodule

/-- `planarRot90 hexSigma` pairs with `hexTau` to `1`. -/
theorem inner_planarRot90_hexSigma_hexTau :
    ⟪planarRot90 hexSigma, hexTau⟫_ℝ = 1 := by
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3pos : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [planarRot90_apply, hexSigma_apply, hexTau_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, RCLike.inner_apply, conj_trivial, neg_zero, mul_zero, zero_add]
  rw [show rStar * Real.sqrt 3 / 2 * rStar = rStar ^ 2 * Real.sqrt 3 / 2 by ring, rStar_sq]
  field_simp [h3pos]

/-- `planarRot90 hexTau` pairs with `hexSigma` to `-1`. -/
theorem inner_planarRot90_hexTau_hexSigma :
    ⟪planarRot90 hexTau, hexSigma⟫_ℝ = -1 := by
  rw [inner_planarRot90_left, real_inner_comm, inner_planarRot90_hexSigma_hexTau]

/-- Exact identification: `k ∈ dualHexSubmodule` iff `planarRot90.symm k ∈ hexSubmodule`. -/
theorem mem_dualHexSubmodule_iff {k : EuclideanSpace ℝ (Fin 2)} :
    k ∈ dualHexSubmodule ↔ planarRot90.symm k ∈ hexSubmodule := by
  rw [ZLattice.mem_dual]
  constructor
  · intro hk
    obtain ⟨m₀, hm₀⟩ := hk hexSigma (mem_hexSubmodule_iff.mpr ⟨![1, 0], by simp⟩)
    obtain ⟨m₁, hm₁⟩ := hk hexTau (mem_hexSubmodule_iff.mpr ⟨![0, 1], by simp⟩)
    have hEq : k = (m₁ : ℝ) • planarRot90 hexSigma + (-m₀ : ℝ) • planarRot90 hexTau := by
      let d := k - ((m₁ : ℝ) • planarRot90 hexSigma + (-m₀ : ℝ) • planarRot90 hexTau)
      have hdσ : ⟪d, hexSigma⟫_ℝ = 0 := by
        simp only [d, inner_sub_left, inner_add_left, real_inner_smul_left,
          inner_planarRot90_self, mul_zero, zero_add, inner_planarRot90_hexTau_hexSigma, hm₀]
        ring
      have hdτ : ⟪d, hexTau⟫_ℝ = 0 := by
        simp only [d, inner_sub_left, inner_add_left, real_inner_smul_left,
          inner_planarRot90_self, mul_zero, add_zero, inner_planarRot90_hexSigma_hexTau, hm₁]
        ring
      have hdσ' : d 0 * rStar = 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two] at hdσ
        simp only [hexSigma_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          RCLike.inner_apply, conj_trivial] at hdσ
        linarith
      have hd0 : d 0 = 0 := (mul_eq_zero.mp hdσ').resolve_right rStar_ne_zero
      have hdτ' : d 1 * (rStar * Real.sqrt 3 / 2) = 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two] at hdτ
        simp only [hexTau_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hd0,
          RCLike.inner_apply, conj_trivial, mul_zero, zero_add] at hdτ
        linarith
      have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have hprod_ne : rStar * Real.sqrt 3 / 2 ≠ 0 := by positivity [rStar_pos]
      have hd1 : d 1 = 0 := (mul_eq_zero.mp hdτ').resolve_right hprod_ne
      have hdzero : d = 0 := by ext i; fin_cases i <;> [exact hd0; exact hd1]
      exact sub_eq_zero.mp hdzero
    rw [mem_hexSubmodule_iff]
    refine ⟨![m₁, -m₀], ?_⟩
    have hsymm := congrArg planarRot90.symm hEq
    rw [map_add, map_smul, map_smul, LinearIsometryEquiv.symm_apply_apply,
      LinearIsometryEquiv.symm_apply_apply] at hsymm
    simp [← Int.cast_smul_eq_zsmul ℝ, hsymm]
  · intro hk y hy
    rcases mem_hexSubmodule_iff.mp hk with ⟨w, hw⟩
    rcases mem_hexSubmodule_iff.mp hy with ⟨z, rfl⟩
    have hk_eq : k = (w 0 : ℝ) • planarRot90 hexSigma + (w 1 : ℝ) • planarRot90 hexTau := by
      have h := congrArg planarRot90 hw
      rw [LinearIsometryEquiv.apply_symm_apply, ← Int.cast_smul_eq_zsmul ℝ,
        ← Int.cast_smul_eq_zsmul ℝ, map_add, map_smul, map_smul] at h
      exact h.symm
    refine ⟨w 0 * z 1 - w 1 * z 0, ?_⟩
    rw [hk_eq]
    simp only [inner_add_left, inner_add_right, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left,
      real_inner_smul_right, inner_planarRot90_self, inner_planarRot90_hexSigma_hexTau,
      inner_planarRot90_hexTau_hexSigma, mul_zero, mul_one, mul_neg, Int.cast_sub, Int.cast_mul]
    ring

/-- The covolume of `dualHexSubmodule` equals `1`. -/
theorem covolume_dualHexSubmodule : ZLattice.covolume dualHexSubmodule volume = 1 := by
  rw [ZLattice.covolume_dual, covolume_hexSubmodule, inv_one]

end HexLatticeGeometry

/-! ### Voronoi cells `ℋ`, `Ω` and first shells `S*` -/

section VoronoiAndShells

/-- Fundamental Voronoi cell `ℋ` of the covolume-1 hexagonal lattice `hexSubmodule`. -/
noncomputable abbrev hexVoronoiCell : Set (EuclideanSpace ℝ (Fin 2)) :=
  ZLattice.voronoiCell hexSubmodule

/-- Fundamental Voronoi cell `Ω` of the dual lattice `dualHexSubmodule`. -/
noncomputable abbrev dualVoronoiCell : Set (EuclideanSpace ℝ (Fin 2)) :=
  ZLattice.voronoiCell dualHexSubmodule

/-- First shell of `hexSubmodule` consisting of its six shortest nonzero vectors of norm `rStar`.
-/
noncomputable def firstHexShell : Finset (EuclideanSpace ℝ (Fin 2)) := regularHexagon hexSigma

theorem firstHexShell_def : firstHexShell = regularHexagon hexSigma := rfl

/-- First shell of `dualHexSubmodule` consisting of its six shortest nonzero vectors of norm
`rStar`. -/
noncomputable def firstDualShell : Finset (EuclideanSpace ℝ (Fin 2)) :=
  regularHexagon (planarRot90 hexSigma)

theorem firstDualShell_def : firstDualShell = regularHexagon (planarRot90 hexSigma) := rfl

private lemma planarRot60_iter_one (x : EuclideanSpace ℝ (Fin 2)) :
    (EuclideanGeometry.planarRot60^[1]) x =
      WithLp.toLp 2 ![x 0 / 2 - (Real.sqrt 3 / 2) * x 1,
        (Real.sqrt 3 / 2) * x 0 + x 1 / 2] := by
  ext i; fin_cases i <;> simp

private lemma planarRot60_iter_two (x : EuclideanSpace ℝ (Fin 2)) :
    (EuclideanGeometry.planarRot60^[2]) x =
      WithLp.toLp 2 ![-x 0 / 2 - (Real.sqrt 3 / 2) * x 1,
        (Real.sqrt 3 / 2) * x 0 - x 1 / 2] := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext i; fin_cases i <;> simp [Function.iterate_succ_apply'] <;> ring_nf <;> rw [h3] <;> ring

private lemma planarRot60_iter_three (x : EuclideanSpace ℝ (Fin 2)) :
    (EuclideanGeometry.planarRot60^[3]) x = -x := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  change EuclideanGeometry.planarRot60 ((EuclideanGeometry.planarRot60^[2]) x) = -x
  rw [planarRot60_iter_two]
  ext i; fin_cases i <;> simp <;> ring_nf <;> rw [h3] <;> ring

private lemma planarRot60_iter_four (x : EuclideanSpace ℝ (Fin 2)) :
    (EuclideanGeometry.planarRot60^[4]) x = -(EuclideanGeometry.planarRot60^[1]) x := by
  change (EuclideanGeometry.planarRot60^[3 + 1]) x = _
  rw [Function.iterate_add_apply, planarRot60_iter_three]

private lemma planarRot60_iter_five (x : EuclideanSpace ℝ (Fin 2)) :
    (EuclideanGeometry.planarRot60^[5]) x = -(EuclideanGeometry.planarRot60^[2]) x := by
  change (EuclideanGeometry.planarRot60^[3 + 2]) x = _
  rw [Function.iterate_add_apply, planarRot60_iter_three]

private lemma planarRot60_hexSigma : EuclideanGeometry.planarRot60 hexSigma = hexTau := by
  ext i
  fin_cases i <;> simp [EuclideanGeometry.planarRot60_apply] ; ring

private lemma planarRot60_iter_two_hexSigma :
    (EuclideanGeometry.planarRot60^[2]) hexSigma = hexTau - hexSigma := by
  rw [planarRot60_iter_two]
  ext i
  fin_cases i
  · simp; ring
  · simp; ring

private lemma firstHexShell_eq_insert :
    firstHexShell =
      {hexSigma, hexTau, hexTau - hexSigma, -hexSigma, -hexTau, -(hexTau - hexSigma)} := by
  have h1 : (EuclideanGeometry.planarRot60^[1]) hexSigma = hexTau := planarRot60_hexSigma
  have h2 : (EuclideanGeometry.planarRot60^[2]) hexSigma = hexTau - hexSigma :=
    planarRot60_iter_two_hexSigma
  have h3 : (EuclideanGeometry.planarRot60^[3]) hexSigma = -hexSigma :=
    planarRot60_iter_three hexSigma
  have h4 : (EuclideanGeometry.planarRot60^[4]) hexSigma = -hexTau := by
    rw [planarRot60_iter_four, h1]
  have h5 : (EuclideanGeometry.planarRot60^[5]) hexSigma = -(hexTau - hexSigma) := by
    rw [planarRot60_iter_five, h2]
  ext s
  rw [firstHexShell_def, mem_regularHexagon_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨k, rfl⟩
    fin_cases k
    · left; rfl
    · right; left; exact h1
    · right; right; left; exact h2
    · right; right; right; left; exact h3
    · right; right; right; right; left; exact h4
    · right; right; right; right; right; exact h5
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
    · exact ⟨3, h3⟩
    · exact ⟨4, h4⟩
    · exact ⟨5, h5⟩

/-- Exact membership characterization of `firstHexShell`: vectors in `hexSubmodule` of norm
`rStar`. -/
theorem mem_firstHexShell_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ firstHexShell ↔ x ∈ hexSubmodule ∧ ‖x‖ = rStar := by
  constructor
  · intro hx
    have hnorm : ‖x‖ = rStar := by
      rw [firstHexShell_def] at hx
      rw [norm_of_mem_regularHexagon hx, norm_hexSigma]
    refine ⟨?_, hnorm⟩
    rw [firstHexShell_eq_insert] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact mem_hexSubmodule_iff.mpr ⟨![1, 0], by simp⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact mem_hexSubmodule_iff.mpr ⟨![0, 1], by simp⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact mem_hexSubmodule_iff.mpr ⟨![-1, 1], by simp [sub_eq_add_neg, add_comm]⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact mem_hexSubmodule_iff.mpr ⟨![-1, 0], by simp⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact mem_hexSubmodule_iff.mpr ⟨![0, -1], by simp⟩
    · rw [Finset.mem_singleton] at hx; subst hx
      exact mem_hexSubmodule_iff.mpr ⟨![1, -1], by simp [sub_eq_add_neg]⟩
  · rintro ⟨hx, hnorm⟩
    rcases mem_hexSubmodule_iff.mp hx with ⟨z, rfl⟩
    have hsq : (z 0 : ℝ) ^ 2 + (z 0 : ℝ) * (z 1 : ℝ) + (z 1 : ℝ) ^ 2 = 1 := by
      have h := congrArg (· ^ 2) hnorm
      rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, norm_sq_hex_combo] at h
      have hr2 : rStar ^ 2 ≠ 0 := pow_ne_zero 2 rStar_ne_zero
      exact mul_left_cancel₀ hr2 (by linarith)
    have hq : z 0 ^ 2 + z 0 * z 1 + z 1 ^ 2 = 1 := by exact_mod_cast hsq
    have h2 : (z 0 + z 1) ^ 2 + z 0 ^ 2 + z 1 ^ 2 = 2 := by linarith
    have hz0 : -1 ≤ z 0 ∧ z 0 ≤ 1 := by constructor <;> nlinarith [sq_nonneg (z 1)]
    have hz1 : -1 ≤ z 1 ∧ z 1 ≤ 1 := by constructor <;> nlinarith [sq_nonneg (z 0)]
    have hz0' : z 0 = -1 ∨ z 0 = 0 ∨ z 0 = 1 := by omega
    have hz1' : z 1 = -1 ∨ z 1 = 0 ∨ z 1 = 1 := by omega
    rw [firstHexShell_eq_insert]
    rcases hz0' with h0 | h0 | h0 <;> rcases hz1' with h1 | h1 | h1 <;>
      simp [h0, h1] at hq <;>
      simp [h0, h1, sub_eq_add_neg, add_comm]

/-- `firstHexShell` has cardinality `6`. -/
@[simp]
theorem card_firstHexShell : firstHexShell.card = 6 :=
  card_regularHexagon hexSigma_ne_zero

/-- `firstDualShell` equals the image of `firstHexShell` under `planarRot90`. -/
theorem firstDualShell_eq_image_planarRot90 :
    firstDualShell = firstHexShell.image planarRot90 := by
  have hcomm : ∀ x : EuclideanSpace ℝ (Fin 2),
      EuclideanGeometry.planarRot60 (planarRot90 x) =
        planarRot90 (EuclideanGeometry.planarRot60 x) := by
    intro x; ext i; fin_cases i <;>
      simp [EuclideanGeometry.planarRot60_apply, planarRot90_apply] <;> ring
  have hcomm_iter : ∀ n : ℕ, ∀ x : EuclideanSpace ℝ (Fin 2),
      (EuclideanGeometry.planarRot60^[n]) (planarRot90 x) =
        planarRot90 ((EuclideanGeometry.planarRot60^[n]) x) := by
    intro n x
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', hcomm]
  ext k
  rw [firstDualShell_def, mem_regularHexagon_iff, Finset.mem_image]
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨(EuclideanGeometry.planarRot60^[j.val]) hexSigma, ?_, (hcomm_iter j.val hexSigma).symm⟩
    rw [firstHexShell_def, mem_regularHexagon_iff]
    exact ⟨j, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    rw [firstHexShell_def, mem_regularHexagon_iff] at hs
    rcases hs with ⟨j, rfl⟩
    exact ⟨j, hcomm_iter j.val hexSigma⟩

/-- Exact membership characterization of `firstDualShell`: vectors in `dualHexSubmodule` of norm
`rStar`. -/
theorem mem_firstDualShell_iff {k : EuclideanSpace ℝ (Fin 2)} :
    k ∈ firstDualShell ↔ k ∈ dualHexSubmodule ∧ ‖k‖ = rStar := by
  rw [firstDualShell_eq_image_planarRot90, Finset.mem_image, mem_dualHexSubmodule_iff]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases mem_firstHexShell_iff.mp hs with ⟨hsL, hsn⟩
    refine ⟨by simpa using hsL, ?_⟩
    rw [LinearIsometryEquiv.norm_map, hsn]
  · rintro ⟨hk, hkn⟩
    refine ⟨planarRot90.symm k, mem_firstHexShell_iff.mpr ⟨hk, ?_⟩,
      planarRot90.apply_symm_apply k⟩
    rw [LinearIsometryEquiv.norm_map, hkn]

/-- `firstDualShell` has cardinality `6`. -/
@[simp]
theorem card_firstDualShell : firstDualShell.card = 6 :=
  card_regularHexagon (by
    rw [← norm_ne_zero_iff, LinearIsometryEquiv.norm_map, norm_hexSigma]
    exact rStar_ne_zero)

private lemma hexSubmodule_sector_cone {z₀ z₁ : ℤ} (hz : z₀ ≠ 0 ∨ z₁ ≠ 0) :
    ∃ m n : ℕ, 0 < m + n ∧
      (z₀ • hexSigma + z₁ • hexTau = (m : ℤ) • hexSigma + (n : ℤ) • hexTau ∨
       z₀ • hexSigma + z₁ • hexTau = (m : ℤ) • hexTau + (n : ℤ) • (hexTau - hexSigma) ∨
       z₀ • hexSigma + z₁ • hexTau = (m : ℤ) • (hexTau - hexSigma) + (n : ℤ) • (-hexSigma) ∨
       z₀ • hexSigma + z₁ • hexTau = (m : ℤ) • (-hexSigma) + (n : ℤ) • (-hexTau) ∨
       z₀ • hexSigma + z₁ • hexTau = (m : ℤ) • (-hexTau) + (n : ℤ) • (-(hexTau - hexSigma)) ∨
       z₀ • hexSigma + z₁ • hexTau =
         (m : ℤ) • (-(hexTau - hexSigma)) + (n : ℤ) • hexSigma) := by
  by_cases h0 : 0 ≤ z₀ <;> by_cases h1 : 0 ≤ z₁
  · refine ⟨z₀.toNat, z₁.toNat, by omega, Or.inl ?_⟩
    simp [Int.toNat_of_nonneg h0, Int.toNat_of_nonneg h1]
  · have h1' : z₁ < 0 := not_le.mp h1
    rcases le_total z₀ (-z₁) with hle | hle
    · refine ⟨(-z₀ - z₁).toNat, z₀.toNat, by omega,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))⟩
      rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg h0]
      module
    · refine ⟨(-z₁).toNat, (z₀ + z₁).toNat, by omega,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))⟩
      rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
      module
  · have h0' : z₀ < 0 := not_le.mp h0
    rcases le_total (-z₀) z₁ with hle | hle
    · refine ⟨(z₁ + z₀).toNat, (-z₀).toNat, by omega, Or.inr (Or.inl ?_)⟩
      rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
      module
    · refine ⟨z₁.toNat, (-z₀ - z₁).toNat, by omega, Or.inr (Or.inr (Or.inl ?_))⟩
      rw [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg (by omega)]
      module
  · have h0' : z₀ < 0 := not_le.mp h0
    have h1' : z₁ < 0 := not_le.mp h1
    refine ⟨(-z₀).toNat, (-z₁).toNat, by omega, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
    module

private lemma hex_sector_voronoi_ineq {u s₁ s₂ : EuclideanSpace ℝ (Fin 2)}
    (hs₁ : ‖s₁‖ = rStar) (hs₂ : ‖s₂‖ = rStar) (hdot : ⟪s₁, s₂⟫_ℝ = rStar ^ 2 / 2)
    (hu₁ : 2 * ⟪u, s₁⟫_ℝ ≤ rStar ^ 2) (hu₂ : 2 * ⟪u, s₂⟫_ℝ ≤ rStar ^ 2)
    (m n : ℕ) :
    ‖u‖ ≤ ‖u - ((m : ℤ) • s₁ + (n : ℤ) • s₂)‖ := by
  let x : EuclideanSpace ℝ (Fin 2) := (m : ℤ) • s₁ + (n : ℤ) • s₂
  have hxnorm : ‖x‖ ^ 2 = ((m : ℝ) ^ 2 + (m : ℝ) * (n : ℝ) + (n : ℝ) ^ 2) * rStar ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [x, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right]
    have hdot' : ⟪s₂, s₁⟫_ℝ = rStar ^ 2 / 2 := (real_inner_comm s₁ s₂).trans hdot
    rw [real_inner_self_eq_norm_sq s₁, real_inner_self_eq_norm_sq s₂, hs₁, hs₂, hdot, hdot']
    ring
  have h2ux : 2 * ⟪u, x⟫_ℝ ≤ ((m : ℝ) + (n : ℝ)) * rStar ^ 2 := by
    simp only [x, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast, inner_add_right,
      real_inner_smul_right]
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hquad : (m : ℝ) + (n : ℝ) ≤ (m : ℝ) ^ 2 + (m : ℝ) * (n : ℝ) + (n : ℝ) ^ 2 := by
    have hm : (m : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero m
    have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
    have hprod : (0 : ℝ) ≤ (m : ℝ) * (n : ℝ) := by positivity
    linarith
  have h2le : 2 * ⟪u, x⟫_ℝ ≤ ‖x‖ ^ 2 := by
    rw [hxnorm]
    nlinarith [sq_nonneg rStar]
  have hsq : ‖u‖ ^ 2 ≤ ‖u - x‖ ^ 2 := by
    rw [norm_sub_sq_real]
    linarith
  nlinarith [norm_nonneg u, norm_nonneg (u - x)]

/-- Explicit half-space characterization of the Voronoi cell `hexVoronoiCell` (`ℋ`) using the
three positive generator directions `hexSigma`, `hexTau`, `hexTau - hexSigma`. -/
theorem mem_hexVoronoiCell_iff {u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ hexVoronoiCell ↔
      |⟪u, hexSigma⟫_ℝ| ≤ rStar ^ 2 / 2 ∧
      |⟪u, hexTau⟫_ℝ| ≤ rStar ^ 2 / 2 ∧
      |⟪u, hexTau - hexSigma⟫_ℝ| ≤ rStar ^ 2 / 2 := by
  rw [ZLattice.mem_voronoiCell_iff]
  constructor
  · intro hu
    have hhalf : ∀ s ∈ firstHexShell, 2 * ⟪u, s⟫_ℝ ≤ rStar ^ 2 := by
      intro s hs
      obtain ⟨hsL, hsn⟩ := mem_firstHexShell_iff.mp hs
      have hle := hu s hsL
      have hsq : ‖u‖ ^ 2 ≤ ‖u - s‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg u) hle 2
      rw [norm_sub_sq_real, hsn] at hsq
      linarith
    have hσ := hhalf hexSigma (firstHexShell_eq_insert ▸ Finset.mem_insert_self _ _)
    have hσn := hhalf (-hexSigma) (firstHexShell_eq_insert ▸ by simp)
    have hτ := hhalf hexTau (firstHexShell_eq_insert ▸ by simp)
    have hτn := hhalf (-hexTau) (firstHexShell_eq_insert ▸ by simp)
    have hδ := hhalf (hexTau - hexSigma) (firstHexShell_eq_insert ▸ by simp)
    have hδn := hhalf (-(hexTau - hexSigma)) (firstHexShell_eq_insert ▸ by simp)
    simp only [inner_neg_right] at hσn hτn hδn
    refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · rintro ⟨hσ, hτ, hδ⟩ x hx
    rcases mem_hexSubmodule_iff.mp hx with ⟨z, rfl⟩
    by_cases hz : z 0 = 0 ∧ z 1 = 0
    · simp [hz.1, hz.2]
    have hne : z 0 ≠ 0 ∨ z 1 ≠ 0 := not_and_or.mp hz
    have hσ_pair := abs_le.mp hσ
    have hτ_pair := abs_le.mp hτ
    have hδ_pair := abs_le.mp hδ
    have hnormδ : ‖hexTau - hexSigma‖ = rStar := by
      rw [← planarRot60_iter_two_hexSigma]
      have hsq : ‖(EuclideanGeometry.planarRot60^[2]) hexSigma‖ = rStar := by
        rw [Function.iterate_succ_apply', Function.iterate_one, LinearIsometryEquiv.norm_map,
          LinearIsometryEquiv.norm_map, norm_hexSigma]
      exact hsq
    have hdotστ : ⟪hexSigma, hexTau⟫_ℝ = rStar ^ 2 / 2 := inner_hexSigma_hexTau
    have hdotτδ : ⟪hexTau, hexTau - hexSigma⟫_ℝ = rStar ^ 2 / 2 := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_hexTau, real_inner_comm, hdotστ]
      ring
    have hdotδσ : ⟪hexTau - hexSigma, -hexSigma⟫_ℝ = rStar ^ 2 / 2 := by
      have hts : ⟪hexTau, hexSigma⟫_ℝ = rStar ^ 2 / 2 :=
        (real_inner_comm hexSigma hexTau).trans hdotστ
      rw [inner_neg_right, inner_sub_left, real_inner_self_eq_norm_sq, norm_hexSigma, hts]
      ring
    rcases hexSubmodule_sector_cone hne with ⟨m, n, _, hcase⟩
    rcases hcase with heq | heq | heq | heq | heq | heq
    · rw [heq]
      exact hex_sector_voronoi_ineq norm_hexSigma norm_hexTau hdotστ (by linarith) (by linarith) m n
    · rw [heq]
      exact hex_sector_voronoi_ineq norm_hexTau hnormδ hdotτδ (by linarith) (by linarith) m n
    · rw [heq]
      exact hex_sector_voronoi_ineq hnormδ (by rw [norm_neg, norm_hexSigma]) hdotδσ
        (by linarith) (by rw [inner_neg_right]; linarith) m n
    · rw [heq]
      exact hex_sector_voronoi_ineq (by rw [norm_neg, norm_hexSigma])
        (by rw [norm_neg, norm_hexTau])
        (by rw [inner_neg_left, inner_neg_right, neg_neg, hdotστ])
        (by rw [inner_neg_right]; linarith) (by rw [inner_neg_right]; linarith) m n
    · rw [heq]
      exact hex_sector_voronoi_ineq (by rw [norm_neg, norm_hexTau]) (by rw [norm_neg, hnormδ])
        (by rw [inner_neg_left, inner_neg_right, neg_neg, hdotτδ])
        (by rw [inner_neg_right]; linarith) (by rw [inner_neg_right]; linarith) m n
    · rw [heq]
      exact hex_sector_voronoi_ineq (by rw [norm_neg, hnormδ]) norm_hexSigma
        (by rw [inner_neg_left, ← inner_neg_right]; exact hdotδσ)
        (by rw [inner_neg_right]; linarith) (by linarith) m n

/-- Circumradius bound: every point of `hexVoronoiCell` has norm at most `rStar / √3`. -/
theorem norm_le_of_mem_hexVoronoiCell {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ hexVoronoiCell) :
    ‖u‖ ≤ rStar / Real.sqrt 3 := by
  have h := mem_hexVoronoiCell_iff.mp hu
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : |u 0 * rStar| ≤ rStar ^ 2 / 2 := by
    have hinner : ⟪u, hexSigma⟫_ℝ = u 0 * rStar := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [hexSigma_apply, mul_comm]
    rw [← hinner]; exact h.1
  have hu0 : |u 0| ≤ rStar / 2 := by
    rw [abs_mul, abs_of_pos rStar_pos] at h0
    nlinarith [rStar_pos]
  have h1 : |u 0 * (rStar / 2) + u 1 * (rStar * Real.sqrt 3 / 2)| ≤ rStar ^ 2 / 2 := by
    have hinner : ⟪u, hexTau⟫_ℝ = u 0 * (rStar / 2) + u 1 * (rStar * Real.sqrt 3 / 2) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [hexTau_apply, mul_comm]
    rw [← hinner]; exact h.2.1
  have h2 : |u 0 * (-rStar / 2) + u 1 * (rStar * Real.sqrt 3 / 2)| ≤ rStar ^ 2 / 2 := by
    have hinner :
        ⟪u, hexTau - hexSigma⟫_ℝ = u 0 * (-rStar / 2) + u 1 * (rStar * Real.sqrt 3 / 2) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, hexTau_apply, hexSigma_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, sub_zero, RCLike.inner_apply, conj_trivial]
      ring
    rw [← hinner]; exact h.2.2
  have habs1 := abs_le.mp h1
  have habs2 := abs_le.mp h2
  have hcomb : |u 1 * (rStar * Real.sqrt 3)| ≤ rStar ^ 2 - |u 0 * rStar| := by
    rw [abs_le]
    constructor
    · cases abs_cases (u 0 * rStar) with
      | inl hc => linarith [habs1.1, habs2.1, hc.1]
      | inr hc => linarith [habs1.1, habs2.1, hc.1]
    · cases abs_cases (u 0 * rStar) with
      | inl hc => linarith [habs1.2, habs2.2, hc.1]
      | inr hc => linarith [habs1.2, habs2.2, hc.1]
  have hy_bound : Real.sqrt 3 * |u 1| ≤ rStar - |u 0| := by
    have hcomb' : |u 1| * (Real.sqrt 3 * rStar) ≤ rStar * rStar - |u 0| * rStar := by
      simpa [abs_mul, abs_of_pos rStar_pos, abs_of_pos h3pos, mul_comm, pow_two] using hcomb
    nlinarith [rStar_pos]
  have hnorm_sq : ‖u‖ ^ 2 ≤ (rStar / Real.sqrt 3) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    have hx : |u 0| ≤ rStar / 2 := hu0
    have hx0 : 0 ≤ |u 0| := abs_nonneg _
    have hy0 : 0 ≤ |u 1| := abs_nonneg _
    have h3hy2 : 3 * u 1 ^ 2 ≤ (rStar - |u 0|) ^ 2 := by
      have hsq1 : (Real.sqrt 3 * |u 1|) ^ 2 ≤ (rStar - |u 0|) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hy_bound 2
      rw [mul_pow, h3sq, sq_abs] at hsq1
      exact hsq1
    have hkey : 3 * (u 0 ^ 2 + u 1 ^ 2) ≤ rStar ^ 2 := by
      have hu0_sq : |u 0| ^ 2 = u 0 ^ 2 := sq_abs _
      nlinarith [mul_nonneg hx0 (show 0 ≤ rStar / 2 - |u 0| by linarith)]
    rw [div_pow, h3sq]
    linarith
  nlinarith [norm_nonneg u, div_nonneg rStar_pos.le h3pos.le]

/-- Explicit Voronoi vertex `(0, rStar / √3)` of `hexVoronoiCell`. -/
noncomputable def hexVoronoiVertex : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, rStar / Real.sqrt 3]

theorem hexVoronoiVertex_def :
    hexVoronoiVertex = WithLp.toLp 2 ![0, rStar / Real.sqrt 3] := rfl

/-- `hexVoronoiVertex` belongs to `hexVoronoiCell`. -/
theorem hexVoronoiVertex_mem_hexVoronoiCell : hexVoronoiVertex ∈ hexVoronoiCell := by
  rw [mem_hexVoronoiCell_iff]
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3ne : Real.sqrt 3 ≠ 0 := h3pos.ne'
  have hσ : ⟪hexVoronoiVertex, hexSigma⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [hexVoronoiVertex_def, RCLike.inner_apply, conj_trivial]
  have hτ : ⟪hexVoronoiVertex, hexTau⟫_ℝ = rStar ^ 2 / 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [hexVoronoiVertex_def, hexTau_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, conj_trivial, mul_zero, zero_add]
    field_simp [h3ne]
  have hδ : ⟪hexVoronoiVertex, hexTau - hexSigma⟫_ℝ = rStar ^ 2 / 2 := by
    rw [inner_sub_right, hτ, hσ, sub_zero]
  rw [hσ, hτ, hδ, abs_zero, abs_of_nonneg (by positivity)]
  exact ⟨by positivity, le_rfl, le_rfl⟩

/-- `dualVoronoiCell` (`Ω`) is the `90°` rotation of `hexVoronoiCell` (`ℋ`). -/
theorem mem_dualVoronoiCell_iff {ω : EuclideanSpace ℝ (Fin 2)} :
    ω ∈ dualVoronoiCell ↔ planarRot90.symm ω ∈ hexVoronoiCell := by
  rw [ZLattice.mem_voronoiCell_iff, ZLattice.mem_voronoiCell_iff]
  constructor
  · intro hω y hy
    have hy' : planarRot90 y ∈ dualHexSubmodule := by
      rw [mem_dualHexSubmodule_iff, LinearIsometryEquiv.symm_apply_apply]
      exact hy
    have hnorm := hω (planarRot90 y) hy'
    rw [LinearIsometryEquiv.norm_map,
      show planarRot90.symm ω - y = planarRot90.symm (ω - planarRot90 y) by
        simp [map_sub, LinearIsometryEquiv.symm_apply_apply],
      LinearIsometryEquiv.norm_map]
    exact hnorm
  · intro hω k hk
    have hk' : planarRot90.symm k ∈ hexSubmodule := mem_dualHexSubmodule_iff.mp hk
    have hnorm := hω (planarRot90.symm k) hk'
    rw [LinearIsometryEquiv.norm_map,
      show planarRot90.symm ω - planarRot90.symm k = planarRot90.symm (ω - k) by simp [map_sub],
      LinearIsometryEquiv.norm_map] at hnorm
    exact hnorm

/-- Circumradius bound: every point of `dualVoronoiCell` has norm at most `rStar / √3`. -/
theorem norm_le_of_mem_dualVoronoiCell {ω : EuclideanSpace ℝ (Fin 2)} (hω : ω ∈ dualVoronoiCell) :
    ‖ω‖ ≤ rStar / Real.sqrt 3 := by
  rw [← planarRot90.symm.norm_map]
  exact norm_le_of_mem_hexVoronoiCell (mem_dualVoronoiCell_iff.mp hω)

end VoronoiAndShells

/-! ### Perturbations, periodicity, and configuration energy -/

section PerturbationsAndEnergy

/-- Perturbed hexagonal lattice configuration `A₂ + p = {x + p(x) | x ∈ A₂}`. -/
def perturbedLattice (p : hexSubmodule → EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  Set.range fun x : hexSubmodule ↦ (x : EuclideanSpace ℝ (Fin 2)) + p x

theorem perturbedLattice_def (p : hexSubmodule → EuclideanSpace ℝ (Fin 2)) :
    perturbedLattice p = Set.range fun x : hexSubmodule ↦ (x : EuclideanSpace ℝ (Fin 2)) + p x :=
  rfl

@[simp, grind =]
theorem mem_perturbedLattice_iff {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)}
    {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ perturbedLattice p ↔ ∃ x : hexSubmodule, (x : EuclideanSpace ℝ (Fin 2)) + p x = y :=
  Iff.rfl

/-- Zero perturbation leaves `(hexSubmodule : Set _)` unchanged. -/
@[simp]
theorem perturbedLattice_zero :
    perturbedLattice (0 : hexSubmodule → EuclideanSpace ℝ (Fin 2)) = (hexSubmodule : Set _) := by
  ext y
  simp

/-- Uniform displacement size `‖p‖ = sup_{x ∈ A₂} ‖p(x)‖`. -/
noncomputable def perturbationNorm (p : hexSubmodule → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⨆ x : hexSubmodule, ‖p x‖

theorem perturbationNorm_def (p : hexSubmodule → EuclideanSpace ℝ (Fin 2)) :
    perturbationNorm p = ⨆ x : hexSubmodule, ‖p x‖ := rfl

/-- Boundedness plus `perturbationNorm p ≤ M` is equivalent to pointwise `‖p x‖ ≤ M`. -/
theorem bounded_and_perturbationNorm_le_iff {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)}
    {M : ℝ} :
    (BddAbove (Set.range fun x : hexSubmodule ↦ ‖p x‖) ∧ perturbationNorm p ≤ M) ↔
      ∀ x : hexSubmodule, ‖p x‖ ≤ M := by
  constructor
  · rintro ⟨hbdd, hle⟩ x
    exact (le_ciSup hbdd x).trans hle
  · intro h
    have hbdd : BddAbove (Set.range fun x : hexSubmodule ↦ ‖p x‖) :=
      ⟨M, Set.forall_mem_range.mpr h⟩
    exact ⟨hbdd, ciSup_le h⟩

/-- A perturbation `p` is `N A₂`-periodic when `p (x + N • y) = p x` for all `x, y ∈ A₂`. -/
def IsLatticePeriodic (N : ℕ) (p : hexSubmodule → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ x y : hexSubmodule, p (x + N • y) = p x

theorem isLatticePeriodic_def (N : ℕ) (p : hexSubmodule → EuclideanSpace ℝ (Fin 2)) :
    IsLatticePeriodic N p = ∀ x y : hexSubmodule, p (x + N • y) = p x := rfl

@[simp, grind =]
theorem isLatticePeriodic_iff {N : ℕ} {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)} :
    IsLatticePeriodic N p ↔ ∀ x y : hexSubmodule, p (x + N • y) = p x := Iff.rfl

/-- Whenever `∀ x, ‖p x‖ < rStar / 2` (in particular under `‖p‖ ≤ rStar / 20`), the displaced
map `x ↦ x + p x` is injective on `hexSubmodule`. -/
theorem injective_add_of_norm_lt {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)}
    (hp : ∀ x : hexSubmodule, ‖p x‖ < rStar / 2) :
    Function.Injective (fun x : hexSubmodule ↦ (x : EuclideanSpace ℝ (Fin 2)) + p x) := by
  intro x y hxy
  dsimp only at hxy
  by_contra hne
  have hsub_ne : (x : EuclideanSpace ℝ (Fin 2)) - y ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ hne (Subtype.ext h))
  have hge := rStar_le_norm_of_mem_hexSubmodule (hexSubmodule.sub_mem x.2 y.2) hsub_ne
  have heq : (x : EuclideanSpace ℝ (Fin 2)) - y = p y - p x := by
    calc (x : EuclideanSpace ℝ (Fin 2)) - y
        = ((x : EuclideanSpace ℝ (Fin 2)) + p x) - ((y : EuclideanSpace ℝ (Fin 2)) + p y) +
            (p y - p x) := by abel
      _ = p y - p x := by rw [hxy, sub_self, zero_add]
  have hlt : ‖p y - p x‖ < rStar := by
    have htri : ‖p y - p x‖ ≤ ‖p y‖ + ‖p x‖ := norm_sub_le _ _
    linarith [hp x, hp y]
  linarith [heq ▸ hge]

/-- Finite-ball energy quotient `(1 / |X ∩ B_r|) ∑_{x ≠ y ∈ X ∩ B_r} f(‖x - y‖)` in `EReal`
(returning `⊤` whenever `X ∩ B_r` is infinite or empty). -/
noncomputable def ballEnergy (f : ℝ → ℝ) (X : Set (EuclideanSpace ℝ (Fin 2))) (r : ℝ) : EReal :=
  by
    classical
    exact if h : (X ∩ Metric.ball 0 r).Finite ∧ (X ∩ Metric.ball 0 r).Nonempty then
      (((h.1.toFinset.card : ℝ)⁻¹ *
          ∑ x ∈ h.1.toFinset, ∑ y ∈ h.1.toFinset.erase x, f (dist x y) : ℝ) : EReal)
    else ⊤

theorem ballEnergy_def (f : ℝ → ℝ) (X : Set (EuclideanSpace ℝ (Fin 2))) (r : ℝ) :
    ballEnergy f X r = (by
      classical
      exact if h : (X ∩ Metric.ball 0 r).Finite ∧ (X ∩ Metric.ball 0 r).Nonempty then
        (((h.1.toFinset.card : ℝ)⁻¹ *
            ∑ x ∈ h.1.toFinset, ∑ y ∈ h.1.toFinset.erase x, f (dist x y) : ℝ) : EReal)
      else ⊤) := rfl

/-- Configuration interaction energy `E_f(X) = liminf_{r → ∞} ballEnergy f X r` in `EReal`. -/
noncomputable def configEnergy (f : ℝ → ℝ) (X : Set (EuclideanSpace ℝ (Fin 2))) : EReal :=
  Filter.liminf (ballEnergy f X) Filter.atTop

theorem configEnergy_def (f : ℝ → ℝ) (X : Set (EuclideanSpace ℝ (Fin 2))) :
    configEnergy f X = Filter.liminf (ballEnergy f X) Filter.atTop := rfl

/-- Radial Gaussian interaction potential `Φ_α(r) = exp (-π α r²)`. -/
noncomputable def gaussianPot (α r : ℝ) : ℝ := Real.exp (-Real.pi * α * r ^ 2)

theorem gaussianPot_def (α r : ℝ) : gaussianPot α r = Real.exp (-Real.pi * α * r ^ 2) := rfl

/-- Planar Gaussian interaction kernel `G_α(x) = Φ_α(‖x‖) = exp (-π α ‖x‖²)`. -/
noncomputable def gaussianFn (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-Real.pi * α * ‖x‖ ^ 2)

theorem gaussianFn_def (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gaussianFn α x = Real.exp (-Real.pi * α * ‖x‖ ^ 2) := rfl

/-- Exact relation `gaussianFn α x = gaussianPot α ‖x‖`. -/
@[simp, grind =]
theorem gaussianFn_eq_gaussianPot (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gaussianFn α x = gaussianPot α ‖x‖ := rfl

/-- Gaussian configuration energy `E_α(X) = E_{Φ_α}(X)` in `EReal`. -/
noncomputable def gaussianEnergy (α : ℝ) (X : Set (EuclideanSpace ℝ (Fin 2))) : EReal :=
  configEnergy (gaussianPot α) X

theorem gaussianEnergy_def (α : ℝ) (X : Set (EuclideanSpace ℝ (Fin 2))) :
    gaussianEnergy α X = configEnergy (gaussianPot α) X := rfl

/-- Riesz (power-law) interaction potential `f_s(r) = r ^ (-s)`. -/
noncomputable def rieszPot (s r : ℝ) : ℝ := r ^ (-s)

theorem rieszPot_def (s r : ℝ) : rieszPot s r = r ^ (-s) := rfl

end PerturbationsAndEnergy

/-! ### Completely monotonic functions of square distance and Bernstein measures -/

section CMSDPotentials

/-- A potential `f : ℝ → ℝ` is completely monotonic of square distance (`c.m.s.d.`) if
`f(r) = g(r²)` on `(0, ∞)` for a function `g : ℝ → ℝ` that is completely monotone on `(0, ∞)`. -/
def IsCMSDPotential (f : ℝ → ℝ) : Prop :=
  ∃ g : ℝ → ℝ, TauCeti.IsCompletelyMonotoneOnIoi g ∧ ∀ r : ℝ, 0 < r → f r = g (r ^ 2)

theorem isCMSDPotential_def (f : ℝ → ℝ) :
    IsCMSDPotential f =
      ∃ g : ℝ → ℝ, TauCeti.IsCompletelyMonotoneOnIoi g ∧ ∀ r : ℝ, 0 < r → f r = g (r ^ 2) := rfl

@[simp, grind =]
theorem isCMSDPotential_iff {f : ℝ → ℝ} :
    IsCMSDPotential f ↔
      ∃ g : ℝ → ℝ, TauCeti.IsCompletelyMonotoneOnIoi g ∧ ∀ r : ℝ, 0 < r → f r = g (r ^ 2) :=
  Iff.rfl

/-- A nonnegative Borel measure `W` on `ℝ≥0` represents `f` as a Gaussian mixture when
`f(r) = ∫_{[0, ∞)} exp (-π α r²) dW(α)` with integrability for every `r > 0`. -/
def RepresentsGaussianMixture (W : Measure ℝ≥0) (f : ℝ → ℝ) : Prop :=
  (∀ r : ℝ, 0 < r → Integrable (fun α : ℝ≥0 ↦ gaussianPot (α : ℝ) r) W) ∧
    ∀ r : ℝ, 0 < r → f r = ∫ α : ℝ≥0, gaussianPot (α : ℝ) r ∂W

theorem representsGaussianMixture_def (W : Measure ℝ≥0) (f : ℝ → ℝ) :
    RepresentsGaussianMixture W f =
      ((∀ r : ℝ, 0 < r → Integrable (fun α : ℝ≥0 ↦ gaussianPot (α : ℝ) r) W) ∧
        ∀ r : ℝ, 0 < r → f r = ∫ α : ℝ≥0, gaussianPot (α : ℝ) r ∂W) := rfl

@[simp, grind =]
theorem representsGaussianMixture_iff {W : Measure ℝ≥0} {f : ℝ → ℝ} :
    RepresentsGaussianMixture W f ↔
      (∀ r : ℝ, 0 < r → Integrable (fun α : ℝ≥0 ↦ gaussianPot (α : ℝ) r) W) ∧
        ∀ r : ℝ, 0 < r → f r = ∫ α : ℝ≥0, gaussianPot (α : ℝ) r ∂W := Iff.rfl

private noncomputable def scaleNNReal (c : ℝ) (hc : 0 ≤ c) : ℝ≥0 → ℝ≥0 :=
  fun x ↦ ⟨c * (x : ℝ), mul_nonneg hc x.2⟩

private lemma continuous_scaleNNReal {c : ℝ} (hc : 0 ≤ c) : Continuous (scaleNNReal c hc) :=
  Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _

private lemma scaleNNReal_comp_inv {c : ℝ} (hc : 0 < c) :
    scaleNNReal c hc.le ∘ scaleNNReal c⁻¹ (inv_nonneg.mpr hc.le) = id := by
  ext x
  exact mul_inv_cancel_left₀ hc.ne' (x : ℝ)

private lemma scaleNNReal_inv_comp {c : ℝ} (hc : 0 < c) :
    scaleNNReal c⁻¹ (inv_nonneg.mpr hc.le) ∘ scaleNNReal c hc.le = id := by
  ext x
  exact inv_mul_cancel_left₀ hc.ne' (x : ℝ)

private lemma representsLaplaceOnIoi_iff_representsGaussianMixture {g f : ℝ → ℝ}
    (hgf : ∀ r : ℝ, 0 < r → f r = g (r ^ 2)) (W : Measure ℝ≥0) :
    RepresentsGaussianMixture W f ↔
      TauCeti.RepresentsLaplaceOnIoi (W.map (scaleNNReal Real.pi Real.pi_pos.le)) g := by
  have hmeas : Measurable (scaleNNReal Real.pi Real.pi_pos.le) :=
    (continuous_scaleNNReal Real.pi_pos.le).measurable
  have hcont_exp : ∀ t : ℝ, Continuous (fun p : ℝ≥0 ↦ Real.exp (-(t * (p : ℝ)))) :=
    fun t ↦ by fun_prop
  rw [representsGaussianMixture_iff, TauCeti.representsLaplaceOnIoi_iff]
  have hint_equiv :
      (∀ r : ℝ, 0 < r → Integrable (fun α : ℝ≥0 ↦ gaussianPot (α : ℝ) r) W) ↔
        (∀ t : ℝ, 0 < t →
          Integrable (fun p : ℝ≥0 ↦ Real.exp (-(t * (p : ℝ))))
            (W.map (scaleNNReal Real.pi Real.pi_pos.le))) := by
    constructor
    · intro h r hr
      have hr' := h (Real.sqrt r) (Real.sqrt_pos.mpr hr)
      rw [integrable_map_measure (hcont_exp r).aestronglyMeasurable hmeas.aemeasurable]
      refine hr'.congr (Filter.Eventually.of_forall fun α ↦ ?_)
      change Real.exp (-Real.pi * (α : ℝ) * (Real.sqrt r) ^ 2) =
        Real.exp (-(r * (Real.pi * (α : ℝ))))
      rw [Real.sq_sqrt hr.le]; ring_nf
    · intro h r hr
      have ht := h (r ^ 2) (sq_pos_of_pos hr)
      rw [integrable_map_measure (hcont_exp (r ^ 2)).aestronglyMeasurable
        hmeas.aemeasurable] at ht
      refine ht.congr (Filter.Eventually.of_forall fun α ↦ ?_)
      change Real.exp (-(r ^ 2 * (Real.pi * (α : ℝ)))) =
        Real.exp (-Real.pi * (α : ℝ) * r ^ 2)
      ring_nf
  constructor
  · rintro ⟨hint, heq⟩
    refine ⟨hint_equiv.mp hint, fun t ht ↦ ?_⟩
    have hr := heq (Real.sqrt t) (Real.sqrt_pos.mpr ht)
    rw [hgf (Real.sqrt t) (Real.sqrt_pos.mpr ht), Real.sq_sqrt ht.le] at hr
    rw [hr, TauCeti.laplaceTransform_apply,
      integral_map hmeas.aemeasurable (hcont_exp t).aestronglyMeasurable]
    congr 1; ext α
    change Real.exp (-Real.pi * (α : ℝ) * (Real.sqrt t) ^ 2) =
      Real.exp (-(t * (Real.pi * (α : ℝ))))
    rw [Real.sq_sqrt ht.le]; ring_nf
  · rintro ⟨hint, heq⟩
    refine ⟨hint_equiv.mpr hint, fun r hr ↦ ?_⟩
    have ht := heq (r ^ 2) (sq_pos_of_pos hr)
    rw [hgf r hr, ht, TauCeti.laplaceTransform_apply,
      integral_map hmeas.aemeasurable (hcont_exp (r ^ 2)).aestronglyMeasurable]
    congr 1; ext α
    change Real.exp (-(r ^ 2 * (Real.pi * (α : ℝ)))) =
      Real.exp (-Real.pi * (α : ℝ) * r ^ 2)
    ring_nf

/-- Existence and uniqueness of the Bernstein Gaussian-mixture measure `W_f` for any c.m.s.d.
potential `f`. -/
theorem existsUnique_representsGaussianMixture_of_isCMSDPotential {f : ℝ → ℝ}
    (hf : IsCMSDPotential f) : ∃! W : Measure ℝ≥0, RepresentsGaussianMixture W f := by
  rcases isCMSDPotential_iff.mp hf with ⟨g, hg_cm, hgf⟩
  obtain ⟨μ, hμ, huniq⟩ := (TauCeti.hausdorff_bernstein_widder_onIoi_existsUnique g).mp hg_cm
  let W : Measure ℝ≥0 := μ.map (scaleNNReal Real.pi⁻¹ (inv_nonneg.mpr Real.pi_pos.le))
  have hmeas_inv : Measurable (scaleNNReal Real.pi⁻¹ (inv_nonneg.mpr Real.pi_pos.le)) :=
    (continuous_scaleNNReal _).measurable
  have hmeas_pi : Measurable (scaleNNReal Real.pi Real.pi_pos.le) :=
    (continuous_scaleNNReal _).measurable
  have hW_map : W.map (scaleNNReal Real.pi Real.pi_pos.le) = μ := by
    rw [Measure.map_map hmeas_pi hmeas_inv, scaleNNReal_comp_inv Real.pi_pos, Measure.map_id]
  refine ⟨W, (representsLaplaceOnIoi_iff_representsGaussianMixture hgf W).mpr (hW_map ▸ hμ), ?_⟩
  intro W' hW'
  have hW'_lap := (representsLaplaceOnIoi_iff_representsGaussianMixture hgf W').mp hW'
  have hmap_eq : W'.map (scaleNNReal Real.pi Real.pi_pos.le) = μ := huniq _ hW'_lap
  calc W'
      = W'.map (scaleNNReal Real.pi⁻¹ (inv_nonneg.mpr Real.pi_pos.le) ∘
          scaleNNReal Real.pi Real.pi_pos.le) := by
          rw [scaleNNReal_inv_comp Real.pi_pos, Measure.map_id]
    _ = (W'.map (scaleNNReal Real.pi Real.pi_pos.le)).map
          (scaleNNReal Real.pi⁻¹ (inv_nonneg.mpr Real.pi_pos.le)) :=
          (Measure.map_map hmeas_inv hmeas_pi).symm
    _ = W := by rw [hmap_eq]

/-- Canonical Bernstein measure `W_f` on `[0, ∞)` representing a c.m.s.d. potential `f` as a
Gaussian mixture `f(r) = ∫ exp (-π α r²) dW_f(α)` (and `0` if `f` is not c.m.s.d.). -/
noncomputable def bernsteinMeasure (f : ℝ → ℝ) : Measure ℝ≥0 :=
  by
    classical
    exact if h : IsCMSDPotential f then
      (existsUnique_representsGaussianMixture_of_isCMSDPotential h).choose
    else 0

theorem bernsteinMeasure_def (f : ℝ → ℝ) :
    bernsteinMeasure f = (by
      classical
      exact if h : IsCMSDPotential f then
        (existsUnique_representsGaussianMixture_of_isCMSDPotential h).choose
      else 0) := rfl

/-- Specification lemma: for every c.m.s.d. potential `f`, `bernsteinMeasure f` represents `f`. -/
theorem representsGaussianMixture_bernsteinMeasure {f : ℝ → ℝ} (hf : IsCMSDPotential f) :
    RepresentsGaussianMixture (bernsteinMeasure f) f := by
  classical
  rw [bernsteinMeasure_def, dite_eq_left hf]
  exact (existsUnique_representsGaussianMixture_of_isCMSDPotential hf).choose_spec.1

/-- Uniqueness of `bernsteinMeasure`: any Gaussian-mixture representing measure coincides with
`bernsteinMeasure f`. -/
theorem eq_bernsteinMeasure_of_representsGaussianMixture {f : ℝ → ℝ} (hf : IsCMSDPotential f)
    {W : Measure ℝ≥0} (hW : RepresentsGaussianMixture W f) : W = bernsteinMeasure f := by
  classical
  rw [bernsteinMeasure_def, dite_eq_left hf]
  exact (existsUnique_representsGaussianMixture_of_isCMSDPotential hf).choose_spec.2 W hW

/-- For `f` c.m.s.d. and `r > 0`, `f r = ∫ α, Φ_α(r) dW_f(α)`. -/
theorem integral_gaussianPot_bernsteinMeasure {f : ℝ → ℝ} (hf : IsCMSDPotential f) {r : ℝ}
    (hr : 0 < r) :
    f r = ∫ α : ℝ≥0, gaussianPot (α : ℝ) r ∂(bernsteinMeasure f) :=
  (representsGaussianMixture_bernsteinMeasure hf).2 r hr

/-- Every c.m.s.d. potential is nonnegative on `(0, ∞)`. -/
theorem IsCMSDPotential.nonneg {f : ℝ → ℝ} (hf : IsCMSDPotential f) {r : ℝ} (hr : 0 < r) :
    0 ≤ f r := by
  rw [integral_gaussianPot_bernsteinMeasure hf hr]
  exact integral_nonneg fun α ↦ (Real.exp_pos _).le

/-- Every c.m.s.d. potential is nonincreasing on `(0, ∞)`. -/
theorem IsCMSDPotential.antitoneOn {f : ℝ → ℝ} (hf : IsCMSDPotential f) :
    AntitoneOn f (Set.Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hle
  have hrep := representsGaussianMixture_bernsteinMeasure hf
  rw [hrep.2 r₁ hr₁, hrep.2 r₂ hr₂]
  refine integral_mono (hrep.1 r₂ hr₂) (hrep.1 r₁ hr₁) fun α ↦ ?_
  simp only [gaussianPot_def]
  apply Real.exp_le_exp.mpr
  have hsq : r₁ ^ 2 ≤ r₂ ^ 2 := pow_le_pow_left₀ (Set.mem_Ioi.mp hr₁).le hle 2
  have hpa : 0 ≤ Real.pi * (α : ℝ) := mul_nonneg Real.pi_pos.le (NNReal.coe_nonneg α)
  nlinarith

/-- If `f` is c.m.s.d. and `f(r) → 0` as `r → ∞`, then `bernsteinMeasure f {0} = 0`. -/
theorem bernsteinMeasure_singleton_zero_eq_zero_of_tendsto {f : ℝ → ℝ}
    (hf : IsCMSDPotential f) (htend : Filter.Tendsto f Filter.atTop (𝓝 0)) :
    bernsteinMeasure f {0} = 0 := by
  have hle : ∀ r : ℝ, 0 < r → (bernsteinMeasure f {0}).toReal ≤ f r := by
    intro r hr
    have hint := (representsGaussianMixture_bernsteinMeasure hf).1 r hr
    rw [integral_gaussianPot_bernsteinMeasure hf hr]
    have hset : (bernsteinMeasure f {0}).toReal =
        ∫ α in ({0} : Set ℝ≥0), gaussianPot (α : ℝ) r ∂(bernsteinMeasure f) := by
      rw [MeasureTheory.integral_singleton]
      simp [gaussianPot_def, smul_eq_mul, MeasureTheory.measureReal_def]
    rw [hset]
    exact MeasureTheory.setIntegral_le_integral hint
      (Filter.Eventually.of_forall fun α ↦ (Real.exp_pos _).le)
  have hreal0 : (bernsteinMeasure f {0}).toReal = 0 := by
    refine le_antisymm ?_ ENNReal.toReal_nonneg
    exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, fun r hr ↦
      hle r (lt_of_lt_of_le one_pos hr)⟩)
  have hlt : bernsteinMeasure f {0} < ⊤ := by
    have hint := (representsGaussianMixture_bernsteinMeasure hf).1 1 one_pos
    have hsub : ({0} : Set ℝ≥0) ⊆ {α : ℝ≥0 | (1 : ℝ) ≤ gaussianPot (α : ℝ) 1} := by
      intro α hα
      rw [Set.mem_singleton_iff] at hα
      simp [hα, gaussianPot_def]
    exact (MeasureTheory.measure_mono hsub).trans_lt (hint.measure_ge_lt_top one_pos)
  exact (ENNReal.toReal_eq_zero_iff (bernsteinMeasure f {0})).mp hreal0 |>.resolve_right hlt.ne

/-- Riesz power-law potentials `r ↦ r ^ (-s)` (`s ≥ 0`) are c.m.s.d. potentials. -/
theorem isCMSDPotential_rieszPot {s : ℝ} (hs : 0 ≤ s) : IsCMSDPotential (rieszPot s) := by
  refine ⟨fun t ↦ t ^ (-(s / 2)), TauCeti.isCompletelyMonotoneOnIoi_rpow_neg (by positivity), ?_⟩
  intro r hr
  dsimp only
  rw [rieszPot_def, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
  congr 1; ring

end CMSDPotentials

end Papers.arxiv_2511_03353
