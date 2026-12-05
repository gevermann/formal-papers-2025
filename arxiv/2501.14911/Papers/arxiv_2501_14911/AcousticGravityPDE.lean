module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Henneking, Sreeram Venkat, Omar
   Ghattas, "Goal-Oriented Real-Time Bayesian Inference for Linear Autonomous Dynamical Systems
   With Application to Digital Twins for Tsunami Early Warning", arXiv:2501.14911,
   https://arxiv.org/abs/2501.14911, DOI: https://doi.org/10.1016/j.jcp.2026.114682. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.IncompressibleFluid
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Calculus.Gradient

/-!
# Coupled Acoustic-Gravity Wave PDEs, Adjoint Systems, Time Reversal, and Pointwise Laws

Continuous coupled acoustic-gravity wave PDE system for tsunami modeling from `arXiv:2501.14911`
(`3_model.tex` and `5_numerical.tex`): physical seawater parameters, ocean domains with partitioned
boundary faces, classical forward and adjoint PDE systems for parameter-to-observable (p2o) and
parameter-to-QoI (p2q) maps, pointwise energy conservation, time-reversal equivalence, and
pointwise forward-adjoint Lagrange duality.

## Main declarations

* `Papers.arxiv_2501_14911.AcousticGravityParams`,
  `Papers.arxiv_2501_14911.AcousticGravityParams.soundSpeed`,
  `Papers.arxiv_2501_14911.AcousticGravityParams.impedance`: seawater density $\rho$, bulk
  modulus $K$,
  gravity $g$, sound speed $c = \sqrt{K/\rho}$, and impedance $Z = \rho c$.
* `Papers.arxiv_2501_14911.OceanDomain`, `Papers.arxiv_2501_14911.IsWellPosedOceanDomain`,
  `Papers.arxiv_2501_14911.testOceanDomain`,
  `Papers.arxiv_2501_14911.isWellPosedOceanDomain_testOceanDomain`: domain $\Omega$ with disjoint
  boundary parts $\partial\Omega_{\mathrm s}$, $\partial\Omega_{\mathrm b}$,
  $\partial\Omega_{\mathrm a}$ and outward unit normal $n$, instantiated on the 3D test cuboid
  $(0, 128) \times (0, 128) \times (0, 4)$.
* `Papers.arxiv_2501_14911.spatialGrad`, `Papers.arxiv_2501_14911.spatialDiv`,
  `Papers.arxiv_2501_14911.timeDeriv`, `Papers.arxiv_2501_14911.seaBottomPressureObs`,
  `Papers.arxiv_2501_14911.seaSurfaceWaveObs`,
  `Papers.arxiv_2501_14911.IsClassicalFwdAcousticGravity`,
  `Papers.arxiv_2501_14911.IsClassicalAdjP2O`, `Papers.arxiv_2501_14911.IsClassicalAdjP2Q`:
  differential operators, pointwise observation/QoI operators, and forward/adjoint PDE predicates.
* `Papers.arxiv_2501_14911.acousticEnergyDensity`, `Papers.arxiv_2501_14911.surfaceEnergyDensity`,
  `Papers.arxiv_2501_14911.hasDerivAt_acousticEnergyDensity`,
  `Papers.arxiv_2501_14911.timeReverseAdj`,
  `Papers.arxiv_2501_14911.isClassicalFwdAcousticGravity_timeReverseAdj_iff`,
  `Papers.arxiv_2501_14911.IsClassicalAdjP2O.isClassicalFwdAcousticGravity_timeReverseAdj`,
  `Papers.arxiv_2501_14911.hasDerivAt_lagrangeDensity`,
  `Papers.arxiv_2501_14911.hasDerivAt_lagrangeDensity_p2q`: pointwise energy identity, time-reversal
  equivalence, and forward-adjoint Lagrange identity.

## Source correspondence

* `JCP-tsunami-paper.tex` (Section 3): `\eq{fwd-pde}`, `\eq{adj-pde}`,
  `\eq{adj-p2o-bc}`, `\eq{adj-p2q-bc}`, and parameter/state/observable/QoI descriptions.
* `JCP-tsunami-paper.tex` (Section 5): 3D test configuration domain
  $\Omega = (0, 128) \times (0, 128) \times (0, 4)$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2501_14911

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped Gradient InnerProductSpace

/-! ### 1. Acoustic-gravity physical parameters and ocean domains -/

section ParametersAndDomains

/-- Physical parameters for coupled acoustic-gravity waves in seawater: density $\rho > 0$,
bulk modulus $K > 0$, and gravitational acceleration $g > 0$. -/
@[ext]
structure AcousticGravityParams where
  /-- Seawater density $\rho > 0$. -/
  ρ : ℝ
  /-- Seawater bulk modulus $K > 0$. -/
  bulkMod : ℝ
  /-- Gravitational acceleration $g > 0$. -/
  grav : ℝ
  /-- Positivity of seawater density $\rho$. -/
  ρ_pos : 0 < ρ
  /-- Positivity of seawater bulk modulus $K$. -/
  bulkMod_pos : 0 < bulkMod
  /-- Positivity of gravitational acceleration $g$. -/
  grav_pos : 0 < grav

namespace AcousticGravityParams

/-- Speed of sound in seawater, $c = \sqrt{K / \rho}$. -/
def soundSpeed (P : AcousticGravityParams) : ℝ :=
  Real.sqrt (P.bulkMod / P.ρ)

/-- Definitional formula for `soundSpeed`. -/
theorem soundSpeed_def (P : AcousticGravityParams) :
    P.soundSpeed = Real.sqrt (P.bulkMod / P.ρ) := rfl

/-- Acoustic wave impedance of seawater, $Z = \rho c$. -/
def impedance (P : AcousticGravityParams) : ℝ :=
  P.ρ * P.soundSpeed

/-- Definitional formula for `impedance`. -/
theorem impedance_def (P : AcousticGravityParams) :
    P.impedance = P.ρ * P.soundSpeed := rfl

/-- Positivity of the acoustic sound speed $c > 0$. -/
theorem soundSpeed_pos (P : AcousticGravityParams) : 0 < P.soundSpeed :=
  Real.sqrt_pos.mpr (div_pos P.bulkMod_pos P.ρ_pos)

/-- Positivity of the acoustic impedance $Z > 0$. -/
theorem impedance_pos (P : AcousticGravityParams) : 0 < P.impedance :=
  mul_pos P.ρ_pos P.soundSpeed_pos

/-- Identity $K = \rho c^2$ relating bulk modulus, density, and sound speed. -/
theorem bulkMod_eq_ρ_mul_soundSpeed_sq (P : AcousticGravityParams) :
    P.bulkMod = P.ρ * P.soundSpeed ^ 2 := by
  rw [soundSpeed_def, Real.sq_sqrt (div_pos P.bulkMod_pos P.ρ_pos).le,
    mul_div_cancel₀ _ P.ρ_pos.ne']

/-- Identity $Z^2 = \rho K$ relating acoustic impedance, density, and bulk modulus. -/
theorem impedance_sq_eq (P : AcousticGravityParams) :
    P.impedance ^ 2 = P.ρ * P.bulkMod := by
  calc P.impedance ^ 2 = P.ρ * (P.ρ * P.soundSpeed ^ 2) := by rw [impedance_def]; ring
    _ = P.ρ * P.bulkMod := by rw [← P.bulkMod_eq_ρ_mul_soundSpeed_sq]

end AcousticGravityParams

/-- Spatial ocean domain $\Omega \subseteq \mathbb{R}^d$ equipped with sea surface
$\partial\Omega_{\mathrm s}$, sea bottom $\partial\Omega_{\mathrm b}$, lateral absorbing boundary
$\partial\Omega_{\mathrm a}$, and outward unit normal field $n$. -/
@[ext]
structure OceanDomain (d : ℕ) where
  /-- Interior ocean bulk $\Omega$. -/
  bulk : Set (EuclideanSpace ℝ (Fin d))
  /-- Sea surface boundary $\partial\Omega_{\mathrm s}$. -/
  surface : Set (EuclideanSpace ℝ (Fin d))
  /-- Seafloor bottom boundary $\partial\Omega_{\mathrm b}$. -/
  bottom : Set (EuclideanSpace ℝ (Fin d))
  /-- Lateral absorbing boundary $\partial\Omega_{\mathrm a}$. -/
  absorbing : Set (EuclideanSpace ℝ (Fin d))
  /-- Outward unit normal vector field $n$ on $\partial\Omega$. -/
  outwardNormal : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)

/-- Geometric well-posedness conditions on an `OceanDomain`: open bulk, boundary parts inside the
frontier, pairwise disjointness, nonemptiness, and unit outward normal on boundary parts. -/
structure IsWellPosedOceanDomain {d : ℕ} (Ω : OceanDomain d) : Prop where
  /-- The bulk ocean domain $\Omega$ is open. -/
  isOpen_bulk : IsOpen Ω.bulk
  /-- The sea surface lies in the frontier of $\Omega$. -/
  surface_subset_frontier : Ω.surface ⊆ frontier Ω.bulk
  /-- The seafloor bottom lies in the frontier of $\Omega$. -/
  bottom_subset_frontier : Ω.bottom ⊆ frontier Ω.bulk
  /-- The absorbing boundary lies in the frontier of $\Omega$. -/
  absorbing_subset_frontier : Ω.absorbing ⊆ frontier Ω.bulk
  /-- Sea surface and sea bottom are disjoint. -/
  disjoint_surface_bottom : Disjoint Ω.surface Ω.bottom
  /-- Sea surface and absorbing boundary are disjoint. -/
  disjoint_surface_absorbing : Disjoint Ω.surface Ω.absorbing
  /-- Sea bottom and absorbing boundary are disjoint. -/
  disjoint_bottom_absorbing : Disjoint Ω.bottom Ω.absorbing
  /-- Sea surface is nonempty. -/
  surface_nonempty : Ω.surface.Nonempty
  /-- Sea bottom is nonempty. -/
  bottom_nonempty : Ω.bottom.Nonempty
  /-- Absorbing boundary is nonempty. -/
  absorbing_nonempty : Ω.absorbing.Nonempty
  /-- Outward normal has unit Euclidean norm on every boundary component. -/
  norm_outwardNormal_eq_one :
    ∀ x ∈ Ω.surface ∪ Ω.bottom ∪ Ω.absorbing, ‖Ω.outwardNormal x‖ = 1

/-- Three-dimensional rectangular ocean test domain
$\Omega = (0, 128) \times (0, 128) \times (0, 4)$ with open top surface face $z = 4$, open bottom
seafloor face $z = 0$, and open lateral absorbing faces $x \in \{0, 128\}$ or $y \in \{0, 128\}$. -/
def testOceanDomain : OceanDomain 3 where
  bulk := {x | 0 < x 0 ∧ x 0 < 128 ∧ 0 < x 1 ∧ x 1 < 128 ∧ 0 < x 2 ∧ x 2 < 4}
  surface := {x | 0 < x 0 ∧ x 0 < 128 ∧ 0 < x 1 ∧ x 1 < 128 ∧ x 2 = 4}
  bottom := {x | 0 < x 0 ∧ x 0 < 128 ∧ 0 < x 1 ∧ x 1 < 128 ∧ x 2 = 0}
  absorbing := {x |
    ((x 0 = 0 ∨ x 0 = 128) ∧ 0 < x 1 ∧ x 1 < 128 ∧ 0 < x 2 ∧ x 2 < 4) ∨
    ((x 1 = 0 ∨ x 1 = 128) ∧ 0 < x 0 ∧ x 0 < 128 ∧ 0 < x 2 ∧ x 2 < 4)}
  outwardNormal x :=
    if x 2 = 4 then EuclideanSpace.single 2 1
    else if x 2 = 0 then EuclideanSpace.single 2 (-1)
    else if x 0 = 0 then EuclideanSpace.single 0 (-1)
    else if x 0 = 128 then EuclideanSpace.single 0 1
    else if x 1 = 0 then EuclideanSpace.single 1 (-1)
    else EuclideanSpace.single 1 1

@[simp, grind =]
theorem mem_testOceanDomain_bulk {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ testOceanDomain.bulk ↔
      0 < x 0 ∧ x 0 < 128 ∧ 0 < x 1 ∧ x 1 < 128 ∧ 0 < x 2 ∧ x 2 < 4 := Iff.rfl

@[simp, grind =]
theorem mem_testOceanDomain_surface {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ testOceanDomain.surface ↔
      0 < x 0 ∧ x 0 < 128 ∧ 0 < x 1 ∧ x 1 < 128 ∧ x 2 = 4 := Iff.rfl

@[simp, grind =]
theorem mem_testOceanDomain_bottom {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ testOceanDomain.bottom ↔
      0 < x 0 ∧ x 0 < 128 ∧ 0 < x 1 ∧ x 1 < 128 ∧ x 2 = 0 := Iff.rfl

@[simp, grind =]
theorem mem_testOceanDomain_absorbing {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ testOceanDomain.absorbing ↔
      ((x 0 = 0 ∨ x 0 = 128) ∧ 0 < x 1 ∧ x 1 < 128 ∧ 0 < x 2 ∧ x 2 < 4) ∨
      ((x 1 = 0 ∨ x 1 = 128) ∧ 0 < x 0 ∧ x 0 < 128 ∧ 0 < x 2 ∧ x 2 < 4) := Iff.rfl

/-- Evaluation formula for the outward unit normal `testOceanDomain.outwardNormal`. -/
theorem outwardNormal_testOceanDomain_apply (x : EuclideanSpace ℝ (Fin 3)) :
    testOceanDomain.outwardNormal x =
      if x 2 = 4 then EuclideanSpace.single 2 1
      else if x 2 = 0 then EuclideanSpace.single 2 (-1)
      else if x 0 = 0 then EuclideanSpace.single 0 (-1)
      else if x 0 = 128 then EuclideanSpace.single 0 1
      else if x 1 = 0 then EuclideanSpace.single 1 (-1)
      else EuclideanSpace.single 1 1 := rfl

/-- On the sea surface $z = 4$, `testOceanDomain.outwardNormal` equals $(0, 0, 1)$. -/
theorem outwardNormal_testOceanDomain_of_eq_four {x : EuclideanSpace ℝ (Fin 3)} (hx : x 2 = 4) :
    testOceanDomain.outwardNormal x = EuclideanSpace.single 2 1 := by
  simp [outwardNormal_testOceanDomain_apply, hx]

/-- On the seafloor $z = 0$, `testOceanDomain.outwardNormal` equals $(0, 0, -1)$. -/
theorem outwardNormal_testOceanDomain_of_eq_zero {x : EuclideanSpace ℝ (Fin 3)} (hx : x 2 = 0) :
    testOceanDomain.outwardNormal x = EuclideanSpace.single 2 (-1) := by
  simp [outwardNormal_testOceanDomain_apply, hx]

private lemma isOpen_testOceanDomain_bulk : IsOpen testOceanDomain.bulk := by
  have hcoord : ∀ i : Fin 3, Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x i :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have h1 : IsOpen {x : EuclideanSpace ℝ (Fin 3) | 0 < x 0 ∧ x 0 < 128} :=
    (isOpen_lt continuous_const (hcoord 0)).inter (isOpen_lt (hcoord 0) continuous_const)
  have h2 : IsOpen {x : EuclideanSpace ℝ (Fin 3) | 0 < x 1 ∧ x 1 < 128} :=
    (isOpen_lt continuous_const (hcoord 1)).inter (isOpen_lt (hcoord 1) continuous_const)
  have h3 : IsOpen {x : EuclideanSpace ℝ (Fin 3) | 0 < x 2 ∧ x 2 < 4} :=
    (isOpen_lt continuous_const (hcoord 2)).inter (isOpen_lt (hcoord 2) continuous_const)
  convert (h1.inter h2).inter h3 using 1
  ext x
  simp [and_assoc]

private lemma mem_closure_testOceanDomain_bulk {x : EuclideanSpace ℝ (Fin 3)}
    (hx0 : 0 ≤ x 0 ∧ x 0 ≤ 128) (hx1 : 0 ≤ x 1 ∧ x 1 ≤ 128) (hx2 : 0 ≤ x 2 ∧ x 2 ≤ 4) :
    x ∈ closure testOceanDomain.bulk := by
  let c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![64, 64, 2]
  let y : ℕ → EuclideanSpace ℝ (Fin 3) :=
    fun n ↦ (1 - ((n : ℝ) + 2)⁻¹) • x + ((n : ℝ) + 2)⁻¹ • c
  have hmem : ∀ n : ℕ, y n ∈ testOceanDomain.bulk := by
    intro n
    have hn : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
    have h1n : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hcomp : ∀ i : Fin 3, y n i = (1 - ((n : ℝ) + 2)⁻¹) * x i + ((n : ℝ) + 2)⁻¹ * c i :=
      fun i ↦ by simp [y]
    simp only [mem_testOceanDomain_bulk, hcomp]
    have hc0 : c 0 = 64 := rfl
    have hc1 : c 1 = 64 := rfl
    have hc2 : c 2 = 2 := rfl
    rw [hc0, hc1, hc2]
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have htend : Tendsto y atTop (𝓝 x) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hseq : Tendsto (fun n : ℕ ↦ (1 - ((n : ℝ) + 2)⁻¹) • x + ((n : ℝ) + 2)⁻¹ • c)
        atTop (𝓝 ((1 - (0 : ℝ)) • x + (0 : ℝ) • c)) :=
      ((tendsto_const_nhds.sub hinv).smul tendsto_const_nhds).add (hinv.smul tendsto_const_nhds)
    simpa [y] using hseq
  exact mem_closure_of_tendsto htend (Eventually.of_forall hmem)

/-- The 3D test domain $\Omega = (0, 128) \times (0, 128) \times (0, 4)$ satisfies all
well-posedness conditions of `IsWellPosedOceanDomain`. -/
theorem isWellPosedOceanDomain_testOceanDomain : IsWellPosedOceanDomain testOceanDomain where
  isOpen_bulk := isOpen_testOceanDomain_bulk
  surface_subset_frontier x hx := by
    rw [mem_testOceanDomain_surface] at hx
    rw [frontier, isOpen_testOceanDomain_bulk.interior_eq]
    refine ⟨mem_closure_testOceanDomain_bulk ⟨hx.1.le, hx.2.1.le⟩
      ⟨hx.2.2.1.le, hx.2.2.2.1.le⟩ ⟨by linarith [hx.2.2.2.2], hx.2.2.2.2.le⟩, ?_⟩
    simp [mem_testOceanDomain_bulk, hx.2.2.2.2]
  bottom_subset_frontier x hx := by
    rw [mem_testOceanDomain_bottom] at hx
    rw [frontier, isOpen_testOceanDomain_bulk.interior_eq]
    refine ⟨mem_closure_testOceanDomain_bulk ⟨hx.1.le, hx.2.1.le⟩
      ⟨hx.2.2.1.le, hx.2.2.2.1.le⟩ ⟨hx.2.2.2.2.symm.le, by linarith [hx.2.2.2.2]⟩, ?_⟩
    simp [mem_testOceanDomain_bulk, hx.2.2.2.2]
  absorbing_subset_frontier x hx := by
    rw [mem_testOceanDomain_absorbing] at hx
    rw [frontier, isOpen_testOceanDomain_bulk.interior_eq]
    rcases hx with ⟨h0 | h0, h1a, h1b, h2a, h2b⟩ | ⟨h1 | h1, h0a, h0b, h2a, h2b⟩
    · refine ⟨mem_closure_testOceanDomain_bulk ⟨h0.symm.le, by linarith⟩ ⟨h1a.le, h1b.le⟩
        ⟨h2a.le, h2b.le⟩, ?_⟩
      simp [mem_testOceanDomain_bulk, h0]
    · refine ⟨mem_closure_testOceanDomain_bulk ⟨by linarith, h0.le⟩ ⟨h1a.le, h1b.le⟩
        ⟨h2a.le, h2b.le⟩, ?_⟩
      simp [mem_testOceanDomain_bulk, h0]
    · refine ⟨mem_closure_testOceanDomain_bulk ⟨h0a.le, h0b.le⟩ ⟨h1.symm.le, by linarith⟩
        ⟨h2a.le, h2b.le⟩, ?_⟩
      simp [mem_testOceanDomain_bulk, h1]
    · refine ⟨mem_closure_testOceanDomain_bulk ⟨h0a.le, h0b.le⟩ ⟨by linarith, h1.le⟩
        ⟨h2a.le, h2b.le⟩, ?_⟩
      simp [mem_testOceanDomain_bulk, h1]
  disjoint_surface_bottom := Set.disjoint_left.mpr fun x hxs hxb ↦ by
    rw [mem_testOceanDomain_surface] at hxs
    rw [mem_testOceanDomain_bottom] at hxb
    linarith [hxs.2.2.2.2, hxb.2.2.2.2]
  disjoint_surface_absorbing := Set.disjoint_left.mpr fun x hxs hxa ↦ by
    rw [mem_testOceanDomain_surface] at hxs
    rw [mem_testOceanDomain_absorbing] at hxa
    rcases hxa with ⟨h | h, _⟩ | ⟨h | h, _⟩ <;> linarith [hxs.1, hxs.2.1, hxs.2.2.1, hxs.2.2.2.1]
  disjoint_bottom_absorbing := Set.disjoint_left.mpr fun x hxb hxa ↦ by
    rw [mem_testOceanDomain_bottom] at hxb
    rw [mem_testOceanDomain_absorbing] at hxa
    rcases hxa with ⟨h | h, _⟩ | ⟨h | h, _⟩ <;> linarith [hxb.1, hxb.2.1, hxb.2.2.1, hxb.2.2.2.1]
  surface_nonempty := ⟨WithLp.toLp 2 ![64, 64, 4], by simp; norm_num⟩
  bottom_nonempty := ⟨WithLp.toLp 2 ![64, 64, 0], by simp; norm_num⟩
  absorbing_nonempty := ⟨WithLp.toLp 2 ![0, 64, 2], by simp; norm_num⟩
  norm_outwardNormal_eq_one x _ := by
    have h1 : ∀ i : Fin 3, ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 :=
      fun i ↦ EuclideanSpace.orthonormal_single.norm_eq_one i
    have hm1 : ∀ i : Fin 3, ‖EuclideanSpace.single i (-1 : ℝ)‖ = 1 := fun i ↦ by
      rw [show EuclideanSpace.single i (-1 : ℝ) = -EuclideanSpace.single i (1 : ℝ) by
        ext j; simp; split_ifs <;> norm_num, norm_neg, h1]
    dsimp only [testOceanDomain]
    split_ifs <;> simp [h1, hm1]

end ParametersAndDomains

/-! ### 2. Differential operators, observation maps, and forward/adjoint PDE systems -/

section OperatorsAndSystems

/-- Spatial gradient $\nabla_x f(t, x)$ at time $t$ and position $x$. -/
def spatialGrad {d : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  gradient (f t) x

/-- Definitional formula for `spatialGrad`. -/
theorem spatialGrad_def {d : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spatialGrad f t x = gradient (f t) x := rfl

@[simp, grind =]
theorem spatialGrad_apply {d : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spatialGrad f t x = gradient (f t) x := rfl

/-- Spatial divergence $\nabla_x \cdot u(t, x)$ at time $t$ and position $x$, defined via
`TauCeti.PDE.pointwiseDiv`. -/
def spatialDiv {d : ℕ} (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  TauCeti.PDE.pointwiseDiv (u t) x

/-- Definitional formula for `spatialDiv`. -/
theorem spatialDiv_def {d : ℕ} (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv u t x = TauCeti.PDE.pointwiseDiv (u t) x := rfl

@[simp, grind =]
theorem spatialDiv_apply {d : ℕ} (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv u t x = TauCeti.PDE.pointwiseDiv (u t) x := rfl

/-- Partial time derivative $\partial_t f(t, x)$ at time $t$ and position $x$. -/
def timeDeriv {X F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → X → F) (t : ℝ) (x : X) : F :=
  deriv (fun s ↦ f s x) t

/-- Definitional formula for `timeDeriv`. -/
theorem timeDeriv_def {X F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → X → F) (t : ℝ) (x : X) :
    timeDeriv f t x = deriv (fun s ↦ f s x) t := rfl

@[simp, grind =]
theorem timeDeriv_apply {X F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → X → F) (t : ℝ) (x : X) :
    timeDeriv f t x = deriv (fun s ↦ f s x) t := rfl

/-- Seafloor pressure observation operator $\mathcal{B} w = (p(x^d_j, t^d_i))_{i,j}$ sampling the
pressure field at sensor locations and observation times. -/
def seaBottomPressureObs {d N_d N_t : ℕ}
    (sensors : Fin N_d → EuclideanSpace ℝ (Fin d)) (times : Fin N_t → ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Fin N_t → Fin N_d → ℝ :=
  fun i j ↦ p (times i) (sensors j)

/-- Definitional formula for `seaBottomPressureObs`. -/
theorem seaBottomPressureObs_def {d N_d N_t : ℕ}
    (sensors : Fin N_d → EuclideanSpace ℝ (Fin d)) (times : Fin N_t → ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    seaBottomPressureObs sensors times p = fun i j ↦ p (times i) (sensors j) := rfl

@[simp, grind =]
theorem seaBottomPressureObs_apply {d N_d N_t : ℕ}
    (sensors : Fin N_d → EuclideanSpace ℝ (Fin d)) (times : Fin N_t → ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N_t) (j : Fin N_d) :
    seaBottomPressureObs sensors times p i j = p (times i) (sensors j) := rfl

/-- Sea-surface gravity-wave QoI operator $\mathcal{B}_q w = (\eta(x^q_j, t^q_i))_{i,j}$ sampling
the surface wave height at QoI locations and prediction times. -/
def seaSurfaceWaveObs {d N_q N_t : ℕ}
    (qoiPts : Fin N_q → EuclideanSpace ℝ (Fin d)) (times : Fin N_t → ℝ)
    (η : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Fin N_t → Fin N_q → ℝ :=
  fun i j ↦ η (times i) (qoiPts j)

/-- Definitional formula for `seaSurfaceWaveObs`. -/
theorem seaSurfaceWaveObs_def {d N_q N_t : ℕ}
    (qoiPts : Fin N_q → EuclideanSpace ℝ (Fin d)) (times : Fin N_t → ℝ)
    (η : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    seaSurfaceWaveObs qoiPts times η = fun i j ↦ η (times i) (qoiPts j) := rfl

@[simp, grind =]
theorem seaSurfaceWaveObs_apply {d N_q N_t : ℕ}
    (qoiPts : Fin N_q → EuclideanSpace ℝ (Fin d)) (times : Fin N_t → ℝ)
    (η : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N_t) (j : Fin N_q) :
    seaSurfaceWaveObs qoiPts times η i j = η (times i) (qoiPts j) := rfl

/-- Classical forward solution predicate for the coupled acoustic-gravity wave PDE system on
$\Omega \times (0, T)$ with homogeneous initial state and seafloor velocity forcing
$m = -\partial_t b$. -/
structure IsClassicalFwdAcousticGravity {d : ℕ} (P : AcousticGravityParams)
    (Ω : OceanDomain d) (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p η m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- Positive time horizon $T > 0$. -/
  time_pos : 0 < T
  /-- Velocity is differentiable in time on $(0, T) \times \Omega$. -/
  u_diff_time : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω.bulk, DifferentiableAt ℝ (fun s ↦ u s x) t
  /-- Pressure is differentiable in time on $(0, T) \times \Omega$. -/
  p_diff_time : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω.bulk, DifferentiableAt ℝ (fun s ↦ p s x) t
  /-- Velocity is Fréchet differentiable in space on $(0, T) \times \Omega$. -/
  u_diff_space : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω.bulk, DifferentiableAt ℝ (u t) x
  /-- Pressure is Fréchet differentiable in space on $(0, T) \times \Omega$. -/
  p_diff_space : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω.bulk, DifferentiableAt ℝ (p t) x
  /-- Surface wave height is differentiable in time on $(0, T)$ on the sea surface. -/
  η_diff_time : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω.surface, DifferentiableAt ℝ (fun s ↦ η s x) t
  /-- Homogeneous initial condition for bulk velocity and pressure at $t = 0$. -/
  init_bulk : ∀ x ∈ Ω.bulk, u 0 x = 0 ∧ p 0 x = 0
  /-- Homogeneous initial condition for surface wave height at $t = 0$. -/
  init_surface : ∀ x ∈ Ω.surface, η 0 x = 0
  /-- Linear momentum conservation $\rho \partial_t u + \nabla p = 0$ on $\Omega \times (0, T)$. -/
  momentum_eq : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω.bulk,
    P.ρ • timeDeriv u t x + spatialGrad p t x = 0
  /-- Mass conservation $K^{-1} \partial_t p + \nabla \cdot u = 0$ on $\Omega \times (0, T)$. -/
  mass_eq : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω.bulk,
    P.bulkMod⁻¹ * timeDeriv p t x + spatialDiv u t x = 0
  /-- Dynamic free-surface BC $p = \rho g \eta$ on $\partial\Omega_{\mathrm s} \times (0, T)$. -/
  surface_pressure_bc : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω.surface, p t x = P.ρ * P.grav * η t x
  /-- Kinematic free-surface BC $\partial_t \eta = u \cdot n$ on
  $\partial\Omega_{\mathrm s} \times (0, T)$. -/
  surface_kinematic_bc : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω.surface,
    timeDeriv η t x = ⟪u t x, Ω.outwardNormal x⟫_ℝ
  /-- Seafloor forcing BC $u \cdot n = m$ on $\partial\Omega_{\mathrm b} \times (0, T)$. -/
  bottom_bc : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω.bottom, ⟪u t x, Ω.outwardNormal x⟫_ℝ = m t x
  /-- Absorbing lateral BC $u \cdot n = Z^{-1} p$ on
  $\partial\Omega_{\mathrm a} \times (0, T)$. -/
  absorbing_bc : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω.absorbing,
    ⟪u t x, Ω.outwardNormal x⟫_ℝ = P.impedance⁻¹ * p t x

/-- Classical adjoint p2o solution predicate for adjoint p2o acoustic-gravity PDE on
$\Omega \times (0, T)$ with homogeneous terminal conditions at $t = T$ and seafloor source
`adjSrc` representing $\mathcal{B}^* \tilde d$. -/
structure IsClassicalAdjP2O {d : ℕ} (P : AcousticGravityParams)
    (Ω : OceanDomain d) (T : ℝ)
    (τ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (v ξ adjSrc : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- Positive time horizon $T > 0$. -/
  time_pos : 0 < T
  /-- Adjoint velocity is differentiable in time on $(0, T) \times \Omega$. -/
  τ_diff_time : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω.bulk, DifferentiableAt ℝ (fun s ↦ τ s x) t
  /-- Adjoint pressure is differentiable in time on $(0, T) \times \Omega$. -/
  v_diff_time : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω.bulk, DifferentiableAt ℝ (fun s ↦ v s x) t
  /-- Adjoint velocity is Fréchet differentiable in space on $(0, T) \times \Omega$. -/
  τ_diff_space : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω.bulk, DifferentiableAt ℝ (τ t) x
  /-- Adjoint pressure is Fréchet differentiable in space on $(0, T) \times \Omega$. -/
  v_diff_space : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω.bulk, DifferentiableAt ℝ (v t) x
  /-- Adjoint surface wave height is differentiable in time on
  time $(0, T)$ on the sea surface. -/
  ξ_diff_time : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω.surface, DifferentiableAt ℝ (fun s ↦ ξ s x) t
  /-- Homogeneous terminal condition for bulk adjoint velocity and pressure at $t = T$. -/
  term_bulk : ∀ x ∈ Ω.bulk, τ T x = 0 ∧ v T x = 0
  /-- Homogeneous terminal condition for adjoint surface wave height at $t = T$. -/
  term_surface : ∀ x ∈ Ω.surface, ξ T x = 0
  /-- Adjoint momentum equation $\rho \partial_t \tau + \nabla v = 0$ on $\Omega \times (0, T)$. -/
  momentum_eq : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω.bulk,
    P.ρ • timeDeriv τ t x + spatialGrad v t x = 0
  /-- Adjoint mass equation $K^{-1} \partial_t v + \nabla \cdot \tau = 0$ on
  $\Omega \times (0, T)$. -/
  mass_eq : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω.bulk,
    P.bulkMod⁻¹ * timeDeriv v t x + spatialDiv τ t x = 0
  /-- Adjoint surface pressure BC $v = \rho g \xi$ on
  $\partial\Omega_{\mathrm s} \times (0, T)$. -/
  surface_pressure_bc : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω.surface, v t x = P.ρ * P.grav * ξ t x
  /-- Adjoint surface kinematic BC $\partial_t \xi = \tau \cdot n$ on
  $\partial\Omega_{\mathrm s} \times (0, T)$. -/
  surface_kinematic_bc : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω.surface,
    timeDeriv ξ t x = ⟪τ t x, Ω.outwardNormal x⟫_ℝ
  /-- Adjoint seafloor BC $\tau \cdot n = -\mathcal{B}^* \tilde d$ on
  $\partial\Omega_{\mathrm b} \times (0, T)$. -/
  bottom_bc : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω.bottom, ⟪τ t x, Ω.outwardNormal x⟫_ℝ = -adjSrc t x
  /-- Adjoint absorbing lateral BC $\tau \cdot n = -Z^{-1} v$ on
  $\partial\Omega_{\mathrm a} \times (0, T)$. -/
  absorbing_bc : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω.absorbing,
    ⟪τ t x, Ω.outwardNormal x⟫_ℝ = -P.impedance⁻¹ * v t x

/-- Classical adjoint p2q solution predicate for adjoint p2q acoustic-gravity PDE on
$\Omega \times (0, T)$ with homogeneous terminal conditions at $t = T$ and surface source
`adjQSrc` representing $\mathcal{B}_q^* \tilde q$. -/
structure IsClassicalAdjP2Q {d : ℕ} (P : AcousticGravityParams)
    (Ω : OceanDomain d) (T : ℝ)
    (τ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (v ξ adjQSrc : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- Positive time horizon $T > 0$. -/
  time_pos : 0 < T
  /-- Adjoint velocity is differentiable in time on $(0, T) \times \Omega$. -/
  τ_diff_time : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω.bulk, DifferentiableAt ℝ (fun s ↦ τ s x) t
  /-- Adjoint pressure is differentiable in time on $(0, T) \times \Omega$. -/
  v_diff_time : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω.bulk, DifferentiableAt ℝ (fun s ↦ v s x) t
  /-- Adjoint velocity is Fréchet differentiable in space on $(0, T) \times \Omega$. -/
  τ_diff_space : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω.bulk, DifferentiableAt ℝ (τ t) x
  /-- Adjoint pressure is Fréchet differentiable in space on $(0, T) \times \Omega$. -/
  v_diff_space : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω.bulk, DifferentiableAt ℝ (v t) x
  /-- Adjoint surface wave height is differentiable in time on
  time $(0, T)$ on the sea surface. -/
  ξ_diff_time : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω.surface, DifferentiableAt ℝ (fun s ↦ ξ s x) t
  /-- Homogeneous terminal condition for bulk adjoint velocity and pressure at $t = T$. -/
  term_bulk : ∀ x ∈ Ω.bulk, τ T x = 0 ∧ v T x = 0
  /-- Homogeneous terminal condition for adjoint surface wave height at $t = T$. -/
  term_surface : ∀ x ∈ Ω.surface, ξ T x = 0
  /-- Adjoint momentum equation $\rho \partial_t \tau + \nabla v = 0$ on $\Omega \times (0, T)$. -/
  momentum_eq : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω.bulk,
    P.ρ • timeDeriv τ t x + spatialGrad v t x = 0
  /-- Adjoint mass equation $K^{-1} \partial_t v + \nabla \cdot \tau = 0$ on
  $\Omega \times (0, T)$. -/
  mass_eq : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω.bulk,
    P.bulkMod⁻¹ * timeDeriv v t x + spatialDiv τ t x = 0
  /-- Adjoint surface pressure BC $v = \rho g \xi$ on
  $\partial\Omega_{\mathrm s} \times (0, T)$. -/
  surface_pressure_bc : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω.surface, v t x = P.ρ * P.grav * ξ t x
  /-- Adjoint surface kinematic BC $\partial_t \xi = \tau \cdot n + \mathcal{B}_q^* \tilde q$ on
  $\partial\Omega_{\mathrm s} \times (0, T)$. -/
  surface_kinematic_bc : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω.surface,
    timeDeriv ξ t x = ⟪τ t x, Ω.outwardNormal x⟫_ℝ + adjQSrc t x
  /-- Homogeneous adjoint seafloor BC $\tau \cdot n = 0$ on
  $\partial\Omega_{\mathrm b} \times (0, T)$. -/
  bottom_bc : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω.bottom, ⟪τ t x, Ω.outwardNormal x⟫_ℝ = 0
  /-- Adjoint absorbing lateral BC $\tau \cdot n = -Z^{-1} v$ on
  $\partial\Omega_{\mathrm a} \times (0, T)$. -/
  absorbing_bc : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω.absorbing,
    ⟪τ t x, Ω.outwardNormal x⟫_ℝ = -P.impedance⁻¹ * v t x

end OperatorsAndSystems

/-! ### 3. Energy identity, box divergence theorem, decay, time reversal, and Lagrange duality -/

section EnergyAndDuality

private lemma pointwiseDiv_smul_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {φ : E → ℝ} {u : E → E} {x : E}
    (hφ : DifferentiableAt ℝ φ x) (hu : DifferentiableAt ℝ u x) :
    TauCeti.PDE.pointwiseDiv (fun y ↦ φ y • u y) x =
      ⟪gradient φ x, u x⟫_ℝ + φ x * TauCeti.PDE.pointwiseDiv u x := by
  rw [TauCeti.PDE.pointwiseDiv_apply, TauCeti.PDE.pointwiseDiv_apply,
    TauCeti.trace_fderiv_smul hφ hu, inner_gradient_left, add_comm]

private lemma pointwiseDiv_add_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E → E} {x : E}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    TauCeti.PDE.pointwiseDiv (fun y ↦ u y + v y) x =
      TauCeti.PDE.pointwiseDiv u x + TauCeti.PDE.pointwiseDiv v x := by
  rw [TauCeti.PDE.pointwiseDiv_apply, TauCeti.PDE.pointwiseDiv_apply,
    TauCeti.PDE.pointwiseDiv_apply, fderiv_fun_add hu hv]
  exact map_add (LinearMap.trace ℝ E) _ _

/-- Bulk acoustic energy density $\frac{1}{2}(\rho \|u\|^2 + K^{-1} p^2)$. -/
def acousticEnergyDensity {d : ℕ} (P : AcousticGravityParams)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * (P.ρ * ‖u t x‖ ^ 2 + P.bulkMod⁻¹ * (p t x) ^ 2)

/-- Definitional formula for `acousticEnergyDensity`. -/
theorem acousticEnergyDensity_def {d : ℕ} (P : AcousticGravityParams)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    acousticEnergyDensity P u p t x =
      (1 / 2 : ℝ) * (P.ρ * ‖u t x‖ ^ 2 + P.bulkMod⁻¹ * (p t x) ^ 2) := rfl

@[simp, grind =]
theorem acousticEnergyDensity_apply {d : ℕ} (P : AcousticGravityParams)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    acousticEnergyDensity P u p t x =
      (1 / 2 : ℝ) * (P.ρ * ‖u t x‖ ^ 2 + P.bulkMod⁻¹ * (p t x) ^ 2) := rfl

/-- Nonnegativity of the bulk acoustic energy density. -/
theorem acousticEnergyDensity_nonneg {d : ℕ} (P : AcousticGravityParams)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ acousticEnergyDensity P u p t x :=
  mul_nonneg (by positivity)
    (add_nonneg (mul_nonneg P.ρ_pos.le (sq_nonneg _))
      (mul_nonneg (inv_nonneg.mpr P.bulkMod_pos.le) (sq_nonneg _)))

/-- Surface gravity-wave potential energy density $\frac{1}{2} \rho g \eta^2$. -/
def surfaceEnergyDensity {d : ℕ} (P : AcousticGravityParams)
    (η : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * (P.ρ * P.grav * (η t x) ^ 2)

/-- Definitional formula for `surfaceEnergyDensity`. -/
theorem surfaceEnergyDensity_def {d : ℕ} (P : AcousticGravityParams)
    (η : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    surfaceEnergyDensity P η t x = (1 / 2 : ℝ) * (P.ρ * P.grav * (η t x) ^ 2) := rfl

@[simp, grind =]
theorem surfaceEnergyDensity_apply {d : ℕ} (P : AcousticGravityParams)
    (η : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    surfaceEnergyDensity P η t x = (1 / 2 : ℝ) * (P.ρ * P.grav * (η t x) ^ 2) := rfl

/-- Nonnegativity of the surface gravity-wave energy density. -/
theorem surfaceEnergyDensity_nonneg {d : ℕ} (P : AcousticGravityParams)
    (η : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ surfaceEnergyDensity P η t x :=
  mul_nonneg (by positivity) (mul_nonneg (mul_nonneg P.ρ_pos.le P.grav_pos.le) (sq_nonneg _))

private lemma hasDerivAt_norm_sq_of_differentiableAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : ℝ → E} {t : ℝ} (hu : DifferentiableAt ℝ u t) :
    HasDerivAt (fun s ↦ ‖u s‖ ^ 2) (2 * ⟪u t, deriv u t⟫_ℝ) t := by
  have hsq : (fun s ↦ ‖u s‖ ^ 2) = fun s ↦ ⟪u s, u s⟫_ℝ :=
    funext fun s ↦ (real_inner_self_eq_norm_sq _).symm
  rw [hsq]
  convert (hu.hasDerivAt.inner ℝ hu.hasDerivAt) using 1
  rw [real_inner_comm (deriv u t)]
  ring

private lemma hasDerivAt_sq_of_differentiableAt {p : ℝ → ℝ} {t : ℝ} (hp : DifferentiableAt ℝ p t) :
    HasDerivAt (fun s ↦ (p s) ^ 2) (2 * (p t * deriv p t)) t := by
  convert hp.hasDerivAt.pow 2 using 1
  ring

/-- Pointwise acoustic energy conservation law on $\Omega \times (0, T)$:
$\partial_t \big(\frac{1}{2}(\rho \|u\|^2 + K^{-1} p^2)\big) = -\mathrm{div}(p u)$. -/
theorem hasDerivAt_acousticEnergyDensity {d : ℕ} {P : AcousticGravityParams} {Ω : OceanDomain d}
    {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p η m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsClassicalFwdAcousticGravity P Ω T u p η m)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω.bulk) :
    HasDerivAt (fun s ↦ acousticEnergyDensity P u p s x)
      (-TauCeti.PDE.pointwiseDiv (fun y ↦ p t y • u t y) x) t := by
  have hcomb := ((hasDerivAt_norm_sq_of_differentiableAt
    (hsol.u_diff_time t ht x hx)).const_mul P.ρ |>.add
    ((hasDerivAt_sq_of_differentiableAt (hsol.p_diff_time t ht x hx)).const_mul
      P.bulkMod⁻¹)).const_mul (1 / 2 : ℝ)
  have hu_der : P.ρ * ⟪u t x, timeDeriv u t x⟫_ℝ = -⟪gradient (p t) x, u t x⟫_ℝ := by
    have heq : P.ρ • timeDeriv u t x = -spatialGrad p t x :=
      eq_neg_of_add_eq_zero_left (hsol.momentum_eq t ht x hx)
    rw [← real_inner_smul_right, heq, inner_neg_right, real_inner_comm, spatialGrad_apply]
  have hp_der : P.bulkMod⁻¹ * (p t x * timeDeriv p t x) =
      -(p t x * TauCeti.PDE.pointwiseDiv (u t) x) := by
    have heq : P.bulkMod⁻¹ * timeDeriv p t x = -spatialDiv u t x :=
      eq_neg_of_add_eq_zero_left (hsol.mass_eq t ht x hx)
    calc P.bulkMod⁻¹ * (p t x * timeDeriv p t x)
        = p t x * (P.bulkMod⁻¹ * timeDeriv p t x) := by ring
      _ = p t x * (-spatialDiv u t x) := by rw [heq]
      _ = -(p t x * TauCeti.PDE.pointwiseDiv (u t) x) := by rw [spatialDiv_apply]; ring
  have hdiv := pointwiseDiv_smul_real (hsol.p_diff_space t ht x hx) (hsol.u_diff_space t ht x hx)
  refine hcomb.congr_deriv ?_
  calc (1 / 2 : ℝ) * (P.ρ * (2 * ⟪u t x, timeDeriv u t x⟫_ℝ) +
        P.bulkMod⁻¹ * (2 * (p t x * timeDeriv p t x)))
      = P.ρ * ⟪u t x, timeDeriv u t x⟫_ℝ + P.bulkMod⁻¹ * (p t x * timeDeriv p t x) := by ring
    _ = -(⟪gradient (p t) x, u t x⟫_ℝ + p t x * TauCeti.PDE.pointwiseDiv (u t) x) := by
        rw [hu_der, hp_der]; ring
    _ = -TauCeti.PDE.pointwiseDiv (fun y ↦ p t y • u t y) x := by rw [← hdiv]


/-! ### Time-reversal equivalence and forward-adjoint Lagrange duality -/

/-- Time-reversal transformation `t ↦ (τ (T - t), -v (T - t), -ξ (T - t))` mapping backward-in-time
adjoint states $(\tau, v, \xi)$ to forward-in-time states $(u, p, \eta)$. -/
def timeReverseAdj {d : ℕ} (T : ℝ)
    (τ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (v ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    (ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ×
    (ℝ → EuclideanSpace ℝ (Fin d) → ℝ) ×
    (ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :=
  (fun t x ↦ τ (T - t) x, fun t x ↦ -v (T - t) x, fun t x ↦ -ξ (T - t) x)

@[simp, grind =]
theorem timeReverseAdj_fst {d : ℕ} (T : ℝ)
    (τ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (v ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    (timeReverseAdj T τ v ξ).1 = fun t x ↦ τ (T - t) x := rfl

@[simp, grind =]
theorem timeReverseAdj_snd_fst {d : ℕ} (T : ℝ)
    (τ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (v ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    (timeReverseAdj T τ v ξ).2.1 = fun t x ↦ -v (T - t) x := rfl

@[simp, grind =]
theorem timeReverseAdj_snd_snd {d : ℕ} (T : ℝ)
    (τ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (v ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    (timeReverseAdj T τ v ξ).2.2 = fun t x ↦ -ξ (T - t) x := rfl

private lemma hasDerivAt_sub_left (T t : ℝ) : HasDerivAt (fun s : ℝ ↦ T - s) (-1) t := by
  simpa using (hasDerivAt_id t).const_sub T

private lemma deriv_comp_sub_left {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {T t : ℝ} (hf : DifferentiableAt ℝ f (T - t)) :
    deriv (fun s ↦ f (T - s)) t = -deriv f (T - t) := by
  have hcomp : HasDerivAt (fun s ↦ f (T - s)) ((-1 : ℝ) • deriv f (T - t)) t :=
    hf.hasDerivAt.scomp t (hasDerivAt_sub_left T t)
  simpa using hcomp.deriv

private lemma deriv_neg_comp_sub_left {f : ℝ → ℝ} {T t : ℝ} (hf : DifferentiableAt ℝ f (T - t)) :
    deriv (fun s ↦ -f (T - s)) t = deriv f (T - t) := by
  have hcomp : HasDerivAt (fun s ↦ -f (T - s)) (-((-1 : ℝ) * deriv f (T - t))) t :=
    (hf.hasDerivAt.scomp t (hasDerivAt_sub_left T t)).neg
  simpa using hcomp.deriv

private lemma gradient_neg_fun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (x : E) :
    gradient (fun y ↦ -f y) x = -gradient f x := by
  simp [gradient, fderiv_fun_neg]

/-- Time-reversal equivalence: `(τ, v, ξ)` satisfies the homogeneous adjoint p2o acoustic-gravity
PDE (`adjSrc = 0`) with terminal condition at $t = T$ if and only if `timeReverseAdj T τ v ξ`
satisfies the unforced forward acoustic-gravity PDE (`m = 0`) with initial condition at $t = 0$
and positive absorbing impedance $+Z^{-1}$. -/
theorem isClassicalFwdAcousticGravity_timeReverseAdj_iff {d : ℕ} {P : AcousticGravityParams}
    {Ω : OceanDomain d} {T : ℝ}
    (τ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (v ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsClassicalFwdAcousticGravity P Ω T
        (timeReverseAdj T τ v ξ).1 (timeReverseAdj T τ v ξ).2.1 (timeReverseAdj T τ v ξ).2.2 0 ↔
      IsClassicalAdjP2O P Ω T τ v ξ 0 := by
  have hrev : ∀ {t : ℝ}, t ∈ Set.Ioo 0 T ↔ T - t ∈ Set.Ioo 0 T := fun {t} ↦
    ⟨fun ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩,
     fun ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
  constructor
  · intro hf
    have hdiff_τ : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω.bulk, DifferentiableAt ℝ (fun s ↦ τ s x) t := by
      intro t ht x hx
      have hcomp := (hf.u_diff_time (T - t) (hrev.mp ht) x hx).comp t
        (hasDerivAt_sub_left T t).differentiableAt
      convert hcomp using 1; ext s; simp
    have hdiff_v : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω.bulk, DifferentiableAt ℝ (fun s ↦ v s x) t := by
      intro t ht x hx
      have hcomp := ((hf.p_diff_time (T - t) (hrev.mp ht) x hx).comp t
        (hasDerivAt_sub_left T t).differentiableAt).neg
      convert hcomp using 1; ext s; simp
    have hdiff_ξ : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω.surface, DifferentiableAt ℝ (fun s ↦ ξ s x) t := by
      intro t ht x hx
      have hcomp := ((hf.η_diff_time (T - t) (hrev.mp ht) x hx).comp t
        (hasDerivAt_sub_left T t).differentiableAt).neg
      convert hcomp using 1; ext s; simp
    refine ⟨hf.time_pos, hdiff_τ, hdiff_v,
      fun t ht x hx ↦ by simpa using hf.u_diff_space (T - t) (hrev.mp ht) x hx,
      fun t ht x hx ↦ by simpa using (hf.p_diff_space (T - t) (hrev.mp ht) x hx).neg,
      hdiff_ξ,
      fun x hx ↦ ⟨by simpa using (hf.init_bulk x hx).1,
        by simpa [neg_eq_zero] using (hf.init_bulk x hx).2⟩,
      fun x hx ↦ by simpa [neg_eq_zero] using hf.init_surface x hx,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht x hx
      have hm := hf.momentum_eq (T - t) (hrev.mp ht) x hx
      have htd : timeDeriv (timeReverseAdj T τ v ξ).1 (T - t) x = -timeDeriv τ t x := by
        rw [timeDeriv_apply, timeReverseAdj_fst]
        simpa using deriv_comp_sub_left (f := fun s ↦ τ s x) (T := T) (t := T - t)
          (by simpa using hdiff_τ t ht x hx)
      have hgr : spatialGrad (timeReverseAdj T τ v ξ).2.1 (T - t) x = -spatialGrad v t x := by
        rw [spatialGrad_apply, timeReverseAdj_snd_fst, spatialGrad_apply]
        simpa using gradient_neg_fun (v t) x
      rw [htd, hgr] at hm
      exact neg_eq_zero.mp (by simpa [smul_neg, neg_add_rev, add_comm] using hm)
    · intro t ht x hx
      have hm := hf.mass_eq (T - t) (hrev.mp ht) x hx
      have htd : timeDeriv (timeReverseAdj T τ v ξ).2.1 (T - t) x = timeDeriv v t x := by
        rw [timeDeriv_apply, timeReverseAdj_snd_fst]
        simpa using deriv_neg_comp_sub_left (f := fun s ↦ v s x) (T := T) (t := T - t)
          (by simpa using hdiff_v t ht x hx)
      have hdv : spatialDiv (timeReverseAdj T τ v ξ).1 (T - t) x = spatialDiv τ t x := by
        simp [spatialDiv_apply]
      rwa [htd, hdv] at hm
    · intro t ht x hx
      have hbc := hf.surface_pressure_bc (T - t) (hrev.mp ht) x hx
      simp only [timeReverseAdj_snd_fst, timeReverseAdj_snd_snd, sub_sub_cancel] at hbc
      linarith
    · intro t ht x hx
      have hbc := hf.surface_kinematic_bc (T - t) (hrev.mp ht) x hx
      have htd : timeDeriv (timeReverseAdj T τ v ξ).2.2 (T - t) x = timeDeriv ξ t x := by
        rw [timeDeriv_apply, timeReverseAdj_snd_snd]
        simpa using deriv_neg_comp_sub_left (f := fun s ↦ ξ s x) (T := T) (t := T - t)
          (by simpa using hdiff_ξ t ht x hx)
      rw [htd, timeReverseAdj_fst] at hbc
      dsimp only at hbc
      rwa [sub_sub_cancel] at hbc
    · intro t ht x hx
      simpa using hf.bottom_bc (T - t) (hrev.mp ht) x hx
    · intro t ht x hx
      simpa using hf.absorbing_bc (T - t) (hrev.mp ht) x hx
  · intro ha
    refine ⟨ha.time_pos,
      fun t ht x hx ↦ (ha.τ_diff_time (T - t) (hrev.mp ht) x hx).comp t
        (hasDerivAt_sub_left T t).differentiableAt,
      fun t ht x hx ↦ ((ha.v_diff_time (T - t) (hrev.mp ht) x hx).comp t
        (hasDerivAt_sub_left T t).differentiableAt).neg,
      fun t ht x hx ↦ by simpa using ha.τ_diff_space (T - t) (hrev.mp ht) x hx,
      fun t ht x hx ↦ by simpa using (ha.v_diff_space (T - t) (hrev.mp ht) x hx).neg,
      fun t ht x hx ↦ ((ha.ξ_diff_time (T - t) (hrev.mp ht) x hx).comp t
        (hasDerivAt_sub_left T t).differentiableAt).neg,
      fun x hx ↦ by have hT := ha.term_bulk x hx; simp [hT.1, hT.2],
      fun x hx ↦ by simp [ha.term_surface x hx],
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht x hx
      have htd : timeDeriv (timeReverseAdj T τ v ξ).1 t x = -timeDeriv τ (T - t) x := by
        rw [timeDeriv_apply, timeReverseAdj_fst]
        exact deriv_comp_sub_left (ha.τ_diff_time (T - t) (hrev.mp ht) x hx)
      have hgr : spatialGrad (timeReverseAdj T τ v ξ).2.1 t x = -spatialGrad v (T - t) x := by
        rw [spatialGrad_apply, timeReverseAdj_snd_fst, spatialGrad_apply]
        exact gradient_neg_fun (v (T - t)) x
      rw [htd, hgr]
      have hneg : -(P.ρ • timeDeriv τ (T - t) x + spatialGrad v (T - t) x) = 0 := by
        rw [ha.momentum_eq (T - t) (hrev.mp ht) x hx, neg_zero]
      simpa [smul_neg, neg_add_rev, add_comm] using hneg
    · intro t ht x hx
      have htd : timeDeriv (timeReverseAdj T τ v ξ).2.1 t x = timeDeriv v (T - t) x := by
        rw [timeDeriv_apply, timeReverseAdj_snd_fst]
        exact deriv_neg_comp_sub_left (ha.v_diff_time (T - t) (hrev.mp ht) x hx)
      have hdv : spatialDiv (timeReverseAdj T τ v ξ).1 t x = spatialDiv τ (T - t) x := by
        simp [spatialDiv_apply]
      rw [htd, hdv]
      exact ha.mass_eq (T - t) (hrev.mp ht) x hx
    · intro t ht x hx
      simp only [timeReverseAdj_snd_fst, timeReverseAdj_snd_snd]
      rw [ha.surface_pressure_bc (T - t) (hrev.mp ht) x hx]
      ring
    · intro t ht x hx
      have htd : timeDeriv (timeReverseAdj T τ v ξ).2.2 t x = timeDeriv ξ (T - t) x := by
        rw [timeDeriv_apply, timeReverseAdj_snd_snd]
        exact deriv_neg_comp_sub_left (ha.ξ_diff_time (T - t) (hrev.mp ht) x hx)
      rw [htd, timeReverseAdj_fst, ha.surface_kinematic_bc (T - t) (hrev.mp ht) x hx]
    · intro t ht x hx
      simpa using ha.bottom_bc (T - t) (hrev.mp ht) x hx
    · intro t ht x hx
      simp only [timeReverseAdj_fst, timeReverseAdj_snd_fst]
      rw [ha.absorbing_bc (T - t) (hrev.mp ht) x hx]
      ring

/-- Forward direction of the time-reversal equivalence for homogeneous adjoint p2o solutions. -/
theorem IsClassicalAdjP2O.isClassicalFwdAcousticGravity_timeReverseAdj {d : ℕ}
    {P : AcousticGravityParams} {Ω : OceanDomain d} {T : ℝ}
    {τ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {v ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadj : IsClassicalAdjP2O P Ω T τ v ξ 0) :
    IsClassicalFwdAcousticGravity P Ω T
      (timeReverseAdj T τ v ξ).1 (timeReverseAdj T τ v ξ).2.1 (timeReverseAdj T τ v ξ).2.2 0 :=
  (isClassicalFwdAcousticGravity_timeReverseAdj_iff τ v ξ).mpr hadj

private lemma hasDerivAt_lagrangeDensity_core {d : ℕ} {P : AcousticGravityParams}
    {Ω : OceanDomain d} {T : ℝ}
    {u τ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p η m v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hfwd : IsClassicalFwdAcousticGravity P Ω T u p η m)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω.bulk)
    (hτ_t : DifferentiableAt ℝ (fun s ↦ τ s x) t) (hv_t : DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hτ_x : DifferentiableAt ℝ (τ t) x) (hv_x : DifferentiableAt ℝ (v t) x)
    (hmom_adj : P.ρ • timeDeriv τ t x + spatialGrad v t x = 0)
    (hmass_adj : P.bulkMod⁻¹ * timeDeriv v t x + spatialDiv τ t x = 0) :
    HasDerivAt (fun s ↦ P.ρ * ⟪u s x, τ s x⟫_ℝ + P.bulkMod⁻¹ * (p s x * v s x))
      (-TauCeti.PDE.pointwiseDiv (fun y ↦ p t y • τ t y + v t y • u t y) x) t := by
  have hinner := (hfwd.u_diff_time t ht x hx).hasDerivAt.inner ℝ hτ_t.hasDerivAt
  have hmul := (hfwd.p_diff_time t ht x hx).hasDerivAt.mul hv_t.hasDerivAt
  have hcomb := (hinner.const_mul P.ρ).add (hmul.const_mul P.bulkMod⁻¹)
  have hu_der : P.ρ * ⟪u t x, timeDeriv τ t x⟫_ℝ = -⟪gradient (v t) x, u t x⟫_ℝ := by
    have heq : P.ρ • timeDeriv τ t x = -spatialGrad v t x := eq_neg_of_add_eq_zero_left hmom_adj
    rw [← real_inner_smul_right, heq, inner_neg_right, real_inner_comm, spatialGrad_apply]
  have hτ_der : P.ρ * ⟪timeDeriv u t x, τ t x⟫_ℝ = -⟪gradient (p t) x, τ t x⟫_ℝ := by
    have heq : P.ρ • timeDeriv u t x = -spatialGrad p t x :=
      eq_neg_of_add_eq_zero_left (hfwd.momentum_eq t ht x hx)
    rw [← real_inner_smul_left, heq, inner_neg_left, spatialGrad_apply]
  have hp_der : P.bulkMod⁻¹ * (timeDeriv p t x * v t x) =
      -(v t x * TauCeti.PDE.pointwiseDiv (u t) x) := by
    have heq : P.bulkMod⁻¹ * timeDeriv p t x = -spatialDiv u t x :=
      eq_neg_of_add_eq_zero_left (hfwd.mass_eq t ht x hx)
    calc P.bulkMod⁻¹ * (timeDeriv p t x * v t x)
        = v t x * (P.bulkMod⁻¹ * timeDeriv p t x) := by ring
      _ = v t x * (-spatialDiv u t x) := by rw [heq]
      _ = -(v t x * TauCeti.PDE.pointwiseDiv (u t) x) := by rw [spatialDiv_apply]; ring
  have hv_der : P.bulkMod⁻¹ * (p t x * timeDeriv v t x) =
      -(p t x * TauCeti.PDE.pointwiseDiv (τ t) x) := by
    have heq : P.bulkMod⁻¹ * timeDeriv v t x = -spatialDiv τ t x :=
      eq_neg_of_add_eq_zero_left hmass_adj
    calc P.bulkMod⁻¹ * (p t x * timeDeriv v t x)
        = p t x * (P.bulkMod⁻¹ * timeDeriv v t x) := by ring
      _ = p t x * (-spatialDiv τ t x) := by rw [heq]
      _ = -(p t x * TauCeti.PDE.pointwiseDiv (τ t) x) := by rw [spatialDiv_apply]; ring
  have hdiv1 := pointwiseDiv_smul_real (hfwd.p_diff_space t ht x hx) hτ_x
  have hdiv2 := pointwiseDiv_smul_real hv_x (hfwd.u_diff_space t ht x hx)
  have hdiv_sum :
      TauCeti.PDE.pointwiseDiv (fun y ↦ p t y • τ t y + v t y • u t y) x =
        TauCeti.PDE.pointwiseDiv (fun y ↦ p t y • τ t y) x +
          TauCeti.PDE.pointwiseDiv (fun y ↦ v t y • u t y) x :=
    pointwiseDiv_add_real
      ((hfwd.p_diff_space t ht x hx).smul hτ_x) (hv_x.smul (hfwd.u_diff_space t ht x hx))
  refine hcomb.congr_deriv ?_
  change P.ρ * (⟪u t x, timeDeriv τ t x⟫_ℝ + ⟪timeDeriv u t x, τ t x⟫_ℝ) +
      P.bulkMod⁻¹ * (timeDeriv p t x * v t x + p t x * timeDeriv v t x) = _
  calc P.ρ * (⟪u t x, timeDeriv τ t x⟫_ℝ + ⟪timeDeriv u t x, τ t x⟫_ℝ) +
        P.bulkMod⁻¹ * (timeDeriv p t x * v t x + p t x * timeDeriv v t x)
      = P.ρ * ⟪u t x, timeDeriv τ t x⟫_ℝ + P.ρ * ⟪timeDeriv u t x, τ t x⟫_ℝ +
          P.bulkMod⁻¹ * (timeDeriv p t x * v t x) +
          P.bulkMod⁻¹ * (p t x * timeDeriv v t x) := by ring
    _ = -TauCeti.PDE.pointwiseDiv (fun y ↦ p t y • τ t y + v t y • u t y) x := by
        rw [hu_der, hτ_der, hp_der, hv_der, hdiv_sum, hdiv1, hdiv2]; ring

/-- **Forward-Adjoint Pointwise Lagrange Identity** for forward solutions `(u, p, η)` and
adjoint p2o solutions `(τ, v, ξ)` on $\Omega \times (0, T)$. -/
theorem hasDerivAt_lagrangeDensity {d : ℕ} {P : AcousticGravityParams} {Ω : OceanDomain d}
    {T : ℝ} {u τ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p η m v ξ adjSrc : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hfwd : IsClassicalFwdAcousticGravity P Ω T u p η m)
    (hadj : IsClassicalAdjP2O P Ω T τ v ξ adjSrc)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω.bulk) :
    HasDerivAt (fun s ↦ P.ρ * ⟪u s x, τ s x⟫_ℝ + P.bulkMod⁻¹ * (p s x * v s x))
      (-TauCeti.PDE.pointwiseDiv (fun y ↦ p t y • τ t y + v t y • u t y) x) t :=
  hasDerivAt_lagrangeDensity_core hfwd ht hx (hadj.τ_diff_time t ht x hx)
    (hadj.v_diff_time t ht x hx) (hadj.τ_diff_space t ht x hx) (hadj.v_diff_space t ht x hx)
    (hadj.momentum_eq t ht x hx) (hadj.mass_eq t ht x hx)

/-- **Forward-Adjoint Pointwise Lagrange Identity** for adjoint p2q solutions `(τ, v, ξ)`. -/
theorem hasDerivAt_lagrangeDensity_p2q {d : ℕ} {P : AcousticGravityParams} {Ω : OceanDomain d}
    {T : ℝ} {u τ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p η m v ξ adjQSrc : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hfwd : IsClassicalFwdAcousticGravity P Ω T u p η m)
    (hadj : IsClassicalAdjP2Q P Ω T τ v ξ adjQSrc)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω.bulk) :
    HasDerivAt (fun s ↦ P.ρ * ⟪u s x, τ s x⟫_ℝ + P.bulkMod⁻¹ * (p s x * v s x))
      (-TauCeti.PDE.pointwiseDiv (fun y ↦ p t y • τ t y + v t y • u t y) x) t :=
  hasDerivAt_lagrangeDensity_core hfwd ht hx (hadj.τ_diff_time t ht x hx)
    (hadj.v_diff_time t ht x hx) (hadj.τ_diff_space t ht x hx) (hadj.v_diff_space t ht x hx)
    (hadj.momentum_eq t ht x hx) (hadj.mass_eq t ht x hx)


end EnergyAndDuality

end Papers.arxiv_2501_14911
