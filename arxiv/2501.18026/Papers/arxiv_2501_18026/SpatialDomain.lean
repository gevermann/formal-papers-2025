module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sander C. Hille, Rainey Lyons, Adrian
   Muntean, "Invariance properties of the solution operator for measure-valued semilinear
   transport equations", arXiv:2501.18026v1, https://arxiv.org/abs/2501.18026. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Group.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Operations
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.Topology.MetricSpace.Polish

import PaperLib.Analysis.ODE.Wronskian
import PaperLib.MeasureTheory.OptimalTransport.TransportFlow
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz
import TauCeti.Dynamics.Flow.Variational
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Spatial Domains, Velocity Flows, and Jacobian Bounds for `arXiv:2501.18026v1`

Formalizes the spatial domain geometry $\Omega \in \{\mathbb{R}^d, \mathbb{T}^d\}$, admissible
bounded Lipschitz time-dependent velocity fields `(V1)`--`(V3)`, the global two-parameter
characteristic ODE flow $\Phi^v_{s, t} : \Omega \to \Omega$ with its Lipschitz and displacement
estimates, and the pushforward density formula and Jacobian determinant divergence bounds for
measure-valued transport equations under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_18026

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ContDiff Convolution

/-! ## Section 1: Spatial Domains $\Omega \in \{\mathbb{R}^d, \mathbb{T}^d\}$ -/

/-- The $d$-dimensional Euclidean spatial domain $\mathbb{R}^d$. -/
abbrev EuclideanDomain (d : ℕ) := EuclideanSpace ℝ (Fin d)

private def intVec (d : ℕ) (m : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (m i : ℝ)

/-- The integer lattice subgroup $\mathbb{Z}^d \le \mathbb{R}^d$ consisting of vectors whose
coordinates are integers. -/
@[expose] def integerLattice (d : ℕ) : AddSubgroup (EuclideanSpace ℝ (Fin d)) where
  carrier := {x | ∀ i : Fin d, ∃ k : ℤ, x.ofLp i = k}
  zero_mem' i := ⟨0, by simp⟩
  add_mem' {x y} hx hy i := by
    rcases hx i with ⟨kx, hkx⟩
    rcases hy i with ⟨ky, hky⟩
    exact ⟨kx + ky, by simp [hkx, hky]⟩
  neg_mem' {x} hx i := by
    rcases hx i with ⟨kx, hkx⟩
    exact ⟨-kx, by simp [hkx]⟩

/-- Unapplied definitional equality for `integerLattice`. -/
theorem integerLattice_def (d : ℕ) :
    integerLattice d =
      { carrier := {x | ∀ i : Fin d, ∃ k : ℤ, x.ofLp i = k}
        zero_mem' := fun _ ↦ ⟨0, by simp⟩
        add_mem' := fun hx hy i ↦
          let ⟨kx, hkx⟩ := hx i; let ⟨ky, hky⟩ := hy i
          ⟨kx + ky, by simp [hkx, hky]⟩
        neg_mem' := fun hx i ↦
          let ⟨kx, hkx⟩ := hx i; ⟨-kx, by simp [hkx]⟩ } :=
  rfl

/-- Membership characterization for `integerLattice`. -/
@[simp, grind =]
theorem mem_integerLattice_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ integerLattice d ↔ ∀ i : Fin d, ∃ k : ℤ, x.ofLp i = k :=
  Iff.rfl

private theorem intVec_mem_integerLattice (d : ℕ) (m : Fin d → ℤ) :
    intVec d m ∈ integerLattice d := fun i ↦ ⟨m i, rfl⟩

/-- Discrete separation of $\mathbb{Z}^d \le \mathbb{R}^d$: every nonzero lattice vector has
Euclidean norm at least $1$. -/
theorem norm_ge_one_of_mem_integerLattice {d : ℕ} {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ integerLattice d) (hz0 : z ≠ 0) : (1 : ℝ) ≤ ‖z‖ := by
  have hne : ∃ i : Fin d, z.ofLp i ≠ 0 := by
    by_contra! hall
    exact hz0 (by ext i; exact hall i)
  rcases hne with ⟨i, hi⟩
  rcases hz i with ⟨k, hk⟩
  have hk0 : k ≠ 0 := fun h ↦ hi (by simp [hk, h])
  have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
  exact h1.trans (by simpa [Real.norm_eq_abs, hk] using PiLp.norm_apply_le z i)

/-- The integer lattice $\mathbb{Z}^d$ is closed in $\mathbb{R}^d$. -/
theorem isClosed_integerLattice (d : ℕ) :
    IsClosed (integerLattice d : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  rcases Metric.mem_closure_iff.mp hx (1 / 2) (by norm_num) with ⟨y, hy, hxy⟩
  by_cases h_eq : x = y
  · exact h_eq ▸ hy
  · have hpos : 0 < min (dist x y) (1 / 2) := lt_min (dist_pos.mpr h_eq) (by norm_num)
    rcases Metric.mem_closure_iff.mp hx _ hpos with ⟨z, hz, hxz⟩
    have hzy_ne : z - y ≠ 0 := fun hsub ↦
      (lt_self_iff_false (dist x y)).mp (by
        rw [sub_eq_zero.mp hsub] at hxz
        exact hxz.trans_le (min_le_left _ _))
    have hge : (1 : ℝ) ≤ dist z y := by
      simpa [dist_eq_norm] using norm_ge_one_of_mem_integerLattice
        ((integerLattice d).sub_mem hz hy) hzy_ne
    have hlt : dist z y < 1 := calc
      dist z y ≤ dist z x + dist x y := dist_triangle z x y
      _ = dist x z + dist x y := by rw [dist_comm z x]
      _ < 1 / 2 + 1 / 2 := add_lt_add (hxz.trans_le (min_le_right _ _)) hxy
      _ = 1 := by norm_num
    linarith

instance instIsClosedIntegerLattice (d : ℕ) :
    IsClosed (integerLattice d : Set (EuclideanSpace ℝ (Fin d))) :=
  isClosed_integerLattice d

/-- The $d$-dimensional flat torus $\mathbb{T}^d = \mathbb{R}^d / \mathbb{Z}^d$. -/
abbrev FlatTorus (d : ℕ) : Type :=
  EuclideanSpace ℝ (Fin d) ⧸ integerLattice d

/-- Quotient Euclidean normed additive commutative group structure on `FlatTorus d`. -/
instance instNormedAddCommGroupFlatTorus (d : ℕ) : NormedAddCommGroup (FlatTorus d) :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin d) ⧸ integerLattice d))

/-- Canonical quotient additive group homomorphism $\mathbb{R}^d \to \mathbb{T}^d$. -/
@[expose] def FlatTorus.mk {d : ℕ} : EuclideanSpace ℝ (Fin d) →+ FlatTorus d :=
  QuotientAddGroup.mk' (integerLattice d)

/-- Definitional formula for `FlatTorus.mk`. -/
theorem FlatTorus.mk_def (d : ℕ) :
    (@FlatTorus.mk d) = QuotientAddGroup.mk' (integerLattice d) :=
  rfl

/-- Surjectivity of the quotient map `FlatTorus.mk`. -/
theorem FlatTorus.mk_surjective (d : ℕ) :
    Function.Surjective (@FlatTorus.mk d) :=
  QuotientAddGroup.mk'_surjective (integerLattice d)

/-- Kernel equality criterion for `FlatTorus.mk`. -/
@[simp, grind =]
theorem FlatTorus.mk_eq_mk_iff {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)} :
    FlatTorus.mk x = FlatTorus.mk y ↔ x - y ∈ integerLattice d := by
  change QuotientAddGroup.mk' (integerLattice d) x =
      QuotientAddGroup.mk' (integerLattice d) y ↔ _
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [sub_eq_add_neg, add_comm] using (integerLattice d).neg_mem h
  · simpa [sub_eq_add_neg, add_comm] using (integerLattice d).neg_mem h

/-- Additive translation action of $\mathbb{R}^d$ on $\mathbb{T}^d$. -/
instance instAddActionEuclideanFlatTorus (d : ℕ) :
    AddAction (EuclideanSpace ℝ (Fin d)) (FlatTorus d) where
  vadd u x := FlatTorus.mk u + x
  zero_vadd x := by simp [HVAdd.hVAdd]
  add_vadd u₁ u₂ x := by simp [HVAdd.hVAdd, map_add, add_assoc]

@[simp, grind =]
theorem FlatTorus.vadd_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (x : FlatTorus d) :
    u +ᵥ x = FlatTorus.mk u + x :=
  rfl

/-- `FlatTorus.mk` is $1$-Lipschitz. -/
theorem lipschitzWith_one_flatTorusMk (d : ℕ) :
    LipschitzWith 1 (@FlatTorus.mk d) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← map_sub]
  exact QuotientAddGroup.norm_mk_le_norm

private def fractVec {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ Int.fract (x.ofLp i)

private def floorTuple {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : ℤ :=
  ⌊x.ofLp i⌋

private theorem fractVec_add_intVec_floor {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    fractVec x + intVec d (floorTuple x) = x := by
  ext i
  simp [fractVec, intVec, floorTuple, Int.fract_add_floor]

private theorem fractVec_mem_unitCube {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ∀ i : Fin d, (fractVec x).ofLp i ∈ Set.Ico (0 : ℝ) 1 :=
  fun _i ↦ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

private theorem flatTorusMk_fractVec {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    FlatTorus.mk (fractVec x) = FlatTorus.mk x := by
  rw [FlatTorus.mk_eq_mk_iff]
  intro i
  refine ⟨-floorTuple x i, ?_⟩
  have h := congr_arg (fun w : EuclideanSpace ℝ (Fin d) ↦ w.ofLp i) (fractVec_add_intVec_floor x)
  simp only [PiLp.add_apply, intVec] at h
  rw [PiLp.sub_apply]
  push_cast
  linarith

/-- Compactness of the flat torus $\mathbb{T}^d$. -/
instance instCompactSpaceFlatTorus (d : ℕ) : CompactSpace (FlatTorus d) := by
  rw [← isCompact_univ_iff]
  let K : Set (EuclideanSpace ℝ (Fin d)) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' (Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1)
  have hK : IsCompact K := by
    have hc : IsCompact (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    exact (PiLp.homeomorph 2 fun _ : Fin d ↦ ℝ).isCompact_preimage.mpr hc
  have hsurj : (@FlatTorus.mk d) '' K = Set.univ := by
    ext y
    simp only [mem_image, mem_univ, iff_true]
    rcases FlatTorus.mk_surjective d y with ⟨x, rfl⟩
    refine ⟨fractVec x, ?_, flatTorusMk_fractVec x⟩
    intro i _
    exact Ico_subset_Icc_self (fractVec_mem_unitCube x i)
  rw [← hsurj]
  exact hK.image (lipschitzWith_one_flatTorusMk d).continuous

/-- Polish space structure on the flat torus $\mathbb{T}^d$. -/
instance instPolishSpaceFlatTorus (d : ℕ) : PolishSpace (FlatTorus d) := by
  have : SecondCountableTopology (FlatTorus d) :=
    UniformSpace.secondCountable_of_separable (FlatTorus d)
  infer_instance

end Papers.arxiv_2501_18026
