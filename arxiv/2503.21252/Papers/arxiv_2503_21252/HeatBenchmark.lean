module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Klein, Mario Ohlberger,
   "Multi-fidelity Learning of Reduced Order Models for Parabolic PDE Constrained Optimization",
   arXiv:2503.21252, https://arxiv.org/abs/2503.21252. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21252.MLErrorBounds
public import TauCeti.Analysis.PDE.DirichletProblem
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Sobolev Building-Floor Heat Benchmark and Formalization-Note Counterexamples

Constructs the two-dimensional Sobolev $H^1_0(\Omega)$ parabolic optimal control benchmark on
$\Omega = (0, 2) \times (0, 1) \subset \mathbb{R}^2$ with indicator-weighted wall, door, boundary,
and air conductivity regions, heater forcing, ramp-up $b(t) = \min\{2t, 1\}$, and Tikhonov
regularization around $\hat{\mu} = (0.05, 0.05) \in [0.01, 0.1]^2$. Proves strict unique global
optimality of $\hat{\mu}$, joint non-vacuity on $H^1_0(\Omega)$, and counterexamples on
`ParabolicProblem` and `MLSurrogate` carriers for every item in `Papers/arxiv_2503_21252/README.md`
(`## Formalization Notes`).

## Source correspondence

- `RB_ML_1.tex` (`arXiv:2503.21252v1`), Subsection 6.1
  (`ssec:num_exp_setup`, lines 875–892), lines 280–284 (discrete Lagrangian $\Delta t$ weight),
  `\label{thm:obj_error_op}` ($b(t^k)$ factor in the RB gradient estimator), and
  `\label{thm:error_est_ML}` ($2\|F\|$ factor on $\mathcal{S}_{\mathbb{D}}(g_{\mathrm{ref}})$).
-/

public section
noncomputable section

open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2503_21252

attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p
  TauCeti.PDE.instNormedSpaceW1p

local instance instHaarVolumeFin2 :
    (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2))).IsAddHaarMeasure :=
  inferInstance

/-! ### 1. Building-Floor Domain $\Omega = (0, 2) \times (0, 1) \subset \mathbb{R}^2$ -/

/-- Open rectangular building-floor domain $\Omega = (0, 2) \times (0, 1) \subset \mathbb{R}^2$. -/
def buildingFloorSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 < x 0 ∧ x 0 < 2 ∧ 0 < x 1 ∧ x 1 < 1}

@[simp, grind =] theorem mem_buildingFloorSet_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ buildingFloorSet ↔ 0 < x 0 ∧ x 0 < 2 ∧ 0 < x 1 ∧ x 1 < 1 := by rfl

theorem isOpen_buildingFloorSet : IsOpen buildingFloorSet := by
  have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := PiLp.continuous_apply 2 _ 1
  exact (isOpen_lt continuous_const hc0).inter <| (isOpen_lt hc0 continuous_const).inter <|
    (isOpen_lt continuous_const hc1).inter (isOpen_lt hc1 continuous_const)

/-- Witness that the building-floor domain $\Omega = (0,2)\times(0,1)$ is nonempty. -/
theorem nonempty_buildingFloorSet : buildingFloorSet.Nonempty := by
  refine ⟨WithLp.toLp 2 ![1, 1 / 2], ?_⟩
  simp only [mem_buildingFloorSet_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]; norm_num

/-- Inclusion of $\Omega = (0, 2) \times (0, 1)$ inside the open Euclidean ball of radius $3$. -/
theorem buildingFloorSet_subset_ball :
    buildingFloorSet ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 3 := by
  rintro x ⟨_, _, _, _⟩; rw [Metric.mem_ball, dist_zero_right]
  have hsq : ‖x‖ ^ 2 < 3 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]; nlinarith
  nlinarith [norm_nonneg x]

/-- Boundedness of the building-floor domain $\Omega = (0, 2) \times (0, 1)$. -/
theorem isBounded_buildingFloorSet : Bornology.IsBounded buildingFloorSet :=
  Metric.isBounded_ball.subset buildingFloorSet_subset_ball

/-- Bundled open set $\Omega = (0, 2) \times (0, 1)$ in $\mathbb{R}^2$. -/
def buildingFloorDomain : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨buildingFloorSet, isOpen_buildingFloorSet⟩

@[simp] theorem coe_buildingFloorDomain :
    (buildingFloorDomain : Set (EuclideanSpace ℝ (Fin 2))) = buildingFloorSet := by rfl

/-- Zero-trace Sobolev Hilbert state space $V = H^1_0(\Omega) = W^{1,2}_0(\Omega)$ on $\Omega$. -/
abbrev BuildingSobolevSpace : Type := TauCeti.W1p0 MeasureTheory.volume buildingFloorDomain 2

/-- Pivot Lebesgue space $L^2(\Omega)$ on the building floor. -/
abbrev BuildingL2Space : Type :=
  MeasureTheory.Lp ℝ 2
    (MeasureTheory.volume.restrict (buildingFloorDomain : Set (EuclideanSpace ℝ (Fin 2))))

/-- Non-degeneracy of the Sobolev state space $H^1_0(\Omega)$ on the building floor. -/
theorem nontrivial_buildingSobolevSpace : Nontrivial BuildingSobolevSpace := by
  obtain ⟨w, hw⟩ := TauCeti.W1p0.exists_value_ne_zero (mu := MeasureTheory.volume)
    (Omega := buildingFloorDomain) (p := 2) nonempty_buildingFloorSet
  exact ⟨⟨w, 0, fun h ↦
    hw (by rw [h, ZeroMemClass.coe_zero, ← TauCeti.W1p.valueL_apply, map_zero])⟩⟩

/-- Coercivity of the unit Dirichlet Laplacian energy form on $H^1_0(\Omega)$ for $\Omega =
(0, 2) \times (0, 1)$. -/
theorem isCoercive_laplacian_buildingFloor :
    ∃ hcoeff : MeasureTheory.MemLp
        (fun x ↦ TauCeti.PDE.energyIntegrand ((fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) x)
          ((0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x)
          ((0 : EuclideanSpace ℝ (Fin 2) → ℝ) x)) ⊤
        (MeasureTheory.volume.restrict (buildingFloorDomain : Set (EuclideanSpace ℝ (Fin 2)))),
      IsCoercive (TauCeti.PDE.energyFormH1L0 hcoeff) :=
  TauCeti.PDE.exists_isCoercive_laplacian_of_isBounded (Omega := buildingFloorDomain)
    isBounded_buildingFloorSet

/-! ### 2. Structural Subregions, Indicator Stiffness Forms, and Heater Forcing -/

/-- Interior wall strip subregion $\Omega_{\mathrm{walls}} \subset \Omega$. -/
def innerWallRegion : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x ∈ buildingFloorSet ∧ 9 / 10 ≤ x 0 ∧ x 0 ≤ 11 / 10 ∧ x 1 ≤ 4 / 5}

/-- Interior doorway subregion $\Omega_{\mathrm{doors}} \subset \Omega$. -/
def innerDoorRegion : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x ∈ buildingFloorSet ∧ 9 / 10 ≤ x 0 ∧ x 0 ≤ 11 / 10 ∧ 4 / 5 < x 1}

/-- Outer-wall and outer-door boundary strip $\Omega_{\mathrm{outer}} \subset \Omega$. -/
def outerWallRegion : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x ∈ buildingFloorSet ∧ ¬(9 / 10 ≤ x 0 ∧ x 0 ≤ 11 / 10) ∧
    (x 0 ≤ 1 / 20 ∨ 39 / 20 ≤ x 0 ∨ x 1 ≤ 1 / 20 ∨ 19 / 20 ≤ x 1)}

/-- Interior air subregion $\Omega_{\mathrm{air}} \subset \Omega$ with fixed conductivity $0.5$. -/
def airRegion : Set (EuclideanSpace ℝ (Fin 2)) :=
  buildingFloorSet \ (innerWallRegion ∪ innerDoorRegion ∪ outerWallRegion)

/-- Under-window heater subregion $\Omega_{\mathrm{heat}} \subset \Omega$ with capacity $80$. -/
def heaterRegion : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x ∈ buildingFloorSet ∧ 1 / 5 ≤ x 0 ∧ x 0 ≤ 4 / 5 ∧ 1 / 20 ≤ x 1 ∧ x 1 ≤ 3 / 20}

private lemma measurableCoord (i : Fin 2) : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
  (PiLp.continuous_apply 2 _ i).measurable

private lemma measurableSet_innerWallRegion : MeasurableSet innerWallRegion :=
  isOpen_buildingFloorSet.measurableSet.inter <|
    (measurableSet_le measurable_const (measurableCoord 0)).inter <|
      (measurableSet_le (measurableCoord 0) measurable_const).inter
        (measurableSet_le (measurableCoord 1) measurable_const)

private lemma measurableSet_innerDoorRegion : MeasurableSet innerDoorRegion :=
  isOpen_buildingFloorSet.measurableSet.inter <|
    (measurableSet_le measurable_const (measurableCoord 0)).inter <|
      (measurableSet_le (measurableCoord 0) measurable_const).inter
        (measurableSet_lt measurable_const (measurableCoord 1))

private lemma measurableSet_outerWallRegion : MeasurableSet outerWallRegion :=
  isOpen_buildingFloorSet.measurableSet.inter <|
    ((measurableSet_le measurable_const (measurableCoord 0)).inter
      (measurableSet_le (measurableCoord 0) measurable_const)).compl.inter <|
      (measurableSet_le (measurableCoord 0) measurable_const).union <|
        (measurableSet_le measurable_const (measurableCoord 0)).union <|
          (measurableSet_le (measurableCoord 1) measurable_const).union
            (measurableSet_le measurable_const (measurableCoord 1))

private lemma measurableSet_airRegion : MeasurableSet airRegion :=
  isOpen_buildingFloorSet.measurableSet.diff <|
    (measurableSet_innerWallRegion.union measurableSet_innerDoorRegion).union
      measurableSet_outerWallRegion

private lemma measurableSet_heaterRegion : MeasurableSet heaterRegion :=
  isOpen_buildingFloorSet.measurableSet.inter <|
    (measurableSet_le measurable_const (measurableCoord 0)).inter <|
      (measurableSet_le (measurableCoord 0) measurable_const).inter <|
        (measurableSet_le measurable_const (measurableCoord 1)).inter
          (measurableSet_le (measurableCoord 1) measurable_const)

private def indicatorMatrix (S : Set (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
  Set.indicator S (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))

private lemma indicatorMatrix_bound (S : Set (EuclideanSpace ℝ (Fin 2)))
    (x η ξ : EuclideanSpace ℝ (Fin 2)) :
    |dotProduct η ((indicatorMatrix S x).mulVec ξ)| ≤ 1 * ‖η‖ * ‖ξ‖ := by
  have h1 := TauCeti.PDE.uniformlyEllipticOn_const_one_one (n := Fin 2)
    (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
  by_cases hx : x ∈ S
  · rw [indicatorMatrix, Set.indicator_of_mem hx]; exact h1.upper_bound (Set.mem_univ x) η ξ
  · rw [indicatorMatrix, Set.indicator_of_notMem hx]
    simp only [Matrix.zero_mulVec, dotProduct_zero, abs_zero, one_mul]; positivity

section MeasureGeneric
variable (mu : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2))) [mu.IsAddHaarMeasure]

omit [mu.IsAddHaarMeasure] in
private lemma memLp_indicatorMatrix {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : MeasurableSet S) :
    MeasureTheory.MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (indicatorMatrix S x)
      ((0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x)
      ((0 : EuclideanSpace ℝ (Fin 2) → ℝ) x)) ⊤ (mu.restrict buildingFloorDomain) :=
  TauCeti.PDE.memLp_energyIntegrand_of_bounds (mu := mu) (Omega := buildingFloorDomain)
    (a := indicatorMatrix S) (b := 0) (c := 0) (Lam := 1) (beta := 0) (gamma := 0) zero_le_one
    (MeasureTheory.aestronglyMeasurable_const.indicator hS)
    MeasureTheory.aestronglyMeasurable_const MeasureTheory.aestronglyMeasurable_const
    (fun x _ η ξ ↦ indicatorMatrix_bound S x η ξ) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

private def regionEnergyForm (S : Set (EuclideanSpace ℝ (Fin 2))) (hS : MeasurableSet S) :
    TauCeti.W1p0 mu buildingFloorDomain 2 →L[ℝ] TauCeti.W1p0 mu buildingFloorDomain 2 →L[ℝ] ℝ :=
  TauCeti.PDE.energyFormH1L0 (memLp_indicatorMatrix mu hS)

private lemma regionEnergyForm_symm {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : MeasurableSet S)
    (w v : TauCeti.W1p0 mu buildingFloorDomain 2) :
    regionEnergyForm mu S hS w v = regionEnergyForm mu S hS v w := by
  refine TauCeti.PDE.energyFormH1L0_comm (memLp_indicatorMatrix mu hS) (fun u z ↦ ?_) w v
  refine TauCeti.PDE.energyFormH1_comm_of_isSymm_ae (mu := mu) (Omega := buildingFloorDomain)
    (a := indicatorMatrix S) (c := 0) (Filter.Eventually.of_forall fun x ↦ ?_) _ _
  by_cases hx : x ∈ S
  · rw [indicatorMatrix, Set.indicator_of_mem hx]; exact Matrix.isSymm_one
  · rw [indicatorMatrix, Set.indicator_of_notMem hx]; exact Matrix.isSymm_zero

private lemma abs_regionEnergyForm_le {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : MeasurableSet S)
    (w v : TauCeti.W1p0 mu buildingFloorDomain 2) :
    |regionEnergyForm mu S hS w v| ≤ 1 * ‖w‖ * ‖v‖ := by
  have hbd := TauCeti.PDE.norm_energyFormH1_le_of_bounds (mu := mu) (Omega := buildingFloorDomain)
    (a := indicatorMatrix S) (b := 0) (c := 0) (Lam := 1) (beta := 0) (gamma := 0) zero_le_one
    (Filter.Eventually.of_forall (indicatorMatrix_bound S))
    (Filter.Eventually.of_forall fun (_ : EuclideanSpace ℝ (Fin 2)) ↦ by simp)
    (Filter.Eventually.of_forall fun (_ : EuclideanSpace ℝ (Fin 2)) ↦ by simp)
    (w : TauCeti.W1p mu buildingFloorDomain 2) (v : TauCeti.W1p mu buildingFloorDomain 2)
  rw [regionEnergyForm, TauCeti.PDE.energyFormH1L0_apply, ← Real.norm_eq_abs]
  rw [Submodule.norm_coe w, Submodule.norm_coe v] at hbd; linarith

private lemma regionEnergyForm_self_nonneg {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : MeasurableSet S) (v : TauCeti.W1p0 mu buildingFloorDomain 2) :
    0 ≤ regionEnergyForm mu S hS v v := by
  have h1 := TauCeti.PDE.uniformlyEllipticOn_const_one_one (n := Fin 2)
    (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
  rw [regionEnergyForm, TauCeti.PDE.energyFormH1L0_apply,
    TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]
  refine MeasureTheory.integral_nonneg fun x ↦ ?_
  rw [Pi.zero_apply]; dsimp only; by_cases hx : x ∈ S
  · rw [indicatorMatrix, Set.indicator_of_mem hx]
    let gx := TauCeti.W1p.gradient (v : TauCeti.W1p mu buildingFloorDomain 2) x
    have hlow := h1.lower_bound (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 2))) gx
    have hq : (1 : Matrix (Fin 2) (Fin 2) ℝ).toQuadraticForm' gx =
        TauCeti.PDE.matrixBilinearForm 1 gx gx := by
      simp [Matrix.toQuadraticForm'_apply, TauCeti.PDE.matrixBilinearForm_apply]
    nlinarith [sq_nonneg ‖gx‖]
  · simp [indicatorMatrix, Set.indicator_of_notMem hx, TauCeti.PDE.matrixBilinearForm_apply]

end MeasureGeneric

private def twoRegionBaseForm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (aU aA : V →L[ℝ] V →L[ℝ] ℝ) : V →L[ℝ] V →L[ℝ] ℝ := (5 / 1000 : ℝ) • aU + (495 / 1000 : ℝ) • aA

private lemma twoRegionBaseForm_symm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {aU aA : V →L[ℝ] V →L[ℝ] ℝ} (w v : V) (hU : aU w v = aU v w) (hA : aA w v = aA v w) :
    twoRegionBaseForm aU aA w v = twoRegionBaseForm aU aA v w := by
  simp only [twoRegionBaseForm, add_apply, smul_apply, smul_eq_mul, hU, hA]

/-- Stiffness bilinear form $\int_{\Omega_{\mathrm{walls}}} \nabla w \cdot \nabla v \, dx$ on
$H^1_0(\Omega)$ associated with interior walls. -/
def wallStiffnessForm : BuildingSobolevSpace →L[ℝ] BuildingSobolevSpace →L[ℝ] ℝ :=
  regionEnergyForm MeasureTheory.volume innerWallRegion measurableSet_innerWallRegion

/-- Stiffness bilinear form $\int_{\Omega_{\mathrm{doors}}} \nabla w \cdot \nabla v \, dx$ on
$H^1_0(\Omega)$ associated with interior doors. -/
def doorStiffnessForm : BuildingSobolevSpace →L[ℝ] BuildingSobolevSpace →L[ℝ] ℝ :=
  regionEnergyForm MeasureTheory.volume innerDoorRegion measurableSet_innerDoorRegion

/-- Background stiffness bilinear form $5 \times 10^{-3} a_\Delta + 0.495 a_{\mathrm{air}}$ on
$H^1_0(\Omega)$ assigning $5 \times 10^{-3}$ to outer walls/doors and $0.5$ to interior air. -/
def baseStiffnessForm : BuildingSobolevSpace →L[ℝ] BuildingSobolevSpace →L[ℝ] ℝ :=
  twoRegionBaseForm (regionEnergyForm MeasureTheory.volume Set.univ MeasurableSet.univ)
    (regionEnergyForm MeasureTheory.volume airRegion measurableSet_airRegion)

private lemma memLp_heaterIndicator :
    MeasureTheory.MemLp (Set.indicator heaterRegion (fun _ ↦ (80 : ℝ))) 2
      (MeasureTheory.volume.restrict (buildingFloorDomain : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have : MeasureTheory.IsFiniteMeasure
      (MeasureTheory.volume.restrict (buildingFloorDomain : Set (EuclideanSpace ℝ (Fin 2)))) :=
    MeasureTheory.isFiniteMeasure_restrict.mpr isBounded_buildingFloorSet.measure_lt_top.ne
  refine MeasureTheory.MemLp.of_bound
    (MeasureTheory.aestronglyMeasurable_const.indicator measurableSet_heaterRegion) 80
    (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ heaterRegion <;> simp [hx]

/-- Spatial heater forcing functional $v \mapsto \int_{\Omega_{\mathrm{heat}}} 80 \, v(x) \, dx$
in $H^{-1}(\Omega) = (H^1_0(\Omega))'$. -/
def heaterForcing : StrongDual ℝ BuildingSobolevSpace :=
  TauCeti.PDE.dirichletForcing (memLp_heaterIndicator.toLp _)

/-! ### 3. Parameterized Building-Floor Heat Benchmark and Strict Unique Global Optimality -/

/-- Lower parameter bound $L_j = 0.01$ on wall and door conductivities. -/
def heatLowerBound : Fin 2 → ℝ := fun _ ↦ 1 / 100
/-- Upper parameter bound $U_j = 0.1$ on wall and door conductivities. -/
def heatUpperBound : Fin 2 → ℝ := fun _ ↦ 1 / 10
/-- Reference conductivity vector $\hat{\mu} = (0.05, 0.05) \in [0.01, 0.1]^2$. -/
def heatRefPoint : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ 1 / 20)

@[simp] theorem heatRefPoint_apply (i : Fin 2) : heatRefPoint i = 1 / 20 := by rfl

/-- Membership of the reference conductivity $\hat{\mu} = (0.05, 0.05)$ in $[0.01, 0.1]^2$. -/
theorem heatRefPoint_mem_euclideanBox :
    heatRefPoint ∈ Optimization.euclideanBox heatLowerBound heatUpperBound := by
  rw [Optimization.mem_euclideanBox_iff]; intro _; simp [heatLowerBound, heatUpperBound]; norm_num

/-- Heater power ramp-up modulation $b(t) = \min\{2t, 1\}$. -/
def heaterRamp (t : ℝ) : ℝ := min (2 * t) 1
/-- Definitional unfolding of `heaterRamp`. -/
theorem heaterRamp_def (t : ℝ) : heaterRamp t = min (2 * t) 1 := by rfl

/-- Uniform bound $|b(t)| \le 1$ on the heater ramp-up modulation for $t \ge 0$. -/
theorem abs_heaterRamp_le_one {t : ℝ} (ht : 0 ≤ t) : |heaterRamp t| ≤ 1 := by
  rw [heaterRamp_def, abs_le]; exact ⟨le_min (by linarith) (by norm_num), min_le_right _ _⟩

/-- Globally positive conductivity floor $\max(s, 5 \times 10^{-3})$, agreeing with $s$ on
$(5 \times 10^{-3}, \infty) \supset [0.01, 0.1]$. -/
def clampedConductivity (s : ℝ) : ℝ := max s (5 / 1000)
/-- Definitional unfolding of `clampedConductivity`. -/
theorem clampedConductivity_def (s : ℝ) : clampedConductivity s = max s (5 / 1000) := by rfl
/-- Uniform lower bound $5 \times 10^{-3} \le \mathrm{clampedConductivity}(s)$. -/
theorem le_clampedConductivity (s : ℝ) : 5 / 1000 ≤ clampedConductivity s := le_max_right _ _
/-- Identity `clampedConductivity s = s` whenever $5 \times 10^{-3} \le s$. -/
theorem clampedConductivity_eq_self {s : ℝ} (hs : 5 / 1000 ≤ s) : clampedConductivity s = s :=
  max_eq_left hs

/-- Indicator-weighted spatial conductivity $\kappa(x; \mu)$ taking values $5 \times 10^{-3}$ on
outer walls/doors, $0.5$ on interior air, $\mu_0$ on interior walls, and $\mu_1$ on interior doors
for $\mu \in [0.01, 0.1]^2$. -/
def floorConductivity (μ x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  5 / 1000 + Set.indicator airRegion (fun _ ↦ (495 / 1000 : ℝ)) x +
    (clampedConductivity (μ 0) - 5 / 1000) * Set.indicator innerWallRegion (fun _ ↦ (1 : ℝ)) x +
    (clampedConductivity (μ 1) - 5 / 1000) * Set.indicator innerDoorRegion (fun _ ↦ (1 : ℝ)) x

/-- Exact piecewise values of `floorConductivity μ` across outer walls, interior air, interior
walls, and interior doors for $\mu \in [0.01, 0.1]^2$. -/
theorem floorConductivity_on_regions {μ : EuclideanSpace ℝ (Fin 2)}
    (hμ : μ ∈ Optimization.euclideanBox heatLowerBound heatUpperBound) :
    (∀ x ∈ outerWallRegion, floorConductivity μ x = 5 / 1000) ∧
      (∀ x ∈ airRegion, floorConductivity μ x = 1 / 2) ∧
      (∀ x ∈ innerWallRegion, floorConductivity μ x = μ 0) ∧
      (∀ x ∈ innerDoorRegion, floorConductivity μ x = μ 1) := by
  rw [Optimization.mem_euclideanBox_iff] at hμ
  have h0 : 5 / 1000 ≤ μ 0 := by linarith [(hμ 0).1, show heatLowerBound 0 = 1 / 100 from rfl]
  have h1 : 5 / 1000 ≤ μ 1 := by linarith [(hμ 1).1, show heatLowerBound 1 = 1 / 100 from rfl]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · simp [floorConductivity, show x ∉ airRegion from fun h ↦ h.2 (Or.inr hx),
      show x ∉ innerWallRegion from fun h ↦ hx.2.1 ⟨h.2.1, h.2.2.1⟩,
      show x ∉ innerDoorRegion from fun h ↦ hx.2.1 ⟨h.2.1, h.2.2.1⟩]
  · simp only [floorConductivity, Set.indicator_of_mem hx,
      Set.indicator_of_notMem (fun h : x ∈ innerWallRegion ↦ hx.2 (Or.inl (Or.inl h))),
      Set.indicator_of_notMem (fun h : x ∈ innerDoorRegion ↦ hx.2 (Or.inl (Or.inr h)))]; norm_num
  · simp [floorConductivity, hx, clampedConductivity_eq_self h0,
      show x ∉ airRegion from fun h ↦ h.2 (Or.inl (Or.inl hx)),
      show x ∉ innerDoorRegion from fun h ↦ not_lt_of_ge hx.2.2.2 h.2.2.2]
  · simp [floorConductivity, hx, clampedConductivity_eq_self h1,
      show x ∉ airRegion from fun h ↦ h.2 (Or.inl (Or.inr hx)),
      show x ∉ innerWallRegion from fun h ↦ not_le_of_gt hx.2.2.2 h.2.2.2]

/-- Fréchet derivative functional of $\mu \mapsto \|\mu - \hat{\mu}\|_{\mathbb{R}^2}^2$. -/
def heatRegDeriv (μ : EuclideanSpace ℝ (Fin 2)) : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
  (2 : ℝ) • innerSL ℝ (μ - heatRefPoint)

private def mkTwoParamDecomp {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (aBase aW aD : V →L[ℝ] V →L[ℝ] ℝ) (fH : StrongDual ℝ V) : AffineDecomposition V 2 3 1 where
  thetaA q μ := if q = 0 then 1 else if q = 1 then clampedConductivity (μ 0) - 5 / 1000
    else clampedConductivity (μ 1) - 5 / 1000
  bilinComp q := if q = 0 then aBase else if q = 1 then aW else aD
  thetaF _ _ := 1
  linearComp _ := fH

private def twoParamBilinDeriv {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (aW aD : V →L[ℝ] V →L[ℝ] ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ) :=
  (innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).smulRight aW +
    (innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).smulRight aD

private structure TwoParamContext (V L : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup L] [InnerProductSpace ℝ L] where
  ι : V →L[ℝ] L
  aBase : V →L[ℝ] V →L[ℝ] ℝ
  aW : V →L[ℝ] V →L[ℝ] ℝ
  aD : V →L[ℝ] V →L[ℝ] ℝ
  fH : StrongDual ℝ V
  hB : ∀ w v, aBase w v = aBase v w
  hW : ∀ w v, aW w v = aW v w
  hD : ∀ w v, aD w v = aD v w
  hCoerc : ∀ μ v, (1 / 800 : ℝ) * ‖v‖ ^ 2 ≤ (mkTwoParamDecomp aBase aW aD fH).evalBilin μ v v

section AbstractTwoParam
variable {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]

omit [CompleteSpace V] in
private lemma eval_mkTwoParamDecomp_self (aU aA aW aD : V →L[ℝ] V →L[ℝ] ℝ) (fH : StrongDual ℝ V)
    (μ : EuclideanSpace ℝ (Fin 2)) (v : V) :
    (mkTwoParamDecomp (twoRegionBaseForm aU aA) aW aD fH).evalBilin μ v v =
      1 * (5 / 1000 * aU v v + 495 / 1000 * aA v v) +
        (clampedConductivity (μ 0) - 5 / 1000) * aW v v +
        (clampedConductivity (μ 1) - 5 / 1000) * aD v v := by
  rw [AffineDecomposition.evalBilin_apply, Fin.sum_univ_three]
  simp only [mkTwoParamDecomp, twoRegionBaseForm, Fin.isValue, ↓reduceIte,
    show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
    add_apply, smul_apply, smul_eq_mul]

omit [CompleteSpace V] in
private lemma mkTwoParamDecomp_symm {aBase aW aD : V →L[ℝ] V →L[ℝ] ℝ} {fH : StrongDual ℝ V}
    (hB : ∀ w v, aBase w v = aBase v w) (hW : ∀ w v, aW w v = aW v w) (hD : ∀ w v, aD w v = aD v w)
    (μ : EuclideanSpace ℝ (Fin 2)) (w v : V) :
    (mkTwoParamDecomp aBase aW aD fH).evalBilin μ w v =
      (mkTwoParamDecomp aBase aW aD fH).evalBilin μ v w := by
  refine (mkTwoParamDecomp aBase aW aD fH).evalBilin_symm (fun q u z ↦ ?_) μ w v
  rcases q with ⟨_ | _ | _ | q, _⟩; · exact hB u z
  · exact hW u z
  · exact hD u z
  · omega

omit [CompleteSpace V] in
private lemma abs_twoParamBilinDeriv_single_le {aW aD : V →L[ℝ] V →L[ℝ] ℝ}
    (hW : ∀ w v, |aW w v| ≤ 1 * ‖w‖ * ‖v‖) (hD : ∀ w v, |aD w v| ≤ 1 * ‖w‖ * ‖v‖)
    (i : Fin 2) (w v : V) :
    |(twoParamBilinDeriv aW aD (EuclideanSpace.single i 1)) w v| ≤ 1 * ‖w‖ * ‖v‖ := by
  rcases i with ⟨_ | _ | i, hi⟩
  · rw [show (⟨0, hi⟩ : Fin 2) = 0 from rfl]
    have hi1 : ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ),
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
    simpa [twoParamBilinDeriv, hi1] using hW w v
  · rw [show (⟨1, hi⟩ : Fin 2) = 1 from rfl]
    have hi0 : ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ)⟫_ℝ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
    simpa [twoParamBilinDeriv, hi0] using hD w v
  · omega

private def TwoParamContext.mkProb (c : TwoParamContext V L) (K : ℕ) (hK : 0 < K)
    (g : Fin K → L) : ParabolicProblem V L L 2 K :=
  { T := (K : ℝ) / 10, T_pos := div_pos (Nat.cast_pos.mpr hK) (by norm_num), K_pos := hK, ι := c.ι
    paramLow := heatLowerBound, paramUp := heatUpperBound
    paramLow_le := fun _ ↦ by simp [heatLowerBound, heatUpperBound]; norm_num
    a := (mkTwoParamDecomp c.aBase c.aW c.aD c.fH).evalBilin
    a_symm := mkTwoParamDecomp_symm c.hB c.hW c.hD
    alphaLB := fun _ ↦ 1 / 800, alphaLB_pos := fun _ ↦ by norm_num, a_coercive := c.hCoerc
    f := (mkTwoParamDecomp c.aBase c.aW c.aD c.fH).evalLinear, b := heaterRamp
    F := Real.sqrt (10 ^ 4 / 2) • c.ι, gRef := g
    reg := fun μ ↦ ‖μ - heatRefPoint‖ ^ 2, lam := 1 / 2000, lam_nonneg := by norm_num }

private def TwoParamContext.refTarget (c : TwoParamContext V L) (K : ℕ) (hK : 0 < K)
    (k : Fin K) : L :=
  (Real.sqrt (10 ^ 4 / 2) • c.ι) (((c.mkProb K hK 0).primalTrajectory heatRefPoint).step k)

private def TwoParamContext.heatProb (c : TwoParamContext V L) (K : ℕ) (hK : 0 < K) :
    ParabolicProblem V L L 2 K := c.mkProb K hK (c.refTarget K hK)

private lemma TwoParamContext.heatProb_dt (c : TwoParamContext V L) (K : ℕ) (hK : 0 < K) :
    (c.heatProb K hK).dt = 1 / 10 := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [ParabolicProblem.dt_def, timeStep_def]
  dsimp only [TwoParamContext.heatProb, TwoParamContext.mkProb]; field_simp

private lemma TwoParamContext.heatProb_gRef (c : TwoParamContext V L) (K : ℕ) (hK : 0 < K)
    (k : Fin K) : (c.heatProb K hK).gRef k =
      (c.heatProb K hK).F (((c.heatProb K hK).primalTrajectory heatRefPoint).step k) := by
  have h0 := (c.mkProb K hK 0).isPrimalSolution_primalTrajectory heatRefPoint
  have hsol : (c.heatProb K hK).IsPrimalSolution heatRefPoint
      ((c.mkProb K hK 0).primalTrajectory heatRefPoint) := by
    rw [ParabolicProblem.isPrimalSolution_iff, ParabolicProblem.dt_def] at h0 ⊢; exact h0
  change c.refTarget K hK k = _
  rw [TwoParamContext.refTarget,
    ← (c.heatProb K hK).eq_primalTrajectory_of_isPrimalSolution heatRefPoint hsol]; rfl

private lemma TwoParamContext.heatProb_obj (c : TwoParamContext V L) (K : ℕ) (hK : 0 < K)
    (μ : EuclideanSpace ℝ (Fin 2)) :
    (c.heatProb K hK).reducedObjective μ =
      (10 ^ 3 / 2 : ℝ) * ∑ k : Fin K,
        ‖c.ι (((c.heatProb K hK).primalTrajectory μ).step k) -
          c.ι (((c.heatProb K hK).primalTrajectory heatRefPoint).step k)‖ ^ 2 +
        (10⁻¹ ^ 3 / 2 : ℝ) * ∑ i : Fin 2, (μ i - heatRefPoint i) ^ 2 := by
  rw [ParabolicProblem.reducedObjective_def, ParabolicProblem.objectiveVal_def, c.heatProb_dt K hK]
  have hterm : ∀ k : Fin K,
      ‖(c.heatProb K hK).F (((c.heatProb K hK).primalTrajectory μ).step k) -
        (c.heatProb K hK).gRef k‖ ^ 2 =
        (10 ^ 4 / 2 : ℝ) * ‖c.ι (((c.heatProb K hK).primalTrajectory μ).step k) -
          c.ι (((c.heatProb K hK).primalTrajectory heatRefPoint).step k)‖ ^ 2 := fun k ↦ by
    rw [c.heatProb_gRef K hK k]
    change ‖(Real.sqrt (10 ^ 4 / 2) • c.ι) _ - (Real.sqrt (10 ^ 4 / 2) • c.ι) _‖ ^ 2 = _
    rw [smul_apply, smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10 ^ 4 / 2)]
  simp_rw [hterm, ← Finset.mul_sum]
  change (1 / 10 : ℝ) * _ + (1 / 2000 : ℝ) * ‖μ - heatRefPoint‖ ^ 2 = _
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; ring

private lemma TwoParamContext.hasFDerivAt_a (c : TwoParamContext V L) (K : ℕ) (hK : 0 < K)
    {μ : EuclideanSpace ℝ (Fin 2)} (hμ : μ ∈ (c.heatProb K hK).paramDomain) :
    HasFDerivAt (c.heatProb K hK).a (twoParamBilinDeriv c.aW c.aD) μ := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {ν | 5 / 1000 < ν 0 ∧ 5 / 1000 < ν 1}
  have hU : IsOpen U := (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1))
  rw [ParabolicProblem.mem_paramDomain_iff] at hμ
  have h0 : (1 / 100 : ℝ) ≤ μ 0 := (hμ 0).1
  have h1 : (1 / 100 : ℝ) ≤ μ 1 := (hμ 1).1
  let cShift := c.aBase - (5 / 1000 : ℝ) • c.aW - (5 / 1000 : ℝ) • c.aD
  refine ((twoParamBilinDeriv c.aW c.aD).hasFDerivAt.const_add cShift).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds ⟨by linarith, by linarith⟩] with ν hν
  ext w v
  change (mkTwoParamDecomp c.aBase c.aW c.aD c.fH).evalBilin ν w v =
    (cShift + twoParamBilinDeriv c.aW c.aD ν) w v
  rw [AffineDecomposition.evalBilin_apply, Fin.sum_univ_three]
  have hi0 : ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), ν⟫_ℝ = ν 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
  have hi1 : ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ), ν⟫_ℝ = ν 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
  simp only [mkTwoParamDecomp, cShift, Fin.isValue, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
    clampedConductivity_eq_self hν.1.le, clampedConductivity_eq_self hν.2.le, twoParamBilinDeriv,
    add_apply, sub_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_apply,
    smul_eq_mul, hi0, hi1]; ring

private lemma TwoParamContext.hasFDerivAt_f (c : TwoParamContext V L) (K : ℕ) (hK : 0 < K)
    (μ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (c.heatProb K hK).f (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] StrongDual ℝ V) μ := by
  have hf_eq : (c.heatProb K hK).f = fun _ ↦ c.fH := by
    ext ν v; change (mkTwoParamDecomp c.aBase c.aW c.aD c.fH).evalLinear ν v = c.fH v
    rw [AffineDecomposition.evalLinear_apply, Fin.sum_univ_one]; simp [mkTwoParamDecomp]
  rw [hf_eq]; exact hasFDerivAt_const c.fH μ

private lemma TwoParamContext.hasFDerivAt_reg (c : TwoParamContext V L) (K : ℕ) (hK : 0 < K)
    (μ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (c.heatProb K hK).reg (heatRegDeriv μ) μ :=
  (((hasFDerivAt_id μ).sub_const heatRefPoint).norm_sq).congr_fderiv
    (by ext d; simp [heatRegDeriv, two_smul])

private lemma TwoParamContext.isStrictMinOn (c : TwoParamContext V L) (K : ℕ) (hK : 0 < K) :
    heatRefPoint ∈ (c.heatProb K hK).paramDomain ∧
      (c.heatProb K hK).reducedObjective heatRefPoint = 0 ∧
      IsMinOn (c.heatProb K hK).reducedObjective (c.heatProb K hK).paramDomain heatRefPoint ∧
      ∀ μ : EuclideanSpace ℝ (Fin 2), μ ≠ heatRefPoint →
        (c.heatProb K hK).reducedObjective heatRefPoint < (c.heatProb K hK).reducedObjective μ := by
  have hmem : heatRefPoint ∈ (c.heatProb K hK).paramDomain := by
    rw [ParabolicProblem.mem_paramDomain_iff]
    exact (Optimization.mem_euclideanBox_iff.mp heatRefPoint_mem_euclideanBox)
  have hzero : (c.heatProb K hK).reducedObjective heatRefPoint = 0 := by
    rw [c.heatProb_obj K hK]; simp
  have hlt : ∀ μ : EuclideanSpace ℝ (Fin 2), μ ≠ heatRefPoint →
      (c.heatProb K hK).reducedObjective heatRefPoint <
        (c.heatProb K hK).reducedObjective μ := fun μ hne ↦ by
    rw [hzero, ParabolicProblem.reducedObjective_def, ParabolicProblem.objectiveVal_def]
    have htr := mul_nonneg (c.heatProb K hK).dt_pos.le
      (Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦
        sq_nonneg ‖(c.heatProb K hK).F (((c.heatProb K hK).primalTrajectory μ).step k) -
          (c.heatProb K hK).gRef k‖)
    have hn : 0 < ‖μ - heatRefPoint‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    have hrg : 0 < (c.heatProb K hK).lam * (c.heatProb K hK).reg μ := by
      change (0 : ℝ) < (1 / 2000) * ‖μ - heatRefPoint‖ ^ 2; positivity
    linarith
  refine ⟨hmem, hzero, fun μ _ ↦ ?_, hlt⟩
  by_cases hne : μ = heatRefPoint
  · rw [hne]; exact le_rfl
  · exact (hlt μ hne).le

private lemma TwoParamContext.heatProb_b (c : TwoParamContext V L) (K : ℕ) (hK : 0 < K) :
    (c.heatProb K hK).b = heaterRamp := rfl

end AbstractTwoParam

/-- Affine parameter expansion of the building-floor diffusion form ($Q_a = 3$) and heater source
functional ($Q_f = 1$) on $H^1_0(\Omega)$. -/
def heatAffineDecomp : AffineDecomposition BuildingSobolevSpace 2 3 1 :=
  mkTwoParamDecomp baseStiffnessForm wallStiffnessForm doorStiffnessForm heaterForcing

private lemma weighted_slab_bound {rU rA rW rD c0 c1 nsq : ℝ}
    (hA : 0 ≤ rA) (hW : 0 ≤ rW) (hD : 0 ≤ rD) (hc0 : 5 / 1000 ≤ c0) (hc1 : 5 / 1000 ≤ c1)
    (hlap : (1 / 4 : ℝ) * nsq ≤ rU) :
    (1 / 800 : ℝ) * nsq ≤ 1 * (5 / 1000 * rU + 495 / 1000 * rA) +
      (c0 - 5 / 1000) * rW + (c1 - 5 / 1000) * rD := by nlinarith

private lemma regionEnergyForm_univ_self_eq
    (mu : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2))) [mu.IsAddHaarMeasure]
    (v : TauCeti.W1p0 mu buildingFloorDomain 2) :
    regionEnergyForm mu Set.univ MeasurableSet.univ v v =
      TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
        (v : TauCeti.W1p mu buildingFloorDomain 2) (v : TauCeti.W1p mu buildingFloorDomain 2) := by
  have hu : indicatorMatrix Set.univ = fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    funext fun x ↦ Set.indicator_of_mem (Set.mem_univ x) _
  rw [regionEnergyForm, TauCeti.PDE.energyFormH1L0_apply, hu]

private lemma heatAffineDecomp_coercive (μ : EuclideanSpace ℝ (Fin 2)) (v : BuildingSobolevSpace) :
    (1 / 800 : ℝ) * ‖v‖ ^ 2 ≤ heatAffineDecomp.evalBilin μ v v := by
  have hslab := TauCeti.PDE.UniformlyEllipticOn.mul_norm_sq_le_energyFormH1_self_of_subset_slab
    (n := 1) (Omega := buildingFloorDomain) (b := 0) (c := 0)
    (TauCeti.PDE.uniformlyEllipticOn_const_one_one _)
    MeasureTheory.aestronglyMeasurable_const MeasureTheory.aestronglyMeasurable_const
    MeasureTheory.aestronglyMeasurable_const
    (beta := 0) (fun _ _ ↦ by simp) (gamma := 0) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl)
    (i := 1) (s := 0) (t := 1) (fun x hx ↦ ⟨hx.2.2.1.le, hx.2.2.2.le⟩) v.2
  have hc_val : ((1 : ℝ) ^ 2 - 0 ^ 2 * (1 - 0) ^ 2) / (2 * 1 * ((1 - 0) ^ 2 + 1)) = 1 / 4 := by
    norm_num
  rw [hc_val, Submodule.norm_coe v, ← regionEnergyForm_univ_self_eq MeasureTheory.volume v] at hslab
  change (1 / 800 : ℝ) * ‖v‖ ^ 2 ≤ (mkTwoParamDecomp (twoRegionBaseForm _ _) _ _ _).evalBilin μ v v
  rw [eval_mkTwoParamDecomp_self]
  exact weighted_slab_bound (regionEnergyForm_self_nonneg _ _ v)
    (regionEnergyForm_self_nonneg _ _ v) (regionEnergyForm_self_nonneg _ _ v)
    (le_clampedConductivity _) (le_clampedConductivity _) hslab

private def sobolevHeatCtx : TwoParamContext BuildingSobolevSpace BuildingL2Space where
  ι := TauCeti.W1p0.valueL
  aBase := baseStiffnessForm
  aW := wallStiffnessForm
  aD := doorStiffnessForm
  fH := heaterForcing
  hB w v := twoRegionBaseForm_symm w v (regionEnergyForm_symm _ MeasurableSet.univ w v)
    (regionEnergyForm_symm _ measurableSet_airRegion w v)
  hW := regionEnergyForm_symm MeasureTheory.volume measurableSet_innerWallRegion
  hD := regionEnergyForm_symm MeasureTheory.volume measurableSet_innerDoorRegion
  hCoerc := heatAffineDecomp_coercive

private lemma sobolevValueL_obj_eq
    {mu : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2))} [mu.IsAddHaarMeasure]
    (c : TwoParamContext (TauCeti.W1p0 mu buildingFloorDomain 2)
      (MeasureTheory.Lp ℝ 2 (mu.restrict buildingFloorDomain)))
    (hι : c.ι = TauCeti.W1p0.valueL) (K : ℕ) (hK : 0 < K) (μ : EuclideanSpace ℝ (Fin 2)) :
    (c.heatProb K hK).reducedObjective μ =
      (10 ^ 3 / 2 : ℝ) * ∑ k : Fin K,
        ‖TauCeti.W1p0.valueL (((c.heatProb K hK).primalTrajectory μ).step k) -
          TauCeti.W1p0.valueL (((c.heatProb K hK).primalTrajectory heatRefPoint).step k)‖ ^ 2 +
        (10⁻¹ ^ 3 / 2 : ℝ) * ∑ i : Fin 2, (μ i - heatRefPoint i) ^ 2 := by
  simpa only [hι] using c.heatProb_obj K hK μ

/-- Reference output trajectory $g_{\mathrm{ref}} \in L^2(\Omega)^K$ generated by the primal FOM
solution at $\hat{\mu} = (0.05, 0.05)$. -/
def heatRefTarget (K : ℕ) (hK : 0 < K) (k : Fin K) : BuildingL2Space :=
  sobolevHeatCtx.refTarget K hK k

/-- Time-discretized Sobolev $H^1_0(\Omega)$ building-floor heat optimization problem over $K > 0$
uniform steps of step size $\Delta t = 1/10$, with $g_{\mathrm{ref}}$ generated at $\hat{\mu}$. -/
def sobolevHeatProblem (K : ℕ) (hK : 0 < K) :
    ParabolicProblem BuildingSobolevSpace BuildingL2Space BuildingL2Space 2 K :=
  sobolevHeatCtx.heatProb K hK

/-- Constant Fréchet derivative of the parameterized diffusion bilinear form on $[0.01, 0.1]^2$. -/
def heatBilinDeriv :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] (BuildingSobolevSpace →L[ℝ] BuildingSobolevSpace →L[ℝ] ℝ) :=
  twoParamBilinDeriv wallStiffnessForm doorStiffnessForm

/-- Uniform time step $\Delta t = 1/10$ for `sobolevHeatProblem`. -/
theorem sobolevHeatProblem_dt_eq (K : ℕ) (hK : 0 < K) :
    (sobolevHeatProblem K hK).dt = 1 / 10 := sobolevHeatCtx.heatProb_dt K hK

/-- Reference trajectory $g_{\mathrm{ref}}$ coincides with the FOM output at $\hat{\mu} =
(0.05, 0.05)$. -/
theorem sobolevHeatProblem_gRef_eq (K : ℕ) (hK : 0 < K) (k : Fin K) :
    (sobolevHeatProblem K hK).gRef k =
      (sobolevHeatProblem K hK).F
        (((sobolevHeatProblem K hK).primalTrajectory heatRefPoint).step k) :=
  sobolevHeatCtx.heatProb_gRef K hK k

/-- Exact least-squares and Tikhonov expansion of `(sobolevHeatProblem K hK).reducedObjective μ`.
-/
theorem sobolevHeatProblem_reducedObjective_eq (K : ℕ) (hK : 0 < K)
    (μ : EuclideanSpace ℝ (Fin 2)) :
    (sobolevHeatProblem K hK).reducedObjective μ =
      (10 ^ 3 / 2 : ℝ) * ∑ k : Fin K,
        ‖TauCeti.W1p0.valueL (((sobolevHeatProblem K hK).primalTrajectory μ).step k) -
          TauCeti.W1p0.valueL (((sobolevHeatProblem K hK).primalTrajectory heatRefPoint).step k)‖
            ^ 2 + (10⁻¹ ^ 3 / 2 : ℝ) * ∑ i : Fin 2, (μ i - heatRefPoint i) ^ 2 :=
  sobolevValueL_obj_eq sobolevHeatCtx rfl K hK μ

/-- Fréchet differentiability of `(sobolevHeatProblem K hK).a` on the admissible box $[0.01,
0.1]^2$. -/
theorem hasFDerivAt_sobolevHeatProblem_a (K : ℕ) (hK : 0 < K)
    {μ : EuclideanSpace ℝ (Fin 2)} (hμ : μ ∈ (sobolevHeatProblem K hK).paramDomain) :
    HasFDerivAt (sobolevHeatProblem K hK).a heatBilinDeriv μ :=
  sobolevHeatCtx.hasFDerivAt_a K hK hμ

/-- Constant zero Fréchet derivative of `(sobolevHeatProblem K hK).f`. -/
theorem hasFDerivAt_sobolevHeatProblem_f (K : ℕ) (hK : 0 < K) (μ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (sobolevHeatProblem K hK).f
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] StrongDual ℝ BuildingSobolevSpace) μ :=
  sobolevHeatCtx.hasFDerivAt_f K hK μ

/-- Fréchet differentiability of `(sobolevHeatProblem K hK).reg` with derivative `heatRegDeriv`.
-/
theorem hasFDerivAt_sobolevHeatProblem_reg (K : ℕ) (hK : 0 < K) (μ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (sobolevHeatProblem K hK).reg (heatRegDeriv μ) μ :=
  sobolevHeatCtx.hasFDerivAt_reg K hK μ

/-- Strict unique global optimality of $\hat{\mu} = (0.05, 0.05)$ on $[0.01, 0.1]^2$ for
`sobolevHeatProblem`. -/
theorem isStrictMinOn_sobolevHeatProblem_refPoint (K : ℕ) (hK : 0 < K) :
    heatRefPoint ∈ (sobolevHeatProblem K hK).paramDomain ∧
      (sobolevHeatProblem K hK).reducedObjective heatRefPoint = 0 ∧
      IsMinOn (sobolevHeatProblem K hK).reducedObjective
        (sobolevHeatProblem K hK).paramDomain heatRefPoint ∧
      ∀ μ : EuclideanSpace ℝ (Fin 2), μ ≠ heatRefPoint →
        (sobolevHeatProblem K hK).reducedObjective heatRefPoint <
          (sobolevHeatProblem K hK).reducedObjective μ :=
  sobolevHeatCtx.isStrictMinOn K hK

private lemma abs_heatBilinDeriv_single_le (i : Fin 2) (w v : BuildingSobolevSpace) :
    |(heatBilinDeriv (EuclideanSpace.single i 1)) w v| ≤ 1 * ‖w‖ * ‖v‖ :=
  abs_twoParamBilinDeriv_single_le
    (abs_regionEnergyForm_le MeasureTheory.volume measurableSet_innerWallRegion)
    (abs_regionEnergyForm_le MeasureTheory.volume measurableSet_innerDoorRegion) i w v

private lemma hb_le_one_sobolev (K : ℕ) (hK : 0 < K) (k : Fin K) :
    |(sobolevHeatProblem K hK).b (gridTime (sobolevHeatProblem K hK).T K (k.val + 1))| ≤ 1 := by
  dsimp only [sobolevHeatProblem]
  rw [sobolevHeatCtx.heatProb_b K hK, gridTime_def]
  exact abs_heaterRamp_le_one (mul_nonneg (Nat.cast_nonneg _)
    (timeStep_pos (sobolevHeatProblem K hK).T_pos (sobolevHeatProblem K hK).K_pos).le)

/-- Joint verification of the Sobolev $H^1_0(\Omega)$ building-floor heat benchmark: nontriviality
of $H^1_0(\Omega)$, primal and adjoint unique solvability, Fréchet differentiability and adjoint
gradient formula on $[0.01, 0.1]^2$, certified RB objective and ramp-up gradient bounds, certified
ML objective and gradient bounds, and strict unique global optimality at $\hat{\mu}$. -/
theorem sobolevHeatProblem_joint_verification (K : ℕ) (hK : 0 < K) :
    Nontrivial BuildingSobolevSpace ∧
      (∀ μ, ∃! u, (sobolevHeatProblem K hK).IsPrimalSolution μ u) ∧
      (∀ μ u, ∃! p, (sobolevHeatProblem K hK).IsAdjointSolution μ u p) ∧
      (∀ μ ∈ (sobolevHeatProblem K hK).paramDomain,
        DifferentiableAt ℝ (sobolevHeatProblem K hK).primalTrajectory μ ∧
          ∀ dμ, fderiv ℝ (sobolevHeatProblem K hK).reducedObjective μ dμ =
            (sobolevHeatProblem K hK).adjointDirectionalDeriv heatBilinDeriv 0 (heatRegDeriv μ)
              ((sobolevHeatProblem K hK).primalTrajectory μ)
              ((sobolevHeatProblem K hK).adjointTrajectory μ
                ((sobolevHeatProblem K hK).primalTrajectory μ)) dμ) ∧
      (∀ (V_RB : Submodule ℝ BuildingSobolevSpace) [CompleteSpace V_RB]
        (μ : EuclideanSpace ℝ (Fin 2)) (_ : μ ∈ (sobolevHeatProblem K hK).paramDomain)
        (i : Fin 2),
        |(sobolevHeatProblem K hK).reducedObjective μ -
            (sobolevHeatProblem K hK).rbObjective V_RB μ| ≤
          (sobolevHeatProblem K hK).rbObjErrBound V_RB μ ∧
          |fderiv ℝ (sobolevHeatProblem K hK).reducedObjective μ (EuclideanSpace.single i 1) -
              fderiv ℝ ((sobolevHeatProblem K hK).rbObjective V_RB) μ
                (EuclideanSpace.single i 1)| ≤
            dualTimeSpaceNorm (sobolevHeatProblem K hK).dt
                (fun _ : Fin K ↦ (0 : StrongDual ℝ BuildingSobolevSpace)) *
              (sobolevHeatProblem K hK).adjointErrBound
                ((sobolevHeatProblem K hK).rbPrimalTrajectory V_RB μ)
                ((sobolevHeatProblem K hK).rbAdjointTrajectory V_RB μ) μ +
              1 * ((sobolevHeatProblem K hK).primalErrBound
                  ((sobolevHeatProblem K hK).rbPrimalTrajectory V_RB μ) μ *
                (sobolevHeatProblem K hK).adjointErrBound
                  ((sobolevHeatProblem K hK).rbPrimalTrajectory V_RB μ)
                  ((sobolevHeatProblem K hK).rbAdjointTrajectory V_RB μ) μ +
                (sobolevHeatProblem K hK).primalErrBound
                  ((sobolevHeatProblem K hK).rbPrimalTrajectory V_RB μ) μ *
                  timeSpaceNorm (sobolevHeatProblem K hK).dt
                    ((sobolevHeatProblem K hK).rbAdjointTrajectory V_RB μ).step +
                (sobolevHeatProblem K hK).adjointErrBound
                  ((sobolevHeatProblem K hK).rbPrimalTrajectory V_RB μ)
                  ((sobolevHeatProblem K hK).rbAdjointTrajectory V_RB μ) μ *
                  timeSpaceNorm (sobolevHeatProblem K hK).dt
                    ((sobolevHeatProblem K hK).rbPrimalTrajectory V_RB μ).step)) ∧
      (∀ {N : ℕ} (ml : MLSurrogate BuildingSobolevSpace 2 K N)
        (μ : EuclideanSpace ℝ (Fin 2)) (_ : μ ∈ (sobolevHeatProblem K hK).paramDomain)
        (i : Fin 2),
        |(sobolevHeatProblem K hK).reducedObjective μ -
            ml.objectiveVal (sobolevHeatProblem K hK) μ| ≤
          (sobolevHeatProblem K hK).mlObjErrBound ml μ ∧
          |fderiv ℝ (sobolevHeatProblem K hK).reducedObjective μ (EuclideanSpace.single i 1) -
              fderiv ℝ (ml.objectiveVal (sobolevHeatProblem K hK)) μ
                (EuclideanSpace.single i 1)| ≤
            (sobolevHeatProblem K hK).mlGradErrBound heatBilinDeriv 0 ml 1 μ i) ∧
      IsMinOn (sobolevHeatProblem K hK).reducedObjective
        (sobolevHeatProblem K hK).paramDomain heatRefPoint ∧
      (∀ μ ∈ (sobolevHeatProblem K hK).paramDomain, μ ≠ heatRefPoint →
        (sobolevHeatProblem K hK).reducedObjective heatRefPoint <
          (sobolevHeatProblem K hK).reducedObjective μ) := by
  have hopt := isStrictMinOn_sobolevHeatProblem_refPoint K hK
  exact ⟨nontrivial_buildingSobolevSpace,
    (sobolevHeatProblem K hK).existsUnique_isPrimalSolution,
    (sobolevHeatProblem K hK).existsUnique_isAdjointSolution,
    fun μ hμ ↦ ⟨(sobolevHeatProblem K hK).differentiableAt_primalTrajectory
        (hasFDerivAt_sobolevHeatProblem_a K hK hμ) (hasFDerivAt_sobolevHeatProblem_f K hK μ),
      (sobolevHeatProblem K hK).fderiv_reducedObjective_eq_adjoint
        (hasFDerivAt_sobolevHeatProblem_a K hK hμ) (hasFDerivAt_sobolevHeatProblem_f K hK μ)
        (hasFDerivAt_sobolevHeatProblem_reg K hK μ)⟩,
    fun V_RB _ μ hμ i ↦ ⟨(sobolevHeatProblem K hK).abs_rbObjective_sub_le V_RB μ,
      (sobolevHeatProblem K hK).abs_rbPartialDeriv_sub_le_of_abs_b_le_one V_RB
        (hasFDerivAt_sobolevHeatProblem_a K hK hμ) (hasFDerivAt_sobolevHeatProblem_f K hK μ)
        (hasFDerivAt_sobolevHeatProblem_reg K hK μ) (hb_le_one_sobolev K hK) zero_le_one
        (abs_heatBilinDeriv_single_le i)⟩,
    fun ml μ hμ i ↦ ⟨(sobolevHeatProblem K hK).abs_mlObjective_sub_le ml μ,
      (sobolevHeatProblem K hK).abs_mlPartialDeriv_sub_le
        (hasFDerivAt_sobolevHeatProblem_a K hK hμ) (hasFDerivAt_sobolevHeatProblem_f K hK μ)
        (hasFDerivAt_sobolevHeatProblem_reg K hK μ) ml zero_le_one
        (abs_heatBilinDeriv_single_le i)⟩,
    hopt.2.2.1, fun μ _ hne ↦ hopt.2.2.2 μ hne⟩

/-! ### 4. Genuine-Carrier Counterexamples for Formalization Notes -/

private def scalarMulBilin : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
@[simp] private lemma scalarMulBilin_apply (u v : ℝ) : scalarMulBilin u v = u * v := by rfl
private lemma nextStep_fin_one (p : BochnerAdjoint ℝ 1) : p.nextStep 0 = 0 := p.zero_at_end
private def coordProj : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) :=
  innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
private def coordForcing : EuclideanSpace ℝ (Fin 1) →L[ℝ] StrongDual ℝ ℝ :=
  coordProj.smulRight (ContinuousLinearMap.id ℝ ℝ)

private lemma coordProj_apply (μ : EuclideanSpace ℝ (Fin 1)) : coordProj μ = μ 0 := by
  simp [coordProj, EuclideanSpace.inner_single_left]

private lemma norm_scalarMulBilin : ‖scalarMulBilin‖ = 1 := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simp [Real.norm_eq_abs]
  · simp [scalarMulBilin]

private def quadCoeff (shift : ℝ) (μ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  1 + (coordProj μ + shift) ^ 2

private lemma quadCoeff_pos (shift : ℝ) (μ : EuclideanSpace ℝ (Fin 1)) :
    0 < quadCoeff shift μ := by
  unfold quadCoeff; positivity

private lemma contDiff_quadCoeff (shift : ℝ) : ContDiff ℝ 2 (quadCoeff shift) := by
  unfold quadCoeff
  exact contDiff_const.add ((coordProj.contDiff.add contDiff_const).pow 2)

private lemma hasFDerivAt_quadCoeff (shift : ℝ) (μ : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (quadCoeff shift) ((2 * (μ 0 + shift)) • coordProj) μ := by
  have h1 : HasFDerivAt (fun ν ↦ coordProj ν + shift) coordProj μ :=
    coordProj.hasFDerivAt.add_const shift
  have h2 := (h1.pow 2).const_add (1 : ℝ)
  have hfn : (fun ν ↦ 1 + (coordProj ν + shift) ^ 2) = quadCoeff shift := rfl
  rw [hfn] at h2
  refine h2.congr_fderiv (ContinuousLinearMap.ext fun ν ↦ ?_)
  simp only [smul_apply, coordProj_apply, nsmul_eq_mul, smul_eq_mul]
  norm_num

private def quadADeriv (shift : ℝ) (μ : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] (ℝ →L[ℝ] ℝ →L[ℝ] ℝ) :=
  ((2 * (μ 0 + shift)) • coordProj).smulRight scalarMulBilin

private def mkQuadScalarProb (T : ℝ) (hT : 0 < T) (shift : ℝ)
    (fMap : EuclideanSpace ℝ (Fin 1) → StrongDual ℝ ℝ) (bVal gVal : ℝ) :
    ParabolicProblem ℝ ℝ ℝ 1 1 :=
  { T := T, T_pos := hT, K_pos := Nat.one_pos, ι := ContinuousLinearMap.id ℝ ℝ
    paramLow := fun _ ↦ -1, paramUp := fun _ ↦ 2, paramLow_le := fun _ ↦ by norm_num
    a := fun μ ↦ quadCoeff shift μ • scalarMulBilin
    a_symm := fun _ w v ↦ by simp [mul_comm w v]
    alphaLB := quadCoeff shift, alphaLB_pos := quadCoeff_pos shift
    a_coercive := fun μ v ↦ by
      simp only [smul_apply, scalarMulBilin_apply, smul_eq_mul, Real.norm_eq_abs]
      rw [sq_abs, sq]
    f := fMap, b := fun _ ↦ bVal, F := ContinuousLinearMap.id ℝ ℝ, gRef := fun _ ↦ gVal
    reg := fun _ ↦ 0, lam := 0, lam_nonneg := le_rfl }

private lemma mkQuadScalarProb_dt (T : ℝ) (hT : 0 < T) (shift : ℝ)
    (fMap : EuclideanSpace ℝ (Fin 1) → StrongDual ℝ ℝ) (bVal gVal : ℝ) :
    (mkQuadScalarProb T hT shift fMap bVal gVal).dt = T := by
  have hT_eq : (mkQuadScalarProb T hT shift fMap bVal gVal).T = T := rfl
  rw [ParabolicProblem.dt_def, timeStep_def, hT_eq]; simp

private lemma mkQuadScalarProb_mem (T : ℝ) (hT : 0 < T) (shift : ℝ)
    (fMap : EuclideanSpace ℝ (Fin 1) → StrongDual ℝ ℝ) (bVal gVal : ℝ)
    {μ : EuclideanSpace ℝ (Fin 1)} (h : -1 ≤ μ 0 ∧ μ 0 ≤ 2) :
    μ ∈ (mkQuadScalarProb T hT shift fMap bVal gVal).paramDomain := by
  rw [ParabolicProblem.mem_paramDomain_iff]; intro i; rw [Subsingleton.elim i 0]; exact h

private lemma mkQuadScalarProb_contDiff_a (T : ℝ) (hT : 0 < T) (shift : ℝ)
    (fMap : EuclideanSpace ℝ (Fin 1) → StrongDual ℝ ℝ) (bVal gVal : ℝ) :
    ContDiff ℝ 2 (mkQuadScalarProb T hT shift fMap bVal gVal).a :=
  (contDiff_quadCoeff shift).smul contDiff_const

private lemma mkQuadScalarProb_hasFDerivAt_a (T : ℝ) (hT : 0 < T) (shift : ℝ)
    (fMap : EuclideanSpace ℝ (Fin 1) → StrongDual ℝ ℝ) (bVal gVal : ℝ)
    (μ : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (mkQuadScalarProb T hT shift fMap bVal gVal).a (quadADeriv shift μ) μ :=
  (hasFDerivAt_quadCoeff shift μ).smul_const scalarMulBilin

private lemma quadADeriv_single_of_sum_one {shift : ℝ} {μ : EuclideanSpace ℝ (Fin 1)}
    (hsum : μ 0 + shift = 1) :
    quadADeriv shift μ (EuclideanSpace.single 0 1) = (2 : ℝ) • scalarMulBilin := by
  apply ContinuousLinearMap.ext; intro w; apply ContinuousLinearMap.ext; intro v
  simp [quadADeriv, coordProj_apply, hsum]

private lemma quadCoeff_of_sum_one {shift : ℝ} {μ : EuclideanSpace ℝ (Fin 1)}
    (hsum : μ 0 + shift = 1) : quadCoeff shift μ = 2 := by
  rw [quadCoeff, coordProj_apply, hsum]; norm_num

private lemma mkQuadScalarProb_primal (T : ℝ) (hT : 0 < T) (shift : ℝ)
    (fMap : EuclideanSpace ℝ (Fin 1) → StrongDual ℝ ℝ) (bVal gVal : ℝ)
    {μ : EuclideanSpace ℝ (Fin 1)} (hsum : μ 0 + shift = 1) :
    (mkQuadScalarProb T hT shift fMap bVal gVal).primalTrajectory μ =
      BochnerPrimal.ofSteps (fun _ ↦ (bVal * fMap μ 1) / (T⁻¹ + 2)) := by
  symm
  apply (mkQuadScalarProb T hT shift fMap bVal gVal).eq_primalTrajectory_of_isPrimalSolution μ
  rw [ParabolicProblem.isPrimalSolution_iff]; intro k v
  rw [Subsingleton.elim k 0, mkQuadScalarProb_dt, BochnerPrimal.prevStep_zero, sub_zero,
    BochnerPrimal.ofSteps_step]
  have hfv : fMap μ v = v * fMap μ 1 := by simpa [mul_comm] using (fMap μ).map_smul v 1
  simp only [mkQuadScalarProb, ContinuousLinearMap.id_apply, smul_apply,
    scalarMulBilin_apply, smul_eq_mul, quadCoeff_of_sum_one hsum, RCLike.inner_apply, conj_trivial,
    hfv]
  have hden : T⁻¹ + 2 ≠ 0 := by positivity
  field_simp

private lemma mkQuadScalarProb_adjoint (T : ℝ) (hT : 0 < T) (shift : ℝ)
    (fMap : EuclideanSpace ℝ (Fin 1) → StrongDual ℝ ℝ) (bVal gVal : ℝ)
    {μ : EuclideanSpace ℝ (Fin 1)} (hsum : μ 0 + shift = 1) (u : BochnerPrimal ℝ 1) :
    (mkQuadScalarProb T hT shift fMap bVal gVal).adjointTrajectory μ u =
      BochnerAdjoint.ofSteps (fun _ ↦ (2 * u.step 0 - 2 * gVal) / (T⁻¹ + 2)) := by
  symm
  apply (mkQuadScalarProb T hT shift fMap bVal gVal).eq_adjointTrajectory_of_isAdjointSolution μ
  rw [ParabolicProblem.isAdjointSolution_iff]; intro k v
  rw [Subsingleton.elim k 0, mkQuadScalarProb_dt, nextStep_fin_one, sub_zero,
    BochnerAdjoint.ofSteps_step]
  simp only [mkQuadScalarProb, ParabolicProblem.outputBilin_apply,
    ParabolicProblem.outputLinear_apply, ContinuousLinearMap.id_apply,
    smul_apply, scalarMulBilin_apply, smul_eq_mul, quadCoeff_of_sum_one hsum,
    RCLike.inner_apply, conj_trivial]
  have hden : T⁻¹ + 2 ≠ 0 := by positivity
  field_simp; ring

private lemma mkQuadScalarProb_primal_zero (T : ℝ) (hT : 0 < T) (bVal gVal : ℝ) :
    (mkQuadScalarProb T hT 1 coordForcing bVal gVal).primalTrajectory 0 = 0 := by
  rw [mkQuadScalarProb_primal T hT 1 coordForcing bVal gVal (by simp)]
  apply BochnerPrimal.ext_step; intro _
  rw [BochnerPrimal.ofSteps_step, BochnerPrimal.zero_step]; simp

private lemma mkQuadScalarProb_primalErr_zero (T : ℝ) (hT : 0 < T) (bVal gVal : ℝ) :
    (mkQuadScalarProb T hT 1 coordForcing bVal gVal).primalErrBound 0 0 = 0 := by
  let prob := mkQuadScalarProb T hT 1 coordForcing bVal gVal
  have hu0 : prob.primalTrajectory 0 = 0 := mkQuadScalarProb_primal_zero T hT bVal gVal
  have hres0 : prob.primalResidual 0 0 = 0 := funext fun k ↦ by
    rw [← hu0]
    exact prob.primalResidual_eq_zero_of_isPrimalSolution (prob.isPrimalSolution_primalTrajectory 0)
      k
  rw [ParabolicProblem.primalErrBound_def, hres0, dualTimeSpaceNorm_zero, mul_zero]

private lemma mkQuadScalarProb_gRef_ten (shift : ℝ)
    (fMap : EuclideanSpace ℝ (Fin 1) → StrongDual ℝ ℝ) :
    let prob := mkQuadScalarProb 10 (by norm_num) shift fMap 1 (-10)
    timeSpaceNorm prob.dt prob.gRef = 10 * Real.sqrt 10 := by
  intro prob; rw [timeSpaceNorm_def, timeSpaceNormSq_def, mkQuadScalarProb_dt, Fin.sum_univ_one]
  change Real.sqrt (10 * ‖(-10 : ℝ)‖ ^ 2) = 10 * Real.sqrt 10
  rw [show (10 : ℝ) * ‖(-10 : ℝ)‖ ^ 2 = 10 ^ 2 * 10 by simp; ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

private lemma dualTimeSpaceNorm_id_eq (T : ℝ) (R : Fin 1 → StrongDual ℝ ℝ)
    (hR : R 0 = ContinuousLinearMap.id ℝ ℝ) : dualTimeSpaceNorm T R = Real.sqrt T := by
  rw [dualTimeSpaceNorm_def, timeSpaceNorm_def, timeSpaceNormSq_def, Fin.sum_univ_one, hR,
    ContinuousLinearMap.norm_id, one_pow, mul_one]

/-- Counterexample on a `ParabolicProblem` matching the benchmark parameter box $[0.01, 0.1]$,
step size $\Delta t = 1/10$, ramp $b(t) = \min\{2t, 1\}$, constant forcing $80$, affine
parameterized diffusion $a(u, v; \mu) = 1000 \mu_0 u v$ on $\mathcal{P}$, output scaling
$\|F\|^2 = 10^4 / 2$, reference state $g_{\mathrm{ref}} = F(u_h(\hat{\mu}))$ at $\hat{\mu} = 0.05$,
and quadratic regularization $\mathcal{R}(\mu) = \|\mu - \hat{\mu}\|^2$ with
$\lambda = 0.5 \times 10^{-3}$: `prob.reducedObjective` is NOT convex on $[0.01, 0.1]$, even though
$\hat{\mu} = 0.05$ remains the strict unique global minimizer. -/
theorem exists_nonconvex_reducedObjective_parameterizedDiffusion :
    ∃ prob : ParabolicProblem ℝ ℝ ℝ 1 1,
      let μHat : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1 / 20)
      prob.paramLow 0 = 1 / 100 ∧ prob.paramUp 0 = 1 / 10 ∧
        prob.paramLow 0 < prob.paramUp 0 ∧ μHat ∈ prob.paramDomain ∧
        prob.dt = 1 / 10 ∧ prob.lam = 1 / 2000 ∧
        prob.reg = (fun μ ↦ ‖μ - μHat‖ ^ 2) ∧
        prob.f = (fun _ ↦ (80 : ℝ) • ContinuousLinearMap.id ℝ ℝ) ∧
        (∀ μ ∈ prob.paramDomain, prob.a μ = (1000 * μ 0) • ContinuousLinearMap.mul ℝ ℝ) ∧
        (∀ μ ∈ prob.paramDomain, ContDiffAt ℝ 2 prob.a μ) ∧
        ContDiff ℝ 2 prob.f ∧ ContDiff ℝ 2 prob.reg ∧
        prob.gRef 0 = prob.F ((prob.primalTrajectory μHat).step 0) ∧
        (∀ μ ∈ prob.paramDomain, μ ≠ μHat →
          prob.reducedObjective μHat < prob.reducedObjective μ) ∧
        ¬ ConvexOn ℝ prob.paramDomain prob.reducedObjective := by
  let μHat : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1 / 20)
  let prob : ParabolicProblem ℝ ℝ ℝ 1 1 :=
    { T := 1 / 10, T_pos := by norm_num, K_pos := Nat.one_pos, ι := ContinuousLinearMap.id ℝ ℝ
      paramLow := fun _ ↦ 1 / 100, paramUp := fun _ ↦ 1 / 10, paramLow_le := fun _ ↦ by norm_num
      a := fun μ ↦ (1000 * clampedConductivity (μ 0)) • scalarMulBilin
      a_symm := fun _ w v ↦ by simp [mul_comm w v]
      alphaLB := fun _ ↦ 5, alphaLB_pos := fun _ ↦ by norm_num
      a_coercive := fun μ v ↦ by
        have hc := le_clampedConductivity (μ 0)
        simp only [smul_apply, scalarMulBilin_apply, smul_eq_mul, Real.norm_eq_abs]
        nlinarith [show |v| ^ 2 = v * v by rw [sq_abs, sq]]
      f := fun _ ↦ (80 : ℝ) • ContinuousLinearMap.id ℝ ℝ, b := heaterRamp
      F := Real.sqrt (10 ^ 4 / 2) • ContinuousLinearMap.id ℝ ℝ
      gRef := fun _ ↦ (Real.sqrt (10 ^ 4 / 2) • ContinuousLinearMap.id ℝ ℝ) (4 / 15)
      reg := fun μ ↦ ‖μ - μHat‖ ^ 2, lam := 1 / 2000, lam_nonneg := by norm_num }
  have hdt : prob.dt = 1 / 10 := by
    rw [ParabolicProblem.dt_def, timeStep_def]; dsimp only [prob]; norm_num
  have hμHat_mem : μHat ∈ prob.paramDomain := by
    rw [ParabolicProblem.mem_paramDomain_iff]; intro i; rw [Subsingleton.elim i 0]
    dsimp [prob, μHat]; norm_num
  have ha_eq : ∀ μ ∈ prob.paramDomain, prob.a μ = (1000 * μ 0) • ContinuousLinearMap.mul ℝ ℝ := by
    intro μ hμ
    have hμ0 : 5 / 1000 ≤ μ 0 := by
      have hlo := (prob.mem_paramDomain_iff.mp hμ 0).1
      dsimp [prob] at hlo; linarith
    dsimp [prob]; rw [clampedConductivity_eq_self hμ0]; rfl
  have ha_c2 : ∀ μ ∈ prob.paramDomain, ContDiffAt ℝ 2 prob.a μ := by
    intro μ hμ
    have hμ0 : 5 / 1000 < μ 0 := by
      have hlo := (prob.mem_paramDomain_iff.mp hμ 0).1
      dsimp [prob] at hlo; linarith
    have hopen : IsOpen {ν : EuclideanSpace ℝ (Fin 1) | 5 / 1000 < ν 0} :=
      isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)
    have hev : prob.a =ᶠ[nhds μ] fun ν ↦ ((1000 : ℝ) * coordProj ν) • scalarMulBilin := by
      filter_upwards [hopen.mem_nhds hμ0] with ν hν
      dsimp [prob]; rw [clampedConductivity_eq_self (le_of_lt hν), coordProj_apply]
    have hlin : ContDiff ℝ 2 (fun ν : EuclideanSpace ℝ (Fin 1) ↦
        ((1000 : ℝ) * coordProj ν) • scalarMulBilin) :=
      (contDiff_const.mul coordProj.contDiff).smul contDiff_const
    exact hlin.contDiffAt.congr_of_eventuallyEq hev
  have hf_c2 : ContDiff ℝ 2 prob.f := contDiff_const
  have hreg_c2 : ContDiff ℝ 2 prob.reg := by
    change ContDiff ℝ 2 (fun μ : EuclideanSpace ℝ (Fin 1) ↦ ‖μ - μHat‖ ^ 2)
    have hsq : (fun μ : EuclideanSpace ℝ (Fin 1) ↦ ‖μ - μHat‖ ^ 2) =
        fun μ ↦ ⟪μ - μHat, μ - μHat⟫_ℝ := funext fun μ ↦ (real_inner_self_eq_norm_sq _).symm
    rw [hsq]
    exact (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)
  have hsol : ∀ (μ : EuclideanSpace ℝ (Fin 1)), 5 / 1000 ≤ μ 0 →
      (prob.primalTrajectory μ).step 0 = 16 / (10 + 1000 * μ 0) := fun μ hμ0 ↦ by
    have hu : prob.IsPrimalSolution μ (BochnerPrimal.ofSteps fun _ ↦ 16 / (10 + 1000 * μ 0)) := by
      rw [ParabolicProblem.isPrimalSolution_iff]; intro k v; rw [Subsingleton.elim k 0]
      have hb : prob.b (gridTime prob.T 1 ((0 : Fin 1).val + 1)) = 1 / 5 := by
        dsimp only [prob]; rw [gridTime_def, timeStep_def, heaterRamp_def]; norm_num
      rw [hdt, hb, BochnerPrimal.prevStep_zero, sub_zero, BochnerPrimal.ofSteps_step]
      simp only [prob, ContinuousLinearMap.id_apply, smul_apply, scalarMulBilin_apply, smul_eq_mul,
        clampedConductivity_eq_self hμ0, RCLike.inner_apply, conj_trivial]
      have hden : (10 : ℝ) + 1000 * μ 0 ≠ 0 := by linarith
      field_simp; ring
    rw [← prob.eq_primalTrajectory_of_isPrimalSolution μ hu, BochnerPrimal.ofSteps_step]
  have hHat : (prob.primalTrajectory μHat).step 0 = 4 / 15 := by
    rw [hsol μHat (by change (5 / 1000 : ℝ) ≤ 1 / 20; norm_num)]
    change (16 : ℝ) / (10 + 1000 * (1 / 20)) = 4 / 15; norm_num
  have hgRef : prob.gRef 0 = prob.F ((prob.primalTrajectory μHat).step 0) := by rw [hHat]
  have hJ : ∀ (μ : EuclideanSpace ℝ (Fin 1)), 5 / 1000 ≤ μ 0 → prob.reducedObjective μ =
      500 * (16 / (10 + 1000 * μ 0) - 4 / 15) ^ 2 + (1 / 2000) * (μ 0 - 1 / 20) ^ 2 :=
    fun μ hμ0 ↦ by
      rw [ParabolicProblem.reducedObjective_def, ParabolicProblem.objectiveVal_def, hdt,
        Fin.sum_univ_one, hgRef, hsol μ hμ0, hHat]; dsimp only [prob]
      rw [smul_apply, smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10 ^ 4 / 2), ContinuousLinearMap.id_apply,
        ContinuousLinearMap.id_apply, Real.norm_eq_abs, sq_abs, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_one]
      simp only [μHat, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; ring
  have hstrict : ∀ μ ∈ prob.paramDomain, μ ≠ μHat →
      prob.reducedObjective μHat < prob.reducedObjective μ := fun μ _ hne ↦ by
    have h0 : prob.reducedObjective μHat = 0 := by
      rw [hJ μHat (by change (5 / 1000 : ℝ) ≤ 1 / 20; norm_num)]
      change 500 * (16 / (10 + 1000 * (1 / 20 : ℝ)) - 4 / 15) ^ 2 + _ = 0; simp [μHat]; norm_num
    rw [h0, ParabolicProblem.reducedObjective_def, ParabolicProblem.objectiveVal_def]
    have htr := mul_nonneg prob.dt_pos.le (Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦
      sq_nonneg ‖prob.F ((prob.primalTrajectory μ).step k) - prob.gRef k‖)
    have hn : 0 < ‖μ - μHat‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    have hrg : 0 < prob.lam * prob.reg μ := by dsimp only [prob]; positivity
    linarith
  refine ⟨prob, rfl, rfl, by dsimp [prob]; norm_num, hμHat_mem, hdt, rfl, rfl, rfl, ha_eq, ha_c2,
    hf_c2, hreg_c2, hgRef, hstrict, fun hconv ↦ ?_⟩
  let μ₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 8 / 100)
  let μ₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1 / 10)
  let μm : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • μ₁ + (1 / 2 : ℝ) • μ₂
  have hμ₁ : μ₁ ∈ prob.paramDomain := by
    rw [ParabolicProblem.mem_paramDomain_iff]; intro _; dsimp [prob, μ₁]; norm_num
  have hμ₂ : μ₂ ∈ prob.paramDomain := by
    rw [ParabolicProblem.mem_paramDomain_iff]; intro _; dsimp [prob, μ₂]; norm_num
  have hineq := hconv.2 hμ₁ hμ₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hμm0 : μm 0 = 9 / 100 := by
    change (1 / 2 : ℝ) * (8 / 100) + (1 / 2 : ℝ) * (1 / 10) = 9 / 100; norm_num
  change prob.reducedObjective μm ≤
    (1 / 2 : ℝ) * prob.reducedObjective μ₁ + (1 / 2 : ℝ) * prob.reducedObjective μ₂ at hineq
  rw [hJ μ₁ (by change (5 / 1000 : ℝ) ≤ 8 / 100; norm_num),
    hJ μ₂ (by change (5 / 1000 : ℝ) ≤ 1 / 10; norm_num),
    hJ μm (by rw [hμm0]; norm_num), hμm0] at hineq
  simp only [μ₁, μ₂] at hineq; norm_num at hineq

/-- Unweighted discrete Lagrangian omitting the $\Delta t$ factor on the PDE constraint sum. -/
def unweightedDiscreteLagrangian {V L D : Type*} {P K : ℕ}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    (prob : ParabolicProblem V L D P K) (u : BochnerPrimal V K)
    (μ : EuclideanSpace ℝ (Fin P)) (p : BochnerAdjoint V K) : ℝ :=
  prob.objectiveVal u μ + ∑ k : Fin K,
    (prob.b (gridTime prob.T K (k.val + 1)) * prob.f μ (p.step k) - prob.a μ (u.step k) (p.step k) -
      prob.dt⁻¹ * ⟪prob.ι (u.step k - u.prevStep k), prob.ι (p.step k)⟫_ℝ)

/-- Counterexample for omitting the $\Delta t$ weight on the discrete Lagrangian PDE constraint sum:
at $\Delta t = 1/10 \neq 1$ with smooth $C^2$ parameter-dependent $a(u, v; \mu) = (1 + \mu_0^2) uv$
and $f(v; \mu) = \mu_0 v$ on $[-1, 2]$, the parameter partial derivative of
`unweightedDiscreteLagrangian` differs strictly from $d_{\mu_0} \mathcal{J}(\mu)$, whereas
`prob.discreteLagrangian` matches. -/
theorem lagrangian_missing_dt_ne_gradient :
    ∃ (prob : ParabolicProblem ℝ ℝ ℝ 1 1) (μ : EuclideanSpace ℝ (Fin 1)),
      prob.paramLow 0 < prob.paramUp 0 ∧ μ ∈ prob.paramDomain ∧ prob.dt = 1 / 10 ∧
        ContDiff ℝ 2 prob.a ∧ ContDiff ℝ 2 prob.f ∧ ContDiff ℝ 2 prob.reg ∧
        let u := prob.primalTrajectory μ; let p := prob.adjointTrajectory μ u
        let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
        fderiv ℝ (fun ν ↦ prob.discreteLagrangian u ν p) μ e₀ =
          fderiv ℝ prob.reducedObjective μ e₀ ∧
        fderiv ℝ (fun ν ↦ unweightedDiscreteLagrangian prob u ν p) μ e₀ ≠
          fderiv ℝ prob.reducedObjective μ e₀ := by
  let prob := mkQuadScalarProb (1 / 10) (by norm_num) 0 coordForcing 1 0
  let μ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hsum : μ 0 + (0 : ℝ) = 1 := by simp [μ]
  have hμ : μ ∈ prob.paramDomain := mkQuadScalarProb_mem _ _ _ _ _ _ (by simp [μ])
  have hdt : prob.dt = 1 / 10 := mkQuadScalarProb_dt _ _ _ _ _ _
  have ha := mkQuadScalarProb_hasFDerivAt_a (1 / 10) (by norm_num) 0 coordForcing 1 0 μ
  have hf : HasFDerivAt prob.f coordForcing μ := coordForcing.hasFDerivAt
  have hreg : HasFDerivAt prob.reg (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1))) μ :=
    hasFDerivAt_const (0 : ℝ) μ
  have hu : (prob.primalTrajectory μ).step 0 = 1 / 12 := by
    rw [mkQuadScalarProb_primal _ _ _ _ _ _ hsum, BochnerPrimal.ofSteps_step]
    simp [coordForcing, coordProj_apply, μ]; norm_num
  have hp : (prob.adjointTrajectory μ (prob.primalTrajectory μ)).step 0 = 1 / 72 := by
    rw [mkQuadScalarProb_adjoint _ _ _ _ _ _ hsum, BochnerAdjoint.ofSteps_step, hu]; norm_num
  have ha_eq_2 : quadADeriv 0 μ μ = (2 : ℝ) • scalarMulBilin := quadADeriv_single_of_sum_one hsum
  have hgrad : fderiv ℝ prob.reducedObjective μ μ = 1 / 864 := by
    rw [prob.fderiv_reducedObjective_eq_adjoint ha hf hreg μ,
      ParabolicProblem.adjointDirectionalDeriv_def, hdt, Fin.sum_univ_one, hu, hp, ha_eq_2]
    have hfe : coordForcing μ (1 / 72) = 1 / 72 := by simp [coordForcing, coordProj_apply, μ]
    simp only [prob, mkQuadScalarProb, smul_apply, scalarMulBilin_apply, smul_eq_mul, zero_apply,
      hfe]; norm_num
  let u₀ : ℝ := (prob.primalTrajectory μ).step 0
  let p₀ : ℝ := (prob.adjointTrajectory μ (prob.primalTrajectory μ)).step 0
  have hLag_bad : fderiv ℝ (fun ν ↦ unweightedDiscreteLagrangian prob (prob.primalTrajectory μ) ν
      (prob.adjointTrajectory μ (prob.primalTrajectory μ))) μ μ = 5 / 432 := by
    have hfn : (fun ν ↦ unweightedDiscreteLagrangian prob (prob.primalTrajectory μ) ν
        (prob.adjointTrajectory μ (prob.primalTrajectory μ))) =
        fun ν ↦ (1 : ℝ) * prob.f ν p₀ - prob.a ν u₀ p₀ +
          (prob.objectiveVal (prob.primalTrajectory μ) μ - prob.dt⁻¹ *
            ⟪prob.ι (u₀ - (prob.primalTrajectory μ).prevStep 0), prob.ι p₀⟫_ℝ) := by
      ext ν; simp only [unweightedDiscreteLagrangian, ParabolicProblem.objectiveVal_def,
        Fin.sum_univ_one, prob, mkQuadScalarProb, u₀, p₀]; ring
    have hf_ev : HasFDerivAt (fun ν ↦ (1 : ℝ) * prob.f ν p₀)
        ((1 : ℝ) • ((ContinuousLinearMap.apply ℝ ℝ p₀).comp coordForcing)) μ :=
      ((ContinuousLinearMap.apply ℝ ℝ p₀).hasFDerivAt.comp μ hf).const_mul (1 : ℝ)
    have ha_ev : HasFDerivAt (fun ν ↦ prob.a ν u₀ p₀)
        (((ContinuousLinearMap.apply ℝ ℝ p₀).comp
          (ContinuousLinearMap.apply ℝ (ℝ →L[ℝ] ℝ) u₀)).comp (quadADeriv 0 μ)) μ :=
      (ContinuousLinearMap.apply ℝ ℝ p₀).hasFDerivAt.comp μ
        ((ContinuousLinearMap.apply ℝ (ℝ →L[ℝ] ℝ) u₀).hasFDerivAt.comp μ ha)
    have htot : HasFDerivAt
        (fun ν ↦ (1 : ℝ) * prob.f ν p₀ - prob.a ν u₀ p₀ +
          (prob.objectiveVal (prob.primalTrajectory μ) μ - prob.dt⁻¹ *
            ⟪prob.ι (u₀ - (prob.primalTrajectory μ).prevStep 0), prob.ι p₀⟫_ℝ))
        ((1 : ℝ) • ((ContinuousLinearMap.apply ℝ ℝ p₀).comp coordForcing) -
          ((ContinuousLinearMap.apply ℝ ℝ p₀).comp
            (ContinuousLinearMap.apply ℝ (ℝ →L[ℝ] ℝ) u₀)).comp (quadADeriv 0 μ)) μ :=
      (hf_ev.sub ha_ev).add_const _
    rw [hfn, htot.fderiv]
    simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, smul_eq_mul, one_mul, ha_eq_2, scalarMulBilin_apply]
    have hfe : coordForcing μ p₀ = p₀ := by simp [coordForcing, coordProj_apply, μ]
    rw [hfe, show u₀ = 1 / 12 from hu, show p₀ = 1 / 72 from hp]; norm_num
  refine ⟨prob, μ, by dsimp [prob, mkQuadScalarProb]; norm_num, hμ, hdt,
    mkQuadScalarProb_contDiff_a _ _ _ _ _ _, coordForcing.contDiff, contDiff_const, ?_,
    by rw [hLag_bad, hgrad]; norm_num⟩
  rw [prob.fderiv_discreteLagrangian_param_eq_adjoint ha hf hreg,
    prob.fderiv_reducedObjective_eq_adjoint ha hf hreg]

/-- Counterexample for omitting $b(t^k)$ in the reduced-basis partial-derivative error estimator
when $|b(t^k)| > 1$: with $b(t) = 10 > 1$, smooth $C^2$ bilinear form
$a(u, v; \mu) = (1 + (\mu_0 + 1)^2) uv$ (strictly positive $\gamma_{a_{\mu_0}}(0) = 2 > 0$), and
$V_{\mathrm{RB}} = \bot$, the unmodulated estimator strictly underestimates
$|d_{\mu_0} \mathcal{J}_h(\mu) - d_{\mu_0} \mathcal{J}_{\mathrm{RB}}(\mu)|$, whereas
`prob.rbGradErrBound` bounds it validly. -/
theorem rbGradErrBound_unmodulated_fails_when_b_gt_one :
    ∃ (prob : ParabolicProblem ℝ ℝ ℝ 1 1)
      (aDeriv : EuclideanSpace ℝ (Fin 1) →L[ℝ] (ℝ →L[ℝ] ℝ →L[ℝ] ℝ))
      (fDeriv : EuclideanSpace ℝ (Fin 1) →L[ℝ] StrongDual ℝ ℝ)
      (regDeriv : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)))
      (μ : EuclideanSpace ℝ (Fin 1)) (gammaA : ℝ),
      let V_RB : Submodule ℝ ℝ := ⊥; let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
      prob.paramLow 0 < prob.paramUp 0 ∧ μ ∈ prob.paramDomain ∧
        ContDiff ℝ 2 prob.a ∧ ContDiff ℝ 2 prob.f ∧ ContDiff ℝ 2 prob.reg ∧
        HasFDerivAt prob.a aDeriv μ ∧ HasFDerivAt prob.f fDeriv μ ∧
        HasFDerivAt prob.reg regDeriv μ ∧ 0 < gammaA ∧ 0 < ‖aDeriv e₀‖ ∧
        (∀ w v : ℝ, |(aDeriv e₀) w v| ≤ gammaA * ‖w‖ * ‖v‖) ∧
        (let uRB := prob.rbPrimalTrajectory V_RB μ; let pRB := prob.rbAdjointTrajectory V_RB μ
         let dPr := prob.primalErrBound uRB μ; let dAd := prob.adjointErrBound uRB pRB μ
         dualTimeSpaceNorm prob.dt (fun _ : Fin 1 ↦ fDeriv e₀) * dAd +
           gammaA * (dPr * dAd + dPr * timeSpaceNorm prob.dt pRB.step +
             dAd * timeSpaceNorm prob.dt uRB.step) <
           |fderiv ℝ prob.reducedObjective μ e₀ - fderiv ℝ (prob.rbObjective V_RB) μ e₀|) ∧
        |fderiv ℝ prob.reducedObjective μ e₀ - fderiv ℝ (prob.rbObjective V_RB) μ e₀| ≤
          prob.rbGradErrBound V_RB (fDeriv e₀) gammaA μ := by
  let prob := mkQuadScalarProb 1 zero_lt_one 1 coordForcing 10 (-1)
  let μ : EuclideanSpace ℝ (Fin 1) := 0
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let V_RB : Submodule ℝ ℝ := ⊥
  have hsum : μ 0 + (1 : ℝ) = 1 := by simp [μ]
  have hμ : μ ∈ prob.paramDomain := mkQuadScalarProb_mem _ _ _ _ _ _ (by simp [μ])
  have hdt : prob.dt = 1 := mkQuadScalarProb_dt _ _ _ _ _ _
  have ha := mkQuadScalarProb_hasFDerivAt_a 1 zero_lt_one 1 coordForcing 10 (-1) μ
  have hf : HasFDerivAt prob.f coordForcing μ := coordForcing.hasFDerivAt
  have hreg : HasFDerivAt prob.reg (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1))) μ :=
    hasFDerivAt_const (0 : ℝ) μ
  have ha_e0 : quadADeriv 1 μ e₀ = (2 : ℝ) • scalarMulBilin := quadADeriv_single_of_sum_one hsum
  have ha_norm_pos : 0 < ‖quadADeriv 1 μ e₀‖ := by
    rw [ha_e0, norm_smul, Real.norm_eq_abs, norm_scalarMulBilin]; norm_num
  have ha_bd : ∀ w v : ℝ, |(quadADeriv 1 μ e₀) w v| ≤ 2 * ‖w‖ * ‖v‖ := fun w v ↦ by
    rw [ha_e0]; simp only [smul_apply, scalarMulBilin_apply, smul_eq_mul,
      Real.norm_eq_abs, abs_mul]
    rw [show |(2 : ℝ)| = 2 by norm_num]; linarith
  have huH : prob.primalTrajectory μ = 0 := mkQuadScalarProb_primal_zero 1 zero_lt_one 10 (-1)
  have hpH : (prob.adjointTrajectory μ (prob.primalTrajectory μ)).step 0 = 2 / 3 := by
    rw [mkQuadScalarProb_adjoint _ _ _ _ _ _ hsum, BochnerAdjoint.ofSteps_step, huH,
      BochnerPrimal.zero_step]; norm_num
  have huRB : prob.rbPrimalTrajectory V_RB μ = 0 := BochnerPrimal.ext_step fun _ ↦ by
    rw [ParabolicProblem.rbPrimalTrajectory_def, liftPrimal_step, BochnerPrimal.zero_step]
    exact (Submodule.mem_bot ℝ).mp (Submodule.coe_mem _)
  have hpRB : prob.rbAdjointTrajectory V_RB μ = 0 := BochnerAdjoint.ext_step fun _ ↦ by
    rw [ParabolicProblem.rbAdjointTrajectory_def, liftAdjoint_step, BochnerAdjoint.zero_step]
    exact (Submodule.mem_bot ℝ).mp (Submodule.coe_mem _)
  have herr : |fderiv ℝ prob.reducedObjective μ e₀ - fderiv ℝ (prob.rbObjective V_RB) μ e₀| =
      20 / 3 := by
    rw [prob.fderiv_reducedObjective_eq_adjoint ha hf hreg e₀,
      prob.fderiv_rbObjective_eq_adjoint V_RB ha hf hreg e₀,
      ParabolicProblem.adjointDirectionalDeriv_def, ParabolicProblem.adjointDirectionalDeriv_def,
      hdt, hpRB, Fin.sum_univ_one, Fin.sum_univ_one, hpH, huH]
    have hfe : coordForcing e₀ (2 / 3) = 2 / 3 := by simp [coordForcing, coordProj_apply, e₀]
    simp only [prob, mkQuadScalarProb, BochnerPrimal.zero_step, BochnerAdjoint.zero_step, map_zero,
      zero_apply, hfe]
    norm_num
  have hdPr : prob.primalErrBound (prob.rbPrimalTrajectory V_RB μ) μ = 0 := by
    rw [huRB]; exact mkQuadScalarProb_primalErr_zero 1 zero_lt_one 10 (-1)
  have hdAd_le : prob.adjointErrBound (prob.rbPrimalTrajectory V_RB μ)
      (prob.rbAdjointTrajectory V_RB μ) μ ≤ 3 / 2 := by
    rw [ParabolicProblem.adjointErrBound_def, hdPr, huRB, hpRB]
    have hres_norm : ‖prob.adjointResidual 0 0 μ 0‖ ≤ 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
      rw [ParabolicProblem.adjointResidual_apply, nextStep_fin_one, hdt]
      simp only [prob, mkQuadScalarProb, ParabolicProblem.outputBilin_apply,
        ParabolicProblem.outputLinear_apply, BochnerPrimal.zero_step, BochnerAdjoint.zero_step,
        sub_zero, ContinuousLinearMap.id_apply, smul_apply,
        scalarMulBilin_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs]
      rw [show 2 * (v * 0) + -2 * (-1 * v) - quadCoeff 1 μ * (v * 0) - (1 : ℝ)⁻¹ * (0 * v) =
          2 * v by ring, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    have hT_sq : dualTimeSpaceNorm prob.dt (prob.adjointResidual 0 0 μ) ^ 2 ≤ 4 := by
      rw [dualTimeSpaceNorm_def, sq_timeSpaceNorm prob.dt_pos.le, timeSpaceNormSq_def, hdt,
        Fin.sum_univ_one, one_mul]
      nlinarith [norm_nonneg (prob.adjointResidual 0 0 μ 0)]
    have hα : (prob.alphaLB μ)⁻¹ = 1 / 2 := by
      change (quadCoeff 1 μ)⁻¹ = 1 / 2; rw [quadCoeff_of_sum_one hsum]; norm_num
    rw [hα]
    have hsq : Real.sqrt (8 * prob.outputBilinBound ^ 2 * 0 ^ 2 +
        2 * dualTimeSpaceNorm prob.dt (prob.adjointResidual 0 0 μ) ^ 2) ≤ 3 := by
      rw [show (3 : ℝ) = Real.sqrt 9 by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    exact (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq (by norm_num)
  have hTf_le : dualTimeSpaceNorm prob.dt (fun _ : Fin 1 ↦ coordForcing e₀) ≤ 1 := by
    rw [hdt, dualTimeSpaceNorm_id_eq _ _
      (ContinuousLinearMap.ext fun v ↦ by simp [coordForcing, coordProj_apply, e₀])]; norm_num
  refine ⟨prob, quadADeriv 1 μ, coordForcing, 0, μ, 2,
    by dsimp [prob, mkQuadScalarProb]; norm_num, hμ,
    mkQuadScalarProb_contDiff_a _ _ _ _ _ _, coordForcing.contDiff, contDiff_const,
    ha, hf, hreg, by norm_num, ha_norm_pos, ha_bd, ?_,
    prob.abs_rbPartialDeriv_sub_le V_RB ha hf hreg (by norm_num) ha_bd⟩
  have huRB_step : (prob.rbPrimalTrajectory V_RB μ).step = 0 := by rw [huRB]; rfl
  have hpRB_step : (prob.rbAdjointTrajectory V_RB μ).step = 0 := by rw [hpRB]; rfl
  change dualTimeSpaceNorm prob.dt (fun _ : Fin 1 ↦ coordForcing e₀) *
      prob.adjointErrBound (prob.rbPrimalTrajectory V_RB μ) (prob.rbAdjointTrajectory V_RB μ) μ +
      2 * (prob.primalErrBound (prob.rbPrimalTrajectory V_RB μ) μ *
        prob.adjointErrBound (prob.rbPrimalTrajectory V_RB μ) (prob.rbAdjointTrajectory V_RB μ) μ +
        prob.primalErrBound (prob.rbPrimalTrajectory V_RB μ) μ *
          timeSpaceNorm prob.dt (prob.rbAdjointTrajectory V_RB μ).step +
        prob.adjointErrBound (prob.rbPrimalTrajectory V_RB μ) (prob.rbAdjointTrajectory V_RB μ) μ *
          timeSpaceNorm prob.dt (prob.rbPrimalTrajectory V_RB μ).step) <
    |fderiv ℝ prob.reducedObjective μ e₀ - fderiv ℝ (prob.rbObjective V_RB) μ e₀|
  rw [herr, hdPr, huRB_step, hpRB_step, timeSpaceNorm_zero]
  have hdAd_nn := prob.adjointErrBound_nonneg (prob.rbPrimalTrajectory V_RB μ)
    (prob.rbAdjointTrajectory V_RB μ) μ
  linarith [mul_le_mul hTf_le hdAd_le hdAd_nn zero_le_one]

private def zeroScalarMLSurrogate : MLSurrogate ℝ 1 1 1 :=
  { basis := fun _ ↦ 1, T := fun _ ↦ 0, TDeriv := fun _ ↦ 0
    hasFDerivAt_T := fun μ ↦ hasFDerivAt_const 0 μ
    zero_init := fun _ _ ↦ rfl, zero_init_deriv := fun _ _ _ ↦ rfl }

private lemma zeroScalarMLSurrogate_state (μ : EuclideanSpace ℝ (Fin 1)) :
    zeroScalarMLSurrogate.stateTrajectory μ = 0 :=
  BochnerPrimal.ext_step fun _ ↦ by
    rw [MLSurrogate.stateTrajectory_step, BochnerPrimal.zero_step]; simp [zeroScalarMLSurrogate]

private lemma zeroScalarMLSurrogate_derivStep (μ : EuclideanSpace ℝ (Fin 1)) :
    (zeroScalarMLSurrogate.partialDerivTrajectory μ 0).step = 0 := by
  ext _; rw [MLSurrogate.partialDerivTrajectory_step]; simp [zeroScalarMLSurrogate]

/-- Counterexample for omitting the factor of $2$ on $\mathcal{S}_{\mathbb{D}}(g_{\mathrm{ref}})$ in
the printed machine-learning objective error bound (`prob.mlObjErrBound` bounds it validly), under
all standing Section 2 assumptions ($L_0 < U_0$, smooth $C^2$ parameter-dependent $a$, $f$,
$\mathcal{R}$, and $\|F\| = \gamma_d = 1$). -/
theorem mlObjErrBound_missing_two_fails :
    ∃ (prob : ParabolicProblem ℝ ℝ ℝ 1 1) (ml : MLSurrogate ℝ 1 1 1)
      (μ : EuclideanSpace ℝ (Fin 1)),
      prob.paramLow 0 < prob.paramUp 0 ∧ μ ∈ prob.paramDomain ∧
        ContDiff ℝ 2 prob.a ∧ ContDiff ℝ 2 prob.f ∧ ContDiff ℝ 2 prob.reg ∧
        ‖prob.F‖ = 1 ∧ prob.outputBilinBound = 1 ∧
        (2 * timeSpaceNorm prob.dt (ml.stateTrajectory μ).step +
            timeSpaceNorm prob.dt prob.gRef) * prob.outputBilinBound * prob.mlPrimalErrBound ml μ +
          prob.outputBilinBound * prob.mlPrimalErrBound ml μ ^ 2 <
          |prob.reducedObjective μ - ml.objectiveVal prob μ| ∧
        |prob.reducedObjective μ - ml.objectiveVal prob μ| ≤ prob.mlObjErrBound ml μ := by
  let prob := mkQuadScalarProb 10 (by norm_num) 0 (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) 1 (-10)
  let ml := zeroScalarMLSurrogate
  let μ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hsum : μ 0 + (0 : ℝ) = 1 := by simp [μ]
  have hμ : μ ∈ prob.paramDomain := mkQuadScalarProb_mem _ _ _ _ _ _ (by simp [μ])
  have hdt : prob.dt = 10 := mkQuadScalarProb_dt _ _ _ _ _ _
  have hF_norm : ‖prob.F‖ = 1 := ContinuousLinearMap.norm_id
  have hγd : prob.outputBilinBound = 1 := by
    rw [ParabolicProblem.outputBilinBound_def, hF_norm]; norm_num
  have huH : (prob.primalTrajectory μ).step 0 = 10 / 21 := by
    rw [mkQuadScalarProb_primal _ _ _ _ _ _ hsum, BochnerPrimal.ofSteps_step]; norm_num
  have huML : (ml.stateTrajectory μ).step = 0 := by rw [zeroScalarMLSurrogate_state]; rfl
  have herr : |prob.reducedObjective μ - ml.objectiveVal prob μ| = 43000 / 441 := by
    rw [ParabolicProblem.reducedObjective_def, MLSurrogate.objectiveVal_def,
      ParabolicProblem.objectiveVal_def, ParabolicProblem.objectiveVal_def, hdt,
      Fin.sum_univ_one, Fin.sum_univ_one, huH, congr_fun huML 0]
    simp only [prob, mkQuadScalarProb, ContinuousLinearMap.id_apply, Real.norm_eq_abs, sq_abs]
    norm_num
  have hdPr_le : prob.mlPrimalErrBound ml μ ≤ Real.sqrt 10 / 2 := by
    rw [ParabolicProblem.mlPrimalErrBound_def, ParabolicProblem.primalErrBound_def, hdt,
      dualTimeSpaceNorm_id_eq _ _ (ContinuousLinearMap.ext fun v ↦ by
        rw [ParabolicProblem.primalResidual_apply, congr_fun huML 0, BochnerPrimal.prevStep_zero]
        simp [prob, mkQuadScalarProb])]
    have hα : (prob.alphaLB μ)⁻¹ = 1 / 2 := by
      change (quadCoeff 0 μ)⁻¹ = 1 / 2; rw [quadCoeff_of_sum_one hsum]; norm_num
    rw [hα]; linarith
  refine ⟨prob, ml, μ, by dsimp [prob, mkQuadScalarProb]; norm_num, hμ,
    mkQuadScalarProb_contDiff_a _ _ _ _ _ _, contDiff_const, contDiff_const,
    hF_norm, hγd, ?_, prob.abs_mlObjective_sub_le ml μ⟩
  rw [huML, timeSpaceNorm_zero, mkQuadScalarProb_gRef_ten, hγd, herr]
  have hdPr_nn := prob.mlPrimalErrBound_nonneg ml μ
  have h1 : 10 * Real.sqrt 10 * prob.mlPrimalErrBound ml μ ≤ 50 :=
    (mul_le_mul_of_nonneg_left hdPr_le (by positivity)).trans_eq
      (by
        have hsq : Real.sqrt 10 * Real.sqrt 10 = 10 := Real.mul_self_sqrt (by norm_num)
        nlinarith)
  have h2 : prob.mlPrimalErrBound ml μ ^ 2 ≤ 5 / 2 :=
    (pow_le_pow_left₀ hdPr_nn hdPr_le 2).trans_eq
      (by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num)
  linarith

/-- Counterexample for omitting the factor of $2$ on $\mathcal{S}_{\mathbb{D}}(g_{\mathrm{ref}})$ in
the printed machine-learning partial-derivative error bound (`prob.mlGradErrBound` bounds it
validly), under all standing Section 2 assumptions ($L_0 < U_0$, smooth $C^2$ parameter-dependent
$a(u, v; \mu) = (1 + (\mu_0 + 1)^2) uv$ with $\gamma_{a_{\mu_0}}(0) = 2 > 0$, and
$\|F\| = \gamma_d = 1$). -/
theorem mlGradErrBound_missing_two_fails :
    ∃ (prob : ParabolicProblem ℝ ℝ ℝ 1 1)
      (aDeriv : EuclideanSpace ℝ (Fin 1) →L[ℝ] (ℝ →L[ℝ] ℝ →L[ℝ] ℝ))
      (fDeriv : EuclideanSpace ℝ (Fin 1) →L[ℝ] StrongDual ℝ ℝ)
      (regDeriv : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)))
      (ml : MLSurrogate ℝ 1 1 1) (μ : EuclideanSpace ℝ (Fin 1)) (gammaA : ℝ),
      let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
      prob.paramLow 0 < prob.paramUp 0 ∧ μ ∈ prob.paramDomain ∧
        ContDiff ℝ 2 prob.a ∧ ContDiff ℝ 2 prob.f ∧ ContDiff ℝ 2 prob.reg ∧
        HasFDerivAt prob.a aDeriv μ ∧ HasFDerivAt prob.f fDeriv μ ∧
        HasFDerivAt prob.reg regDeriv μ ∧ 0 < gammaA ∧ 0 < ‖aDeriv e₀‖ ∧
        (∀ w v : ℝ, |(aDeriv e₀) w v| ≤ gammaA * ‖w‖ * ‖v‖) ∧
        ‖prob.F‖ = 1 ∧ prob.outputBilinBound = 1 ∧
        (2 * prob.mlPrimalErrBound ml μ + 2 * timeSpaceNorm prob.dt (ml.stateTrajectory μ).step +
            timeSpaceNorm prob.dt prob.gRef) * prob.outputBilinBound *
            prob.mlPrimalDerivErrBound aDeriv fDeriv ml gammaA μ 0 +
          2 * timeSpaceNorm prob.dt (ml.partialDerivTrajectory μ 0).step * prob.outputBilinBound *
            prob.mlPrimalErrBound ml μ <
          |fderiv ℝ prob.reducedObjective μ e₀ - fderiv ℝ (ml.objectiveVal prob) μ e₀| ∧
        |fderiv ℝ prob.reducedObjective μ e₀ - fderiv ℝ (ml.objectiveVal prob) μ e₀| ≤
          prob.mlGradErrBound aDeriv fDeriv ml gammaA μ 0 := by
  let prob := mkQuadScalarProb 10 (by norm_num) 1 coordForcing 1 (-10)
  let ml := zeroScalarMLSurrogate
  let μ : EuclideanSpace ℝ (Fin 1) := 0
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hsum : μ 0 + (1 : ℝ) = 1 := by simp [μ]
  have hμ : μ ∈ prob.paramDomain := mkQuadScalarProb_mem _ _ _ _ _ _ (by simp [μ])
  have hdt : prob.dt = 10 := mkQuadScalarProb_dt _ _ _ _ _ _
  have ha := mkQuadScalarProb_hasFDerivAt_a 10 (by norm_num) 1 coordForcing 1 (-10) μ
  have hf : HasFDerivAt prob.f coordForcing μ := coordForcing.hasFDerivAt
  have hreg : HasFDerivAt prob.reg (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1))) μ :=
    hasFDerivAt_const (0 : ℝ) μ
  have ha_e0 : quadADeriv 1 μ e₀ = (2 : ℝ) • scalarMulBilin := quadADeriv_single_of_sum_one hsum
  have ha_norm_pos : 0 < ‖quadADeriv 1 μ e₀‖ := by
    rw [ha_e0, norm_smul, Real.norm_eq_abs, norm_scalarMulBilin]; norm_num
  have ha_bd : ∀ w v : ℝ, |(quadADeriv 1 μ e₀) w v| ≤ 2 * ‖w‖ * ‖v‖ := fun w v ↦ by
    rw [ha_e0]; simp only [smul_apply, scalarMulBilin_apply, smul_eq_mul,
      Real.norm_eq_abs, abs_mul]
    rw [show |(2 : ℝ)| = 2 by norm_num]; linarith
  have hF_norm : ‖prob.F‖ = 1 := ContinuousLinearMap.norm_id
  have hγd : prob.outputBilinBound = 1 := by
    rw [ParabolicProblem.outputBilinBound_def, hF_norm]; norm_num
  have huH : prob.primalTrajectory μ = 0 := mkQuadScalarProb_primal_zero 10 (by norm_num) 1 (-10)
  have hpH : (prob.adjointTrajectory μ (prob.primalTrajectory μ)).step 0 = 200 / 21 := by
    rw [mkQuadScalarProb_adjoint _ _ _ _ _ _ hsum, BochnerAdjoint.ofSteps_step, huH,
      BochnerPrimal.zero_step]; norm_num
  have huML : ml.stateTrajectory μ = 0 := zeroScalarMLSurrogate_state μ
  have hduML : (ml.partialDerivTrajectory μ 0).step = 0 := zeroScalarMLSurrogate_derivStep μ
  have herr : |fderiv ℝ prob.reducedObjective μ e₀ - fderiv ℝ (ml.objectiveVal prob) μ e₀| =
      2000 / 21 := by
    rw [prob.fderiv_reducedObjective_eq_adjoint ha hf hreg e₀,
      ml.fderiv_objectiveVal_eq_partialDerivFormula prob hreg 0,
      ParabolicProblem.adjointDirectionalDeriv_def, MLSurrogate.partialDerivFormula_def,
      hdt, Fin.sum_univ_one, Fin.sum_univ_one, hpH, huH, congr_fun hduML 0]
    have hfe : coordForcing e₀ (200 / 21) = 200 / 21 := by simp [coordForcing, coordProj_apply, e₀]
    simp only [prob, mkQuadScalarProb, BochnerPrimal.zero_step, map_zero, zero_apply, hfe]
    norm_num
  have hdPr : prob.mlPrimalErrBound ml μ = 0 := by
    rw [ParabolicProblem.mlPrimalErrBound_def, huML]
    exact mkQuadScalarProb_primalErr_zero 10 (by norm_num) 1 (-10)
  have hdDu_le : prob.mlPrimalDerivErrBound (quadADeriv 1 μ) coordForcing ml 2 μ 0 ≤
      Real.sqrt 10 / 2 := by
    rw [ParabolicProblem.mlPrimalDerivErrBound_def, hdPr, mul_zero, add_zero, hdt,
      dualTimeSpaceNorm_id_eq _ _ (ContinuousLinearMap.ext fun v ↦ by
        rw [ParabolicProblem.mlSensitivityResidual_apply, congr_fun hduML 0,
          BochnerPrimal.prevStep_zero, huML]
        simp [prob, mkQuadScalarProb, coordForcing, coordProj_apply, BochnerPrimal.zero_step])]
    have hα : (prob.alphaLB μ)⁻¹ = 1 / 2 := by
      change (quadCoeff 1 μ)⁻¹ = 1 / 2; rw [quadCoeff_of_sum_one hsum]; norm_num
    rw [hα]; linarith
  refine ⟨prob, quadADeriv 1 μ, coordForcing, 0, ml, μ, 2,
    by dsimp [prob, mkQuadScalarProb]; norm_num, hμ,
    mkQuadScalarProb_contDiff_a _ _ _ _ _ _, coordForcing.contDiff, contDiff_const,
    ha, hf, hreg, by norm_num, ha_norm_pos, ha_bd, hF_norm, hγd, ?_,
    prob.abs_mlPartialDeriv_sub_le ha hf hreg ml (by norm_num) ha_bd⟩
  have huML_step : (ml.stateTrajectory μ).step = 0 := by rw [huML]; rfl
  rw [hdPr, huML_step, hduML, timeSpaceNorm_zero, mkQuadScalarProb_gRef_ten, hγd, herr]
  have h1 : 10 * Real.sqrt 10 *
      prob.mlPrimalDerivErrBound (quadADeriv 1 μ) coordForcing ml 2 μ 0 ≤ 50 :=
    (mul_le_mul_of_nonneg_left hdDu_le (by positivity)).trans_eq
      (by
        have hsq : Real.sqrt 10 * Real.sqrt 10 = 10 := Real.mul_self_sqrt (by norm_num)
        nlinarith)
  linarith

end Papers.arxiv_2503_21252
