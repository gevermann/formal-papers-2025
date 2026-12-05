module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Marsh, "The Algorithmic Geometry
   of Decompression Schedules", arXiv:2510.17551, https://arxiv.org/abs/2510.17551. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.ODE.Compartmental
public import PaperLib.Optimization.Control.TrajectoryCompactness
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import Papers.arxiv_2510_17551.Model
public import Papers.arxiv_2510_17551.GasEnvelope
public import Papers.arxiv_2510_17551.GasPruning
public import Papers.arxiv_2510_17551.WellPosedness
public import Papers.arxiv_2510_17551.BangBangAndGrid
public import Papers.arxiv_2510_17551.StopGrid
public import Papers.arxiv_2510_17551.DwellSchedules

import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Papers.arxiv_2510_17551.DwellClarke
import Papers.arxiv_2510_17551.FrontierGeometry
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Distinct Inert Species (Nitrogen and Helium)

Section 11 (`sec:multi-species`) of Benjamin Marsh, *The Algorithmic Geometry of Decompression
Schedules* (`arXiv:2510.17551`), under standard Lean axioms.

## Main declarations

* `InertSpecies`, `MultiSpeciesModel`, `MultiSpeciesModel.rateSpecies`,
  `MultiSpeciesModel.speciesFrac`, `MultiSpeciesModel.inspiredSpecies`,
  `MultiSpeciesModel.speciesPath`, `MultiSpeciesModel.totalInertPressure`,
  `MultiSpeciesModel.pBarSpecies`, `MultiSpeciesModel.pBarMS`, `MultiSpeciesModel.reachableBoxMS`:
  two-species (`N2`, `He`) tissue compartment dynamics, total inert pressure aggregation, and
  uniform reachable pressure box bounds (`sec:multi-species`).
* `MultiSpeciesPureProfile`, `MultiSpeciesRelaxedProfile`, `MultiSpeciesPureProfile.toRelaxed`,
  `IsMultiSpeciesScalarOptimal`, `IsMultiSpeciesRelaxedScalarOptimal`,
  `MultiSpeciesIsSegmentedProfile`, `MultiSpeciesIsGridStagedProfile`: admissible multi-species pure
  and relaxed profiles, driving inputs, total risk, scalarized costs, and segmented/grid
  subclasses.
* `kSumMS`, `ms_norm_sub_le_sum_abs`, `ms_tissueState_l1_le_L1`,
  `ms_runningPenalty_lipschitz_box`, `ms_psi_lipschitz_box`, `ms_risk_diff_le_of_sup_dist`:
  `L¹` tissue-pressure sensitivity and box-Lipschitz penalty/risk bounds.
* `ms_glue_antitone_lip`, `ms_pwTrajectory`, `ms_exit_affine`,
  `ms_exists_subseq_depthTrajectory_limit`: piecewise-linear depth trajectory constructor,
  exit-region affine characterization, and compactness of horizon-bounded depth trajectories.

## Source correspondence

* `main.tex`: Section 11 (`sec:multi-species`; model, profiles,
  and compactness/Lipschitz infrastructure supporting `prop:multi-structure`).

## Formalization notes

None in this module.
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2510_17551

/-! ## Two-Species Model, ODE Solution, and Profiles (`sec:multi-species`) -/

section MultiSpeciesDefs

private lemma ambientPressure_val {G : Type*} (m : DecompressionModel G) (z : ℝ) :
    m.ambientPressure z = m.pSurf + m.gamma * z := rfl
private lemma inertFrac_val {G : Type*} (m : DecompressionModel G) (g : G) :
    m.inertFrac g = m.fN2 g + m.fHe g := rfl
private lemma inspiredInert_val {G : Type*} (m : DecompressionModel G) (g : G) (z : ℝ) :
    m.inspiredInert g z = m.inertFrac g * (m.ambientPressure z - m.w) := rfl
private lemma ceiling_val {G : Type*} (m : DecompressionModel G) (i : Fin m.n) (z : ℝ) :
    m.ceiling i z = m.a i + m.b i * m.ambientPressure z := rfl
private lemma normOversat_val {G : Type*} (m : DecompressionModel G) (i : Fin m.n) (z p : ℝ) :
    m.normOversat i z p = max 0 ((p - m.ceiling i z) / m.ceiling i z) := rfl
private lemma runningPenalty_val {G : Type*} (m : DecompressionModel G) (z : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n)) :
    m.runningPenalty z P = ∑ i : Fin m.n, m.phi i (m.normOversat i z (P i)) := rfl
private lemma tissueCoord_val (k p0 : ℝ) (q : ℝ → ℝ) (t : ℝ) :
    tissueCoord k p0 q t =
      Real.exp (-k * t) * p0 + k * ∫ s in (0 : ℝ)..t, Real.exp (-k * (t - s)) * q s := rfl

/-- Distinct inert gas species `S = {N2, He}` (`sec:multi-species`). -/
inductive InertSpecies where
  | n2
  | he
  deriving DecidableEq, Repr

/-- Finiteness instance on `InertSpecies`. -/
instance instFintypeInertSpecies : Fintype InertSpecies where
  elems := {.n2, .he}
  complete s := by cases s <;> simp

/-- Explicit expansion of a sum over `InertSpecies`. -/
@[simp] theorem sum_inertSpecies (f : InertSpecies → ℝ) :
    (∑ s : InertSpecies, f s) = f .n2 + f .he := by
  have hne : InertSpecies.n2 ≠ InertSpecies.he := by decide
  change Finset.sum ({.n2, .he} : Finset InertSpecies) f = f .n2 + f .he
  rw [Finset.sum_pair hne]

/-- Multi-species decompression model extending `DecompressionModel G` with species-specific
compartment half-times and initial pressures (`sec:multi-species`). -/
structure MultiSpeciesModel (G : Type*) extends DecompressionModel G where
  /-- Per-(compartment, species) half-times `τ_{i,s} > 0` (min). -/
  tauSpecies : Fin n → InertSpecies → ℝ
  htauSpecies_pos : ∀ i s, 0 < tauSpecies i s
  /-- Initial per-(compartment, species) inert gas tensions `P_{i,s}(0) ≥ 0` (bar). -/
  pInitSpecies : EuclideanSpace ℝ (Fin n × InertSpecies)
  hpInitSpecies_nonneg : ∀ p, 0 ≤ pInitSpecies p
  hpInit_sum : ∀ i : Fin n, pInit i = pInitSpecies (i, .n2) + pInitSpecies (i, .he)

namespace MultiSpeciesModel
variable {G : Type*} (m : MultiSpeciesModel G)

/-- Per-(compartment, species) decay rate constant `k_{i,s} = log 2 / τ_{i,s}`
(`sec:multi-species`). -/
noncomputable def rateSpecies (i : Fin m.n) (s : InertSpecies) : ℝ :=
  Real.log 2 / m.tauSpecies i s
/-- Defining equality for `rateSpecies`. -/
theorem rateSpecies_def (i : Fin m.n) (s : InertSpecies) :
    m.rateSpecies i s = Real.log 2 / m.tauSpecies i s := by rfl
/-- Positivity of `rateSpecies`. -/
theorem rateSpecies_pos (i : Fin m.n) (s : InertSpecies) : 0 < m.rateSpecies i s :=
  div_pos (Real.log_pos one_lt_two) (m.htauSpecies_pos i s)

/-- Breathing gas fraction `F_s(g)` for species `s ∈ {N2, He}` (`sec:multi-species`). -/
def speciesFrac (s : InertSpecies) (g : G) : ℝ :=
  match s with
  | .n2 => m.fN2 g
  | .he => m.fHe g
/-- Defining equality for `speciesFrac`. -/
theorem speciesFrac_def (s : InertSpecies) (g : G) :
    m.speciesFrac s g = match s with | .n2 => m.fN2 g | .he => m.fHe g := by rfl
@[simp] theorem speciesFrac_n2 (g : G) : m.speciesFrac .n2 g = m.fN2 g := by rfl
@[simp] theorem speciesFrac_he (g : G) : m.speciesFrac .he g = m.fHe g := by rfl

theorem speciesFrac_nonneg (s : InertSpecies) (g : G) : 0 ≤ m.speciesFrac s g := by
  cases s with
  | n2 => exact m.hfN2_nonneg g
  | he => exact m.hfHe_nonneg g

theorem speciesFrac_le_one (s : InertSpecies) (g : G) : m.speciesFrac s g ≤ 1 := by
  have hf := m.hfrac_sum g
  have h0 := m.hfO2_nonneg g; have h1 := m.hfN2_nonneg g; have h2 := m.hfHe_nonneg g
  cases s <;> simp only [speciesFrac_n2, speciesFrac_he] <;> linarith

theorem sum_speciesFrac_eq_inertFrac (g : G) :
    (∑ s : InertSpecies, m.speciesFrac s g) = m.toDecompressionModel.inertFrac g := by
  rw [sum_inertSpecies, speciesFrac_n2, speciesFrac_he, inertFrac_val]

/-- Species-specific inspired partial pressure `F_s(g) * (P_a(z) - w)` (`sec:multi-species`). -/
def inspiredSpecies (s : InertSpecies) (g : G) (z : ℝ) : ℝ :=
  m.speciesFrac s g * (m.toDecompressionModel.ambientPressure z - m.w)
/-- Defining equality for `inspiredSpecies`. -/
theorem inspiredSpecies_def (s : InertSpecies) (g : G) (z : ℝ) :
    m.inspiredSpecies s g z =
      m.speciesFrac s g * (m.toDecompressionModel.ambientPressure z - m.w) := by rfl

theorem inspiredSpecies_nonneg (s : InertSpecies) (g : G) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ m.inspiredSpecies s g z :=
  mul_nonneg (m.speciesFrac_nonneg s g) (m.toDecompressionModel.ambientPressure_sub_w_pos hz).le

theorem inspiredSpecies_le (s : InertSpecies) {g : G} {z : ℝ} (hz : 0 ≤ z) (hzM : z ≤ m.zMax) :
    m.inspiredSpecies s g z ≤ m.toDecompressionModel.ambientPressure m.zMax - m.w := by
  rw [inspiredSpecies_def]
  simpa only [one_mul] using mul_le_mul (m.speciesFrac_le_one s g)
    (sub_le_sub_right (m.toDecompressionModel.ambientPressure_mono hzM) m.w)
    (m.toDecompressionModel.ambientPressure_sub_w_pos hz).le zero_le_one

theorem inspiredSpecies_lip (s : InertSpecies) (g : G) (z₁ z₂ : ℝ) :
    |m.inspiredSpecies s g z₁ - m.inspiredSpecies s g z₂| ≤ m.gamma * |z₁ - z₂| := by
  rw [inspiredSpecies_def, inspiredSpecies_def, ← mul_sub, abs_mul,
    abs_of_nonneg (m.speciesFrac_nonneg s g), ambientPressure_val, ambientPressure_val,
    show m.pSurf + m.gamma * z₁ - m.w - (m.pSurf + m.gamma * z₂ - m.w) =
      m.gamma * (z₁ - z₂) by ring, abs_mul, abs_of_pos m.hgamma]
  exact mul_le_of_le_one_left (mul_nonneg m.hgamma.le (abs_nonneg _)) (m.speciesFrac_le_one s g)

theorem sum_inspiredSpecies_eq_inspiredInert (g : G) (z : ℝ) :
    (∑ s : InertSpecies, m.inspiredSpecies s g z) = m.toDecompressionModel.inspiredInert g z := by
  rw [sum_inertSpecies, inspiredSpecies_def, inspiredSpecies_def, ← add_mul,
    speciesFrac_n2, speciesFrac_he, inspiredInert_val, inertFrac_val]

/-- Multi-species Carathéodory tissue state `P_{i,s}(t)` driven by species inputs
`q : InertSpecies → ℝ → ℝ` (`sec:multi-species`). -/
noncomputable def speciesPath (q : InertSpecies → ℝ → ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin m.n × InertSpecies) :=
  WithLp.toLp 2 (fun p => tissueCoord (m.rateSpecies p.1 p.2) (m.pInitSpecies p) (q p.2) t)
/-- Defining equality for `speciesPath`. -/
theorem speciesPath_def (q : InertSpecies → ℝ → ℝ) (t : ℝ) :
    m.speciesPath q t =
      WithLp.toLp 2 (fun p => tissueCoord (m.rateSpecies p.1 p.2) (m.pInitSpecies p) (q p.2) t) :=
  by rfl
@[simp, grind =] theorem speciesPath_apply (q : InertSpecies → ℝ → ℝ) (t : ℝ)
    (p : Fin m.n × InertSpecies) :
    m.speciesPath q t p = tissueCoord (m.rateSpecies p.1 p.2) (m.pInitSpecies p) (q p.2) t := by
  rfl
@[simp] theorem speciesPath_zero (q : InertSpecies → ℝ → ℝ) :
    m.speciesPath q 0 = m.pInitSpecies := by ext p; simp

theorem speciesPath_mem_nonnegOrthant {q : InertSpecies → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hq : ∀ s, ∀ᵐ u ∂volume.restrict (Set.Icc 0 t), 0 ≤ q s u) :
    m.speciesPath q t ∈ ODE.nonnegOrthant (Fin m.n × InertSpecies) := fun p =>
  tissueCoord_nonneg ht (m.rateSpecies_pos p.1 p.2).le (m.hpInitSpecies_nonneg p) (hq p.2)

theorem speciesPath_continuousOn {q : InertSpecies → ℝ → ℝ} {T : ℝ}
    (hq : ∀ s, IntervalIntegrable (q s) volume 0 T) :
    ContinuousOn (m.speciesPath q) (Set.uIcc 0 T) :=
  continuousOn_iff_continuous_domRestrict.mpr <| (PiLp.continuous_toLp 2 _).comp (continuous_pi
    fun p => continuousOn_iff_continuous_domRestrict.mp (continuousOn_tissueCoord (hq p.2)))

theorem ae_hasDerivAt_speciesPath_coord {q : InertSpecies → ℝ → ℝ} {T : ℝ}
    (hq : ∀ s, IntervalIntegrable (q s) volume 0 T) (p : Fin m.n × InertSpecies) :
    ∀ᵐ t, t ∈ Set.uIcc 0 T →
      HasDerivAt (fun u => m.speciesPath q u p)
        (m.rateSpecies p.1 p.2 * (q p.2 t - m.speciesPath q t p)) t := by
  simpa only [speciesPath_apply] using ae_hasDerivAt_tissueCoord (k := m.rateSpecies p.1 p.2)
    (p0 := m.pInitSpecies p) (hq p.2)

/-- Aggregated total inert tissue pressure `P_i = ∑_{s ∈ S} P_{i,s}` (`sec:multi-species`). -/
noncomputable def totalInertPressure (P : EuclideanSpace ℝ (Fin m.n × InertSpecies)) :
    EuclideanSpace ℝ (Fin m.n) :=
  WithLp.toLp 2 (fun i => ∑ s : InertSpecies, P (i, s))
/-- Defining equality for `totalInertPressure`. -/
theorem totalInertPressure_def (P : EuclideanSpace ℝ (Fin m.n × InertSpecies)) :
    m.totalInertPressure P = WithLp.toLp 2 (fun i => ∑ s : InertSpecies, P (i, s)) := by rfl
@[simp, grind =] theorem totalInertPressure_apply
    (P : EuclideanSpace ℝ (Fin m.n × InertSpecies)) (i : Fin m.n) :
    m.totalInertPressure P i = ∑ s : InertSpecies, P (i, s) := by rfl
theorem totalInertPressure_apply_add
    (P : EuclideanSpace ℝ (Fin m.n × InertSpecies)) (i : Fin m.n) :
    m.totalInertPressure P i = P (i, .n2) + P (i, .he) := by
  rw [totalInertPressure_apply, sum_inertSpecies]
@[simp] theorem totalInertPressure_pInitSpecies :
    m.totalInertPressure m.pInitSpecies = m.pInit := by
  ext i; rw [totalInertPressure_apply_add, m.hpInit_sum i]

theorem totalInertPressure_mem_nonnegOrthant
    {P : EuclideanSpace ℝ (Fin m.n × InertSpecies)}
    (hP : P ∈ ODE.nonnegOrthant (Fin m.n × InertSpecies)) :
    m.totalInertPressure P ∈ ODE.nonnegOrthant (Fin m.n) := by
  intro i; rw [totalInertPressure_apply]
  exact Finset.sum_nonneg fun s _ => hP (i, s)

theorem totalInertPressure_mono {P Q : EuclideanSpace ℝ (Fin m.n × InertSpecies)}
    (hPQ : ∀ p, P p ≤ Q p) (i : Fin m.n) :
    m.totalInertPressure P i ≤ m.totalInertPressure Q i := by
  rw [totalInertPressure_apply, totalInertPressure_apply]
  exact Finset.sum_le_sum fun s _ => hPQ (i, s)

theorem lipschitzWith_totalInertPressure :
    LipschitzWith (Real.sqrt 2).toNNReal m.totalInertPressure := by
  refine LipschitzWith.of_dist_le_mul fun P Q => ?_
  have hsqrt : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hsqrt,
    ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hsqrt (norm_nonneg _)), mul_pow,
    Real.sq_sqrt zero_le_two, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [PiLp.sub_apply, totalInertPressure_apply_add, totalInertPressure_apply_add, sum_inertSpecies]
  have hsq : (P (i, .n2) + P (i, .he) - (Q (i, .n2) + Q (i, .he))) ^ 2 ≤
      2 * ((P - Q) (i, .n2) ^ 2 + (P - Q) (i, .he) ^ 2) := by
    simp only [PiLp.sub_apply]
    nlinarith [sq_nonneg ((P (i, .n2) - Q (i, .n2)) - (P (i, .he) - Q (i, .he)))]
  exact hsq

theorem continuous_totalInertPressure : Continuous m.totalInertPressure :=
  m.lipschitzWith_totalInertPressure.continuous

/-- Reachable coordinatewise upper bound `pBarSpecies m = max (‖P^0_{sp}‖_∞, q_max)` on individual
species pressures. -/
noncomputable def pBarSpecies : ℝ :=
  max (⨆ p : Fin m.n × InertSpecies, m.pInitSpecies p) (qMax m.toDecompressionModel)
theorem pBarSpecies_def : m.pBarSpecies =
    max (⨆ p : Fin m.n × InertSpecies, m.pInitSpecies p) (qMax m.toDecompressionModel) := by rfl
theorem qMax_le_pBarSpecies : qMax m.toDecompressionModel ≤ m.pBarSpecies :=
  le_max_right _ _
theorem pBarSpecies_nonneg : 0 ≤ m.pBarSpecies :=
  (qMax_nonneg m.toDecompressionModel).trans m.qMax_le_pBarSpecies
theorem pInitSpecies_le_pBarSpecies (p : Fin m.n × InertSpecies) :
    m.pInitSpecies p ≤ m.pBarSpecies :=
  (le_ciSup (Set.finite_range m.pInitSpecies).bddAbove p).trans (le_max_left _ _)

/-- Uniform upper bound `2 * pBarSpecies m` on total compartment pressures `P_i(t)` in the
multi-species model. -/
noncomputable def pBarMS : ℝ := 2 * m.pBarSpecies
theorem pBarMS_def : m.pBarMS = 2 * m.pBarSpecies := by rfl
theorem pBarMS_nonneg : 0 ≤ m.pBarMS := mul_nonneg zero_le_two m.pBarSpecies_nonneg

/-- Compact reachable total-pressure hypercube `[0, pBarMS m]^n ⊆ ℝ_+^n`. -/
noncomputable def reachableBoxMS : Set (EuclideanSpace ℝ (Fin m.n)) :=
  ODE.boxCube (Fin m.n) 0 m.pBarMS
theorem reachableBoxMS_def : m.reachableBoxMS = ODE.boxCube (Fin m.n) 0 m.pBarMS := by rfl
theorem mem_reachableBoxMS_iff {P : EuclideanSpace ℝ (Fin m.n)} :
    P ∈ m.reachableBoxMS ↔ ∀ i : Fin m.n, 0 ≤ P i ∧ P i ≤ m.pBarMS := by
  rw [reachableBoxMS_def, ODE.mem_boxCube_iff]

theorem reachableBoxMS_subset_nonnegOrthant :
    m.reachableBoxMS ⊆ ODE.nonnegOrthant (Fin m.n) := fun _ hP i =>
  ((m.mem_reachableBoxMS_iff.mp hP) i).1

theorem isCompact_reachableBoxMS : IsCompact m.reachableBoxMS := by
  rw [reachableBoxMS_def]
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m.n))
    (Real.sqrt (m.n : ℝ) * m.pBarMS)).of_isClosed_subset
    (ODE.isClosed_boxCube (Fin m.n) 0 m.pBarMS) fun P hP => ?_
  rw [ODE.mem_boxCube_iff] at hP
  have hR : 0 ≤ Real.sqrt (m.n : ℝ) * m.pBarMS := mul_nonneg (Real.sqrt_nonneg _) m.pBarMS_nonneg
  rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg P) hR,
    EuclideanSpace.real_norm_sq_eq]
  calc ∑ i : Fin m.n, P i ^ 2 ≤ ∑ _i : Fin m.n, m.pBarMS ^ 2 :=
        Finset.sum_le_sum fun i _ => sq_le_sq' (by linarith [(hP i).1, m.pBarMS_nonneg]) (hP i).2
    _ = (m.n : ℝ) * m.pBarMS ^ 2 := by simp
    _ = (Real.sqrt (m.n : ℝ) * m.pBarMS) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

theorem speciesPath_le_pBarSpecies {q : InertSpecies → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hq_int : ∀ s, IntervalIntegrable (q s) volume 0 t)
    (hq_bnd : ∀ s, ∀ᵐ u ∂volume.restrict (Set.Icc 0 t),
      0 ≤ q s u ∧ q s u ≤ qMax m.toDecompressionModel)
    (p : Fin m.n × InertSpecies) :
    0 ≤ m.speciesPath q t p ∧ m.speciesPath q t p ≤ m.pBarSpecies := by
  refine ⟨m.speciesPath_mem_nonnegOrthant ht (fun s => (hq_bnd s).mono fun _ h => h.1) p, ?_⟩
  rw [speciesPath_apply]
  have hmono := tissueCoord_mono ht (m.rateSpecies_pos p.1 p.2).le (hq_int p.2)
    intervalIntegrable_const (m.pInitSpecies_le_pBarSpecies p)
    ((hq_bnd p.2).mono fun _ h => h.2.trans m.qMax_le_pBarSpecies)
  rwa [tissueCoord_const, sub_self, zero_mul, add_zero] at hmono

theorem totalInertPressure_speciesPath_mem_reachableBoxMS {q : InertSpecies → ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hq_int : ∀ s, IntervalIntegrable (q s) volume 0 t)
    (hq_bnd : ∀ s, ∀ᵐ u ∂volume.restrict (Set.Icc 0 t),
      0 ≤ q s u ∧ q s u ≤ qMax m.toDecompressionModel) :
    m.totalInertPressure (m.speciesPath q t) ∈ m.reachableBoxMS := by
  rw [mem_reachableBoxMS_iff]; intro i
  have h1 := m.speciesPath_le_pBarSpecies ht hq_int hq_bnd (i, .n2)
  have h2 := m.speciesPath_le_pBarSpecies ht hq_int hq_bnd (i, .he)
  rw [totalInertPressure_apply_add, pBarMS_def]
  exact ⟨add_nonneg h1.1 h2.1, by linarith⟩

end MultiSpeciesModel

/-! ## Multi-Species Profiles, Segmented Subclasses, and Optimality -/

/-- Admissible pure-gas monotone profile in the two-species model (`sec:multi-species`). -/
structure MultiSpeciesPureProfile {G : Type*} (m : MultiSpeciesModel G)
    [MeasurableSpace G] extends PureProfile m.toDecompressionModel

/-- Admissible relaxed-gas monotone profile in the two-species model (`sec:multi-species`). -/
structure MultiSpeciesRelaxedProfile {G : Type*} (m : MultiSpeciesModel G)
    [Fintype G] extends RelaxedProfile m.toDecompressionModel

section Profiles
variable {G : Type*} {m : MultiSpeciesModel G}

section Pure
variable [MeasurableSpace G]

/-- Species-`s` inspired inert partial pressure along pure profile `p` at time `t`. -/
def MultiSpeciesPureProfile.drivingInput (p : MultiSpeciesPureProfile m)
    (s : InertSpecies) (t : ℝ) : ℝ :=
  m.inspiredSpecies s (p.g t) (p.z t)
theorem MultiSpeciesPureProfile.drivingInput_def (p : MultiSpeciesPureProfile m)
    (s : InertSpecies) (t : ℝ) :
    p.drivingInput s t = m.inspiredSpecies s (p.g t) (p.z t) := by rfl

/-- Multi-species tissue state vector `P_{i,s}(t)` along pure profile `p`. -/
noncomputable def MultiSpeciesPureProfile.speciesState (p : MultiSpeciesPureProfile m)
    (t : ℝ) : EuclideanSpace ℝ (Fin m.n × InertSpecies) :=
  m.speciesPath p.drivingInput t
theorem MultiSpeciesPureProfile.speciesState_def (p : MultiSpeciesPureProfile m) (t : ℝ) :
    p.speciesState t = m.speciesPath p.drivingInput t := by rfl

/-- Aggregated total compartment pressure vector `P_i(t) = ∑_s P_{i,s}(t)` along pure profile `p`.
-/
noncomputable def MultiSpeciesPureProfile.tissueState (p : MultiSpeciesPureProfile m)
    (t : ℝ) : EuclideanSpace ℝ (Fin m.n) :=
  m.totalInertPressure (p.speciesState t)
theorem MultiSpeciesPureProfile.tissueState_def (p : MultiSpeciesPureProfile m) (t : ℝ) :
    p.tissueState t = m.totalInertPressure (p.speciesState t) := by rfl

/-- Total accumulated and terminal risk `R(p)` of a multi-species pure profile `p`. -/
noncomputable def MultiSpeciesPureProfile.totalRisk (p : MultiSpeciesPureProfile m) : ℝ :=
  (∫ t in (0 : ℝ)..p.horizon, m.runningPenalty (p.z t) (p.tissueState t)) +
    m.psi (p.tissueState p.horizon)
theorem MultiSpeciesPureProfile.totalRisk_def (p : MultiSpeciesPureProfile m) :
    p.totalRisk = (∫ t in (0 : ℝ)..p.horizon, m.runningPenalty (p.z t) (p.tissueState t)) +
      m.psi (p.tissueState p.horizon) := by rfl

/-- Scalarized cost `J_λ(p) = T(p) + λ R(p)` of a multi-species pure profile `p`. -/
noncomputable def MultiSpeciesPureProfile.scalarCost (p : MultiSpeciesPureProfile m)
    (lam : ℝ) : ℝ :=
  p.horizon + lam * p.totalRisk
theorem MultiSpeciesPureProfile.scalarCost_def (p : MultiSpeciesPureProfile m) (lam : ℝ) :
    p.scalarCost lam = p.horizon + lam * p.totalRisk := by rfl

/-- Optimality of a multi-species pure profile for `(P_λ)`. -/
def IsMultiSpeciesScalarOptimal (lam : ℝ) (p : MultiSpeciesPureProfile m) : Prop :=
  ∀ q : MultiSpeciesPureProfile m, p.scalarCost lam ≤ q.scalarCost lam
/-- Defining characterization for `IsMultiSpeciesScalarOptimal`. -/
theorem isMultiSpeciesScalarOptimal_iff {lam : ℝ} {p : MultiSpeciesPureProfile m} :
    IsMultiSpeciesScalarOptimal lam p ↔
      ∀ q : MultiSpeciesPureProfile m, p.scalarCost lam ≤ q.scalarCost lam := by exact Iff.rfl

theorem MultiSpeciesPureProfile.drivingInput_intervalIntegrable
    [Finite G] [MeasurableSingletonClass G] (p : MultiSpeciesPureProfile m) (s : InertSpecies) :
    IntervalIntegrable (p.drivingInput s) volume 0 p.horizon := by
  have hz_meas : AEStronglyMeasurable (fun t => m.ambientPressure (p.z t) - m.w)
      (volume.restrict (Set.Ioc 0 p.horizon)) :=
    (((continuousOn_const.add (continuousOn_const.mul p.z_continuousOn)).sub
      continuousOn_const).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  refine intervalIntegrable_iff.mpr <| Set.uIoc_of_le p.hhorizon ▸ MeasureTheory.Integrable.mono'
    (integrableOn_const (C := m.ambientPressure m.zMax - m.w) (by simp))
    (((Measurable.of_discrete : Measurable (m.speciesFrac s)).comp
      p.hg_meas).aestronglyMeasurable.mul hz_meas)
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_)
  have hm := Set.Ioc_subset_Icc_self ht
  simpa only [MultiSpeciesPureProfile.drivingInput_def,
    Real.norm_of_nonneg (m.inspiredSpecies_nonneg s (p.g t) (p.hz_range t hm).1)] using
    m.inspiredSpecies_le s (p.hz_range t hm).1 (p.hz_range t hm).2

theorem MultiSpeciesPureProfile.speciesState_mem_nonnegOrthant
    (p : MultiSpeciesPureProfile m) {t : ℝ} (ht : t ∈ Set.Icc 0 p.horizon) :
    p.speciesState t ∈ ODE.nonnegOrthant (Fin m.n × InertSpecies) := by
  rw [MultiSpeciesPureProfile.speciesState_def]
  exact m.speciesPath_mem_nonnegOrthant ht.1 fun _ =>
    (ae_restrict_mem measurableSet_Icc).mono fun s hs =>
      m.inspiredSpecies_nonneg _ (p.g s) (p.hz_range s ⟨hs.1, hs.2.trans ht.2⟩).1

theorem MultiSpeciesPureProfile.tissueState_mem_nonnegOrthant
    (p : MultiSpeciesPureProfile m) {t : ℝ} (ht : t ∈ Set.Icc 0 p.horizon) :
    p.tissueState t ∈ ODE.nonnegOrthant (Fin m.n) := by
  rw [MultiSpeciesPureProfile.tissueState_def]
  exact m.totalInertPressure_mem_nonnegOrthant (p.speciesState_mem_nonnegOrthant ht)

theorem MultiSpeciesPureProfile.tissueState_mem_reachableBoxMS
    [Finite G] [MeasurableSingletonClass G] (p : MultiSpeciesPureProfile m)
    {t : ℝ} (ht : t ∈ Set.Icc 0 p.horizon) :
    p.tissueState t ∈ m.reachableBoxMS := by
  rw [MultiSpeciesPureProfile.tissueState_def, MultiSpeciesPureProfile.speciesState_def]
  have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 p.horizon := by
    rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le p.hhorizon]; exact Set.Icc_subset_Icc_right ht.2
  refine m.totalInertPressure_speciesPath_mem_reachableBoxMS ht.1
    (fun s => (p.drivingInput_intervalIntegrable s).mono_set hsub)
    (fun s => (ae_restrict_mem measurableSet_Icc).mono fun u hu => ?_)
  have hum : u ∈ Set.Icc 0 p.horizon := ⟨hu.1, hu.2.trans ht.2⟩
  rw [MultiSpeciesPureProfile.drivingInput_def, qMax_def]
  exact ⟨m.inspiredSpecies_nonneg s (p.g u) (p.hz_range u hum).1,
    m.inspiredSpecies_le s (p.hz_range u hum).1 (p.hz_range u hum).2⟩

/-- Interval integrability of `runningPenalty` along continuous depth and tissue trajectories. -/
theorem ms_runningPenalty_intervalIntegrable {G : Type*} (m : MultiSpeciesModel G)
    {T : ℝ} (hT : 0 ≤ T) {z : ℝ → ℝ} {P : ℝ → EuclideanSpace ℝ (Fin m.n)}
    (hz_c : ContinuousOn z (Set.Icc 0 T)) (hz_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ z t)
    (hP_c : ContinuousOn P (Set.Icc 0 T)) :
    IntervalIntegrable (fun t => m.runningPenalty (z t) (P t)) volume 0 T := by
  have hc : ContinuousOn (fun t => m.runningPenalty (z t) (P t)) (Set.Icc 0 T) :=
    m.runningPenalty_continuousOn.comp (hz_c.prodMk hP_c) fun t ht => ⟨hz_nn t ht, Set.mem_univ _⟩
  rw [← Set.uIcc_of_le hT] at hc
  exact hc.intervalIntegrable

theorem MultiSpeciesPureProfile.runningPenalty_intervalIntegrable
    [Finite G] [MeasurableSingletonClass G] (p : MultiSpeciesPureProfile m) :
    IntervalIntegrable (fun t => m.runningPenalty (p.z t) (p.tissueState t))
      volume 0 p.horizon := by
  have hsp : ContinuousOn p.speciesState (Set.Icc 0 p.horizon) := by
    rw [show p.speciesState = m.speciesPath p.drivingInput from funext p.speciesState_def]
    exact Set.uIcc_of_le p.hhorizon ▸ m.speciesPath_continuousOn p.drivingInput_intervalIntegrable
  have hts : ContinuousOn p.tissueState (Set.Icc 0 p.horizon) := by
    rw [show p.tissueState = fun t => m.totalInertPressure (p.speciesState t) from
      funext p.tissueState_def]
    exact m.continuous_totalInertPressure.comp_continuousOn hsp
  exact ms_runningPenalty_intervalIntegrable m p.hhorizon p.z_continuousOn
    (fun t ht => (p.hz_range t ht).1) hts

theorem MultiSpeciesPureProfile.totalRisk_nonneg (p : MultiSpeciesPureProfile m) :
    0 ≤ p.totalRisk := by
  rw [MultiSpeciesPureProfile.totalRisk_def]
  exact add_nonneg (intervalIntegral.integral_nonneg p.hhorizon fun t _ =>
    m.runningPenalty_nonneg (p.z t) (p.tissueState t))
    (m.hpsi_nonneg _ (p.tissueState_mem_nonnegOrthant (Set.right_mem_Icc.mpr p.hhorizon)))

theorem MultiSpeciesPureProfile.horizon_le_scalarCost (p : MultiSpeciesPureProfile m)
    {lam : ℝ} (hlam : 0 ≤ lam) : p.horizon ≤ p.scalarCost lam := by
  rw [MultiSpeciesPureProfile.scalarCost_def]
  exact le_add_of_nonneg_right (mul_nonneg hlam p.totalRisk_nonneg)

end Pure

section Relaxed
variable [Fintype G]

/-- Species-`s` relaxed inspired inert partial pressure along relaxed profile `p` at time `t`. -/
def MultiSpeciesRelaxedProfile.drivingInput (p : MultiSpeciesRelaxedProfile m)
    (s : InertSpecies) (t : ℝ) : ℝ :=
  ∑ g : G, p.alpha t g * m.inspiredSpecies s g (p.z t)
theorem MultiSpeciesRelaxedProfile.drivingInput_def (p : MultiSpeciesRelaxedProfile m)
    (s : InertSpecies) (t : ℝ) :
    p.drivingInput s t = ∑ g : G, p.alpha t g * m.inspiredSpecies s g (p.z t) := by rfl

/-- Multi-species tissue state vector `P_{i,s}(t)` along relaxed profile `p`. -/
noncomputable def MultiSpeciesRelaxedProfile.speciesState (p : MultiSpeciesRelaxedProfile m)
    (t : ℝ) : EuclideanSpace ℝ (Fin m.n × InertSpecies) :=
  m.speciesPath p.drivingInput t
theorem MultiSpeciesRelaxedProfile.speciesState_def (p : MultiSpeciesRelaxedProfile m) (t : ℝ) :
    p.speciesState t = m.speciesPath p.drivingInput t := by rfl

/-- Aggregated total compartment pressure vector `P_i(t) = ∑_s P_{i,s}(t)` along relaxed
profile `p`. -/
noncomputable def MultiSpeciesRelaxedProfile.tissueState (p : MultiSpeciesRelaxedProfile m)
    (t : ℝ) : EuclideanSpace ℝ (Fin m.n) :=
  m.totalInertPressure (p.speciesState t)
theorem MultiSpeciesRelaxedProfile.tissueState_def (p : MultiSpeciesRelaxedProfile m) (t : ℝ) :
    p.tissueState t = m.totalInertPressure (p.speciesState t) := by rfl

/-- Total accumulated and terminal risk `R(p)` of a multi-species relaxed profile `p`. -/
noncomputable def MultiSpeciesRelaxedProfile.totalRisk (p : MultiSpeciesRelaxedProfile m) : ℝ :=
  (∫ t in (0 : ℝ)..p.horizon, m.runningPenalty (p.z t) (p.tissueState t)) +
    m.psi (p.tissueState p.horizon)
theorem MultiSpeciesRelaxedProfile.totalRisk_def (p : MultiSpeciesRelaxedProfile m) :
    p.totalRisk = (∫ t in (0 : ℝ)..p.horizon, m.runningPenalty (p.z t) (p.tissueState t)) +
      m.psi (p.tissueState p.horizon) := by rfl

/-- Scalarized cost `J_λ(p) = T(p) + λ R(p)` of a multi-species relaxed profile `p`. -/
noncomputable def MultiSpeciesRelaxedProfile.scalarCost (p : MultiSpeciesRelaxedProfile m)
    (lam : ℝ) : ℝ :=
  p.horizon + lam * p.totalRisk
theorem MultiSpeciesRelaxedProfile.scalarCost_def (p : MultiSpeciesRelaxedProfile m) (lam : ℝ) :
    p.scalarCost lam = p.horizon + lam * p.totalRisk := by rfl

/-- Optimality of a multi-species relaxed profile for `(P_λ)`. -/
def IsMultiSpeciesRelaxedScalarOptimal (lam : ℝ) (p : MultiSpeciesRelaxedProfile m) : Prop :=
  ∀ q : MultiSpeciesRelaxedProfile m, p.scalarCost lam ≤ q.scalarCost lam
/-- Defining characterization for `IsMultiSpeciesRelaxedScalarOptimal`. -/
theorem isMultiSpeciesRelaxedScalarOptimal_iff {lam : ℝ} {p : MultiSpeciesRelaxedProfile m} :
    IsMultiSpeciesRelaxedScalarOptimal lam p ↔
      ∀ q : MultiSpeciesRelaxedProfile m, p.scalarCost lam ≤ q.scalarCost lam := by
  exact Iff.rfl

theorem MultiSpeciesRelaxedProfile.drivingInput_intervalIntegrable
    (p : MultiSpeciesRelaxedProfile m) (s : InertSpecies) :
    IntervalIntegrable (p.drivingInput s) volume 0 p.horizon := by
  have hz_meas : AEStronglyMeasurable (fun t => m.ambientPressure (p.z t) - m.w)
      (volume.restrict (Set.Ioc 0 p.horizon)) :=
    (((continuousOn_const.add (continuousOn_const.mul p.z_continuousOn)).sub
      continuousOn_const).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  refine intervalIntegrable_iff.mpr <| Set.uIoc_of_le p.hhorizon ▸ MeasureTheory.Integrable.mono'
    (integrableOn_const (C := m.ambientPressure m.zMax - m.w) (by simp))
    (by convert Finset.aestronglyMeasurable_sum Finset.univ fun g _ =>
          (p.halpha_meas g).aestronglyMeasurable.mul
            ((aestronglyMeasurable_const :
              AEStronglyMeasurable (fun _ => m.speciesFrac s g) _).mul hz_meas)
        ext t; simp [MultiSpeciesRelaxedProfile.drivingInput_def,
          MultiSpeciesModel.inspiredSpecies_def])
    ((ae_restrict_iff' measurableSet_Ioc).mpr ?_)
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp p.halpha_nonneg,
    (ae_restrict_iff' measurableSet_Icc).mp p.halpha_sum] with t hnn hs ht
  have hm := Set.Ioc_subset_Icc_self ht
  rw [MultiSpeciesRelaxedProfile.drivingInput_def, Real.norm_of_nonneg (Finset.sum_nonneg fun g _ =>
    mul_nonneg (hnn hm g) (m.inspiredSpecies_nonneg s g (p.hz_range t hm).1))]
  exact (Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left
    (m.inspiredSpecies_le s (p.hz_range t hm).1 (p.hz_range t hm).2) (hnn hm g)).trans_eq
    (by rw [← Finset.sum_mul, hs hm, one_mul])

theorem MultiSpeciesRelaxedProfile.speciesState_mem_nonnegOrthant
    (p : MultiSpeciesRelaxedProfile m) {t : ℝ} (ht : t ∈ Set.Icc 0 p.horizon) :
    p.speciesState t ∈ ODE.nonnegOrthant (Fin m.n × InertSpecies) := by
  rw [MultiSpeciesRelaxedProfile.speciesState_def]
  refine m.speciesPath_mem_nonnegOrthant ht.1 fun s => (ae_restrict_iff' measurableSet_Icc).mpr ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp p.halpha_nonneg] with u hnn hu
  exact Finset.sum_nonneg fun g _ => mul_nonneg (hnn ⟨hu.1, hu.2.trans ht.2⟩ g)
    (m.inspiredSpecies_nonneg s g (p.hz_range u ⟨hu.1, hu.2.trans ht.2⟩).1)

theorem MultiSpeciesRelaxedProfile.tissueState_mem_nonnegOrthant
    (p : MultiSpeciesRelaxedProfile m) {t : ℝ} (ht : t ∈ Set.Icc 0 p.horizon) :
    p.tissueState t ∈ ODE.nonnegOrthant (Fin m.n) := by
  rw [MultiSpeciesRelaxedProfile.tissueState_def]
  exact m.totalInertPressure_mem_nonnegOrthant (p.speciesState_mem_nonnegOrthant ht)

theorem MultiSpeciesRelaxedProfile.tissueState_mem_reachableBoxMS
    (p : MultiSpeciesRelaxedProfile m) {t : ℝ} (ht : t ∈ Set.Icc 0 p.horizon) :
    p.tissueState t ∈ m.reachableBoxMS := by
  rw [MultiSpeciesRelaxedProfile.tissueState_def, MultiSpeciesRelaxedProfile.speciesState_def]
  have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 p.horizon := by
    rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le p.hhorizon]; exact Set.Icc_subset_Icc_right ht.2
  refine m.totalInertPressure_speciesPath_mem_reachableBoxMS ht.1
    (fun s => (p.drivingInput_intervalIntegrable s).mono_set hsub)
    (fun s => (ae_restrict_iff' measurableSet_Icc).mpr ?_)
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp p.halpha_nonneg,
    (ae_restrict_iff' measurableSet_Icc).mp p.halpha_sum] with u hnn hs hu
  have hum : u ∈ Set.Icc 0 p.horizon := ⟨hu.1, hu.2.trans ht.2⟩
  rw [MultiSpeciesRelaxedProfile.drivingInput_def, qMax_def]
  exact ⟨Finset.sum_nonneg fun g _ => mul_nonneg (hnn hum g)
      (m.inspiredSpecies_nonneg s g (p.hz_range u hum).1),
    (Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left
      (m.inspiredSpecies_le s (p.hz_range u hum).1 (p.hz_range u hum).2)
      (hnn hum g)).trans_eq (by rw [← Finset.sum_mul, hs hum, one_mul])⟩

theorem MultiSpeciesRelaxedProfile.runningPenalty_intervalIntegrable
    (p : MultiSpeciesRelaxedProfile m) :
    IntervalIntegrable (fun t => m.runningPenalty (p.z t) (p.tissueState t))
      volume 0 p.horizon := by
  have hsp : ContinuousOn p.speciesState (Set.Icc 0 p.horizon) := by
    rw [show p.speciesState = m.speciesPath p.drivingInput from funext p.speciesState_def]
    exact Set.uIcc_of_le p.hhorizon ▸ m.speciesPath_continuousOn p.drivingInput_intervalIntegrable
  have hts : ContinuousOn p.tissueState (Set.Icc 0 p.horizon) := by
    rw [show p.tissueState = fun t => m.totalInertPressure (p.speciesState t) from
      funext p.tissueState_def]
    exact m.continuous_totalInertPressure.comp_continuousOn hsp
  exact ms_runningPenalty_intervalIntegrable m p.hhorizon p.z_continuousOn
    (fun t ht => (p.hz_range t ht).1) hts

theorem MultiSpeciesRelaxedProfile.totalRisk_nonneg (p : MultiSpeciesRelaxedProfile m) :
    0 ≤ p.totalRisk := by
  rw [MultiSpeciesRelaxedProfile.totalRisk_def]
  exact add_nonneg (intervalIntegral.integral_nonneg p.hhorizon fun t _ =>
    m.runningPenalty_nonneg (p.z t) (p.tissueState t))
    (m.hpsi_nonneg _ (p.tissueState_mem_nonnegOrthant (Set.right_mem_Icc.mpr p.hhorizon)))

theorem MultiSpeciesRelaxedProfile.horizon_le_scalarCost (p : MultiSpeciesRelaxedProfile m)
    {lam : ℝ} (hlam : 0 ≤ lam) : p.horizon ≤ p.scalarCost lam := by
  rw [MultiSpeciesRelaxedProfile.scalarCost_def]
  exact le_add_of_nonneg_right (mul_nonneg hlam p.totalRisk_nonneg)

end Relaxed

section Embed
variable [MeasurableSpace G] [Fintype G] [DecidableEq G] [MeasurableSingletonClass G]

/-- Embedding of a multi-species pure profile into the multi-species relaxed class. -/
noncomputable def MultiSpeciesPureProfile.toRelaxed (p : MultiSpeciesPureProfile m) :
    MultiSpeciesRelaxedProfile m :=
  ⟨p.toPureProfile.toRelaxed⟩
theorem MultiSpeciesPureProfile.toRelaxed_toRelaxedProfile (p : MultiSpeciesPureProfile m) :
    p.toRelaxed.toRelaxedProfile = p.toPureProfile.toRelaxed := by rfl
theorem MultiSpeciesPureProfile.toRelaxed_toDepthTrajectory (p : MultiSpeciesPureProfile m) :
    p.toRelaxed.toDepthTrajectory = p.toDepthTrajectory := by rfl
@[simp] theorem MultiSpeciesPureProfile.toRelaxed_horizon (p : MultiSpeciesPureProfile m) :
    p.toRelaxed.horizon = p.horizon := by rfl
@[simp] theorem MultiSpeciesPureProfile.toRelaxed_z (p : MultiSpeciesPureProfile m) :
    p.toRelaxed.z = p.z := by rfl
@[simp] theorem MultiSpeciesPureProfile.toRelaxed_alpha (p : MultiSpeciesPureProfile m)
    (t : ℝ) (g : G) : p.toRelaxed.alpha t g = if p.g t = g then 1 else 0 := by rfl
@[simp] theorem MultiSpeciesPureProfile.toRelaxed_drivingInput (p : MultiSpeciesPureProfile m)
    (s : InertSpecies) (t : ℝ) : p.toRelaxed.drivingInput s t = p.drivingInput s t := by
  simp [MultiSpeciesRelaxedProfile.drivingInput_def, MultiSpeciesPureProfile.drivingInput_def,
    MultiSpeciesPureProfile.toRelaxed]
@[simp] theorem MultiSpeciesPureProfile.toRelaxed_speciesState (p : MultiSpeciesPureProfile m)
    (t : ℝ) : p.toRelaxed.speciesState t = p.speciesState t := by
  rw [MultiSpeciesRelaxedProfile.speciesState_def, MultiSpeciesPureProfile.speciesState_def]
  congr 1; funext s u; exact p.toRelaxed_drivingInput s u
@[simp] theorem MultiSpeciesPureProfile.toRelaxed_tissueState (p : MultiSpeciesPureProfile m)
    (t : ℝ) : p.toRelaxed.tissueState t = p.tissueState t := by
  rw [MultiSpeciesRelaxedProfile.tissueState_def, MultiSpeciesPureProfile.tissueState_def,
    p.toRelaxed_speciesState]
@[simp] theorem MultiSpeciesPureProfile.toRelaxed_totalRisk (p : MultiSpeciesPureProfile m) :
    p.toRelaxed.totalRisk = p.totalRisk := by
  simp only [MultiSpeciesRelaxedProfile.totalRisk_def, MultiSpeciesPureProfile.totalRisk_def,
    MultiSpeciesPureProfile.toRelaxed_tissueState]
  rfl
@[simp] theorem MultiSpeciesPureProfile.toRelaxed_scalarCost (p : MultiSpeciesPureProfile m)
    (lam : ℝ) : p.toRelaxed.scalarCost lam = p.scalarCost lam := by
  simp only [MultiSpeciesRelaxedProfile.scalarCost_def, MultiSpeciesPureProfile.scalarCost_def,
    MultiSpeciesPureProfile.toRelaxed_totalRisk]
  rfl

end Embed

/-- A finite segmented pure profile in the multi-species model (constant-depth holds and max-rate
ascents with piecewise-constant pure gas on each open segment, without requiring an aggregate
gas envelope selector) (`prop:multi-structure`, `lem:bangbang`). -/
def MultiSpeciesIsSegmentedProfile [MeasurableSpace G] (p : MultiSpeciesPureProfile m) : Prop :=
  ∃ (M : ℕ) (t : Fin (M + 1) → ℝ),
    Monotone t ∧ t 0 = 0 ∧ t (Fin.last M) = p.horizon ∧
    ∀ j : Fin M,
      ((∀ s ∈ Set.Icc (t j.castSucc) (t j.succ), p.z s = p.z (t j.castSucc)) ∨
        (∀ s ∈ Set.Icc (t j.castSucc) (t j.succ),
          p.z s = p.z (t j.castSucc) - m.zDotMax * (s - t j.castSucc))) ∧
      ∃ g : G, ∀ s ∈ Set.Ioo (t j.castSucc) (t j.succ), p.g s = g

/-- Defining characterization for `MultiSpeciesIsSegmentedProfile`. -/
theorem multiSpeciesIsSegmentedProfile_def [MeasurableSpace G] (p : MultiSpeciesPureProfile m) :
    MultiSpeciesIsSegmentedProfile p ↔
      ∃ (M : ℕ) (t : Fin (M + 1) → ℝ),
        Monotone t ∧ t 0 = 0 ∧ t (Fin.last M) = p.horizon ∧
        ∀ j : Fin M,
          ((∀ s ∈ Set.Icc (t j.castSucc) (t j.succ), p.z s = p.z (t j.castSucc)) ∨
            (∀ s ∈ Set.Icc (t j.castSucc) (t j.succ),
              p.z s = p.z (t j.castSucc) - m.zDotMax * (s - t j.castSucc))) ∧
          ∃ g : G, ∀ s ∈ Set.Ioo (t j.castSucc) (t j.succ), p.g s = g := by exact Iff.rfl

/-- A grid-staged multi-species pure profile whose positive-duration holds lie on `Zgrid` and at or
above `m.zExit`, with `0, m.zExit ∈ Zgrid` and piecewise-constant pure gas (`lem:grid`). -/
def MultiSpeciesIsGridStagedProfile [MeasurableSpace G] (Zgrid : Finset ℝ)
    (p : MultiSpeciesPureProfile m) : Prop :=
  (0 : ℝ) ∈ Zgrid ∧ m.zExit ∈ Zgrid ∧
  ∃ (M : ℕ) (t : Fin (M + 1) → ℝ),
    Monotone t ∧ t 0 = 0 ∧ t (Fin.last M) = p.horizon ∧
    ∀ j : Fin M,
      (((∀ s ∈ Set.Icc (t j.castSucc) (t j.succ), p.z s = p.z (t j.castSucc)) ∧
          (t j.castSucc < t j.succ →
            p.z (t j.castSucc) ∈ Zgrid ∧ m.zExit ≤ p.z (t j.castSucc))) ∨
        (∀ s ∈ Set.Icc (t j.castSucc) (t j.succ),
          p.z s = p.z (t j.castSucc) - m.zDotMax * (s - t j.castSucc))) ∧
      ∃ g : G, ∀ s ∈ Set.Ioo (t j.castSucc) (t j.succ), p.g s = g

/-- Defining characterization for `MultiSpeciesIsGridStagedProfile`. -/
theorem multiSpeciesIsGridStagedProfile_def [MeasurableSpace G] (Zgrid : Finset ℝ)
    (p : MultiSpeciesPureProfile m) :
    MultiSpeciesIsGridStagedProfile Zgrid p ↔
      (0 : ℝ) ∈ Zgrid ∧ m.zExit ∈ Zgrid ∧
      ∃ (M : ℕ) (t : Fin (M + 1) → ℝ),
        Monotone t ∧ t 0 = 0 ∧ t (Fin.last M) = p.horizon ∧
        ∀ j : Fin M,
          (((∀ s ∈ Set.Icc (t j.castSucc) (t j.succ), p.z s = p.z (t j.castSucc)) ∧
              (t j.castSucc < t j.succ →
                p.z (t j.castSucc) ∈ Zgrid ∧ m.zExit ≤ p.z (t j.castSucc))) ∨
            (∀ s ∈ Set.Icc (t j.castSucc) (t j.succ),
              p.z s = p.z (t j.castSucc) - m.zDotMax * (s - t j.castSucc))) ∧
          ∃ g : G, ∀ s ∈ Set.Ioo (t j.castSucc) (t j.succ), p.g s = g := by exact Iff.rfl

theorem MultiSpeciesIsGridStagedProfile.isSegmented [MeasurableSpace G]
    {Zgrid : Finset ℝ} {p : MultiSpeciesPureProfile m}
    (hp : MultiSpeciesIsGridStagedProfile Zgrid p) : MultiSpeciesIsSegmentedProfile p :=
  let ⟨_, _, M, t, hm, h0, hM, hseg⟩ := hp
  ⟨M, t, hm, h0, hM, fun j => ⟨(hseg j).1.imp And.left id, (hseg j).2⟩⟩

theorem MultiSpeciesIsSegmentedProfile.ae_deriv_mem_bangbang [MeasurableSpace G]
    {p : MultiSpeciesPureProfile m} (hp : MultiSpeciesIsSegmentedProfile p) :
    ∀ᵐ t ∂volume.restrict (Set.Icc 0 p.horizon), deriv p.z t ∈ ({0, -m.zDotMax} : Set ℝ) := by
  classical
  rcases hp with ⟨M, t, _, ht0, htM, hseg⟩
  have hknot : ∀ᵐ s : ℝ, s ∉ (Finset.univ.image t : Finset ℝ) := by
    rw [ae_iff]
    exact ((Finset.univ.image t).finite_toSet.subset fun _ h => not_not.mp h).measure_zero volume
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hknot] with s hs_not hs_Icc
  have hsT : s < t (Fin.last M) := lt_of_le_of_ne (htM.symm ▸ hs_Icc.2) fun h =>
    hs_not (Finset.mem_image.mpr ⟨Fin.last M, Finset.mem_univ _, h.symm⟩)
  obtain ⟨j, hj_lo, hj_hi⟩ := fin_interval_of_mem (ht0.symm ▸ hs_Icc.1) hsT
  have hj_lo' : t j.castSucc < s := lt_of_le_of_ne hj_lo fun h =>
    hs_not (Finset.mem_image.mpr ⟨j.castSucc, Finset.mem_univ _, h⟩)
  rcases (hseg j).1 with hhold | htrans
  · have hd : HasDerivAt p.z 0 s :=
      (hasDerivAt_const s (p.z (t j.castSucc))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hj_lo' hj_hi) fun u hu =>
          hhold u ⟨hu.1.le, hu.2.le⟩)
    rw [hd.deriv]; exact Set.mem_insert _ _
  · have hd : HasDerivAt p.z (-m.zDotMax) s :=
      ((hasDerivAt_const s (p.z (t j.castSucc))).sub
        (((hasDerivAt_id' s).sub_const (t j.castSucc)).const_mul m.zDotMax)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioo_mem_nhds hj_lo' hj_hi) fun u hu =>
            htrans u ⟨hu.1.le, hu.2.le⟩)
        |>.congr_deriv (by ring)
    rw [hd.deriv]; exact Set.mem_insert_of_mem 0 (Set.mem_singleton _)

end Profiles
end MultiSpeciesDefs

/-! ## Shared `L¹`/Lipschitz Bounds and Piecewise Trajectory Builder -/

section SharedHelpers

/-- Euclidean norm of a difference is bounded by the coordinatewise `L¹` sum. -/
theorem ms_norm_sub_le_sum_abs {n : ℕ} (P Q : EuclideanSpace ℝ (Fin n)) :
    ‖P - Q‖ ≤ ∑ i : Fin n, |P i - Q i| := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
  refine (Real.sqrt_le_sqrt ((Finset.sum_sq_le_sq_sum_of_nonneg (f := fun i => |P i - Q i|)
    fun _ _ => abs_nonneg _).trans_eq' (Finset.sum_congr rfl fun i _ => by
      rw [PiLp.sub_apply, sq_abs]))).trans_eq ?_
  exact Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- Glue `AntitoneOn` and `LipschitzOnWith` across adjacent intervals `[a, b]` and `[b, c]`. -/
theorem ms_glue_antitone_lip {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) {L : ℝ} (hL : 0 ≤ L)
    {f : ℝ → ℝ} (ha : AntitoneOn f (Set.Icc a b)) (hb : AntitoneOn f (Set.Icc b c))
    (hla : LipschitzOnWith L.toNNReal f (Set.Icc a b))
    (hlb : LipschitzOnWith L.toNNReal f (Set.Icc b c)) :
    AntitoneOn f (Set.Icc a c) ∧ LipschitzOnWith L.toNNReal f (Set.Icc a c) := by
  refine ⟨fun x hx y hy hxy => ?_, lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy => ?_⟩
  · rcases le_total y b with hyb | hby; · exact ha ⟨hx.1, hxy.trans hyb⟩ ⟨hy.1, hyb⟩ hxy
    · rcases le_total x b with hxb | hbx
      exacts [(hb ⟨le_rfl, hbc⟩ ⟨hby, hy.2⟩ hby).trans (ha ⟨hx.1, hxb⟩ ⟨hab, le_rfl⟩ hxb),
        hb ⟨hbx, hx.2⟩ ⟨hby, hy.2⟩ hxy]
  · rw [lipschitzOnWith_iff_dist_le_mul] at hla hlb
    wlog hxy : x ≤ y generalizing x y
    · rw [dist_comm, dist_comm x y]; exact this y hy x hx (le_of_not_ge hxy)
    rcases le_total y b with hyb | hby; · exact hla x ⟨hx.1, hxy.trans hyb⟩ y ⟨hy.1, hyb⟩
    rcases le_total x b with hxb | hbx
    · have h1 := hla x ⟨hx.1, hxb⟩ b ⟨hab, le_rfl⟩; have h2 := hlb b ⟨le_rfl, hbc⟩ y ⟨hby, hy.2⟩
      simp only [Real.dist_eq, Real.coe_toNNReal _ hL] at h1 h2 ⊢
      rw [abs_sub_comm x b, abs_of_nonneg (sub_nonneg.mpr hxb)] at h1
      rw [abs_sub_comm b y, abs_of_nonneg (sub_nonneg.mpr hby)] at h2
      rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact (abs_sub_le (f x) (f b) (f y)).trans (by linarith)
    · exact hlb x ⟨hbx, hx.2⟩ y ⟨hby, hy.2⟩

variable {G : Type*} (m : MultiSpeciesModel G)

/-- Sum of all per-(compartment, species) uptake/washout rates in `m`. -/
noncomputable def kSumMS : ℝ :=
  ∑ p : Fin m.n × InertSpecies, m.rateSpecies p.1 p.2

/-- Defining equality for `kSumMS`. -/
theorem kSumMS_def : kSumMS m = ∑ p : Fin m.n × InertSpecies, m.rateSpecies p.1 p.2 := by rfl

/-- Nonnegativity of `kSumMS`. -/
theorem kSumMS_nonneg : 0 ≤ kSumMS m :=
  Finset.sum_nonneg fun p _ => (m.rateSpecies_pos p.1 p.2).le

/-- Coordinatewise `L¹` bound on total inert pressure from species-input `L¹` discrepancy. -/
theorem ms_tissueState_l1_le_L1 {q₁ q₂ : InertSpecies → ℝ → ℝ} {T t : ℝ}
    (ht : t ∈ Set.Icc 0 T) (hq₁ : ∀ s, IntervalIntegrable (q₁ s) volume 0 T)
    (hq₂ : ∀ s, IntervalIntegrable (q₂ s) volume 0 T) :
    ∑ i : Fin m.n,
      |m.totalInertPressure (m.speciesPath q₁ t) i -
        m.totalInertPressure (m.speciesPath q₂ t) i| ≤
    kSumMS m * ∑ s : InertSpecies, ∫ u in (0 : ℝ)..T, |q₁ s u - q₂ s u| := by
  have hT_nn : 0 ≤ T := ht.1.trans ht.2
  have hsub_t := Set.uIcc_of_le hT_nn ▸ Set.uIcc_of_le ht.1 ▸ Set.Icc_subset_Icc_right ht.2
  have h1 : ∑ i : Fin m.n,
      |m.totalInertPressure (m.speciesPath q₁ t) i -
        m.totalInertPressure (m.speciesPath q₂ t) i| ≤
      ∑ p : Fin m.n × InertSpecies, |m.speciesPath q₁ t p - m.speciesPath q₂ t p| := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [m.totalInertPressure_apply, m.totalInertPressure_apply, ← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  have h2 : ∀ p : Fin m.n × InertSpecies,
      |m.speciesPath q₁ t p - m.speciesPath q₂ t p| ≤
        m.rateSpecies p.1 p.2 * ∑ s : InertSpecies, ∫ u in (0 : ℝ)..T, |q₁ s u - q₂ s u| := by
    intro p
    have hk := m.rateSpecies_pos p.1 p.2
    have he_c : ContinuousOn (fun u => Real.exp (-m.rateSpecies p.1 p.2 * (t - u)))
        (Set.uIcc 0 t) :=
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
    have hdiff : m.speciesPath q₁ t p - m.speciesPath q₂ t p = m.rateSpecies p.1 p.2 *
        ∫ u in (0 : ℝ)..t, Real.exp (-m.rateSpecies p.1 p.2 * (t - u)) *
          (q₁ p.2 u - q₂ p.2 u) := by
      rw [m.speciesPath_apply, m.speciesPath_apply, tissueCoord_val, tissueCoord_val,
        ← show (fun u => Real.exp (-m.rateSpecies p.1 p.2 * (t - u)) * q₁ p.2 u -
          Real.exp (-m.rateSpecies p.1 p.2 * (t - u)) * q₂ p.2 u) = fun u =>
          Real.exp (-m.rateSpecies p.1 p.2 * (t - u)) * (q₁ p.2 u - q₂ p.2 u) from
          funext fun _ => by ring,
        intervalIntegral.integral_sub (((hq₁ p.2).mono_set hsub_t).continuousOn_mul he_c)
          (((hq₂ p.2).mono_set hsub_t).continuousOn_mul he_c)]
      ring
    rw [hdiff, abs_mul, abs_of_pos hk]
    refine mul_le_mul_of_nonneg_left ?_ hk.le
    rw [← Real.norm_eq_abs]
    have hint := ((hq₁ p.2).sub (hq₂ p.2)).norm
    refine (intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_ (hint.mono_set hsub_t)).trans ?_
    · filter_upwards with u hu; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith [hk, hu.2]))
    · have hsum := intervalIntegral.integral_add_adjacent_intervals (hint.mono_set hsub_t)
        (hint.mono_set (Set.uIcc_of_le hT_nn ▸ Set.uIcc_of_le ht.2 ▸
          Set.Icc_subset_Icc_left ht.1))
      have hnn : 0 ≤ ∫ u in t..T, |q₁ p.2 u - q₂ p.2 u| :=
        intervalIntegral.integral_nonneg ht.2 fun _ _ => abs_nonneg _
      simp_rw [Real.norm_eq_abs] at hsum ⊢
      have hle_T : ∫ u in (0 : ℝ)..T, |q₁ p.2 u - q₂ p.2 u| ≤
          ∑ s : InertSpecies, ∫ u in (0 : ℝ)..T, |q₁ s u - q₂ s u| :=
        Finset.single_le_sum (f := fun s => ∫ u in (0 : ℝ)..T, |q₁ s u - q₂ s u|)
          (fun s _ => intervalIntegral.integral_nonneg hT_nn fun _ _ => abs_nonneg _)
          (Finset.mem_univ p.2)
      linarith
  refine h1.trans ((Finset.sum_le_sum fun p _ => h2 p).trans_eq ?_)
  rw [← Finset.sum_mul, ← kSumMS_def]

/-- Uniform Lipschitz constants for `runningPenalty` on `[0, zMax] × reachableBoxMS`. -/
theorem ms_runningPenalty_lipschitz_box :
    ∃ Lz Lr : ℝ, 0 ≤ Lz ∧ 0 ≤ Lr ∧
      (∀ z ∈ Set.Icc 0 m.zMax, ∀ P ∈ m.reachableBoxMS, ∀ Q ∈ m.reachableBoxMS,
        |m.runningPenalty z P - m.runningPenalty z Q| ≤ Lr * ∑ i : Fin m.n, |P i - Q i|) ∧
      (∀ z₁ ∈ Set.Icc 0 m.zMax, ∀ z₂ ∈ Set.Icc 0 m.zMax, ∀ P ∈ m.reachableBoxMS,
        |m.runningPenalty z₁ P - m.runningPenalty z₂ P| ≤ Lz * |z₁ - z₂|) := by
  classical
  have hphi_box : ∀ i : Fin m.n, ∃ K : ℝ≥0,
      LipschitzOnWith K (m.phi i) (Set.Icc 0 (m.pBarMS / m.a i)) := fun i =>
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc
      ((m.hphi_lip i).mono fun _ hx => hx.1)
  choose Kphi hKphi using hphi_box
  let Lr_i : Fin m.n → ℝ := fun i => (Kphi i : ℝ) / m.a i
  let Lz_i : Fin m.n → ℝ := fun i =>
    (Kphi i : ℝ) * (m.pBarMS * m.b i * m.gamma / m.a i ^ 2)
  let Lr : ℝ := ∑ i : Fin m.n, Lr_i i
  let Lz : ℝ := ∑ i : Fin m.n, Lz_i i
  have hLr_nn : 0 ≤ Lr := Finset.sum_nonneg fun i _ =>
    div_nonneg (Kphi i).coe_nonneg (m.ha_pos i).le
  have hLr_ge : ∀ i : Fin m.n, Lr_i i ≤ Lr := fun i =>
    Finset.single_le_sum (fun j _ => div_nonneg (Kphi j).coe_nonneg (m.ha_pos j).le)
      (Finset.mem_univ i)
  have hLz_nn : 0 ≤ Lz := Finset.sum_nonneg fun i _ =>
    mul_nonneg (Kphi i).coe_nonneg (div_nonneg (mul_nonneg (mul_nonneg m.pBarMS_nonneg
      (m.hb_pos i).le) m.hgamma.le) (sq_nonneg _))
  have hS_mem : ∀ (i : Fin m.n) {z p : ℝ}, 0 ≤ z → 0 ≤ p → p ≤ m.pBarMS →
      m.normOversat i z p ∈ Set.Icc 0 (m.pBarMS / m.a i) := fun i {z p} hz hp0 hpR => by
    refine ⟨m.normOversat_nonneg i z p, ?_⟩
    rw [normOversat_val]
    refine max_le (div_nonneg m.pBarMS_nonneg (m.ha_pos i).le) ?_
    have ha : 0 < m.a i := m.ha_pos i
    have hM := m.a_le_ceiling i hz
    exact (div_le_div_of_nonneg_right (by linarith) (ha.trans_le hM).le).trans
      (div_le_div_of_nonneg_left m.pBarMS_nonneg ha hM)
  refine ⟨Lz, Lr, hLz_nn, hLr_nn, ?_, ?_⟩
  · intro z hz P hP Q hQ
    rw [m.mem_reachableBoxMS_iff] at hP hQ
    rw [runningPenalty_val, runningPenalty_val, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have hlip := (hKphi i).dist_le_mul (m.normOversat i z (P i))
      (hS_mem i hz.1 (hP i).1 (hP i).2) (m.normOversat i z (Q i))
      (hS_mem i hz.1 (hQ i).1 (hQ i).2)
    rw [Real.dist_eq, Real.dist_eq] at hlip
    have hS_lip : |m.normOversat i z (P i) - m.normOversat i z (Q i)| ≤
        |P i - Q i| / m.a i := by
      rw [normOversat_val, normOversat_val]
      have hmax : |max 0 ((P i - m.ceiling i z) / m.ceiling i z) -
          max 0 ((Q i - m.ceiling i z) / m.ceiling i z)| ≤
          |(P i - m.ceiling i z) / m.ceiling i z -
            (Q i - m.ceiling i z) / m.ceiling i z| :=
        (abs_max_sub_max_le_max 0 _ 0 _).trans_eq (by simp)
      refine hmax.trans ?_
      have hM : m.a i ≤ m.ceiling i z := m.a_le_ceiling i hz.1
      have hM_pos : 0 < m.ceiling i z := (m.ha_pos i).trans_le hM
      rw [show (P i - m.ceiling i z) / m.ceiling i z - (Q i - m.ceiling i z) / m.ceiling i z =
        (P i - Q i) / m.ceiling i z by ring, abs_div, abs_of_pos hM_pos]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (m.ha_pos i) hM
    calc |m.phi i (m.normOversat i z (P i)) - m.phi i (m.normOversat i z (Q i))|
        ≤ (Kphi i : ℝ) * (|P i - Q i| / m.a i) :=
          hlip.trans (mul_le_mul_of_nonneg_left hS_lip (Kphi i).coe_nonneg)
      _ = Lr_i i * |P i - Q i| := by dsimp only [Lr_i]; ring
      _ ≤ Lr * |P i - Q i| := mul_le_mul_of_nonneg_right (hLr_ge i) (abs_nonneg _)
  · intro z₁ hz₁ z₂ hz₂ P hP
    rw [m.mem_reachableBoxMS_iff] at hP
    rw [runningPenalty_val, runningPenalty_val, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have hlip := (hKphi i).dist_le_mul (m.normOversat i z₁ (P i))
      (hS_mem i hz₁.1 (hP i).1 (hP i).2) (m.normOversat i z₂ (P i))
      (hS_mem i hz₂.1 (hP i).1 (hP i).2)
    rw [Real.dist_eq, Real.dist_eq] at hlip
    have hS_lip : |m.normOversat i z₁ (P i) - m.normOversat i z₂ (P i)| ≤
        m.pBarMS * m.b i * m.gamma / m.a i ^ 2 * |z₁ - z₂| := by
      rw [normOversat_val, normOversat_val]
      have hmax : |max 0 ((P i - m.ceiling i z₁) / m.ceiling i z₁) -
          max 0 ((P i - m.ceiling i z₂) / m.ceiling i z₂)| ≤
          |(P i - m.ceiling i z₁) / m.ceiling i z₁ -
            (P i - m.ceiling i z₂) / m.ceiling i z₂| :=
        (abs_max_sub_max_le_max 0 _ 0 _).trans_eq (by simp)
      refine hmax.trans ?_
      have hM1 : m.a i ≤ m.ceiling i z₁ := m.a_le_ceiling i hz₁.1
      have hM2 : m.a i ≤ m.ceiling i z₂ := m.a_le_ceiling i hz₂.1
      have hM1_pos : 0 < m.ceiling i z₁ := (m.ha_pos i).trans_le hM1
      have hM2_pos : 0 < m.ceiling i z₂ := (m.ha_pos i).trans_le hM2
      have hceil_diff : m.ceiling i z₂ - m.ceiling i z₁ = m.b i * m.gamma * (z₂ - z₁) := by
        rw [ceiling_val, ceiling_val, ambientPressure_val, ambientPressure_val]; ring
      have heq : (P i - m.ceiling i z₁) / m.ceiling i z₁ -
          (P i - m.ceiling i z₂) / m.ceiling i z₂ =
          P i * (m.b i * m.gamma * (z₂ - z₁)) / (m.ceiling i z₁ * m.ceiling i z₂) := by
        rw [← hceil_diff]; field_simp [hM1_pos.ne', hM2_pos.ne']; ring
      rw [heq, abs_div, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hP i).1,
        abs_of_pos (m.hb_pos i), abs_of_pos m.hgamma, abs_of_pos (mul_pos hM1_pos hM2_pos),
        abs_sub_comm z₂ z₁]
      have hnum : P i * (m.b i * m.gamma * |z₁ - z₂|) ≤
          m.pBarMS * (m.b i * m.gamma * |z₁ - z₂|) :=
        mul_le_mul_of_nonneg_right (hP i).2
          (mul_nonneg (mul_nonneg (m.hb_pos i).le m.hgamma.le) (abs_nonneg _))
      have hden : m.a i ^ 2 ≤ m.ceiling i z₁ * m.ceiling i z₂ := by
        rw [sq]; exact mul_le_mul hM1 hM2 (m.ha_pos i).le hM1_pos.le
      exact (div_le_div_of_nonneg_right hnum (mul_pos hM1_pos hM2_pos).le).trans
        ((div_le_div_of_nonneg_left (mul_nonneg m.pBarMS_nonneg (mul_nonneg
          (mul_nonneg (m.hb_pos i).le m.hgamma.le) (abs_nonneg _)))
          (sq_pos_of_pos (m.ha_pos i)) hden).trans_eq (by ring))
    calc |m.phi i (m.normOversat i z₁ (P i)) - m.phi i (m.normOversat i z₂ (P i))|
        ≤ (Kphi i : ℝ) * (m.pBarMS * m.b i * m.gamma / m.a i ^ 2 * |z₁ - z₂|) :=
          hlip.trans (mul_le_mul_of_nonneg_left hS_lip (Kphi i).coe_nonneg)
      _ = Lz_i i * |z₁ - z₂| := by dsimp only [Lz_i]; ring

/-- Uniform `L¹`-Lipschitz constant for `psi` on `reachableBoxMS`. -/
theorem ms_psi_lipschitz_box :
    ∃ Lpsi : ℝ, 0 ≤ Lpsi ∧
      ∀ P ∈ m.reachableBoxMS, ∀ Q ∈ m.reachableBoxMS,
        |m.psi P - m.psi Q| ≤ Lpsi * ∑ i : Fin m.n, |P i - Q i| := by
  obtain ⟨Kpsi, hKpsi⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    m.isCompact_reachableBoxMS (m.hpsi_lip.mono m.reachableBoxMS_subset_nonnegOrthant)
  refine ⟨(Kpsi : ℝ), Kpsi.coe_nonneg, fun P hP Q hQ => ?_⟩
  have hdist := hKpsi.dist_le_mul P hP Q hQ
  rw [Real.dist_eq, dist_eq_norm] at hdist
  exact hdist.trans (mul_le_mul_of_nonneg_left (ms_norm_sub_le_sum_abs P Q) Kpsi.coe_nonneg)

/-- Total risk difference bound from uniform bounds on depth and `L¹` tissue state distance. -/
theorem ms_risk_diff_le_of_sup_dist {T Lz Lr Lpsi δz δP : ℝ}
    (hT : 0 ≤ T) (hLz_nn : 0 ≤ Lz) (hLr_nn : 0 ≤ Lr) (hLpsi_nn : 0 ≤ Lpsi)
    (hLz : ∀ z₁ ∈ Set.Icc 0 m.zMax, ∀ z₂ ∈ Set.Icc 0 m.zMax, ∀ P ∈ m.reachableBoxMS,
      |m.runningPenalty z₁ P - m.runningPenalty z₂ P| ≤ Lz * |z₁ - z₂|)
    (hLr : ∀ z ∈ Set.Icc 0 m.zMax, ∀ P ∈ m.reachableBoxMS, ∀ Q ∈ m.reachableBoxMS,
      |m.runningPenalty z P - m.runningPenalty z Q| ≤ Lr * ∑ i : Fin m.n, |P i - Q i|)
    (hLpsi : ∀ P ∈ m.reachableBoxMS, ∀ Q ∈ m.reachableBoxMS,
      |m.psi P - m.psi Q| ≤ Lpsi * ∑ i : Fin m.n, |P i - Q i|)
    {z₁ z₂ : ℝ → ℝ} {P₁ P₂ : ℝ → EuclideanSpace ℝ (Fin m.n)}
    (hz₁ : ∀ t ∈ Set.Icc 0 T, z₁ t ∈ Set.Icc 0 m.zMax)
    (hz₂ : ∀ t ∈ Set.Icc 0 T, z₂ t ∈ Set.Icc 0 m.zMax)
    (hP₁ : ∀ t ∈ Set.Icc 0 T, P₁ t ∈ m.reachableBoxMS)
    (hP₂ : ∀ t ∈ Set.Icc 0 T, P₂ t ∈ m.reachableBoxMS)
    (hi₁ : IntervalIntegrable (fun t => m.runningPenalty (z₁ t) (P₁ t)) volume 0 T)
    (hi₂ : IntervalIntegrable (fun t => m.runningPenalty (z₂ t) (P₂ t)) volume 0 T)
    (hdz : ∀ t ∈ Set.Icc 0 T, |z₁ t - z₂ t| ≤ δz)
    (hdP : ∀ t ∈ Set.Icc 0 T, ∑ i : Fin m.n, |P₁ t i - P₂ t i| ≤ δP) :
    |((∫ t in (0 : ℝ)..T, m.runningPenalty (z₁ t) (P₁ t)) + m.psi (P₁ T)) -
      ((∫ t in (0 : ℝ)..T, m.runningPenalty (z₂ t) (P₂ t)) + m.psi (P₂ T))| ≤
      T * (Lz * δz + Lr * δP) + Lpsi * δP := by
  have hrun : |∫ t in (0 : ℝ)..T, (m.runningPenalty (z₁ t) (P₁ t) -
      m.runningPenalty (z₂ t) (P₂ t))| ≤ T * (Lz * δz + Lr * δP) := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_).trans_eq
      (by rw [sub_zero, abs_of_nonneg hT, mul_comm])
    have hm : t ∈ Set.Icc 0 T := Set.Ioc_subset_Icc_self (Set.uIoc_of_le hT ▸ ht)
    rw [Real.norm_eq_abs]
    have h1 := hLz (z₁ t) (hz₁ t hm) (z₂ t) (hz₂ t hm) (P₁ t) (hP₁ t hm)
    have h2 := hLr (z₂ t) (hz₂ t hm) (P₁ t) (hP₁ t hm) (P₂ t) (hP₂ t hm)
    exact (abs_sub_le _ (m.runningPenalty (z₂ t) (P₁ t)) _).trans (by
      linarith [mul_le_mul_of_nonneg_left (hdz t hm) hLz_nn,
        mul_le_mul_of_nonneg_left (hdP t hm) hLr_nn])
  have hterm : |m.psi (P₁ T) - m.psi (P₂ T)| ≤ Lpsi * δP :=
    (hLpsi (P₁ T) (hP₁ T ⟨hT, le_rfl⟩) (P₂ T) (hP₂ T ⟨hT, le_rfl⟩)).trans
      (mul_le_mul_of_nonneg_left (hdP T ⟨hT, le_rfl⟩) hLpsi_nn)
  rw [show (∫ t in (0 : ℝ)..T, m.runningPenalty (z₁ t) (P₁ t)) + m.psi (P₁ T) -
      ((∫ t in (0 : ℝ)..T, m.runningPenalty (z₂ t) (P₂ t)) + m.psi (P₂ T)) =
      (∫ t in (0 : ℝ)..T, (m.runningPenalty (z₁ t) (P₁ t) - m.runningPenalty (z₂ t) (P₂ t))) +
        (m.psi (P₁ T) - m.psi (P₂ T)) by rw [intervalIntegral.integral_sub hi₁ hi₂]; ring]
  exact (abs_add_le _ _).trans (add_le_add hrun hterm)

/-- Build an admissible `DepthTrajectory` from piecewise constant-hold / max-rate-ascent knots. -/
theorem ms_pwTrajectory {M : ℕ} {T : ℝ} (hT : 0 ≤ T) {t' z' : Fin (M + 1) → ℝ}
    (ht'_mono : Monotone t') (ht'0 : t' 0 = 0) (ht'M : t' (Fin.last M) = T)
    (hz'0 : z' 0 = m.zStart) (hz'M : z' (Fin.last M) = 0)
    (hz'_range : ∀ k, z' k ∈ Set.Icc 0 m.zMax) (isHold : Fin M → Prop) [DecidablePred isHold]
    (hhold_spec : ∀ j : Fin M, isHold j → z' j.succ = z' j.castSucc ∧
      (t' j.castSucc < t' j.succ → m.zExit ≤ z' j.castSucc))
    (htrans_spec : ∀ j : Fin M, ¬isHold j →
      z' j.castSucc - z' j.succ = m.zDotMax * (t' j.succ - t' j.castSucc)) :
    ∃ traj : DepthTrajectory m.toDecompressionModel 0, traj.horizon = T ∧
      ∀ j : Fin M, ∀ s ∈ Set.Icc (t' j.castSucc) (t' j.succ), traj.z s =
        if isHold j then z' j.castSucc else z' j.castSucc - m.zDotMax * (s - t' j.castSucc) := by
  classical
  let segFun : Fin M → ℝ → ℝ := fun j s =>
    if isHold j then z' j.castSucc else z' j.castSucc - m.zDotMax * (s - t' j.castSucc)
  have hseg_end : ∀ j : Fin M, segFun j (t' j.castSucc) = z' j.castSucc ∧
      segFun j (t' j.succ) = z' j.succ := fun j => by
    dsimp only [segFun]; split_ifs with hj
    exacts [⟨rfl, (hhold_spec j hj).1.symm⟩, ⟨by ring, by linarith [htrans_spec j hj]⟩]
  have hz_const_eq : ∀ {a b : Fin (M + 1)}, a ≤ b → t' a = t' b → z' a = z' b := by
    have hrun : ∀ d (a b : Fin (M + 1)), b.1 - a.1 = d → a ≤ b → t' a = t' b → z' a = z' b := by
      intro d; induction d with
      | zero => intro a b _ _ _; obtain rfl : a = b := Fin.ext (by omega); rfl
      | succ d ih =>
        intro a b hd hab hteq; have hlt : a.1 < b.1 := by omega
        let j : Fin M := ⟨a.1, by omega⟩; have hj_le : j.succ ≤ b := Fin.le_def.mpr hlt
        have hj_eq : t' j.castSucc = t' j.succ :=
          le_antisymm (ht'_mono (Fin.castSucc_le_succ j)) ((ht'_mono hj_le).trans_eq hteq.symm)
        have hstep : z' j.castSucc = z' j.succ := by
          by_cases hjh : isHold j; · exact (hhold_spec j hjh).1.symm
          · have := htrans_spec j hjh; rw [← hj_eq, sub_self, mul_zero] at this; linarith
        exact hstep.trans (ih j.succ b (by rw [Fin.val_succ]; dsimp [j]; omega) hj_le
          (le_antisymm (ht'_mono hj_le) (hteq.symm.trans_le (ht'_mono (Fin.castSucc_le_succ j)))))
    exact fun {a b} => hrun (b.1 - a.1) a b rfl
  let pwZ : ℝ → ℝ := fun s => if s ≤ 0 then m.zStart else if T ≤ s then 0
    else let S := Finset.univ.filter fun i : Fin (M + 1) => t' i ≤ s
      if hS : S.Nonempty then if hi : (S.max' hS).1 < M then segFun ⟨(S.max' hS).1, hi⟩ s else 0
      else 0
  have hpw0 : pwZ 0 = m.zStart := by simp [pwZ]
  have hpwT : pwZ T = 0 := by
    rcases hT.eq_or_lt with rfl | hTpos
    · rw [hpw0, ← hz'0, ← hz'M]; exact hz_const_eq (Fin.zero_le _) (ht'0.trans ht'M.symm)
    · dsimp only [pwZ]; split_ifs <;> linarith
  have hpw_seg : ∀ j : Fin M, ∀ s ∈ Set.Icc (t' j.castSucc) (t' j.succ), pwZ s = segFun j s :=
    fun j s hs => by
      rcases le_or_gt s 0 with hs0 | hs0_gt
      · obtain rfl : s = 0 :=
          le_antisymm hs0 ((ht'0 ▸ ht'_mono (Fin.zero_le j.castSucc)).trans hs.1)
        have hteq : t' 0 = t' j.castSucc := le_antisymm (ht'_mono (Fin.zero_le _)) (ht'0 ▸ hs.1)
        rw [hpw0, show (0 : ℝ) = t' j.castSucc from ht'0.symm.trans hteq, (hseg_end j).1,
          ← hz_const_eq (Fin.zero_le _) hteq, hz'0]
      · rcases le_or_gt T s with hsT | hsT_lt
        · have hs_eq : s = T :=
            le_antisymm (hs.2.trans ((ht'_mono (Fin.le_last j.succ)).trans_eq ht'M)) hsT
          have hteq : t' j.succ = t' (Fin.last M) :=
            le_antisymm (ht'_mono (Fin.le_last _)) (ht'M ▸ hs_eq ▸ hs.2)
          rw [hs_eq, hpwT, show T = t' j.succ from ht'M.symm.trans hteq.symm, (hseg_end j).2,
            hz_const_eq (Fin.le_last _) hteq, hz'M]
        · obtain ⟨r, hr_lo, hr_hi⟩ :=
            fin_interval_of_mem (ht'0.symm ▸ hs0_gt.le) (ht'M.symm ▸ hsT_lt)
          let S := Finset.univ.filter fun i : Fin (M + 1) => t' i ≤ s
          have hS : S.Nonempty :=
            ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, ht'0.symm ▸ hs0_gt.le⟩⟩
          have hi_eq : (S.max' hS).1 = r.1 := by
            have h1 : t' (S.max' hS) ≤ s := (Finset.mem_filter.mp (S.max'_mem hS)).2
            have h2 :=
              Finset.le_max' S r.castSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_lo⟩)
            have h3 : ¬ r.succ ≤ S.max' hS := fun hri => by linarith [ht'_mono hri]
            rw [Fin.le_def, Fin.val_castSucc] at h2; rw [Fin.le_def, Fin.val_succ] at h3; omega
          have hpw_r : pwZ s = segFun r s := by
            dsimp only [pwZ]
            rw [ite_eq_right_iff.mpr fun h => absurd h (not_le.mpr hs0_gt),
              ite_eq_right_iff.mpr fun h => absurd h (not_le.mpr hsT_lt),
              dite_eq_left hS, dite_eq_left (hi_eq ▸ r.2)]
            congr 1; exact Fin.ext hi_eq
          rw [hpw_r]; rcases lt_trichotomy r.1 j.1 with hlt | heq | hgt
          · have : t' r.succ ≤ t' j.castSucc := ht'_mono (Fin.succ_le_castSucc_iff.mpr hlt)
            linarith [hr_hi, hs.1]
          · congr 1; exact Fin.ext heq
          · have h_eq : t' j.succ = t' r.castSucc :=
              le_antisymm (ht'_mono (Fin.mk_le_mk.mpr hgt)) (hr_lo.trans hs.2)
            rw [le_antisymm (hs.2.trans_eq h_eq) hr_lo, (hseg_end r).1,
              show t' r.castSucc = t' j.succ from h_eq.symm, (hseg_end j).2]
            exact (hz_const_eq (Fin.mk_le_mk.mpr hgt) h_eq).symm
  have hanti_lip :
      AntitoneOn pwZ (Set.Icc 0 T) ∧ LipschitzOnWith m.zDotMax.toNNReal pwZ (Set.Icc 0 T) := by
    have hpref : ∀ k (hk : k ≤ M), AntitoneOn pwZ (Set.Icc 0 (t' ⟨k, Nat.lt_succ_of_le hk⟩)) ∧
        LipschitzOnWith m.zDotMax.toNNReal pwZ (Set.Icc 0 (t' ⟨k, Nat.lt_succ_of_le hk⟩)) := by
      intro k; induction k with
      | zero =>
        intro _; rw [show t' ⟨0, Nat.succ_pos M⟩ = 0 from ht'0, Set.Icc_self]
        exact ⟨fun _ hx _ hy _ => by rw [hx, hy],
          fun _ hx _ hy => by rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]; simp⟩
      | succ k ih =>
        intro hk; obtain ⟨ha1, hl1⟩ := ih (Nat.le_of_lt hk); let j : Fin M := ⟨k, hk⟩
        refine ms_glue_antitone_lip (ht'0 ▸ ht'_mono (Fin.zero_le _))
          (ht'_mono (Fin.castSucc_le_succ j)) m.hzDotMax.le ha1 (fun x hx y hy hxy => by
            rw [hpw_seg j x hx, hpw_seg j y hy]; dsimp only [segFun]; split_ifs
            exacts [le_rfl, by nlinarith [m.hzDotMax]]) hl1
          (lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy => by
            rw [hpw_seg j x hx, hpw_seg j y hy, Real.dist_eq, Real.dist_eq,
              Real.coe_toNNReal _ m.hzDotMax.le]; dsimp only [segFun]; split_ifs
            · rw [sub_self, abs_zero]; exact mul_nonneg m.hzDotMax.le (abs_nonneg _)
            · rw [show (z' j.castSucc - m.zDotMax * (x - t' j.castSucc)) -
                  (z' j.castSucc - m.zDotMax * (y - t' j.castSucc)) = -m.zDotMax * (x - y) by ring,
                abs_mul, abs_neg, abs_of_pos m.hzDotMax])
    have hM' := hpref M le_rfl; rwa [show t' ⟨M, Nat.lt_succ_of_le le_rfl⟩ = T from ht'M] at hM'
  have hderiv : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T), HasDerivAt pwZ (deriv pwZ s) s ∧
      deriv pwZ s ∈ Set.Icc (-m.zDotMax) 0 ∧
      (0 < pwZ s → pwZ s < m.zExit → deriv pwZ s = -m.zDotMax) := by
    have hknot : ∀ᵐ s : ℝ, s ∉ (Finset.univ.image t' : Finset ℝ) := by
      rw [ae_iff]; exact ((Finset.univ.image t').finite_toSet.subset
        fun _ h => not_not.mp h).measure_zero volume
    rw [ae_restrict_iff' measurableSet_Icc]; filter_upwards [hknot] with s hs_not hs
    obtain ⟨j, hj_lo, hj_hi⟩ := fin_interval_of_mem (ht'0.symm ▸ hs.1)
      (lt_of_le_of_ne (ht'M.symm ▸ hs.2) fun h =>
        hs_not (Finset.mem_image.mpr ⟨Fin.last M, Finset.mem_univ _, h.symm⟩))
    have hj_lo' : t' j.castSucc < s := lt_of_le_of_ne hj_lo fun h =>
      hs_not (Finset.mem_image.mpr ⟨j.castSucc, Finset.mem_univ _, h⟩)
    have hev : pwZ =ᶠ[𝓝 s] segFun j := Filter.eventually_of_mem (Ioo_mem_nhds hj_lo' hj_hi)
      fun u hu => hpw_seg j u ⟨hu.1.le, hu.2.le⟩
    by_cases hj : isHold j
    · have hd : HasDerivAt pwZ 0 s := (hasDerivAt_const s (z' j.castSucc)).congr_of_eventuallyEq
        (hev.mono fun u hu => by rw [hu]; simp [segFun, hj])
      have hpw_eq : pwZ s = z' j.castSucc := by
        rw [hpw_seg j s ⟨hj_lo, hj_hi.le⟩]; simp [segFun, hj]
      refine ⟨hd.deriv.symm ▸ hd, by rw [hd.deriv]; exact ⟨neg_nonpos.mpr m.hzDotMax.le, le_rfl⟩,
        fun _ _ => by linarith [hpw_eq ▸ (hhold_spec j hj).2 (hj_lo'.trans hj_hi)]⟩
    · have hd : HasDerivAt pwZ (-m.zDotMax) s :=
        ((hasDerivAt_const s (z' j.castSucc)).sub (((hasDerivAt_id' s).sub_const
          (t' j.castSucc)).const_mul m.zDotMax)).congr_of_eventuallyEq
            (hev.mono fun u hu => by rw [hu]; simp [segFun, hj]) |>.congr_deriv (by ring)
      exact ⟨hd.deriv.symm ▸ hd, by rw [hd.deriv]; exact ⟨le_rfl, neg_nonpos.mpr m.hzDotMax.le⟩,
        fun _ _ => hd.deriv⟩
  let traj : DepthTrajectory m.toDecompressionModel 0 :=
    { horizon := T, hhorizon := hT, z := pwZ,
      hz_ac := (Set.uIcc_of_le hT ▸ hanti_lip.2).absolutelyContinuousOnInterval,
      hz_range := fun s hs => ⟨hpwT ▸ hanti_lip.1 hs ⟨hT, le_rfl⟩ hs.2,
        (hpw0 ▸ hanti_lip.1 ⟨le_rfl, hT⟩ hs hs.1).trans m.hzStart.2⟩,
      hz_start := hpw0, hz_end := hpwT,
      hz_first_hit := fun s hs => by
        obtain ⟨j, hj_lo, hj_hi⟩ := fin_interval_of_mem (ht'0.symm ▸ hs.1) (ht'M.symm ▸ hs.2)
        rw [hpw_seg j s ⟨hj_lo, hj_hi.le⟩]; dsimp only [segFun]; split_ifs with hj
        · exact m.hzExit_pos.trans_le ((hhold_spec j hj).2 (hj_lo.trans_lt hj_hi))
        · have := htrans_spec j hj; linarith [mul_pos m.hzDotMax (sub_pos.mpr hj_hi),
            (hz'_range j.succ).1],
      hz_rate := hderiv.mono fun _ h => ⟨h.1, h.2.1⟩,
      hz_exit := hderiv.mono fun _ h hpos hlt => h.2.2 hpos hlt }
  refine ⟨traj, rfl, hpw_seg⟩

end SharedHelpers

/-! ## Compactness and Relaxed Existence (`prop:multi-structure`, `lem:existence`) -/

section RelaxedExistence
variable {G : Type*} {m : MultiSpeciesModel G}

private lemma clampedPath_val {u : ℝ} (q : DepthTrajectory m.toDecompressionModel u) (t : ℝ) :
    clampedPath q t = q.z (max 0 (min t q.horizon)) := rfl

private lemma ms_integral_deriv_eq (q : DepthTrajectory m.toDecompressionModel 0) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Icc 0 q.horizon) (ht₂ : t₂ ∈ Set.Icc 0 q.horizon) (ht : t₁ ≤ t₂) :
    ∫ s in t₁..t₂, deriv q.z s = q.z t₂ - q.z t₁ :=
  (q.hz_ac.mono (Set.uIcc_of_le ht ▸ Set.uIcc_of_le q.hhorizon ▸
    Set.Icc_subset_Icc ht₁.1 ht₂.2)).integral_eq_sub_of_ae_hasDerivAt
    (by filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp q.hz_rate] with s hs hm
        exact (hs (Set.Icc_subset_Icc ht₁.1 ht₂.2 (Set.uIcc_of_le ht ▸ Set.uIoc_subset_uIcc hm))).1)

/-- Any depth trajectory strictly below `zExit` descends at `-zDotMax` until surfacing. -/
theorem ms_exit_affine (q : DepthTrajectory m.toDecompressionModel 0) {t : ℝ}
    (ht : t ∈ Set.Icc 0 q.horizon) (hz : q.z t < m.zExit) :
    (∀ s ∈ Set.Icc t q.horizon, q.z s = q.z t - m.zDotMax * (s - t)) ∧
      q.horizon = t + q.z t / m.zDotMax := by
  have hne : ∀ᵐ u : ℝ, u ≠ q.horizon := by simp [ae_iff, measure_singleton]
  have hdrv : ∀ᵐ u ∂volume.restrict (Set.Icc t q.horizon), deriv q.z u = -m.zDotMax := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp q.hz_exit, hne] with u hu hne_u hum
    have hu_Icc : u ∈ Set.Icc 0 q.horizon := ⟨ht.1.trans hum.1, hum.2⟩
    exact hu hu_Icc (q.hz_first_hit u ⟨hu_Icc.1, lt_of_le_of_ne hum.2 hne_u⟩)
      ((q.z_antitoneOn ht hu_Icc hum.1).trans_lt hz)
  have haff : ∀ s ∈ Set.Icc t q.horizon, q.z s = q.z t - m.zDotMax * (s - t) := fun s hs => by
    have hcon : ∫ u in t..s, deriv q.z u = ∫ _ in t..s, (-m.zDotMax) :=
      intervalIntegral.integral_congr_ae (by
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hdrv] with u hu hu_uoc
        exact hu ((Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hs.2))
          (Set.uIoc_of_le hs.1 ▸ hu_uoc)))
    rw [ms_integral_deriv_eq q ht ⟨ht.1.trans hs.1, hs.2⟩ hs.1,
      intervalIntegral.integral_const, smul_eq_mul] at hcon; linarith
  have h0 := haff q.horizon ⟨ht.2, le_rfl⟩; rw [q.hz_end] at h0
  have hdiv : q.horizon - t = q.z t / m.zDotMax := (eq_div_iff m.hzDotMax.ne').mpr (by linarith)
  exact ⟨haff, by linarith⟩

/-- Sequential compactness of horizon-bounded monotone depth trajectories (`lem:existence`). -/
theorem ms_exists_subseq_depthTrajectory_limit (hzS : 0 < m.zStart)
    (p : ℕ → DepthTrajectory m.toDecompressionModel 0) {T_bar : ℝ}
    (hp_le : ∀ k, (p k).horizon ≤ T_bar) :
    ∃ (ψ : ℕ → ℕ) (zStar : DepthTrajectory m.toDecompressionModel 0),
      StrictMono ψ ∧ zStar.horizon ≤ T_bar ∧ ContinuousOn zStar.z (Set.Icc 0 T_bar) ∧
      (∀ t ∈ Set.Icc 0 T_bar, zStar.z t ∈ Set.Icc 0 m.zMax) ∧
      Tendsto (fun r => (p (ψ r)).horizon) atTop (𝓝 zStar.horizon) ∧
      TendstoUniformlyOn (fun r => clampedPath (p (ψ r))) zStar.z atTop (Set.Icc 0 T_bar) := by
  have hT_lo : 0 < m.zStart / m.zDotMax := div_pos hzS m.hzDotMax
  have hT_mem : ∀ k, (p k).horizon ∈ Set.Icc (m.zStart / m.zDotMax) T_bar := fun k =>
    ⟨(p k).horizon_ge_transit m.hzDotMax.le, hp_le k⟩
  have hTbar_pos : 0 < T_bar := hT_lo.trans_le ((hT_mem 0).1.trans (hT_mem 0).2)
  obtain ⟨TStar, hTStar_mem, ψ₁, hψ₁_mono, hψ₁_tend⟩ := isCompact_Icc.isSeqCompact hT_mem
  let u : ℕ → ℝ → (Fin 1 → ℝ) := fun j t _ =>
    if t ≤ (p (ψ₁ j)).horizon then max (-m.zDotMax) (min 0 (deriv (p (ψ₁ j)).z t)) else 0
  have hu_meas : ∀ j, AEStronglyMeasurable (u j) (volume.restrict (Set.Icc 0 T_bar)) := fun j =>
    (measurable_pi_iff.mpr fun _ => Measurable.ite measurableSet_Iic
      (measurable_const.max (measurable_const.min (measurable_deriv _)))
      measurable_const).aestronglyMeasurable
  have hu_mem : ∀ j, ∀ᵐ t ∂volume.restrict (Set.Icc 0 T_bar),
      u j t ∈ Set.pi Set.univ fun _ => Set.Icc (-m.zDotMax) 0 := fun j =>
    Eventually.of_forall fun t _ _ => by
      dsimp only [u]; split_ifs
      · exact ⟨le_max_left _ _, max_le (neg_nonpos.mpr m.hzDotMax.le) (min_le_left _ _)⟩
      · exact ⟨neg_nonpos.mpr m.hzDotMax.le, le_rfl⟩
  have hy_eq : ∀ j, ∀ t ∈ Set.Icc 0 T_bar, clampedPath (p (ψ₁ j)) t =
      clampedPath (p (ψ₁ j)) 0 +
        ∫ s in (0 : ℝ)..t, ((0 : ℝ) + ∑ k : Fin 1, u j s k • (1 : ℝ)) := fun j t ht => by
    let q := p (ψ₁ j)
    have hy0 : clampedPath q 0 = q.z 0 := clampedPath_eq_on q (Set.left_mem_Icc.mpr q.hhorizon)
    have hint : IntervalIntegrable (fun s => u j s 0) volume 0 t :=
      intervalIntegrable_iff.mpr <| Set.uIoc_of_le ht.1 ▸ MeasureTheory.Integrable.mono'
        (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := m.zDotMax))
        ((continuous_apply (0 : Fin 1)).comp_aestronglyMeasurable (hu_meas j) |>.mono_measure
          (Measure.restrict_mono (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2))
            le_rfl)) (Eventually.of_forall fun s => by
          dsimp only [u]; split_ifs
          · rw [Real.norm_eq_abs, abs_le]
            exact ⟨le_max_left _ _, (max_le (neg_nonpos.mpr m.hzDotMax.le)
              (min_le_left _ _)).trans m.hzDotMax.le⟩
          · simp [m.hzDotMax.le])
    have hu_congr : ∀ a b, 0 ≤ a → a ≤ b → b ≤ q.horizon →
        ∫ s in a..b, u j s 0 = q.z b - q.z a := fun a b ha hab hb => by
      rw [← ms_integral_deriv_eq q ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩ hab]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp q.hz_rate] with s hs hsu
      have hsm := Set.Icc_subset_Icc ha hb (Set.Ioc_subset_Icc_self (Set.uIoc_of_le hab ▸ hsu))
      have hrate := (hs hsm).2; dsimp only [u]; split_ifs with h
      · rw [min_eq_right hrate.2, max_eq_right hrate.1]
      · exact absurd hsm.2 h
    simp only [zero_add, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, smul_eq_mul,
      mul_one]
    rcases le_or_gt t q.horizon with hle | hgt
    · rw [hy0, hu_congr 0 t le_rfl ht.1 hle, clampedPath_eq_on q ⟨ht.1, hle⟩]; ring
    · have h1 := hint.mono_set (Set.uIcc_of_le ht.1 ▸ Set.uIcc_of_le q.hhorizon ▸
        Set.Icc_subset_Icc_right hgt.le)
      have h2 := hint.mono_set (Set.uIcc_of_le ht.1 ▸ Set.uIcc_of_le hgt.le ▸
        Set.Icc_subset_Icc_left q.hhorizon)
      have hzero : ∫ s in q.horizon..t, u j s 0 = 0 :=
        (intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs => by
          rw [Set.uIoc_of_le hgt.le] at hs; dsimp only [u]; split_ifs with h
          · exact absurd h (not_le.mpr hs.1)
          · rfl)).trans intervalIntegral.integral_zero
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
        hu_congr 0 q.horizon le_rfl q.hhorizon le_rfl, hzero, add_zero, hy0, q.hz_end,
        show clampedPath q t = q.z q.horizon by
          rw [clampedPath_val, min_eq_right hgt.le, max_eq_right q.hhorizon], q.hz_end]; ring
  obtain ⟨ψ₂, z_lim, u_lim, hψ₂_mono, hu_lim_m, hu_U, hz_ac_bar, hz_unif, hz_sol⟩ :=
    Dynamics.exists_subseq_tendstoUniformlyOn_controlAffine hTbar_pos
      (isCompact_univ_pi fun _ => isCompact_Icc) (convex_pi fun _ _ => convex_Icc (-m.zDotMax) 0)
      continuous_const (fun _ => continuous_const) hu_meas hu_mem
      ⟨m.zMax, fun j t _ => by
        have hr := clampedPath_range (p (ψ₁ j)) t; rw [Real.norm_of_nonneg hr.1]; exact hr.2⟩
      hy_eq
  let ψ := ψ₁ ∘ ψ₂
  have hT_tend : Tendsto (fun r => (p (ψ r)).horizon) atTop (𝓝 TStar) :=
    hψ₁_tend.comp hψ₂_mono.tendsto_atTop
  have hTStar_pos : 0 < TStar := hT_lo.trans_le hTStar_mem.1
  have hz_cont_bar : ContinuousOn z_lim (Set.Icc 0 T_bar) :=
    Set.uIcc_of_le hTbar_pos.le ▸ hz_ac_bar.continuousOn
  have hz_range_bar : ∀ t ∈ Set.Icc 0 T_bar, z_lim t ∈ Set.Icc 0 m.zMax := fun t ht =>
    ⟨ge_of_tendsto (hz_unif.tendsto_at ht)
      (Eventually.of_forall fun r => (clampedPath_range (p (ψ r)) t).1),
     le_of_tendsto (hz_unif.tendsto_at ht)
      (Eventually.of_forall fun r => (clampedPath_range (p (ψ r)) t).2)⟩
  have hz_start : z_lim 0 = m.zStart := by
    refine tendsto_nhds_unique (hz_unif.tendsto_at (Set.left_mem_Icc.mpr hTbar_pos.le)) ?_
    exact tendsto_const_nhds.congr fun r =>
      ((clampedPath_eq_on _ (Set.left_mem_Icc.mpr (p (ψ r)).hhorizon)).trans
        (p (ψ r)).hz_start).symm
  have hz_end : z_lim TStar = 0 := by
    have hzero : ∀ r, clampedPath (p (ψ r)) (p (ψ r)).horizon = 0 := fun r => by
      rw [clampedPath_eq_on _ (Set.right_mem_Icc.mpr (p (ψ r)).hhorizon), (p (ψ r)).hz_end]
    have hcomp : Tendsto (fun r => z_lim (p (ψ r)).horizon) atTop (𝓝 (z_lim TStar)) :=
      (hz_cont_bar TStar ⟨hTStar_pos.le, hTStar_mem.2⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hT_tend
          (Eventually.of_forall fun r => ⟨(p (ψ r)).hhorizon, hp_le (ψ r)⟩))
    have hdiff : Tendsto (fun r => clampedPath (p (ψ r)) (p (ψ r)).horizon -
        z_lim (p (ψ r)).horizon) atTop (𝓝 0) := Metric.tendsto_atTop.mpr fun ε hε => by
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hz_unif ε hε)
      exact ⟨N, fun r hr => by
        rw [Real.dist_eq, sub_zero, abs_sub_comm]
        exact hN r hr (p (ψ r)).horizon ⟨(p (ψ r)).hhorizon, hp_le (ψ r)⟩⟩
    have h0 : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (z_lim TStar)) := by
      have h1 : Tendsto (fun r => clampedPath (p (ψ r)) (p (ψ r)).horizon) atTop
          (𝓝 (0 + z_lim TStar)) :=
        (hdiff.add hcomp).congr fun r => by ring
      have h2 : (fun r => clampedPath (p (ψ r)) (p (ψ r)).horizon) = fun _ => (0 : ℝ) :=
        funext hzero
      rwa [h2, zero_add] at h1
    exact tendsto_nhds_unique h0 tendsto_const_nhds
  have hsub_TStar : Set.Icc 0 TStar ⊆ Set.Icc 0 T_bar := Set.Icc_subset_Icc_right hTStar_mem.2
  have htail_eq : ∀ {t : ℝ}, t ∈ Set.Ico 0 TStar → z_lim t < m.zExit →
      (∀ s ∈ Set.Icc t TStar, z_lim s = z_lim t - m.zDotMax * (s - t)) ∧
        TStar = t + z_lim t / m.zDotMax := fun {t} ht htz => by
    have ht_bar := hsub_TStar ⟨ht.1, ht.2.le⟩
    have hev_r : ∀ᶠ r in atTop, t ∈ Set.Icc 0 (p (ψ r)).horizon ∧ (p (ψ r)).z t < m.zExit := by
      filter_upwards [(tendsto_order.1 hT_tend).1 t ht.2,
        (tendsto_order.1 (hz_unif.tendsto_at ht_bar)).2 m.zExit htz] with r hrT hrz
      have hm : t ∈ Set.Icc 0 (p (ψ r)).horizon := ⟨ht.1, hrT.le⟩
      exact ⟨hm, (clampedPath_eq_on _ hm) ▸ hrz⟩
    have hTStar_eq : TStar = t + z_lim t / m.zDotMax := tendsto_nhds_unique hT_tend
      ((tendsto_const_nhds.add ((hz_unif.tendsto_at ht_bar).div_const m.zDotMax)).congr'
        (hev_r.mono fun r ⟨hm, hrz⟩ => by
          have h1 : clampedPath (p (ψ r)) t = (p (ψ r)).z t := clampedPath_eq_on (p (ψ r)) hm
          change t + clampedPath (p (ψ r)) t / m.zDotMax = (p (ψ r)).horizon
          rw [h1]; exact (ms_exit_affine (p (ψ r)) hm hrz).2.symm))
    refine ⟨fun s hs => ?_, hTStar_eq⟩
    rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
    · rw [hz_end, hTStar_eq]; field_simp [m.hzDotMax.ne']; ring
    have hs_bar := hsub_TStar ⟨ht.1.trans hs.1, hs_lt.le⟩
    have hs_form : ∀ᶠ r in atTop,
        clampedPath (p (ψ r)) s = clampedPath (p (ψ r)) t - m.zDotMax * (s - t) := by
      filter_upwards [hev_r, (tendsto_order.1 hT_tend).1 s hs_lt] with r ⟨hm, hrz⟩ hrs
      have h1 : clampedPath (p (ψ r)) t = (p (ψ r)).z t := clampedPath_eq_on (p (ψ r)) hm
      have h2 : clampedPath (p (ψ r)) s = (p (ψ r)).z s :=
        clampedPath_eq_on (p (ψ r)) ⟨ht.1.trans hs.1, hrs.le⟩
      rw [h1, h2]
      exact (ms_exit_affine (p (ψ r)) hm hrz).1 s ⟨hs.1, hrs.le⟩
    exact tendsto_nhds_unique (hz_unif.tendsto_at hs_bar)
      (((hz_unif.tendsto_at ht_bar).sub tendsto_const_nhds).congr' (hs_form.mono fun _ h => h.symm))
  have hz_first_hit : ∀ t ∈ Set.Ico 0 TStar, 0 < z_lim t := fun t ht => by
    by_contra hle
    have h0 : z_lim t = 0 :=
      le_antisymm (not_lt.mp hle) (hz_range_bar t (hsub_TStar ⟨ht.1, ht.2.le⟩)).1
    have hT := (htail_eq ht (h0 ▸ m.hzExit_pos)).2
    rw [h0, zero_div, add_zero] at hT; exact ht.2.ne hT.symm
  have hIoo_ae : ∀ᵐ t ∂volume.restrict (Set.Icc 0 TStar), t ∈ Set.Ioo 0 TStar := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have h0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
    have hT : ∀ᵐ t : ℝ, t ≠ TStar := by simp [ae_iff, measure_singleton]
    filter_upwards [h0, hT] with t ht0 htT hm
    exact ⟨lt_of_le_of_ne hm.1 ht0.symm, lt_of_le_of_ne hm.2 htT⟩
  have hz_rate : ∀ᵐ t ∂volume.restrict (Set.Icc 0 TStar),
      HasDerivAt z_lim (deriv z_lim t) t ∧ deriv z_lim t ∈ Set.Icc (-m.zDotMax) 0 := by
    have hu_int : IntervalIntegrable (fun s => u_lim s 0) volume 0 T_bar :=
      intervalIntegrable_iff.mpr <| Set.uIoc_of_le hTbar_pos.le ▸ MeasureTheory.Integrable.mono'
        (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := m.zDotMax))
        (((continuous_apply (0 : Fin 1)).comp_aestronglyMeasurable hu_lim_m).mono_measure
          (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))
        ((ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hu_U).mono fun s hs => by
          have hm := hs 0 (Set.mem_univ _); rw [Real.norm_eq_abs, abs_le]
          exact ⟨hm.1, hm.2.trans m.hzDotMax.le⟩)
    rw [ae_restrict_iff' measurableSet_Icc] at hIoo_ae ⊢
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hu_int,
      (ae_restrict_iff' measurableSet_Icc).mp hu_U, hIoo_ae] with t hdt hu_t hIoo hm
    have htm := hIoo hm
    have hev : ∀ᶠ s in 𝓝 t, z_lim s = z_lim 0 + ∫ τ in (0 : ℝ)..s, u_lim τ 0 := by
      filter_upwards [Ioo_mem_nhds htm.1 (htm.2.trans_le hTStar_mem.2)] with s hs
      simpa only [zero_add, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        smul_eq_mul, mul_one] using hz_sol s ⟨hs.1.le, hs.2.le⟩
    have hd : HasDerivAt z_lim (u_lim t 0) t :=
      ((hdt (Set.uIcc_of_le hTbar_pos.le ▸ hsub_TStar hm) 0 left_mem_uIcc).const_add
        (z_lim 0)).congr_of_eventuallyEq hev
    exact ⟨hd.deriv.symm ▸ hd, by rw [hd.deriv]; exact hu_t (hsub_TStar hm) 0 (Set.mem_univ _)⟩
  have hz_exit : ∀ᵐ t ∂volume.restrict (Set.Icc 0 TStar),
      0 < z_lim t → z_lim t < m.zExit → deriv z_lim t = -m.zDotMax := by
    rw [ae_restrict_iff' measurableSet_Icc] at hIoo_ae ⊢
    filter_upwards [hIoo_ae] with t hIoo hm _ htz
    have ht_Ioo := hIoo hm
    have hev : ∀ᶠ u in 𝓝 t, z_lim u = z_lim t - m.zDotMax * (u - t) := by
      have hcont : ContinuousAt z_lim t :=
        (hz_cont_bar.continuousWithinAt (hsub_TStar hm)).continuousAt
          (Icc_mem_nhds ht_Ioo.1 (ht_Ioo.2.trans_le hTStar_mem.2))
      filter_upwards [Ioo_mem_nhds ht_Ioo.1 ht_Ioo.2,
        (tendsto_order.1 hcont.tendsto).2 m.zExit htz] with u hu huz
      rcases le_total t u with htu | hut
      · exact (htail_eq ⟨ht_Ioo.1.le, ht_Ioo.2⟩ htz).1 u ⟨htu, hu.2.le⟩
      · linarith [(htail_eq ⟨hu.1.le, hu.2⟩ huz).1 t ⟨hut, ht_Ioo.2.le⟩]
    have hd : HasDerivAt (fun u => z_lim t - m.zDotMax * (u - t)) (-m.zDotMax) t := by
      convert (hasDerivAt_const t (z_lim t)).sub
        (((hasDerivAt_id' t).sub_const t).const_mul m.zDotMax) using 1; ring
    exact (hd.congr_of_eventuallyEq hev).deriv
  refine ⟨ψ, ⟨TStar, hTStar_pos.le, z_lim, hz_ac_bar.mono (Set.uIcc_of_le hTbar_pos.le ▸
      Set.uIcc_of_le hTStar_pos.le ▸ hsub_TStar), fun t ht => hz_range_bar t (hsub_TStar ht),
    hz_start, hz_end, hz_first_hit, hz_rate, hz_exit⟩, hψ₁_mono.comp hψ₂_mono, hTStar_mem.2,
    hz_cont_bar, hz_range_bar, hT_tend, hz_unif⟩

end RelaxedExistence

end Papers.arxiv_2510_17551
