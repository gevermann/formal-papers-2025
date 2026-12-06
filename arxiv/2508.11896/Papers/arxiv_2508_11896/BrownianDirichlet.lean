module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arina Oberoi, "Solving the Laplace Equation
   and Applications in Imaging", arXiv:2508.11896, https://arxiv.org/abs/2508.11896. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.BrownianMotion.EuclideanLipschitzExit
public import Papers.arxiv_2508_11896.DiscPoisson

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.StrongLaw
import Papers.arxiv_2508_11896.HolomorphicMeanValue
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic

/-!
# Brownian Motion Dirichlet Solutions and Circular Image Reconstruction

Formalizes Sections 3 and 5 of Arina Oberoi, *Solving the Laplace Equation and Applications in
Imaging* (`arXiv:2508.11896v1`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Mörters–Peres characterization of Brownian motion (`main.tex` lines 544–560)**:
   defines `SatisfiesMortersPeresBrownian` bundling initial condition `B 0 = 0`, independent
   increments, stationary Gaussian increments `B (t + s) - B t ~ N(0, s)`, and sample-path
   continuity; establishes equivalence with Mathlib's `IsBrownianReal` together with mutual
   independence (`iIndepFun`) over strictly increasing grids and non-vacuity witnesses in 1D
   (`stdWienerInfinitePi` / `gluedWienerProcess`) and 2D (`piGluedWienerMeasure (Fin 2)` /
   `piGluedWienerProcess (Fin 2)`).
2. **Stopping times and first exit times (`main.tex` lines 561–563)**:
   proves that the first exit time `firstExitTime` from a bounded open Euclidean domain is a
   stopping time (`{τ ≤ t} ∈ ℱ t`), almost surely finite (`τ < ⊤`), and exits on `frontier U`.
3. **Kakutani representation and center exit uniformity (`main.tex` lines 564–620, 657–659)**:
   proves Kakutani's harmonic exit expectation `u(x) = E[f(B^x_τ)]` on arbitrary bounded open
   domains (`kakutani_dirichlet_bounded`, removing any Lipschitz boundary assumption) as well as
   Lipschitz domains and planar discs `B(0, R)`, identifies the Brownian exit law on discs with
   `ballHarmonicMeasure 2 0 R x`, and verifies that at `r = 0` the Poisson kernel equals `1` and
   the exit law is the uniform distribution on `∂B(0, R)`.
4. **Unit-disc temperature example, Monte Carlo SLLN, and table errata (`main.tex` lines 621–656)**:
   solves `Δu = 0` on `B(0, 1)` with `f(θ) = 100 sin(2θ)`, verifies `u(1/2, π/4) = 25` and the
   Brownian exit expectation, proves almost-sure convergence of i.i.d. Monte Carlo exit averages via
   the strong law of large numbers, and records exact trigonometric witnesses for the three-path
   table arithmetic slips at `φ ∈ {π/3, 5π/6, 7π/4}`.
5. **Circular imaging reconstruction and regularization by noise (`main.tex` lines 726–778)**:
   establishes the unified equivalence of separation of variables, the Poisson integral formula,
   and Brownian first-exit expectation across missing/corrupt interior regions `Ω_miss ⊆ B(0, R)`
   (Figure `fig:imaging-problem`), and proves interior `C^∞` and real-analytic regularization by
   noise (`discBrownianDirichletSolution`) for arbitrary bounded measurable `2π`-periodic boundary
   data, including jump-discontinuous step functions (`unitStepPeriodic`).

## Main declarations

- `Papers.arxiv_2508_11896.SatisfiesMortersPeresBrownian`,
  `Papers.arxiv_2508_11896.isBrownianReal_satisfiesMortersPeres`,
  `Papers.arxiv_2508_11896.isBrownianReal_of_mortersPeres`,
  `Papers.arxiv_2508_11896.exists_nontrivial_brownianMotion_witness`:
  Mörters–Peres five properties of Brownian motion, bidirectional equivalence with
  `IsBrownianReal`, and canonical 1D/2D Wiener witnesses.
- `Papers.arxiv_2508_11896.firstExitTime_isStoppingTime_and_ae_finite`:
  stopping-time measurability (`{τ ≤ t} ∈ ℱ t`), almost-sure finiteness, and frontier attainment
  for Brownian exit from bounded open sets.
- `Papers.arxiv_2508_11896.kakutani_dirichlet_bounded`,
  `Papers.arxiv_2508_11896.kakutani_dirichlet_lipschitz`,
  `Papers.arxiv_2508_11896.kakutani_dirichlet_disc`,
  `Papers.arxiv_2508_11896.center_exit_law_uniform_disc`:
  Kakutani harmonic representation on arbitrary bounded open domains, bounded Lipschitz domains, and
  discs, and center exit uniformity (`polarPoissonKernel R 0 θ = 1`).
- `Papers.arxiv_2508_11896.tempExampleBoundary`, `Papers.arxiv_2508_11896.tempExampleSol`,
  `Papers.arxiv_2508_11896.tempExample_brownian_eq`,
  `Papers.arxiv_2508_11896.tempExample_monte_carlo_slln`,
  `Papers.arxiv_2508_11896.tempExample_table_errata_witnesses`:
  unit-disc temperature solution for `100 sin(2θ)`, Monte Carlo SLLN convergence, and three-path
  table errata witnesses.
- `Papers.arxiv_2508_11896.circular_imaging_unified_reconstruction`,
  `Papers.arxiv_2508_11896.discBrownianDirichletSolution`,
  `Papers.arxiv_2508_11896.regularization_by_noise_discontinuous_boundary`,
  `Papers.arxiv_2508_11896.unitStepPeriodic`,
  `Papers.arxiv_2508_11896.regularization_by_noise_unitStepPeriodic`:
  Section 5 unified circular image reconstruction and Section 5.1 regularization-by-noise theorem
  with a discontinuous step-function boundary witness.

## Source correspondence

- `main.tex`, Section 3 (lines 544–659): Brownian motion properties,
  stopping times, Kakutani representation on domains and discs, unit-disc temperature example,
  and center exit uniformity remark.
- `main.tex`, Section 5 & Figure `fig:imaging-problem`
  (lines 726–778): circular imaging reconstruction on `B(0, R)` with missing interior region
  `Ω_miss` and Section 5.1 regularization-by-noise remark.

## Formalization Notes

- **Three-path table evaluation slips in Section 3.3.1 (`main.tex` lines 642–653,
  `arXiv:2508.11896v1`)**: for `f(φ) = 100 sin(2φ)`, line 644 evaluates `100 sin(2 · 5π/6)` as
  `50` (omitting the factor of `2` in `2φ`; the true value is `100 sin(5π/3) = -50 √3`), line 646
  evaluates `100 sin(2 · 7π/4)` as `-70` (the true value is `100 sin(7π/2) = -100`), and line 652
  averages the rounded/miscomputed entries `(87 + 50 - 70) / 3 = 22.33` instead of the exact mean
  `(50 √3 - 50 √3 - 100) / 3 = -100 / 3` (`tempExample_table_errata_witnesses`).
-/

public section

noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real RealInnerProductSpace Interval

namespace Papers.arxiv_2508_11896

/-! ### 1. Mörters–Peres Five Properties of Brownian Motion -/

/-- The Mörters–Peres five defining properties of a standard one-dimensional Brownian motion
`(B_t)_{t ≥ 0}` on `(Ω, P)`:
1. Initial condition `B 0 ω = 0` for all `ω`;
2. Independent increments (`HasIndepIncrements B P`);
3. Stationary Gaussian increments `B (t + s) - B t ~ N(0, s)` for all `t, s ≥ 0`;
4. Sample-path continuity `t ↦ B t ω` for all `ω`. -/
def SatisfiesMortersPeresBrownian {Ω : Type*} [MeasurableSpace Ω]
    (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop :=
  (∀ ω, B 0 ω = 0) ∧
    HasIndepIncrements B P ∧
    (∀ t s : ℝ≥0, HasLaw (B (t + s) - B t) (gaussianReal 0 s) P) ∧
    (∀ ω, Continuous (B · ω))

/-- Definitional unfolding of `SatisfiesMortersPeresBrownian`. -/
theorem satisfiesMortersPeresBrownian_def {Ω : Type*} [MeasurableSpace Ω]
    (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) :
    SatisfiesMortersPeresBrownian B P =
      ((∀ ω, B 0 ω = 0) ∧
        HasIndepIncrements B P ∧
        (∀ t s : ℝ≥0, HasLaw (B (t + s) - B t) (gaussianReal 0 s) P) ∧
        (∀ ω, Continuous (B · ω))) := by
  rfl

/-- Pointwise characterization of `SatisfiesMortersPeresBrownian`. -/
@[simp, grind =]
theorem satisfiesMortersPeresBrownian_iff {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} :
    SatisfiesMortersPeresBrownian B P ↔
      (∀ ω, B 0 ω = 0) ∧
        HasIndepIncrements B P ∧
        (∀ t s : ℝ≥0, HasLaw (B (t + s) - B t) (gaussianReal 0 s) P) ∧
        (∀ ω, Continuous (B · ω)) := by
  rfl

/-- Any `IsBrownianReal B P` started identically at `0` with continuous sample paths satisfies the
Mörters–Peres properties, and its increments over any strictly increasing time grid
`t_0 < t_1 < ⋯ < t_n` are mutually independent (`iIndepFun`). -/
theorem isBrownianReal_satisfiesMortersPeres {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsBrownianReal B P)
    (h0 : ∀ ω, B 0 ω = 0) (hcont : ∀ ω, Continuous (B · ω)) :
    SatisfiesMortersPeresBrownian B P ∧
      ∀ (n : ℕ) (t : Fin (n + 1) → ℝ≥0), StrictMono t →
        iIndepFun (fun k : Fin n ↦ fun ω ↦ B (t k.succ) ω - B (t k.castSucc) ω) P := by
  refine ⟨⟨h0, hB.toIsPreBrownianReal.hasIndepIncrements, fun t s ↦ ?_, hcont⟩,
    fun n t ht ↦ hB.toIsPreBrownianReal.hasIndepIncrements n t ht.monotone⟩
  simpa only [add_tsub_cancel_left] using
    hB.toIsPreBrownianReal.hasLaw_sub_of_le (le_self_add : t ≤ t + s)

/-- Converse Mörters–Peres characterization: any process satisfying `SatisfiesMortersPeresBrownian`
is a standard Brownian motion (`IsBrownianReal`). -/
theorem isBrownianReal_of_mortersPeres {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hMP : SatisfiesMortersPeresBrownian B P) :
    IsBrownianReal B P := by
  obtain ⟨h0, hind, hstat, hcont⟩ := hMP
  refine ⟨HasIndepIncrements.isPreBrownianReal_of_hasLaw (fun t ↦ ?_) hind,
    Eventually.of_forall hcont⟩
  have heq : B t = B (0 + t) - B 0 := by
    ext ω
    simp [h0 ω]
  rw [heq]
  exact hstat 0 t

/-- Equivalence between `IsBrownianReal` and `SatisfiesMortersPeresBrownian` for processes started
identically at `0` with continuous sample paths. -/
theorem isBrownianReal_iff_mortersPeres {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (h0 : ∀ ω, B 0 ω = 0) (hcont : ∀ ω, Continuous (B · ω)) :
    IsBrownianReal B P ↔ SatisfiesMortersPeresBrownian B P :=
  ⟨fun hB ↦ (isBrownianReal_satisfiesMortersPeres hB h0 hcont).1, isBrownianReal_of_mortersPeres⟩

/-- Domain-authentic non-vacuity witness for the Mörters–Peres Brownian motion axioms in 1D
(`stdWienerInfinitePi` / `gluedWienerProcess`) and 2D (`piGluedWienerMeasure (Fin 2)` /
`piGluedWienerProcess (Fin 2)`). -/
theorem exists_nontrivial_brownianMotion_witness :
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      IsProbabilityMeasure stdWienerInfinitePi ∧
      IsBrownianReal gluedWienerProcess stdWienerInfinitePi ∧
      SatisfiesMortersPeresBrownian gluedWienerProcess stdWienerInfinitePi ∧
      Nontrivial (Fin 2 → ℕ → C(unitInterval, ℝ)) ∧
      IsProbabilityMeasure (piGluedWienerMeasure (Fin 2)) ∧
      IsIndepBrownian (piGluedWienerProcess (Fin 2)) (piGluedWienerMeasure (Fin 2)) ∧
      ∀ i : Fin 2,
        SatisfiesMortersPeresBrownian (piGluedWienerProcess (Fin 2) i)
          (piGluedWienerMeasure (Fin 2)) := by
  have h1D : SatisfiesMortersPeresBrownian gluedWienerProcess stdWienerInfinitePi :=
    (isBrownianReal_satisfiesMortersPeres isBrownianReal_gluedWienerProcess
      gluedWienerProcess_zero continuous_gluedWienerProcess).1
  have h2D_ind : IsIndepBrownian (piGluedWienerProcess (Fin 2)) (piGluedWienerMeasure (Fin 2)) :=
    isIndepBrownian_piGluedWienerProcess (Fin 2)
  refine ⟨inferInstance, inferInstance, isBrownianReal_gluedWienerProcess, h1D,
    inferInstance, inferInstance, h2D_ind, fun i ↦ ?_⟩
  have hcoord_bm : IsBrownianReal (piGluedWienerProcess (Fin 2) i)
      (piGluedWienerMeasure (Fin 2)) :=
    ⟨h2D_ind.toIsIndepPreBrownian.coord i,
      Eventually.of_forall fun ω ↦ continuous_gluedWienerProcess (ω i)⟩
  exact (isBrownianReal_satisfiesMortersPeres hcoord_bm
    (fun ω ↦ gluedWienerProcess_zero (ω i))
    (fun ω ↦ continuous_gluedWienerProcess (ω i))).1

/-! ### 2. Stopping Times and First Exit Time on Bounded Open Domains -/

/-- For a `d`-dimensional Brownian motion `W` (`[NeZero d]`), bounded open domain `U`, and
interior starting point `z ∈ U`, a clean filtered modification `W'` yields a filtration `ℱ`
relative to which the first exit time `τ = firstExitTime (euclideanDisplacedProcess z W') U` is
an `ℱ`-stopping time (`{τ ≤ t} ∈ ℱ t` for every `t ≥ 0`), almost surely finite (`τ < ⊤`), and
exits on the boundary `frontier U`. -/
theorem firstExitTime_isStoppingTime_and_ae_finite {d : ℕ} [NeZero d]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ U) :
    ∃ (W' : Fin d → ℝ≥0 → Ω → ℝ) (ℱ : Filtration ℝ≥0 mΩ),
      IsIndepBrownian W' P ∧
      IsFilteredIndepPreBrownian ℱ W' P ∧
      Adapted ℱ (euclideanDisplacedProcess z W') ∧
      (∀ᵐ ω ∂P, ∀ i t, W i t ω = W' i t ω) ∧
      IsStoppingTime ℱ (firstExitTime (euclideanDisplacedProcess z W') U) ∧
      (∀ t : ℝ≥0,
        MeasurableSet[ℱ t] {ω | firstExitTime (euclideanDisplacedProcess z W') U ω ≤ t}) ∧
      (∀ᵐ ω ∂P, firstExitTime (euclideanDisplacedProcess z W') U ω < ⊤) ∧
      (∀ᵐ ω ∂P, euclideanDisplacedProcess z W'
        ((firstExitTime (euclideanDisplacedProcess z W') U ω).untopD 0) ω ∈ frontier U) := by
  obtain ⟨W', ℱ, hW'_ind, hW'_filt, hW'_cont, hW'_zero, _, hWW'⟩ :=
    hW.exists_clean_filtered_version
  let X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := euclideanDisplacedProcess z W'
  have hX_cont : ∀ ω, Continuous (X · ω) :=
    fun ω ↦ continuous_euclideanDisplacedProcess z fun i ↦ hW'_cont i ω
  have hX_zero : ∀ ω, X 0 ω = z :=
    fun ω ↦ euclideanDisplacedProcess_zero_of_eq_zero z fun i ↦ hW'_zero i ω
  have hX_adp : Adapted ℱ X := adapted_euclideanDisplacedProcess z fun i ↦ hW'_filt.2.2.1 i
  have hτ_st : IsStoppingTime ℱ (firstExitTime X U) :=
    hX_adp.isStoppingTime_firstExitTime hX_cont hU
  have hτ_fin : ∀ᵐ ω ∂P, firstExitTime X U ω < ⊤ :=
    hW'_ind.ae_firstExitTime_lt_top_of_isBounded z hUb
  refine ⟨W', ℱ, hW'_ind, hW'_filt, hX_adp, hWW', hτ_st,
    fun t ↦ hτ_st.measurableSet_le t, hτ_fin, ?_⟩
  filter_upwards [hτ_fin] with ω hfin
  have hX0 : X 0 ω ∈ U := by rw [hX_zero ω]; exact hz
  exact mem_frontier_of_firstExitTime_lt_top hU (hX_cont ω) hX0 hfin

/-! ### 3. Kakutani Representation and Center Exit Uniformity -/

/-- Almost-sure boundary attainment of the Brownian first-exit position from a bounded open domain
`U ⊆ EuclideanSpace ℝ (Fin d)` when starting at `z ∈ U`. -/
private lemma ae_exitPoint_mem_frontier_of_isBounded {d : ℕ} [NeZero d]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ U) :
    ∀ᵐ ω ∂P, euclideanDisplacedProcess z W
      ((firstExitTime (euclideanDisplacedProcess z W) U ω).untopD 0) ω ∈ frontier U := by
  obtain ⟨W', _, _, _, _, hWW', _, _, _, hfr'⟩ :=
    firstExitTime_isStoppingTime_and_ae_finite hW hU hUb hz
  filter_upwards [hWW', hfr'] with ω hω hfr
  have hpath : ∀ t, euclideanDisplacedProcess z W t ω = euclideanDisplacedProcess z W' t ω :=
    fun t ↦ by ext i; simp [hω i t]
  have htime : firstExitTime (euclideanDisplacedProcess z W) U ω =
      firstExitTime (euclideanDisplacedProcess z W') U ω := by
    simp only [firstExitTime_apply]; simp_rw [hpath]
  simpa only [htime, hpath] using hfr

/-- **Kakutani harmonic representation on arbitrary bounded open domains
(`main.tex` lines 574–618)**: for `u` continuous on `closure U` and harmonic on any bounded open
domain `U ⊆ EuclideanSpace ℝ (Fin d)` (`d ≥ 1`), `u(z)` equals the Brownian first-exit expectation
`E[u(B^z_τ)]`, and if `u = g` on `∂U` then `u(z) = E[g(B^z_τ)]`. Proved via smooth interior
harmonic exhaustion `V_n = {y ∈ U | r_n < infDist y (frontier U)}` (`r_n ↓ 0`) and dominated
convergence, with no Lipschitz boundary hypothesis required. -/
theorem kakutani_dirichlet_bounded {d : ℕ} [NeZero d]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P)
    {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ U)
    {u g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : ContinuousOn u (closure U)) (hu : HarmonicOnNhd u U)
    (hbdry : ∀ y ∈ frontier U, u y = g y) :
    u z = ∫ ω, u (euclideanDisplacedProcess z W
      ((firstExitTime (euclideanDisplacedProcess z W) U ω).untopD 0) ω) ∂P ∧
    u z = ∫ ω, g (euclideanDisplacedProcess z W
      ((firstExitTime (euclideanDisplacedProcess z W) U ω).untopD 0) ω) ∂P := by
  have hprob := hW.toIsIndepPreBrownian.isProbabilityMeasure
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [Nat.pos_of_ne_zero (NeZero.ne d)])
  obtain ⟨W', ℱ, hW'_bm, hW'_filt, hW'_cont, hW'_zero, _, hWW'⟩ :=
    hW.exists_clean_filtered_version
  let X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := euclideanDisplacedProcess z W'
  have hX_cont : ∀ ω, Continuous (X · ω) :=
    fun ω ↦ continuous_euclideanDisplacedProcess z fun i ↦ hW'_cont i ω
  have hX_adp : Adapted ℱ X := adapted_euclideanDisplacedProcess z fun i ↦ hW'_filt.2.2.1 i
  have hX0 : ∀ ω, X 0 ω = z := fun ω ↦ by ext i; simp [X, hW'_zero i ω]
  let τ : Ω → WithTop ℝ≥0 := firstExitTime X U
  have hτ_st : IsStoppingTime ℱ τ := hX_adp.isStoppingTime_firstExitTime hX_cont hU
  have hτ_fin : ∀ᵐ ω ∂P, τ ω < ⊤ := hW'_bm.ae_firstExitTime_lt_top_of_isBounded z hUb
  let Z : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ X ((τ ω).untopD 0) ω
  have hZ_meas : Measurable Z :=
    (measurable_stopped_untopD hX_adp hX_cont hτ_st).mono hτ_st.measurableSpace_le le_rfl
  have hae_eq_orig : (fun ω ↦ u (euclideanDisplacedProcess z W
      ((firstExitTime (euclideanDisplacedProcess z W) U ω).untopD 0) ω)) =ᵐ[P]
      fun ω ↦ u (Z ω) := by
    filter_upwards [hWW'] with ω hω
    have hpath (s : ℝ≥0) : euclideanDisplacedProcess z W s ω = X s ω := by
      ext i; simp [X, hω i s]
    have htime : firstExitTime (euclideanDisplacedProcess z W) U ω = τ ω := by
      simp only [τ, firstExitTime_apply]; simp_rw [hpath]
    simp only [Z, htime, hpath]
  have hcl_comp : IsCompact (closure U) :=
    isCompact_of_isClosed_isBounded isClosed_closure hUb.closure
  obtain ⟨M, hM_nonneg, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ closure U, |u y| ≤ M := by
    obtain ⟨M₀, hM₀⟩ := (hcl_comp.image_of_continuousOn hc.abs).bddAbove
    exact ⟨max M₀ 0, le_max_right _ _, fun y hy ↦ (hM₀ ⟨y, hy, rfl⟩).trans (le_max_left _ _)⟩
  have hZ_mem_cl : ∀ᵐ ω ∂P, Z ω ∈ closure U := by
    filter_upwards [hτ_fin] with ω hfin
    exact frontier_subset_closure
      (mem_frontier_of_firstExitTime_lt_top hU (hX_cont ω) (hX0 ω ▸ hz) hfin)
  have hfr_ne : (frontier U).Nonempty := nonempty_frontier_of_isBounded hUb ⟨z, hz⟩
  have hz_inf_pos : 0 < Metric.infDist z (frontier U) :=
    (isClosed_frontier.notMem_iff_infDist_pos hfr_ne).mp fun hfr ↦ (hU.frontier_eq ▸ hfr).2 hz
  let r : ℕ → ℝ := fun n ↦ Metric.infDist z (frontier U) / ((n : ℝ) + 2)
  have hr_pos (n : ℕ) : 0 < r n := div_pos hz_inf_pos (by positivity)
  have hr_lt (n : ℕ) : r n < Metric.infDist z (frontier U) :=
    div_lt_self hz_inf_pos (by linarith [show (0 : ℝ) ≤ n by positivity])
  have hr_anti : Antitone r := fun m n hmn ↦
    div_le_div_of_nonneg_left hz_inf_pos.le (by positivity) (by gcongr)
  have hr_tendsto : Tendsto r atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let V : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦
    {y ∈ U | r n < Metric.infDist y (frontier U)}
  have hV_open (n : ℕ) : IsOpen (V n) :=
    hU.inter (isOpen_lt continuous_const (Metric.continuous_infDist_pt (frontier U)))
  have hV_sub (n : ℕ) : V n ⊆ U := fun _ hy ↦ hy.1
  have hV_bdd (n : ℕ) : Bornology.IsBounded (V n) := hUb.subset (hV_sub n)
  have hz_V (n : ℕ) : z ∈ V n := ⟨hz, hr_lt n⟩
  have hV_mono : Monotone V := fun _ _ hmn _ hy ↦ ⟨hy.1, (hr_anti hmn).trans_lt hy.2⟩
  have hclV_sub (n : ℕ) : closure (V n) ⊆ U := by
    intro y hy
    have hy_cl : y ∈ closure U := closure_mono (hV_sub n) hy
    have hinf_ge : r n ≤ Metric.infDist y (frontier U) := by
      have hclosed : IsClosed {w | r n ≤ Metric.infDist w (frontier U)} :=
        isClosed_le continuous_const (Metric.continuous_infDist_pt (frontier U))
      exact hclosed.closure_subset_iff.mpr (fun w (hw : w ∈ V n) ↦ hw.2.le) hy
    have hnotfr : y ∉ frontier U := fun hfr ↦ by
      have hzero : Metric.infDist y (frontier U) = 0 := Metric.infDist_zero_of_mem hfr
      linarith [hr_pos n]
    rcases (closure_eq_self_union_frontier U ▸ hy_cl : y ∈ U ∪ frontier U) with h1 | h2
    · exact h1
    · exact absurd h2 hnotfr
  have hu_V (n : ℕ) : HarmonicOnNhd u (closure (V n)) := fun y hy ↦ hu y (hclV_sub n hy)
  let τV : ℕ → Ω → WithTop ℝ≥0 := fun n ↦ firstExitTime X (V n)
  let ZV : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun n ω ↦ X ((τV n ω).untopD 0) ω
  have hτV_st (n : ℕ) : IsStoppingTime ℱ (τV n) :=
    hX_adp.isStoppingTime_firstExitTime hX_cont (hV_open n)
  have hZV_meas (n : ℕ) : Measurable (ZV n) :=
    (measurable_stopped_untopD hX_adp hX_cont (hτV_st n)).mono
      (hτV_st n).measurableSpace_le le_rfl
  have hopt_V (n : ℕ) : ∫ ω, u (ZV n ω) ∂P = u z :=
    hW'_bm.integral_stopped_eq_of_harmonicOnNhd_closure (hV_open n) (hV_bdd n) (hz_V n) (hu_V n)
  have hZV_mem_frV (n : ℕ) : ∀ᵐ ω ∂P, ZV n ω ∈ frontier (V n) := by
    filter_upwards [hW'_bm.ae_firstExitTime_lt_top_of_isBounded z (hV_bdd n)] with ω hfin
    exact mem_frontier_of_firstExitTime_lt_top (hV_open n) (hX_cont ω) (hX0 ω ▸ hz_V n) hfin
  have hZV_mem_cl (n : ℕ) : ∀ᵐ ω ∂P, ZV n ω ∈ closure U := by
    filter_upwards [hZV_mem_frV n] with ω hfrV
    exact subset_closure (hclV_sub n (frontier_subset_closure hfrV))
  have hZV_aesm (n : ℕ) : AEStronglyMeasurable (fun ω ↦ u (ZV n ω)) P := by
    have hind_eq : (fun ω ↦ (closure U).indicator u (ZV n ω)) =ᵐ[P] fun ω ↦ u (ZV n ω) := by
      filter_upwards [hZV_mem_cl n] with ω hω
      simp [Set.indicator_of_mem hω]
    have hcomp : AEStronglyMeasurable ((closure U).indicator u ∘ ZV n) P :=
      ((aestronglyMeasurable_indicator_iff isClosed_closure.measurableSet).mpr
        (hc.aestronglyMeasurable isClosed_closure.measurableSet)).comp_measurable (hZV_meas n)
    exact hcomp.congr hind_eq
  have hZ_aesm : AEStronglyMeasurable (fun ω ↦ u (Z ω)) P := by
    have hind_eq : (fun ω ↦ (closure U).indicator u (Z ω)) =ᵐ[P] fun ω ↦ u (Z ω) := by
      filter_upwards [hZ_mem_cl] with ω hω
      simp [Set.indicator_of_mem hω]
    have hcomp : AEStronglyMeasurable ((closure U).indicator u ∘ Z) P :=
      ((aestronglyMeasurable_indicator_iff isClosed_closure.measurableSet).mpr
        (hc.aestronglyMeasurable isClosed_closure.measurableSet)).comp_measurable hZ_meas
    exact hcomp.congr hind_eq
  have hZV_bound (n : ℕ) : ∀ᵐ ω ∂P, ‖u (ZV n ω)‖ ≤ M := by
    filter_upwards [hZV_mem_cl n] with ω hω
    simpa [Real.norm_eq_abs] using hM (ZV n ω) hω
  have hZV_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ u (ZV n ω)) atTop (𝓝 (u (Z ω))) := by
    filter_upwards [hτ_fin, hZ_mem_cl, ae_all_iff.mpr hZV_mem_frV] with ω hfin hZcl hfrV_all
    let t : ℕ → ℝ≥0 := fun n ↦ (τV n ω).untopD 0
    let tU : ℝ≥0 := (τ ω).untopD 0
    have htU_eq : (tU : WithTop ℝ≥0) = τ ω := by
      cases h : τ ω with
      | top => exact absurd h hfin.ne
      | coe s => dsimp only [tU]; rw [h, WithTop.untopD_coe]
    have hτV_le (n : ℕ) : τV n ω ≤ τ ω := firstExitTime_mono (hV_sub n) ω
    have ht_eq (n : ℕ) : (t n : WithTop ℝ≥0) = τV n ω := by
      cases h : τV n ω with
      | top => exact absurd h (lt_of_le_of_lt (hτV_le n) hfin).ne
      | coe s => dsimp only [t]; rw [h, WithTop.untopD_coe]
    have ht_mono : Monotone t := fun m n hmn ↦ by
      rw [← WithTop.coe_le_coe, ht_eq m, ht_eq n]
      exact firstExitTime_mono (hV_mono hmn) ω
    have ht_le (n : ℕ) : t n ≤ tU := by
      rw [← WithTop.coe_le_coe, ht_eq n, htU_eq]
      exact hτV_le n
    let tInf : ℝ≥0 := ⨆ n, t n
    have hbdd_t : BddAbove (Set.range t) := ⟨tU, by rintro _ ⟨n, rfl⟩; exact ht_le n⟩
    have ht_tendsto : Tendsto t atTop (𝓝 tInf) := tendsto_atTop_ciSup ht_mono hbdd_t
    have htInf_le : tInf ≤ tU := ciSup_le ht_le
    have hX_tendsto : Tendsto (fun n ↦ ZV n ω) atTop (𝓝 (X tInf ω)) :=
      ((hX_cont ω).continuousAt.tendsto).comp ht_tendsto
    have hinf_le (n : ℕ) : Metric.infDist (ZV n ω) (frontier U) ≤ r n := by
      have hfr := hfrV_all n
      have hnotV : ZV n ω ∉ V n := ((hV_open n).frontier_eq ▸ hfr).2
      have hmemU : ZV n ω ∈ U := hclV_sub n (frontier_subset_closure hfr)
      by_contra hgt
      exact hnotV ⟨hmemU, not_le.mp hgt⟩
    have hinf_tendsto : Tendsto (fun n ↦ Metric.infDist (ZV n ω) (frontier U)) atTop
        (𝓝 (Metric.infDist (X tInf ω) (frontier U))) :=
      ((Metric.continuous_infDist_pt (frontier U)).continuousAt.tendsto).comp hX_tendsto
    have hinf_zero : Metric.infDist (X tInf ω) (frontier U) = 0 := by
      have h0 : Tendsto (fun n ↦ Metric.infDist (ZV n ω) (frontier U)) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr_tendsto
          (fun _ ↦ Metric.infDist_nonneg) hinf_le
      exact tendsto_nhds_unique hinf_tendsto h0
    have hX_fr : X tInf ω ∈ frontier U :=
      (isClosed_frontier.mem_iff_infDist_zero hfr_ne).mpr hinf_zero
    have hX_notU : X tInf ω ∉ U := (hU.frontier_eq ▸ hX_fr).2
    have htU_le : tU ≤ tInf := by
      rw [← WithTop.coe_le_coe, htU_eq]
      exact firstExitTime_le_of_notMem hX_notU
    have htInf_eq : tInf = tU := le_antisymm htInf_le htU_le
    have hZV_tendsto_Z : Tendsto (fun n ↦ ZV n ω) atTop (𝓝 (Z ω)) := by
      simpa [Z, tU, htInf_eq] using hX_tendsto
    have hZV_within : Tendsto (fun n ↦ ZV n ω) atTop (𝓝[closure U] (Z ω)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hZV_tendsto_Z
        (Eventually.of_forall fun n ↦
          subset_closure (hclV_sub n (frontier_subset_closure (hfrV_all n))))
    exact (hc (Z ω) hZcl).tendsto.comp hZV_within
  have hint_const : Integrable (fun _ : Ω ↦ M) P := integrable_const M
  have htend_int : Tendsto (fun n ↦ ∫ ω, u (ZV n ω) ∂P) atTop (𝓝 (∫ ω, u (Z ω) ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ M) hZV_aesm hint_const hZV_bound hZV_lim
  have hconst_int : Tendsto (fun _ : ℕ ↦ u z) atTop (𝓝 (∫ ω, u (Z ω) ∂P)) := by
    simpa only [hopt_V] using htend_int
  have hu_eq_Z : u z = ∫ ω, u (Z ω) ∂P := tendsto_nhds_unique tendsto_const_nhds hconst_int
  have hu_eq : u z = ∫ ω, u (euclideanDisplacedProcess z W
      ((firstExitTime (euclideanDisplacedProcess z W) U ω).untopD 0) ω) ∂P :=
    hu_eq_Z.trans (integral_congr_ae hae_eq_orig.symm)
  refine ⟨hu_eq, hu_eq.trans (integral_congr_ae ?_)⟩
  filter_upwards [ae_exitPoint_mem_frontier_of_isBounded hW hU hUb hz] with ω hfr
  exact hbdry _ hfr

/-- **Kakutani harmonic representation on bounded Lipschitz domains (`main.tex` lines 574–618)**:
specialization of `kakutani_dirichlet_bounded` to bounded Lipschitz domains. -/
theorem kakutani_dirichlet_lipschitz {d : ℕ} [NeZero d]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P)
    {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : U.IsLipschitzDomain E) (hUb : Bornology.IsBounded U)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ U)
    {u g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : ContinuousOn u (closure U)) (hu : HarmonicOnNhd u U)
    (hbdry : ∀ y ∈ frontier U, u y = g y) :
    u z = ∫ ω, u (euclideanDisplacedProcess z W
      ((firstExitTime (euclideanDisplacedProcess z W) U ω).untopD 0) ω) ∂P ∧
    u z = ∫ ω, g (euclideanDisplacedProcess z W
      ((firstExitTime (euclideanDisplacedProcess z W) U ω).untopD 0) ω) ∂P :=
  kakutani_dirichlet_bounded hW hU.isOpen hUb hz hc hu hbdry

/-- **Kakutani representation on a planar disc (`main.tex` lines 615–620)**: on `Metric.ball 0 R`
(`R > 0`), any `u` continuous on `closedBall 0 R` and harmonic on `ball 0 R` with boundary values
`u = discBoundaryLift f` on `sphere 0 R` satisfies `u x = E[discBoundaryLift f (B^x_τ)]`. -/
theorem kakutani_dirichlet_disc {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : Fin 2 → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P)
    {R : ℝ} (hR : 0 < R) {f : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hc : ContinuousOn u (Metric.closedBall 0 R))
    (hu : HarmonicOnNhd u (Metric.ball 0 R))
    (hbdry : ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R, u y = discBoundaryLift f y)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.ball 0 R) :
    u x = ∫ ω, discBoundaryLift f (euclideanDisplacedProcess x W
      ((firstExitTime (euclideanDisplacedProcess x W) (Metric.ball 0 R) ω).untopD 0) ω) ∂P := by
  have hu_eq : u x = ∫ ω, u (euclideanDisplacedProcess x W
      ((firstExitTime (euclideanDisplacedProcess x W) (Metric.ball 0 R) ω).untopD 0) ω) ∂P :=
    (hW.integral_stopped_ball_eq_of_harmonicOnNhd hR hx hc hu).symm
  refine hu_eq.trans (integral_congr_ae ?_)
  have hae_fr := ae_exitPoint_mem_frontier_of_isBounded hW isOpen_ball isBounded_ball hx
  filter_upwards [hae_fr] with ω hfr
  rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) hR.ne'] at hfr
  exact hbdry _ hfr

/-- Continuous extension of `discSeparationCartesian R f` to `closedBall 0 R` obtained by
prescribing `discBoundaryLift f` on `sphere 0 R`. -/
private def discSeparationClosedExt (R : ℝ) (f : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ℝ := by
  classical
  exact if y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R then discBoundaryLift f y
    else discSeparationCartesian R f y

private lemma discSeparationClosedExt_spec {R : ℝ} (hR : 0 < R) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f (2 * Real.pi)) :
    HarmonicContOnCl (discSeparationClosedExt R f) (Metric.ball 0 R) ∧
      (∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R,
        discSeparationClosedExt R f y = discBoundaryLift f y) ∧
      Set.EqOn (discSeparationClosedExt R f) (discSeparationCartesian R f) (Metric.ball 0 R) := by
  classical
  have hharm := harmonicOnNhd_discSeparationCartesian hR hf_per (hf_cont.intervalIntegrable _ _)
  have heq_ball : Set.EqOn (discSeparationClosedExt R f) (discSeparationCartesian R f)
      (Metric.ball 0 R) := fun y hy ↦ by
    have hne : ‖y‖ ≠ R := (mem_ball_zero_iff.mp hy).ne
    simp [discSeparationClosedExt, hne]
  have hbdry : ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R,
      discSeparationClosedExt R f y = discBoundaryLift f y := fun y hy ↦ by
    have heq : ‖y‖ = R := mem_sphere_zero_iff_norm.mp hy
    simp [discSeparationClosedExt, heq]
  have hharm_ext : HarmonicOnNhd (discSeparationClosedExt R f) (Metric.ball 0 R) := by
    intro y hy
    have hev : discSeparationClosedExt R f =ᶠ[𝓝 y] discSeparationCartesian R f := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      exact heq_ball hz
    exact (harmonicAt_congr_nhds hev).mpr (hharm y hy)
  have hcl : ContinuousOn (discSeparationClosedExt R f) (Metric.closedBall 0 R) := by
    rw [← Metric.ball_union_sphere]
    intro y hy
    rcases hy with hy_ball | hy_sp
    · exact ((hharm_ext y hy_ball).1.continuousAt).continuousWithinAt
    · refine continuousWithinAt_union.mpr ⟨?_, ?_⟩
      · rw [ContinuousWithinAt, hbdry y hy_sp]
        exact (tendsto_discSeparationCartesian_boundary hR hf_cont hf_per hy_sp).congr'
          (by filter_upwards [self_mem_nhdsWithin] with z hz; exact (heq_ball hz).symm)
      · exact ((continuousOn_discBoundaryLift_sphere hf_cont hf_per hR).congr
          (fun z hz ↦ hbdry z hz)) y hy_sp
  have hcl_closure : ContinuousOn (discSeparationClosedExt R f)
      (closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)) := by
    rwa [closure_ball (0 : EuclideanSpace ℝ (Fin 2)) hR.ne']
  exact ⟨⟨hharm_ext, hcl_closure⟩, hbdry, heq_ball⟩

/-- **Center exit uniformity on a disc (`main.tex` lines 657–659)**: starting from the center
`x = 0` of `Metric.ball 0 R` (`R > 0`), the Brownian exit distribution is
`ballHarmonicMeasure 2 0 R 0` (the uniform probability measure on `sphere 0 R`), the polar Poisson
kernel simplifies identically to `1`, and for continuous `2π`-periodic `f` the exit expectation
equals the uniform boundary average `(2π)⁻¹ ∫_0^{2π} f(φ) dφ`. -/
theorem center_exit_law_uniform_disc {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : Fin 2 → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P)
    {R : ℝ} (hR : 0 < R) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f (2 * Real.pi)) :
    P.map (fun ω ↦ euclideanDisplacedProcess 0 W
      ((firstExitTime (euclideanDisplacedProcess 0 W) (Metric.ball 0 R) ω).untopD 0) ω) =
        ballHarmonicMeasure 2 0 R 0 ∧
      (∀ θ : ℝ, polarPoissonKernel R 0 θ = 1) ∧
      ∫ ω, discBoundaryLift f (euclideanDisplacedProcess 0 W
        ((firstExitTime (euclideanDisplacedProcess 0 W) (Metric.ball 0 R) ω).untopD 0) ω) ∂P =
        (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), f φ := by
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball 0 R := mem_ball_self hR
  refine ⟨hW.map_stopped_firstExitTime_ball_eq_ballHarmonicMeasure hR h0_mem,
    fun θ ↦ polarPoissonKernel_zero_radius hR.ne' θ, ?_⟩
  obtain ⟨hhcl, hbdry, heq_ball⟩ := discSeparationClosedExt_spec hR hf_cont hf_per
  have hcl : ContinuousOn (discSeparationClosedExt R f) (Metric.closedBall 0 R) := by
    have h := hhcl.2
    rwa [closure_ball (0 : EuclideanSpace ℝ (Fin 2)) hR.ne'] at h
  have hkak := kakutani_dirichlet_disc hW hR hcl hhcl.1 hbdry h0_mem
  rw [← hkak, heq_ball h0_mem, discSeparationCartesian_def, norm_zero,
    discSeparationPolar_zero_radius, fourierConst_def]

/-! ### 4. Unit-Disc Temperature Example, Monte Carlo SLLN, and Table Errata -/

/-- Boundary temperature profile `f(θ) = 100 sin(2θ)` on the unit circle (`main.tex` line 625). -/
def tempExampleBoundary (θ : ℝ) : ℝ :=
  100 * Real.sin (2 * θ)

/-- Definitional unfolding of `tempExampleBoundary`. -/
theorem tempExampleBoundary_def (θ : ℝ) :
    tempExampleBoundary θ = 100 * Real.sin (2 * θ) := by
  rfl

/-- Pointwise evaluation of `tempExampleBoundary`. -/
@[simp, grind =]
theorem tempExampleBoundary_apply (θ : ℝ) :
    tempExampleBoundary θ = 100 * Real.sin (2 * θ) := by
  rfl

/-- Exact steady-state temperature `u(x) = 100 r² sin(2θ) = 200 x₀ x₁` inside the unit disc
(`main.tex` lines 625–635). -/
def tempExampleSol (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  100 * sinTwoThetaSol 1 x

/-- Definitional unfolding of `tempExampleSol`. -/
theorem tempExampleSol_def (x : EuclideanSpace ℝ (Fin 2)) :
    tempExampleSol x = 100 * sinTwoThetaSol 1 x := by
  rfl

/-- Pointwise evaluation of `tempExampleSol`. -/
@[simp, grind =]
theorem tempExampleSol_apply (x : EuclideanSpace ℝ (Fin 2)) :
    tempExampleSol x = 100 * sinTwoThetaSol 1 x := by
  rfl

/-- Polar formula `tempExampleSol (polarPoint r θ) = 100 r² sin(2θ)`. -/
theorem tempExampleSol_polarPoint (r θ : ℝ) :
    tempExampleSol (polarPoint r θ) = 100 * r ^ 2 * Real.sin (2 * θ) := by
  rw [tempExampleSol_def, sinTwoThetaSol_polarPoint]
  ring

/-- **Unit-disc temperature Brownian representation and evaluation at `(1/2, π/4)`
(`main.tex` lines 623–636)**: `tempExampleSol` is harmonic on `B(0, 1)`, continuous on
`closedBall 0 1`, equals `discBoundaryLift tempExampleBoundary` on `sphere 0 1`, agrees with the
Brownian exit expectation `E[f(B^x_τ)]` throughout `B(0, 1)`, and equals `25` at
`polarPoint (1 / 2) (Real.pi / 4)`. -/
theorem tempExample_brownian_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : Fin 2 → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P) :
    HarmonicContOnCl tempExampleSol (Metric.ball 0 1) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ∫ ω, discBoundaryLift tempExampleBoundary (euclideanDisplacedProcess x W
          ((firstExitTime (euclideanDisplacedProcess x W) (Metric.ball 0 1) ω).untopD 0) ω) ∂P =
          tempExampleSol x) ∧
      polarPoint (1 / 2) (Real.pi / 4) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      tempExampleSol (polarPoint (1 / 2) (Real.pi / 4)) = 25 ∧
      ∫ ω, discBoundaryLift tempExampleBoundary (euclideanDisplacedProcess
        (polarPoint (1 / 2) (Real.pi / 4)) W
        ((firstExitTime (euclideanDisplacedProcess (polarPoint (1 / 2) (Real.pi / 4)) W)
          (Metric.ball 0 1) ω).untopD 0) ω) ∂P = 25 := by
  obtain ⟨hsin_hcl, hsin_bdry, _, _, _⟩ := sinTwoThetaSol_dirichlet_unique zero_lt_one
  have hsol_hcl : HarmonicContOnCl tempExampleSol (Metric.ball 0 1) := by
    have heq : tempExampleSol = (100 : ℝ) • sinTwoThetaSol 1 := by
      ext x; simp
    rw [heq]
    exact ⟨hsin_hcl.1.const_smul, hsin_hcl.2.const_smul (100 : ℝ)⟩
  have hsol_cl : ContinuousOn tempExampleSol
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    have h := hsol_hcl.2
    rwa [closure_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero] at h
  have hsol_bdry : ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      tempExampleSol y = discBoundaryLift tempExampleBoundary y := by
    intro y hy
    rw [tempExampleSol_def, hsin_bdry y hy, discBoundaryLift_def, discBoundaryLift_def,
      tempExampleBoundary_def]
  have hbrown : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∫ ω, discBoundaryLift tempExampleBoundary (euclideanDisplacedProcess x W
        ((firstExitTime (euclideanDisplacedProcess x W) (Metric.ball 0 1) ω).untopD 0) ω) ∂P =
        tempExampleSol x :=
    fun x hx ↦ (kakutani_dirichlet_disc hW zero_lt_one hsol_cl hsol_hcl.1 hsol_bdry hx).symm
  have hp_mem :
      polarPoint (1 / 2) (Real.pi / 4) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_ball_zero_iff, norm_polarPoint, abs_of_pos (by norm_num)]
    norm_num
  have hp_val : tempExampleSol (polarPoint (1 / 2) (Real.pi / 4)) = 25 := by
    rw [tempExampleSol_polarPoint, show 2 * (Real.pi / 4) = Real.pi / 2 by ring,
      Real.sin_pi_div_two]
    norm_num
  exact ⟨hsol_hcl, hbrown, hp_mem, hp_val, (hbrown _ hp_mem).trans hp_val⟩

/-- `N`-sample Monte Carlo estimator `(1 / N) ∑_{k < N} f(Y_k)` for the unit-disc temperature
problem (`main.tex` lines 651–655). -/
def tempExampleMonteCarloEstimator {Ω' : Type*}
    (Y : ℕ → Ω' → EuclideanSpace ℝ (Fin 2)) (N : ℕ) (ω : Ω') : ℝ :=
  (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, discBoundaryLift tempExampleBoundary (Y k ω)

/-- Definitional unfolding of `tempExampleMonteCarloEstimator`. -/
theorem tempExampleMonteCarloEstimator_def {Ω' : Type*}
    (Y : ℕ → Ω' → EuclideanSpace ℝ (Fin 2)) (N : ℕ) (ω : Ω') :
    tempExampleMonteCarloEstimator Y N ω =
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, discBoundaryLift tempExampleBoundary (Y k ω) := by
  rfl

/-- Pointwise evaluation of `tempExampleMonteCarloEstimator`. -/
@[simp, grind =]
theorem tempExampleMonteCarloEstimator_apply {Ω' : Type*}
    (Y : ℕ → Ω' → EuclideanSpace ℝ (Fin 2)) (N : ℕ) (ω : Ω') :
    tempExampleMonteCarloEstimator Y N ω =
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, discBoundaryLift tempExampleBoundary (Y k ω) := by
  rfl

/-- **Strong law of large numbers for Monte Carlo Brownian exit sampling (`main.tex` line 655)**:
for i.i.d. exit locations `Y_k` distributed according to the unit-disc exit law
`ballHarmonicMeasure 2 0 1 x` (`x ∈ Metric.ball 0 1`), the empirical temperature averages converge
almost surely to `tempExampleSol x` (and in particular to `25` at `polarPoint (1/2) (π/4)`). -/
theorem tempExample_monte_carlo_slln {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    {Y : ℕ → Ω' → EuclideanSpace ℝ (Fin 2)}
    (hindep : iIndepFun Y P')
    (hlaw : ∀ k : ℕ, HasLaw (Y k) (ballHarmonicMeasure 2 0 1 x) P') :
    (∀ᵐ ω ∂P',
      Tendsto (fun N ↦ tempExampleMonteCarloEstimator Y N ω) atTop (𝓝 (tempExampleSol x))) ∧
    (x = polarPoint (1 / 2) (Real.pi / 4) →
      ∀ᵐ ω ∂P', Tendsto (fun N ↦ tempExampleMonteCarloEstimator Y N ω) atTop (𝓝 25)) := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := discBoundaryLift tempExampleBoundary
  have hcont_b : Continuous tempExampleBoundary := by
    have heq : tempExampleBoundary = fun θ ↦ 100 * Real.sin (2 * θ) :=
      funext tempExampleBoundary_apply
    rw [heq]; fun_prop
  have hg_meas : Measurable g := measurable_discBoundaryLift hcont_b.measurable
  have hg_bound : ∀ y, |g y| ≤ 100 := by
    intro y
    have hg_eq : g y = discBoundaryLift tempExampleBoundary y := rfl
    rw [hg_eq, discBoundaryLift_def, tempExampleBoundary_def, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 100)]
    exact mul_le_of_le_one_right (by norm_num) (Real.abs_sin_le_one _)
  let X : ℕ → Ω' → ℝ := fun k ω ↦ g (Y k ω)
  have hX_int : Integrable (X 0) P' :=
    (Integrable.of_bound
      (hg_meas.comp (hlaw 0).aemeasurable.measurable_mk).aestronglyMeasurable 100
      (Eventually.of_forall fun ω ↦ by
        simpa [X] using hg_bound ((hlaw 0).aemeasurable.mk (Y 0) ω))).congr
      (by filter_upwards [(hlaw 0).aemeasurable.ae_eq_mk] with ω hω; simp [X, hω])
  have hX_ind : Pairwise (fun i j ↦ X i ⟂ᵢ[P'] X j) :=
    fun i j hij ↦ (hindep.indepFun hij).comp hg_meas hg_meas
  have hX_ident : ∀ k : ℕ, IdentDistrib (X k) (X 0) P' P' := fun k ↦
    ({ aemeasurable_fst := (hlaw k).aemeasurable
       aemeasurable_snd := (hlaw 0).aemeasurable
       map_eq := (hlaw k).map_eq.trans (hlaw 0).map_eq.symm :
         IdentDistrib (Y k) (Y 0) P' P' }).comp hg_meas
  have h_slln := ProbabilityTheory.strong_law_ae_real X hX_int hX_ind hX_ident
  have hmean : P'[X 0] = tempExampleSol x := by
    have h1 : P'[X 0] = ∫ y, g y ∂ballHarmonicMeasure 2 0 1 x := by
      rw [← (hlaw 0).map_eq, integral_map (hlaw 0).aemeasurable hg_meas.aestronglyMeasurable]
    rw [h1]
    obtain ⟨hsol_hcl, _, _, _, _⟩ := tempExample_brownian_eq
      (isIndepBrownian_piGluedWienerProcess (Fin 2))
    have hsol_cl : ContinuousOn tempExampleSol
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
      have h := hsol_hcl.2
      rwa [closure_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero] at h
    have hsol_bdry : ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        tempExampleSol y = g y := fun y hy ↦ by
      obtain ⟨_, hsin_bdry, _, _, _⟩ := sinTwoThetaSol_dirichlet_unique zero_lt_one
      dsimp [g]
      rw [tempExampleSol_def, hsin_bdry y hy, discBoundaryLift_def, discBoundaryLift_def,
        tempExampleBoundary_def]
    have h_ae_sp : ∀ᵐ y ∂ballHarmonicMeasure 2 0 1 x, g y = tempExampleSol y := by
      have hcompl : ∀ᵐ y ∂ballHarmonicMeasure 2 0 1 x,
          y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
        ae_iff.mpr (ballHarmonicMeasure_compl_sphere 2 0 zero_le_one x)
      filter_upwards [hcompl] with y hy
      exact (hsol_bdry y hy).symm
    rw [integral_congr_ae h_ae_sp,
      integral_ballHarmonicMeasure_eq_of_harmonicOnNhd zero_lt_one hx hsol_cl hsol_hcl.1]
  rw [hmean] at h_slln
  have hmain : ∀ᵐ ω ∂P',
      Tendsto (fun N ↦ tempExampleMonteCarloEstimator Y N ω) atTop (𝓝 (tempExampleSol x)) := by
    filter_upwards [h_slln] with ω hω
    refine hω.congr fun N ↦ ?_
    simp only [tempExampleMonteCarloEstimator_apply, X, g, div_eq_inv_mul]
  refine ⟨hmain, fun hx_eq ↦ ?_⟩
  subst hx_eq
  have hp_val : tempExampleSol (polarPoint (1 / 2) (Real.pi / 4)) = 25 :=
    (tempExample_brownian_eq (isIndepBrownian_piGluedWienerProcess (Fin 2))).2.2.2.1
  rwa [hp_val] at hmain

/-- **Three-path simulation table errata witnesses (`main.tex` lines 642–653)**:
for `f(φ) = 100 sin(2φ)`:
1. `f(π / 3) = 50 √3` (`86 < 50 √3 < 87`, rounded to `87` in line 642);
2. `f(5π / 6) = -50 √3 ≠ 50` (line 644 omits the factor of `2` in `2φ`);
3. `f(7π / 4) = -100 ≠ -70` (line 646 omits the factor of `2` in `2φ`);
4. the exact three-sample average is `-100 / 3 ≠ 67 / 3` (line 652). -/
theorem tempExample_table_errata_witnesses :
    tempExampleBoundary (Real.pi / 3) = 50 * Real.sqrt 3 ∧
      86 < tempExampleBoundary (Real.pi / 3) ∧
      tempExampleBoundary (Real.pi / 3) < 87 ∧
      tempExampleBoundary (5 * Real.pi / 6) = -(50 * Real.sqrt 3) ∧
      tempExampleBoundary (5 * Real.pi / 6) ≠ 50 ∧
      tempExampleBoundary (7 * Real.pi / 4) = -100 ∧
      tempExampleBoundary (7 * Real.pi / 4) ≠ -70 ∧
      (tempExampleBoundary (Real.pi / 3) +
        tempExampleBoundary (5 * Real.pi / 6) +
        tempExampleBoundary (7 * Real.pi / 4)) / 3 = -100 / 3 ∧
      (tempExampleBoundary (Real.pi / 3) +
        tempExampleBoundary (5 * Real.pi / 6) +
        tempExampleBoundary (7 * Real.pi / 4)) / 3 ≠ 67 / 3 := by
  have h1 : tempExampleBoundary (Real.pi / 3) = 50 * Real.sqrt 3 := by
    rw [tempExampleBoundary_def,
      show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
    ring
  have h2 : tempExampleBoundary (5 * Real.pi / 6) = -(50 * Real.sqrt 3) := by
    rw [tempExampleBoundary_def,
      show 2 * (5 * Real.pi / 6) = (Real.pi - Real.pi / 3) + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_sub, Real.sin_pi_div_three]
    ring
  have h3 : tempExampleBoundary (7 * Real.pi / 4) = -100 := by
    rw [tempExampleBoundary_def,
      show 2 * (7 * Real.pi / 4) = Real.pi / 2 + Real.pi + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]
    ring
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_gt : (86 / 50 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 86 / 50)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt_lt : Real.sqrt 3 < (87 / 50 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 87 / 50)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨h1, ?_, ?_, h2, ?_, h3, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · rw [h1, h2, h3]; ring
  · rw [h1, h2, h3]; norm_num

/-! ### 5. Circular Imaging Reconstruction and Regularization by Noise -/

/-- Probabilistic / Poisson-kernel Dirichlet operator on the planar disc `B(0, R)` (`R > 0`):
`discBrownianDirichletSolution R f x = ∫ w, discBoundaryLift f w ∂ballHarmonicMeasure 2 0 R x`,
which equals `E[discBoundaryLift f (B^x_τ)]` for any planar Brownian motion `B^x` started at `x`. -/
def discBrownianDirichletSolution (R : ℝ) (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ w, discBoundaryLift f w ∂ballHarmonicMeasure 2 0 R x

/-- Definitional unfolding of `discBrownianDirichletSolution`. -/
theorem discBrownianDirichletSolution_def (R : ℝ) (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    discBrownianDirichletSolution R f x =
      ∫ w, discBoundaryLift f w ∂ballHarmonicMeasure 2 0 R x := by
  rfl

/-- Pointwise evaluation of `discBrownianDirichletSolution`. -/
@[simp, grind =]
theorem discBrownianDirichletSolution_apply (R : ℝ) (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    discBrownianDirichletSolution R f x =
      ∫ w, discBoundaryLift f w ∂ballHarmonicMeasure 2 0 R x := by
  rfl

/-- Continuous `2π`-periodic boundary data satisfies `discBrownianDirichletSolution R f x =
discSeparationCartesian R f x` on `Metric.ball 0 R`. -/
private lemma discBrownianDirichletSolution_eq_discSeparationCartesian_of_continuous
    {R : ℝ} (hR : 0 < R) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f (2 * Real.pi))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.ball 0 R) :
    discBrownianDirichletSolution R f x = discSeparationCartesian R f x := by
  obtain ⟨hhcl, hbdry, heq_ball⟩ := discSeparationClosedExt_spec hR hf_cont hf_per
  have hcl : ContinuousOn (discSeparationClosedExt R f)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) := by
    have h := hhcl.2
    rwa [closure_ball (0 : EuclideanSpace ℝ (Fin 2)) hR.ne'] at h
  have hae_sp : ∀ᵐ w ∂ballHarmonicMeasure 2 0 R x,
      discBoundaryLift f w = discSeparationClosedExt R f w := by
    have hcompl : ∀ᵐ w ∂ballHarmonicMeasure 2 0 R x,
        w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R :=
      ae_iff.mpr (ballHarmonicMeasure_compl_sphere 2 0 hR.le x)
    filter_upwards [hcompl] with w hw
    exact (hbdry w hw).symm
  rw [discBrownianDirichletSolution_def, integral_congr_ae hae_sp,
    integral_ballHarmonicMeasure_eq_of_harmonicOnNhd hR hx hcl hhcl.1, heq_ball hx]

/-- **Section 5 Unified Circular Imaging Reconstruction (`main.tex` lines 726–774,
Figure `fig:imaging-problem`)**: on a circular imaging domain `B(0, R)` (`R > 0`) with known
continuous `2π`-periodic boundary intensity `f(θ)` on `r = R` and an arbitrary missing/corrupt
interior subset `Ω_miss ⊆ B(0, R)`, any `HarmonicContOnCl` image reconstruction `u` matching
`discBoundaryLift f` on `∂B(0, R)` agrees uniquely on `B(0, R)` with `discSeparationCartesian R f`,
and at every interior point `(r, θ)` (`0 ≤ r < R`) the separation-of-variables series, Poisson
integral formula, and Brownian first-exit expectation all coincide and reconstruct `u` smoothly
(`AnalyticOnNhd ℝ` and `ContDiffOn ℝ ⊤`) across `Ω_miss`. -/
theorem circular_imaging_unified_reconstruction
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : Fin 2 → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P)
    {R : ℝ} (hR : 0 < R)
    {Ω_miss : Set (EuclideanSpace ℝ (Fin 2))} (hΩ_miss : Ω_miss ⊆ Metric.ball 0 R)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_per : Function.Periodic f (2 * Real.pi))
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : HarmonicContOnCl u (Metric.ball 0 R))
    (hbdry : ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R, u y = discBoundaryLift f y) :
    Set.EqOn u (discSeparationCartesian R f) (Metric.ball 0 R) ∧
      (∀ r θ : ℝ, 0 ≤ r → r < R →
        u (polarPoint r θ) = discSeparationPolar R f r θ ∧
        u (polarPoint r θ) = discPoissonPolar R f r θ ∧
        u (polarPoint r θ) = ∫ ω, discBoundaryLift f (euclideanDisplacedProcess (polarPoint r θ) W
          ((firstExitTime (euclideanDisplacedProcess (polarPoint r θ) W)
            (Metric.ball 0 R) ω).untopD 0) ω) ∂P) ∧
      AnalyticOnNhd ℝ u Ω_miss ∧
      ContDiffOn ℝ ⊤ u Ω_miss ∧
      (∀ θ : ℝ, u (polarPoint R θ) = f θ) := by
  obtain ⟨hhcl, hsep_bdry, heq_ball⟩ := discSeparationClosedExt_spec hR hf_cont hf_per
  have hu_cl : ContinuousOn u (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) := by
    have h := hu.2
    rwa [closure_ball (0 : EuclideanSpace ℝ (Fin 2)) hR.ne'] at h
  have hhcl_cl : ContinuousOn (discSeparationClosedExt R f)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) := by
    have h := hhcl.2
    rwa [closure_ball (0 : EuclideanSpace ℝ (Fin 2)) hR.ne'] at h
  have heq_cl : Set.EqOn u (discSeparationClosedExt R f) (Metric.closedBall 0 R) :=
    eqOn_closedBall_of_harmonicOnNhd_ball_eqOn_sphere hR hu_cl hhcl_cl hu.1 hhcl.1
      fun y hy ↦ (hbdry y hy).trans (hsep_bdry y hy).symm
  have heq_open : Set.EqOn u (discSeparationCartesian R f) (Metric.ball 0 R) :=
    fun y hy ↦ (heq_cl (ball_subset_closedBall hy)).trans (heq_ball hy)
  refine ⟨heq_open, fun r θ hr0 hrR ↦ ?_, hu.1.analyticOnNhd.mono hΩ_miss,
    (hu.1.analyticOnNhd.contDiffOn isOpen_ball.uniqueDiffOn).mono hΩ_miss, fun θ ↦ ?_⟩
  · have hp_mem : polarPoint r θ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R := by
      rw [mem_ball_zero_iff, norm_polarPoint, abs_of_nonneg hr0]
      exact hrR
    have hu_sep : u (polarPoint r θ) = discSeparationPolar R f r θ :=
      (heq_open hp_mem).trans (discSeparationCartesian_polarPoint f hr0 θ)
    have hu_pois : u (polarPoint r θ) = discPoissonPolar R f r θ :=
      hu_sep.trans (discPoissonPolar_eq_discSeparationPolar hr0 hrR
        (hf_cont.intervalIntegrable _ _) θ).symm
    have hu_kak : u (polarPoint r θ) = ∫ ω, discBoundaryLift f
        (euclideanDisplacedProcess (polarPoint r θ) W
          ((firstExitTime (euclideanDisplacedProcess (polarPoint r θ) W)
            (Metric.ball 0 R) ω).untopD 0) ω) ∂P :=
      kakutani_dirichlet_disc hW hR hu_cl hu.1 hbdry hp_mem
    exact ⟨hu_sep, hu_pois, hu_kak⟩
  · have hsp : polarPoint R θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R := by
      rw [mem_sphere_zero_iff_norm, norm_polarPoint, abs_of_pos hR]
    rw [hbdry _ hsp, discBoundaryLift_polarPoint hf_per hR]

/-- Identification of `discBrownianDirichletSolution R f (polarPoint r θ)` with
`discPoissonPolar R f r θ` for ANY bounded measurable `2π`-periodic boundary function `f`. -/
private lemma discBrownianDirichletSolution_polarPoint_eq_discPoissonPolar
    {R : ℝ} (hR : 0 < R) {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_per : Function.Periodic f (2 * Real.pi))
    {M : ℝ} (hf_bdd : ∀ θ, |f θ| ≤ M)
    {r : ℝ} (hr0 : 0 ≤ r) (hrR : r < R) (θ : ℝ) :
    discBrownianDirichletSolution R f (polarPoint r θ) = discPoissonPolar R f r θ := by
  let S_R := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R
  let x := polarPoint r θ
  have hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R := by
    rw [mem_ball_zero_iff, norm_polarPoint, abs_of_nonneg hr0]
    exact hrR
  have hM0 : 0 ≤ M := (abs_nonneg (f 0)).trans (hf_bdd 0)
  let emb : MeasurableEmbedding (Subtype.val : S_R → EuclideanSpace ℝ (Fin 2)) :=
    MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet
  let μ₁ : Measure S_R := (ballHarmonicMeasure 2 0 R x).comap Subtype.val
  have hμ₁_fin : IsFiniteMeasure μ₁ := by
    constructor
    rw [Measure.comap_apply Subtype.val emb.injective emb.measurableSet_image' _ .univ]
    have := ballHarmonicMeasure_isProbabilityMeasure hR hx
    exact (measure_mono (subset_univ _)).trans_lt (measure_lt_top _ _)
  have hμ₁_map : μ₁.map Subtype.val = ballHarmonicMeasure 2 0 R x := by
    rw [emb.map_comap, Subtype.range_coe, Measure.restrict_eq_self_of_ae_mem
      (ae_iff.mpr (ballHarmonicMeasure_compl_sphere 2 0 hR.le x))]
  let K_dens : ℝ → ℝ≥0∞ := fun φ ↦
    ENNReal.ofReal ((2 * Real.pi)⁻¹ * polarPoissonKernel R r (θ - φ))
  have hK_meas : Measurable K_dens := by
    refine Measurable.ennreal_ofReal (measurable_const.mul ?_)
    have hc : Continuous (fun φ : ℝ ↦ polarPoissonKernel R r (θ - φ)) := by
      simp_rw [polarPoissonKernel_def]
      refine continuous_const.div (by fun_prop) fun φ ↦ ?_
      exact (polarPoissonKernel_denom_pos (by rwa [abs_of_nonneg hr0]) (θ - φ)).ne'
    exact hc.measurable
  let toS : ℝ → S_R := fun φ ↦ ⟨polarPoint R φ, by
    rw [mem_sphere_zero_iff_norm, norm_polarPoint, abs_of_pos hR]⟩
  have htoS_cont : Continuous toS := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_induced_rng.mpr (continuous_pi fun i ↦ ?_)
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Function.comp_apply, polarPoint_apply,
        Matrix.cons_val_zero]
      fun_prop
    · simp only [Fin.mk_one, Fin.isValue, Function.comp_apply, polarPoint_apply,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      fun_prop
  let ν_angle : Measure ℝ := (volume.restrict (Set.Ioc 0 (2 * Real.pi))).withDensity K_dens
  let μ₂ : Measure S_R := ν_angle.map toS
  have hν_fin : IsFiniteMeasure ν_angle := by
    constructor
    rw [withDensity_apply _ .univ, Measure.restrict_univ]
    have hc_ker : Continuous (fun φ : ℝ ↦ (2 * Real.pi)⁻¹ * polarPoissonKernel R r (θ - φ)) := by
      simp_rw [polarPoissonKernel_def]
      refine continuous_const.mul (continuous_const.div (by fun_prop) fun φ ↦ ?_)
      exact (polarPoissonKernel_denom_pos (by rwa [abs_of_nonneg hr0]) (θ - φ)).ne'
    have hnn : ∀ φ : ℝ, 0 ≤ (2 * Real.pi)⁻¹ * polarPoissonKernel R r (θ - φ) := fun φ ↦
      mul_nonneg (inv_nonneg.mpr (by positivity))
        (polarPoissonKernel_pos (by rwa [abs_of_nonneg hr0]) (θ - φ)).le
    have hint : IntegrableOn (fun φ : ℝ ↦ (2 * Real.pi)⁻¹ * polarPoissonKernel R r (θ - φ))
        (Set.Ioc 0 (2 * Real.pi)) volume :=
      hc_ker.integrableOn_Ioc
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)]
    exact ENNReal.ofReal_lt_top
  have hμ₂_fin : IsFiniteMeasure μ₂ := Measure.isFiniteMeasure_map _ toS
  have hμ_eq : μ₁ = μ₂ := by
    let F₁ : FiniteMeasure S_R := ⟨μ₁, hμ₁_fin⟩
    let F₂ : FiniteMeasure S_R := ⟨μ₂, hμ₂_fin⟩
    suffices hF : F₁ = F₂ from congrArg FiniteMeasure.toMeasure hF
    refine FiniteMeasure.ext_of_forall_integral_eq fun g ↦ ?_
    change ∫ y : S_R, g y ∂μ₁ = ∫ y : S_R, g y ∂μ₂
    let φg : ℝ → ℝ := fun φ ↦ g (toS φ)
    have hφg_cont : Continuous φg := g.continuous.comp htoS_cont
    have hφg_per : Function.Periodic φg (2 * Real.pi) := fun φ ↦ by
      dsimp [φg]
      congr 1
      ext1
      exact polarPoint_add_two_pi R φ
    have hlift_eq : ∀ y : S_R, discBoundaryLift φg y.1 = g y := by
      intro y
      have hy_norm : ‖y.1‖ = R := mem_sphere_zero_iff_norm.mp y.2
      have hy_polar : polarPoint R (Complex.arg (euclidFin2ToComplex y.1)) = y.1 := by
        apply euclidFin2ToComplex.injective
        rw [euclidFin2ToComplex_polarPoint, ← hy_norm, polarComplex_def,
          ← LinearIsometryEquiv.norm_map euclidFin2ToComplex y.1]
        exact Complex.norm_mul_exp_arg_mul_I (euclidFin2ToComplex y.1)
      have hy_sub : toS (Complex.arg (euclidFin2ToComplex y.1)) = y := Subtype.ext hy_polar
      rw [discBoundaryLift_def]
      change g (toS (Complex.arg (euclidFin2ToComplex y.1))) = g y
      rw [hy_sub]
    have hint1 : ∫ y : S_R, g y ∂μ₁ = ∫ w, discBoundaryLift φg w ∂ballHarmonicMeasure 2 0 R x := by
      rw [← hμ₁_map, integral_map emb.measurable.aemeasurable
        (measurable_discBoundaryLift hφg_cont.measurable).aestronglyMeasurable]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ (hlift_eq y).symm)
    have hint2 : ∫ y : S_R, g y ∂μ₂ = discPoissonPolar R φg r θ := by
      rw [integral_map htoS_cont.aemeasurable g.continuous.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul hK_meas
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
        ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        discPoissonPolar_def, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun φ _ ↦ ?_
      have hnn : 0 ≤ (2 * Real.pi)⁻¹ * polarPoissonKernel R r (θ - φ) :=
        mul_nonneg (inv_nonneg.mpr (by positivity))
          (polarPoissonKernel_pos (by rwa [abs_of_nonneg hr0]) (θ - φ)).le
      simp only [K_dens, ENNReal.toReal_ofReal hnn, smul_eq_mul, φg]
      ring
    rw [hint1, hint2, ← discBrownianDirichletSolution_def,
      discBrownianDirichletSolution_eq_discSeparationCartesian_of_continuous hR hφg_cont hφg_per hx,
      discSeparationCartesian_polarPoint φg hr0 θ,
      discPoissonPolar_eq_discSeparationPolar hr0 hrR (hφg_cont.intervalIntegrable _ _) θ]
  have h_lhs : discBrownianDirichletSolution R f x =
      ∫ y : S_R, discBoundaryLift f y.1 ∂μ₁ := by
    rw [discBrownianDirichletSolution_def, ← hμ₁_map, integral_map emb.measurable.aemeasurable
      (measurable_discBoundaryLift hf_meas).aestronglyMeasurable]
  have h_rhs : ∫ y : S_R, discBoundaryLift f y.1 ∂μ₂ = discPoissonPolar R f r θ := by
    have hlift_meas : Measurable (fun y : S_R ↦ discBoundaryLift f y.1) :=
      (measurable_discBoundaryLift hf_meas).comp measurable_subtype_coe
    rw [integral_map htoS_cont.aemeasurable hlift_meas.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hK_meas
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      discPoissonPolar_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    have hnn : 0 ≤ (2 * Real.pi)⁻¹ * polarPoissonKernel R r (θ - φ) :=
      mul_nonneg (inv_nonneg.mpr (by positivity))
        (polarPoissonKernel_pos (by rwa [abs_of_nonneg hr0]) (θ - φ)).le
    have hval : discBoundaryLift f (toS φ).1 = f φ :=
      discBoundaryLift_polarPoint hf_per hR φ
    simp only [K_dens, ENNReal.toReal_ofReal hnn, smul_eq_mul, hval]
    ring
  rw [h_lhs, hμ_eq, h_rhs]

/-- Pointwise boundary-attainment helper for bounded measurable `2π`-periodic data at a continuity
point `θ₀`. -/
private lemma tendsto_discBrownianDirichletSolution_of_continuousAt
    {R : ℝ} (hR : 0 < R) {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_per : Function.Periodic f (2 * Real.pi))
    {M : ℝ} (hf_bdd : ∀ θ, |f θ| ≤ M)
    {θ₀ : ℝ} (hf_contAt : ContinuousAt f θ₀) :
    Tendsto (discBrownianDirichletSolution R f)
      (𝓝[Metric.ball 0 R] polarPoint R θ₀) (𝓝 (f θ₀)) := by
  have hM0 : 0 ≤ M := (abs_nonneg (f 0)).trans (hf_bdd 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hf_contAt (ε / 2) (half_pos hε)
  set δ : ℝ := min δ₀ (Real.pi / 2)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (half_pos Real.pi_pos)
  have hδ_lt_pi : δ < Real.pi :=
    (min_le_right _ _).trans_lt (half_lt_self Real.pi_pos)
  set c : ℝ := Real.sin (δ / 2) ^ 2
  have hc_pos : 0 < c := by
    have hsin : 0 < Real.sin (δ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (half_pos hδ_pos) (by linarith)
    exact sq_pos_of_pos hsin
  let ψ : ℝ → ℝ := fun φ ↦ Real.sin ((φ - θ₀) / 2) ^ 2
  let A : ℝ := (M + |f θ₀| + 1) / c
  have hA_nonneg : 0 ≤ A := div_nonneg (by positivity) hc_pos.le
  let f_hi : ℝ → ℝ := fun φ ↦ (f θ₀ + ε / 2) + A * ψ φ
  let f_lo : ℝ → ℝ := fun φ ↦ (f θ₀ - ε / 2) - A * ψ φ
  have hψ_per : Function.Periodic ψ (2 * Real.pi) := fun φ ↦ by
    dsimp [ψ]
    rw [show (φ + 2 * Real.pi - θ₀) / 2 = (φ - θ₀) / 2 + Real.pi by ring,
      Real.sin_add_pi, neg_sq]
  have hf_hi_per : Function.Periodic f_hi (2 * Real.pi) := fun φ ↦ by
    dsimp [f_hi]; rw [hψ_per]
  have hf_lo_per : Function.Periodic f_lo (2 * Real.pi) := fun φ ↦ by
    dsimp [f_lo]; rw [hψ_per]
  have hf_hi_cont : Continuous f_hi := by dsimp [f_hi, ψ]; fun_prop
  have hf_lo_cont : Continuous f_lo := by dsimp [f_lo, ψ]; fun_prop
  have hbounds : ∀ φ : ℝ, f_lo φ ≤ f φ ∧ f φ ≤ f_hi φ := by
    intro φ
    obtain ⟨k, hk⟩ : ∃ k : ℤ,
        φ - (k : ℝ) * (2 * Real.pi) ∈ Set.Icc (θ₀ - Real.pi) (θ₀ + Real.pi) := by
      refine ⟨⌊(φ - (θ₀ - Real.pi)) / (2 * Real.pi)⌋, ?_⟩
      have hfl := Int.floor_le ((φ - (θ₀ - Real.pi)) / (2 * Real.pi))
      have hlt := Int.lt_floor_add_one ((φ - (θ₀ - Real.pi)) / (2 * Real.pi))
      rw [le_div_iff₀ (by positivity)] at hfl
      rw [div_lt_iff₀ (by positivity)] at hlt
      exact ⟨by linarith, by linarith⟩
    set φ' : ℝ := φ - (k : ℝ) * (2 * Real.pi)
    have hshift : φ = φ' + (k : ℤ) * (2 * Real.pi) := by
      dsimp [φ']; ring
    have hf_eq : f φ = f φ' := by rw [hshift]; exact hf_per.int_mul k φ'
    have hhi_eq : f_hi φ = f_hi φ' := by rw [hshift]; exact hf_hi_per.int_mul k φ'
    have hlo_eq : f_lo φ = f_lo φ' := by rw [hshift]; exact hf_lo_per.int_mul k φ'
    rw [hf_eq, hhi_eq, hlo_eq]
    by_cases hnear : |φ' - θ₀| < δ
    · have hdist : dist φ' θ₀ < δ₀ := by
        rw [Real.dist_eq]
        exact hnear.trans_le (min_le_left _ _)
      have hdiff := abs_lt.mp (by simpa [Real.dist_eq] using hδ₀ hdist)
      have hψ_nn : 0 ≤ ψ φ' := sq_nonneg _
      dsimp [f_lo, f_hi]
      refine ⟨?_, ?_⟩ <;> nlinarith
    · push Not at hnear
      have hle_pi : |φ' - θ₀| ≤ Real.pi := abs_le.mpr ⟨by linarith [hk.1], by linarith [hk.2]⟩
      have hsin_ge : Real.sin (δ / 2) ≤ |Real.sin ((φ' - θ₀) / 2)| := by
        have habs_sin : |Real.sin ((φ' - θ₀) / 2)| = Real.sin (|φ' - θ₀| / 2) := by
          rcases le_or_gt 0 (φ' - θ₀) with h0 | h0
          · rw [abs_of_nonneg h0, abs_of_nonneg]
            exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
              (by linarith [(abs_le.mp hle_pi).2])
          · rw [abs_of_neg h0,
              abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith)
                (by linarith [(abs_le.mp hle_pi).1])),
              show -(φ' - θ₀) / 2 = -((φ' - θ₀) / 2) by ring, Real.sin_neg]
        rw [habs_sin]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      have hψ_ge : c ≤ ψ φ' := by
        have hsin_nn : 0 ≤ Real.sin (δ / 2) :=
          (Real.sin_pos_of_pos_of_lt_pi (half_pos hδ_pos) (by linarith)).le
        have hsq : Real.sin (δ / 2) ^ 2 ≤ |Real.sin ((φ' - θ₀) / 2)| ^ 2 :=
          pow_le_pow_left₀ hsin_nn hsin_ge 2
        simpa [c, ψ, sq_abs] using hsq
      have hAψ : M + |f θ₀| + 1 ≤ A * ψ φ' := by
        calc M + |f θ₀| + 1 = A * c := by
              dsimp [A]; exact (div_mul_cancel₀ _ hc_pos.ne').symm
          _ ≤ A * ψ φ' := mul_le_mul_of_nonneg_left hψ_ge hA_nonneg
      have hf_ab := abs_le.mp (hf_bdd φ')
      have hf0_ab := abs_le.mp (le_rfl : |f θ₀| ≤ |f θ₀|)
      dsimp [f_lo, f_hi]
      refine ⟨?_, ?_⟩ <;> linarith
  let ζ : EuclideanSpace ℝ (Fin 2) := polarPoint R θ₀
  have hζ_sp : ζ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R := by
    rw [mem_sphere_zero_iff_norm, norm_polarPoint, abs_of_pos hR]
  have htend_hi : Tendsto (discBrownianDirichletSolution R f_hi)
      (𝓝[Metric.ball 0 R] ζ) (𝓝 (f θ₀ + ε / 2)) := by
    have h1 := tendsto_integral_ballHarmonicMeasure_sphere hR
      (continuousOn_discBoundaryLift_sphere hf_hi_cont hf_hi_per hR) hζ_sp
    have hval : discBoundaryLift f_hi ζ = f θ₀ + ε / 2 := by
      rw [discBoundaryLift_polarPoint hf_hi_per hR]
      simp [f_hi, ψ]
    rw [hval] at h1
    exact h1
  have htend_lo : Tendsto (discBrownianDirichletSolution R f_lo)
      (𝓝[Metric.ball 0 R] ζ) (𝓝 (f θ₀ - ε / 2)) := by
    have h1 := tendsto_integral_ballHarmonicMeasure_sphere hR
      (continuousOn_discBoundaryLift_sphere hf_lo_cont hf_lo_per hR) hζ_sp
    have hval : discBoundaryLift f_lo ζ = f θ₀ - ε / 2 := by
      rw [discBoundaryLift_polarPoint hf_lo_per hR]
      simp [f_lo, ψ]
    rw [hval] at h1
    exact h1
  have hev_hi : ∀ᶠ x in 𝓝[Metric.ball 0 R] ζ,
      discBrownianDirichletSolution R f_hi x < f θ₀ + ε :=
    htend_hi.eventually (Iio_mem_nhds (by linarith))
  have hev_lo : ∀ᶠ x in 𝓝[Metric.ball 0 R] ζ,
      f θ₀ - ε < discBrownianDirichletSolution R f_lo x :=
    htend_lo.eventually (Ioi_mem_nhds (by linarith))
  have hlift_meas : Measurable (discBoundaryLift f) := measurable_discBoundaryLift hf_meas
  filter_upwards [self_mem_nhdsWithin, hev_hi, hev_lo] with x hx hx_hi hx_lo
  have hprob := ballHarmonicMeasure_isProbabilityMeasure hR hx
  have hint_f : Integrable (discBoundaryLift f) (ballHarmonicMeasure 2 0 R x) :=
    Integrable.of_bound hlift_meas.aestronglyMeasurable M
      (Eventually.of_forall fun w ↦ by rw [discBoundaryLift_def]; exact hf_bdd _)
  have hint_hi : Integrable (discBoundaryLift f_hi) (ballHarmonicMeasure 2 0 R x) :=
    Integrable.of_bound (measurable_discBoundaryLift hf_hi_cont.measurable).aestronglyMeasurable
      ((|f θ₀| + ε / 2) + A) (Eventually.of_forall fun w ↦ by
        rw [discBoundaryLift_def]
        dsimp [f_hi]
        have hψ1 : ψ (Complex.arg (euclidFin2ToComplex w)) ≤ 1 := Real.sin_sq_le_one _
        have hψ0 : 0 ≤ ψ (Complex.arg (euclidFin2ToComplex w)) := sq_nonneg _
        have h1 : |f θ₀ + ε / 2 + A * ψ (Complex.arg (euclidFin2ToComplex w))| ≤
            |f θ₀ + ε / 2| + |A * ψ (Complex.arg (euclidFin2ToComplex w))| := abs_add_le _ _
        have h2 : |f θ₀ + ε / 2| ≤ |f θ₀| + |ε / 2| := abs_add_le _ _
        rw [abs_of_pos (half_pos hε)] at h2
        rw [abs_mul, abs_of_nonneg hA_nonneg, abs_of_nonneg hψ0] at h1
        nlinarith)
  have hint_lo : Integrable (discBoundaryLift f_lo) (ballHarmonicMeasure 2 0 R x) :=
    Integrable.of_bound (measurable_discBoundaryLift hf_lo_cont.measurable).aestronglyMeasurable
      ((|f θ₀| + ε / 2) + A) (Eventually.of_forall fun w ↦ by
        rw [discBoundaryLift_def]
        dsimp [f_lo]
        have hψ1 : ψ (Complex.arg (euclidFin2ToComplex w)) ≤ 1 := Real.sin_sq_le_one _
        have hψ0 : 0 ≤ ψ (Complex.arg (euclidFin2ToComplex w)) := sq_nonneg _
        have h1 : |f θ₀ - ε / 2 - A * ψ (Complex.arg (euclidFin2ToComplex w))| ≤
            |f θ₀ - ε / 2| + |A * ψ (Complex.arg (euclidFin2ToComplex w))| := abs_sub _ _
        have h2 : |f θ₀ - ε / 2| ≤ |f θ₀| + |ε / 2| := abs_sub _ _
        rw [abs_of_pos (half_pos hε)] at h2
        rw [abs_mul, abs_of_nonneg hA_nonneg, abs_of_nonneg hψ0] at h1
        nlinarith)
  have hle_hi : discBrownianDirichletSolution R f x ≤ discBrownianDirichletSolution R f_hi x :=
    integral_mono hint_f hint_hi fun w ↦ by
      rw [discBoundaryLift_def, discBoundaryLift_def]
      exact (hbounds _).2
  have hge_lo : discBrownianDirichletSolution R f_lo x ≤ discBrownianDirichletSolution R f x :=
    integral_mono hint_lo hint_f fun w ↦ by
      rw [discBoundaryLift_def, discBoundaryLift_def]
      exact (hbounds _).1
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Section 5.1 Regularization by Noise for Bounded Measurable Boundary Data
(`main.tex` lines 776–778)**: for ANY bounded measurable `2π`-periodic boundary function `f : ℝ → ℝ`
(even with jump discontinuities), the Brownian exit expectation
`u(x) = discBrownianDirichletSolution R f x = E[f_lift(B^x_τ)]` equals `discPoissonPolar R f r θ`
at `x = polarPoint r θ`, is `HarmonicOnNhd`, `AnalyticOnNhd ℝ`, and `ContDiffOn ℝ ⊤` throughout
the open disc `Metric.ball 0 R`, and attains `f(θ₀)` at every continuity point `θ₀` of `f`. -/
theorem regularization_by_noise_discontinuous_boundary
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : Fin 2 → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P)
    {R : ℝ} (hR : 0 < R) {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_per : Function.Periodic f (2 * Real.pi))
    (hf_bdd : ∃ M : ℝ, ∀ θ, |f θ| ≤ M) :
    (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
      discBrownianDirichletSolution R f x =
        ∫ ω, discBoundaryLift f (euclideanDisplacedProcess x W
          ((firstExitTime (euclideanDisplacedProcess x W) (Metric.ball 0 R) ω).untopD 0) ω) ∂P) ∧
    (∀ r θ : ℝ, 0 ≤ r → r < R →
      discBrownianDirichletSolution R f (polarPoint r θ) = discPoissonPolar R f r θ) ∧
    HarmonicOnNhd (discBrownianDirichletSolution R f) (Metric.ball 0 R) ∧
    AnalyticOnNhd ℝ (discBrownianDirichletSolution R f) (Metric.ball 0 R) ∧
    ContDiffOn ℝ ⊤ (discBrownianDirichletSolution R f) (Metric.ball 0 R) ∧
    (∀ θ₀ : ℝ, ContinuousAt f θ₀ →
      Tendsto (discBrownianDirichletSolution R f)
        (𝓝[Metric.ball 0 R] polarPoint R θ₀) (𝓝 (f θ₀))) := by
  obtain ⟨M, hf_bddM⟩ := hf_bdd
  have hlift_meas : Measurable (discBoundaryLift f) := measurable_discBoundaryLift hf_meas
  have hbrown : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
      discBrownianDirichletSolution R f x =
        ∫ ω, discBoundaryLift f (euclideanDisplacedProcess x W
          ((firstExitTime (euclideanDisplacedProcess x W) (Metric.ball 0 R) ω).untopD 0) ω) ∂P := by
    intro x hx
    have hmap := hW.map_stopped_firstExitTime_ball_eq_ballHarmonicMeasure hR hx
    obtain ⟨W', ℱ, _, hW'_filt, hW'_cont, _, _, hWW'⟩ := hW.exists_clean_filtered_version
    let X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) := euclideanDisplacedProcess x W'
    let τ : Ω → WithTop ℝ≥0 := firstExitTime X (Metric.ball 0 R)
    have hX_cont : ∀ ω, Continuous (X · ω) :=
      fun ω ↦ continuous_euclideanDisplacedProcess x fun i ↦ hW'_cont i ω
    have hX_adp : Adapted ℱ X := adapted_euclideanDisplacedProcess x fun i ↦ hW'_filt.2.2.1 i
    have hτ_st : IsStoppingTime ℱ τ := hX_adp.isStoppingTime_firstExitTime hX_cont isOpen_ball
    let Z : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ X ((τ ω).untopD 0) ω
    have hZ_meas : Measurable Z :=
      (measurable_stopped_untopD hX_adp hX_cont hτ_st).mono hτ_st.measurableSpace_le le_rfl
    have hae_Z : (fun ω ↦ euclideanDisplacedProcess x W
        ((firstExitTime (euclideanDisplacedProcess x W) (Metric.ball 0 R) ω).untopD 0) ω) =ᵐ[P]
        Z := by
      filter_upwards [hWW'] with ω hω
      have hpath : ∀ t, euclideanDisplacedProcess x W t ω = X t ω :=
        fun t ↦ by ext i; simp [X, hω i t]
      have htime : firstExitTime (euclideanDisplacedProcess x W) (Metric.ball 0 R) ω = τ ω := by
        simp only [τ, firstExitTime_apply]; simp_rw [hpath]
      simp only [Z, htime, hpath]
    rw [Measure.map_congr hae_Z] at hmap
    rw [discBrownianDirichletSolution_def, ← hmap,
      integral_map hZ_meas.aemeasurable hlift_meas.aestronglyMeasurable]
    exact integral_congr_ae (hae_Z.mono fun ω hω ↦ congrArg (discBoundaryLift f) hω.symm)
  have hpolar : ∀ r θ : ℝ, 0 ≤ r → r < R →
      discBrownianDirichletSolution R f (polarPoint r θ) = discPoissonPolar R f r θ :=
    fun r θ hr0 hrR ↦ discBrownianDirichletSolution_polarPoint_eq_discPoissonPolar hR hf_meas
      hf_per hf_bddM hr0 hrR θ
  have hf_int : IntervalIntegrable f volume 0 (2 * Real.pi) :=
    (intervalIntegrable_const (c := M)).mono_fun' hf_meas.aestronglyMeasurable
      (Eventually.of_forall fun θ ↦ by simpa [Real.norm_eq_abs] using hf_bddM θ)
  have hharm : HarmonicOnNhd (discBrownianDirichletSolution R f) (Metric.ball 0 R) := by
    have hsep_harm := harmonicOnNhd_discSeparationCartesian hR hf_per hf_int
    intro x hx
    have hev : discBrownianDirichletSolution R f =ᶠ[𝓝 x] discSeparationCartesian R f := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      have hy_norm : ‖y‖ < R := mem_ball_zero_iff.mp hy
      have hy_polar : polarPoint ‖y‖ (Complex.arg (euclidFin2ToComplex y)) = y := by
        apply euclidFin2ToComplex.injective
        rw [euclidFin2ToComplex_polarPoint, polarComplex_def,
          ← LinearIsometryEquiv.norm_map euclidFin2ToComplex y]
        exact Complex.norm_mul_exp_arg_mul_I (euclidFin2ToComplex y)
      rw [← hy_polar, hpolar ‖y‖ _ (norm_nonneg y) hy_norm,
        discPoissonPolar_eq_discSeparationPolar (norm_nonneg y) hy_norm hf_int,
        ← discSeparationCartesian_polarPoint f (norm_nonneg y)]
    exact (harmonicAt_congr_nhds hev).mpr (hsep_harm x hx)
  exact ⟨hbrown, hpolar, hharm, hharm.analyticOnNhd,
    hharm.analyticOnNhd.contDiffOn isOpen_ball.uniqueDiffOn,
    fun θ₀ hf_ca ↦ tendsto_discBrownianDirichletSolution_of_continuousAt hR hf_meas hf_per
      hf_bddM hf_ca⟩

/-- `2π`-periodic jump-discontinuous step boundary function `1_{sin θ > 0}`, equal to `1` on
`(0, π)` and `0` on `(π, 2π)` (`main.tex` lines 776–778). -/
def unitStepPeriodic (θ : ℝ) : ℝ :=
  if 0 < Real.sin θ then 1 else 0

/-- Definitional unfolding of `unitStepPeriodic`. -/
theorem unitStepPeriodic_def (θ : ℝ) :
    unitStepPeriodic θ = if 0 < Real.sin θ then 1 else 0 := by
  rfl

/-- Pointwise evaluation of `unitStepPeriodic`. -/
@[simp, grind =]
theorem unitStepPeriodic_apply (θ : ℝ) :
    unitStepPeriodic θ = if 0 < Real.sin θ then 1 else 0 := by
  rfl

/-- **Concrete discontinuous step-function regularization witness (`main.tex` lines 776–778)**:
`unitStepPeriodic` is `2π`-periodic, measurable, bounded by `1`, and discontinuous at `0`, yet its
Brownian exit expectation `discBrownianDirichletSolution R unitStepPeriodic` is `HarmonicOnNhd`,
`AnalyticOnNhd ℝ`, and `ContDiffOn ℝ ⊤` on `Metric.ball 0 R` (`R > 0`), takes the exact value
`1 / 2` at the disc center `0`, and converges to `1` at `polarPoint R (π / 2)` and to `0` at
`polarPoint R (3π / 2)`. -/
theorem regularization_by_noise_unitStepPeriodic {R : ℝ} (hR : 0 < R) :
    ¬ Continuous unitStepPeriodic ∧
      HarmonicOnNhd (discBrownianDirichletSolution R unitStepPeriodic) (Metric.ball 0 R) ∧
      AnalyticOnNhd ℝ (discBrownianDirichletSolution R unitStepPeriodic) (Metric.ball 0 R) ∧
      ContDiffOn ℝ ⊤ (discBrownianDirichletSolution R unitStepPeriodic) (Metric.ball 0 R) ∧
      discBrownianDirichletSolution R unitStepPeriodic 0 = 1 / 2 ∧
      Tendsto (discBrownianDirichletSolution R unitStepPeriodic)
        (𝓝[Metric.ball 0 R] polarPoint R (Real.pi / 2)) (𝓝 1) ∧
      Tendsto (discBrownianDirichletSolution R unitStepPeriodic)
        (𝓝[Metric.ball 0 R] polarPoint R (3 * Real.pi / 2)) (𝓝 0) := by
  have hmeas : Measurable unitStepPeriodic :=
    Measurable.ite (isOpen_lt continuous_const Real.continuous_sin).measurableSet
      measurable_const measurable_const
  have hper : Function.Periodic unitStepPeriodic (2 * Real.pi) := fun θ ↦ by
    simp only [unitStepPeriodic_apply, Real.sin_add_two_pi]
  have hbdd : ∀ θ : ℝ, |unitStepPeriodic θ| ≤ 1 := fun θ ↦ by
    simp only [unitStepPeriodic_apply]
    split_ifs <;> norm_num
  have hnot_cont : ¬ Continuous unitStepPeriodic := by
    intro hc
    have ht : Tendsto unitStepPeriodic (𝓝[Set.Ioo 0 Real.pi] 0) (𝓝 (unitStepPeriodic 0)) :=
      (hc.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have hev : unitStepPeriodic =ᶠ[𝓝[Set.Ioo 0 Real.pi] 0] fun _ ↦ (1 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with θ hθ
      simp [unitStepPeriodic_apply, Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2]
    have hne : (𝓝[Set.Ioo 0 Real.pi] (0 : ℝ)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo Real.pi_pos.ne]
      exact ⟨le_rfl, Real.pi_pos.le⟩
    have h10 : unitStepPeriodic 0 = 1 :=
      tendsto_nhds_unique ht (tendsto_const_nhds.congr' hev.symm)
    simp [unitStepPeriodic_apply] at h10
  obtain ⟨_, hpolar, hharm, hana, hcd, hbdry⟩ :=
    regularization_by_noise_discontinuous_boundary
      (isIndepBrownian_piGluedWienerProcess (Fin 2)) hR hmeas hper ⟨1, hbdd⟩
  have hcenter : discBrownianDirichletSolution R unitStepPeriodic 0 = 1 / 2 := by
    rw [← polarPoint_zero_left 0, hpolar 0 0 le_rfl hR, discPoissonPolar_def]
    have hker : ∀ φ : ℝ, polarPoissonKernel R 0 (0 - φ) * unitStepPeriodic φ =
        unitStepPeriodic φ := fun φ ↦ by
      rw [polarPoissonKernel_zero_radius hR.ne', one_mul]
    simp_rw [hker]
    have hint01 : IntervalIntegrable unitStepPeriodic volume 0 Real.pi :=
      (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hmeas.aestronglyMeasurable
        (Eventually.of_forall fun θ ↦ by simpa [Real.norm_eq_abs] using hbdd θ)
    have hint12 : IntervalIntegrable unitStepPeriodic volume Real.pi (2 * Real.pi) :=
      (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hmeas.aestronglyMeasurable
        (Eventually.of_forall fun θ ↦ by simpa [Real.norm_eq_abs] using hbdd θ)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint01 hint12
    rw [← hsplit]
    have h_first : ∫ φ in (0 : ℝ)..Real.pi, unitStepPeriodic φ = Real.pi := by
      have hae : ∀ᵐ φ ∂volume, φ ∈ Set.uIoc 0 Real.pi → unitStepPeriodic φ = 1 := by
        have hne : ∀ᵐ φ ∂volume, φ ≠ Real.pi := ae_iff.mpr (by simp)
        filter_upwards [hne] with φ hne_pi hφ
        rw [Set.uIoc_of_le Real.pi_pos.le] at hφ
        have hlt : φ < Real.pi := lt_of_le_of_ne hφ.2 hne_pi
        simp [unitStepPeriodic_apply, Real.sin_pos_of_pos_of_lt_pi hφ.1 hlt]
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul, mul_one]
    have h_second : ∫ φ in Real.pi..(2 * Real.pi), unitStepPeriodic φ = 0 := by
      have hae : ∀ᵐ φ ∂volume, φ ∈ Set.uIoc Real.pi (2 * Real.pi) → unitStepPeriodic φ = 0 := by
        have hne : ∀ᵐ φ ∂volume, φ ≠ 2 * Real.pi := ae_iff.mpr (by simp)
        filter_upwards [hne] with φ hne_2pi hφ
        rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hφ
        have hlt : φ < 2 * Real.pi := lt_of_le_of_ne hφ.2 hne_2pi
        have hneg : Real.sin φ < 0 := by
          have hpos : 0 < Real.sin (φ - Real.pi) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.1]) (by linarith)
          rw [Real.sin_sub_pi] at hpos
          linarith
        simp [unitStepPeriodic_apply, not_lt.mpr hneg.le]
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
    rw [h_first, h_second, add_zero]
    field_simp [Real.pi_pos.ne']
  have hca_pi2 : ContinuousAt unitStepPeriodic (Real.pi / 2) := by
    have hev : unitStepPeriodic =ᶠ[𝓝 (Real.pi / 2)] fun _ ↦ (1 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds
        (show Real.pi / 2 ∈ Set.Ioo (0 : ℝ) Real.pi by constructor <;> linarith [Real.pi_pos])]
        with φ hφ
      simp [unitStepPeriodic_apply, Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2]
    exact continuousAt_const.congr hev.symm
  have hca_3pi2 : ContinuousAt unitStepPeriodic (3 * Real.pi / 2) := by
    have hev : unitStepPeriodic =ᶠ[𝓝 (3 * Real.pi / 2)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds
        (show 3 * Real.pi / 2 ∈ Set.Ioo Real.pi (2 * Real.pi) by
          constructor <;> linarith [Real.pi_pos])]
        with φ hφ
      have hneg : Real.sin φ < 0 := by
        have hpos : 0 < Real.sin (φ - Real.pi) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.1]) (by linarith [hφ.2])
        rw [Real.sin_sub_pi] at hpos
        linarith
      simp [unitStepPeriodic_apply, not_lt.mpr hneg.le]
    exact continuousAt_const.congr hev.symm
  have hval_pi2 : unitStepPeriodic (Real.pi / 2) = 1 := by
    simp [unitStepPeriodic_apply, Real.sin_pi_div_two]
  have hval_3pi2 : unitStepPeriodic (3 * Real.pi / 2) = 0 := by
    have hsin : Real.sin (3 * Real.pi / 2) = -1 := by
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two]
    simp [unitStepPeriodic_apply, hsin]
  exact ⟨hnot_cont, hharm, hana, hcd, hcenter,
    hval_pi2 ▸ hbdry (Real.pi / 2) hca_pi2,
    hval_3pi2 ▸ hbdry (3 * Real.pi / 2) hca_3pi2⟩

end Papers.arxiv_2508_11896

end
