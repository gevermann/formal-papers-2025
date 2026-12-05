module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen-fan Wang, Yu Tu, Kai Zhang, Dai Zhou,
   Onur Bilgen, "An adaptive switch strategy for acquisition functions in Bayesian optimization
   of wind farm layout", arXiv:2502.10778 (v1), https://arxiv.org/abs/2502.10778v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Papers.arxiv_2502_10778.OptimizationFramework
public import Papers.arxiv_2502_10778.WakeAerodynamics

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Discrete WFLO Benchmark Domains, WFLO BO Trajectory, and High-Fidelity CFD Setup

This module formalizes under standard Lean axioms the discrete low-fidelity wind farm layout
optimization (WFLO) benchmark cases, an end-to-end multi-step Kriging-coupled WFLO adaptive-switch
BO trajectory, and the high-fidelity computational fluid dynamics (CFD) setup from Wang, Tu, Zhang,
Zhou, and Bilgen, `arXiv:2502.10778v1`:

1. **Discrete WFLO candidate grids & Case I–III domains (`euclideanPlanarDist`, `discreteGridPoint`,
   `discreteGridSites`, `caseIBox`, `caseIIDisk`, `CaseSpecification`)**: $1D \times 1D$ discrete
   grid enumeration and cardinality $m^2$, strict Euclidean inclusion $\mathrm{caseIIDisk}(D)
   \subsetneq \mathrm{caseIBox}(D)$ with corner exclusion $(0, 0) \notin \mathrm{caseIIDisk}(D)$,
   exact two-dimensional Lebesgue area ratio $\pi / 4 < 1$, global maximum attainment for
   `annualEnergyProduction` over feasible pairwise-distinct layouts in Cases I–II, and Case I–III
   settings (`16`/`16`/`25` turbines and `160`/`160`/`250` initial samples).
2. **High-fidelity CFD cylinder & atmospheric power-law inlet (`cfdFarmBox`,
   `cfdCylindricalDomain`, `cfdDomainVolume`, `cfdHubHeight`, `cfdShearRate`, `cfdPowerLawInlet`,
   `table_high_results_check`)**: enclosure of the $8D \times 8D$ wind farm inside the
   $24D$-diameter ($12D$-radius), $5D$-tall circular cylinder ($4\sqrt{2} < 12$), $z$-axis
   rotational symmetry across wind-rose directions, exact three-dimensional Lebesgue volume
   $720\pi D^3$, divergence-free incompressibility via `isIncompressible_streamwise_shear`,
   hub-height normalization $U_{\mathrm{in}}(z_0) = U_\infty$, strict vertical monotonicity and
   concavity for $0 < \alpha < 1$ ($\alpha = 0.14$, $z_0 = 90\,\mathrm{m}$), and CFD simulation
   accounting ($80 + 221 = 301$ AEP calls, $301 \times 8 = 2408$ directional CFD runs).
3. **End-to-end Kriging-coupled WFLO adaptive-switch BO trajectory
   (`exists_wflo_krigingBORun_switch_witness`)**: two-turbine WFLO problem with strictly positive
   directional power map `Ps > 0`, initialized via `constrainedLHS` and driven directly by
   `krigingBORun` (`pickMSPKriging`, `pickMESKriging`, `evalMESKriging` on
   `siteAnnualEnergyProduction` under `{ wfloCaseSettings with K := 1 }`), executing an active
   `mspAcquisition` step, triggering `mspSwitchTriggered` at $\epsilon = 0$, switching to
   `pickMESKriging`, strictly improving `bestObservedValue` across both active steps, and halting
   with `.stoppedMES` at $\sup_{x \in D} f(x)$.

## Main declarations

* `euclideanPlanarDist`, `euclideanPlanarDist_eq_complex_dist`, `discreteGridPoint`,
  `discreteGridSites`, `natCard_discreteGridSites`, `caseIBox`, `caseIIDisk`,
  `caseIIDisk_ssubset_caseIBox`, `volume_caseIBox`, `volume_caseIIDisk`, `caseIIDisk_area_ratio`,
  `caseI_discrete_global_optimum_exists`, `caseII_discrete_global_optimum_exists`,
  `CaseSpecification`, `caseISpec`, `caseIISpec`, `caseIIISpec`.
* `cfdFarmBox`, `cfdCylindricalDomain`, `cfdFarm_subset_cfdCylinder`, `rotateAboutZ`,
  `cfdCylindricalDomain_rotateZ_iff`, `cfdDomainVolume`, `volume_cfdCylindricalDomain`,
  `cfdHubHeight`, `cfdShearRate`, `cfdPowerLawInlet`, `isIncompressible_cfdPowerLawInlet`,
  `cfdPowerLawInlet_hub_eq`, `cfdPowerLawInlet_strictMono_z`, `cfdPowerLawInlet_strictConcave_z`,
  `table_high_results_check`.
* `exists_wflo_krigingBORun_switch_witness`.

## Source correspondence

* `\label{sec:case_studies}`,
  `\label{tab:results}` (`main.tex` lines 562–713): discrete candidate grids, Case I–III domains,
  area ratio, global optimum attainment, `CaseSpecification`, and
  `exists_wflo_krigingBORun_switch_witness`.
* `\label{sec:high}`, `\label{tab:high_results}` (`main.tex` lines
  716–771): `cfdFarmBox`, `cfdCylindricalDomain`, volume, `cfdPowerLawInlet`, and
  `table_high_results_check`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2502_10778

/-! ### Discrete WFLO candidate grids and Case I–III domain geometry -/

section DiscreteWFLOCases

/-- Euclidean $\ell_2$ distance on $\mathbb{R} \times \mathbb{R}$. -/
noncomputable def euclideanPlanarDist (p q : ℝ × ℝ) : ℝ :=
  √((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

lemma euclideanPlanarDist_def (p q : ℝ × ℝ) :
    euclideanPlanarDist p q = √((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := rfl

/-- `euclideanPlanarDist` is nonnegative for all planar point pairs. -/
theorem euclideanPlanarDist_nonneg (p q : ℝ × ℝ) : 0 ≤ euclideanPlanarDist p q :=
  Real.sqrt_nonneg _

@[simp, grind =] theorem euclideanPlanarDist_self (p : ℝ × ℝ) : euclideanPlanarDist p p = 0 := by
  simp [euclideanPlanarDist_def]

/-- Exact identification of `euclideanPlanarDist` with the metric distance on $\mathbb{C}$. -/
theorem euclideanPlanarDist_eq_complex_dist (p q : ℝ × ℝ) :
    euclideanPlanarDist p q =
      dist (Complex.measurableEquivRealProd.symm p) (Complex.measurableEquivRealProd.symm q) := by
  rw [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.measurableEquivRealProd_symm_apply, sq,
    euclideanPlanarDist_def]

/-- Enumeration `(i, j) ↦ (i D, j D)` of $1D \times 1D$ candidate positions on an $m \times m$
grid. -/
def discreteGridPoint {m : ℕ} (Drotor : ℝ) (ij : Fin m × Fin m) : ℝ × ℝ :=
  ((ij.1 : ℝ) * Drotor, (ij.2 : ℝ) * Drotor)

/-- Discrete candidate site set $\{ (i D, j D) \mid i, j \in \mathrm{Fin}\, m \}$. -/
def discreteGridSites (m : ℕ) (Drotor : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ i j : Fin m, p = ((i : ℝ) * Drotor, (j : ℝ) * Drotor)}

lemma discreteGridSites_def (m : ℕ) (Drotor : ℝ) :
    discreteGridSites m Drotor =
      {p | ∃ i j : Fin m, p = ((i : ℝ) * Drotor, (j : ℝ) * Drotor)} := rfl

/-- `discreteGridSites m Drotor` coincides with the range of `discreteGridPoint Drotor`. -/
theorem discreteGridSites_eq_range (m : ℕ) (Drotor : ℝ) :
    discreteGridSites m Drotor = Set.range (discreteGridPoint (m := m) Drotor) := by
  ext p
  simp only [discreteGridSites_def, Set.mem_ofPred_eq, Set.mem_range, discreteGridPoint,
    Prod.exists]
  exact ⟨fun ⟨a, b, h⟩ ↦ ⟨a, b, h.symm⟩, fun ⟨a, b, h⟩ ↦ ⟨a, b, h.symm⟩⟩

/-- For any nonzero rotor spacing `Drotor ≠ 0`, `discreteGridPoint Drotor` is injective. -/
theorem injective_discreteGridPoint {m : ℕ} {Drotor : ℝ} (hD : Drotor ≠ 0) :
    Function.Injective (discreteGridPoint (m := m) Drotor) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
  simp only [discreteGridPoint, Prod.mk.injEq] at heq
  have hi : (i₁ : ℕ) = (i₂ : ℕ) := by exact_mod_cast mul_right_cancel₀ hD heq.1
  have hj : (j₁ : ℕ) = (j₂ : ℕ) := by exact_mod_cast mul_right_cancel₀ hD heq.2
  exact Prod.ext (Fin.ext hi) (Fin.ext hj)

/-- Every discrete grid site set `discreteGridSites m Drotor` is finite. -/
theorem finite_discreteGridSites (m : ℕ) (Drotor : ℝ) : (discreteGridSites m Drotor).Finite := by
  rw [discreteGridSites_eq_range]; exact Set.finite_range _

/-- For `Drotor ≠ 0`, `discreteGridSites m Drotor` has exact cardinality `m ^ 2`. -/
theorem natCard_discreteGridSites (m : ℕ) {Drotor : ℝ} (hD : Drotor ≠ 0) :
    Nat.card (discreteGridSites m Drotor) = m ^ 2 := by
  rw [discreteGridSites_eq_range]
  have e := Equiv.ofInjective _ (injective_discreteGridPoint (m := m) hD)
  rw [← Nat.card_congr e]; simp [sq]

/-- Case I rectangular boundary $[0, 18D] \times [0, 18D] \subseteq \mathbb{R} \times \mathbb{R}$.
-/
def caseIBox (Drotor : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ 18 * Drotor ∧ 0 ≤ p.2 ∧ p.2 ≤ 18 * Drotor}

lemma caseIBox_def (Drotor : ℝ) :
    caseIBox Drotor = {p | 0 ≤ p.1 ∧ p.1 ≤ 18 * Drotor ∧ 0 ≤ p.2 ∧ p.2 ≤ 18 * Drotor} := rfl

@[simp, grind =] theorem mem_caseIBox {Drotor : ℝ} {p : ℝ × ℝ} :
    p ∈ caseIBox Drotor ↔ 0 ≤ p.1 ∧ p.1 ≤ 18 * Drotor ∧ 0 ≤ p.2 ∧ p.2 ≤ 18 * Drotor := Iff.rfl

/-- Every $m \times m$ discrete grid with $m \le 19$ and $D \ge 0$ lies inside `caseIBox Drotor`. -/
theorem discreteGridSites_subset_caseIBox {m : ℕ} (hm : m ≤ 19) {Drotor : ℝ} (hD : 0 ≤ Drotor) :
    discreteGridSites m Drotor ⊆ caseIBox Drotor := by
  rintro p ⟨i, j, rfl⟩
  have hi : (i : ℝ) ≤ 18 := by exact_mod_cast (show i.1 ≤ 18 by omega)
  have hj : (j : ℝ) ≤ 18 := by exact_mod_cast (show j.1 ≤ 18 by omega)
  exact ⟨by positivity, by nlinarith, by positivity, by nlinarith⟩

/-- Case II circular boundary of diameter $18D$ centered at $(9D, 9D)$. -/
noncomputable def caseIIDisk (Drotor : ℝ) : Set (ℝ × ℝ) :=
  {p | euclideanPlanarDist p (9 * Drotor, 9 * Drotor) ≤ 9 * Drotor}

lemma caseIIDisk_def (Drotor : ℝ) :
    caseIIDisk Drotor = {p | euclideanPlanarDist p (9 * Drotor, 9 * Drotor) ≤ 9 * Drotor} := rfl

theorem mem_caseIIDisk_iff_sq {Drotor : ℝ} (hD : 0 ≤ Drotor) {p : ℝ × ℝ} :
    p ∈ caseIIDisk Drotor ↔
      (p.1 - 9 * Drotor) ^ 2 + (p.2 - 9 * Drotor) ^ 2 ≤ (9 * Drotor) ^ 2 := by
  rw [caseIIDisk_def, Set.mem_ofPred_eq, euclideanPlanarDist_def]
  exact Real.sqrt_le_left (by positivity)

/-- The circular domain `caseIIDisk Drotor` is inscribed inside `caseIBox Drotor`. -/
theorem caseIIDisk_subset_caseIBox (Drotor : ℝ) : caseIIDisk Drotor ⊆ caseIBox Drotor := by
  intro p hp
  rw [caseIIDisk_def, Set.mem_ofPred_eq] at hp
  have hD : 0 ≤ Drotor := by linarith [euclideanPlanarDist_nonneg p (9 * Drotor, 9 * Drotor)]
  have hsq := (mem_caseIIDisk_iff_sq hD).mp hp
  have hx : (p.1 - 9 * Drotor) ^ 2 ≤ (9 * Drotor) ^ 2 := by nlinarith [sq_nonneg (p.2 - 9 * Drotor)]
  have hy : (p.2 - 9 * Drotor) ^ 2 ≤ (9 * Drotor) ^ 2 := by nlinarith [sq_nonneg (p.1 - 9 * Drotor)]
  have hax := abs_le_of_sq_le_sq' hx (by positivity)
  have hay := abs_le_of_sq_le_sq' hy (by positivity)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Strict inclusion `caseIIDisk Drotor ⊂ caseIBox Drotor` with `(0, 0)` excluded from the disk. -/
theorem caseIIDisk_ssubset_caseIBox {Drotor : ℝ} (hD : 0 < Drotor) :
    caseIIDisk Drotor ⊂ caseIBox Drotor ∧
      (0, 0) ∈ caseIBox Drotor ∧ (0, 0) ∉ caseIIDisk Drotor := by
  have h0_box : ((0 : ℝ), (0 : ℝ)) ∈ caseIBox Drotor :=
    ⟨le_rfl, by positivity, le_rfl, by positivity⟩
  have h0_not : ((0 : ℝ), (0 : ℝ)) ∉ caseIIDisk Drotor := by
    rw [mem_caseIIDisk_iff_sq hD.le]; intro hle; nlinarith [sq_pos_of_pos hD]
  exact ⟨Set.ssubset_iff_subset_ne.mpr ⟨caseIIDisk_subset_caseIBox Drotor,
    fun heq ↦ h0_not (heq ▸ h0_box)⟩, h0_box, h0_not⟩

/-- Exact two-dimensional Lebesgue area `(18 Drotor) ^ 2` of `caseIBox Drotor` for `0 ≤ Drotor`. -/
theorem volume_caseIBox {Drotor : ℝ} (hD : 0 ≤ Drotor) :
    volume (caseIBox Drotor) = ENNReal.ofReal ((18 * Drotor) ^ 2) := by
  have hprod : caseIBox Drotor = Set.Icc 0 (18 * Drotor) ×ˢ Set.Icc 0 (18 * Drotor) := by
    ext p; simp only [caseIBox_def, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc]
    tauto
  rw [hprod, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero,
    ← ENNReal.ofReal_mul (by positivity), sq]

/-- Exact two-dimensional Lebesgue area `π * (9 Drotor) ^ 2` of `caseIIDisk Drotor`. -/
theorem volume_caseIIDisk {Drotor : ℝ} (hD : 0 ≤ Drotor) :
    volume (caseIIDisk Drotor) = ENNReal.ofReal (Real.pi * (9 * Drotor) ^ 2) := by
  have hpre : caseIIDisk Drotor =
      Complex.measurableEquivRealProd.symm ⁻¹'
        Metric.closedBall (Complex.measurableEquivRealProd.symm (9 * Drotor, 9 * Drotor))
          (9 * Drotor) := by
    ext p; simp [caseIIDisk_def, euclideanPlanarDist_eq_complex_dist, Metric.mem_closedBall]
  rw [hpre, Complex.volume_preserving_equiv_real_prod.symm.measure_preimage
    measurableSet_closedBall.nullMeasurableSet, Complex.volume_closedBall,
    ← ENNReal.ofReal_pow (by positivity), ← NNReal.coe_real_pi, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]

/-- For `0 < Drotor`, the area ratio between `caseIIDisk Drotor` and `caseIBox Drotor` is `π / 4`.
-/
theorem caseIIDisk_area_ratio {Drotor : ℝ} (hD : 0 < Drotor) :
    (volume (caseIIDisk Drotor)).toReal / (volume (caseIBox Drotor)).toReal = Real.pi / 4 ∧
      Real.pi / 4 < 1 := by
  rw [volume_caseIIDisk hD.le, volume_caseIBox hD.le,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  refine ⟨?_, by linarith [Real.pi_lt_four]⟩
  have hne : Drotor ^ 2 ≠ 0 := pow_ne_zero 2 hD.ne'
  field_simp [hne]; ring

/-- For any finite candidate site set `G`, the subtype of feasible `N`-turbine layouts is finite. -/
theorem finite_feasibleLayouts {G : Set (ℝ × ℝ)} (hG : G.Finite) (N : ℕ) :
    Finite {L : TurbineLayout N // IsFeasibleLayout G L} := by
  have : Finite G := hG.to_subtype
  let e : {L : TurbineLayout N // IsFeasibleLayout G L} ≃ (Fin N → G) :=
    { toFun := fun L i ↦ ⟨L.1 i, isFeasibleLayout_iff.mp L.2 i⟩
      invFun := fun g ↦ ⟨fun i ↦ (g i).1, isFeasibleLayout_iff.mpr fun i ↦ (g i).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Finite.of_equiv (Fin N → G) e.symm

theorem nonempty_injective_feasibleLayout_iff {G : Set (ℝ × ℝ)} (hG : G.Finite) (N : ℕ) :
    Nonempty {L : TurbineLayout N // IsFeasibleLayout G L ∧ Function.Injective L} ↔
      N ≤ Nat.card G := by
  have : Fintype G := hG.fintype
  rw [Nat.card_eq_fintype_card]
  constructor
  · rintro ⟨⟨L, hfeas, hinj⟩⟩
    have hinjG : Function.Injective (fun i : Fin N ↦
        (⟨L i, isFeasibleLayout_iff.mp hfeas i⟩ : G)) := fun i j hij ↦
      hinj (congrArg Subtype.val hij)
    simpa using Fintype.card_le_of_injective _ hinjG
  · intro hle
    have hcard : Fintype.card (Fin N) ≤ Fintype.card G := by simpa using hle
    obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
    exact ⟨⟨fun i ↦ (emb i).1, isFeasibleLayout_iff.mpr fun i ↦ (emb i).2,
      fun i j hij ↦ emb.injective (Subtype.ext hij)⟩⟩

/-- **Discrete Global Optimum Attainment** on any finite site set `G` with `N ≤ Nat.card G`. -/
theorem exists_globalMax_annualEnergyProduction {G : Set (ℝ × ℝ)} (hG : G.Finite) {N M : ℕ}
    (hN : N ≤ Nat.card G) (P : Fin M → TurbineLayout N → Fin N → ℝ) (freq : Fin M → ℝ) :
    (∃ LOpt : TurbineLayout N,
      IsFeasibleLayout G LOpt ∧ Function.Injective LOpt ∧
      IsMaxOn (annualEnergyProduction P freq)
        {L | IsFeasibleLayout G L ∧ Function.Injective L} LOpt) ∧
    ((N = 0 ∨ G.Nonempty) →
      ∃ LAll : TurbineLayout N,
        IsFeasibleLayout G LAll ∧
        IsMaxOn (annualEnergyProduction P freq) {L | IsFeasibleLayout G L} LAll) := by
  have : Finite {L : TurbineLayout N // IsFeasibleLayout G L} := finite_feasibleLayouts hG N
  have hSetInj_fin : {L : TurbineLayout N | IsFeasibleLayout G L ∧ Function.Injective L}.Finite :=
    Set.Finite.subset (Set.toFinite {L : TurbineLayout N | IsFeasibleLayout G L}) fun _ h ↦ h.1
  obtain ⟨⟨L₀, h₀⟩⟩ := (nonempty_injective_feasibleLayout_iff hG N).mpr hN
  obtain ⟨LOpt, hLOpt_mem, hLOpt_max⟩ :=
    hSetInj_fin.exists_maximalFor (annualEnergyProduction P freq) _ ⟨L₀, h₀⟩
  refine ⟨⟨LOpt, hLOpt_mem.1, hLOpt_mem.2, isMaxOn_iff.mpr fun L hL ↦
    le_of_not_gt fun hgt ↦ not_le.mpr hgt (hLOpt_max hL hgt.le)⟩, fun hne ↦ ?_⟩
  have hSetAll_fin : {L : TurbineLayout N | IsFeasibleLayout G L}.Finite := Set.toFinite _
  have hSetAll_ne : {L : TurbineLayout N | IsFeasibleLayout G L}.Nonempty := by
    rcases hne with rfl | ⟨p₀, hp₀⟩
    · exact ⟨Fin.elim0, isFeasibleLayout_iff.mpr fun i ↦ Fin.elim0 i⟩
    · exact ⟨fun _ ↦ p₀, isFeasibleLayout_iff.mpr fun _ ↦ hp₀⟩
  obtain ⟨LAll, hLAll_mem, hLAll_max⟩ :=
    hSetAll_fin.exists_maximalFor (annualEnergyProduction P freq) _ hSetAll_ne
  exact ⟨LAll, hLAll_mem, isMaxOn_iff.mpr fun L hL ↦
    le_of_not_gt fun hgt ↦ not_le.mpr hgt (hLAll_max hL hgt.le)⟩

/-- **Case I Discrete Global Optimum Attainment** for `16` distinct turbines on `18 × 18`. -/
theorem caseI_discrete_global_optimum_exists {Drotor : ℝ} (hD : 0 < Drotor) {M : ℕ}
    (P : Fin M → TurbineLayout 16 → Fin 16 → ℝ) (freq : Fin M → ℝ) :
    ∃ LOpt : TurbineLayout 16,
      IsFeasibleLayout (discreteGridSites 18 Drotor) LOpt ∧
      IsFeasibleLayout (caseIBox Drotor) LOpt ∧ Function.Injective LOpt ∧
      IsMaxOn (annualEnergyProduction P freq)
        {L | IsFeasibleLayout (discreteGridSites 18 Drotor) L ∧ Function.Injective L} LOpt := by
  have hcard : 16 ≤ Nat.card (discreteGridSites 18 Drotor) := by
    rw [natCard_discreteGridSites 18 hD.ne']; norm_num
  obtain ⟨⟨LOpt, hFeas, hInj, hMax⟩, _⟩ :=
    exists_globalMax_annualEnergyProduction (finite_discreteGridSites 18 Drotor) hcard P freq
  exact ⟨LOpt, hFeas, hFeas.mono (discreteGridSites_subset_caseIBox (by decide) hD.le), hInj, hMax⟩

/-- **Case II Discrete Global Optimum Attainment** on `discreteGridSites 19 ∩ caseIIDisk`. -/
theorem caseII_discrete_global_optimum_exists {Drotor : ℝ} (hD : 0 < Drotor) {M : ℕ}
    (P : Fin M → TurbineLayout 16 → Fin 16 → ℝ) (freq : Fin M → ℝ) :
    let G := discreteGridSites 19 Drotor ∩ caseIIDisk Drotor
    ∃ LOpt : TurbineLayout 16,
      IsFeasibleLayout G LOpt ∧ IsFeasibleLayout (caseIIDisk Drotor) LOpt ∧
      Function.Injective LOpt ∧
      IsMaxOn (annualEnergyProduction P freq)
        {L | IsFeasibleLayout G L ∧ Function.Injective L} LOpt := by
  let G := discreteGridSites 19 Drotor ∩ caseIIDisk Drotor
  have hG_fin : G.Finite := (finite_discreteGridSites 19 Drotor).inter_of_left _
  have : Fintype G := hG_fin.fintype
  let subGrid : Fin 4 × Fin 4 → G := fun p ↦
    ⟨(((7 + p.1.1 : ℕ) : ℝ) * Drotor, ((7 + p.2.1 : ℕ) : ℝ) * Drotor),
      ⟨⟨⟨7 + p.1.1, by omega⟩, ⟨7 + p.2.1, by omega⟩, rfl⟩, by
        rw [mem_caseIIDisk_iff_sq hD.le]
        have ha : (((7 + p.1.1 : ℕ) : ℝ) - 9) ^ 2 ≤ 4 := by
          rcases p with ⟨a, b⟩; fin_cases a <;> norm_num
        have hb : (((7 + p.2.1 : ℕ) : ℝ) - 9) ^ 2 ≤ 4 := by
          rcases p with ⟨a, b⟩; fin_cases b <;> norm_num
        have hsum : (((7 + p.1.1 : ℕ) : ℝ) * Drotor - 9 * Drotor) ^ 2 +
            (((7 + p.2.1 : ℕ) : ℝ) * Drotor - 9 * Drotor) ^ 2 =
            ((((7 + p.1.1 : ℕ) : ℝ) - 9) ^ 2 + (((7 + p.2.1 : ℕ) : ℝ) - 9) ^ 2) *
              Drotor ^ 2 := by ring
        rw [hsum]; nlinarith [sq_nonneg Drotor]⟩⟩
  have hsub_inj : Function.Injective subGrid := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
    have hval := congrArg Subtype.val heq
    simp only [subGrid, Prod.mk.injEq] at hval
    have ha : 7 + a₁.1 = 7 + a₂.1 := by exact_mod_cast mul_right_cancel₀ hD.ne' hval.1
    have hb : 7 + b₁.1 = 7 + b₂.1 := by exact_mod_cast mul_right_cancel₀ hD.ne' hval.2
    exact Prod.ext (Fin.ext (Nat.add_left_cancel ha)) (Fin.ext (Nat.add_left_cancel hb))
  have hcard : 16 ≤ Nat.card G := by
    rw [Nat.card_eq_fintype_card]
    have h16 : Fintype.card (Fin 4 × Fin 4) = 16 := by decide
    rw [← h16]; exact Fintype.card_le_of_injective subGrid hsub_inj
  obtain ⟨⟨LOpt, hFeas, hInj, hMax⟩, _⟩ :=
    exists_globalMax_annualEnergyProduction hG_fin hcard P freq
  exact ⟨LOpt, hFeas, hFeas.mono Set.inter_subset_right, hInj, hMax⟩

/-- Low-fidelity wind farm layout optimization case specification. -/
@[ext]
structure CaseSpecification where
  /-- Number of wind turbines $N$ placed in the farm. -/
  numTurbines : ℕ
  /-- Size of the initial sampling design before sequential Bayesian optimization. -/
  initialSampleSize : ℕ
  /-- Whether non-rectangular boundary constraints require constrained Latin hypercube sampling. -/
  requiresConstrainedLHS : Bool
  /-- Shared adaptive-switch Bayesian optimization hyperparameters. -/
  settings : BOConfig

/-- Case I ($16$ turbines in rectangular boundary, standard LHS). -/
noncomputable def caseISpec : CaseSpecification := ⟨16, 160, false, wfloCaseSettings⟩

/-- Case II ($16$ turbines in circular boundary, constrained LHS). -/
noncomputable def caseIISpec : CaseSpecification := ⟨16, 160, true, wfloCaseSettings⟩

/-- Case III ($25$ turbines in irregular boundary, constrained LHS). -/
noncomputable def caseIIISpec : CaseSpecification := ⟨25, 250, true, wfloCaseSettings⟩

/-- Exact `10 ×` initial sample sizing and active-budget feasibility across Cases I–III. -/
theorem wflo_caseSpecs_consistent :
    caseISpec.initialSampleSize = 10 * caseISpec.numTurbines ∧
    caseIISpec.initialSampleSize = 10 * caseIISpec.numTurbines ∧
    caseIIISpec.initialSampleSize = 10 * caseIIISpec.numTurbines ∧
    caseISpec.initialSampleSize < caseISpec.settings.nMax ∧
    caseIISpec.initialSampleSize < caseIISpec.settings.nMax ∧
    caseIIISpec.initialSampleSize < caseIIISpec.settings.nMax := by
  simp [caseISpec, caseIISpec, caseIIISpec]

end DiscreteWFLOCases

/-! ### High-fidelity CFD cylindrical domain, atmospheric power-law inlet, and budget checks -/

section HighFidelityCFD

/-- Centered $8D \times 8D$ horizontal wind-farm square $[-4D, 4D]^2 \subseteq \mathbb{R} \times
\mathbb{R}$. -/
def cfdFarmBox (Drotor : ℝ) : Set (ℝ × ℝ) :=
  {p | -4 * Drotor ≤ p.1 ∧ p.1 ≤ 4 * Drotor ∧ -4 * Drotor ≤ p.2 ∧ p.2 ≤ 4 * Drotor}

lemma cfdFarmBox_def (Drotor : ℝ) :
    cfdFarmBox Drotor =
      {p | -4 * Drotor ≤ p.1 ∧ p.1 ≤ 4 * Drotor ∧ -4 * Drotor ≤ p.2 ∧ p.2 ≤ 4 * Drotor} := rfl

/-- Exact two-dimensional Lebesgue area `(8 Drotor) ^ 2` of `cfdFarmBox Drotor` for `0 ≤ Drotor`.
-/
theorem volume_cfdFarmBox {Drotor : ℝ} (hD : 0 ≤ Drotor) :
    volume (cfdFarmBox Drotor) = ENNReal.ofReal ((8 * Drotor) ^ 2) := by
  have hprod : cfdFarmBox Drotor =
      Set.Icc (-4 * Drotor) (4 * Drotor) ×ˢ Set.Icc (-4 * Drotor) (4 * Drotor) := by
    ext p; simp only [cfdFarmBox_def, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc]
    tauto
  have hsub : 4 * Drotor - -4 * Drotor = 8 * Drotor := by ring
  rw [hprod, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, hsub,
    ← ENNReal.ofReal_mul (by positivity), sq]

/-- Three-dimensional circular cylindrical CFD domain of diameter $24D$ and vertical height $5D$.
-/
noncomputable def cfdCylindricalDomain (Drotor : ℝ) : Set (Fin 3 → ℝ) :=
  {x | euclideanPlanarDist (x 0, x 1) (0, 0) ≤ 12 * Drotor ∧ 0 ≤ x 2 ∧ x 2 ≤ 5 * Drotor}

lemma cfdCylindricalDomain_def (Drotor : ℝ) :
    cfdCylindricalDomain Drotor =
      {x | euclideanPlanarDist (x 0, x 1) (0, 0) ≤ 12 * Drotor ∧ 0 ≤ x 2 ∧ x 2 ≤ 5 * Drotor} := rfl

/-- Enclosure of `cfdFarmBox Drotor` inside `cfdCylindricalDomain Drotor` ($4\sqrt{2} < 12$). -/
theorem cfdFarm_subset_cfdCylinder {Drotor zHub : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ cfdFarmBox Drotor) (hz₀ : 0 ≤ zHub) (hz₅ : zHub ≤ 5 * Drotor) :
    ![p.1, p.2, zHub] ∈ cfdCylindricalDomain Drotor ∧
      (0 < Drotor → euclideanPlanarDist p (0, 0) < 12 * Drotor) := by
  rcases hp with ⟨hx1, hx2, hy1, hy2⟩
  have hD : 0 ≤ Drotor := by linarith
  have hpx_sq : p.1 ^ 2 ≤ 16 * Drotor ^ 2 := by nlinarith
  have hpy_sq : p.2 ^ 2 ≤ 16 * Drotor ^ 2 := by nlinarith
  have hrad_le : √(p.1 ^ 2 + p.2 ^ 2) ≤ 12 * Drotor := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 12 * Drotor)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg Drotor])
  refine ⟨⟨?_, ?_, ?_⟩, fun hDpos ↦ ?_⟩
  · simp [euclideanPlanarDist_def, hrad_le]
  · simpa using hz₀
  · simpa using hz₅
  · simp only [euclideanPlanarDist_def, sub_zero]
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 12 * Drotor)]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith [sq_pos_of_pos hDpos])

/-- Planar rotation around the vertical $z$-axis by inflow angle $\theta$. -/
noncomputable def rotateAboutZ (θ : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1, x 2]

/-- Rotational invariance of `cfdCylindricalDomain Drotor` about the vertical $z$-axis. -/
theorem cfdCylindricalDomain_rotateZ_iff (Drotor θ : ℝ) (x : Fin 3 → ℝ) :
    rotateAboutZ θ x ∈ cfdCylindricalDomain Drotor ↔ x ∈ cfdCylindricalDomain Drotor := by
  have hrad : (Real.cos θ * x 0 - Real.sin θ * x 1) ^ 2 +
      (Real.sin θ * x 0 + Real.cos θ * x 1) ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    calc (Real.cos θ * x 0 - Real.sin θ * x 1) ^ 2 +
          (Real.sin θ * x 0 + Real.cos θ * x 1) ^ 2
        = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by ring
      _ = x 0 ^ 2 + x 1 ^ 2 := by rw [Real.sin_sq_add_cos_sq, one_mul]
  simp [cfdCylindricalDomain_def, rotateAboutZ, euclideanPlanarDist_def, hrad]

/-- Analytical volume $\pi (12D)^2 (5D) = 720\pi D^3$ of the cylindrical CFD domain. -/
noncomputable def cfdDomainVolume (Drotor : ℝ) : ℝ := Real.pi * (12 * Drotor) ^ 2 * (5 * Drotor)

lemma cfdDomainVolume_def (Drotor : ℝ) :
    cfdDomainVolume Drotor = Real.pi * (12 * Drotor) ^ 2 * (5 * Drotor) := rfl

/-- Closed-form polynomial expression `720 π D^3` for `cfdDomainVolume Drotor`. -/
theorem cfdDomainVolume_eq (Drotor : ℝ) :
    cfdDomainVolume Drotor = 720 * Real.pi * Drotor ^ 3 := by rw [cfdDomainVolume_def]; ring

/-- Exact three-dimensional Lebesgue measure `720 π D^3` of `cfdCylindricalDomain Drotor`. -/
theorem volume_cfdCylindricalDomain {Drotor : ℝ} (hD : 0 ≤ Drotor) :
    volume (cfdCylindricalDomain Drotor) = ENNReal.ofReal (cfdDomainVolume Drotor) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2
  let disk2 : Set (Fin 2 → ℝ) :=
    Complex.measurableEquivPi.symm ⁻¹' Metric.closedBall (0 : ℂ) (12 * Drotor)
  have hpre : cfdCylindricalDomain Drotor = e ⁻¹' (Set.Icc 0 (5 * Drotor) ×ˢ disk2) := by
    ext x
    have hnorm : ∀ a b : ℝ, ‖(a : ℂ) + (b : ℂ) * Complex.I‖ = √(a ^ 2 + b ^ 2) := fun a b ↦ by
      rw [Complex.norm_def, Complex.normSq_add_mul_I]
    simp only [cfdCylindricalDomain_def, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod,
      Set.mem_Icc, e, MeasurableEquiv.piFinSuccAbove_apply, disk2,
      Complex.measurableEquivPi_symm_apply, Metric.mem_closedBall, dist_zero_right, hnorm,
      euclideanPlanarDist_def, sub_zero]
    change (√((x 0) ^ 2 + (x 1) ^ 2) ≤ 12 * Drotor ∧ 0 ≤ x 2 ∧ x 2 ≤ 5 * Drotor) ↔
      (0 ≤ x 2 ∧ x 2 ≤ 5 * Drotor) ∧ √((x 0) ^ 2 + (x 1) ^ 2) ≤ 12 * Drotor
    tauto
  have hmp : MeasurePreserving e (volume : Measure (Fin 3 → ℝ))
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm.symm
  have hdisk_vol : volume disk2 = ENNReal.ofReal (Real.pi * (12 * Drotor) ^ 2) := by
    dsimp only [disk2]
    rw [Complex.volume_preserving_equiv_pi.symm.measure_preimage
      measurableSet_closedBall.nullMeasurableSet, Complex.volume_closedBall,
      ← ENNReal.ofReal_pow (by positivity), ← NNReal.coe_real_pi, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
  rw [hpre, hmp.measure_preimage (measurableSet_Icc.prod
    (Complex.measurableEquivPi.symm.measurable measurableSet_closedBall)).nullMeasurableSet,
    Measure.prod_prod, Real.volume_Icc, sub_zero, hdisk_vol,
    ← ENNReal.ofReal_mul (by positivity), cfdDomainVolume_def]
  congr 1; ring

/-- Reference turbine hub height $z_0 = 90\,\mathrm{m}$ for the NREL 5 MW CFD runs. -/
noncomputable def cfdHubHeight : ℝ := 90

/-- Atmospheric boundary-layer power-law wind-shear exponent $\alpha = 0.14$. -/
noncomputable def cfdShearRate : ℝ := 14 / 100

@[simp, grind =] theorem cfdHubHeight_eq : cfdHubHeight = 90 := rfl
@[simp, grind =] theorem cfdShearRate_eq : cfdShearRate = 14 / 100 := rfl

/-- The wind-shear exponent `cfdShearRate = 0.14` lies strictly in `(0, 1)`. -/
theorem cfdShearRate_mem_Ioo : cfdShearRate ∈ Set.Ioo 0 1 := by simp [cfdShearRate_eq]; norm_num

/-- Streamwise power-law atmospheric boundary-layer inlet velocity
$x \mapsto (U_\infty (x_3 / z_0)^\alpha, 0, 0)$. -/
noncomputable def cfdPowerLawInlet (uInf z0 alpha : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![uInf * (x 2 / z0) ^ alpha, 0, 0]

lemma cfdPowerLawInlet_def (uInf z0 alpha : ℝ) (x : Fin 3 → ℝ) :
    cfdPowerLawInlet uInf z0 alpha x = ![uInf * (x 2 / z0) ^ alpha, 0, 0] := rfl

/-- Divergence-free incompressibility of `cfdPowerLawInlet uInf z0 alpha` on $\mathbb{R}^3$. -/
theorem isIncompressible_cfdPowerLawInlet (uInf z0 alpha : ℝ) :
    IsIncompressible (cfdPowerLawInlet uInf z0 alpha) :=
  isIncompressible_streamwise_shear fun _ z ↦ uInf * (z / z0) ^ alpha

/-- Hub-height normalization `cfdPowerLawInlet uInf z0 alpha x = ![uInf, 0, 0]` when `x 2 = z0 > 0`.
-/
theorem cfdPowerLawInlet_hub_eq (uInf : ℝ) {z0 : ℝ} (hz0 : 0 < z0) (alpha : ℝ)
    {x : Fin 3 → ℝ} (hx : x 2 = z0) :
    cfdPowerLawInlet uInf z0 alpha x 0 = uInf ∧
      cfdPowerLawInlet uInf z0 alpha x = ![uInf, 0, 0] := by
  have h1 : cfdPowerLawInlet uInf z0 alpha x = ![uInf, 0, 0] := by
    rw [cfdPowerLawInlet_def, hx, div_self hz0.ne', Real.one_rpow, mul_one]
  exact ⟨by rw [h1]; rfl, h1⟩

/-- No-slip ground condition `cfdPowerLawInlet uInf z0 alpha x = 0` at `x 2 = 0` for `0 < alpha`. -/
theorem cfdPowerLawInlet_zero_height (uInf z0 : ℝ) {alpha : ℝ} (hα : 0 < alpha)
    {x : Fin 3 → ℝ} (hx : x 2 = 0) : cfdPowerLawInlet uInf z0 alpha x = 0 := by
  ext i; fin_cases i <;> simp [cfdPowerLawInlet_def, hx, Real.zero_rpow hα.ne']

/-- Strict vertical monotonicity of the streamwise inlet velocity for `uInf, z0, alpha > 0`. -/
theorem cfdPowerLawInlet_strictMono_z {uInf z0 alpha : ℝ} (huInf : 0 < uInf) (hz0 : 0 < z0)
    (hα : 0 < alpha) (xCoord yCoord : ℝ) :
    StrictMonoOn (fun z : ℝ ↦ cfdPowerLawInlet uInf z0 alpha ![xCoord, yCoord, z] 0)
        (Set.Ici 0) ∧
      StrictMonoOn (fun z : ℝ ↦ cfdPowerLawInlet uInf z0 alpha ![xCoord, yCoord, z] 0)
        (Set.Ioi 0) := by
  have hIci : StrictMonoOn (fun z : ℝ ↦ cfdPowerLawInlet uInf z0 alpha ![xCoord, yCoord, z] 0)
      (Set.Ici 0) := by
    intro z₁ hz₁ z₂ _ hzlt
    simp only [cfdPowerLawInlet_def, Matrix.cons_val_zero]
    exact mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow (div_nonneg hz₁ hz0.le) (div_lt_div_of_pos_right hzlt hz0) hα) huInf
  exact ⟨hIci, hIci.mono Set.Ioi_subset_Ici_self⟩

/-- Strict vertical concavity of the streamwise inlet velocity for `0 < alpha < 1`. -/
theorem cfdPowerLawInlet_strictConcave_z {uInf z0 alpha : ℝ} (huInf : 0 < uInf) (hz0 : 0 < z0)
    (hα₀ : 0 < alpha) (hα₁ : alpha < 1) (xCoord yCoord : ℝ) :
    StrictConcaveOn ℝ (Set.Ici 0)
        (fun z : ℝ ↦ cfdPowerLawInlet uInf z0 alpha ![xCoord, yCoord, z] 0) ∧
      StrictConcaveOn ℝ (Set.Ioi 0)
        (fun z : ℝ ↦ cfdPowerLawInlet uInf z0 alpha ![xCoord, yCoord, z] 0) := by
  have hIci : StrictConcaveOn ℝ (Set.Ici 0)
      (fun z : ℝ ↦ cfdPowerLawInlet uInf z0 alpha ![xCoord, yCoord, z] 0) := by
    refine ⟨convex_Ici 0, fun z₁ hz₁ z₂ hz₂ hne a b ha hb hab ↦ ?_⟩
    simp only [cfdPowerLawInlet_def, Matrix.cons_val_zero, smul_eq_mul]
    have hcomb_nonneg : 0 ≤ a * z₁ + b * z₂ := add_nonneg (mul_nonneg ha.le hz₁)
      (mul_nonneg hb.le hz₂)
    have hr1 : (![xCoord, yCoord, z₁] : Fin 3 → ℝ) 2 = z₁ := rfl
    have hr2 : (![xCoord, yCoord, z₂] : Fin 3 → ℝ) 2 = z₂ := rfl
    have hr12 : (![xCoord, yCoord, a * z₁ + b * z₂] : Fin 3 → ℝ) 2 = a * z₁ + b * z₂ := rfl
    rw [hr1, hr2, hr12, Real.div_rpow hz₁ hz0.le, Real.div_rpow hz₂ hz0.le,
      Real.div_rpow hcomb_nonneg hz0.le]
    have hrpow := (Real.strictConcaveOn_rpow hα₀ hα₁).2 hz₁ hz₂ hne ha hb hab
    simp only [smul_eq_mul] at hrpow
    have hc_pos : 0 < uInf / z0 ^ alpha := div_pos huInf (Real.rpow_pos_of_pos hz0 alpha)
    calc a * (uInf * (z₁ ^ alpha / z0 ^ alpha)) + b * (uInf * (z₂ ^ alpha / z0 ^ alpha))
        = (uInf / z0 ^ alpha) * (a * z₁ ^ alpha + b * z₂ ^ alpha) := by ring
      _ < (uInf / z0 ^ alpha) * (a * z₁ + b * z₂) ^ alpha := mul_lt_mul_of_pos_left hrpow hc_pos
      _ = uInf * ((a * z₁ + b * z₂) ^ alpha / z0 ^ alpha) := by ring
  exact ⟨hIci, hIci.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)⟩

/-- Specialization of vertical strict concavity to `cfdHubHeight = 90` and `cfdShearRate = 0.14`. -/
theorem cfdPowerLawInlet_paper_strictConcave_z {uInf : ℝ} (huInf : 0 < uInf) (xCoord yCoord : ℝ) :
    StrictConcaveOn ℝ (Set.Ioi 0)
      (fun z : ℝ ↦ cfdPowerLawInlet uInf cfdHubHeight cfdShearRate ![xCoord, yCoord, z] 0) :=
  (cfdPowerLawInlet_strictConcave_z huInf (by norm_num [cfdHubHeight_eq])
    cfdShearRate_mem_Ioo.1 cfdShearRate_mem_Ioo.2 xCoord yCoord).2

/-- Initial Latin hypercube sample count ($80$ evaluations) for the 8-turbine CFD study. -/
def cfdInitialSamples : ℕ := 80

/-- Active sequential iterations ($221$ evaluations) of Switch-AF BO in the CFD study. -/
def cfdSwitchBOIterations : ℕ := 221

/-- Total objective evaluations (`80 + 221 = 301`) of Switch-AF BO in the CFD study. -/
def cfdSwitchTotalEvals : ℕ := cfdInitialSamples + cfdSwitchBOIterations

/-- Number of inflow wind-rose directions ($8$) simulated per AEP evaluation in CFD. -/
def cfdWindDirections : ℕ := 8

/-- Total directional CFD runs (`301 × 8 = 2408`) required by Switch-AF BO. -/
def cfdSwitchTotalSimulations : ℕ := cfdSwitchTotalEvals * cfdWindDirections

/-- Total objective evaluations ($400$) of MSP-only BO in the CFD study. -/
def cfdMSPTotalEvals : ℕ := 400

/-- Total objective evaluations ($793$) of the genetic algorithm baseline in the CFD study. -/
def cfdGATotalEvals : ℕ := 793

/-- Verification of high-fidelity CFD evaluation budgets (`Switch < MSP < GA`) and AEP ordering
(`MSP < GA < Switch`). -/
theorem table_high_results_check :
    cfdSwitchTotalEvals = 301 ∧ cfdSwitchTotalSimulations = 2408 ∧
    cfdMSPTotalEvals * cfdWindDirections = 3200 ∧
    cfdGATotalEvals * cfdWindDirections = 6344 ∧
    cfdSwitchTotalEvals < cfdMSPTotalEvals ∧ cfdMSPTotalEvals < cfdGATotalEvals ∧
    (120374 : ℝ) / 1000 < 126707 / 1000 ∧ (126707 : ℝ) / 1000 < 127514 / 1000 := by
  refine ⟨rfl, rfl, rfl, rfl, by decide, by decide, by norm_num, by norm_num⟩

end HighFidelityCFD

/-! ### Multi-turbine Kriging-coupled WFLO adaptive-switch BO trajectory witness -/

section WFLOSurrogateWitness

private lemma one_div_twelve_lt_unitMES_one : (1 : ℝ) / 12 < unitMES 1 := by
  have hΦ_pos : 0 < ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 1 :=
    TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero 1
  have hΦ_lt : ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 1 < 1 :=
    TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero 1
  have hlog_neg : Real.log (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 1) < 0 :=
    Real.log_neg hΦ_pos hΦ_lt
  have hsqrt_lt : √(2 * Real.pi) < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith [Real.pi_lt_four])
  have hexp_half_lt : Real.exp (1 / 2) < 2 := by
    have hsq : Real.exp (1 / 2) ^ 2 < 2 ^ 2 := by
      rw [sq, ← Real.exp_add, show (1 : ℝ) / 2 + 1 / 2 = 1 by ring]
      linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2)]
  have hexp_neg_gt : (1 : ℝ) / 2 < Real.exp (-(1 / 2)) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (Real.exp_pos _) hexp_half_lt
  have hpdf_gt : (1 : ℝ) / 6 < ProbabilityTheory.gaussianPDFReal 0 1 1 := by
    rw [ProbabilityTheory.gaussianPDFReal]
    simp only [NNReal.coe_one, mul_one, sub_zero, one_pow]
    have hinv_gt : (3 : ℝ)⁻¹ < (√(2 * Real.pi))⁻¹ :=
      inv_strictAnti₀ (Real.sqrt_pos.mpr (by positivity)) hsqrt_lt
    have hrew : Real.exp (-1 / 2) = Real.exp (-(1 / 2)) := by ring_nf
    rw [hrew]
    calc (1 : ℝ) / 6 = (3 : ℝ)⁻¹ * (1 / 2) := by norm_num
      _ < (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2)) :=
          mul_lt_mul'' hinv_gt hexp_neg_gt (by positivity) (by positivity)
  have hquot_gt : ProbabilityTheory.gaussianPDFReal 0 1 1 / 2 <
      1 * ProbabilityTheory.gaussianPDFReal 0 1 1 /
        (2 * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 1) := by
    rw [one_mul]; exact div_lt_div_of_pos_left (by linarith) (by positivity) (by linarith)
  rw [unitMES_def]; linarith

private lemma exists_pos_sigma_krigingMES_ge {xs : List (Fin 4 → ℝ)} (hnodup : xs.Nodup)
    (hne : xs ≠ []) (x : Fin 4 → ℝ) (hx : x ∉ xs) (Y : Fin xs.length → ℝ) (yStars : Fin 1 → ℝ) :
    ∃ σ : ℝ, 0 < σ ∧
      (1 : ℝ) / 10000 ≤ krigingMES σ (fun _ ↦ 1) 2 xs.get Y yStars x := by
  have hinj : Function.Injective xs.get := List.nodup_iff_injective_get.mp hnodup
  have hforall : ∀ i : Fin xs.length, x ≠ xs.get i := fun i h ↦ hx (h ▸ List.get_mem xs i)
  have : Nonempty (Fin xs.length) := ⟨⟨0, List.length_pos_of_ne_nil hne⟩⟩
  have hs₁_pos : 0 < krigingPredStd 1 (fun _ ↦ 1) 2 xs.get x :=
    krigingPredStd_pos_of_forall_ne one_ne_zero (by norm_num) le_rfl (fun _ ↦ zero_lt_one)
      hinj hforall
  let μ : ℝ := krigingEmulator (fun _ ↦ 1) 2 xs.get Y x
  let σ : ℝ := |yStars 0 - μ| / krigingPredStd 1 (fun _ ↦ 1) 2 xs.get x + 1
  have hσ_pos : 0 < σ := by positivity
  refine ⟨σ, hσ_pos, ?_⟩
  have hden_pos : 0 < σ * krigingPredStd 1 (fun _ ↦ 1) 2 xs.get x := mul_pos hσ_pos hs₁_pos
  rw [krigingMES_def, krigingPredStd_nonneg_scale hσ_pos.le, mesAcquisition_one_of_pos _ hden_pos]
  have hγ_le : (yStars 0 - μ) / (σ * krigingPredStd 1 (fun _ ↦ 1) 2 xs.get x) ≤ 1 := by
    rw [div_le_one hden_pos]
    have hmul : σ * krigingPredStd 1 (fun _ ↦ 1) 2 xs.get x =
        |yStars 0 - μ| + krigingPredStd 1 (fun _ ↦ 1) 2 xs.get x := by
      dsimp [σ]; field_simp [hs₁_pos.ne']
    linarith [le_abs_self (yStars 0 - μ), hs₁_pos]
  exact (by norm_num : (1 : ℝ) / 10000 ≤ 1 / 12).trans
    (one_div_twelve_lt_unitMES_one.le.trans (antitone_unitMES hγ_le))

private lemma constrainedLHS_two_step_eq {lo hi : Fin 4 → ℝ} {F : Set (Fin 4 → ℝ)}
    {X_lhs : Fin 2 → Fin 4 → ℝ} {x_exp : Fin 4 → ℝ}
    (hx0 : X_lhs 0 ∈ constrainedDomain lo hi F) (hx1 : X_lhs 1 ∉ constrainedDomain lo hi F)
    (hexp : x_exp ∈ constrainedDomain lo hi F) (hne : x_exp ≠ X_lhs 0) :
    constrainedLHS lo hi F 2 (List.ofFn X_lhs) 1 (fun _ _ _ ↦ [x_exp]) = [X_lhs 0, x_exp] := by
  have hfilt : filterFeasible lo hi F (List.ofFn X_lhs) = [X_lhs 0] := by
    let pd : (Fin 4 → ℝ) → Bool := fun x ↦
      @decide (x ∈ constrainedDomain lo hi F) (Classical.propDecidable _)
    have hp0 : pd (X_lhs 0) = true := @decide_eq_true _ (Classical.propDecidable _) hx0
    have hp1 : pd (X_lhs 1) = false := @decide_eq_false _ (Classical.propDecidable _) hx1
    rw [show List.ofFn X_lhs = [X_lhs 0, X_lhs 1] from rfl, filterFeasible_def]
    change [X_lhs 0, X_lhs 1].filter pd = [X_lhs 0]; simp [hp0, hp1]
  let qa : (Fin 4 → ℝ) → Bool := fun x ↦
    @decide (x ∈ constrainedDomain lo hi F ∧ x ∉ [X_lhs 0]) (Classical.propDecidable _)
  have hqa : qa x_exp = true := @decide_eq_true _ (Classical.propDecidable _)
    ⟨hexp, by simp [hne]⟩
  rw [constrainedLHS_def, constrainedLHSLoop_succ, constrainedLHSLoop_zero, hfilt,
    constrainedLHSStep_of_lt lo hi F (fun _ : List (Fin 4 → ℝ) ↦ fun _ : ℕ ↦ [x_exp]) (by simp),
    filterFeasibleApart_def]
  change [X_lhs 0] ++ [x_exp].filter qa = [X_lhs 0, x_exp]; simp [hqa]

private lemma exp_neg_bounds {t : ℝ} (ht : 0 ≤ t) :
    1 - t ≤ Real.exp (-t) ∧ Real.exp (-t) ≤ (1 + t + t ^ 2 / 2)⁻¹ := by
  refine ⟨by linarith [Real.add_one_le_exp (-t)], ?_⟩
  rw [Real.exp_neg]
  exact inv_anti₀ (by positivity) (Real.quadratic_le_exp_of_nonneg ht)

private lemma inv_mulVec_of_mulVec_eq_smul {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℝ} (hdet : G.det ≠ 0) {w v : n → ℝ} {s : ℝ} (hs : s ≠ 0)
    (hmul : G *ᵥ w = s • v) :
    G⁻¹ *ᵥ v = s⁻¹ • w := by
  have h1 : G⁻¹ *ᵥ (G *ᵥ w) = w := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet.isUnit, Matrix.one_mulVec]
  rw [hmul, Matrix.mulVec_smul] at h1
  simpa [hs] using congrArg (s⁻¹ • ·) h1

private lemma ordinaryKrigingMean_of_mulVec_ones {n : Type*} [Fintype n] [DecidableEq n]
    {Ψ : Matrix n n ℝ} (hΨ : Ψ.IsSymm) (hdet : Ψ.det ≠ 0) {w : n → ℝ} {s : ℝ} (hs : s ≠ 0)
    (hmul : Ψ *ᵥ w = s • (fun _ ↦ 1)) (Y : n → ℝ) :
    ProbabilityTheory.ordinaryKrigingMean Ψ Y =
      (Y ⬝ᵥ w) / ((fun _ ↦ 1) ⬝ᵥ w) := by
  have hinv := inv_mulVec_of_mulVec_eq_smul hdet hs hmul
  have hsymm : (Ψ⁻¹)ᵀ = Ψ⁻¹ := hΨ.inv.eq
  have hdotY : (fun _ : n ↦ (1 : ℝ)) ⬝ᵥ (Ψ⁻¹ *ᵥ Y) = Y ⬝ᵥ (Ψ⁻¹ *ᵥ (fun _ ↦ 1)) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, dotProduct_comm]
  rw [ProbabilityTheory.ordinaryKrigingMean_def, hdotY, hinv, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ (inv_ne_zero hs)]

private lemma mspAcquisition_of_const_crossVec {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {m : ℕ} {θ : Fin m → ℝ} {p : ℝ} (hp₀ : 0 < p) (hp₂ : p ≤ 2) (hθ : ∀ k, 0 < θ k)
    {X : n → Fin m → ℝ} (hX : Function.Injective X) (Y : n → ℝ) {x : Fin m → ℝ} {r : ℝ}
    (hv : powerExpCrossVec θ p X x = r • (fun _ ↦ 1)) :
    mspAcquisition θ p X Y x = ProbabilityTheory.ordinaryKrigingMean (powerExpGram θ p X) Y := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  set Ψ := powerExpGram θ p X
  have hΨ := posDef_powerExpGram_of_injective hp₀ hp₂ hθ hX
  have hsymm : (Ψ⁻¹)ᵀ = Ψ⁻¹ := (isSymm_powerExpGram θ p X).inv.eq
  have hones_ne : (fun _ : n ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 i₀)
  have hden : (fun _ : n ↦ (1 : ℝ)) ⬝ᵥ (Ψ⁻¹ *ᵥ (fun _ ↦ 1)) ≠ 0 := by
    have hpos : 0 < star (fun _ : n ↦ (1 : ℝ)) ⬝ᵥ (Ψ⁻¹ *ᵥ (fun _ ↦ 1)) :=
      hΨ.inv.dotProduct_mulVec_pos hones_ne
    rw [star_trivial] at hpos; exact hpos.ne'
  have hdotY : Y ⬝ᵥ (Ψ⁻¹ *ᵥ (fun _ ↦ 1)) = (fun _ : n ↦ (1 : ℝ)) ⬝ᵥ (Ψ⁻¹ *ᵥ Y) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm,
      dotProduct_comm]
  rw [mspAcquisition_eq_simpleKrigingMean, hv, ProbabilityTheory.simpleKrigingMean_def,
    Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, sub_dotProduct, smul_dotProduct,
    smul_eq_mul, hdotY, ProbabilityTheory.ordinaryKrigingMean_def, div_mul_cancel₀ _ hden,
    sub_self, mul_zero, add_zero, ← ProbabilityTheory.ordinaryKrigingMean_def]

private noncomputable def wfloX0 : Fin 4 → ℝ := ![2, 2, 5 / 2, 2]
private noncomputable def wfloX1 : Fin 4 → ℝ := ![2, 2, 23 / 10, 12 / 5]
private noncomputable def wfloX2 : Fin 4 → ℝ := ![2, 2, 2, 5 / 2]
private noncomputable def wfloX3 : Fin 4 → ℝ := ![4, 4, 2, 2]

private noncomputable def wfloCandSet : Set (Fin 4 → ℝ) := {wfloX0, wfloX1, wfloX2, wfloX3}

private lemma finite_wfloCandSet : wfloCandSet.Finite := by simp [wfloCandSet]

private lemma nonempty_wfloCandSet : wfloCandSet.Nonempty := ⟨wfloX0, by simp [wfloCandSet]⟩

private noncomputable def wfloPs : Fin 1 → ℝ × ℝ → ℝ :=
  fun _ p ↦ 50 + 20 * (p.2 - 2) + 10 * (p.1 - 5 / 2) ^ 2

private noncomputable def wfloObj (x : Fin 4 → ℝ) : ℝ :=
  siteAnnualEnergyProduction wfloPs ![1] (vecToLayout 2 x)

private lemma wfloX_pairwise_ne :
    wfloX0 ≠ wfloX1 ∧ wfloX0 ≠ wfloX2 ∧ wfloX0 ≠ wfloX3 ∧
      wfloX1 ≠ wfloX2 ∧ wfloX1 ≠ wfloX3 ∧ wfloX2 ≠ wfloX3 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hk := congrFun h 2; norm_num [wfloX0, wfloX1] at hk
  · have hk := congrFun h 2; norm_num [wfloX0, wfloX2] at hk
  · have hk := congrFun h 0; norm_num [wfloX0, wfloX3] at hk
  · have hk := congrFun h 2; norm_num [wfloX1, wfloX2] at hk
  · have hk := congrFun h 0; norm_num [wfloX1, wfloX3] at hk
  · have hk := congrFun h 0; norm_num [wfloX2, wfloX3] at hk

private lemma wfloObj_eval :
    wfloObj wfloX0 = 8766 * (205 / 2) ∧ wfloObj wfloX1 = 8766 * (1109 / 10) ∧
      wfloObj wfloX2 = 8766 * 115 ∧ wfloObj wfloX3 = 8766 * 165 := by
  have hf : ∀ x : Fin 4 → ℝ, wfloObj x =
      8766 * (wfloPs 0 (x 0, x 1) + wfloPs 0 (x 2, x 3)) := fun x ↦ by
    simp only [wfloObj, siteAnnualEnergyProduction_def, hoursPerYear_eq, Fin.sum_univ_two,
      Fin.sum_univ_one, vecToLayout_apply]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩ <;> { rw [hf]; norm_num [wfloPs, wfloX0, wfloX1, wfloX2, wfloX3] }

private lemma powerExpCorr_two_eq (x y : Fin 4 → ℝ) :
    powerExpCorr (fun _ ↦ 1) 2 x y =
      Real.exp (-((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2)) := by
  rw [powerExpCorr_def, powerExpDist_def, Fin.sum_univ_four]
  simp only [one_mul, Real.rpow_two, sq_abs]

private lemma wflo_corr_eq :
    powerExpCorr (fun _ ↦ 1) 2 wfloX0 wfloX1 = Real.exp (-(1 / 5)) ∧
      powerExpCorr (fun _ ↦ 1) 2 wfloX1 wfloX2 = Real.exp (-(1 / 10)) ∧
      powerExpCorr (fun _ ↦ 1) 2 wfloX0 wfloX2 = Real.exp (-(1 / 2)) ∧
      powerExpCorr (fun _ ↦ 1) 2 wfloX0 wfloX3 = Real.exp (-(33 / 4)) ∧
      powerExpCorr (fun _ ↦ 1) 2 wfloX1 wfloX3 = Real.exp (-(33 / 4)) ∧
      powerExpCorr (fun _ ↦ 1) 2 wfloX2 wfloX3 = Real.exp (-(33 / 4)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    { rw [powerExpCorr_two_eq]; congr 1; norm_num [wfloX0, wfloX1, wfloX2, wfloX3] }

private lemma wflo_step1_pickMSP_eq :
    pickMSPKriging wfloCandSet finite_wfloCandSet nonempty_wfloCandSet (fun _ ↦ 1) 2
      [wfloX0, wfloX1] [wfloObj wfloX0, wfloObj wfloX1] = wfloX2 := by
  rw [pickMSPKriging_def]
  refine argmaxOnFinite_eq_of_strict_upper finite_wfloCandSet nonempty_wfloCandSet
    (by simp [wfloCandSet]) ?_
  let X : Fin 2 → Fin 4 → ℝ := ![wfloX0, wfloX1]
  let Y : Fin 2 → ℝ := ![wfloObj wfloX0, wfloObj wfloX1]
  have hXget : ([wfloX0, wfloX1] : List (Fin 4 → ℝ)).get = X := by ext i j; fin_cases i <;> rfl
  have hYget : (fun i : Fin ([wfloX0, wfloX1] : List (Fin 4 → ℝ)).length ↦
      [wfloObj wfloX0, wfloObj wfloX1].getD i.1 0) = Y := by ext i; fin_cases i <;> rfl
  simp only [hXget, hYget]
  have hX : Function.Injective X :=
    hXget ▸ List.nodup_iff_injective_get.mp (by simp [wfloX_pairwise_ne.1])
  have hp₀ : (0 : ℝ) < 2 := by norm_num
  have hθ : ∀ k : Fin 4, (0 : ℝ) < (fun _ ↦ 1) k := fun _ ↦ zero_lt_one
  set G := powerExpGram (fun _ ↦ 1) 2 X
  have hdet : G.det ≠ 0 := (det_powerExpGram_pos_of_injective hp₀ le_rfl hθ hX).ne'
  set a := Real.exp (-(1 / 5))
  set b := Real.exp (-(1 / 10))
  set c := Real.exp (-(1 / 2))
  obtain ⟨ha_lo, ha_hi⟩ := exp_neg_bounds (by norm_num : (0 : ℝ) ≤ 1 / 5)
  obtain ⟨hb_lo, _⟩ := exp_neg_bounds (by norm_num : (0 : ℝ) ≤ 1 / 10)
  obtain ⟨_, hc_hi⟩ := exp_neg_bounds (by norm_num : (0 : ℝ) ≤ 1 / 2)
  obtain ⟨hc01, hc12, hc02, hc03, hc13, _⟩ := wflo_corr_eq
  obtain ⟨hf0, hf1, _, _⟩ := wfloObj_eval
  have hG1 : G *ᵥ ![1, 1] = (1 + a) • (fun _ ↦ 1) := by
    ext i; fin_cases i <;>
      simp [G, X, Matrix.mulVec, dotProduct, Fin.sum_univ_two, powerExpGram_apply,
        powerExpCorr_comm (fun _ ↦ 1) 2 wfloX1 wfloX0, hc01, a]; ring
  have hOK : ProbabilityTheory.ordinaryKrigingMean G Y = (Y 0 + Y 1) / 2 := by
    rw [ordinaryKrigingMean_of_mulVec_ones (isSymm_powerExpGram _ _ _) hdet (by linarith) hG1]
    simp [Y, dotProduct, Fin.sum_univ_two]; ring
  have hv3 : powerExpCrossVec (fun _ ↦ 1) 2 X wfloX3 =
      Real.exp (-(33 / 4)) • (fun _ ↦ 1) := by
    ext i; fin_cases i <;> simp [X, powerExpCrossVec_apply, hc03, hc13]
  have hmsp3 : mspAcquisition (fun _ ↦ 1) 2 X Y wfloX3 = (Y 0 + Y 1) / 2 := by
    rw [mspAcquisition_of_const_crossVec hp₀ le_rfl hθ hX Y hv3, hOK]
  have hv2 : powerExpCrossVec (fun _ ↦ 1) 2 X wfloX2 = ![c, b] := by
    ext i; fin_cases i <;> simp [X, powerExpCrossVec_apply, hc02, hc12, b, c]
  have hG2 : G *ᵥ ![c - a * b, b - a * c] =
      (1 - a ^ 2) • powerExpCrossVec (fun _ ↦ 1) 2 X wfloX2 := by
    rw [hv2]; ext i; fin_cases i <;>
      simp [G, X, Matrix.mulVec, dotProduct, Fin.sum_univ_two, powerExpGram_apply,
        powerExpCorr_comm (fun _ ↦ 1) 2 wfloX1 wfloX0, hc01, a] <;> ring
  have ha2_pos : 0 < 1 - a ^ 2 := by nlinarith
  have hmsp2_gt : Y 1 < mspAcquisition (fun _ ↦ 1) 2 X Y wfloX2 := by
    have hinv2 := inv_mulVec_of_mulVec_eq_smul hdet ha2_pos.ne' hG2
    rw [mspAcquisition_eq_simpleKrigingMean, ProbabilityTheory.simpleKrigingMean_def, hOK, hinv2,
      dotProduct_smul, smul_eq_mul]
    have hdot2 : (Y - ((Y 0 + Y 1) / 2) • (fun _ ↦ 1)) ⬝ᵥ ![c - a * b, b - a * c] =
        (Y 1 - Y 0) * (1 + a) * (b - c) / 2 := by
      simp [dotProduct, Fin.sum_univ_two]; ring
    rw [hdot2]
    have hident : (1 - a ^ 2) * ((Y 0 + Y 1) / 2 +
        (1 - a ^ 2)⁻¹ * ((Y 1 - Y 0) * (1 + a) * (b - c) / 2) - Y 1) =
        (1 + a) * (Y 1 - Y 0) * (a + b - 1 - c) / 2 := by
      field_simp [ha2_pos.ne']; ring
    have hY_diff : 0 < Y 1 - Y 0 := by simp [Y, hf0, hf1]; norm_num
    have habc_pos : 0 < a + b - 1 - c := by norm_num at ha_lo hb_lo hc_hi; linarith
    have hprod_pos : 0 < (1 + a) * (Y 1 - Y 0) * (a + b - 1 - c) / 2 := by
      have ha1 : 0 < 1 + a := by linarith
      positivity
    nlinarith
  have hmsp0 : mspAcquisition (fun _ ↦ 1) 2 X Y wfloX0 = Y 0 :=
    mspAcquisition_apply_sample hp₀ le_rfl hθ hX Y 0
  have hmsp1 : mspAcquisition (fun _ ↦ 1) 2 X Y wfloX1 = Y 1 :=
    mspAcquisition_apply_sample hp₀ le_rfl hθ hX Y 1
  intro y hy hne
  simp only [wfloCandSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · rw [hmsp0]; have : Y 0 < Y 1 := by simp [Y, hf0, hf1]; norm_num
    exact this.trans hmsp2_gt
  · rw [hmsp1]; exact hmsp2_gt
  · exact (hne rfl).elim
  · rw [hmsp3]; have : (Y 0 + Y 1) / 2 < Y 1 := by simp [Y, hf0, hf1]; norm_num
    exact this.trans hmsp2_gt

private lemma wflo_step2_pickMSP_eq :
    pickMSPKriging wfloCandSet finite_wfloCandSet nonempty_wfloCandSet (fun _ ↦ 1) 2
      [wfloX0, wfloX1, wfloX2] [wfloObj wfloX0, wfloObj wfloX1, wfloObj wfloX2] = wfloX2 := by
  rw [pickMSPKriging_def]
  refine argmaxOnFinite_eq_of_strict_upper finite_wfloCandSet nonempty_wfloCandSet
    (by simp [wfloCandSet]) ?_
  let X : Fin 3 → Fin 4 → ℝ := ![wfloX0, wfloX1, wfloX2]
  let Y : Fin 3 → ℝ := ![wfloObj wfloX0, wfloObj wfloX1, wfloObj wfloX2]
  have hXget : ([wfloX0, wfloX1, wfloX2] : List (Fin 4 → ℝ)).get = X := by
    ext i j; fin_cases i <;> rfl
  have hYget : (fun i : Fin ([wfloX0, wfloX1, wfloX2] : List (Fin 4 → ℝ)).length ↦
      [wfloObj wfloX0, wfloObj wfloX1, wfloObj wfloX2].getD i.1 0) = Y := by
    ext i; fin_cases i <;> rfl
  simp only [hXget, hYget]
  obtain ⟨hne01, hne02, _, hne12, _, _⟩ := wfloX_pairwise_ne
  have hX : Function.Injective X :=
    hXget ▸ List.nodup_iff_injective_get.mp (by simp [hne01, hne02, hne12])
  have hp₀ : (0 : ℝ) < 2 := by norm_num
  have hθ : ∀ k : Fin 4, (0 : ℝ) < (fun _ ↦ 1) k := fun _ ↦ zero_lt_one
  set G := powerExpGram (fun _ ↦ 1) 2 X
  have hG_pd := posDef_powerExpGram_of_injective hp₀ le_rfl hθ hX
  have hdet_pos := det_powerExpGram_pos_of_injective hp₀ le_rfl hθ hX
  set a := Real.exp (-(1 / 5))
  set b := Real.exp (-(1 / 10))
  set c := Real.exp (-(1 / 2))
  obtain ⟨_, ha_hi⟩ := exp_neg_bounds (by norm_num : (0 : ℝ) ≤ 1 / 5)
  obtain ⟨hb_lo, hb_hi⟩ := exp_neg_bounds (by norm_num : (0 : ℝ) ≤ 1 / 10)
  obtain ⟨hc_lo, hc_hi⟩ := exp_neg_bounds (by norm_num : (0 : ℝ) ≤ 1 / 2)
  obtain ⟨hc01, hc12, hc02, hc03, hc13, hc23⟩ := wflo_corr_eq
  obtain ⟨hf0, hf1, hf2, _⟩ := wfloObj_eval
  have hv3 : powerExpCrossVec (fun _ ↦ 1) 2 X wfloX3 =
      Real.exp (-(33 / 4)) • (fun _ ↦ 1) := by
    ext i; fin_cases i <;> simp [X, powerExpCrossVec_apply, hc03, hc13, hc23]
  let w : Fin 3 → ℝ :=
    ![(1 - b) * (1 + b - a - c), (1 - c) * (1 + c - a - b), (1 - a) * (1 + a - b - c)]
  have hdet_eq : G.det = 1 - a ^ 2 - b ^ 2 - c ^ 2 + 2 * a * b * c := by
    rw [Matrix.det_fin_three]
    simp [G, X, powerExpGram_apply,
      powerExpCorr_comm (fun _ ↦ 1) 2 wfloX1 wfloX0,
      powerExpCorr_comm (fun _ ↦ 1) 2 wfloX2 wfloX0,
      powerExpCorr_comm (fun _ ↦ 1) 2 wfloX2 wfloX1, hc01, hc12, hc02, a, b, c]
    ring
  have hGw : G *ᵥ w = G.det • (fun _ ↦ 1) := by
    rw [hdet_eq]; ext i; fin_cases i <;>
      simp [G, X, w, Matrix.mulVec, dotProduct, Fin.sum_univ_three, powerExpGram_apply,
        powerExpCorr_comm (fun _ ↦ 1) 2 wfloX1 wfloX0,
        powerExpCorr_comm (fun _ ↦ 1) 2 wfloX2 wfloX0,
        powerExpCorr_comm (fun _ ↦ 1) 2 wfloX2 wfloX1, hc01, hc12, hc02, a, b, c] <;> ring
  have hw_sum_pos : 0 < (fun _ : Fin 3 ↦ (1 : ℝ)) ⬝ᵥ w := by
    have hones_ne : (fun _ : Fin 3 ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
    have hq := hG_pd.inv.dotProduct_mulVec_pos hones_ne
    rw [star_trivial, inv_mulVec_of_mulVec_eq_smul hdet_pos.ne' hdet_pos.ne' hGw,
      dotProduct_smul, smul_eq_mul] at hq
    exact pos_of_mul_pos_right hq (inv_nonneg.mpr hdet_pos.le)
  have hmsp3_lt : mspAcquisition (fun _ ↦ 1) 2 X Y wfloX3 < Y 2 := by
    rw [mspAcquisition_of_const_crossVec hp₀ le_rfl hθ hX Y hv3,
      ordinaryKrigingMean_of_mulVec_ones (isSymm_powerExpGram _ _ _) hdet_pos.ne' hdet_pos.ne' hGw,
      div_lt_iff₀ hw_sum_pos]
    have hdiff : Y 2 * ((fun _ : Fin 3 ↦ (1 : ℝ)) ⬝ᵥ w) - Y ⬝ᵥ w =
        8766 * (25 / 2 * w 0 + 41 / 10 * w 1) := by
      simp [Y, dotProduct, Fin.sum_univ_three, hf0, hf1, hf2]; ring
    norm_num at ha_hi hb_lo hb_hi hc_lo hc_hi
    have hw0 : (21 / 221) * (3687 / 7930) ≤ w 0 := by
      change _ ≤ (1 - b) * (1 + b - a - c); nlinarith
    have hw1 : (1 / 2) * (-6057 / 26962) ≤ w 1 := by
      change _ ≤ (1 - c) * (1 + c - a - b); nlinarith
    linarith
  have hmsp0 : mspAcquisition (fun _ ↦ 1) 2 X Y wfloX0 = Y 0 :=
    mspAcquisition_apply_sample hp₀ le_rfl hθ hX Y 0
  have hmsp1 : mspAcquisition (fun _ ↦ 1) 2 X Y wfloX1 = Y 1 :=
    mspAcquisition_apply_sample hp₀ le_rfl hθ hX Y 1
  have hmsp2 : mspAcquisition (fun _ ↦ 1) 2 X Y wfloX2 = Y 2 :=
    mspAcquisition_apply_sample hp₀ le_rfl hθ hX Y 2
  intro y hy hne
  simp only [wfloCandSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · rw [hmsp0, hmsp2]; simp [Y, hf0, hf2]; norm_num
  · rw [hmsp1, hmsp2]; simp [Y, hf1, hf2]; norm_num
  · exact (hne rfl).elim
  · rw [hmsp2]; exact hmsp3_lt

private lemma wflo_step2_pickMES_eq {σ : ℝ} {yStars : Fin 1 → ℝ}
    (hmes3 : (1 : ℝ) / 10000 ≤ evalMESKriging σ (fun _ ↦ 1) 2 yStars
      [wfloX0, wfloX1, wfloX2] [wfloObj wfloX0, wfloObj wfloX1, wfloObj wfloX2] wfloX3) :
    pickMESKriging wfloCandSet finite_wfloCandSet nonempty_wfloCandSet σ (fun _ ↦ 1) 2 yStars
      [wfloX0, wfloX1, wfloX2] [wfloObj wfloX0, wfloObj wfloX1, wfloObj wfloX2] = wfloX3 := by
  rw [pickMESKriging_def]
  refine argmaxOnFinite_eq_of_strict_upper finite_wfloCandSet nonempty_wfloCandSet
    (by simp [wfloCandSet]) ?_
  obtain ⟨hne01, hne02, _, hne12, _, _⟩ := wfloX_pairwise_ne
  have hnd : ([wfloX0, wfloX1, wfloX2] : List (Fin 4 → ℝ)).Nodup := by
    simp [hne01, hne02, hne12]
  have hinj := List.nodup_iff_injective_get.mp hnd
  have hp₀ : (0 : ℝ) < 2 := by norm_num
  have hθ : ∀ k : Fin 4, (0 : ℝ) < (fun _ ↦ 1) k := fun _ ↦ zero_lt_one
  have hz0 : evalMESKriging σ (fun _ ↦ 1) 2 yStars [wfloX0, wfloX1, wfloX2]
      [wfloObj wfloX0, wfloObj wfloX1, wfloObj wfloX2] wfloX0 = 0 :=
    krigingMES_apply_sample σ hp₀ le_rfl hθ hinj _ yStars ⟨0, by decide⟩
  have hz1 : evalMESKriging σ (fun _ ↦ 1) 2 yStars [wfloX0, wfloX1, wfloX2]
      [wfloObj wfloX0, wfloObj wfloX1, wfloObj wfloX2] wfloX1 = 0 :=
    krigingMES_apply_sample σ hp₀ le_rfl hθ hinj _ yStars ⟨1, by decide⟩
  have hz2 : evalMESKriging σ (fun _ ↦ 1) 2 yStars [wfloX0, wfloX1, wfloX2]
      [wfloObj wfloX0, wfloObj wfloX1, wfloObj wfloX2] wfloX2 = 0 :=
    krigingMES_apply_sample σ hp₀ le_rfl hθ hinj _ yStars ⟨2, by decide⟩
  have hpos3 : 0 < evalMESKriging σ (fun _ ↦ 1) 2 yStars [wfloX0, wfloX1, wfloX2]
      [wfloObj wfloX0, wfloObj wfloX1, wfloObj wfloX2] wfloX3 := by linarith
  intro y hy hne
  simp only [wfloCandSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · rwa [hz0]
  · rwa [hz1]
  · rwa [hz2]
  · exact (hne rfl).elim

/-- **Multi-Step WFLO Kriging-Coupled Adaptive-Switch BO Non-Vacuity Theorem**: on a two-turbine
WFLO layout problem with strictly positive directional power map `Ps > 0` across `[0, 10]²`,
initialized via `constrainedLHS` (filtering an infeasible LHS sample and expanding to `N₀ = 2`
feasible designs) and optimized under `{ wfloCaseSettings with K := 1 }` directly via
`krigingBORun` (`pickMSPKriging`, `pickMESKriging`, `evalMESKriging` on
`siteAnnualEnergyProduction`), the 3-step trajectory executes an active `mspAcquisition` step
(`st₁`), triggers `mspSwitchTriggered` at $\epsilon = 0$ on `pickMSPKriging`, switches to
`pickMESKriging` (`st₂`), strictly improves `bestObservedValue` across both active steps, and halts
with `st₃.status = .stoppedMES` upon finite-domain exhaustion at `sSup (f '' D)`. -/
theorem exists_wflo_krigingBORun_switch_witness :
    ∃ (lo hi : Fin 4 → ℝ) (F D : Set (Fin 4 → ℝ)) (hD_fin : D.Finite) (hD_ne : D.Nonempty)
      (X_lhs : Fin 2 → Fin 4 → ℝ)
      (expand : ℕ → List (Fin 4 → ℝ) → ℕ → List (Fin 4 → ℝ))
      (Ps : Fin 1 → ℝ × ℝ → ℝ) (freq : Fin 1 → ℝ)
      (σ : ℝ) (yStars : Fin 1 → ℝ),
      let cfg : BOConfig := { wfloCaseSettings with K := 1 }
      let f : (Fin 4 → ℝ) → ℝ := fun x ↦ siteAnnualEnergyProduction Ps freq (vecToLayout 2 x)
      let θ : Fin 4 → ℝ := fun _ ↦ 1
      let initSamples := constrainedLHS lo hi F 2 (List.ofFn X_lhs) 1 expand
      let st₀ := initBOIterate f initSamples
      let st₁ := krigingBORun cfg D hD_fin hD_ne f σ θ 2 yStars 1 st₀
      let st₂ := krigingBORun cfg D hD_fin hD_ne f σ θ 2 yStars 2 st₀
      let st₃ := krigingBORun cfg D hD_fin hD_ne f σ θ 2 yStars 3 st₀
      0 < σ ∧ D ⊆ constrainedDomain lo hi F ∧
      (∀ s p, 0 ≤ p.2 → 0 < Ps s p) ∧ IsLatinHypercubeSample lo hi X_lhs ∧
      (∃ i, X_lhs i ∉ constrainedDomain lo hi F) ∧ initSamples.length = 2 ∧
      st₁.status = .active ∧ st₁.usedSwitch = false ∧ st₁.evals = 3 ∧
      mspSwitchTriggered (pickMSPKriging D hD_fin hD_ne θ 2 st₁.samples st₁.values)
        st₁.samples.get 0 ∧
      st₂.status = .active ∧ st₂.usedSwitch = true ∧ st₂.evals = 4 ∧
      st₂.samples.Nodup ∧ (∀ x ∈ st₂.samples, x ∈ D) ∧
      bestObservedValue st₀.values < bestObservedValue st₁.values ∧
      bestObservedValue st₁.values < bestObservedValue st₂.values ∧
      st₃.status = .stoppedMES ∧ st₃.evals = 4 ∧
      bestObservedValue st₃.values = sSup (f '' D) := by
  let lo : Fin 4 → ℝ := fun _ ↦ 0
  let hi : Fin 4 → ℝ := fun _ ↦ 10
  let F : Set (Fin 4 → ℝ) := {x | x 0 + x 1 + x 2 + x 3 ≤ 24}
  let u : Fin 2 → Fin 4 → ℝ := ![![2 / 5, 2 / 5, 1 / 2, 2 / 5], ![4 / 5, 4 / 5, 4 / 5, 4 / 5]]
  let perm : Fin 4 → Equiv.Perm (Fin 2) := fun _ ↦ Equiv.refl (Fin 2)
  let X_lhs : Fin 2 → Fin 4 → ℝ := mkLatinHypercubeSample lo hi u perm
  let expand : ℕ → List (Fin 4 → ℝ) → ℕ → List (Fin 4 → ℝ) := fun _ _ _ ↦ [wfloX1]
  let yStars : Fin 1 → ℝ := ![8766 * 200]
  have hlhs : IsLatinHypercubeSample lo hi X_lhs :=
    isLatinHypercubeSample_mkLatinHypercubeSample (fun _ ↦ by norm_num [lo, hi])
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [u]) perm
  have hx0_eq : X_lhs 0 = wfloX0 := by
    ext j; fin_cases j <;> norm_num [X_lhs, wfloX0, mkLatinHypercubeSample_apply, lo, hi, u, perm]
  have hx1_not : X_lhs 1 ∉ constrainedDomain lo hi F := fun hm ↦ by
    have hF : X_lhs 1 0 + X_lhs 1 1 + X_lhs 1 2 + X_lhs 1 3 ≤ 24 := hm.2
    norm_num [X_lhs, mkLatinHypercubeSample_apply, lo, hi, u, perm] at hF
  have hD_sub : wfloCandSet ⊆ constrainedDomain lo hi F := by
    intro x hx
    simp only [wfloCandSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      exact ⟨fun j ↦ by fin_cases j <;> norm_num [wfloX0, wfloX1, wfloX2, wfloX3, lo, hi],
        by norm_num [F, wfloX0, wfloX1, wfloX2, wfloX3]⟩
  obtain ⟨hne01, hne02, hne03, hne12, hne13, hne23⟩ := wfloX_pairwise_ne
  obtain ⟨hf0, hf1, hf2, hf3⟩ := wfloObj_eval
  have hinit_eq : constrainedLHS lo hi F 2 (List.ofFn X_lhs) 1 expand = [wfloX0, wfloX1] := by
    rw [← hx0_eq]
    exact constrainedLHS_two_step_eq (hD_sub (by simp [wfloCandSet, hx0_eq])) hx1_not
      (hD_sub (by simp [wfloCandSet])) (hx0_eq ▸ hne01.symm)
  let xs₁ : List (Fin 4 → ℝ) := [wfloX0, wfloX1, wfloX2]
  let ys₁ : List ℝ := [wfloObj wfloX0, wfloObj wfloX1, wfloObj wfloX2]
  obtain ⟨σ, hσ_pos, hmes_ge⟩ := exists_pos_sigma_krigingMES_ge (xs := xs₁)
    (by simp [xs₁, hne01, hne02, hne12]) (by simp [xs₁]) wfloX3
    (by simp [xs₁, hne03.symm, hne13.symm, hne23.symm])
    (fun i ↦ ys₁.getD i.1 0) yStars
  let cfg : BOConfig := { wfloCaseSettings with K := 1 }
  let st₀ := initBOIterate wfloObj (constrainedLHS lo hi F 2 (List.ofFn X_lhs) 1 expand)
  have hs0 : st₀.samples = [wfloX0, wfloX1] := hinit_eq
  have hv0 : st₀.values = [wfloObj wfloX0, wfloObj wfloX1] := by
    change (constrainedLHS lo hi F 2 (List.ofFn X_lhs) 1 expand).map wfloObj = _
    rw [hinit_eq]; rfl
  have hmsp0 : pickMSPKriging wfloCandSet finite_wfloCandSet nonempty_wfloCandSet (fun _ ↦ 1) 2
      st₀.samples st₀.values = wfloX2 := by
    rw [hs0, hv0]; exact wflo_step1_pickMSP_eq
  have hnot_trig₀ : ¬ mspSwitchTriggered wfloX2 st₀.samples.get 0 := by
    rw [mspSwitchTriggered_zero_iff_mem_range]; rintro ⟨i, hgi⟩
    have hm : wfloX2 ∈ st₀.samples := hgi ▸ List.get_mem _ i
    rw [hs0] at hm; simp [hne02.symm, hne12.symm] at hm
  have hvar₀ : cfg.epsVar ≤ topPopulationStdDev cfg.popSize st₀.values := by
    rw [hv0]
    exact topPopulationStdDev_ge_of_two_mem (by decide) (u := wfloObj wfloX0)
      (v := wfloObj wfloX1) (by simp) (by simp) (by rw [hf0, hf1]; norm_num)
      (by simp [cfg]) (by simp [cfg, hf0, hf1]; norm_num)
  have hev₀ : st₀.evals = 2 := by simp only [st₀, initBOIterate_evals, hinit_eq]; rfl
  have hst₁_eq : krigingBORun cfg wfloCandSet finite_wfloCandSet nonempty_wfloCandSet wfloObj σ
      (fun _ ↦ 1) 2 yStars 1 st₀ = ⟨xs₁, ys₁, 3, .active, false⟩ := by
    rw [krigingBORun_succ, krigingBORun_zero, krigingBOStep_active_msp cfg wfloCandSet
      finite_wfloCandSet nonempty_wfloCandSet wfloObj σ (fun _ ↦ 1) 2 yStars rfl
      (by rw [hev₀]; simp [cfg]) hvar₀ (by rw [hmsp0]; exact hnot_trig₀),
      hmsp0, hs0, hv0, hev₀]
    rfl
  let st₁ := krigingBORun cfg wfloCandSet finite_wfloCandSet nonempty_wfloCandSet wfloObj σ
    (fun _ ↦ 1) 2 yStars 1 st₀
  have hs1 : st₁.samples = xs₁ := congrArg BOIterate.samples hst₁_eq
  have hv1 : st₁.values = ys₁ := congrArg BOIterate.values hst₁_eq
  have hmsp1 : pickMSPKriging wfloCandSet finite_wfloCandSet nonempty_wfloCandSet (fun _ ↦ 1) 2
      st₁.samples st₁.values = wfloX2 := by
    rw [hs1, hv1]; exact wflo_step2_pickMSP_eq
  have htrig₁ : mspSwitchTriggered
      (pickMSPKriging wfloCandSet finite_wfloCandSet nonempty_wfloCandSet (fun _ ↦ 1) 2
        st₁.samples st₁.values) st₁.samples.get 0 := by
    rw [hmsp1, mspSwitchTriggered_zero_iff_mem_range]
    exact ⟨⟨2, by rw [hs1]; decide⟩, by simp [hs1, xs₁]⟩
  have hmes1 : pickMESKriging wfloCandSet finite_wfloCandSet nonempty_wfloCandSet σ (fun _ ↦ 1) 2
      yStars st₁.samples st₁.values = wfloX3 := by
    rw [hs1, hv1]; exact wflo_step2_pickMES_eq hmes_ge
  have hvar₁ : cfg.epsVar ≤ topPopulationStdDev cfg.popSize st₁.values := by
    rw [hv1]
    exact topPopulationStdDev_ge_of_two_mem (by decide) (u := wfloObj wfloX0)
      (v := wfloObj wfloX1) (by simp [ys₁]) (by simp [ys₁]) (by rw [hf0, hf1]; norm_num)
      (by simp [cfg]) (by simp [ys₁, cfg, hf0, hf1]; norm_num)
  let xs₂ : List (Fin 4 → ℝ) := [wfloX0, wfloX1, wfloX2, wfloX3]
  let ys₂ : List ℝ := [wfloObj wfloX0, wfloObj wfloX1, wfloObj wfloX2, wfloObj wfloX3]
  have hst₂_eq : krigingBORun cfg wfloCandSet finite_wfloCandSet nonempty_wfloCandSet wfloObj σ
      (fun _ ↦ 1) 2 yStars 2 st₀ = ⟨xs₂, ys₂, 4, .active, true⟩ := by
    have hev₁ : st₁.evals = 3 := congrArg BOIterate.evals hst₁_eq
    have heval₁ : cfg.epsMES ≤ evalMESKriging σ (fun _ ↦ 1) 2 yStars st₁.samples st₁.values
        (pickMESKriging wfloCandSet finite_wfloCandSet nonempty_wfloCandSet σ (fun _ ↦ 1) 2
          yStars st₁.samples st₁.values) := by
      rw [hmes1, evalMESKriging_def, hs1, hv1]; exact hmes_ge
    rw [krigingBORun_succ, krigingBOStep_active_mes cfg wfloCandSet finite_wfloCandSet
      nonempty_wfloCandSet wfloObj σ (fun _ ↦ 1) 2 yStars (congrArg BOIterate.status hst₁_eq)
      (by rw [hev₁]; simp [cfg]) hvar₁ htrig₁ heval₁, hmes1, hs1, hv1, hev₁]
    rfl
  let st₂ := krigingBORun cfg wfloCandSet finite_wfloCandSet nonempty_wfloCandSet wfloObj σ
    (fun _ ↦ 1) 2 yStars 2 st₀
  have hs2 : st₂.samples = xs₂ := congrArg BOIterate.samples hst₂_eq
  have hv2 : st₂.values = ys₂ := congrArg BOIterate.values hst₂_eq
  have hnd₂ : st₂.samples.Nodup := by
    rw [hs2]; simp [xs₂, hne01, hne02, hne03, hne12, hne13, hne23]
  have hdom₂ : ∀ x ∈ st₂.samples, x ∈ wfloCandSet := by
    rw [hs2]; intro x hx; simpa [xs₂, wfloCandSet] using hx
  have hexh₂ : ∀ x ∈ wfloCandSet, x ∈ st₂.samples := by
    rw [hs2]; intro x hx; simpa [xs₂, wfloCandSet] using hx
  have hvar₂ : cfg.epsVar ≤ topPopulationStdDev cfg.popSize st₂.values := by
    rw [hv2]
    exact topPopulationStdDev_ge_of_two_mem (by decide) (u := wfloObj wfloX0)
      (v := wfloObj wfloX1) (by simp [ys₂]) (by simp [ys₂]) (by rw [hf0, hf1]; norm_num)
      (by simp [cfg]) (by simp [ys₂, cfg, hf0, hf1]; norm_num)
  have hstop₃ := krigingBOStep_stoppedMES_of_exhausted (cfg := cfg) rfl
    (by simp [cfg]) finite_wfloCandSet nonempty_wfloCandSet wfloObj σ
    (by norm_num : (0 : ℝ) < 2) le_rfl (fun _ ↦ zero_lt_one) yStars
    (congrArg BOIterate.status hst₂_eq)
    (by rw [congrArg BOIterate.evals hst₂_eq]; simp [cfg]) hvar₂ hnd₂
    (by rw [hs2, hv2]; rfl) hdom₂ hexh₂
  have hst₃_eq : krigingBORun cfg wfloCandSet finite_wfloCandSet nonempty_wfloCandSet wfloObj σ
      (fun _ ↦ 1) 2 yStars 3 st₀ =
      krigingBOStep cfg wfloCandSet finite_wfloCandSet nonempty_wfloCandSet wfloObj σ
        (fun _ ↦ 1) 2 yStars st₂ :=
    krigingBORun_succ cfg wfloCandSet finite_wfloCandSet nonempty_wfloCandSet wfloObj σ
      (fun _ ↦ 1) 2 yStars 2 st₀
  refine ⟨lo, hi, F, wfloCandSet, finite_wfloCandSet, nonempty_wfloCandSet, X_lhs, expand,
    wfloPs, ![1], σ, yStars, hσ_pos, hD_sub, ?_, hlhs, ⟨1, hx1_not⟩,
    by rw [hinit_eq]; rfl, congrArg BOIterate.status hst₁_eq,
    congrArg BOIterate.usedSwitch hst₁_eq, congrArg BOIterate.evals hst₁_eq, htrig₁,
    congrArg BOIterate.status hst₂_eq, congrArg BOIterate.usedSwitch hst₂_eq,
    congrArg BOIterate.evals hst₂_eq, hnd₂, hdom₂, ?_, ?_,
    hst₃_eq.symm ▸ hstop₃.1,
    (hst₃_eq.symm ▸ hstop₃.2.2.1).trans (congrArg BOIterate.evals hst₂_eq),
    hst₃_eq.symm ▸ hstop₃.2.2.2⟩
  · intro _ p hp; dsimp [wfloPs]; nlinarith [sq_nonneg (p.1 - 5 / 2)]
  · change bestObservedValue st₀.values < bestObservedValue st₁.values
    rw [hv0, hv1]; simp [ys₁, hf0, hf1, hf2]; norm_num
  · change bestObservedValue st₁.values < bestObservedValue st₂.values
    rw [hv1, hv2]; simp [ys₁, ys₂, hf0, hf1, hf2, hf3]; norm_num

end WFLOSurrogateWitness

end Papers.arxiv_2502_10778
