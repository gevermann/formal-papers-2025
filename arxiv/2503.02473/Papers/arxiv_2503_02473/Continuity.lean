module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youri Davydov, Vladimir Rotar, "Point
   Process Approach to the Winner Problem", arXiv:2503.02473, https://arxiv.org/abs/2503.02473.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.02473/README.md.
-/

public import Papers.arxiv_2503_02473.PointProcessLimit
public import Papers.arxiv_2503_02473.WinnerProcess
public import PaperLib.Probability.PointProcess.PointConfiguration.MeasureBridge
public import TauCeti.MeasureTheory.Measure.IntegerValued.Basic

import PaperLib.Probability.PointProcess.PoissonConfigMeasure
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.Basic.Real.Basic
import TauCeti.Probability.PointProcess.Poisson.IntegerValued

/-!
# Simple Distinct Point Configurations and Almost-Everywhere Continuity of $M$ and $A$

This module establishes the almost-everywhere vague continuity of the maximum functional $M$ and
argmax functional $A$ from Section 3 of Davydov–Rotar (`arXiv:2503.02473`):

1. Characterizes simple, non-empty, top-free, boundary-free integer-valued point configurations on
   $[0, 1] \times \mathbb{R}_+$ with pairwise distinct time and value coordinates on their atoms
   (`IsSimpleDistinctConfig`).
2. Proves vague continuity of `maxFunctional` and `argmaxFunctional` at every configuration in
   `IsSimpleDistinctConfig` (`continuousAt_maxFunctional`, `continuousAt_argmaxFunctional`).
3. Proves via the Campbell–Mecke formula that a Poisson point process $\zeta$ with atomless
   intensity $\mu \times \gamma$ ($\gamma(\mathbb{R}_+) = \infty$, $\gamma(\{+\infty\}) = 0$)
   belongs to `IsSimpleDistinctConfig` almost surely
   (`ae_isSimpleDistinctConfig_poissonPointProcessLaw`).

## Main declarations

- `Papers.«arxiv-2503.02473».IsSimpleDistinctConfig`
- `Papers.«arxiv-2503.02473».continuousAt_maxFunctional`
- `Papers.«arxiv-2503.02473».continuousAt_argmaxFunctional`
- `Papers.«arxiv-2503.02473».ae_isSimpleDistinctConfig_poissonPointProcessLaw`

## Source correspondence

- `main.tex` (Section 3, lines 301–303):
  - `IsSimpleDistinctConfig`, `continuousAt_maxFunctional`, `continuousAt_argmaxFunctional`,
    `ae_isSimpleDistinctConfig_poissonPointProcessLaw`.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped CompactlySupported ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2503_02473

section Continuity

open RPlus

/-- A locally finite measure $\kappa$ on $[0, 1] \times \mathbb{R}_+$ is a non-empty, top-free,
boundary-free, simple integer-valued point configuration with pairwise distinct time and value
coordinates on its atoms (`main.tex:301-303`). -/
def IsSimpleDistinctConfig (κ : LocallyFiniteMeasure (I × RPlus)) : Prop :=
  (κ : Measure (I × RPlus)).IsIntegerValued ∧
    (κ : Measure (I × RPlus)) Set.univ ≠ 0 ∧
    (κ : Measure (I × RPlus)) (Set.univ ×ˢ {RPlus.top}) = 0 ∧
    (∀ p : I × RPlus, (κ : Measure (I × RPlus)) {p} ≤ 1) ∧
    (∀ p : I × RPlus, (κ : Measure (I × RPlus)) {p} ≠ 0 → p.1 ≠ 0 ∧ p.1 ≠ 1) ∧
    ∀ p₁ p₂ : I × RPlus,
      (κ : Measure (I × RPlus)) {p₁} ≠ 0 →
      (κ : Measure (I × RPlus)) {p₂} ≠ 0 →
      p₁ ≠ p₂ → p₁.1 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2

theorem isSimpleDistinctConfig_def {κ : LocallyFiniteMeasure (I × RPlus)} :
    IsSimpleDistinctConfig κ ↔
      (κ : Measure (I × RPlus)).IsIntegerValued ∧
        (κ : Measure (I × RPlus)) Set.univ ≠ 0 ∧
        (κ : Measure (I × RPlus)) (Set.univ ×ˢ {RPlus.top}) = 0 ∧
        (∀ p : I × RPlus, (κ : Measure (I × RPlus)) {p} ≤ 1) ∧
        (∀ p : I × RPlus, (κ : Measure (I × RPlus)) {p} ≠ 0 → p.1 ≠ 0 ∧ p.1 ≠ 1) ∧
        ∀ p₁ p₂ : I × RPlus,
          (κ : Measure (I × RPlus)) {p₁} ≠ 0 →
          (κ : Measure (I × RPlus)) {p₂} ≠ 0 →
          p₁ ≠ p₂ → p₁.1 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2 :=
  Iff.rfl

theorem IsSimpleDistinctConfig.isIntegerValued {κ : LocallyFiniteMeasure (I × RPlus)}
    (hκ : IsSimpleDistinctConfig κ) : (κ : Measure (I × RPlus)).IsIntegerValued :=
  hκ.1

theorem IsSimpleDistinctConfig.top_measure_eq_zero {κ : LocallyFiniteMeasure (I × RPlus)}
    (hκ : IsSimpleDistinctConfig κ) :
    (κ : Measure (I × RPlus)) (Set.univ ×ˢ {RPlus.top}) = 0 :=
  hκ.2.2.1

/-- Underlying `PointConfig (I × RPlus)` extracted from a locally finite measure $\kappa$. -/
@[expose] def configOfMeasure (κ : LocallyFiniteMeasure (I × RPlus)) : PointConfig (I × RPlus) :=
  PointConfig.ofMeasure (κ : Measure (I × RPlus))

theorem configOfMeasure_def (κ : LocallyFiniteMeasure (I × RPlus)) :
    configOfMeasure κ = PointConfig.ofMeasure (κ : Measure (I × RPlus)) :=
  rfl

theorem toMeasure_configOfMeasure {κ : LocallyFiniteMeasure (I × RPlus)}
    (hκ : IsSimpleDistinctConfig κ) :
    (configOfMeasure κ).toMeasure = (κ : Measure (I × RPlus)) :=
  PointConfig.toMeasure_ofMeasure hκ.1 hκ.2.2.2.1

theorem mem_pts_configOfMeasure_iff {κ : LocallyFiniteMeasure (I × RPlus)}
    (hκ : IsSimpleDistinctConfig κ) (p : I × RPlus) :
    p ∈ (configOfMeasure κ).pts ↔ (κ : Measure (I × RPlus)) {p} ≠ 0 := by
  rw [← toMeasure_configOfMeasure hκ, PointConfig.toMeasure_singleton_apply]
  by_cases hp : p ∈ (configOfMeasure κ).pts <;> simp [hp]

theorem nonempty_pts_configOfMeasure {κ : LocallyFiniteMeasure (I × RPlus)}
    (hκ : IsSimpleDistinctConfig κ) : (configOfMeasure κ).pts.Nonempty := by
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  have h0 : (configOfMeasure κ).toMeasure Set.univ = 0 := by
    rw [PointConfig.toMeasure_apply _ MeasurableSet.univ, hemp]; simp
  rw [toMeasure_configOfMeasure hκ] at h0; exact hκ.2.1 h0

theorem snd_ne_top_of_mem_pts {κ : LocallyFiniteMeasure (I × RPlus)}
    (hκ : IsSimpleDistinctConfig κ) {p : I × RPlus} (hp : p ∈ (configOfMeasure κ).pts) :
    p.2 ≠ RPlus.top := by
  intro htop
  have hle : (κ : Measure (I × RPlus)) {p} ≤
      (κ : Measure (I × RPlus)) (Set.univ ×ˢ {RPlus.top}) :=
    measure_mono (singleton_subset_iff.mpr ⟨trivial, htop⟩)
  rw [hκ.2.2.1, nonpos_iff_eq_zero] at hle; exact (mem_pts_configOfMeasure_iff hκ p).mp hp hle

theorem fst_ne_zero_one_of_mem_pts {κ : LocallyFiniteMeasure (I × RPlus)}
    (hκ : IsSimpleDistinctConfig κ) {p : I × RPlus} (hp : p ∈ (configOfMeasure κ).pts) :
    p.1 ≠ 0 ∧ p.1 ≠ 1 :=
  hκ.2.2.2.2.1 p ((mem_pts_configOfMeasure_iff hκ p).mp hp)

theorem distinct_coords_of_mem_pts {κ : LocallyFiniteMeasure (I × RPlus)}
    (hκ : IsSimpleDistinctConfig κ) {p₁ p₂ : I × RPlus}
    (hp₁ : p₁ ∈ (configOfMeasure κ).pts) (hp₂ : p₂ ∈ (configOfMeasure κ).pts) (hne : p₁ ≠ p₂) :
    p₁.1 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2 :=
  hκ.2.2.2.2.2 p₁ p₂ ((mem_pts_configOfMeasure_iff hκ p₁).mp hp₁)
    ((mem_pts_configOfMeasure_iff hκ p₂).mp hp₂) hne

theorem measurableSet_setOf_le_val (v : ℝ≥0∞) :
    MeasurableSet { y : RPlus | v ≤ y.val } := by
  by_cases hv : 0 < v
  · by_cases htop : v = ⊤
    · subst htop
      have heq : { y : RPlus | (⊤ : ℝ≥0∞) ≤ y.val } = {RPlus.top} := by
        ext y; simp [RPlus.ext_iff]
      rw [heq]; exact measurableSet_singleton _
    · have hr : 0 < v.toReal := ENNReal.toReal_pos hv.ne' htop
      have heq : { y : RPlus | v ≤ y.val } = tailSet v.toReal hr := by
        ext y; simp [tailSet, ENNReal.ofReal_toReal htop]
      rw [heq]; exact measurableSet_tailSet hr
  · have hv0 : v = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hv); subst hv0
    have heq : { y : RPlus | (0 : ℝ≥0∞) ≤ y.val } = Set.univ := by ext y; simp
    rw [heq]; exact MeasurableSet.univ

theorem finite_pts_inter_tailSet {κ : LocallyFiniteMeasure (I × RPlus)}
    {a : ℝ} (ha : 0 < a) :
    ((configOfMeasure κ).pts ∩ (Set.univ ×ˢ tailSet a ha)).Finite :=
  (configOfMeasure κ).finite_inter
    (IsCompact.prod isCompact_univ (isCompact_tailSet ha)).isBounded

theorem measure_eq_zero_of_disjoint_pts {κ : LocallyFiniteMeasure (I × RPlus)}
    (hκ : IsSimpleDistinctConfig κ) {A : Set (I × RPlus)} (hA : MeasurableSet A)
    (hdisj : Disjoint (configOfMeasure κ).pts A) : (κ : Measure (I × RPlus)) A = 0 := by
  rw [← toMeasure_configOfMeasure hκ, PointConfig.toMeasure_apply _ hA,
    Set.disjoint_iff_inter_eq_empty.mp hdisj]; simp

theorem one_le_measure_of_mem_pts {κ : LocallyFiniteMeasure (I × RPlus)}
    (hκ : IsSimpleDistinctConfig κ) {A : Set (I × RPlus)} (hA : MeasurableSet A)
    {p : I × RPlus} (hp : p ∈ (configOfMeasure κ).pts) (hpA : p ∈ A) :
    1 ≤ (κ : Measure (I × RPlus)) A := by
  rw [← toMeasure_configOfMeasure hκ, PointConfig.toMeasure_apply _ hA]
  have h1 : (1 : ℕ∞) ≤ ((configOfMeasure κ).pts ∩ A).encard :=
    Order.one_le_iff_pos.mpr (Set.encard_pos.mpr ⟨p, hp, hpA⟩)
  exact_mod_cast h1

theorem measure_eq_one_of_inter_pts_eq_singleton {κ : LocallyFiniteMeasure (I × RPlus)}
    (hκ : IsSimpleDistinctConfig κ) {A : Set (I × RPlus)} (hA : MeasurableSet A)
    {p : I × RPlus} (hinter : (configOfMeasure κ).pts ∩ A = {p}) :
    (κ : Measure (I × RPlus)) A = 1 := by
  rw [← toMeasure_configOfMeasure hκ, PointConfig.toMeasure_apply _ hA, hinter]; simp

private lemma frontier_Ici_prod_tailSet_subset (t : I) {a : ℝ} (ha : 0 < a) :
    frontier (Set.Ici t ×ˢ tailSet a ha) ⊆
      ({t} ×ˢ tailSet a ha) ∪ (Set.Ici t ×ˢ {ofReal ha}) := by
  rw [frontier_prod_eq, isClosed_Ici.closure_eq, (isClosed_tailSet ha).closure_eq]
  rintro p (⟨hp1, hp2⟩ | ⟨hp1, hp2⟩)
  · exact Or.inr ⟨hp1, frontier_tailSet_subset ha hp2⟩
  · refine Or.inl ⟨?_, hp2⟩
    rw [frontier_eq_closure_inter_closure, isClosed_Ici.closure_eq] at hp1
    have hsub : closure (Set.Ici t)ᶜ ⊆ Set.Iic t :=
      isClosed_Iic.closure_subset_iff.mpr fun y hy ↦ le_of_lt (not_le.mp hy)
    exact le_antisymm (hsub hp1.2) hp1.1

theorem exists_ofReal_notMem_snd_pts {κ : LocallyFiniteMeasure (I × RPlus)}
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    ∃ (z : ℝ) (hz : 0 < z), x < z ∧ z < y ∧ ∀ p ∈ (configOfMeasure κ).pts, p.2 ≠ ofReal hz := by
  obtain ⟨z, hz_mem, hz_not⟩ := ((Set.Ioo_infinite hxy).sdiff
    ((finite_pts_inter_tailSet hx).image (fun p : I × RPlus ↦ p.2.val.toReal))).nonempty
  have hz : 0 < z := lt_trans hx hz_mem.1
  refine ⟨z, hz, hz_mem.1, hz_mem.2, fun p hp heq ↦ hz_not ⟨p, ⟨hp, trivial, ?_⟩, ?_⟩⟩
  · rw [mem_tailSet, heq, val_ofReal]; exact ENNReal.ofReal_le_ofReal hz_mem.1.le
  · change p.2.val.toReal = z; rw [heq, val_ofReal, ENNReal.toReal_ofReal hz.le]

theorem exists_I_notMem_fst_pts {κ : LocallyFiniteMeasure (I × RPlus)} {x y : I}
    (hxy : x < y) : ∃ z : I, x < z ∧ z < y ∧ ∀ p ∈ (configOfMeasure κ).pts, p.1 ≠ z := by
  have hunion : (configOfMeasure κ).pts = ⋃ n : ℕ, ((configOfMeasure κ).pts ∩
      (Set.univ ×ˢ tailSet (1 / ((n : ℝ) + 1)) (by positivity))) := by
    ext p; simp only [mem_iUnion, mem_inter_iff, mem_prod, Set.mem_univ, true_and, mem_tailSet]
    refine ⟨fun hp ↦ ?_, fun ⟨_, hp, _⟩ ↦ hp⟩
    by_cases htop : p.2.val = ⊤
    · exact ⟨0, hp, by rw [htop]; exact le_top⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos p.2.pos.ne' htop)
      exact ⟨n, hp, by rw [← ENNReal.ofReal_toReal htop]; exact ENNReal.ofReal_le_ofReal hn.le⟩
  have hpts_cnt : (configOfMeasure κ).pts.Countable := by
    rw [hunion]; exact Set.countable_iUnion fun n ↦ (finite_pts_inter_tailSet _).countable
  have hvol_bad : (volume : Measure ℝ)
      ((fun p : I × RPlus ↦ (p.1 : ℝ)) '' (configOfMeasure κ).pts) = 0 :=
    (hpts_cnt.image _).measure_zero _
  have hvol_ioo : (0 : ℝ≥0∞) < (volume : Measure ℝ) (Set.Ioo (x : ℝ) (y : ℝ)) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (Subtype.coe_lt_coe.mpr hxy))
  have hne : (Set.Ioo (x : ℝ) (y : ℝ) \
      ((fun p : I × RPlus ↦ (p.1 : ℝ)) '' (configOfMeasure κ).pts)).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact not_lt_of_ge ((measure_mono hemp).trans hvol_bad.le) hvol_ioo
  obtain ⟨r, hr_mem, hr_not⟩ := hne
  exact ⟨⟨r, le_trans x.2.1 hr_mem.1.le, le_trans hr_mem.2.le y.2.2⟩,
    Subtype.coe_lt_coe.mpr hr_mem.1, Subtype.coe_lt_coe.mpr hr_mem.2,
    fun p hp heq ↦ hr_not ⟨p, hp, congrArg Subtype.val heq⟩⟩

private lemma exists_unique_max_pt {κ : LocallyFiniteMeasure (I × RPlus)}
    (hκ : IsSimpleDistinctConfig κ) :
    ∃ pMax ∈ (configOfMeasure κ).pts,
      (∀ p ∈ (configOfMeasure κ).pts, p.2 ≤ pMax.2) ∧
      (∀ p ∈ (configOfMeasure κ).pts, p ≠ pMax → p.2 < pMax.2) := by
  obtain ⟨p₀, hp₀⟩ := nonempty_pts_configOfMeasure hκ
  have hp₀_val_ne : p₀.2.val ≠ ⊤ := fun h ↦ snd_ne_top_of_mem_pts hκ hp₀ (RPlus.ext h)
  have hr₀ : 0 < p₀.2.val.toReal := ENNReal.toReal_pos p₀.2.pos.ne' hp₀_val_ne
  let S := (configOfMeasure κ).pts ∩ (Set.univ ×ˢ tailSet p₀.2.val.toReal hr₀)
  have hS_fin : S.Finite := finite_pts_inter_tailSet hr₀
  have hp₀_S : p₀ ∈ S := ⟨hp₀, trivial, (ENNReal.ofReal_toReal hp₀_val_ne).le⟩
  obtain ⟨pMax, hpMax_mem, hpMax_ge⟩ :=
    Finset.exists_max_image hS_fin.toFinset (fun p ↦ p.2) ⟨p₀, hS_fin.mem_toFinset.mpr hp₀_S⟩
  have hpMax_S : pMax ∈ S := hS_fin.mem_toFinset.mp hpMax_mem
  have hall : ∀ p ∈ (configOfMeasure κ).pts, p.2 ≤ pMax.2 := fun p hp ↦ by
    by_cases hp_tail : p ∈ Set.univ ×ˢ tailSet p₀.2.val.toReal hr₀
    · exact hpMax_ge p (hS_fin.mem_toFinset.mpr ⟨hp, hp_tail⟩)
    · have hlt : p.2.val < p₀.2.val := by
        rw [← ENNReal.ofReal_toReal hp₀_val_ne]
        exact lt_of_not_ge fun hle ↦ hp_tail ⟨trivial, hle⟩
      exact (le_of_lt hlt).trans (hpMax_ge p₀ (hS_fin.mem_toFinset.mpr hp₀_S))
  exact ⟨pMax, hpMax_S.1, hall, fun p hp hne ↦ lt_of_le_of_ne (hall p hp) fun heq ↦
    (distinct_coords_of_mem_pts hκ hp hpMax_S.1 hne).2 heq⟩

private lemma maxFunctional_eq_of_isSimpleDistinctConfig
    {κ : LocallyFiniteMeasure (I × RPlus)} (hκ : IsSimpleDistinctConfig κ)
    {pMax : I × RPlus} (hpMax : pMax ∈ (configOfMeasure κ).pts)
    (hpMax_ge : ∀ p ∈ (configOfMeasure κ).pts, p.2 ≤ pMax.2) :
    maxFunctional κ = pMax.2 := by
  have hval_eq : maxVal κ = pMax.2.val := by
    apply le_antisymm
    · refine sSup_le fun v ⟨_, hge⟩ ↦ ?_
      by_contra hgt; push Not at hgt
      have hdisj : Disjoint (configOfMeasure κ).pts
          ((Set.univ : Set I) ×ˢ { y : RPlus | v ≤ y.val }) := by
        rw [Set.disjoint_left]; intro p hp ⟨_, hp2⟩
        exact not_lt_of_ge (hp2.trans (show p.2.val ≤ pMax.2.val from hpMax_ge p hp)) hgt
      rw [measure_eq_zero_of_disjoint_pts hκ
        (MeasurableSet.univ.prod (measurableSet_setOf_le_val v)) hdisj] at hge
      exact not_lt_of_ge hge (by norm_num)
    · rw [le_maxVal_iff κ pMax.2.pos]
      exact (by norm_num : (1 / 2 : ℝ≥0∞) ≤ 1).trans (one_le_measure_of_mem_pts hκ
        (MeasurableSet.univ.prod (measurableSet_setOf_le_val pMax.2.val)) hpMax
        ⟨trivial, show pMax.2.val ≤ pMax.2.val from le_rfl⟩)
  rw [maxFunctional_of_pos (by rw [hval_eq]; exact pMax.2.pos)]; ext; exact hval_eq

private lemma argmaxFunctional_eq_of_isSimpleDistinctConfig
    {κ : LocallyFiniteMeasure (I × RPlus)} (hκ : IsSimpleDistinctConfig κ)
    {pMax : I × RPlus} (hpMax : pMax ∈ (configOfMeasure κ).pts)
    (hpMax_ge : ∀ p ∈ (configOfMeasure κ).pts, p.2 ≤ pMax.2)
    (hpMax_uniq : ∀ p ∈ (configOfMeasure κ).pts, p ≠ pMax → p.2 < pMax.2) :
    argmaxFunctional κ = pMax.1 := by
  have hmax : maxFunctional κ = pMax.2 :=
    maxFunctional_eq_of_isSimpleDistinctConfig hκ hpMax hpMax_ge
  have hmem_max : 1 / 4 ≤ (κ : Measure (I × RPlus))
      (Set.Ici pMax.1 ×ˢ { y : RPlus | (maxFunctional κ).val ≤ y.val }) :=
    (by norm_num : (1 / 4 : ℝ≥0∞) ≤ 1).trans (one_le_measure_of_mem_pts hκ
      (measurableSet_Ici.prod (measurableSet_setOf_le_val _)) hpMax
      ⟨le_rfl, by change (maxFunctional κ).val ≤ pMax.2.val; rw [hmax]⟩)
  apply le_antisymm
  · refine csSup_le ⟨pMax.1, hmem_max⟩ fun t ht ↦ ?_
    change 1 / 4 ≤ (κ : Measure (I × RPlus))
      (Set.Ici t ×ˢ { y : RPlus | (maxFunctional κ).val ≤ y.val }) at ht
    by_contra hnot; push Not at hnot
    have hdisj : Disjoint (configOfMeasure κ).pts
        (Set.Ici t ×ˢ { y : RPlus | (maxFunctional κ).val ≤ y.val }) := by
      rw [Set.disjoint_left]; intro p hp ⟨hp1, hp2⟩
      have hpeq : p = pMax := by
        by_contra hne; rw [hmax] at hp2; exact not_lt_of_ge hp2 (hpMax_uniq p hp hne)
      subst hpeq; exact not_lt_of_ge hp1 hnot
    rw [measure_eq_zero_of_disjoint_pts hκ
      (measurableSet_Ici.prod (measurableSet_setOf_le_val _)) hdisj] at ht
    exact not_lt_of_ge ht (by norm_num)
  · by_cases h0 : pMax.1 = 0
    · rw [h0]; exact unitInterval.nonneg'
    · rw [le_argmaxFunctional_iff κ (pos_iff_ne_zero.mpr h0)]; exact hmem_max

theorem tendsto_measure_Ici_prod_tailSet {κ : LocallyFiniteMeasure (I × RPlus)}
    (hκ : IsSimpleDistinctConfig κ) (t : I) {y : ℝ} (hy : 0 < y)
    (ht : ∀ p ∈ (configOfMeasure κ).pts, p.1 ≠ t)
    (hy_avoid : ∀ p ∈ (configOfMeasure κ).pts, p.2 ≠ ofReal hy) :
    Tendsto (fun κ' : LocallyFiniteMeasure (I × RPlus) ↦
      (κ' : Measure (I × RPlus)) (Set.Ici t ×ˢ tailSet y hy))
      (𝓝 κ) (𝓝 ((κ : Measure (I × RPlus)) (Set.Ici t ×ˢ tailSet y hy))) := by
  have hcomp := IsCompact.prod (isClosed_Ici (a := t)).isCompact (isCompact_tailSet hy)
  refine LocallyFiniteMeasure.tendsto_measure_of_null_frontier (tendsto_id (x := 𝓝 κ))
    (measurableSet_Ici.prod (measurableSet_tailSet hy))
    (by rw [hcomp.isClosed.closure_eq]; exact hcomp) ?_
  refine measure_mono_null (frontier_Ici_prod_tailSet_subset t hy) (measure_union_null ?_ ?_)
  · refine measure_eq_zero_of_disjoint_pts hκ
      ((measurableSet_singleton t).prod (measurableSet_tailSet hy)) ?_
    rw [Set.disjoint_left]; intro p hp ⟨hp1, _⟩; exact ht p hp hp1
  · refine measure_eq_zero_of_disjoint_pts hκ
      (measurableSet_Ici.prod (measurableSet_singleton _)) ?_
    rw [Set.disjoint_left]; intro p hp ⟨_, hp2⟩; exact hy_avoid p hp hp2

theorem measure_univ_prod_eq_add_Iio_Ici (μ : Measure (I × RPlus)) (t : I)
    {B : Set RPlus} (hB : MeasurableSet B) :
    μ ((Set.univ : Set I) ×ˢ B) = μ (Set.Iio t ×ˢ B) + μ (Set.Ici t ×ˢ B) := by
  have hunion : (Set.univ : Set I) ×ˢ B = (Set.Iio t ×ˢ B) ∪ (Set.Ici t ×ˢ B) := by
    ext p; simp only [Set.mem_union, mem_prod, Set.mem_univ, Set.mem_Iio, Set.mem_Ici]
    exact ⟨fun hp ↦ (lt_or_ge p.1 t).imp (fun h ↦ ⟨h, hp.2⟩) (fun h ↦ ⟨h, hp.2⟩),
      fun h ↦ h.elim (fun h ↦ ⟨trivial, h.2⟩) (fun h ↦ ⟨trivial, h.2⟩)⟩
  have hdisj : Disjoint (Set.Iio t ×ˢ B) (Set.Ici t ×ˢ B) := by
    rw [Set.disjoint_left]; intro p ⟨hp1, _⟩ ⟨hp2, _⟩; exact not_lt_of_ge hp2 hp1
  rw [hunion, measure_union hdisj (measurableSet_Ici.prod hB)]

/-- At any `IsSimpleDistinctConfig` point configuration $\kappa$, the maximum functional $M$ is
continuous in the vague topology (`main.tex:302`). -/
theorem continuousAt_maxFunctional {κ : LocallyFiniteMeasure (I × RPlus)}
    (hκ : IsSimpleDistinctConfig κ) : ContinuousAt maxFunctional κ := by
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨pMax, hpMax_pts, hpMax_ge, _⟩ := exists_unique_max_pt hκ
  have hpMax_val_ne : pMax.2.val ≠ ⊤ := fun h ↦ snd_ne_top_of_mem_pts hκ hpMax_pts (RPlus.ext h)
  let yMax : ℝ := pMax.2.val.toReal
  have hyMax : 0 < yMax := ENNReal.toReal_pos pMax.2.pos.ne' hpMax_val_ne
  have hpMax_eq : pMax.2 = ofReal hyMax := RPlus.ext (ENNReal.ofReal_toReal hpMax_val_ne).symm
  have hmaxκ : maxFunctional κ = ofReal hyMax :=
    (maxFunctional_eq_of_isSimpleDistinctConfig hκ hpMax_pts hpMax_ge).trans hpMax_eq
  let δ := min (yMax / 2) (ε * yMax ^ 2 / 4)
  have hδ : 0 < δ := lt_min (half_pos hyMax) (by positivity)
  obtain ⟨a₁, ha₁, ha₁_gt_sub, ha₁_lt, ha₁_avoid⟩ := exists_ofReal_notMem_snd_pts (κ := κ)
    (sub_pos.mpr (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hyMax))) (sub_lt_self yMax hδ)
  obtain ⟨a₂, ha₂, ha₂_gt, _, ha₂_avoid⟩ :=
    exists_ofReal_notMem_snd_pts (κ := κ) hyMax (lt_add_of_pos_right yMax hδ)
  have huniv_eq : (Set.univ : Set I) = Set.Ici (0 : I) := by ext x; simp
  have hne0_pts : ∀ p ∈ (configOfMeasure κ).pts, p.1 ≠ (0 : I) :=
    fun p hp ↦ (fst_ne_zero_one_of_mem_pts hκ hp).1
  have hge₁ : 1 ≤ (κ : Measure (I × RPlus)) ((Set.univ : Set I) ×ˢ tailSet a₁ ha₁) := by
    refine one_le_measure_of_mem_pts hκ (MeasurableSet.univ.prod (measurableSet_tailSet ha₁))
      hpMax_pts ⟨trivial, ?_⟩
    rw [mem_tailSet, hpMax_eq, val_ofReal]; exact ENNReal.ofReal_le_ofReal ha₁_lt.le
  have hzero₂ : (κ : Measure (I × RPlus)) ((Set.univ : Set I) ×ˢ tailSet a₂ ha₂) = 0 := by
    refine measure_eq_zero_of_disjoint_pts hκ
      (MeasurableSet.univ.prod (measurableSet_tailSet ha₂)) ?_
    rw [Set.disjoint_left]; intro p hp ⟨_, hp2⟩
    have hlt : pMax.2 < ofReal ha₂ := by
      rw [hpMax_eq]; exact (RPlus.ofReal_lt_ofReal_iff hyMax ha₂).mpr ha₂_gt
    exact not_lt_of_ge (hp2.trans (hpMax_ge p hp)) hlt
  have htend₁ : Tendsto (fun κ' : LocallyFiniteMeasure (I × RPlus) ↦
      (κ' : Measure (I × RPlus)) ((Set.univ : Set I) ×ˢ tailSet a₁ ha₁))
      (𝓝 κ) (𝓝 ((κ : Measure (I × RPlus)) ((Set.univ : Set I) ×ˢ tailSet a₁ ha₁))) := by
    simpa only [huniv_eq] using tendsto_measure_Ici_prod_tailSet hκ 0 ha₁ hne0_pts ha₁_avoid
  have htend₂ : Tendsto (fun κ' : LocallyFiniteMeasure (I × RPlus) ↦
      (κ' : Measure (I × RPlus)) ((Set.univ : Set I) ×ˢ tailSet a₂ ha₂))
      (𝓝 κ) (𝓝 ((κ : Measure (I × RPlus)) ((Set.univ : Set I) ×ˢ tailSet a₂ ha₂))) := by
    simpa only [huniv_eq] using tendsto_measure_Ici_prod_tailSet hκ 0 ha₂ hne0_pts ha₂_avoid
  have hev₁ : ∀ᶠ κ' : LocallyFiniteMeasure (I × RPlus) in 𝓝 κ,
      1 / 2 ≤ (κ' : Measure (I × RPlus)) ((Set.univ : Set I) ×ˢ tailSet a₁ ha₁) :=
    (Filter.Tendsto.eventually_const_lt (lt_of_lt_of_le (by norm_num) hge₁) htend₁).mono
      fun _ h ↦ h.le
  have hev₂ : ∀ᶠ κ' : LocallyFiniteMeasure (I × RPlus) in 𝓝 κ,
      (κ' : Measure (I × RPlus)) ((Set.univ : Set I) ×ˢ tailSet a₂ ha₂) < 1 / 2 :=
    htend₂.eventually_lt_const (by rw [hzero₂]; norm_num)
  filter_upwards [hev₁, hev₂] with κ' hκ'₁ hκ'₂
  have hpos_maxVal : 0 < maxVal κ' :=
    (ofReal ha₁).pos.trans_le ((le_maxVal_iff κ' (ofReal ha₁).pos).mpr hκ'₁)
  have hlow : ofReal ha₁ ≤ maxFunctional κ' := by
    rw [maxFunctional_of_pos hpos_maxVal]; exact (le_maxVal_iff κ' (ofReal ha₁).pos).mpr hκ'₁
  have hhigh : maxFunctional κ' ≤ ofReal ha₂ := by
    rw [maxFunctional_of_pos hpos_maxVal]; refine sSup_le (α := ℝ≥0∞) fun v ⟨_, hv⟩ ↦ ?_
    by_contra hgt; push Not at hgt
    have hmono : (κ' : Measure (I × RPlus)) ((Set.univ : Set I) ×ˢ { y | v ≤ y.val }) ≤
        (κ' : Measure (I × RPlus)) ((Set.univ : Set I) ×ˢ tailSet a₂ ha₂) :=
      measure_mono (Set.prod_mono Set.Subset.rfl fun _ hy ↦ (le_of_lt hgt).trans hy)
    exact not_lt_of_ge (hv.trans hmono) hκ'₂
  have hinv_ofReal {r : ℝ} (hr : 0 < r) : (ofReal hr).val⁻¹.toReal = r⁻¹ := by
    rw [val_ofReal, ← ENNReal.ofReal_inv_of_pos hr, ENNReal.toReal_ofReal (inv_nonneg.mpr hr.le)]
  have hinv_mono {u v : RPlus} (huv : u ≤ v) : v.val⁻¹.toReal ≤ u.val⁻¹.toReal :=
    (ENNReal.toReal_le_toReal (ENNReal.inv_lt_top.mpr v.pos).ne
      (ENNReal.inv_lt_top.mpr u.pos).ne).mpr (ENNReal.inv_le_inv.mpr huv)
  rw [hmaxκ, RPlus.dist_eq, hinv_ofReal hyMax]
  have hinv_low : a₂⁻¹ ≤ (maxFunctional κ').val⁻¹.toReal :=
    (hinv_ofReal ha₂).symm.trans_le (hinv_mono hhigh)
  have hinv_high : (maxFunctional κ').val⁻¹.toReal ≤ a₁⁻¹ :=
    (hinv_mono hlow).trans_eq (hinv_ofReal ha₁)
  have ha₁_half : yMax / 2 < a₁ := by linarith [min_le_left (yMax / 2) (ε * yMax ^ 2 / 4)]
  have hδ_le : δ ≤ ε * yMax ^ 2 / 4 := min_le_right _ _
  have hbound₁ : a₁⁻¹ - yMax⁻¹ < ε := by
    rw [show a₁⁻¹ - yMax⁻¹ = (yMax - a₁) / (a₁ * yMax) by field_simp [ha₁.ne', hyMax.ne'],
      div_lt_iff₀ (mul_pos ha₁ hyMax)]; nlinarith [sq_nonneg yMax]
  have hbound₂ : yMax⁻¹ - a₂⁻¹ < ε := by
    rw [show yMax⁻¹ - a₂⁻¹ = (a₂ - yMax) / (a₂ * yMax) by field_simp [ha₂.ne', hyMax.ne'],
      div_lt_iff₀ (mul_pos ha₂ hyMax)]; nlinarith [sq_nonneg yMax]
  rw [abs_lt]; exact ⟨by linarith, by linarith⟩

/-- At any `IsSimpleDistinctConfig` point configuration $\kappa$, the argmax functional $A$ is
continuous in the vague topology (`main.tex:302`). -/
theorem continuousAt_argmaxFunctional {κ : LocallyFiniteMeasure (I × RPlus)}
    (hκ : IsSimpleDistinctConfig κ) : ContinuousAt argmaxFunctional κ := by
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨pMax, hpMax_pts, hpMax_ge, hpMax_uniq⟩ := exists_unique_max_pt hκ
  have hpMax_val_ne : pMax.2.val ≠ ⊤ := fun h ↦ snd_ne_top_of_mem_pts hκ hpMax_pts (RPlus.ext h)
  let yMax : ℝ := pMax.2.val.toReal
  have hyMax : 0 < yMax := ENNReal.toReal_pos pMax.2.pos.ne' hpMax_val_ne
  have hpMax_eq : pMax.2 = ofReal hyMax := RPlus.ext (ENNReal.ofReal_toReal hpMax_val_ne).symm
  have hargκ : argmaxFunctional κ = pMax.1 :=
    argmaxFunctional_eq_of_isSimpleDistinctConfig hκ hpMax_pts hpMax_ge hpMax_uniq
  let S := (configOfMeasure κ).pts ∩ (Set.univ ×ˢ tailSet (yMax / 2) (half_pos hyMax))
  have hS_fin : S.Finite := finite_pts_inter_tailSet (half_pos hyMax)
  let S' := hS_fin.toFinset.erase pMax
  let yPrev : ℝ :=
    if hS' : S'.Nonempty then max (yMax / 2) (S'.sup' hS' (fun p ↦ p.2.val.toReal))
    else yMax / 2
  have hyPrev_pos : 0 < yPrev := by
    dsimp only [yPrev]; split_ifs with hS'
    · exact lt_of_lt_of_le (half_pos hyMax) (le_max_left _ _)
    · exact half_pos hyMax
  have hyPrev_lt : yPrev < yMax := by
    dsimp only [yPrev]; split_ifs with hS'
    · refine max_lt (half_lt_self hyMax) ((Finset.sup'_lt_iff _).mpr fun p hp ↦ ?_)
      have hp_pts := (hS_fin.mem_toFinset.mp (Finset.mem_of_mem_erase hp)).1
      have hp_val_ne : p.2.val ≠ ⊤ := fun h ↦ snd_ne_top_of_mem_pts hκ hp_pts (RPlus.ext h)
      have hlt := hpMax_uniq p hp_pts (Finset.mem_erase.mp hp).1
      rw [hpMax_eq, RPlus.lt_iff_val_lt, val_ofReal, ← ENNReal.ofReal_toReal hp_val_ne] at hlt
      exact (ENNReal.ofReal_lt_ofReal_iff hyMax).mp hlt
    · exact half_lt_self hyMax
  obtain ⟨a₁, ha₁, ha₁_gt_prev, ha₁_lt, ha₁_avoid⟩ :=
    exists_ofReal_notMem_snd_pts (κ := κ) hyPrev_pos hyPrev_lt
  obtain ⟨a₂, ha₂, ha₂_gt, _, ha₂_avoid⟩ :=
    exists_ofReal_notMem_snd_pts (κ := κ) hyMax (lt_add_of_pos_right yMax zero_lt_one)
  let B : Set (I × RPlus) := (Set.univ : Set I) ×ˢ tailSet a₁ ha₁
  have hB_inter : (configOfMeasure κ).pts ∩ B = {pMax} := by
    ext p; simp only [B, mem_inter_iff, mem_prod, Set.mem_univ, true_and, mem_tailSet,
      mem_singleton_iff]
    refine ⟨fun ⟨hp, hge⟩ ↦ ?_, ?_⟩
    · by_contra hne
      have hyHalf_le : yMax / 2 ≤ yPrev := by
        dsimp only [yPrev]; split_ifs with hS'
        · exact le_max_left _ _
        · exact le_rfl
      have hp_S' : p ∈ S' := Finset.mem_erase.mpr ⟨hne, hS_fin.mem_toFinset.mpr
        ⟨hp, trivial, (ENNReal.ofReal_le_ofReal (hyHalf_le.trans_lt ha₁_gt_prev).le).trans hge⟩⟩
      have hp_val_ne : p.2.val ≠ ⊤ := fun h ↦ snd_ne_top_of_mem_pts hκ hp (RPlus.ext h)
      have hle_sup : p.2.val.toReal ≤ yPrev := by
        dsimp only [yPrev]; rw [dite_eq_left ⟨p, hp_S'⟩]
        exact (Finset.le_sup' (f := fun q : I × RPlus ↦ q.2.val.toReal) hp_S').trans
          (le_max_right _ _)
      rw [← ENNReal.ofReal_toReal hp_val_ne] at hge
      have ha₁_le :=
        (ENNReal.ofReal_le_ofReal_iff (ENNReal.toReal_pos p.2.pos.ne' hp_val_ne).le).mp hge
      linarith
    · rintro rfl; refine ⟨hpMax_pts, ?_⟩
      rw [hpMax_eq, val_ofReal]; exact ENNReal.ofReal_le_ofReal ha₁_lt.le
  have hκB : (κ : Measure (I × RPlus)) B = 1 :=
    measure_eq_one_of_inter_pts_eq_singleton hκ
      (MeasurableSet.univ.prod (measurableSet_tailSet ha₁)) hB_inter
  have huniv_eq : (Set.univ : Set I) = Set.Ici (0 : I) := by ext x; simp
  have hne0_pts : ∀ p ∈ (configOfMeasure κ).pts, p.1 ≠ (0 : I) :=
    fun p hp ↦ (fst_ne_zero_one_of_mem_pts hκ hp).1
  have hzeroB₂ : (κ : Measure (I × RPlus)) ((Set.univ : Set I) ×ˢ tailSet a₂ ha₂) = 0 := by
    refine measure_eq_zero_of_disjoint_pts hκ
      (MeasurableSet.univ.prod (measurableSet_tailSet ha₂)) ?_
    rw [Set.disjoint_left]; intro p hp ⟨_, hp2⟩
    have hlt : pMax.2 < ofReal ha₂ := by
      rw [hpMax_eq]; exact (RPlus.ofReal_lt_ofReal_iff hyMax ha₂).mpr ha₂_gt
    exact not_lt_of_ge (hp2.trans (hpMax_ge p hp)) hlt
  have htendB : Tendsto (fun κ' : LocallyFiniteMeasure (I × RPlus) ↦
      (κ' : Measure (I × RPlus)) B) (𝓝 κ) (𝓝 ((κ : Measure (I × RPlus)) B)) := by
    simpa only [B, huniv_eq] using tendsto_measure_Ici_prod_tailSet hκ 0 ha₁ hne0_pts ha₁_avoid
  have htendB₂ : Tendsto (fun κ' : LocallyFiniteMeasure (I × RPlus) ↦
      (κ' : Measure (I × RPlus)) ((Set.univ : Set I) ×ˢ tailSet a₂ ha₂))
      (𝓝 κ) (𝓝 ((κ : Measure (I × RPlus)) ((Set.univ : Set I) ×ˢ tailSet a₂ ha₂))) := by
    simpa only [huniv_eq] using tendsto_measure_Ici_prod_tailSet hκ 0 ha₂ hne0_pts ha₂_avoid
  have hevB_lo : ∀ᶠ κ' : LocallyFiniteMeasure (I × RPlus) in 𝓝 κ,
      1 / 2 ≤ (κ' : Measure (I × RPlus)) B :=
    (Filter.Tendsto.eventually_const_lt (by rw [hκB]; norm_num) htendB).mono fun _ h ↦ h.le
  have hevB_hi : ∀ᶠ κ' : LocallyFiniteMeasure (I × RPlus) in 𝓝 κ,
      (κ' : Measure (I × RPlus)) B < ENNReal.ofReal (9 / 8) :=
    htendB.eventually_lt_const (by
      rw [hκB, ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))
  have hevB₂ : ∀ᶠ κ' : LocallyFiniteMeasure (I × RPlus) in 𝓝 κ,
      (κ' : Measure (I × RPlus)) ((Set.univ : Set I) ×ˢ tailSet a₂ ha₂) < 1 / 2 :=
    htendB₂.eventually_lt_const (by rw [hzeroB₂]; norm_num)
  obtain ⟨hpMax_ne0, hpMax_ne1⟩ := fst_ne_zero_one_of_mem_pts hκ hpMax_pts
  have ht0 : (0 : I) < pMax.1 := pos_iff_ne_zero.mpr hpMax_ne0
  have ht1 : pMax.1 < (1 : I) := lt_of_le_of_ne unitInterval.le_one' hpMax_ne1
  let t₁_lo : I := ⟨max 0 ((pMax.1 : ℝ) - ε / 2), le_max_left _ _,
    max_le zero_le_one ((sub_le_self _ (by positivity)).trans pMax.1.2.2)⟩
  obtain ⟨t₁, ht₁_gt, ht₁_lt, ht₁_avoid⟩ := exists_I_notMem_fst_pts (κ := κ) (x := t₁_lo)
    (Subtype.coe_lt_coe.mp (max_lt (Subtype.coe_lt_coe.mpr ht0)
      (sub_lt_self (pMax.1 : ℝ) (half_pos hε))))
  let t₂_hi : I := ⟨min 1 ((pMax.1 : ℝ) + ε / 2),
    le_min zero_le_one (add_nonneg pMax.1.2.1 (by positivity)), min_le_left _ _⟩
  obtain ⟨t₂, ht₂_gt, ht₂_lt, ht₂_avoid⟩ := exists_I_notMem_fst_pts (κ := κ) (y := t₂_hi)
    (Subtype.coe_lt_coe.mp (lt_min (Subtype.coe_lt_coe.mpr ht1)
      (lt_add_of_pos_right (pMax.1 : ℝ) (half_pos hε))))
  let L₁ : Set (I × RPlus) := Set.Ici t₁ ×ˢ tailSet a₁ ha₁
  let L₂ : Set (I × RPlus) := Set.Ici t₂ ×ˢ tailSet a₁ ha₁
  have hgeL₁ : 1 ≤ (κ : Measure (I × RPlus)) L₁ := by
    refine one_le_measure_of_mem_pts hκ (measurableSet_Ici.prod (measurableSet_tailSet ha₁))
      hpMax_pts ⟨ht₁_lt.le, ?_⟩
    rw [mem_tailSet, hpMax_eq, val_ofReal]; exact ENNReal.ofReal_le_ofReal ha₁_lt.le
  have hzeroL₂ : (κ : Measure (I × RPlus)) L₂ = 0 := by
    refine measure_eq_zero_of_disjoint_pts hκ
      (measurableSet_Ici.prod (measurableSet_tailSet ha₁)) ?_
    rw [Set.disjoint_left]; intro p hp ⟨hp1, hp2⟩
    have hp_B : p ∈ (configOfMeasure κ).pts ∩ B := ⟨hp, trivial, hp2⟩
    rw [hB_inter, mem_singleton_iff] at hp_B; subst hp_B
    exact not_lt_of_ge hp1 ht₂_gt
  have hevL₁ : ∀ᶠ κ' : LocallyFiniteMeasure (I × RPlus) in 𝓝 κ,
      ENNReal.ofReal (7 / 8) ≤ (κ' : Measure (I × RPlus)) L₁ :=
    (Filter.Tendsto.eventually_const_lt (by
      have h1 : ENNReal.ofReal (7 / 8) < 1 := by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
      exact h1.trans_le hgeL₁)
      (tendsto_measure_Ici_prod_tailSet hκ t₁ ha₁ ht₁_avoid ha₁_avoid)).mono fun _ h ↦ h.le
  have hevL₂ : ∀ᶠ κ' : LocallyFiniteMeasure (I × RPlus) in 𝓝 κ,
      (κ' : Measure (I × RPlus)) L₂ < 1 / 4 :=
    (tendsto_measure_Ici_prod_tailSet hκ t₂ ha₁ ht₂_avoid ha₁_avoid).eventually_lt_const
      (by rw [hzeroL₂]; norm_num)
  filter_upwards [hevB_lo, hevB_hi, hevB₂, hevL₁, hevL₂] with κ' hB_lo hB_hi hB₂ hL₁ hL₂
  have hpos_κ' : 0 < maxVal κ' :=
    (ofReal ha₁).pos.trans_le ((le_maxVal_iff κ' (ofReal ha₁).pos).mpr hB_lo)
  have hmax_lo : ofReal ha₁ ≤ maxFunctional κ' := by
    rw [maxFunctional_of_pos hpos_κ']; exact (le_maxVal_iff κ' (ofReal ha₁).pos).mpr hB_lo
  have harg_lo : t₁ ≤ argmaxFunctional κ' := by
    rw [le_argmaxFunctional_iff κ' (lt_of_le_of_lt unitInterval.nonneg' ht₁_gt)]
    have hsplit := measure_univ_prod_eq_add_Iio_Ici (κ' : Measure (I × RPlus)) t₁
      (measurableSet_tailSet ha₁)
    have hleft_lt : (κ' : Measure (I × RPlus)) (Set.Iio t₁ ×ˢ tailSet a₁ ha₁) < 1 / 4 := by
      have hB_lt_top : (κ' : Measure (I × RPlus)) B < ⊤ := hB_hi.trans ENNReal.ofReal_lt_top
      have hL₁_ne : (κ' : Measure (I × RPlus)) L₁ ≠ ⊤ :=
        ((measure_mono (Set.prod_mono (Set.subset_univ _) Set.Subset.rfl : L₁ ⊆ B)).trans_lt
          hB_lt_top).ne
      have hleft_ne : (κ' : Measure (I × RPlus)) (Set.Iio t₁ ×ˢ tailSet a₁ ha₁) ≠ ⊤ :=
        ((measure_mono (Set.prod_mono (Set.subset_univ _) Set.Subset.rfl :
          Set.Iio t₁ ×ˢ tailSet a₁ ha₁ ⊆ B)).trans_lt hB_lt_top).ne
      rw [hsplit] at hB_hi
      have hreal := (ENNReal.toReal_lt_toReal
        (ENNReal.add_ne_top.mpr ⟨hleft_ne, hL₁_ne⟩) ENNReal.ofReal_ne_top).mpr hB_hi
      rw [ENNReal.toReal_add hleft_ne hL₁_ne, ENNReal.toReal_ofReal (by norm_num)] at hreal
      have hL₁_real := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hL₁_ne).mpr hL₁
      rw [ENNReal.toReal_ofReal (by norm_num)] at hL₁_real
      rw [← ENNReal.ofReal_toReal hleft_ne]
      simpa using (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1 / 4)).mpr
        (by linarith : ((κ' : Measure _) (Set.Iio t₁ ×ˢ tailSet a₁ ha₁)).toReal < 1 / 4)
    have hleft_max : (κ' : Measure (I × RPlus))
        (Set.Iio t₁ ×ˢ { y : RPlus | (maxFunctional κ').val ≤ y.val }) < 1 / 4 :=
      (measure_mono (Set.prod_mono Set.Subset.rfl fun _ hy ↦ hmax_lo.trans hy)).trans_lt hleft_lt
    have htot := (le_maxVal_iff κ' (maxFunctional κ').pos).mp (by rw [maxFunctional_of_pos hpos_κ'])
    rw [measure_univ_prod_eq_add_Iio_Ici (κ' : Measure (I × RPlus)) t₁
      (measurableSet_setOf_le_val _)] at htot
    by_contra hlt_quarter; push Not at hlt_quarter
    have hsum_lt := ENNReal.add_lt_add hleft_max hlt_quarter
    have hquarter_add : (1 / 4 : ℝ≥0∞) + 1 / 4 = 1 / 2 := by
      rw [← two_mul, one_div, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top),
        ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul, one_div]
    rw [hquarter_add] at hsum_lt
    exact not_lt_of_ge htot hsum_lt
  have harg_hi : argmaxFunctional κ' ≤ t₂ := by
    by_cases h0 : argmaxFunctional κ' = 0
    · rw [h0]; exact unitInterval.nonneg'
    · by_contra hgt; push Not at hgt
      have hge := (le_argmaxFunctional_iff κ' (pos_iff_ne_zero.mpr h0)).mp le_rfl
      have hmono : (κ' : Measure (I × RPlus))
          (Set.Ici (argmaxFunctional κ') ×ˢ { y : RPlus | (maxFunctional κ').val ≤ y.val }) ≤
          (κ' : Measure (I × RPlus)) L₂ :=
        measure_mono (Set.prod_mono (Set.Ici_subset_Ici.mpr hgt.le) fun _ hy ↦ hmax_lo.trans hy)
      exact not_lt_of_ge (hge.trans hmono) hL₂
  rw [hargκ, Subtype.dist_eq, Real.dist_eq, abs_lt]
  have h1 : (pMax.1 : ℝ) - ε / 2 < (t₁ : ℝ) :=
    (le_max_right _ _).trans_lt (Subtype.coe_lt_coe.mpr ht₁_gt)
  have h2 : (t₂ : ℝ) < (pMax.1 : ℝ) + ε / 2 :=
    (Subtype.coe_lt_coe.mpr ht₂_lt).trans_le (min_le_right _ _)
  have hlo : (t₁ : ℝ) ≤ (argmaxFunctional κ' : ℝ) := harg_lo
  have hhi : (argmaxFunctional κ' : ℝ) ≤ (t₂ : ℝ) := harg_hi
  exact ⟨by linarith, by linarith⟩

/-- Under atomless intensity $\mu \times \gamma$ with $\gamma(\mathbb{R}_+) = \infty$ and
$\gamma(\{+\infty\}) = 0$, a Poisson point process $\zeta$ lies in `IsSimpleDistinctConfig`
almost surely (`main.tex:301-303`). -/
theorem ae_isSimpleDistinctConfig_poissonPointProcessLaw
    (μ : ProbabilityMeasure I) (γ : LocallyFiniteMeasure RPlus)
    (hμ_atomless : NullSingletonClass (μ : Measure I))
    (hγ_atomless : NullSingletonClass (γ : Measure RPlus))
    (hγ_top : (γ : Measure RPlus) {RPlus.top} = 0)
    (hγ_inf : (γ : Measure RPlus) Set.univ = ∞) :
    ∀ᵐ κ ∂(poissonPointProcessLaw μ γ : Measure (LocallyFiniteMeasure (I × RPlus))),
      IsSimpleDistinctConfig κ := by
  let P_poi : Measure (LocallyFiniteMeasure (I × RPlus)) :=
    (poissonPointProcessLaw μ γ : Measure (LocallyFiniteMeasure (I × RPlus)))
  let Λ : Measure (I × RPlus) := (limitIntensityMeasure μ γ : Measure (I × RPlus))
  have hΛ_eq : Λ = (μ : Measure I).prod (γ : Measure RPlus) := coe_limitIntensityMeasure μ γ
  have hprm := isPoissonRandomMeasure_poissonPointProcessLaw μ γ
  have h2 : ∀ᵐ κ : LocallyFiniteMeasure (I × RPlus) ∂P_poi,
      (κ : Measure (I × RPlus)) Set.univ ≠ 0 := by
    have hΛ_univ : Λ Set.univ = ∞ := by
      rw [hΛ_eq, ← Set.univ_prod_univ, Measure.prod_prod, measure_univ, hγ_inf, one_mul]
    filter_upwards [hprm.ae_eq_top MeasurableSet.univ hΛ_univ] with κ hκ
    rw [hκ]; exact ENNReal.top_ne_zero
  have hnull_box : ∀ {W : Set (I × RPlus)}, MeasurableSet W → Λ W = 0 →
      ∀ᵐ κ : LocallyFiniteMeasure (I × RPlus) ∂P_poi, (κ : Measure (I × RPlus)) W = 0 := by
    intro W hW hΛW
    have hvoid := hprm.voidProb_eq hW
    rw [Measure.voidProb_def, hΛW, ENNReal.expNeg_zero, ENNReal.coe_one] at hvoid
    exact ae_iff.mpr ((prob_compl_eq_zero_iff ((Measure.measurable_coe hW).comp
      LocallyFiniteMeasure.measurable_toMeasure (measurableSet_singleton 0))).mpr hvoid)
  have h3 := hnull_box (MeasurableSet.univ.prod (measurableSet_singleton RPlus.top))
    (by rw [hΛ_eq, Measure.prod_prod, hγ_top, mul_zero])
  have h5_0 := hnull_box ((measurableSet_singleton 0).prod MeasurableSet.univ)
    (by rw [hΛ_eq, Measure.prod_prod, hμ_atomless.measure_singleton, zero_mul])
  have h5_1 := hnull_box ((measurableSet_singleton 1).prod MeasurableSet.univ)
    (by rw [hΛ_eq, Measure.prod_prod, hμ_atomless.measure_singleton, zero_mul])
  have h146 : ∀ᵐ κ : LocallyFiniteMeasure (I × RPlus) ∂P_poi,
      (κ : Measure (I × RPlus)).IsIntegerValued ∧
        (∀ p : I × RPlus, (κ : Measure (I × RPlus)) {p} ≤ 1) ∧
        ∀ p₁ p₂ : I × RPlus, (κ : Measure (I × RPlus)) {p₁} ≠ 0 →
          (κ : Measure (I × RPlus)) {p₂} ≠ 0 → p₁ ≠ p₂ → p₁.1 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2 := by
    let g : (I × RPlus) × (I × RPlus) → ℝ≥0∞ :=
      { q : (I × RPlus) × (I × RPlus) | q.1 ≠ q.2 ∧ (q.1.1 = q.2.1 ∨ q.1.2 = q.2.2) }.indicator 1
    have hg_meas : Measurable g := measurable_one.indicator
      (((isClosed_diagonal.measurableSet.preimage
          (measurable_fst.prodMk measurable_snd)).compl).inter
        ((isClosed_diagonal.measurableSet.preimage
          ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).union
        (isClosed_diagonal.measurableSet.preimage
          ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))))
    let D : ℕ → Set (I × RPlus) := fun n ↦
      (Set.univ : Set I) ×ˢ tailSet (1 / ((n : ℝ) + 1)) (by positivity)
    have hD_bdd (n : ℕ) : Bornology.IsBounded (D n) :=
      (IsCompact.prod isCompact_univ (isCompact_tailSet _)).isBounded
    have hD_meas (n : ℕ) : MeasurableSet (D n) := MeasurableSet.univ.prod (measurableSet_tailSet _)
    let sumN : ℕ → PointConfig (I × RPlus) → ℝ≥0∞ := fun n ω ↦
      ∑' x : ↑(ω.pts ∩ D n), ∑' y : ↑(ω.pts ∩ D n), g (x.1, y.1)
    have hsumN_meas (n : ℕ) : Measurable (sumN n) :=
      (ProbabilityTheory.measurable_tsum_window_prod (X := PointConfig (I × RPlus))
        (hDb := hD_bdd n) (hDm := hD_meas n)
        (g := fun p : PointConfig (I × RPlus) × (I × RPlus) ↦
          ∑' y : ↑(p.1.pts ∩ D n), g (p.2, y.1))
        ((ProbabilityTheory.measurable_tsum_window_prod (X := I × RPlus)
          (hDb := hD_bdd n) (hDm := hD_meas n) hg_meas).comp
          (measurable_snd.prodMk measurable_fst))).comp (measurable_id.prodMk measurable_id)
    let F : (Fin 2 → I × RPlus) × PointConfig (I × RPlus) → ℝ≥0∞ := fun q ↦ g (q.1 0, q.1 1)
    have hF_meas : Measurable F := hg_meas.comp
      (((measurable_pi_apply 0).comp measurable_fst).prodMk
        ((measurable_pi_apply 1).comp measurable_fst))
    have hm1 : MeasurableSet { x : Fin 2 → I × RPlus | (x 0).1 = (x 1).1 } :=
      isClosed_diagonal.measurableSet.preimage
        ((measurable_fst.comp (measurable_pi_apply 0)).prodMk
          (measurable_fst.comp (measurable_pi_apply 1)))
    have hm2 : MeasurableSet { x : Fin 2 → I × RPlus | (x 0).2 = (x 1).2 } :=
      isClosed_diagonal.measurableSet.preimage
        ((measurable_snd.comp (measurable_pi_apply 0)).prodMk
          (measurable_snd.comp (measurable_pi_apply 1)))
    have hpi2 : Measure.pi (fun _ : Fin 2 ↦ Λ) =
        (Λ.prod Λ).map (fun p : (I × RPlus) × (I × RPlus) ↦ ![p.1, p.2]) :=
      (measurePreserving_finTwoArrow Λ).symm.map_eq.symm
    have hvec_meas : Measurable (fun p : (I × RPlus) × (I × RPlus) ↦ ![p.1, p.2]) :=
      measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> fun_prop
    have h0_1 : (Measure.pi (fun _ : Fin 2 ↦ Λ)) { x | (x 0).1 = (x 1).1 } = 0 := by
      rw [hpi2, Measure.map_apply hvec_meas hm1, Measure.prod_apply (hm1.preimage hvec_meas)]
      refine (lintegral_eq_zero_iff'
        (measurable_measure_prodMk_left (hm1.preimage hvec_meas)).aemeasurable).mpr
        (ae_of_all _ fun a ↦ ?_)
      have hsec : Prod.mk a ⁻¹' ((fun p : (I × RPlus) × (I × RPlus) ↦ ![p.1, p.2]) ⁻¹'
          { x : Fin 2 → I × RPlus | (x 0).1 = (x 1).1 }) =
          {a.1} ×ˢ (Set.univ : Set RPlus) := by
        ext b; simp [eq_comm]
      dsimp only; rw [hsec, hΛ_eq, Measure.prod_prod, hμ_atomless.measure_singleton, zero_mul]; rfl
    have h0_2 : (Measure.pi (fun _ : Fin 2 ↦ Λ)) { x | (x 0).2 = (x 1).2 } = 0 := by
      rw [hpi2, Measure.map_apply hvec_meas hm2, Measure.prod_apply (hm2.preimage hvec_meas)]
      refine (lintegral_eq_zero_iff'
        (measurable_measure_prodMk_left (hm2.preimage hvec_meas)).aemeasurable).mpr
        (ae_of_all _ fun a ↦ ?_)
      have hsec : Prod.mk a ⁻¹' ((fun p : (I × RPlus) × (I × RPlus) ↦ ![p.1, p.2]) ⁻¹'
          { x : Fin 2 → I × RPlus | (x 0).2 = (x 1).2 }) =
          (Set.univ : Set I) ×ˢ {a.2} := by
        ext b; simp [eq_comm]
      dsimp only; rw [hsec, hΛ_eq, Measure.prod_prod, hγ_atomless.measure_singleton, mul_zero]; rfl
    have hg_zero :
        ∫⁻ x : Fin 2 → I × RPlus, g (x 0, x 1) ∂Measure.pi (fun _ : Fin 2 ↦ Λ) = 0 := by
      have hle : ∫⁻ x : Fin 2 → I × RPlus, g (x 0, x 1) ∂Measure.pi (fun _ : Fin 2 ↦ Λ) ≤
          (Measure.pi (fun _ : Fin 2 ↦ Λ)) { x | (x 0).1 = (x 1).1 } +
          (Measure.pi (fun _ : Fin 2 ↦ Λ)) { x | (x 0).2 = (x 1).2 } := by
        calc ∫⁻ x : Fin 2 → I × RPlus, g (x 0, x 1) ∂Measure.pi (fun _ : Fin 2 ↦ Λ)
            ≤ ∫⁻ x : Fin 2 → I × RPlus, ({ x | (x 0).1 = (x 1).1 }.indicator 1 x +
                { x | (x 0).2 = (x 1).2 }.indicator 1 x) ∂Measure.pi (fun _ : Fin 2 ↦ Λ) := by
              refine lintegral_mono fun x ↦ ?_
              by_cases hx : x 0 ≠ x 1 ∧ ((x 0).1 = (x 1).1 ∨ (x 0).2 = (x 1).2)
              · rcases hx.2 with h1 | h2
                · simp [g, hx, h1]
                · simp [g, hx, h2]
              · simp [g, hx]
          _ = (Measure.pi (fun _ : Fin 2 ↦ Λ)) { x | (x 0).1 = (x 1).1 } +
                (Measure.pi (fun _ : Fin 2 ↦ Λ)) { x | (x 0).2 = (x 1).2 } := by
              rw [lintegral_add_left (measurable_one.indicator hm1),
                lintegral_indicator hm1, lintegral_indicator hm2]; simp
      rw [h0_1, h0_2, add_zero] at hle; exact nonpos_iff_eq_zero.mp hle
    have hΛ_null : NullSingletonClass Λ := ⟨fun p ↦ by
      rw [hΛ_eq, ← Set.singleton_prod_singleton, Measure.prod_prod,
        hμ_atomless.measure_singleton, zero_mul]⟩
    have hmecke := ProbabilityTheory.lintegral_tsum_distinctTuples_poissonConfigMeasure
      (z := (1 : ℝ≥0)) (ν := Λ) 2 hF_meas
    simp only [F, ENNReal.coe_one, one_pow, one_mul, lintegral_const, measure_univ, mul_one,
      hg_zero] at hmecke
    have hae_sumN : ∀ n : ℕ, ∀ᵐ ω ∂ProbabilityTheory.poissonConfigMeasure (1 : ℝ≥0) Λ,
        sumN n ω = 0 := by
      intro n
      refine (lintegral_eq_zero_iff (hsumN_meas n)).mp (nonpos_iff_eq_zero.mp ?_)
      rw [← hmecke]; refine lintegral_mono fun ω ↦ ?_
      have hprod_tsum : sumN n ω =
          ∑' q : ↑(ω.pts ∩ D n) × ↑(ω.pts ∩ D n), g (q.1.1, q.2.1) :=
        (tsum_prod (f := fun (x : ↑(ω.pts ∩ D n)) (y : ↑(ω.pts ∩ D n)) ↦ g (x.1, y.1))).symm
      rw [hprod_tsum]
      let S_off := { q : ↑(ω.pts ∩ D n) × ↑(ω.pts ∩ D n) | q.1.1 ≠ q.2.1 }
      have hsupp : Function.support
          (fun q : ↑(ω.pts ∩ D n) × ↑(ω.pts ∩ D n) ↦ g (q.1.1, q.2.1)) ⊆ S_off := by
        intro q hq
        simp only [Function.mem_support, ne_eq, g, Set.indicator_apply_eq_zero,
          Set.mem_ofPred_eq, not_forall] at hq
        exact hq.1.1
      rw [← tsum_subtype_eq_of_support_subset hsupp]
      let emb : S_off → ProbabilityTheory.distinctTuples 2 ω.pts := fun q ↦
        ⟨![q.1.1.1, q.1.2.1], by
          rw [ProbabilityTheory.mem_distinctTuples_iff]
          have hq_ne : q.1.1.1 ≠ q.1.2.1 := q.2
          refine ⟨fun i j ↦ ?_, fun _ hmem ↦ ?_⟩
          · fin_cases i <;> fin_cases j
            · exact fun _ ↦ rfl
            · intro h; exact absurd h hq_ne
            · intro h; exact absurd h.symm hq_ne
            · exact fun _ ↦ rfl
          · rcases hmem with ⟨i, rfl⟩; fin_cases i <;> simp [q.1.1.2.1, q.1.2.2.1]⟩
      have hemb_inj : Function.Injective emb := fun q₁ q₂ heq ↦ by
        have hvec := Subtype.ext_iff.mp heq
        exact Subtype.ext (Prod.ext (Subtype.ext (congrFun hvec 0)) (Subtype.ext (congrFun hvec 1)))
      rw [tsum_eq_iSup_sum]; refine iSup_le fun s ↦ ?_
      calc ∑ q ∈ s, g (q.1.1.1, q.1.2.1)
          = ∑ q ∈ s, F ((emb q).1, ω.eraseSet (Set.range (emb q).1)) :=
              Finset.sum_congr rfl fun q _ ↦ by simp [F, emb]
        _ = ∑ x ∈ s.image emb, F (x.1, ω.eraseSet (Set.range x.1)) :=
              (Finset.sum_image (f := fun x : ProbabilityTheory.distinctTuples 2 ω.pts ↦
                F (x.1, ω.eraseSet (Set.range x.1))) (fun _ _ _ _ h ↦ hemb_inj h)).symm
        _ ≤ ∑' x : ProbabilityTheory.distinctTuples 2 ω.pts,
              F (x.1, ω.eraseSet (Set.range x.1)) := sum_le_tsum _
    have hmap_cfg : P_poi = (ProbabilityTheory.poissonConfigMeasure (1 : ℝ≥0) Λ).map
        (toLocallyFiniteMeasureMeasurable ∘ ProbabilityTheory.PointConfig.toMeasure) := by
      have h1 : P_poi = Λ.poissonLaw.map toLocallyFiniteMeasureMeasurable :=
        toMeasure_poissonPointProcessLaw μ γ
      have h2 : ((1 : ℝ≥0) • Λ).poissonLaw = Λ.poissonLaw := by simp only [one_smul]
      rw [h1, ← h2, ← ProbabilityTheory.map_toMeasure_poissonConfigMeasure (1 : ℝ≥0) Λ,
        Measure.map_map measurable_toLocallyFiniteMeasureMeasurable
          ProbabilityTheory.PointConfig.measurable_toMeasure]
    have hmeas_ok : MeasurableSet
        { κ : LocallyFiniteMeasure (I × RPlus) |
          (κ : Measure (I × RPlus)).IsIntegerValued ∧
            (∀ p : I × RPlus, (κ : Measure (I × RPlus)) {p} ≤ 1) ∧
            ∀ n : ℕ, sumN n (configOfMeasure κ) = 0 } := by
      have hmeas_int : MeasurableSet { κ : LocallyFiniteMeasure (I × RPlus) |
          (κ : Measure (I × RPlus)).IsIntegerValued ∧
            ∀ p : I × RPlus, (κ : Measure (I × RPlus)) {p} ≤ 1 } := by
        have heq : { κ : LocallyFiniteMeasure (I × RPlus) |
            (κ : Measure (I × RPlus)).IsIntegerValued ∧
              ∀ p : I × RPlus, (κ : Measure (I × RPlus)) {p} ≤ 1 } =
            (LocallyFiniteMeasure.toMeasure : LocallyFiniteMeasure (I × RPlus) →
              Measure (I × RPlus)) ⁻¹' { ξ : Measure (I × RPlus) |
                IsLocallyFiniteMeasure ξ ∧ ξ.IsIntegerValued ∧ ∀ p : I × RPlus, ξ {p} ≤ 1 } := by
          ext κ; simp [LocallyFiniteMeasure.instIsLocallyFiniteMeasure]
        rw [heq]; exact LocallyFiniteMeasure.measurable_toMeasure
          ProbabilityTheory.measurableSet_isSimpleLocallyFiniteIntegerValued
      have hmeas_sumN_cfg : MeasurableSet
          { κ : LocallyFiniteMeasure (I × RPlus) | ∀ n : ℕ, sumN n (configOfMeasure κ) = 0 } := by
        have heq : { κ : LocallyFiniteMeasure (I × RPlus) |
            ∀ n : ℕ, sumN n (configOfMeasure κ) = 0 } =
            ⋂ n : ℕ, { κ : LocallyFiniteMeasure (I × RPlus) | sumN n (configOfMeasure κ) = 0 } := by
          ext κ; simp
        rw [heq]; exact MeasurableSet.iInter fun n ↦
          ((hsumN_meas n).comp (ProbabilityTheory.PointConfig.measurable_ofMeasure.comp
            LocallyFiniteMeasure.measurable_toMeasure)) (measurableSet_singleton 0)
      have heq_all : { κ : LocallyFiniteMeasure (I × RPlus) |
          (κ : Measure (I × RPlus)).IsIntegerValued ∧
            (∀ p : I × RPlus, (κ : Measure (I × RPlus)) {p} ≤ 1) ∧
            ∀ n : ℕ, sumN n (configOfMeasure κ) = 0 } =
          { κ : LocallyFiniteMeasure (I × RPlus) |
            (κ : Measure (I × RPlus)).IsIntegerValued ∧
              ∀ p : I × RPlus, (κ : Measure (I × RPlus)) {p} ≤ 1 } ∩
          { κ : LocallyFiniteMeasure (I × RPlus) | ∀ n : ℕ, sumN n (configOfMeasure κ) = 0 } := by
        ext κ; simp [and_assoc]
      rw [heq_all]; exact hmeas_int.inter hmeas_sumN_cfg
    have hae_cfg : ∀ᵐ κ : LocallyFiniteMeasure (I × RPlus) ∂P_poi,
        (κ : Measure (I × RPlus)).IsIntegerValued ∧
          (∀ p : I × RPlus, (κ : Measure (I × RPlus)) {p} ≤ 1) ∧
          ∀ n : ℕ, sumN n (configOfMeasure κ) = 0 := by
      rw [hmap_cfg, ae_map_iff (measurable_toLocallyFiniteMeasureMeasurable.comp
        ProbabilityTheory.PointConfig.measurable_toMeasure).aemeasurable hmeas_ok]
      filter_upwards [ae_all_iff.mpr hae_sumN] with ω hω
      dsimp only [Function.comp_apply]
      have hto := toMeasure_toLocallyFiniteMeasureMeasurable_of_isLocallyFinite
        ω.isLocallyFiniteMeasure_toMeasure
      have hcfg : configOfMeasure (toLocallyFiniteMeasureMeasurable ω.toMeasure) = ω := by
        change ProbabilityTheory.PointConfig.ofMeasure
          (toLocallyFiniteMeasureMeasurable ω.toMeasure : Measure (I × RPlus)) = ω
        rw [hto, ProbabilityTheory.PointConfig.ofMeasure_toMeasure]
      exact ⟨by rw [hto]; exact ω.isIntegerValued_toMeasure,
        fun p ↦ by rw [hto]; exact ω.toMeasure_singleton_le_one p,
        fun n ↦ by rw [hcfg]; exact hω n⟩
    filter_upwards [hae_cfg] with κ ⟨hint, hsimp, hallN⟩
    refine ⟨hint, hsimp, fun p₁ p₂ hp₁ hp₂ hne ↦ ?_⟩
    have hκ_simple := ProbabilityTheory.PointConfig.toMeasure_ofMeasure hint hsimp
    have hmem_pts : ∀ p : I × RPlus, (κ : Measure (I × RPlus)) {p} ≠ 0 →
        p ∈ (configOfMeasure κ).pts := by
      intro p hp; by_contra hnot
      dsimp only [configOfMeasure] at hnot
      exact hp (by rw [← hκ_simple, ProbabilityTheory.PointConfig.toMeasure_singleton_apply,
        Set.indicator_of_notMem hnot])
    have hex_D : ∀ p : I × RPlus, ∃ n : ℕ, p ∈ D n := by
      intro p; by_cases htop : p.2.val = ⊤
      · exact ⟨0, trivial, by rw [mem_tailSet, htop]; exact le_top⟩
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos p.2.pos.ne' htop)
        refine ⟨n, trivial, ?_⟩
        rw [mem_tailSet, ← ENNReal.ofReal_toReal htop]; exact ENNReal.ofReal_le_ofReal hn.le
    obtain ⟨n₁, hn₁⟩ := hex_D p₁
    obtain ⟨n₂, hn₂⟩ := hex_D p₂
    let n := max n₁ n₂
    have hD_mono : ∀ {a b : ℕ}, a ≤ b → D a ⊆ D b := fun hab p hp ↦
      ⟨trivial, (ENNReal.ofReal_le_ofReal
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hab))).trans
        hp.2⟩
    have hp₁_Dn : p₁ ∈ (configOfMeasure κ).pts ∩ D n :=
      ⟨hmem_pts p₁ hp₁, hD_mono (le_max_left _ _) hn₁⟩
    have hp₂_Dn : p₂ ∈ (configOfMeasure κ).pts ∩ D n :=
      ⟨hmem_pts p₂ hp₂, hD_mono (le_max_right _ _) hn₂⟩
    have hg0 : g (p₁, p₂) = 0 := by
      have h1 : g (p₁, p₂) ≤ ∑' y : ↑((configOfMeasure κ).pts ∩ D n), g (p₁, y.1) :=
        le_tsum (fun y : ↑((configOfMeasure κ).pts ∩ D n) ↦ g (p₁, y.1)) ⟨p₂, hp₂_Dn⟩
      have h2 :
          ∑' y : ↑((configOfMeasure κ).pts ∩ D n), g (p₁, y.1) ≤ sumN n (configOfMeasure κ) :=
        le_tsum (fun x : ↑((configOfMeasure κ).pts ∩ D n) ↦
          ∑' y : ↑((configOfMeasure κ).pts ∩ D n), g (x.1, y.1)) ⟨p₁, hp₁_Dn⟩
      rw [hallN n, nonpos_iff_eq_zero] at h2; exact nonpos_iff_eq_zero.mp (h1.trans h2.le)
    by_contra hbad; rw [not_and_or, not_ne_iff, not_ne_iff] at hbad
    have h1 : g (p₁, p₂) = 1 := by simp [g, hne, hbad]
    rw [h1] at hg0; exact one_ne_zero hg0
  filter_upwards [h146, h2, h3, h5_0, h5_1] with κ ⟨hint, hsimp, hdist⟩ hne_univ htop h0 h1
  refine ⟨hint, hne_univ, htop, hsimp, fun p hp ↦ ⟨fun hp0 ↦ hp ?_, fun hp1 ↦ hp ?_⟩, hdist⟩
  · exact measure_mono_null (singleton_subset_iff.mpr (Set.mk_mem_prod hp0 (Set.mem_univ _))) h0
  · exact measure_mono_null (singleton_subset_iff.mpr (Set.mk_mem_prod hp1 (Set.mem_univ _))) h1

end Continuity

end Papers.arxiv_2503_02473
