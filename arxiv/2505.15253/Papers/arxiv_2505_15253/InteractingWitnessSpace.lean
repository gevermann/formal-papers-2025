module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théo Leblanc, "Exponential moments for
   Hawkes processes under minimal assumptions", arXiv:2505.15253 (v1),
   https://arxiv.org/abs/2505.15253v1, DOI: https://doi.org/10.1214/24-ECP625. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.PointProcess.EuclideanPointConfig
public import PaperLib.Probability.PointProcess.PoissonConfigMeasure
public import Papers.arxiv_2505_15253.GelfandMatrix
public import Papers.arxiv_2505_15253.PredictableIntensity
public import TauCeti.MeasureTheory.Measure.NNReal

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Topology.MetricSpace.Basic
import TauCeti.MeasureTheory.Measure.IntegerValued.Atomic
import TauCeti.Probability.PointProcess.Poisson.IntegerValued

/-!
# Interacting Bivariate Hawkes Witness Space and Mecke Thinning (`arXiv:2505.15253v1`)

Parameter verification and Mecke-thinning construction of a strictly interacting feed-forward
bivariate linear Hawkes process (`M = Fin 2`, unit base rates `μ ≡ 1`, interaction kernel
`h 1 0 = 2 · 1_{[0,1)}` and `0` elsewhere, giving `‖H‖_∞ = 2 > 1` while `perronRoot H = 0 < 1`
and `H ∈ Ge(1/2, 4)`) as an intended-domain non-vacuity witness for Théo Leblanc, *Exponential
moments for Hawkes processes under minimal assumptions*
(`moment_exp_ECP_post_print.tex`).

## Main declarations

* `witnessMu`, `witnessKernel`, `witnessKernel_ne_zero`, `hawkesMatrix_witnessKernel`,
  `linftyOpNorm_hawkesMatrix_witnessKernel`, `one_lt_linftyOpNorm_hawkesMatrix_witnessKernel`,
  `perronRoot_hawkesMatrix_witnessKernel`, `satisfiesAssumptionOne_witnessKernel`,
  `hawkesMatrixInGe_witnessKernel`, `hawkesC_witnessKernel`, `hawkesXi_witnessKernel`.
* `WitnessSpace`, `witnessRef₂`, `witnessProb`, `thinIntensity`, `thinRegion`, `goodBoxes`,
  `goodSimple`, `thinMeasure`, `witnessProcess`, `witnessFiltration`,
  `isAdaptedPointProcess_witnessProcess`, `ae_goodSimple_poissonLaw`.
-/

@[expose] public section

noncomputable section

open Bornology Filter Function MeasureTheory Set TopologicalSpace
open TauCeti.Probability ProbabilityTheory
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2505_15253

/-! ### 1. Feed-forward `Fin 2` parameters with `h ≠ 0`, `‖H‖_∞ = 2 > 1`, `perronRoot H = 0` -/

section WitnessParameters

/-- Unit base rates `μ ≡ 1` on `Fin 2`. -/
def witnessMu : Fin 2 → ℝ≥0 := fun _ ↦ 1

@[simp, grind =]
theorem witnessMu_apply (m : Fin 2) : witnessMu m = 1 := rfl

/-- Feed-forward step interaction kernel on `Fin 2`: mark `0` excites mark `1` with rate `2` over
delay `[0, 1)`, and all other interaction entries vanish. -/
def witnessKernel (m m' : Fin 2) : ℝ≥0 → ℝ≥0 :=
  if m = 1 ∧ m' = 0 then (Set.Ico (0 : ℝ≥0) 1).indicator 2 else 0

theorem witnessKernel_def (m m' : Fin 2) :
    witnessKernel m m' =
      if m = 1 ∧ m' = 0 then (Set.Ico (0 : ℝ≥0) 1).indicator 2 else 0 := rfl

@[simp, grind =]
theorem witnessKernel_one_zero :
    witnessKernel 1 0 = (Set.Ico (0 : ℝ≥0) 1).indicator 2 := rfl

@[simp, grind =]
theorem witnessKernel_zero_zero : witnessKernel 0 0 = 0 := rfl

@[simp, grind =]
theorem witnessKernel_zero_one : witnessKernel 0 1 = 0 := rfl

@[simp, grind =]
theorem witnessKernel_one_one : witnessKernel 1 1 = 0 := rfl

/-- The witness interaction kernel is strictly nonzero (`h ≠ 0`). -/
theorem witnessKernel_ne_zero : witnessKernel ≠ 0 := by
  intro hzero
  have h0 := congrFun (congrFun (congrFun hzero 1) 0) 0
  simp [witnessKernel_one_zero] at h0

/-- Every entry `witnessKernel m m'` is Borel measurable on `ℝ≥0`. -/
theorem measurable_witnessKernel (m m' : Fin 2) : Measurable (witnessKernel m m') := by
  rcases Fin.exists_fin_two.mp ⟨m, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨m', rfl⟩ with rfl | rfl
  · exact measurable_const
  · exact measurable_const
  · exact measurable_const.indicator measurableSet_Ico
  · exact measurable_const

private theorem hawkesL1NormENN_witnessKernel (m' m : Fin 2) :
    hawkesL1NormENN witnessKernel m' m =
      (![![(0 : ℝ≥0), 2], ![0, 0]] m' m : ℝ≥0∞) := by
  rw [hawkesL1NormENN_def]
  rcases Fin.exists_fin_two.mp ⟨m, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨m', rfl⟩ with rfl | rfl
  · simp [witnessKernel_zero_zero]
  · simp [witnessKernel_zero_one]
  · have hcomp : (fun s : ℝ≥0 ↦ (witnessKernel 1 0 s : ℝ≥0∞)) =
        (Set.Ico (0 : ℝ≥0) 1).indicator (fun _ ↦ (2 : ℝ≥0∞)) := by
      ext s
      rw [witnessKernel_one_zero]
      by_cases hs : s ∈ Set.Ico (0 : ℝ≥0) 1 <;> simp [hs]
    rw [hcomp, lintegral_indicator_const measurableSet_Ico, TauCeti.nnvolume_Ico]
    simp
  · simp [witnessKernel_one_one]

/-- The `L¹` interaction matrix of `witnessKernel` equals `![![0, 2], ![0, 0]]`. -/
@[simp, grind =]
theorem hawkesMatrix_witnessKernel :
    hawkesMatrix witnessKernel = Matrix.of ![![(0 : ℝ), 2], ![0, 0]] := by
  ext m' m
  rw [hawkesMatrix_apply, hawkesL1NormENN_witnessKernel]
  rcases Fin.exists_fin_two.mp ⟨m', rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨m, rfl⟩ with rfl | rfl <;> norm_num

/-- The `ℓ^∞` operator norm of `hawkesMatrix witnessKernel` equals `2` (strictly above `1`). -/
theorem linftyOpNorm_hawkesMatrix_witnessKernel :
    Matrix.linftyOpNorm (hawkesMatrix witnessKernel) = 2 := by
  rw [hawkesMatrix_witnessKernel, linftyOpNorm_eq_of_nonneg]
  · have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by
      ext i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp
    simp [huniv]
  · intro i j
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;> norm_num

/-- `1 < Matrix.linftyOpNorm (hawkesMatrix witnessKernel)`. -/
theorem one_lt_linftyOpNorm_hawkesMatrix_witnessKernel :
    1 < Matrix.linftyOpNorm (hawkesMatrix witnessKernel) := by
  rw [linftyOpNorm_hawkesMatrix_witnessKernel]; norm_num

private theorem pow_hawkesMatrix_witnessKernel_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    (hawkesMatrix witnessKernel) ^ n = 0 := by
  have hsq : (hawkesMatrix witnessKernel) ^ 2 = 0 := by
    rw [hawkesMatrix_witnessKernel, sq]
    ext i j
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [pow_add, hsq, mul_zero]

/-- The Perron root of `hawkesMatrix witnessKernel` vanishes (`0 < 1`). -/
theorem perronRoot_hawkesMatrix_witnessKernel :
    Matrix.perronRoot (hawkesMatrix witnessKernel) = 0 := by
  refine le_antisymm ?_ (Matrix.perronRoot_nonneg _)
  refine le_of_forall_gt_imp_ge_of_dense fun θ hθ ↦ ?_
  have hrow : ∀ i : Fin 2, ∑ j : Fin 2, ((hawkesMatrix witnessKernel) ^ 2) i j < θ ^ 2 := by
    intro i
    rw [pow_hawkesMatrix_witnessKernel_eq_zero le_rfl]
    simp [sq_pos_of_pos hθ]
  have hnonneg : ∀ i j : Fin 2, 0 ≤ hawkesMatrix witnessKernel i j :=
    fun i j ↦ hawkesMatrix_nonneg witnessKernel i j
  have hlt := Matrix.perronRoot_lt_of_pow_rowSum_lt hnonneg (by positivity) hrow
  exact le_of_lt ((pow_lt_pow_iff_left₀ (Matrix.perronRoot_nonneg _) hθ.le (by norm_num)).mp hlt)

/-- `witnessKernel` satisfies Assumption 1 (`SatisfiesAssumptionOne witnessKernel`). -/
theorem satisfiesAssumptionOne_witnessKernel :
    SatisfiesAssumptionOne witnessKernel := by
  rw [satisfiesAssumptionOne_iff, perronRoot_hawkesMatrix_witnessKernel]
  refine ⟨fun m' m ↦ ?_, zero_lt_one⟩
  rw [hawkesL1NormENN_witnessKernel]
  exact ENNReal.coe_lt_top

/-- Quantitative Gelfand membership `HawkesMatrixInGe witnessKernel (1 / 2) 4` (`K = 4 > 1`). -/
theorem hawkesMatrixInGe_witnessKernel :
    HawkesMatrixInGe witnessKernel (1 / 2) 4 := by
  refine ⟨fun m' m ↦ ?_, ?_⟩
  · rw [hawkesL1NormENN_witnessKernel]; exact ENNReal.coe_lt_top
  · rw [inGelfandClass_iff]
    refine ⟨by norm_num, by norm_num, fun n hn ↦ ?_⟩
    rcases eq_or_lt_of_le hn with rfl | hn2
    · rw [pow_one, linftyOpNorm_hawkesMatrix_witnessKernel]; norm_num
    · rw [pow_hawkesMatrix_witnessKernel_eq_zero hn2, linftyOpNorm_zero]
      positivity

/-- Closed-form constant `hawkesC (1 / 2) 4 = 17`. -/
theorem hawkesC_witnessKernel : hawkesC (1 / 2) 4 = 17 := by
  rw [hawkesC_def]; norm_num

/-- Closed-form threshold `hawkesXi (1 / 2) 4 = log (3 / 2) / 17`. -/
theorem hawkesXi_witnessKernel : hawkesXi (1 / 2) 4 = Real.log (3 / 2) / 17 := by
  rw [hawkesXi_def, hawkesC_witnessKernel]; norm_num

end WitnessParameters

/-! ### 2. Mecke-thinning construction of the stationary interacting Hawkes process -/

section WitnessConstruction

/-- Sigma-finiteness of `TauCeti.nnvolume` via compact closed intervals `[0, n]`. -/
theorem sigmaFinite_nnvolume : SigmaFinite TauCeti.nnvolume := by
  refine ⟨⟨{
    set := fun n ↦ Set.Iic (n : ℝ≥0)
    set_mem := fun _ ↦ Set.mem_univ _
    finite := fun n ↦ by rw [TauCeti.nnvolume_Iic]; exact ENNReal.coe_lt_top
    spanning := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]
      exact exists_nat_ge x
  }⟩⟩

/-- Extended initial-segment `TauCeti.nnvolume` formula `{z : ℝ≥0 | (z : ℝ≥0∞) < c}`. -/
theorem nnvolume_setOf_coe_lt (c : ℝ≥0∞) :
    TauCeti.nnvolume {z : ℝ≥0 | (z : ℝ≥0∞) < c} = c := by
  induction c using ENNReal.recTopCoe with
  | top =>
    have heq : {z : ℝ≥0 | (z : ℝ≥0∞) < ⊤} = {z : ℝ≥0 | (z : ℝ≥0∞) ≤ ⊤} := by
      ext z; simp
    rw [heq, TauCeti.nnvolume_setOf_coe_le ⊤]
  | coe r =>
    have heq : {z : ℝ≥0 | (z : ℝ≥0∞) < (r : ℝ≥0∞)} = Set.Ico (0 : ℝ≥0) r := by
      ext z; simp [Set.mem_Ico]
    rw [heq, TauCeti.nnvolume_Ico, tsub_zero]

/-- Underlying probability sample space `PointConfig ℝ × Measure (ℝ × ℝ≥0)` carrying the type-0
Poisson immigrant configuration and the marked 2D Poisson point measure used for Mecke thinning. -/
abbrev WitnessSpace : Type := PointConfig ℝ × Measure (ℝ × ℝ≥0)

/-- Reference intensity measure `volume × nnvolume` on `ℝ × ℝ≥0`. -/
def witnessRef₂ : Measure (ℝ × ℝ≥0) :=
  (volume : Measure ℝ).prod TauCeti.nnvolume

theorem witnessRef₂_def :
    witnessRef₂ = (volume : Measure ℝ).prod TauCeti.nnvolume := rfl

instance instSigmaFiniteWitnessRef₂ : SigmaFinite witnessRef₂ :=
  let _ : SigmaFinite TauCeti.nnvolume := sigmaFinite_nnvolume
  Measure.prod.instSigmaFinite

/-- Product Poisson law `(poissonConfigMeasure 1 volume).prod witnessRef₂.poissonLaw` on
`WitnessSpace`. -/
def witnessProb : Measure WitnessSpace :=
  (poissonConfigMeasure 1 (volume : Measure ℝ)).prod witnessRef₂.poissonLaw

theorem witnessProb_def :
    witnessProb = (poissonConfigMeasure 1 (volume : Measure ℝ)).prod witnessRef₂.poissonLaw := rfl

instance instIsProbabilityMeasureWitnessProb : IsProbabilityMeasure witnessProb := by
  rw [witnessProb_def]; infer_instance

/-- Type-1 predictable stochastic intensity `1 + 2 * ω₁((u - 1, u))` induced by type-0
configuration `ω₁`. -/
def thinIntensity (ω₁ : PointConfig ℝ) (u : ℝ) : ℝ≥0∞ :=
  hawkesIntensityENN witnessMu witnessKernel (fun η (_ : Fin 2) ↦ η) 1 u ω₁

theorem thinIntensity_def (ω₁ : PointConfig ℝ) (u : ℝ) :
    thinIntensity ω₁ u =
      hawkesIntensityENN witnessMu witnessKernel (fun η (_ : Fin 2) ↦ η) 1 u ω₁ := rfl

/-- Closed-form evaluation `thinIntensity ω₁ u = 1 + 2 * ω₁.toMeasure (Set.Ioo (u - 1) u)`. -/
theorem thinIntensity_eq (ω₁ : PointConfig ℝ) (u : ℝ) :
    thinIntensity ω₁ u = 1 + 2 * ω₁.toMeasure (Set.Ioo (u - 1) u) := by
  rw [thinIntensity_def, hawkesIntensityENN_def, witnessMu_apply, ENNReal.coe_one,
    Fin.sum_univ_two, witnessKernel_one_one]
  simp only [Pi.zero_apply, ENNReal.coe_zero, lintegral_zero, add_zero]
  congr 1
  have hcongr : ∀ s ∈ Set.Iio u,
      (witnessKernel 1 0 (Real.toNNReal (u - s)) : ℝ≥0∞) =
        (Set.Ioo (u - 1) u).indicator (fun _ ↦ (2 : ℝ≥0∞)) s := by
    intro s (hs : s < u)
    have hpos : (0 : ℝ≥0) ≤ Real.toNNReal (u - s) := zero_le
    have hlt : Real.toNNReal (u - s) < 1 ↔ u - 1 < s := by
      rw [Real.toNNReal_lt_iff_lt_coe (sub_pos.mpr hs).le]
      simp only [NNReal.coe_one]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [witnessKernel_one_zero]
    by_cases hmem : s ∈ Set.Ioo (u - 1) u
    · have hm' : Real.toNNReal (u - s) ∈ Set.Ico (0 : ℝ≥0) 1 := ⟨hpos, hlt.mpr hmem.1⟩
      rw [Set.indicator_of_mem hm', Set.indicator_of_mem hmem]
      simp
    · have hm' : Real.toNNReal (u - s) ∉ Set.Ico (0 : ℝ≥0) 1 :=
        fun h ↦ hmem ⟨hlt.mp h.2, hs⟩
      rw [Set.indicator_of_notMem hm', Set.indicator_of_notMem hmem]
      simp
  rw [setLIntegral_congr_fun measurableSet_Iio hcongr, lintegral_indicator_const measurableSet_Ioo,
    Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr Set.Ioo_subset_Iio_self]

/-- Joint Borel measurability of `(ω₁, u) ↦ thinIntensity ω₁ u`. -/
theorem measurable_thinIntensity :
    Measurable fun q : PointConfig ℝ × ℝ ↦ thinIntensity q.1 q.2 := by
  let ℱtriv : Filtration ℝ (inferInstance : MeasurableSpace (PointConfig ℝ)) :=
    { seq := fun _ ↦ inferInstance
      mono' := fun _ _ _ ↦ le_rfl
      le' := fun _ ↦ le_rfl }
  have hadap : IsAdaptedPointProcess ℱtriv (fun (η : PointConfig ℝ) (_ : Fin 2) ↦ η) := by
    rw [isAdaptedPointProcess_iff]
    intro t _ B hb hm _
    exact measurable_ncard_inter_of_isBounded hb hm
  have hm := (measurable_hawkesIntensityENN (μ := witnessMu) hadap
    measurable_witnessKernel 1).mono (fullPredictableSigma_le_prod ℱtriv) le_rfl
  exact hm.comp measurable_swap

/-- Uniform upper bound of `thinIntensity ω₁ u` on `u ∈ [a, b]`. -/
theorem thinIntensity_le_of_mem_Icc {a b u : ℝ} (hu : u ∈ Set.Icc a b)
    (ω₁ : PointConfig ℝ) :
    thinIntensity ω₁ u ≤ 1 + 2 * ω₁.toMeasure (Set.Ico (a - 1) b) := by
  rw [thinIntensity_eq]
  gcongr
  intro s hs
  exact ⟨by linarith [hs.1, hu.1], hs.2.trans_le hu.2⟩

/-- Subgraph thinning region `{(u, z) | z < thinIntensity ω₁ u}` in `ℝ × ℝ≥0`. -/
def thinRegion (ω₁ : PointConfig ℝ) : Set (ℝ × ℝ≥0) :=
  {p : ℝ × ℝ≥0 | (p.2 : ℝ≥0∞) < thinIntensity ω₁ p.1}

theorem thinRegion_def (ω₁ : PointConfig ℝ) :
    thinRegion ω₁ = {p : ℝ × ℝ≥0 | (p.2 : ℝ≥0∞) < thinIntensity ω₁ p.1} := rfl

/-- Joint subgraph thinning region in `PointConfig ℝ × (ℝ × ℝ≥0)`. -/
def thinRegionSet : Set (PointConfig ℝ × (ℝ × ℝ≥0)) :=
  {q : PointConfig ℝ × (ℝ × ℝ≥0) | (q.2.2 : ℝ≥0∞) < thinIntensity q.1 q.2.1}

theorem thinRegionSet_def :
    thinRegionSet = {q : PointConfig ℝ × (ℝ × ℝ≥0) | (q.2.2 : ℝ≥0∞) < thinIntensity q.1 q.2.1} :=
  rfl

/-- Joint measurability of `thinRegionSet`. -/
theorem measurableSet_thinRegionSet : MeasurableSet thinRegionSet :=
  measurableSet_lt (measurable_coe_nnreal_ennreal.comp (measurable_snd.comp measurable_snd))
    (measurable_thinIntensity.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))

/-- Measurability of the thinning region `thinRegion ω₁` for any fixed `ω₁`. -/
theorem measurableSet_thinRegion (ω₁ : PointConfig ℝ) : MeasurableSet (thinRegion ω₁) :=
  measurable_prodMk_left measurableSet_thinRegionSet

private def boxSet (n : ℕ) : Set (ℝ × ℝ≥0) :=
  Set.Icc (-(n : ℝ)) n ×ˢ Set.Iic (n : ℝ≥0)

private lemma measurableSet_boxSet (n : ℕ) : MeasurableSet (boxSet n) :=
  measurableSet_Icc.prod measurableSet_Iic

/-- Event of `Measure (ℝ × ℝ≥0)` with finite measure on all bounded boxes `[-k, k] × [0, n]`. -/
def goodBoxes : Set (Measure (ℝ × ℝ≥0)) :=
  {ω₂ : Measure (ℝ × ℝ≥0) | ∀ k n : ℕ, ω₂ (Set.Icc (-(k : ℝ)) k ×ˢ Set.Iic (n : ℝ≥0)) < ⊤}

theorem goodBoxes_def :
    goodBoxes =
      {ω₂ : Measure (ℝ × ℝ≥0) | ∀ k n : ℕ, ω₂ (Set.Icc (-(k : ℝ)) k ×ˢ Set.Iic (n : ℝ≥0)) < ⊤} :=
  rfl

/-- Measurability of `goodBoxes`. -/
theorem measurableSet_goodBoxes : MeasurableSet goodBoxes := by
  have heq : goodBoxes =
      ⋂ k : ℕ, ⋂ n : ℕ, {ω₂ : Measure (ℝ × ℝ≥0) |
        ω₂ (Set.Icc (-(k : ℝ)) k ×ˢ Set.Iic (n : ℝ≥0)) < ⊤} := by
    ext ω₂; simp [goodBoxes]
  rw [heq]
  exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun n ↦
    measurableSet_lt (Measure.measurable_coe (measurableSet_Icc.prod measurableSet_Iic))
      measurable_const

/-- Event of integer-valued measures on `ℝ × ℝ≥0` finite on all boxes and simple in the first
coordinate. -/
def goodSimple : Set (Measure (ℝ × ℝ≥0)) :=
  {ω₂ : Measure (ℝ × ℝ≥0) |
    ω₂ ∈ goodBoxes ∧ ω₂.IsIntegerValued ∧ ∀ u : ℝ, ω₂ ({u} ×ˢ Set.univ) ≤ 1}

theorem goodSimple_def :
    goodSimple =
      {ω₂ : Measure (ℝ × ℝ≥0) |
        ω₂ ∈ goodBoxes ∧ ω₂.IsIntegerValued ∧ ∀ u : ℝ, ω₂ ({u} ×ˢ Set.univ) ≤ 1} := rfl

/-- Mecke-thinned counting measure on `ℝ` extracted from `(ω₁, ω₂)`. -/
def thinMeasure (ω₁ : PointConfig ℝ) (ω₂ : Measure (ℝ × ℝ≥0)) : Measure ℝ :=
  by
    classical
    exact if ω₂ ∈ goodBoxes then (ω₂.restrict (thinRegion ω₁)).map Prod.fst else 0

theorem thinMeasure_def (ω₁ : PointConfig ℝ) (ω₂ : Measure (ℝ × ℝ≥0)) :
    thinMeasure ω₁ ω₂ =
      @ite _ (ω₂ ∈ goodBoxes) (Classical.propDecidable _)
        ((ω₂.restrict (thinRegion ω₁)).map Prod.fst) 0 := rfl

theorem thinMeasure_of_mem {ω₁ : PointConfig ℝ} {ω₂ : Measure (ℝ × ℝ≥0)}
    (hω₂ : ω₂ ∈ goodBoxes) :
    thinMeasure ω₁ ω₂ = (ω₂.restrict (thinRegion ω₁)).map Prod.fst := by
  classical
  simp [thinMeasure_def, hω₂]

theorem thinMeasure_of_notMem {ω₁ : PointConfig ℝ} {ω₂ : Measure (ℝ × ℝ≥0)}
    (hω₂ : ω₂ ∉ goodBoxes) :
    thinMeasure ω₁ ω₂ = 0 := by
  classical
  simp [thinMeasure_def, hω₂]

/-- Joint Giry measurability of `(ω₁, ω₂) ↦ thinMeasure ω₁ ω₂`. -/
theorem measurable_thinMeasure :
    Measurable fun q : PointConfig ℝ × Measure (ℝ × ℝ≥0) ↦ thinMeasure q.1 q.2 := by
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  let gA : PointConfig ℝ × (ℝ × ℝ≥0) × Measure (ℝ × ℝ≥0) → ℝ≥0∞ :=
    fun q ↦ (thinRegionSet ∩ (Set.univ ×ˢ (A ×ˢ Set.univ))).indicator 1 (q.1, q.2.1)
  have hgA : Measurable gA :=
    (measurable_one.indicator (measurableSet_thinRegionSet.inter
      (MeasurableSet.univ.prod (hA.prod MeasurableSet.univ)))).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hterm (n : ℕ) : Measurable fun q : PointConfig ℝ × Measure (ℝ × ℝ≥0) ↦
      {q : PointConfig ℝ × Measure (ℝ × ℝ≥0) | q.2 (boxSet n) < ⊤}.indicator
        (fun q ↦ ∫⁻ p in boxSet n, gA (q.1, p, q.2) ∂q.2) q :=
    Measure.measurable_indicator_lt_top_setLIntegral_param (measurableSet_boxSet n) hgA
  have heq : (fun q : PointConfig ℝ × Measure (ℝ × ℝ≥0) ↦ thinMeasure q.1 q.2 A) =
      (Prod.snd ⁻¹' goodBoxes).indicator fun q ↦
        ⨆ n : ℕ, {q : PointConfig ℝ × Measure (ℝ × ℝ≥0) | q.2 (boxSet n) < ⊤}.indicator
          (fun q ↦ ∫⁻ p in boxSet n, gA (q.1, p, q.2) ∂q.2) q := by
    ext ⟨ω₁, ω₂⟩
    dsimp only
    by_cases hgood : ω₂ ∈ goodBoxes
    · have hm : (ω₁, ω₂) ∈ Prod.snd ⁻¹' goodBoxes := hgood
      rw [Set.indicator_of_mem hm, thinMeasure_of_mem hgood, Measure.map_apply measurable_fst hA,
        Measure.restrict_apply (measurable_fst hA)]
      have hcov : ⋃ n : ℕ, boxSet n ∩ (Prod.fst ⁻¹' A ∩ thinRegion ω₁) =
          Prod.fst ⁻¹' A ∩ thinRegion ω₁ := by
        ext ⟨u, z⟩
        simp only [Set.mem_iUnion, Set.mem_inter_iff, boxSet, Set.mem_prod, Set.mem_Icc,
          Set.mem_Iic]
        refine ⟨fun ⟨_, _, hu, hreg⟩ ↦ ⟨hu, hreg⟩, fun ⟨hu, hreg⟩ ↦ ?_⟩
        obtain ⟨k, hk⟩ := exists_nat_ge |u|
        obtain ⟨m, hm⟩ := exists_nat_ge z
        let N := max k m
        have hkN : |u| ≤ (N : ℝ) := hk.trans (Nat.cast_le.mpr (le_max_left k m))
        refine ⟨N, ⟨⟨neg_le_of_abs_le hkN, le_of_abs_le hkN⟩,
          hm.trans (Nat.cast_le.mpr (le_max_right k m))⟩, hu, hreg⟩
      have hmono : Monotone fun n : ℕ ↦ boxSet n ∩ (Prod.fst ⁻¹' A ∩ thinRegion ω₁) := by
        intro m n hmn
        refine Set.inter_subset_inter_left _ (Set.prod_mono (Set.Icc_subset_Icc ?_ ?_) ?_)
        · exact neg_le_neg (Nat.cast_le.mpr hmn)
        · exact Nat.cast_le.mpr hmn
        · exact Set.Iic_subset_Iic.mpr (Nat.cast_le.mpr hmn)
      conv_lhs => rw [← hcov, hmono.measure_iUnion]
      refine iSup_congr fun n ↦ ?_
      have hlt : (ω₁, ω₂) ∈ {q : PointConfig ℝ × Measure (ℝ × ℝ≥0) | q.2 (boxSet n) < ⊤} :=
        hgood n n
      rw [Set.indicator_of_mem hlt]
      have hpt : (fun p : ℝ × ℝ≥0 ↦ gA (ω₁, p, ω₂)) =
          (Prod.fst ⁻¹' A ∩ thinRegion ω₁).indicator 1 := by
        ext ⟨u, z⟩
        by_cases hp : (u, z) ∈ Prod.fst ⁻¹' A ∩ thinRegion ω₁
        · have hm' : (ω₁, (u, z)) ∈ thinRegionSet ∩ (Set.univ ×ˢ (A ×ˢ Set.univ)) :=
            ⟨hp.2, trivial, hp.1, trivial⟩
          simp [gA, hp, hm']
        · have hm' : (ω₁, (u, z)) ∉ thinRegionSet ∩ (Set.univ ×ˢ (A ×ˢ Set.univ)) :=
            fun h ↦ hp ⟨h.2.2.1, h.1⟩
          simp [gA, hp, hm']
      rw [hpt, lintegral_indicator_one ((measurable_fst hA).inter (measurableSet_thinRegion ω₁)),
        Measure.restrict_apply ((measurable_fst hA).inter (measurableSet_thinRegion ω₁)),
        Set.inter_comm]
    · have hnm : (ω₁, ω₂) ∉ Prod.snd ⁻¹' goodBoxes := hgood
      simp [Set.indicator_of_notMem hnm, thinMeasure_of_notMem hgood]
  rw [heq]
  exact (Measurable.iSup hterm).indicator (measurableSet_goodBoxes.preimage measurable_snd)

/-- Local finiteness of `thinMeasure ω₁ ω₂` whenever `ω₂ ∈ goodBoxes`. -/
theorem isLocallyFiniteMeasure_thinMeasure_of_mem {ω₁ : PointConfig ℝ}
    {ω₂ : Measure (ℝ × ℝ≥0)} (hgood : ω₂ ∈ goodBoxes) :
    IsLocallyFiniteMeasure (thinMeasure ω₁ ω₂) := by
  refine ⟨fun u ↦ ?_⟩
  refine ⟨Set.Ioo (u - 1) (u + 1), isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩, ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_ge (max |u - 1| |u + 1|)
  have hM : 1 + 2 * ω₁.toMeasure (Set.Ico (u - 1 - 1) (u + 1)) < ⊤ := by
    rw [ω₁.toMeasure_apply measurableSet_Ico]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.mul_lt_top ENNReal.ofNat_lt_top
      (ENat.toENNReal_lt_top.mpr
        (encard_lt_top_iff.mpr (ω₁.finite_inter (Metric.isBounded_Ico _ _))))⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (1 + 2 * ω₁.toMeasure (Set.Ico (u - 1 - 1) (u + 1))).toReal
  have hsub : (Prod.fst ⁻¹' Set.Ioo (u - 1) (u + 1)) ∩ thinRegion ω₁ ⊆
      Set.Icc (-(k : ℝ)) k ×ˢ Set.Iic (n : ℝ≥0) := by
    rintro ⟨x, z⟩ ⟨hx_Ioo, hx_reg⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have h1 : |u - 1| ≤ k := (le_max_left _ _).trans hk
      linarith [neg_le_of_abs_le h1, hx_Ioo.1]
    · have h2 : |u + 1| ≤ k := (le_max_right _ _).trans hk
      linarith [le_of_abs_le h2, hx_Ioo.2]
    · have hx_lt : (z : ℝ≥0∞) < 1 + 2 * ω₁.toMeasure (Set.Ico (u - 1 - 1) (u + 1)) :=
        lt_of_lt_of_le hx_reg (thinIntensity_le_of_mem_Icc ⟨hx_Ioo.1.le, hx_Ioo.2.le⟩ ω₁)
      have hz_real : (z : ℝ) ≤ (n : ℝ) := by
        have hlt_real :
            (z : ℝ) < (1 + 2 * ω₁.toMeasure (Set.Ico (u - 1 - 1) (u + 1))).toReal := by
          rw [← ENNReal.coe_toReal]
          exact ENNReal.toReal_strict_mono hM.ne hx_lt
        exact hlt_real.le.trans hn
      exact_mod_cast hz_real
  rw [thinMeasure_of_mem hgood, Measure.map_apply measurable_fst measurableSet_Ioo,
    Measure.restrict_apply (measurable_fst measurableSet_Ioo)]
  exact (measure_mono hsub).trans_lt (hgood k n)

/-- On `goodSimple`, `thinMeasure ω₁ ω₂` is locally finite, integer-valued, and simple. -/
theorem isSimpleLocallyFiniteIntegerValued_thinMeasure_of_mem {ω₁ : PointConfig ℝ}
    {ω₂ : Measure (ℝ × ℝ≥0)} (hgood : ω₂ ∈ goodSimple) :
    IsLocallyFiniteMeasure (thinMeasure ω₁ ω₂) ∧
      (thinMeasure ω₁ ω₂).IsIntegerValued ∧
      ∀ u : ℝ, thinMeasure ω₁ ω₂ {u} ≤ 1 := by
  refine ⟨isLocallyFiniteMeasure_thinMeasure_of_mem hgood.1, ?_, ?_⟩
  · rw [thinMeasure_of_mem hgood.1]
    exact Measure.IsIntegerValued.map hgood.2.1.restrict
  · intro u
    rw [thinMeasure_of_mem hgood.1, Measure.map_apply measurable_fst (measurableSet_singleton u),
      Measure.restrict_apply (measurable_fst (measurableSet_singleton u))]
    have hpre : (Prod.fst : ℝ × ℝ≥0 → ℝ) ⁻¹' {u} = {u} ×ˢ Set.univ := by ext ⟨x, y⟩; simp
    exact (measure_mono Set.inter_subset_left).trans (by rw [hpre]; exact hgood.2.2 u)

/-- Multivariate point process on `WitnessSpace`: `m = 0` is the Poisson immigrant coordinate
`ω.1` and `m = 1` is the Mecke-thinned configuration `PointConfig.ofMeasure (thinMeasure ω.1 ω.2)`.
-/
def witnessProcess (ω : WitnessSpace) : Fin 2 → PointConfig ℝ :=
  Fin.cons ω.1 (Fin.cons (PointConfig.ofMeasure (thinMeasure ω.1 ω.2)) finZeroElim)

@[simp, grind =]
theorem witnessProcess_zero (ω : WitnessSpace) : witnessProcess ω 0 = ω.1 := rfl

@[simp, grind =]
theorem witnessProcess_one (ω : WitnessSpace) :
    witnessProcess ω 1 = PointConfig.ofMeasure (thinMeasure ω.1 ω.2) := rfl

/-- Measurability of `ω ↦ witnessProcess ω m` for each `m : Fin 2`. -/
theorem measurable_witnessProcess (m : Fin 2) :
    Measurable (fun ω : WitnessSpace ↦ witnessProcess ω m) := by
  rcases Fin.exists_fin_two.mp ⟨m, rfl⟩ with rfl | rfl
  · exact measurable_fst
  · exact PointConfig.measurable_ofMeasure.comp measurable_thinMeasure

/-- Natural past-window filtration of `witnessProcess` on `WitnessSpace`. -/
def witnessFiltration : Filtration ℝ (inferInstance : MeasurableSpace WitnessSpace) where
  seq t := ⨆ m : Fin 2,
    MeasurableSpace.comap (fun ω : WitnessSpace ↦ (witnessProcess ω m).window (Set.Iic t))
      inferInstance
  mono' s t hst := iSup_mono fun m ↦ by
    have heq : (fun ω : WitnessSpace ↦ (witnessProcess ω m).window (Set.Iic s)) =
        PointConfig.window (Set.Iic s) ∘
          fun ω : WitnessSpace ↦ (witnessProcess ω m).window (Set.Iic t) := by
      ext ω x
      simp only [Function.comp_apply, PointConfig.pts_window, Set.mem_inter_iff, Set.mem_Iic]
      exact ⟨fun ⟨hx, hxs⟩ ↦ ⟨⟨hx, hxs.trans hst⟩, hxs⟩, fun ⟨⟨hx, _⟩, hxs⟩ ↦ ⟨hx, hxs⟩⟩
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (measurable_window_of_measurableSet measurableSet_Iic).comap_le
  le' t := iSup_le fun m ↦
    ((measurable_window_of_measurableSet measurableSet_Iic).comp
      (measurable_witnessProcess m)).comap_le

theorem witnessFiltration_seq_def (t : ℝ) :
    witnessFiltration.seq t = ⨆ m : Fin 2,
      MeasurableSpace.comap (fun ω : WitnessSpace ↦ (witnessProcess ω m).window (Set.Iic t))
        inferInstance := rfl

/-- `witnessProcess` is adapted to `witnessFiltration`. -/
theorem isAdaptedPointProcess_witnessProcess :
    IsAdaptedPointProcess witnessFiltration witnessProcess := by
  rw [isAdaptedPointProcess_iff]
  intro t m B hb hm hsub
  have heq : (fun ω : WitnessSpace ↦ ((witnessProcess ω m).pts ∩ B).ncard) =
      (fun η : PointConfig ℝ ↦ (η.pts ∩ B).ncard) ∘
        fun ω : WitnessSpace ↦ (witnessProcess ω m).window (Set.Iic t) := by
    ext ω
    simp only [Function.comp_apply, PointConfig.pts_window, Set.inter_assoc,
      Set.inter_eq_right.mpr hsub]
  rw [heq]
  have hwin : Measurable[witnessFiltration.seq t, inferInstance]
      (fun ω : WitnessSpace ↦ (witnessProcess ω m).window (Set.Iic t)) :=
    @Measurable.of_comap_le _ _ (witnessFiltration.seq t) _ _
      (le_iSup (fun m' : Fin 2 ↦ MeasurableSpace.comap
        (fun ω : WitnessSpace ↦ (witnessProcess ω m').window (Set.Iic t)) inferInstance) m)
  exact (measurable_ncard_inter_of_isBounded hb hm).comp hwin

/-- Under `witnessRef₂.poissonLaw`, the marked 2D Poisson configuration lies almost surely in
`goodSimple`. -/
theorem ae_goodSimple_poissonLaw :
    ∀ᵐ ω₂ ∂witnessRef₂.poissonLaw, ω₂ ∈ goodSimple := by
  let _ : SigmaFinite TauCeti.nnvolume := sigmaFinite_nnvolume
  have hprm := isPoissonRandomMeasure_poissonLaw witnessRef₂
  have hboxes : ∀ᵐ ω₂ ∂witnessRef₂.poissonLaw, ω₂ ∈ goodBoxes := by
    rw [goodBoxes_def]
    refine ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun n ↦ hprm.ae_lt_top
      (measurableSet_Icc.prod measurableSet_Iic) ?_
    rw [witnessRef₂_def, Measure.prod_prod, Real.volume_Icc, TauCeti.nnvolume_Iic]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top
  have hint : ∀ᵐ ω₂ ∂witnessRef₂.poissonLaw, ω₂.IsIntegerValued := by
    let _ : PolishSpace ℝ≥0 := NNReal.isClosedEmbedding_coe.polishSpace
    let _ : StandardBorelSpace (ℝ × ℝ≥0) := inferInstance
    exact hprm.ae_isIntegerValued
  have hsimp_n (n : ℕ) : ∀ᵐ ω₂ ∂witnessRef₂.poissonLaw,
      ∀ u : ℝ, ω₂ ({u} ×ˢ Set.Iic (n : ℝ≥0)) ≤ 1 := by
    let S : Set (ℝ × ℝ≥0) := Set.univ ×ˢ Set.Iic (n : ℝ≥0)
    have hSm : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Iic
    let Φ : Measure (ℝ × ℝ≥0) → Measure ℝ := fun ω₂ ↦ (ω₂.restrict S).map Prod.fst
    have hΦ_meas : Measurable Φ :=
      (Measure.measurable_map Prod.fst measurable_fst).comp (Measure.measurable_restrict hSm)
    have hprm_Φ : IsPoissonRandomMeasure witnessRef₂.poissonLaw Φ
        ((witnessRef₂.restrict S).map Prod.fst) :=
      (hprm.restrict hSm).map measurable_fst
    have hΛ_eq : (witnessRef₂.restrict S).map Prod.fst =
        ((n : ℝ≥0) • (volume : Measure ℝ)) := by
      ext A hA
      rw [Measure.map_apply measurable_fst hA, Measure.restrict_apply (measurable_fst hA),
        witnessRef₂_def]
      have hinter : Prod.fst ⁻¹' A ∩ S = A ×ˢ Set.Iic (n : ℝ≥0) := by
        ext ⟨u, z⟩; simp [S]
      rw [hinter, Measure.prod_prod, TauCeti.nnvolume_Iic]
      simp [ENNReal.smul_def, mul_comm]
    rw [hΛ_eq] at hprm_Φ
    have hmap_eq := hprm_Φ.map_eq_poissonLaw
    have _ : NullSingletonClass ((n : ℝ≥0) • (volume : Measure ℝ)) := ⟨fun x ↦ by simp⟩
    have hae_target :=
      ae_isSimpleLocallyFiniteIntegerValued_poissonLaw ((n : ℝ≥0) • (volume : Measure ℝ))
    have hae_src :=
      (ae_map_iff hΦ_meas.aemeasurable measurableSet_isSimpleLocallyFiniteIntegerValued).mp
        (hmap_eq ▸ hae_target)
    filter_upwards [hae_src] with ω₂ hω₂ u
    have hle1 : Φ ω₂ {u} ≤ 1 := hω₂.2.2 u
    have hinter : Prod.fst ⁻¹' {u} ∩ S = {u} ×ˢ Set.Iic (n : ℝ≥0) := by
      ext ⟨x, z⟩; simp [S]
    rwa [show Φ ω₂ {u} = ω₂ ({u} ×ˢ Set.Iic (n : ℝ≥0)) by
      dsimp only [Φ]
      rw [Measure.map_apply measurable_fst (measurableSet_singleton u),
        Measure.restrict_apply (measurable_fst (measurableSet_singleton u)), hinter]] at hle1
  filter_upwards [hboxes, hint, ae_all_iff.mpr hsimp_n] with ω₂ hbx hi hs
  refine ⟨hbx, hi, fun u ↦ ?_⟩
  have hcov : ({u} : Set ℝ) ×ˢ (Set.univ : Set ℝ≥0) =
      ⋃ n : ℕ, {u} ×ˢ Set.Iic (n : ℝ≥0) := by
    ext ⟨x, z⟩
    simp only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true, Set.mem_iUnion,
      Set.mem_Iic]
    exact ⟨fun rfl ↦ let ⟨m, hm⟩ := exists_nat_ge z; ⟨m, rfl, hm⟩, fun ⟨_, h, _⟩ ↦ h⟩
  have hmono : Monotone fun n : ℕ ↦ ({u} : Set ℝ) ×ˢ Set.Iic (n : ℝ≥0) :=
    fun m n hmn ↦ Set.prod_mono Subset.rfl (Set.Iic_subset_Iic.mpr (Nat.cast_le.mpr hmn))
  rw [hcov, hmono.measure_iUnion]
  exact iSup_le fun n ↦ hs n u

end WitnessConstruction

end Papers.arxiv_2505_15253
