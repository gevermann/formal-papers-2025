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

public import PaperLib.Probability.PointProcess.PoissonConfigMeasure
public import Papers.arxiv_2505_15253.BranchingTreeMoments

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.Independence.InfinitePi

/-!
# Multitype Poisson Cluster Trees and Birth-Delay Laws (`arXiv:2505.15253v1`)

Canonical probability space and genealogical/temporal observables for multitype `Pois(h)`-clusters
in Théo Leblanc, *Exponential moments for Hawkes processes under minimal assumptions*
(`moment_exp_ECP_post_print.tex`, lines 198–207, 421–439):

* Algebraic rewriting of `t * hawkesC r K` in terms of `hawkesXi r K` and the power upper bound
  `integral_exp_mul_ncard_le_rpow_of_isPoissonGWTree` for total progeny of a
  subcritical `Pois(H)`-Galton–Watson tree.
* Normalized birth-delay probability laws `delayMeasure` on `ℝ≥0` and atomlessness
  `nullSingletonClass_delayMeasure` when `0 < hawkesL1NormENN h m₁ m₂ < ⊤`.
* Countable-range deduplication measurability helpers for point-set cardinalities.
* Canonical cluster sample space `ClusterSample` with product law
  `poissonClusterMeasure`, observables `clusterTree`,
  `clusterType`, and `clusterBirthDate`, almost-sure birth-date
  injectivity `ae_injOn_clusterBirthDate`, and independent root-child subtree
  shifts `clusterSubtreeSample` and `clusterSubtreePruned`.

## Main declarations

* `mul_hawkesC_eq_div_hawkesXi_mul_log`,
  `log_integral_exp_mul_ncard_le_div_hawkesXi`,
  `integral_exp_mul_ncard_le_rpow_of_isPoissonGWTree`.
* `delayMeasure`, `instIsProbabilityMeasureDelayMeasure`,
  `nullSingletonClass_delayMeasure`.
* `measurable_encard_countable_range`,
  `measurableSet_finite_countable_range`,
  `measurable_ncard_countable_range`.
* `ClusterSample`, `poissonClusterMeasure`,
  `clusterTree`, `clusterType`,
  `clusterBirthDate`, `ae_injOn_clusterBirthDate`.
* `clusterSubtreeSample`,
  `measurePreserving_clusterSubtreeSample`,
  `iIndepFun_clusterSubtreeSample`,
  `clusterSubtreePruned`,
  `indepFun_root_clusterSubtreePruned`.

## Source correspondence

* `moment_exp_ECP_post_print.tex`:
  * Section 2 cluster construction (lines 200–207): `delayMeasure`,
    `ClusterSample`, `poissonClusterMeasure`,
    `clusterTree`, `clusterType`,
    `clusterBirthDate`, `ae_injOn_clusterBirthDate`,
    `clusterSubtreeSample`,
    `indepFun_root_clusterSubtreePruned`.
  *  RHS identity (line 429) and  GW bound (line 437):
    `mul_hawkesC_eq_div_hawkesXi_mul_log`,
    `log_integral_exp_mul_ncard_le_div_hawkesXi`,
    `integral_exp_mul_ncard_le_rpow_of_isPoissonGWTree`.
-/

@[expose] public section

noncomputable section

open Bornology Filter Function MeasureTheory Set TauCeti.Probability ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2505_15253

/-! ### 1. Log-MGF algebraic identity and power bound via `hawkesXi` -/

section GWXiCorollary

/-- For `0 < r < 1`, `t * hawkesC r K` equals
`(t / hawkesXi r K) * Real.log ((1 + r) / (2 * r))`. -/
theorem mul_hawkesC_eq_div_hawkesXi_mul_log {r K : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (t : ℝ) :
    t * hawkesC r K = (t / hawkesXi r K) * Real.log ((1 + r) / (2 * r)) := by
  have hlog : 0 < Real.log ((1 + r) / (2 * r)) :=
    Real.log_pos (one_lt_one_add_div_two_mul hr0 hr1)
  rw [hawkesXi_def, div_div_eq_mul_div, div_mul_cancel₀ _ hlog.ne']

/-- Under `IsPoissonGWTree P H m₀ T tp` and `InGelfandClass H r K` (`0 < r < 1`), for all
`0 ≤ t ≤ hawkesXi r K`, the log-MGF of `(T ω).ncard` is bounded above by
`(t / hawkesXi r K) * Real.log ((1 + r) / (2 * r))`. -/
theorem log_integral_exp_mul_ncard_le_div_hawkesXi {Ω M : Type*} [MeasurableSpace Ω] [Fintype M]
    {P : Measure Ω} [IsProbabilityMeasure P] {H : Matrix M M ℝ} {m₀ : M}
    {T : Ω → Set (List ℕ)} {tp : Ω → List ℕ → M} {r K t : ℝ}
    (hGW : IsPoissonGWTree P H m₀ T tp) (hr0 : 0 < r) (hr1 : r < 1)
    (hGe : InGelfandClass H r K) (ht0 : 0 ≤ t) (ht_le : t ≤ hawkesXi r K) :
    Real.log (∫ ω, Real.exp (t * ((T ω).ncard : ℝ)) ∂P) ≤
      (t / hawkesXi r K) * Real.log ((1 + r) / (2 * r)) := by
  rw [← mul_hawkesC_eq_div_hawkesXi_mul_log hr0 hr1 t]
  exact log_integral_exp_mul_ncard_le_of_isPoissonGWTree hGW hr0 hr1 hGe ht0 ht_le

/-- Under `IsPoissonGWTree P H m₀ T tp` and `InGelfandClass H r K` (`0 < r < 1`), for all
`0 ≤ u ≤ 1`, the exponential moment at `u * hawkesXi r K` is at most `((1 + r) / (2 * r)) ^ u`. -/
theorem integral_exp_mul_ncard_le_rpow_of_isPoissonGWTree {Ω M : Type*} [MeasurableSpace Ω]
    [Fintype M] {P : Measure Ω} [IsProbabilityMeasure P] {H : Matrix M M ℝ} {m₀ : M}
    {T : Ω → Set (List ℕ)} {tp : Ω → List ℕ → M} {r K u : ℝ}
    (hGW : IsPoissonGWTree P H m₀ T tp) (hr0 : 0 < r) (hr1 : r < 1)
    (hGe : InGelfandClass H r K) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∫ ω, Real.exp ((u * hawkesXi r K) * ((T ω).ncard : ℝ)) ∂P ≤ ((1 + r) / (2 * r)) ^ u := by
  have hxi_pos : 0 < hawkesXi r K := hawkesXi_pos hr0 hr1 hGe.K_nonneg
  have ht0 : 0 ≤ u * hawkesXi r K := mul_nonneg hu0 hxi_pos.le
  have ht_le : u * hawkesXi r K ≤ hawkesXi r K := mul_le_of_le_one_left hxi_pos.le hu1
  have hbound := integral_exp_mul_ncard_le_of_isPoissonGWTree hGW hr0 hr1 hGe ht0 ht_le
  have hbase_pos : 0 < (1 + r) / (2 * r) :=
    lt_trans zero_lt_one (one_lt_one_add_div_two_mul hr0 hr1)
  have hrhs : Real.exp ((u * hawkesXi r K) * hawkesC r K) = ((1 + r) / (2 * r)) ^ u := by
    rw [mul_hawkesC_eq_div_hawkesXi_mul_log hr0 hr1 (u * hawkesXi r K),
      mul_div_cancel_right₀ u hxi_pos.ne', Real.rpow_def_of_pos hbase_pos, mul_comm]
  exact hbound.trans_eq hrhs

end GWXiCorollary

/-! ### 2. Normalized birth-delay probability measure -/

section DelayMeasure

/-- Normalized birth-delay probability law on `ℝ≥0` for an offspring of type `m₂` born from a
parent of type `m₁`, with density proportional to `s ↦ h m₂ m₁ s` when
`0 < hawkesL1NormENN h m₁ m₂ < ⊤` and fallback `Measure.dirac 0` otherwise. -/
def delayMeasure {M : Type*} (h : M → M → ℝ≥0 → ℝ≥0) (m₁ m₂ : M) : Measure ℝ≥0 :=
  if 0 < hawkesL1NormENN h m₁ m₂ ∧ hawkesL1NormENN h m₁ m₂ < ⊤ then
    (hawkesL1NormENN h m₁ m₂)⁻¹ •
      (TauCeti.nnvolume.withDensity fun s : ℝ≥0 ↦ (h m₂ m₁ s : ℝ≥0∞))
  else
    Measure.dirac 0

theorem delayMeasure_def {M : Type*} (h : M → M → ℝ≥0 → ℝ≥0) (m₁ m₂ : M) :
    delayMeasure h m₁ m₂ =
      if 0 < hawkesL1NormENN h m₁ m₂ ∧ hawkesL1NormENN h m₁ m₂ < ⊤ then
        (hawkesL1NormENN h m₁ m₂)⁻¹ •
          (TauCeti.nnvolume.withDensity fun s : ℝ≥0 ↦ (h m₂ m₁ s : ℝ≥0∞))
      else
        Measure.dirac 0 :=
  rfl

/-- Explicit density form of `delayMeasure h m₁ m₂` when `0 < hawkesL1NormENN h m₁ m₂ < ⊤`. -/
theorem delayMeasure_of_pos_of_lt_top {M : Type*} {h : M → M → ℝ≥0 → ℝ≥0} {m₁ m₂ : M}
    (hpos : 0 < hawkesL1NormENN h m₁ m₂) (hlt : hawkesL1NormENN h m₁ m₂ < ⊤) :
    delayMeasure h m₁ m₂ =
      (hawkesL1NormENN h m₁ m₂)⁻¹ •
        (TauCeti.nnvolume.withDensity fun s : ℝ≥0 ↦ (h m₂ m₁ s : ℝ≥0∞)) :=
  ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hpos, hlt⟩ hnot

/-- Evaluation of `delayMeasure h m₁ m₂` on measurable `A ⊆ ℝ≥0` when
`0 < hawkesL1NormENN h m₁ m₂ < ⊤`. -/
theorem delayMeasure_apply_of_pos_of_lt_top {M : Type*} {h : M → M → ℝ≥0 → ℝ≥0} {m₁ m₂ : M}
    (hpos : 0 < hawkesL1NormENN h m₁ m₂) (hlt : hawkesL1NormENN h m₁ m₂ < ⊤)
    {A : Set ℝ≥0} (hA : MeasurableSet A) :
    delayMeasure h m₁ m₂ A =
      (hawkesL1NormENN h m₁ m₂)⁻¹ * ∫⁻ s in A, (h m₂ m₁ s : ℝ≥0∞) ∂TauCeti.nnvolume := by
  rw [delayMeasure_of_pos_of_lt_top hpos hlt, smul_apply, smul_eq_mul, withDensity_apply _ hA]

/-- `delayMeasure h m₁ m₂` is always a probability measure on `ℝ≥0`. -/
instance instIsProbabilityMeasureDelayMeasure {M : Type*} (h : M → M → ℝ≥0 → ℝ≥0) (m₁ m₂ : M) :
    IsProbabilityMeasure (delayMeasure h m₁ m₂) := by
  constructor
  rw [delayMeasure_def]
  split_ifs with hcond
  · rcases hcond with ⟨hpos, hlt⟩
    rw [smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, ← hawkesL1NormENN_def]
    exact ENNReal.inv_mul_cancel hpos.ne' hlt.ne
  · exact Measure.dirac_apply_of_mem (mem_univ 0)

/-- When `0 < hawkesL1NormENN h m₁ m₂ < ⊤`, `delayMeasure h m₁ m₂` has no atoms. -/
theorem nullSingletonClass_delayMeasure {M : Type*} {h : M → M → ℝ≥0 → ℝ≥0} {m₁ m₂ : M}
    (hpos : 0 < hawkesL1NormENN h m₁ m₂) (hlt : hawkesL1NormENN h m₁ m₂ < ⊤) :
    NullSingletonClass (delayMeasure h m₁ m₂) := by
  refine ⟨fun x ↦ ?_⟩
  rw [delayMeasure_apply_of_pos_of_lt_top hpos hlt (measurableSet_singleton x)]
  rw [Measure.restrict_eq_zero.mpr (measure_singleton x), lintegral_zero_measure, mul_zero]

end DelayMeasure

/-! ### 3. Countable range deduplication and measurability helpers -/

section CountableRangeMeasurability

/-- Given a countable family of measurable events `P i` and real-valued maps `val i` whose
indicators `{ω | P i ω}.indicator (val i)` are measurable, the extended cardinality of
`{s : ℝ | ∃ i, P i ω ∧ val i ω = s}` is measurable in `ω`. -/
theorem measurable_encard_countable_range {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {P : ι → Ω → Prop} {val : ι → Ω → ℝ}
    (hP : ∀ i, MeasurableSet {ω | P i ω})
    (hval : ∀ i, Measurable ({ω | P i ω}.indicator (val i))) :
    Measurable fun ω ↦ ({s : ℝ | ∃ i : ι, P i ω ∧ val i ω = s}.encard : ℝ≥0∞) := by
  classical
  obtain ⟨f, hf_inj⟩ := exists_injective_nat ι
  let g : ι → Ω → ℝ := fun i ↦ {ω | P i ω}.indicator (val i)
  let dedup : ι → Set Ω := fun i ↦
    {ω | P i ω} ∩ ⋂ j : ι, if f j < f i then ({ω | P j ω}ᶜ ∪ {ω | g j ω ≠ g i ω}) else Set.univ
  have hdedup_meas : ∀ i, MeasurableSet (dedup i) := fun i ↦ by
    refine (hP i).inter (MeasurableSet.iInter fun j ↦ ?_)
    split_ifs
    · exact (hP j).compl.union (measurableSet_eq_fun (hval j) (hval i)).compl
    · exact MeasurableSet.univ
  have heq : (fun ω ↦ ({s : ℝ | ∃ i : ι, P i ω ∧ val i ω = s}.encard : ℝ≥0∞)) =
      fun ω ↦ ∑' i : ι, (dedup i).indicator (1 : Ω → ℝ≥0∞) ω := by
    ext ω
    let D : Set ι := {i : ι | ω ∈ dedup i}
    let S : Set ℝ := {s : ℝ | ∃ i : ι, P i ω ∧ val i ω = s}
    have hmem_D : ∀ i : ι, i ∈ D ↔ P i ω ∧ ∀ j : ι, f j < f i → P j ω → val j ω ≠ val i ω := by
      intro i
      simp only [D, dedup, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      refine and_congr_right fun hPi ↦ forall_congr' fun j ↦ ?_
      by_cases hlt : f j < f i
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
        have hωi : ω ∈ {ω' | P i ω'} := hPi
        simp only [mem_union, mem_compl_iff, mem_ofPred_eq, g, indicator_of_mem hωi]
        refine ⟨fun h _ hPj ↦ ?_, fun himp ↦ ?_⟩
        · rcases h with hnPj | hne
          · exact False.elim (hnPj hPj)
          · have hωj : ω ∈ {ω' | P j ω'} := hPj
            rwa [indicator_of_mem hωj] at hne
        · by_cases hPj : P j ω
          · have hωj : ω ∈ {ω' | P j ω'} := hPj
            exact Or.inr (by rw [indicator_of_mem hωj]; exact himp hlt hPj)
          · exact Or.inl hPj
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]; simp [hlt]
    have himg : (fun i : ι ↦ val i ω) '' D = S := by
      ext s
      simp only [mem_image, S, mem_ofPred_eq]
      refine ⟨fun ⟨i, hiD, hEq⟩ ↦ ⟨i, ((hmem_D i).mp hiD).1, hEq⟩, ?_⟩
      rintro ⟨i, hPi, rfl⟩
      have hex : ∃ n : ℕ, ∃ j : ι, f j = n ∧ P j ω ∧ val j ω = val i ω := ⟨f i, i, rfl, hPi, rfl⟩
      obtain ⟨i₀, hfi₀, hPi₀, hvali₀⟩ := Nat.find_spec hex
      refine ⟨i₀, (hmem_D i₀).mpr ⟨hPi₀, fun j hlt hPj hval_eq ↦ ?_⟩, hvali₀⟩
      rw [hfi₀] at hlt
      exact Nat.find_min hex hlt ⟨j, rfl, hPj, hval_eq.trans hvali₀⟩
    have hinj : Set.InjOn (fun i : ι ↦ val i ω) D := by
      intro i₁ hi₁ i₂ hi₂ hval_eq
      by_contra hne
      rcases lt_or_gt_of_ne (fun h : f i₁ = f i₂ ↦ hne (hf_inj h)) with hlt | hgt
      · exact (((hmem_D i₂).mp hi₂).2 i₁ hlt ((hmem_D i₁).mp hi₁).1) hval_eq
      · exact (((hmem_D i₁).mp hi₁).2 i₂ hgt ((hmem_D i₂).mp hi₂).1) hval_eq.symm
    rw [show S.encard = D.encard by rw [← himg, hinj.encard_image], ← ENNReal.tsum_set_one]
    have hind : (∑' i : ι, (dedup i).indicator (1 : Ω → ℝ≥0∞) ω) =
        ∑' i : ι, D.indicator (fun _ ↦ (1 : ℝ≥0∞)) i :=
      tsum_congr fun i ↦ by by_cases hi : ω ∈ dedup i <;> simp [D, hi]
    rw [hind, tsum_subtype D (fun _ ↦ (1 : ℝ≥0∞))]
  rw [heq]
  exact Measurable.tsum fun i ↦ measurable_const.indicator (hdedup_meas i)

/-- Measurability of finiteness of `{s : ℝ | ∃ i, P i ω ∧ val i ω = s}` for a countable measurable
family. -/
theorem measurableSet_finite_countable_range {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {P : ι → Ω → Prop} {val : ι → Ω → ℝ}
    (hP : ∀ i, MeasurableSet {ω | P i ω})
    (hval : ∀ i, Measurable ({ω | P i ω}.indicator (val i))) :
    MeasurableSet {ω | {s : ℝ | ∃ i : ι, P i ω ∧ val i ω = s}.Finite} := by
  have heq : {ω | {s : ℝ | ∃ i : ι, P i ω ∧ val i ω = s}.Finite} =
      {ω | ({s : ℝ | ∃ i : ι, P i ω ∧ val i ω = s}.encard : ℝ≥0∞) < ⊤} := by
    ext ω; simp [ENat.toENNReal_lt_top, Set.encard_lt_top_iff]
  rw [heq]
  exact measurableSet_lt (measurable_encard_countable_range hP hval) measurable_const

/-- Measurability of `.ncard` of `{s : ℝ | ∃ i, P i ω ∧ val i ω = s}` for a countable measurable
family. -/
theorem measurable_ncard_countable_range {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {P : ι → Ω → Prop} {val : ι → Ω → ℝ}
    (hP : ∀ i, MeasurableSet {ω | P i ω})
    (hval : ∀ i, Measurable ({ω | P i ω}.indicator (val i))) :
    Measurable fun ω ↦ {s : ℝ | ∃ i : ι, P i ω ∧ val i ω = s}.ncard := by
  have heq : (fun ω ↦ {s : ℝ | ∃ i : ι, P i ω ∧ val i ω = s}.ncard) =
      (Nat.floor ∘ ENNReal.toReal) ∘
        fun ω ↦ ({s : ℝ | ∃ i : ι, P i ω ∧ val i ω = s}.encard : ℝ≥0∞) := by
    ext ω
    dsimp only [Function.comp_apply]
    let S := {s : ℝ | ∃ i : ι, P i ω ∧ val i ω = s}
    by_cases hfin : S.Finite
    · rw [← hfin.cast_ncard_eq, ENat.toENNReal_coe, ENNReal.toReal_natCast, Nat.floor_natCast]
    · have hinf : S.Infinite := hfin
      rw [hinf.encard_eq, hinf.ncard, ENat.toENNReal_top, ENNReal.toReal_top, Nat.floor_zero]
  rw [heq]
  exact (Nat.measurable_floor.comp ENNReal.measurable_toReal).comp
    (measurable_encard_countable_range hP hval)

end CountableRangeMeasurability

/-! ### 4. Canonical `Pois(h)`-cluster sample space and observables -/

section CanonicalCluster

private theorem measurePreserving_arrowProdEquivProdArrow_infinitePi {α β ι : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (μ : ι → Measure α) (ν : ι → Measure β)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow α β ι)
      (Measure.infinitePi fun i ↦ (μ i).prod (ν i))
      ((Measure.infinitePi μ).prod (Measure.infinitePi ν)) := by
  let e_all := (MeasurableEquiv.arrowProdEquivProdArrow α β ι).symm
  suffices hsymm : MeasurePreserving e_all
      ((Measure.infinitePi μ).prod (Measure.infinitePi ν))
      (Measure.infinitePi fun i ↦ (μ i).prod (ν i)) from hsymm.symm
  refine ⟨e_all.measurable, ?_⟩
  apply Measure.eq_infinitePi
  intro s t ht
  classical
  let e_s := (MeasurableEquiv.arrowProdEquivProdArrow α β s).symm
  have hpi_cyl : Set.pi (s : Set ι) t = cylinder s (Set.univ.pi fun i : s ↦ t i.1) := by
    ext f; simp [cylinder, Set.mem_pi]
  have hpre : e_all ⁻¹' cylinder s (Set.univ.pi fun i : s ↦ t i.1) =
      (Prod.map s.restrict s.restrict) ⁻¹' (e_s ⁻¹' Set.univ.pi fun i : s ↦ t i.1) := by
    ext ⟨f, g⟩
    simp [cylinder, e_all, e_s, MeasurableEquiv.arrowProdEquivProdArrow,
      Equiv.arrowProdEquivProdArrow]
  have hmS : MeasurableSet (Set.univ.pi fun i : s ↦ t i.1) :=
    MeasurableSet.univ_pi fun i ↦ ht i.1
  rw [hpi_cyl, Measure.map_apply e_all.measurable hmS.cylinder, hpre,
    ← Measure.map_apply ((Finset.measurable_restrict s).prodMap (Finset.measurable_restrict s))
      (hmS.preimage e_s.measurable),
    ← Measure.map_prod_map _ _ (Finset.measurable_restrict s) (Finset.measurable_restrict s),
    Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict,
    ← Measure.map_apply e_s.measurable hmS,
    (measurePreserving_arrowProdEquivProdArrow α β s (fun i ↦ μ i.1) (fun i ↦ ν i.1)).symm.map_eq,
    Measure.pi_pi]
  exact Finset.prod_coe_sort s fun i ↦ ((μ i).prod (ν i)) (t i)

/-- Canonical sample space for a multitype `Pois(h)`-cluster: a Galton–Watson offspring table
`PoissonGWSample M` paired with an edge birth-delay table `List ℕ → M → M → ℝ≥0`. -/
abbrev ClusterSample (M : Type*) : Type _ :=
  PoissonGWSample M × (List ℕ → M → M → ℝ≥0)

/-- Product probability law on `ClusterSample M` pairing `poissonGWMeasure (hawkesMatrix h)` with
independent normalized birth-delay measures `delayMeasure h m₁ m₂` at every Ulam–Harris word. -/
def poissonClusterMeasure {M : Type*} [Fintype M] (h : M → M → ℝ≥0 → ℝ≥0) :
    Measure (ClusterSample M) :=
  (poissonGWMeasure (hawkesMatrix h)).prod
    (Measure.infinitePi fun _ : List ℕ ↦
      Measure.pi fun m₁ : M ↦ Measure.pi fun m₂ : M ↦ delayMeasure h m₁ m₂)

theorem poissonClusterMeasure_def {M : Type*} [Fintype M] (h : M → M → ℝ≥0 → ℝ≥0) :
    poissonClusterMeasure h =
      (poissonGWMeasure (hawkesMatrix h)).prod
        (Measure.infinitePi fun _ : List ℕ ↦
          Measure.pi fun m₁ : M ↦ Measure.pi fun m₂ : M ↦ delayMeasure h m₁ m₂) :=
  rfl

/-- `poissonClusterMeasure h` is a probability measure on `ClusterSample M`. -/
instance instIsProbabilityMeasurePoissonClusterMeasure {M : Type*} [Fintype M]
    (h : M → M → ℝ≥0 → ℝ≥0) : IsProbabilityMeasure (poissonClusterMeasure h) := by
  rw [poissonClusterMeasure_def]; infer_instance

/-- Random Ulam–Harris genealogical tree of a canonical cluster rooted at type `m₀`. -/
def clusterTree {M : Type*} [Fintype M] (m₀ : M) (γ : ClusterSample M) : Set (List ℕ) :=
  canonicalGWTree m₀ γ.1

theorem clusterTree_def {M : Type*} [Fintype M] (m₀ : M) (γ : ClusterSample M) :
    clusterTree m₀ γ = canonicalGWTree m₀ γ.1 := rfl

@[simp]
theorem nil_mem_clusterTree {M : Type*} [Fintype M] (m₀ : M) (γ : ClusterSample M) :
    [] ∈ clusterTree m₀ γ := nil_mem_canonicalGWTree m₀ γ.1

/-- Vertex type assignment `u ↦ clusterType m₀ γ u` on a canonical cluster rooted at type `m₀`. -/
def clusterType {M : Type*} [Fintype M] (m₀ : M) (γ : ClusterSample M) (u : List ℕ) : M :=
  canonicalGWType m₀ γ.1 u

theorem clusterType_def {M : Type*} [Fintype M] (m₀ : M) (γ : ClusterSample M) (u : List ℕ) :
    clusterType m₀ γ u = canonicalGWType m₀ γ.1 u := rfl

@[simp, grind =]
theorem clusterType_nil {M : Type*} [Fintype M] (m₀ : M) (γ : ClusterSample M) :
    clusterType m₀ γ [] = m₀ := canonicalGWType_nil m₀ γ.1

/-- Characterization of child membership `u ++ [i] ∈ clusterTree m₀ γ`. -/
theorem mem_clusterTree_snoc_iff {M : Type*} [Fintype M] (m₀ : M) (γ : ClusterSample M)
    (u : List ℕ) (i : ℕ) :
    u ++ [i] ∈ clusterTree m₀ γ ↔
      u ∈ clusterTree m₀ γ ∧ i < ∑ m : M, γ.1 u (clusterType m₀ γ u) m :=
  mem_canonicalGWTree_snoc_iff m₀ γ.1 u i

/-- Every realization of `clusterTree m₀ γ` is prefix-closed. -/
theorem clusterTree_prefix {M : Type*} [Fintype M] (m₀ : M) (γ : ClusterSample M)
    {u v : List ℕ} (huv : u <+: v) (hv : v ∈ clusterTree m₀ γ) :
    u ∈ clusterTree m₀ γ := by
  rcases huv with ⟨w, rfl⟩
  induction w using List.reverseRecOn with
  | nil => simpa using hv
  | append_singleton z i ih =>
    rw [← List.append_assoc] at hv
    exact ih ((mem_clusterTree_snoc_iff m₀ γ (u ++ z) i).mp hv).1

/-- Child count of type `m` at vertex `u ∈ clusterTree m₀ γ` equals
`γ.1 u (clusterType m₀ γ u) m`. -/
theorem ulamHarrisChildCount_clusterTree {M : Type*} [Fintype M] (m₀ : M) (γ : ClusterSample M)
    {u : List ℕ} (hu : u ∈ clusterTree m₀ γ) (m : M) :
    ulamHarrisChildCount (clusterTree m₀ γ) (clusterType m₀ γ) u m =
      γ.1 u (clusterType m₀ γ u) m :=
  ulamHarrisChildCount_canonical m₀ γ.1 hu m

/-- Birth date `clusterBirthDate m₀ t₀ γ u ∈ ℝ` of Ulam–Harris vertex `u` in a canonical cluster
rooted at `(m₀, t₀)`, defined recursively along `snoc`. -/
def clusterBirthDate {M : Type*} [Fintype M] (m₀ : M) (t₀ : ℝ) (γ : ClusterSample M)
    (u : List ℕ) : ℝ :=
  List.reverseRecOn u t₀ fun v i acc ↦
    acc + (γ.2 (v ++ [i]) (clusterType m₀ γ v) (clusterType m₀ γ (v ++ [i])) : ℝ)

theorem clusterBirthDate_def {M : Type*} [Fintype M] (m₀ : M) (t₀ : ℝ) (γ : ClusterSample M)
    (u : List ℕ) :
    clusterBirthDate m₀ t₀ γ u =
      List.reverseRecOn u t₀ fun v i acc ↦
        acc + (γ.2 (v ++ [i]) (clusterType m₀ γ v) (clusterType m₀ γ (v ++ [i])) : ℝ) := rfl

@[simp, grind =]
theorem clusterBirthDate_nil {M : Type*} [Fintype M] (m₀ : M) (t₀ : ℝ) (γ : ClusterSample M) :
    clusterBirthDate m₀ t₀ γ [] = t₀ := by simp [clusterBirthDate]

@[simp, grind =]
theorem clusterBirthDate_snoc {M : Type*} [Fintype M] (m₀ : M) (t₀ : ℝ) (γ : ClusterSample M)
    (u : List ℕ) (i : ℕ) :
    clusterBirthDate m₀ t₀ γ (u ++ [i]) =
      clusterBirthDate m₀ t₀ γ u +
        (γ.2 (u ++ [i]) (clusterType m₀ γ u) (clusterType m₀ γ (u ++ [i])) : ℝ) := by
  simp [clusterBirthDate]

/-- Shifting the root birth time by `x` shifts every vertex birth date by `x`. -/
theorem clusterBirthDate_add {M : Type*} [Fintype M] (m₀ : M) (t₀ x : ℝ) (γ : ClusterSample M)
    (u : List ℕ) :
    clusterBirthDate m₀ (t₀ + x) γ u = clusterBirthDate m₀ t₀ γ u + x := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton v i ih => rw [clusterBirthDate_snoc, clusterBirthDate_snoc, ih]; ring

/-- Decomposition `clusterBirthDate m₀ t₀ γ u = clusterBirthDate m₀ 0 γ u + t₀`. -/
theorem clusterBirthDate_eq_add {M : Type*} [Fintype M] (m₀ : M) (t₀ : ℝ) (γ : ClusterSample M)
    (u : List ℕ) :
    clusterBirthDate m₀ t₀ γ u = clusterBirthDate m₀ 0 γ u + t₀ := by
  simpa using clusterBirthDate_add m₀ 0 t₀ γ u

/-- Every vertex in a canonical cluster rooted at time `t₀` is born at or after `t₀`. -/
theorem le_clusterBirthDate {M : Type*} [Fintype M] (m₀ : M) (t₀ : ℝ) (γ : ClusterSample M)
    (u : List ℕ) :
    t₀ ≤ clusterBirthDate m₀ t₀ γ u := by
  induction u using List.reverseRecOn with
  | nil => rw [clusterBirthDate_nil]
  | append_singleton v i ih =>
    rw [clusterBirthDate_snoc]
    exact ih.trans (le_add_of_nonneg_right (NNReal.coe_nonneg _))

/-- `clusterBirthDate m₀ t₀ γ u` depends on `γ.2` only along non-empty prefixes of `u`. -/
theorem clusterBirthDate_congr_prefix {M : Type*} [Fintype M] (m₀ : M) (t₀ : ℝ)
    {γ₁ γ₂ : ClusterSample M} {u : List ℕ} (h1 : γ₁.1 = γ₂.1)
    (h2 : ∀ v : List ℕ, v ≠ [] → v <+: u → γ₁.2 v = γ₂.2 v) :
    clusterBirthDate m₀ t₀ γ₁ u = clusterBirthDate m₀ t₀ γ₂ u := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton v i ih =>
    rw [clusterBirthDate_snoc, clusterBirthDate_snoc,
      ih fun w hw hpre ↦ h2 w hw (hpre.trans (List.prefix_append v [i])),
      show clusterType m₀ γ₁ v = clusterType m₀ γ₂ v by simp [clusterType, h1],
      show clusterType m₀ γ₁ (v ++ [i]) = clusterType m₀ γ₂ (v ++ [i]) by simp [clusterType, h1],
      h2 (v ++ [i]) (by simp) List.prefix_rfl]

/-- Measurability of tree membership `{γ | u ∈ clusterTree m₀ γ}`. -/
theorem measurableSet_clusterTree {M : Type*} [Fintype M] (m₀ : M) (u : List ℕ) :
    MeasurableSet {γ : ClusterSample M | u ∈ clusterTree m₀ γ} :=
  ((isPoissonGWTree_canonical (H := (0 : Matrix M M ℝ)) (fun _ _ ↦ le_rfl) m₀).2.1 u).preimage
    measurable_fst

/-- Measurability of typed tree membership `{γ | u ∈ clusterTree m₀ γ ∧ clusterType m₀ γ u = m}`. -/
theorem measurableSet_clusterTree_type {M : Type*} [Fintype M] (m₀ : M) (u : List ℕ) (m : M) :
    MeasurableSet {γ : ClusterSample M | u ∈ clusterTree m₀ γ ∧ clusterType m₀ γ u = m} :=
  ((isPoissonGWTree_canonical (H := (0 : Matrix M M ℝ)) (fun _ _ ↦ le_rfl) m₀).2.2.1 u m).preimage
    measurable_fst

/-- Guarded measurability of `clusterBirthDate m₀ t₀ γ u` on `{γ | u ∈ clusterTree m₀ γ}`. -/
theorem measurable_indicator_clusterBirthDate {M : Type*} [Fintype M] (m₀ : M) (t₀ : ℝ)
    (u : List ℕ) :
    Measurable ({γ : ClusterSample M | u ∈ clusterTree m₀ γ}.indicator
      fun γ ↦ clusterBirthDate m₀ t₀ γ u) := by
  classical
  induction u using List.reverseRecOn with
  | nil =>
    rw [show ({γ : ClusterSample M | [] ∈ clusterTree m₀ γ}.indicator
      fun γ ↦ clusterBirthDate m₀ t₀ γ []) = fun _ ↦ t₀ by ext γ; simp]
    exact measurable_const
  | append_singleton v i ih =>
    let edgeSet (m₁ m₂ : M) : Set (ClusterSample M) :=
      {γ' : ClusterSample M | v ++ [i] ∈ clusterTree m₀ γ'} ∩
        {γ' | v ∈ clusterTree m₀ γ' ∧ clusterType m₀ γ' v = m₁} ∩
        {γ' | v ++ [i] ∈ clusterTree m₀ γ' ∧ clusterType m₀ γ' (v ++ [i]) = m₂}
    have hedge_meas_set : ∀ m₁ m₂ : M, MeasurableSet (edgeSet m₁ m₂) := fun m₁ m₂ ↦
      ((measurableSet_clusterTree m₀ (v ++ [i])).inter
        (measurableSet_clusterTree_type m₀ v m₁)).inter
        (measurableSet_clusterTree_type m₀ (v ++ [i]) m₂)
    have hmeas_edge : Measurable ({γ : ClusterSample M | v ++ [i] ∈ clusterTree m₀ γ}.indicator
        fun γ ↦ (γ.2 (v ++ [i]) (clusterType m₀ γ v) (clusterType m₀ γ (v ++ [i])) : ℝ)) := by
      have heq : ({γ : ClusterSample M | v ++ [i] ∈ clusterTree m₀ γ}.indicator
          fun γ ↦ (γ.2 (v ++ [i]) (clusterType m₀ γ v) (clusterType m₀ γ (v ++ [i])) : ℝ)) =
          fun γ ↦ ∑ m₁ : M, ∑ m₂ : M,
            (edgeSet m₁ m₂).indicator (fun γ' ↦ (γ'.2 (v ++ [i]) m₁ m₂ : ℝ)) γ := by
        ext γ
        by_cases hmem : v ++ [i] ∈ clusterTree m₀ γ
        · have hγ : γ ∈ {γ' : ClusterSample M | v ++ [i] ∈ clusterTree m₀ γ'} := hmem
          have hvmem : v ∈ clusterTree m₀ γ :=
            clusterTree_prefix m₀ γ (List.prefix_append v [i]) hmem
          rw [indicator_of_mem hγ, Finset.sum_eq_single (clusterType m₀ γ v),
            Finset.sum_eq_single (clusterType m₀ γ (v ++ [i])), indicator_of_mem]
          · exact ⟨⟨hmem, hvmem, rfl⟩, hmem, rfl⟩
          · exact fun m₂ _ hm₂ ↦ indicator_of_notMem (fun h : γ ∈ edgeSet _ m₂ ↦ hm₂ h.2.2.symm) _
          · exact fun h ↦ False.elim (h (Finset.mem_univ _))
          · exact fun m₁ _ hm₁ ↦ Finset.sum_eq_zero fun m₂ _ ↦
              indicator_of_notMem (fun h : γ ∈ edgeSet m₁ m₂ ↦ hm₁ h.1.2.2.symm) _
          · exact fun h ↦ False.elim (h (Finset.mem_univ _))
        · have hnγ : γ ∉ {γ' : ClusterSample M | v ++ [i] ∈ clusterTree m₀ γ'} := hmem
          rw [indicator_of_notMem hnγ]
          exact (Finset.sum_eq_zero fun m₁ _ ↦ Finset.sum_eq_zero fun m₂ _ ↦
            indicator_of_notMem (fun h : γ ∈ edgeSet m₁ m₂ ↦ hmem h.1.1) _).symm
      rw [heq]
      refine Finset.measurable_sum Finset.univ fun m₁ _ ↦
        Finset.measurable_sum Finset.univ fun m₂ _ ↦ ?_
      exact (NNReal.continuous_coe.measurable.comp ((measurable_pi_apply m₂).comp
        ((measurable_pi_apply m₁).comp ((measurable_pi_apply (v ++ [i])).comp
          measurable_snd)))).indicator (hedge_meas_set m₁ m₂)
    have hEq : ({γ : ClusterSample M | v ++ [i] ∈ clusterTree m₀ γ}.indicator
        fun γ ↦ clusterBirthDate m₀ t₀ γ (v ++ [i])) =
        {γ | v ++ [i] ∈ clusterTree m₀ γ}.indicator fun γ ↦
          ({γ' | v ∈ clusterTree m₀ γ'}.indicator (fun γ' ↦ clusterBirthDate m₀ t₀ γ' v) γ) +
            ({γ' | v ++ [i] ∈ clusterTree m₀ γ'}.indicator (fun γ' ↦
              (γ'.2 (v ++ [i]) (clusterType m₀ γ' v)
                (clusterType m₀ γ' (v ++ [i])) : ℝ)) γ) := by
      ext γ
      by_cases hmem : v ++ [i] ∈ clusterTree m₀ γ
      · simp [hmem, clusterTree_prefix m₀ γ (List.prefix_append v [i]) hmem, clusterBirthDate_snoc]
      · simp [hmem]
    rw [hEq]
    exact (ih.add hmeas_edge).indicator (measurableSet_clusterTree m₀ (v ++ [i]))

/-- Under `poissonClusterMeasure h`, `(clusterTree m₀, clusterType m₀)` is a
`Pois(hawkesMatrix h)`-Galton–Watson tree rooted at `m₀`. -/
theorem isPoissonGWTree_clusterTree {M : Type*} [Fintype M] (h : M → M → ℝ≥0 → ℝ≥0) (m₀ : M) :
    IsPoissonGWTree (poissonClusterMeasure h) (hawkesMatrix h) m₀ (clusterTree m₀)
      (clusterType m₀) := by
  rw [poissonClusterMeasure_def]
  exact (isPoissonGWTree_canonical (hawkesMatrix_nonneg h) m₀).comp_measurePreserving
    measurePreserving_fst

/-- Under `poissonClusterMeasure h`, the genealogical table `Prod.fst` and the birth-delay table
`Prod.snd` are independent. -/
theorem indepFun_fst_snd_poissonClusterMeasure {M : Type*} [Fintype M]
    (h : M → M → ℝ≥0 → ℝ≥0) :
    IndepFun Prod.fst Prod.snd (poissonClusterMeasure h) := by
  rw [poissonClusterMeasure_def]
  exact indepFun_prod measurable_id measurable_id

/-- Under `poissonClusterMeasure h`, the edge birth-delay tables `γ ↦ γ.2 v` are mutually
independent across all Ulam–Harris words `v : List ℕ`. -/
theorem iIndepFun_delay_poissonClusterMeasure {M : Type*} [Fintype M]
    (h : M → M → ℝ≥0 → ℝ≥0) :
    iIndepFun (fun (v : List ℕ) (γ : ClusterSample M) ↦ γ.2 v) (poissonClusterMeasure h) := by
  let μ_word : Measure (M → M → ℝ≥0) :=
    Measure.pi fun m₁ : M ↦ Measure.pi fun m₂ : M ↦ delayMeasure h m₁ m₂
  have hm : ∀ v : List ℕ, Measurable fun δ : List ℕ → M → M → ℝ≥0 ↦ δ v :=
    fun v ↦ measurable_pi_apply v
  have hind_snd := iIndepFun_eval_infinitePi (fun _ : List ℕ ↦ μ_word)
  change iIndepFun (fun v ↦ (fun δ : List ℕ → M → M → ℝ≥0 ↦ δ v) ∘ Prod.snd)
    (poissonClusterMeasure h)
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun v ↦ (hm v).comp measurable_snd)]
  have hcomp : (fun x : ClusterSample M ↦ fun v : List ℕ ↦ ((fun δ ↦ δ v) ∘ Prod.snd) x) =
      (fun (δ : List ℕ → M → M → ℝ≥0) (v : List ℕ) ↦ δ v) ∘ Prod.snd := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_iff.mpr hm) measurable_snd,
    poissonClusterMeasure_def, measurePreserving_snd.map_eq,
    (iIndepFun_iff_map_fun_eq_infinitePi_map hm).mp hind_snd]
  congr 1; ext v
  rw [← Measure.map_map (hm v) measurable_snd, measurePreserving_snd.map_eq]

/-- Under `poissonClusterMeasure h`, each coordinate `γ ↦ γ.2 v m₁ m₂` has law
`delayMeasure h m₁ m₂`. -/
theorem hasLaw_delay_poissonClusterMeasure {M : Type*} [Fintype M] (h : M → M → ℝ≥0 → ℝ≥0)
    (v : List ℕ) (m₁ m₂ : M) :
    HasLaw (fun γ : ClusterSample M ↦ γ.2 v m₁ m₂) (delayMeasure h m₁ m₂)
      (poissonClusterMeasure h) := by
  let μ_word : Measure (M → M → ℝ≥0) :=
    Measure.pi fun a : M ↦ Measure.pi fun b : M ↦ delayMeasure h a b
  have hm12 : Measurable fun g : M → M → ℝ≥0 ↦ g m₁ m₂ :=
    (measurable_pi_apply m₂).comp (measurable_pi_apply m₁)
  have hmv : Measurable fun γ : ClusterSample M ↦ γ.2 v :=
    (measurable_pi_apply v).comp measurable_snd
  have hm : Measurable fun γ : ClusterSample M ↦ γ.2 v m₁ m₂ := hm12.comp hmv
  refine ⟨hm.aemeasurable, ?_⟩
  have h1 : (poissonClusterMeasure h).map (fun γ : ClusterSample M ↦ γ.2 v) = μ_word := by
    change Measure.map ((fun δ : List ℕ → M → M → ℝ≥0 ↦ δ v) ∘ Prod.snd)
      (poissonClusterMeasure h) = μ_word
    rw [← Measure.map_map (measurable_pi_apply v) measurable_snd,
      poissonClusterMeasure_def, measurePreserving_snd.map_eq, Measure.infinitePi_map_eval]
  have h2 : μ_word.map (fun g : M → M → ℝ≥0 ↦ g m₁ m₂) = delayMeasure h m₁ m₂ := by
    change Measure.map ((fun f : M → ℝ≥0 ↦ f m₂) ∘ fun g : M → M → ℝ≥0 ↦ g m₁) μ_word = _
    rw [← Measure.map_map (measurable_pi_apply m₂) (measurable_pi_apply m₁),
      (measurePreserving_eval _ m₁).map_eq, (measurePreserving_eval _ m₂).map_eq]
  change Measure.map ((fun g : M → M → ℝ≥0 ↦ g m₁ m₂) ∘ fun γ : ClusterSample M ↦ γ.2 v)
    (poissonClusterMeasure h) = delayMeasure h m₁ m₂
  rw [← Measure.map_map hm12 hmv, h1, h2]

private lemma fixed_tree_birthDate_measurable {M : Type*} [Fintype M] (m₀ : M) (t₀ : ℝ)
    (ω : PoissonGWSample M) (u : List ℕ) :
    Measurable fun δ : List ℕ → M → M → ℝ≥0 ↦ clusterBirthDate m₀ t₀ (ω, δ) u := by
  induction u using List.reverseRecOn with
  | nil => simp only [clusterBirthDate_nil]; exact measurable_const
  | append_singleton v i ih =>
    simp only [clusterBirthDate_snoc, clusterType]
    exact ih.add (NNReal.continuous_coe.measurable.comp
      ((measurable_pi_apply (canonicalGWType m₀ ω (v ++ [i]))).comp
        ((measurable_pi_apply (canonicalGWType m₀ ω v)).comp (measurable_pi_apply (v ++ [i])))))

private lemma measure_collision_eq_zero_of_pos {M : Type*} [Fintype M] {h : M → M → ℝ≥0 → ℝ≥0}
    (m₀ : M) (t₀ : ℝ) {w u₁ u₂ : List ℕ} {i : ℕ} (hu₁_eq : w ++ [i] = u₁) (hnot : ¬ u₁ <+: u₂)
    {m₁ m₂ : M} (hpos : 0 < hawkesL1NormENN h m₁ m₂) (hlt : hawkesL1NormENN h m₁ m₂ < ⊤) :
    poissonClusterMeasure h
      {γ | u₁ ∈ clusterTree m₀ γ ∧ u₂ ∈ clusterTree m₀ γ ∧
        clusterType m₀ γ w = m₁ ∧ clusterType m₀ γ u₁ = m₂ ∧
        clusterBirthDate m₀ t₀ γ u₁ = clusterBirthDate m₀ t₀ γ u₂} = 0 := by
  classical
  let B : Set (ClusterSample M) :=
    {γ | u₁ ∈ clusterTree m₀ γ ∧ u₂ ∈ clusterTree m₀ γ ∧
      clusterType m₀ γ w = m₁ ∧ clusterType m₀ γ u₁ = m₂ ∧
      clusterBirthDate m₀ t₀ γ u₁ = clusterBirthDate m₀ t₀ γ u₂}
  have hB_meas : MeasurableSet B := by
    have hEq : B =
        {γ | u₁ ∈ clusterTree m₀ γ} ∩ {γ | u₂ ∈ clusterTree m₀ γ} ∩
        {γ | w ∈ clusterTree m₀ γ ∧ clusterType m₀ γ w = m₁} ∩
        {γ | u₁ ∈ clusterTree m₀ γ ∧ clusterType m₀ γ u₁ = m₂} ∩
        {γ | ({γ' | u₁ ∈ clusterTree m₀ γ'}.indicator
            (fun γ' ↦ clusterBirthDate m₀ t₀ γ' u₁) γ) =
          ({γ' | u₂ ∈ clusterTree m₀ γ'}.indicator
            (fun γ' ↦ clusterBirthDate m₀ t₀ γ' u₂) γ)} := by
      ext γ
      simp only [B, mem_inter_iff, mem_ofPred_eq]
      refine ⟨fun ⟨hu₁, hu₂, htw, htu₁, hbd⟩ ↦ ?_, fun ⟨⟨⟨⟨hu₁, hu₂⟩, _, htw⟩, _, htu₁⟩, hbd⟩ ↦ ?_⟩
      · have hγ₁ : γ ∈ {γ' : ClusterSample M | u₁ ∈ clusterTree m₀ γ'} := hu₁
        have hγ₂ : γ ∈ {γ' : ClusterSample M | u₂ ∈ clusterTree m₀ γ'} := hu₂
        refine ⟨⟨⟨⟨hu₁, hu₂⟩, clusterTree_prefix m₀ γ ⟨[i], hu₁_eq⟩ hu₁, htw⟩, hu₁, htu₁⟩, ?_⟩
        rw [indicator_of_mem hγ₁, indicator_of_mem hγ₂, hbd]
      · have hγ₁ : γ ∈ {γ' : ClusterSample M | u₁ ∈ clusterTree m₀ γ'} := hu₁
        have hγ₂ : γ ∈ {γ' : ClusterSample M | u₂ ∈ clusterTree m₀ γ'} := hu₂
        rw [indicator_of_mem hγ₁, indicator_of_mem hγ₂] at hbd
        exact ⟨hu₁, hu₂, htw, htu₁, hbd⟩
    rw [hEq]
    exact ((((measurableSet_clusterTree m₀ u₁).inter (measurableSet_clusterTree m₀ u₂)).inter
      (measurableSet_clusterTree_type m₀ w m₁)).inter
      (measurableSet_clusterTree_type m₀ u₁ m₂)).inter
      (measurableSet_eq_fun (measurable_indicator_clusterBirthDate m₀ t₀ u₁)
        (measurable_indicator_clusterBirthDate m₀ t₀ u₂))
  let μ_word : Measure (M → M → ℝ≥0) :=
    Measure.pi fun a : M ↦ Measure.pi fun b : M ↦ delayMeasure h a b
  let P_del := Measure.infinitePi fun _ : List ℕ ↦ μ_word
  rw [poissonClusterMeasure_def, Measure.prod_apply hB_meas]
  refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun ω ↦ ?_)
  change P_del (Prod.mk ω ⁻¹' B) = 0
  by_cases hω : u₁ ∈ canonicalGWTree m₀ ω ∧ u₂ ∈ canonicalGWTree m₀ ω ∧
      canonicalGWType m₀ ω w = m₁ ∧ canonicalGWType m₀ ω u₁ = m₂
  · rcases hω with ⟨hu₁, hu₂, htw, htu₁⟩
    let S₁ : Set (List ℕ) := {u₁}
    let S₂ : Set (List ℕ) := {u₁}ᶜ
    let proj₁ : (List ℕ → M → M → ℝ≥0) → ℝ≥0 := fun δ ↦ δ u₁ m₁ m₂
    let ext₂ : (S₂ → M → M → ℝ≥0) → (List ℕ → M → M → ℝ≥0) :=
      fun g v ↦ if hv : v ∈ S₂ then g ⟨v, hv⟩ else 0
    have hext₂_meas : Measurable ext₂ := measurable_pi_iff.mpr fun v ↦ by
      dsimp only [ext₂]; split_ifs with hv
      · exact measurable_pi_apply (⟨v, hv⟩ : S₂)
      · exact measurable_const
    let diff₂ : (List ℕ → M → M → ℝ≥0) → ℝ := fun δ ↦
      clusterBirthDate m₀ t₀ (ω, ext₂ (S₂.domRestrict δ)) u₂ -
        clusterBirthDate m₀ t₀ (ω, ext₂ (S₂.domRestrict δ)) w
    have hm_s₁ : Measurable fun g : S₁ → M → M → ℝ≥0 ↦ g ⟨u₁, mem_singleton u₁⟩ m₁ m₂ :=
      (measurable_pi_apply m₂).comp
        ((measurable_pi_apply m₁).comp (measurable_pi_apply (⟨u₁, mem_singleton u₁⟩ : S₁)))
    have hind : IndepFun proj₁ diff₂ P_del := by
      have hdom := indepFun_domRestrict_infinitePi (fun _ : List ℕ ↦ μ_word)
        (disjoint_compl_right : Disjoint S₁ S₂)
      exact hdom.comp hm_s₁
        (((fixed_tree_birthDate_measurable m₀ t₀ ω u₂).sub
          (fixed_tree_birthDate_measurable m₀ t₀ ω w)).comp hext₂_meas)
    have hslice_eq : Prod.mk ω ⁻¹' B = {δ | (proj₁ δ : ℝ) = diff₂ δ} := by
      ext δ
      simp only [B, mem_preimage, mem_ofPred_eq, clusterTree, clusterType,
        hu₁, hu₂, htw, htu₁, true_and]
      have hcongr_w : clusterBirthDate m₀ t₀ (ω, δ) w =
          clusterBirthDate m₀ t₀ (ω, ext₂ (S₂.domRestrict δ)) w :=
        clusterBirthDate_congr_prefix m₀ t₀ rfl fun v _ hv_pre ↦ by
          have hv_ne : v ≠ u₁ := fun hveq ↦ by
            have hlen := hv_pre.length_le
            rw [hveq, ← hu₁_eq, List.length_append, List.length_singleton] at hlen; omega
          simp [ext₂, S₂, hv_ne, Set.domRestrict]
      have hcongr_u₂ : clusterBirthDate m₀ t₀ (ω, δ) u₂ =
          clusterBirthDate m₀ t₀ (ω, ext₂ (S₂.domRestrict δ)) u₂ :=
        clusterBirthDate_congr_prefix m₀ t₀ rfl fun v _ hv_pre ↦ by
          have hv_ne : v ≠ u₁ := fun hveq ↦ hnot (hveq ▸ hv_pre)
          simp [ext₂, S₂, hv_ne, Set.domRestrict]
      have hsnoc : clusterBirthDate m₀ t₀ (ω, δ) u₁ =
          clusterBirthDate m₀ t₀ (ω, δ) w + (proj₁ δ : ℝ) := by
        conv_lhs => rw [← hu₁_eq]
        rw [clusterBirthDate_snoc]; simp [clusterType, htw, hu₁_eq, htu₁, proj₁]
      rw [hsnoc, hcongr_w, hcongr_u₂]; dsimp only [diff₂]
      constructor <;> intro h <;> linarith
    rw [hslice_eq]
    have hm12 : Measurable fun g : M → M → ℝ≥0 ↦ g m₁ m₂ :=
      (measurable_pi_apply m₂).comp (measurable_pi_apply m₁)
    have hmu₁ : Measurable fun δ : List ℕ → M → M → ℝ≥0 ↦ δ u₁ := measurable_pi_apply u₁
    have hm_proj₁ : Measurable proj₁ := hm12.comp hmu₁
    have hm_diff₂ : Measurable diff₂ :=
      ((fixed_tree_birthDate_measurable m₀ t₀ ω u₂).sub
        (fixed_tree_birthDate_measurable m₀ t₀ ω w)).comp
        (hext₂_meas.comp (Set.measurable_restrict S₂))
    have hdiag : MeasurableSet {p : ℝ≥0 × ℝ | (p.1 : ℝ) = p.2} :=
      measurableSet_eq_fun (NNReal.continuous_coe.measurable.comp measurable_fst) measurable_snd
    have hlaw₁ : P_del.map proj₁ = delayMeasure h m₁ m₂ := by
      change Measure.map ((fun g : M → M → ℝ≥0 ↦ g m₁ m₂) ∘ fun δ ↦ δ u₁) P_del = _
      rw [← Measure.map_map hm12 hmu₁, Measure.infinitePi_map_eval]
      change Measure.map ((fun f : M → ℝ≥0 ↦ f m₂) ∘ fun g : M → M → ℝ≥0 ↦ g m₁) μ_word = _
      rw [← Measure.map_map (measurable_pi_apply m₂) (measurable_pi_apply m₁),
        (measurePreserving_eval _ m₁).map_eq, (measurePreserving_eval _ m₂).map_eq]
    rw [show {δ | (proj₁ δ : ℝ) = diff₂ δ} =
        (fun δ ↦ (proj₁ δ, diff₂ δ)) ⁻¹' {p : ℝ≥0 × ℝ | (p.1 : ℝ) = p.2} from rfl,
      ← Measure.map_apply (hm_proj₁.prodMk hm_diff₂) hdiag,
      hind.map_prod_eq_prod_map_map hm_proj₁.aemeasurable hm_diff₂.aemeasurable, hlaw₁,
      Measure.prod_apply_symm hdiag]
    have _ : NullSingletonClass (delayMeasure h m₁ m₂) := nullSingletonClass_delayMeasure hpos hlt
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun y ↦ ?_)
    dsimp only [Pi.zero_apply]
    by_cases hy : 0 ≤ y
    · rw [show ((fun x : ℝ≥0 ↦ (x, y)) ⁻¹' {p : ℝ≥0 × ℝ | (p.1 : ℝ) = p.2}) =
          {Real.toNNReal y} by
        ext s; simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff]
        exact ⟨fun hs ↦ NNReal.eq (hs.trans (Real.coe_toNNReal y hy).symm),
          fun hs ↦ by rw [hs, Real.coe_toNNReal y hy]⟩, measure_singleton]
    · rw [show ((fun x : ℝ≥0 ↦ (x, y)) ⁻¹' {p : ℝ≥0 × ℝ | (p.1 : ℝ) = p.2}) = ∅ by
        ext s; simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun hs ↦ hy (hs ▸ NNReal.coe_nonneg _), measure_empty]
  · rw [show Prod.mk ω ⁻¹' B = ∅ by
      ext δ; simp only [B, mem_preimage, mem_ofPred_eq, clusterTree, clusterType,
        mem_empty_iff_false, iff_false]
      exact fun ⟨hu₁, hu₂, htw, htu₁, _⟩ ↦ hω ⟨hu₁, hu₂, htw, htu₁⟩, measure_empty]

private lemma ae_ne_clusterBirthDate_of_not_prefix {M : Type*} [Fintype M]
    {h : M → M → ℝ≥0 → ℝ≥0} (hfin : ∀ m₁ m₂ : M, hawkesL1NormENN h m₁ m₂ < ⊤)
    (m₀ : M) (t₀ : ℝ) {u₁ u₂ : List ℕ} (hnot : ¬ u₁ <+: u₂) :
    ∀ᵐ γ ∂poissonClusterMeasure h,
      u₁ ∈ clusterTree m₀ γ → u₂ ∈ clusterTree m₀ γ →
        clusterBirthDate m₀ t₀ γ u₁ ≠ clusterBirthDate m₀ t₀ γ u₂ := by
  have hu₁_ne : u₁ ≠ [] := fun hnil ↦ hnot (hnil ▸ List.nil_prefix)
  let w := u₁.dropLast
  let i := u₁.getLast hu₁_ne
  have hu₁_eq : w ++ [i] = u₁ := List.dropLast_append_getLast hu₁_ne
  suffices hpair : ∀ m₁ m₂ : M,
      poissonClusterMeasure h
        {γ | u₁ ∈ clusterTree m₀ γ ∧ u₂ ∈ clusterTree m₀ γ ∧
          clusterType m₀ γ w = m₁ ∧ clusterType m₀ γ u₁ = m₂ ∧
          clusterBirthDate m₀ t₀ γ u₁ = clusterBirthDate m₀ t₀ γ u₂} = 0 by
    rw [ae_iff]
    refine measure_mono_null
      (t := ⋃ m₁ : M, ⋃ m₂ : M,
        {γ | u₁ ∈ clusterTree m₀ γ ∧ u₂ ∈ clusterTree m₀ γ ∧
          clusterType m₀ γ w = m₁ ∧ clusterType m₀ γ u₁ = m₂ ∧
          clusterBirthDate m₀ t₀ γ u₁ = clusterBirthDate m₀ t₀ γ u₂}) (fun γ hγ ↦ ?_)
      (measure_iUnion_null fun m₁ ↦ measure_iUnion_null fun m₂ ↦ hpair m₁ m₂)
    simp only [mem_ofPred_eq] at hγ; push Not at hγ
    rcases hγ with ⟨hu₁, hu₂, heq⟩
    exact mem_iUnion.mpr ⟨clusterType m₀ γ w, mem_iUnion.mpr
      ⟨clusterType m₀ γ u₁, hu₁, hu₂, rfl, rfl, heq⟩⟩
  intro m₁ m₂
  by_cases hpos : 0 < hawkesL1NormENN h m₁ m₂
  · exact measure_collision_eq_zero_of_pos m₀ t₀ hu₁_eq hnot hpos (hfin m₁ m₂)
  · have hzero : hawkesL1NormENN h m₁ m₂ = 0 := le_antisymm (not_lt.mp hpos) bot_le
    have hH0 : hawkesMatrix h m₁ m₂ = 0 := by rw [hawkesMatrix_apply, hzero, ENNReal.toReal_zero]
    have hsub : {γ : ClusterSample M |
        u₁ ∈ clusterTree m₀ γ ∧ u₂ ∈ clusterTree m₀ γ ∧
          clusterType m₀ γ w = m₁ ∧ clusterType m₀ γ u₁ = m₂ ∧
          clusterBirthDate m₀ t₀ γ u₁ = clusterBirthDate m₀ t₀ γ u₂} ⊆
        {γ : ClusterSample M | γ.1 w m₁ m₂ ≠ 0} := by
      rintro γ ⟨hu₁, _, htw, htu₁, _⟩ hcnt0
      have hw : w ∈ clusterTree m₀ γ := clusterTree_prefix m₀ γ ⟨[i], hu₁_eq⟩ hu₁
      have hcnt := ulamHarrisChildCount_clusterTree m₀ γ hw m₂
      rw [htw, hcnt0, ulamHarrisChildCount_def] at hcnt
      have hfin_child : {j : ℕ | w ++ [j] ∈ clusterTree m₀ γ ∧
          clusterType m₀ γ (w ++ [j]) = m₂}.Finite :=
        (Set.finite_lt_nat (∑ m : M, γ.1 w (clusterType m₀ γ w) m)).subset fun j ⟨hj, _⟩ ↦
          ((mem_clusterTree_snoc_iff m₀ γ w j).mp hj).2
      exact ((Set.ncard_pos hfin_child).mpr ⟨i, by rwa [hu₁_eq], by rwa [hu₁_eq]⟩).ne' hcnt
    refine measure_mono_null hsub ?_
    have hm_cnt : Measurable fun γ : ClusterSample M ↦ γ.1 w m₁ m₂ :=
      (measurable_pi_apply m₂).comp ((measurable_pi_apply m₁).comp
        ((measurable_pi_apply w).comp measurable_fst))
    have hlaw_cnt : (poissonClusterMeasure h).map (fun γ : ClusterSample M ↦ γ.1 w m₁ m₂) =
        poissonMeasure 0 := by
      change Measure.map ((fun f : M → ℕ ↦ f m₂) ∘ (fun g : M → M → ℕ ↦ g m₁) ∘
        (fun ω : PoissonGWSample M ↦ ω w) ∘ Prod.fst) (poissonClusterMeasure h) = _
      rw [← Measure.map_map (measurable_pi_apply m₂)
          ((measurable_pi_apply m₁).comp ((measurable_pi_apply w).comp measurable_fst)),
        ← Measure.map_map (measurable_pi_apply m₁)
          ((measurable_pi_apply w).comp measurable_fst),
        ← Measure.map_map (measurable_pi_apply w) measurable_fst,
        poissonClusterMeasure_def, measurePreserving_fst.map_eq,
        poissonGWMeasure_def, Measure.infinitePi_map_eval,
        (measurePreserving_eval _ m₁).map_eq,
        (measurePreserving_eval _ m₂).map_eq, hH0, Real.toNNReal_zero]
    rw [show {γ : ClusterSample M | γ.1 w m₁ m₂ ≠ 0} =
        (fun γ : ClusterSample M ↦ γ.1 w m₁ m₂) ⁻¹' ({0}ᶜ : Set ℕ) from rfl,
      ← Measure.map_apply hm_cnt (measurableSet_singleton 0).compl, hlaw_cnt,
      poissonMeasure_zero, Measure.dirac_apply' 0 (measurableSet_singleton 0).compl]
    simp

/-- When all kernel `L¹` norms are finite (`∀ m₁ m₂, hawkesL1NormENN h m₁ m₂ < ⊤`),
`clusterBirthDate m₀ t₀ γ` is `poissonClusterMeasure h`-almost surely injective on
`clusterTree m₀ γ`. -/
theorem ae_injOn_clusterBirthDate {M : Type*} [Fintype M] {h : M → M → ℝ≥0 → ℝ≥0}
    (hfin : ∀ m₁ m₂ : M, hawkesL1NormENN h m₁ m₂ < ⊤) (m₀ : M) (t₀ : ℝ) :
    ∀ᵐ γ ∂poissonClusterMeasure h, Set.InjOn (clusterBirthDate m₀ t₀ γ) (clusterTree m₀ γ) := by
  have hall : ∀ p : List ℕ × List ℕ, ∀ᵐ γ ∂poissonClusterMeasure h,
      p.1 ∈ clusterTree m₀ γ → p.2 ∈ clusterTree m₀ γ →
        clusterBirthDate m₀ t₀ γ p.1 = clusterBirthDate m₀ t₀ γ p.2 → p.1 = p.2 := by
    rintro ⟨u₁, u₂⟩
    by_cases heq : u₁ = u₂
    · exact Eventually.of_forall fun _ _ _ _ ↦ heq
    · have hnot : ¬ u₁ <+: u₂ ∨ ¬ u₂ <+: u₁ := by
        by_contra hboth; push Not at hboth
        exact heq (hboth.1.eq_of_length (le_antisymm hboth.1.length_le hboth.2.length_le))
      rcases hnot with h1 | h2
      · filter_upwards [ae_ne_clusterBirthDate_of_not_prefix hfin m₀ t₀ h1] with γ hγ hu₁ hu₂ hbd
        exact False.elim (hγ hu₁ hu₂ hbd)
      · filter_upwards [ae_ne_clusterBirthDate_of_not_prefix hfin m₀ t₀ h2] with γ hγ hu₁ hu₂ hbd
        exact False.elim (hγ hu₂ hu₁ hbd.symm)
  filter_upwards [ae_all_iff.mpr hall] with γ hγ u₁ hu₁ u₂ hu₂ hbd
  exact hγ (u₁, u₂) hu₁ hu₂ hbd

/-- Subtree shift of a canonical cluster sample at the `i`-th child `[i]` of the root. -/
def clusterSubtreeSample {M : Type*} (i : ℕ) (γ : ClusterSample M) : ClusterSample M :=
  (fun w ↦ γ.1 ([i] ++ w), fun w ↦ γ.2 ([i] ++ w))

theorem clusterSubtreeSample_def {M : Type*} (i : ℕ) (γ : ClusterSample M) :
    clusterSubtreeSample i γ = (fun w ↦ γ.1 ([i] ++ w), fun w ↦ γ.2 ([i] ++ w)) := rfl

@[simp, grind =]
theorem clusterSubtreeSample_fst {M : Type*} (i : ℕ) (γ : ClusterSample M) (w : List ℕ) :
    (clusterSubtreeSample i γ).1 w = γ.1 ([i] ++ w) := rfl

@[simp, grind =]
theorem clusterSubtreeSample_snd {M : Type*} (i : ℕ) (γ : ClusterSample M) (w : List ℕ) :
    (clusterSubtreeSample i γ).2 w = γ.2 ([i] ++ w) := rfl

/-- Measurability of `clusterSubtreeSample i`. -/
@[fun_prop]
theorem measurable_clusterSubtreeSample {M : Type*} (i : ℕ) :
    Measurable (clusterSubtreeSample (M := M) i) :=
  (measurable_pi_iff.mpr fun w ↦ (measurable_pi_apply ([i] ++ w)).comp measurable_fst).prodMk
    (measurable_pi_iff.mpr fun w ↦ (measurable_pi_apply ([i] ++ w)).comp measurable_snd)

/-- Each subtree shift `clusterSubtreeSample i` preserves `poissonClusterMeasure h`. -/
theorem measurePreserving_clusterSubtreeSample {M : Type*} [Fintype M]
    (h : M → M → ℝ≥0 → ℝ≥0) (i : ℕ) :
    MeasurePreserving (clusterSubtreeSample i) (poissonClusterMeasure h)
      (poissonClusterMeasure h) := by
  let μ₁ : Measure (M → M → ℕ) := Measure.pi fun m₁ : M ↦ Measure.pi fun m₂ : M ↦
    poissonMeasure (Real.toNNReal (hawkesMatrix h m₁ m₂))
  let μ₂ : Measure (M → M → ℝ≥0) := Measure.pi fun m₁ : M ↦ Measure.pi fun m₂ : M ↦
    delayMeasure h m₁ m₂
  let e := MeasurableEquiv.arrowProdEquivProdArrow (M → M → ℕ) (M → M → ℝ≥0) (List ℕ)
  have hmp_e : MeasurePreserving e
      (Measure.infinitePi fun _ : List ℕ ↦ μ₁.prod μ₂) (poissonClusterMeasure h) := by
    simpa [poissonClusterMeasure_def, poissonGWMeasure_def, μ₁, μ₂] using
      measurePreserving_arrowProdEquivProdArrow_infinitePi (fun _ : List ℕ ↦ μ₁)
        (fun _ : List ℕ ↦ μ₂)
  have hmp_shift : MeasurePreserving (fun (z : List ℕ → (M → M → ℕ) × (M → M → ℝ≥0)) w ↦
      z ([i] ++ w))
      (Measure.infinitePi fun _ : List ℕ ↦ μ₁.prod μ₂)
      (Measure.infinitePi fun _ : List ℕ ↦ μ₁.prod μ₂) :=
    ⟨measurable_pi_iff.mpr fun w ↦ measurable_pi_apply ([i] ++ w),
      Measure.map_infinitePi_infinitePi_of_inj List.cons_injective⟩
  have hcomp : clusterSubtreeSample i = e ∘ (fun z w ↦ z ([i] ++ w)) ∘ e.symm := by
    ext γ w <;> rfl
  rw [hcomp]
  exact hmp_e.comp (hmp_shift.comp hmp_e.symm)

/-- Under `poissonClusterMeasure h`, the root-child subtree shifts
`(clusterSubtreeSample i)_{i : ℕ}` are mutually independent. -/
theorem iIndepFun_clusterSubtreeSample {M : Type*} [Fintype M] (h : M → M → ℝ≥0 → ℝ≥0) :
    iIndepFun (clusterSubtreeSample (M := M)) (poissonClusterMeasure h) := by
  let μ₁ : Measure (M → M → ℕ) := Measure.pi fun m₁ : M ↦ Measure.pi fun m₂ : M ↦
    poissonMeasure (Real.toNNReal (hawkesMatrix h m₁ m₂))
  let μ₂ : Measure (M → M → ℝ≥0) := Measure.pi fun m₁ : M ↦ Measure.pi fun m₂ : M ↦
    delayMeasure h m₁ m₂
  let P_inf := Measure.infinitePi fun _ : List ℕ ↦ μ₁.prod μ₂
  let e := MeasurableEquiv.arrowProdEquivProdArrow (M → M → ℕ) (M → M → ℝ≥0) (List ℕ)
  have hmp_e : MeasurePreserving e P_inf (poissonClusterMeasure h) := by
    simpa [poissonClusterMeasure_def, poissonGWMeasure_def, P_inf, μ₁, μ₂] using
      measurePreserving_arrowProdEquivProdArrow_infinitePi (fun _ : List ℕ ↦ μ₁)
        (fun _ : List ℕ ↦ μ₂)
  have hinj : Function.Injective (fun p : ℕ × List ℕ ↦ [p.1] ++ p.2) := by
    rintro ⟨i₁, w₁⟩ ⟨i₂, w₂⟩ hEq
    simp only [List.singleton_append, List.cons.injEq] at hEq
    exact Prod.ext hEq.1 hEq.2
  let ψ : (List ℕ → (M → M → ℕ) × (M → M → ℝ≥0)) →
      (ℕ → List ℕ → (M → M → ℕ) × (M → M → ℝ≥0)) := fun z i w ↦ z ([i] ++ w)
  have hm_ψi : ∀ i : ℕ, Measurable fun z : List ℕ → (M → M → ℕ) × (M → M → ℝ≥0) ↦ ψ z i :=
    fun i ↦ measurable_pi_iff.mpr fun w ↦ measurable_pi_apply ([i] ++ w)
  have hmap_ψ : P_inf.map ψ = Measure.infinitePi fun _ : ℕ ↦ P_inf := by
    have hcomp : ψ = (MeasurableEquiv.curry ℕ (List ℕ) ((M → M → ℕ) × (M → M → ℝ≥0))) ∘
        fun z (p : ℕ × List ℕ) ↦ z ([p.1] ++ p.2) := rfl
    rw [hcomp, ← Measure.map_map (MeasurableEquiv.curry _ _ _).measurable
      (measurable_pi_iff.mpr fun p ↦ measurable_pi_apply ([p.1] ++ p.2)),
      Measure.map_infinitePi_infinitePi_of_inj hinj]
    exact Measure.infinitePi_map_curry (fun _ _ ↦ μ₁.prod μ₂)
  have hind_ψ : iIndepFun (fun i z ↦ ψ z i) P_inf := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm_ψi]
    have hmarg : (fun i : ℕ ↦ P_inf.map (fun z ↦ ψ z i)) = fun _ : ℕ ↦ P_inf :=
      funext fun _ ↦ Measure.map_infinitePi_infinitePi_of_inj List.cons_injective
    rw [hmarg]
    exact hmap_ψ
  have hind_e := hind_ψ.comp (fun _ ↦ e) (fun _ ↦ e.measurable)
  have hm_eψ : ∀ i : ℕ, Measurable (e ∘ fun z ↦ ψ z i) := fun i ↦ e.measurable.comp (hm_ψi i)
  have heq_map := (iIndepFun_iff_map_fun_eq_infinitePi_map hm_eψ).mp hind_e
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map measurable_clusterSubtreeSample]
  have hcomp_all : (fun (γ : ClusterSample M) (i : ℕ) ↦ clusterSubtreeSample i γ) =
      (fun z (i : ℕ) ↦ (e ∘ fun z' ↦ ψ z' i) z) ∘ e.symm := by
    ext γ i w <;> rfl
  have hcomp_i : ∀ i : ℕ, clusterSubtreeSample i = (e ∘ fun z' ↦ ψ z' i) ∘ e.symm := by
    intro i; ext γ w <;> rfl
  rw [hcomp_all, ← Measure.map_map (measurable_pi_iff.mpr hm_eψ) e.symm.measurable,
    hmp_e.symm.map_eq, heq_map]
  congr 1; ext i
  rw [hcomp_i i, ← Measure.map_map (hm_eψ i) e.symm.measurable, hmp_e.symm.map_eq]

/-- Root-pruned subtree shift zeroing the unused root delay coordinate `w = []` so that subtree
birth dates are independent of both `γ.1 []` and `(γ.2 [j])_{j : ℕ}`. -/
def clusterSubtreePruned {M : Type*} (i : ℕ) (γ : ClusterSample M) : ClusterSample M :=
  (fun w ↦ γ.1 ([i] ++ w), fun w ↦ if w = [] then 0 else γ.2 ([i] ++ w))

@[simp]
theorem clusterTree_clusterSubtreePruned {M : Type*} [Fintype M] (m₀ : M) (i : ℕ)
    (γ : ClusterSample M) :
    clusterTree m₀ (clusterSubtreePruned i γ) = clusterTree m₀ (clusterSubtreeSample i γ) := rfl

@[simp]
theorem clusterType_clusterSubtreePruned {M : Type*} [Fintype M] (m₀ : M) (i : ℕ)
    (γ : ClusterSample M) :
    clusterType m₀ (clusterSubtreePruned i γ) = clusterType m₀ (clusterSubtreeSample i γ) := rfl

@[simp]
theorem clusterBirthDate_clusterSubtreePruned {M : Type*} [Fintype M] (m₀ : M) (t₀ : ℝ) (i : ℕ)
    (γ : ClusterSample M) (u : List ℕ) :
    clusterBirthDate m₀ t₀ (clusterSubtreePruned i γ) u =
      clusterBirthDate m₀ t₀ (clusterSubtreeSample i γ) u :=
  clusterBirthDate_congr_prefix m₀ t₀ rfl fun v hv _ ↦ by simp [clusterSubtreePruned, hv]

/-- The type of the `i`-th root child `[i]` depends on `γ` only through the root offspring vector
`γ.1 [] m₀`. -/
theorem clusterType_singleton_congr {M : Type*} [Fintype M] (m₀ : M)
    {γ₁ γ₂ : ClusterSample M} (h : γ₁.1 [] m₀ = γ₂.1 [] m₀) (i : ℕ) :
    clusterType m₀ γ₁ [i] = clusterType m₀ γ₂ [i] :=
  canonicalGWType_singleton_congr m₀ h i

/-- Subtree-shift membership characterization on `ClusterSample M`. -/
theorem mem_clusterTree_cons_iff {M : Type*} [Fintype M] (m₀ : M) (γ : ClusterSample M) (i : ℕ)
    (w : List ℕ) :
    [i] ++ w ∈ clusterTree m₀ γ ↔
      i < ∑ m : M, γ.1 [] m₀ m ∧
        w ∈ clusterTree (clusterType m₀ γ [i]) (clusterSubtreePruned i γ) := by
  have hi : [i] ∈ clusterTree m₀ γ ↔ i < ∑ m : M, γ.1 [] m₀ m := by
    simpa using mem_clusterTree_snoc_iff m₀ γ [] i
  rw [clusterTree_def, mem_canonicalGWTree_cons_iff, ← clusterTree_def, hi]
  rfl

/-- Subtree-shift type preservation on `ClusterSample M`. -/
theorem clusterType_cons_of_mem {M : Type*} [Fintype M] (m₀ : M) (γ : ClusterSample M) {i : ℕ}
    {w : List ℕ} (hmem : [i] ++ w ∈ clusterTree m₀ γ) :
    clusterType m₀ γ ([i] ++ w) =
      clusterType (clusterType m₀ γ [i]) (clusterSubtreePruned i γ) w :=
  canonicalGWType_cons_of_mem m₀ γ.1 hmem

/-- Subtree-shift birth-date formula on `ClusterSample M`: whenever `[i] ++ w ∈ clusterTree m₀ γ`,
its birth date equals the birth date of `w` in the `i`-th pruned root-child subtree rooted at
`(clusterType m₀ γ [i], t₀ + γ.2 [i] m₀ (clusterType m₀ γ [i]))`. -/
theorem clusterBirthDate_cons_of_mem {M : Type*} [Fintype M] (m₀ : M) (t₀ : ℝ)
    (γ : ClusterSample M) {i : ℕ} {w : List ℕ} (hmem : [i] ++ w ∈ clusterTree m₀ γ) :
    clusterBirthDate m₀ t₀ γ ([i] ++ w) =
      clusterBirthDate (clusterType m₀ γ [i])
        (t₀ + (γ.2 [i] m₀ (clusterType m₀ γ [i]) : ℝ)) (clusterSubtreePruned i γ) w := by
  induction w using List.reverseRecOn with
  | nil =>
    have h1 := clusterBirthDate_snoc m₀ t₀ γ [] i
    simpa using h1
  | append_singleton v j ih =>
    rw [← List.append_assoc] at hmem ⊢
    have hv_mem : [i] ++ v ∈ clusterTree m₀ γ :=
      clusterTree_prefix m₀ γ (List.prefix_append ([i] ++ v) [j]) hmem
    rw [clusterBirthDate_snoc, clusterBirthDate_snoc, ih hv_mem,
      clusterType_cons_of_mem m₀ γ hv_mem,
      show [i] ++ v ++ [j] = [i] ++ (v ++ [j]) by rw [List.append_assoc],
      clusterType_cons_of_mem m₀ γ (by rwa [← List.append_assoc])]
    simp [clusterSubtreePruned]

/-- Under `poissonClusterMeasure h`, `(γ.1 [], fun j : ℕ ↦ γ.2 [j])` is independent of the entire
family of pruned root-child subtrees `fun i : ℕ ↦ clusterSubtreePruned i γ`. -/
theorem indepFun_root_clusterSubtreePruned {M : Type*} [Fintype M] (h : M → M → ℝ≥0 → ℝ≥0) :
    IndepFun (fun γ : ClusterSample M ↦ (γ.1 [], fun j : ℕ ↦ γ.2 [j]))
      (fun γ (i : ℕ) ↦ clusterSubtreePruned i γ) (poissonClusterMeasure h) := by
  let μ₁ : Measure (M → M → ℕ) := Measure.pi fun m₁ : M ↦ Measure.pi fun m₂ : M ↦
    poissonMeasure (Real.toNNReal (hawkesMatrix h m₁ m₂))
  let μ₂ : Measure (M → M → ℝ≥0) := Measure.pi fun m₁ : M ↦ Measure.pi fun m₂ : M ↦
    delayMeasure h m₁ m₂
  let S₁ : Set (List ℕ) := {[]}
  let T₁ : Set (List ℕ) := {[]}ᶜ
  let S₂ : Set (List ℕ) := {w | w.length ≤ 1}
  let T₂ : Set (List ℕ) := {w | w.length ≤ 1}ᶜ
  let domST : ClusterSample M →
      ((S₁ → M → M → ℕ) × (S₂ → M → M → ℝ≥0)) × ((T₁ → M → M → ℕ) × (T₂ → M → M → ℝ≥0)) :=
    fun γ ↦ ((S₁.domRestrict γ.1, S₂.domRestrict γ.2), (T₁.domRestrict γ.1, T₂.domRestrict γ.2))
  have hind_dom : IndepFun (fun γ ↦ (domST γ).1) (fun γ ↦ (domST γ).2)
      (poissonClusterMeasure h) := by
    have hmap₁ := infinitePi_map_pair_domRestrict (fun _ : List ℕ ↦ μ₁)
      (disjoint_compl_right : Disjoint S₁ T₁)
    have hmap₂ := infinitePi_map_pair_domRestrict (fun _ : List ℕ ↦ μ₂)
      (disjoint_compl_right : Disjoint S₂ T₂)
    have hmp_swap : MeasurePreserving
        (fun p : ((S₁ → M → M → ℕ) × (T₁ → M → M → ℕ)) ×
            ((S₂ → M → M → ℝ≥0) × (T₂ → M → M → ℝ≥0)) ↦
          ((p.1.1, p.2.1), (p.1.2, p.2.2)))
        (((Measure.infinitePi fun _ : S₁ ↦ μ₁).prod (Measure.infinitePi fun _ : T₁ ↦ μ₁)).prod
          ((Measure.infinitePi fun _ : S₂ ↦ μ₂).prod (Measure.infinitePi fun _ : T₂ ↦ μ₂)))
        (((Measure.infinitePi fun _ : S₁ ↦ μ₁).prod (Measure.infinitePi fun _ : S₂ ↦ μ₂)).prod
          ((Measure.infinitePi fun _ : T₁ ↦ μ₁).prod (Measure.infinitePi fun _ : T₂ ↦ μ₂))) :=
      let ν₁ := Measure.infinitePi fun _ : S₁ ↦ μ₁
      let ν₂ := Measure.infinitePi fun _ : T₁ ↦ μ₁
      let ν₃ := Measure.infinitePi fun _ : S₂ ↦ μ₂
      let ν₄ := Measure.infinitePi fun _ : T₂ ↦ μ₂
      ((((measurePreserving_prodAssoc ν₁ ν₃ (ν₂.prod ν₄)).symm.comp
        ((MeasurePreserving.id ν₁).prod (measurePreserving_prodAssoc ν₃ ν₂ ν₄))).comp
        ((MeasurePreserving.id ν₁).prod
          ((Measure.measurePreserving_swap (μ := ν₂) (ν := ν₃)).prod
            (MeasurePreserving.id ν₄)))).comp
        ((MeasurePreserving.id ν₁).prod (measurePreserving_prodAssoc ν₂ ν₃ ν₄).symm)).comp
        (measurePreserving_prodAssoc ν₁ ν₂ (ν₃.prod ν₄))
    have hprod_all : (poissonClusterMeasure h).map domST =
        ((Measure.infinitePi fun _ : S₁ ↦ μ₁).prod (Measure.infinitePi fun _ : S₂ ↦ μ₂)).prod
          ((Measure.infinitePi fun _ : T₁ ↦ μ₁).prod (Measure.infinitePi fun _ : T₂ ↦ μ₂)) := by
      let swapFun : ((S₁ → M → M → ℕ) × (T₁ → M → M → ℕ)) ×
            ((S₂ → M → M → ℝ≥0) × (T₂ → M → M → ℝ≥0)) →
          ((S₁ → M → M → ℕ) × (S₂ → M → M → ℝ≥0)) ×
            ((T₁ → M → M → ℕ) × (T₂ → M → M → ℝ≥0)) :=
        fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
      have hcomp : domST = swapFun ∘ Prod.map
          (fun ω ↦ (S₁.domRestrict ω, T₁.domRestrict ω))
          (fun δ ↦ (S₂.domRestrict δ, T₂.domRestrict δ)) := rfl
      rw [hcomp, ← Measure.map_map hmp_swap.measurable
        (((Set.measurable_restrict S₁).prodMk (Set.measurable_restrict T₁)).prodMap
          ((Set.measurable_restrict S₂).prodMk (Set.measurable_restrict T₂))),
        poissonClusterMeasure_def, poissonGWMeasure_def,
        ← Measure.map_prod_map _ _
          ((Set.measurable_restrict S₁).prodMk (Set.measurable_restrict T₁))
          ((Set.measurable_restrict S₂).prodMk (Set.measurable_restrict T₂)),
        hmap₁, hmap₂]
      exact hmp_swap.map_eq
    have hm_dom : Measurable domST :=
      ((Set.measurable_restrict S₁ |>.comp measurable_fst).prodMk
        (Set.measurable_restrict S₂ |>.comp measurable_snd)).prodMk
        ((Set.measurable_restrict T₁ |>.comp measurable_fst).prodMk
          (Set.measurable_restrict T₂ |>.comp measurable_snd))
    refine (indepFun_iff_map_prod_eq_prod_map_map
      (measurable_fst.comp hm_dom).aemeasurable
      (measurable_snd.comp hm_dom).aemeasurable).mpr ?_
    have h1 : (poissonClusterMeasure h).map (fun ω ↦ ((Prod.fst ∘ domST) ω, (Prod.snd ∘ domST) ω)) =
        (poissonClusterMeasure h).map domST := rfl
    have h2 : (poissonClusterMeasure h).map (Prod.fst ∘ domST) =
        ((Measure.infinitePi fun _ : S₁ ↦ μ₁).prod (Measure.infinitePi fun _ : S₂ ↦ μ₂)) := by
      rw [← Measure.map_map measurable_fst hm_dom, hprod_all, measurePreserving_fst.map_eq]
    have h3 : (poissonClusterMeasure h).map (Prod.snd ∘ domST) =
        ((Measure.infinitePi fun _ : T₁ ↦ μ₁).prod (Measure.infinitePi fun _ : T₂ ↦ μ₂)) := by
      rw [← Measure.map_map measurable_snd hm_dom, hprod_all, measurePreserving_snd.map_eq]
    rw [h1, hprod_all, h2, h3]
  let φ : (S₁ → M → M → ℕ) × (S₂ → M → M → ℝ≥0) → (M → M → ℕ) × (ℕ → M → M → ℝ≥0) :=
    fun p ↦ (p.1 ⟨[], mem_singleton []⟩, fun j ↦ p.2 ⟨[j], by simp [S₂]⟩)
  let ψ : (T₁ → M → M → ℕ) × (T₂ → M → M → ℝ≥0) → (ℕ → ClusterSample M) :=
    fun q i ↦ (fun w ↦ q.1 ⟨[i] ++ w, by simp [T₁]⟩,
      fun w ↦ if hw : w = [] then 0 else q.2 ⟨[i] ++ w, by
        simp only [T₂, mem_compl_iff, mem_ofPred_eq, List.length_append, List.length_singleton]
        have hpos : 0 < w.length := List.length_pos_iff.mpr hw; omega⟩)
  have hm_φ : Measurable φ :=
    ((measurable_pi_apply _).comp measurable_fst).prodMk
      (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).comp measurable_snd)
  have hm_ψ : Measurable ψ :=
    measurable_pi_iff.mpr fun _ ↦
      (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).comp measurable_fst).prodMk
        (measurable_pi_iff.mpr fun w ↦ by
          by_cases hw : w = []
          · simp only [hw, dite_true]; exact measurable_const
          · simp only [hw, dite_false]; exact (measurable_pi_apply _).comp measurable_snd)
  simpa [Function.comp_def, φ, ψ, domST, clusterSubtreePruned] using hind_dom.comp hm_φ hm_ψ

end CanonicalCluster

end Papers.arxiv_2505_15253
