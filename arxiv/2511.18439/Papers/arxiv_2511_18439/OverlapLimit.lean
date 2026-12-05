module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Debapratim Banerjee and Debabrata Jana, "Overlap distribution of spherical spin glass models with
general eigenvalue distribution of the interaction matrix", arXiv:2511.18439 (source dated
2025-11-23; September 2025 manuscript), https://arxiv.org/abs/2511.18439. Original paper copyright
(c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2511_18439.OverlapContinuity

/-!
# Limiting Overlap Distribution (Theorem 2) and Full Replica Symmetry Breaking

This module proves Theorem 2 (`\label{thm:over}`, lines 189–203 & 315–392) and the full replica
symmetry breaking (`\label{def:replica}`, line 203) consequence for spherical spin glass models with
two-spike semicircular rigidity (`arXiv:2511.18439`).

## Main declarations

- `Papers.arxiv_2511_18439.nullSingletonClass_tiltedBetaLaw`,
  `Papers.arxiv_2511_18439.nullSingletonClass_limitingOverlapLaw`:
  atomlessness (`NullSingletonClass`) of `tiltedBetaLaw r₀ a` (`0 < r₀`) and of the limiting
  two-spike overlap distribution `limitingOverlapLaw β J c` (`1 < J`, `1 < β * J`).
- `Papers.arxiv_2511_18439.tendsto_overlapLaw_of_hasTwoSpikeSemicircleRigidity`,
  `Papers.arxiv_2511_18439.ae_tendsto_overlapLaw`:
  Theorem 2 (`\label{thm:over}`, lines 189–203): weak convergence of `overlapLaw (X n) β` to
  `limitingOverlapLaw β J c` as `n → ∞` pathwise under `HasTwoSpikeSemicircleRigidity X J c`
  and almost surely for random interaction matrices.
- `Papers.arxiv_2511_18439.isFullRSB_of_hasTwoSpikeSemicircleRigidity`,
  `Papers.arxiv_2511_18439.ae_isFullRSB`:
  full replica symmetry breaking (`IsFullRSB`) of the overlap distribution sequence.

## Source correspondence

`maintex.tex` (`arXiv:2511.18439`):
- Section 3 (`Theorem 2`, lines 189–203):
  `tendsto_overlapLaw_of_hasTwoSpikeSemicircleRigidity`, `ae_tendsto_overlapLaw`,
  `isFullRSB_of_hasTwoSpikeSemicircleRigidity`, `ae_isFullRSB`.
- Section 4 (`Proof of Theorem 2`, `\label{eq:densityfinale}`–`\label{eq:rv}`, lines 315–392):
  `nullSingletonClass_tiltedBetaLaw`, `nullSingletonClass_limitingOverlapLaw`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped BoundedContinuousFunction ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2511_18439


section OverlapConvergence

private def spikeDirichletGoodSet (m K : ℕ) (hK : 0 < K)
    (rHat : Fin (K + 1) → ℝ) (epsTilde : ℝ) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  {d | (∀ l : Fin (m + 1), 0 ≤ d l) ∧ ∑ l : Fin (m + 1), d l = 1 ∧
    |d 0 - rHat 0| ≤ epsTilde ∧
    ∀ i : Fin K,
      |(∑ r with spikeBlockAssign (m + 2) K hK r = i, d r.succ) - rHat i.succ| ≤ epsTilde}

private lemma measurableSet_spikeDirichletGoodSet (m K : ℕ) (hK : 0 < K)
    (rHat : Fin (K + 1) → ℝ) (epsTilde : ℝ) :
    MeasurableSet (spikeDirichletGoodSet m K hK rHat epsTilde) := by
  have hcoord : ∀ l : Fin (m + 1),
      Measurable fun d : EuclideanSpace ℝ (Fin (m + 1)) ↦ d l := by
    intro l
    have heq : (fun d : EuclideanSpace ℝ (Fin (m + 1)) ↦ d l) =
        fun d ↦ ⟪d, EuclideanSpace.single l 1⟫_ℝ := by
      funext d; simp
    rw [heq]
    fun_prop
  have hD_eq : spikeDirichletGoodSet m K hK rHat epsTilde =
      ((⋂ l : Fin (m + 1), {d | 0 ≤ d l}) ∩ {d | ∑ l : Fin (m + 1), d l = 1}) ∩
      ({d | |d 0 - rHat 0| ≤ epsTilde} ∩
        ⋂ i : Fin K,
          {d | |(∑ r with spikeBlockAssign (m + 2) K hK r = i, d r.succ) - rHat i.succ| ≤
            epsTilde}) := by
    ext d
    simp [spikeDirichletGoodSet, and_assoc]
  rw [hD_eq]
  refine ((MeasurableSet.iInter fun l ↦ measurableSet_le measurable_const (hcoord l)).inter
    (measurableSet_eq_fun (Finset.measurable_sum _ fun l _ ↦ hcoord l) measurable_const)).inter ?_
  refine (measurableSet_le ((hcoord 0).sub measurable_const).norm measurable_const).inter ?_
  refine MeasurableSet.iInter fun i ↦ measurableSet_le ?_ measurable_const
  exact ((Finset.measurable_sum (Finset.univ.filter fun r : Fin m ↦
    spikeBlockAssign (m + 2) K hK r = i) fun r _ ↦ hcoord r.succ).sub measurable_const).norm

private lemma mem_spikeDirichletGoodSet_iff_sphereOfRadBetaDir (m K : ℕ) (hK : 0 < K)
    (rHat : Fin (K + 1) → ℝ) (epsTilde : ℝ)
    (d : EuclideanSpace ℝ (Fin (m + 1))) (u : ℝ) (ζ : Fin (m + 2) → ℝ)
    (hd_nonneg : ∀ l : Fin (m + 1), 0 ≤ d l) (hd_sum : ∑ l : Fin (m + 1), d l = 1)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hζ : ∀ j, ζ j = 1 ∨ ζ j = -1) :
    d ∈ spikeDirichletGoodSet m K hK rHat epsTilde ↔ ∀ l : Fin (K + 1),
      |(∑ j with spikeBlockMap (m + 2) K hK j = l,
          (sphereOfRadBetaDir (ζ, u, d) j) ^ 2) - rHat l| ≤ epsTilde := by
  have hsq : ∀ j : Fin (m + 2),
      (sphereOfRadBetaDir (ζ, u, d) j) ^ 2 = recombineSpikeDirichlet u d j := by
    intro j
    rw [sphereOfRadBetaDir_apply, mul_pow]
    have hζ2 : (ζ j) ^ 2 = 1 := by rcases hζ j with h | h <;> simp [h]
    have hnonneg : 0 ≤ recombineSpikeDirichlet u d j := by
      refine Fin.cases ?_ (fun j' ↦ Fin.cases ?_ (fun r ↦ ?_) j') j
      · rw [recombineSpikeDirichlet_zero]
        exact mul_nonneg (sub_nonneg.mpr hu.2) (hd_nonneg 0)
      · have h1 : (0 : Fin (m + 1)).succ = 1 := rfl
        rw [h1, recombineSpikeDirichlet_one]
        exact mul_nonneg hu.1 (hd_nonneg 0)
      · have hr : r.succ.succ = ⟨r.val + 2, by omega⟩ := rfl
        rw [hr, recombineSpikeDirichlet_add_two]
        exact hd_nonneg _
    rw [hζ2, one_mul, Real.sq_sqrt hnonneg]
  have hsum0 : (∑ j with spikeBlockMap (m + 2) K hK j = 0,
      (sphereOfRadBetaDir (ζ, u, d) j) ^ 2) = d 0 := by
    simp_rw [hsq]
    rw [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have h0 : (0 : Fin (m + 2)) = ⟨0, by omega⟩ := rfl
    have h1 : Fin.succ (0 : Fin (m + 1)) = ⟨1, by omega⟩ := rfl
    have h1' : (Fin.succ (0 : Fin (m + 1)) : Fin (m + 2)) = 1 := rfl
    rw [h0, spikeBlockMap_zero (n := m + 2) hK (by omega),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ← h0, recombineSpikeDirichlet_zero,
      h1, spikeBlockMap_one (n := m + 2) hK (by omega),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ← h1, h1', recombineSpikeDirichlet_one]
    have htail0 : (∑ x : Fin m, if spikeBlockMap (m + 2) K hK x.succ.succ = 0 then
        recombineSpikeDirichlet u d x.succ.succ else 0) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hr : r.succ.succ = ⟨r.val + 2, by omega⟩ := rfl
      rw [hr, spikeBlockMap_add_two (n := m + 2) hK,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.succ_ne_zero _))]
    rw [htail0]
    ring
  have hsumi : ∀ i : Fin K,
      (∑ j with spikeBlockMap (m + 2) K hK j = i.succ,
        (sphereOfRadBetaDir (ζ, u, d) j) ^ 2) =
      ∑ r with spikeBlockAssign (m + 2) K hK r = i, d r.succ := by
    intro i
    simp_rw [hsq]
    rw [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have h0 : (0 : Fin (m + 2)) = ⟨0, by omega⟩ := rfl
    have h1 : Fin.succ (0 : Fin (m + 1)) = ⟨1, by omega⟩ := rfl
    have hne : ¬ ((0 : Fin (K + 1)) = i.succ) := fun h ↦ Fin.succ_ne_zero i h.symm
    rw [h0, spikeBlockMap_zero (n := m + 2) hK (by omega),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_add,
      h1, spikeBlockMap_one (n := m + 2) hK (by omega),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_add, Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr : r.succ.succ = ⟨r.val + 2, by omega⟩ := rfl
    rw [hr, spikeBlockMap_add_two (n := m + 2) hK, recombineSpikeDirichlet_add_two]
    simp only [Fin.succ_inj]
    rfl
  constructor
  · intro hd l
    refine Fin.cases ?_ (fun i ↦ ?_) l
    · rw [hsum0]; exact hd.2.2.1
    · rw [hsumi i]; exact hd.2.2.2 i
  · intro hall
    refine ⟨hd_nonneg, hd_sum, ?_, fun i ↦ ?_⟩
    · have h0 := hall 0; rwa [hsum0] at h0
    · have hi := hall i.succ; rwa [hsumi i] at hi

private lemma spikeDirichletGibbs_real_compl_spikeDirichletGoodSet_le (m K : ℕ) (hK : 0 < K)
    {lam : Fin (m + 2) → ℝ} {J c β epsTilde bound : ℝ} (rHat : Fin (K + 1) → ℝ)
    (hspikes : lam ⟨0, by omega⟩ = J + J⁻¹ ∧
      lam ⟨1, by omega⟩ = J + J⁻¹ - c / ((m + 2 : ℕ) : ℝ))
    (hcompl_le : (diagGibbsMeasure lam β).real
      (optimizerBlockNbhd (m + 2) K hK rHat epsTilde)ᶜ ≤ bound) :
    (spikeDirichletGibbs lam c β).real
      (spikeDirichletGoodSet m K hK rHat epsTilde)ᶜ ≤ bound := by
  let a : ℝ := c * β / 2
  let μG : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) :=
    diagGibbsMeasure lam β
  let A_n : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) :=
    optimizerBlockNbhd (m + 2) K hK rHat epsTilde
  have hA_meas : MeasurableSet A_n := measurableSet_optimizerBlockNbhd (m + 2) K hK rHat epsTilde
  let μdG : Measure (EuclideanSpace ℝ (Fin (m + 1))) := spikeDirichletGibbs lam c β
  let μu : Measure ℝ := betaMeasure (1 / 2) (1 / 2)
  let μζ : Measure (Fin (m + 2) → ℝ) := Measure.pi fun _ ↦ rademacherMeasure
  have _ : IsProbabilityMeasure μG := isProbabilityMeasure_diagGibbsMeasure (by omega) lam β
  have _ : IsProbabilityMeasure μdG := isProbabilityMeasure_spikeDirichletGibbs lam c β
  have _ : IsProbabilityMeasure μu := isProbabilityMeasureBeta (by norm_num) (by norm_num)
  have _ : IsProbabilityMeasure μζ := by dsimp [μζ]; infer_instance
  let D_good : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    spikeDirichletGoodSet m K hK rHat epsTilde
  have hD_meas : MeasurableSet D_good :=
    measurableSet_spikeDirichletGoodSet m K hK rHat epsTilde
  have hD_iff := mem_spikeDirichletGoodSet_iff_sphereOfRadBetaDir m K hK rHat epsTilde
  have hD_to_A : ∀ (d : EuclideanSpace ℝ (Fin (m + 1))) (u : ℝ) (ζ : Fin (m + 2) → ℝ),
      d ∈ D_good → u ∈ Set.Icc (0 : ℝ) 1 → (∀ j, ζ j = 1 ∨ ζ j = -1) →
      ∀ l : Fin (K + 1),
        |(∑ j with spikeBlockMap (m + 2) K hK j = l,
            (sphereOfRadBetaDir (ζ, u, d) j) ^ 2) - rHat l| ≤ epsTilde :=
    fun d u ζ hd hu hζ ↦ (hD_iff d u ζ hd.1 hd.2.1 hu hζ).mp hd
  let ind_out : (Fin (m + 2) → ℝ) → ℝ := fun x ↦
    if ∀ l : Fin (K + 1),
        |(∑ j with spikeBlockMap (m + 2) K hK j = l, (x j) ^ 2) - rHat l| ≤ epsTilde
    then 0 else 1
  have hind_meas : Measurable ind_out := by
    unfold ind_out
    refine Measurable.ite ?_ measurable_const measurable_const
    have hset_eq : {x : Fin (m + 2) → ℝ | ∀ l : Fin (K + 1),
          |(∑ j with spikeBlockMap (m + 2) K hK j = l, (x j) ^ 2) - rHat l| ≤ epsTilde} =
        ⋂ l : Fin (K + 1), {x : Fin (m + 2) → ℝ |
          |(∑ j with spikeBlockMap (m + 2) K hK j = l, (x j) ^ 2) - rHat l| ≤ epsTilde} := by
      ext x; simp
    rw [hset_eq]
    exact MeasurableSet.iInter fun l ↦ measurableSet_le (by fun_prop) measurable_const
  have hind_out_le_one : ∀ x : Fin (m + 2) → ℝ, |ind_out x| ≤ 1 := by
    intro x
    dsimp only [ind_out]
    split_ifs <;> norm_num
  have h1 := integral_diagGibbs_eq_spikeDirichletGibbs (β := β) hspikes.1 hspikes.2
    (ψ := ind_out) hind_meas 1 hind_out_le_one
  have hlhs_eq : (∫ σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1,
      ind_out (fun i ↦ σ.val.ofLp i) ∂μG) = μG.real A_nᶜ := by
    have hind_eq : (fun σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 ↦
        ind_out (fun i ↦ σ.val.ofLp i)) = A_nᶜ.indicator (fun _ ↦ (1 : ℝ)) := by
      funext σ
      by_cases hσ : σ ∈ A_n
      · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hσ)]
        simp only [A_n, optimizerBlockNbhd_def, Set.mem_ofPred_eq, simplexBlockVec_def] at hσ
        simp only [ind_out, hσ, implies_true, ↓reduceIte]
      · rw [Set.indicator_of_mem (Set.mem_compl hσ)]
        simp only [A_n, optimizerBlockNbhd_def, Set.mem_ofPred_eq, simplexBlockVec_def] at hσ
        simp only [ind_out, hσ, ↓reduceIte]
    rw [hind_eq, integral_indicator hA_meas.compl, setIntegral_const, smul_eq_mul, mul_one]
  have hae_d_supp : ∀ᵐ d ∂μdG, (∀ l : Fin (m + 1), 0 ≤ d l) ∧ ∑ l : Fin (m + 1), d l = 1 := by
    have hm_dens : Measurable (fun d : EuclideanSpace ℝ (Fin (m + 1)) ↦
        ENNReal.ofReal (Real.exp (spikeDirichletLogWeight lam c β d) /
          ∫ x, Real.exp (spikeDirichletLogWeight lam c β x)
            ∂dirichletMeasure (Fin.cons (1 : ℝ) (fun _ : Fin m ↦ (1 / 2 : ℝ))))) :=
      ENNReal.measurable_ofReal.comp
        ((Real.measurable_exp.comp
          (measurable_spikeDirichletLogWeight lam c β)).div measurable_const)
    dsimp only [μdG]
    rw [spikeDirichletGibbs_def, Measure.tilted, ae_withDensity_iff hm_dens]
    have hae_d : ∀ᵐ d ∂dirichletMeasure (Fin.cons (1 : ℝ) (fun _ : Fin m ↦ (1 / 2 : ℝ))),
        (∀ l : Fin (m + 1), 0 ≤ d l) ∧ ∑ l : Fin (m + 1), d l = 1 :=
      (ae_pos_dirichletMeasure.mono fun _ hd l ↦ (hd l).le).and ae_sum_eq_one_dirichletMeasure
    filter_upwards [hae_d] with d hd _
    exact hd
  have hae_ζ : ∀ᵐ ζ ∂μζ, ∀ i : Fin (m + 2), ζ i = 1 ∨ ζ i = -1 := by
    rw [ae_all_iff]
    intro i
    have hproj : MeasurePreserving (fun ζ : Fin (m + 2) → ℝ ↦ ζ i) μζ rademacherMeasure :=
      measurePreserving_eval (fun _ : Fin (m + 2) ↦ rademacherMeasure) i
    exact hproj.quasiMeasurePreserving.ae ae_rademacherMeasure
  have hae_u : ∀ᵐ u ∂μu, u ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_mem_Ioo_betaMeasure (1 / 2) (1 / 2)).mono fun _ hu ↦ Set.Ioo_subset_Icc_self hu
  have hint_e_all : ∀ d : EuclideanSpace ℝ (Fin (m + 1)),
      Integrable (fun u : ℝ ↦ Real.exp (-a * (d 0 * u))) μu := by
    intro d
    have hm_e : Measurable (fun u : ℝ ↦ Real.exp (-a * (d 0 * u))) :=
      Real.measurable_exp.comp (measurable_const.mul (measurable_const.mul measurable_id))
    refine Integrable.of_bound hm_e.aestronglyMeasurable (Real.exp (|a * d 0|)) ?_
    filter_upwards [hae_u] with u hu
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    calc -a * (d 0 * u) ≤ |-(a * d 0) * u| := by
          rw [show -a * (d 0 * u) = -(a * d 0) * u by ring]; exact le_abs_self _
      _ = |a * d 0| * u := by
          rw [abs_mul (-(a * d 0)) u, abs_neg, abs_of_nonneg hu.1]
      _ ≤ |a * d 0| * 1 := mul_le_mul_of_nonneg_left hu.2 (abs_nonneg _)
      _ = |a * d 0| := mul_one _
  have hnu_prob_all : ∀ d : EuclideanSpace ℝ (Fin (m + 1)),
      IsProbabilityMeasure (μu.tilted (fun u ↦ -a * (d 0 * u))) := fun d ↦
    isProbabilityMeasure_tilted (hint_e_all d)
  have hinner_bdd_all : ∀ (d : EuclideanSpace ℝ (Fin (m + 1))) (u : ℝ),
      |∫ ζ, ind_out (sphereOfRadBetaDir (ζ, u, d)) ∂μζ| ≤ 1 := by
    intro d u
    have hζ_meas : Measurable (fun ζ : Fin (m + 2) → ℝ ↦
        ind_out (sphereOfRadBetaDir (ζ, u, d))) :=
      hind_meas.comp (measurable_sphereOfRadBetaDir.comp
        (measurable_id.prodMk (measurable_const.prodMk measurable_const)))
    have hζ_int : Integrable
        (fun ζ : Fin (m + 2) → ℝ ↦ ind_out (sphereOfRadBetaDir (ζ, u, d))) μζ :=
      Integrable.of_bound hζ_meas.aestronglyMeasurable 1
        (ae_of_all _ fun _ ↦ hind_out_le_one _)
    rw [← Real.norm_eq_abs]
    calc ‖∫ ζ, ind_out (sphereOfRadBetaDir (ζ, u, d)) ∂μζ‖
        ≤ ∫ ζ, ‖ind_out (sphereOfRadBetaDir (ζ, u, d))‖ ∂μζ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Fin (m + 2) → ℝ, (1 : ℝ) ∂μζ :=
          integral_mono hζ_int.norm (integrable_const _)
            (fun _ ↦ (Real.norm_eq_abs _).trans_le (hind_out_le_one _))
      _ = 1 := by simp
  have hu_meas_all : ∀ d : EuclideanSpace ℝ (Fin (m + 1)),
      Measurable (fun u : ℝ ↦ ∫ ζ, ind_out (sphereOfRadBetaDir (ζ, u, d)) ∂μζ) := by
    intro d
    have hm_prod : Measurable (fun p : ℝ × (Fin (m + 2) → ℝ) ↦
        ind_out (sphereOfRadBetaDir (p.2, p.1, d))) :=
      hind_meas.comp (measurable_sphereOfRadBetaDir.comp
        (measurable_snd.prodMk (measurable_fst.prodMk measurable_const)))
    exact hm_prod.stronglyMeasurable.integral_prod_right'.measurable
  have hrhs_ge : μdG.real D_goodᶜ ≤
      ∫ d, (∫ u, ∫ ζ, ind_out (sphereOfRadBetaDir (ζ, u, d)) ∂μζ
        ∂(μu.tilted (fun u ↦ -a * (d 0 * u)))) ∂μdG := by
    have hD_ind : (∫ d, D_goodᶜ.indicator (fun _ ↦ (1 : ℝ)) d ∂μdG) = μdG.real D_goodᶜ := by
      rw [integral_indicator hD_meas.compl, setIntegral_const, smul_eq_mul, mul_one]
    rw [← hD_ind]
    have hint_in : Integrable (fun d ↦ ∫ u, ∫ ζ, ind_out (sphereOfRadBetaDir (ζ, u, d)) ∂μζ
        ∂(μu.tilted (fun u ↦ -a * (d 0 * u)))) μdG := by
      refine Integrable.of_bound ?_ 1 (ae_of_all _ fun d ↦ ?_)
      · have hrew : ∀ d : EuclideanSpace ℝ (Fin (m + 1)),
            (∫ u, ∫ ζ, ind_out (sphereOfRadBetaDir (ζ, u, d)) ∂μζ
              ∂(μu.tilted (fun u ↦ -a * (d 0 * u)))) =
            (∫ u, Real.exp (-a * (d 0 * u)) *
              ∫ ζ, ind_out (sphereOfRadBetaDir (ζ, u, d)) ∂μζ ∂μu) /
            (∫ u, Real.exp (-a * (d 0 * u)) ∂μu) := by
          intro d
          refine integral_tilted_eq μu
            (measurable_const.mul (measurable_const.mul measurable_id)) ?_
          refine Integrable.of_bound
            (((Real.measurable_exp.comp
              (measurable_const.mul (measurable_const.mul measurable_id))).mul
              (hu_meas_all d)).aestronglyMeasurable)
            (Real.exp (|a * d 0|)) ?_
          filter_upwards [hae_u] with u hu
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          have hexp_le : Real.exp (-a * (d 0 * u)) ≤ Real.exp (|a * d 0|) := by
            rw [Real.exp_le_exp]
            calc -a * (d 0 * u) ≤ |-(a * d 0) * u| := by
                  rw [show -a * (d 0 * u) = -(a * d 0) * u by ring]; exact le_abs_self _
              _ = |a * d 0| * u := by
                  rw [abs_mul (-(a * d 0)) u, abs_neg, abs_of_nonneg hu.1]
              _ ≤ |a * d 0| * 1 := mul_le_mul_of_nonneg_left hu.2 (abs_nonneg _)
              _ = |a * d 0| := mul_one _
          calc Real.exp (-a * (d 0 * u)) *
                |∫ ζ, ind_out (sphereOfRadBetaDir (ζ, u, d)) ∂μζ|
              ≤ Real.exp (|a * d 0|) * 1 :=
                mul_le_mul hexp_le (hinner_bdd_all d u) (abs_nonneg _) (Real.exp_nonneg _)
            _ = Real.exp (|a * d 0|) := mul_one _
        simp_rw [hrew]
        have hm_num : Measurable (fun d : EuclideanSpace ℝ (Fin (m + 1)) ↦
            ∫ u, Real.exp (-a * (d 0 * u)) *
              ∫ ζ, ind_out (sphereOfRadBetaDir (ζ, u, d)) ∂μζ ∂μu) := by
          have hm_in : Measurable (fun q : EuclideanSpace ℝ (Fin (m + 1)) × ℝ ↦
              Real.exp (-a * (q.1 0 * q.2)) *
                ∫ ζ, ind_out (sphereOfRadBetaDir (ζ, q.2, q.1)) ∂μζ) := by
            refine (Real.measurable_exp.comp (measurable_const.mul (Measurable.mul
              (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).continuous.measurable).comp
                measurable_fst)
              measurable_snd))).mul ?_
            have hm3 : Measurable
                (fun p : (EuclideanSpace ℝ (Fin (m + 1)) × ℝ) × (Fin (m + 2) → ℝ) ↦
                  ind_out (sphereOfRadBetaDir (p.2, p.1.2, p.1.1))) :=
              hind_meas.comp (measurable_sphereOfRadBetaDir.comp
                (measurable_snd.prodMk ((measurable_snd.comp measurable_fst).prodMk
                  (measurable_fst.comp measurable_fst))))
            exact hm3.stronglyMeasurable.integral_prod_right'.measurable
          exact hm_in.stronglyMeasurable.integral_prod_right'.measurable
        have hm_den : Measurable (fun d : EuclideanSpace ℝ (Fin (m + 1)) ↦
            ∫ u, Real.exp (-a * (d 0 * u)) ∂μu) := by
          have hm_in : StronglyMeasurable (fun q : EuclideanSpace ℝ (Fin (m + 1)) × ℝ ↦
              Real.exp (-a * (q.1 0 * q.2))) :=
            (Real.measurable_exp.comp (measurable_const.mul (Measurable.mul
              (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).continuous.measurable).comp
                measurable_fst)
              measurable_snd))).stronglyMeasurable
          exact hm_in.integral_prod_right'.measurable
        exact (hm_num.div hm_den).aestronglyMeasurable
      · let νu : Measure ℝ := μu.tilted (fun u ↦ -a * (d 0 * u))
        have _ : IsProbabilityMeasure νu := hnu_prob_all d
        calc ‖∫ u, ∫ ζ, ind_out (sphereOfRadBetaDir (ζ, u, d)) ∂μζ ∂νu‖
            ≤ ∫ u, ‖∫ ζ, ind_out (sphereOfRadBetaDir (ζ, u, d)) ∂μζ‖ ∂νu :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _ : ℝ, (1 : ℝ) ∂νu :=
              integral_mono
                (Integrable.of_bound
                  (hu_meas_all d).aestronglyMeasurable 1 (ae_of_all _ (hinner_bdd_all d))).norm
                (integrable_const _)
                (fun u ↦ (Real.norm_eq_abs _).trans_le (hinner_bdd_all d u))
          _ = 1 := by simp
    refine integral_mono_ae ((integrable_const (1 : ℝ)).indicator hD_meas.compl) hint_in ?_
    filter_upwards [hae_d_supp] with d hd_supp
    by_cases hd_mem : d ∈ D_good
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hd_mem)]
      let νu : Measure ℝ := μu.tilted (fun u ↦ -a * (d 0 * u))
      have _ : IsProbabilityMeasure νu := hnu_prob_all d
      refine integral_nonneg_of_ae ?_
      have hae_u_tilt : ∀ᵐ u ∂νu, u ∈ Set.Icc (0 : ℝ) 1 := by
        have hm_dens : Measurable (fun u : ℝ ↦
            ENNReal.ofReal (Real.exp (-a * (d 0 * u)) /
              ∫ y, Real.exp (-a * (d 0 * y)) ∂μu)) :=
          ENNReal.measurable_ofReal.comp
            ((Real.measurable_exp.comp
              (measurable_const.mul (measurable_const.mul measurable_id))).div measurable_const)
        dsimp [νu]
        rw [Measure.tilted, ae_withDensity_iff hm_dens]
        filter_upwards [hae_u] with u hu _; exact hu
      dsimp only [νu] at hae_u_tilt
      filter_upwards [hae_u_tilt] with u hu
      refine integral_nonneg_of_ae ?_
      filter_upwards [hae_ζ] with ζ hζ
      dsimp only [ind_out]
      exact (ite_eq_left_iff.mpr fun h ↦ absurd (hD_to_A d u ζ hd_mem hu hζ) h).ge
    · rw [Set.indicator_of_mem (Set.mem_compl hd_mem)]
      let νu : Measure ℝ := μu.tilted (fun u ↦ -a * (d 0 * u))
      have _ : IsProbabilityMeasure νu := hnu_prob_all d
      have h1_u : ∀ᵐ u ∂νu, (∫ ζ, ind_out (sphereOfRadBetaDir (ζ, u, d)) ∂μζ) = 1 := by
        have hae_u_tilt : ∀ᵐ u ∂νu, u ∈ Set.Icc (0 : ℝ) 1 := by
          have hm_dens : Measurable (fun u : ℝ ↦
              ENNReal.ofReal (Real.exp (-a * (d 0 * u)) /
                ∫ y, Real.exp (-a * (d 0 * y)) ∂μu)) :=
            ENNReal.measurable_ofReal.comp
              ((Real.measurable_exp.comp
                (measurable_const.mul (measurable_const.mul measurable_id))).div measurable_const)
          dsimp [νu]
          rw [Measure.tilted, ae_withDensity_iff hm_dens]
          filter_upwards [hae_u] with u hu _; exact hu
        dsimp only [νu] at hae_u_tilt
        filter_upwards [hae_u_tilt] with u hu
        have h1_ζ :
            (fun ζ ↦ ind_out (sphereOfRadBetaDir (ζ, u, d))) =ᵐ[μζ] fun _ ↦ (1 : ℝ) := by
          filter_upwards [hae_ζ] with ζ hζ
          dsimp only [ind_out]
          exact ite_eq_right_iff.mpr fun hall ↦
            absurd ((hD_iff d u ζ hd_supp.1 hd_supp.2 hu hζ).mpr hall) hd_mem
        rw [integral_congr_ae h1_ζ, integral_const, probReal_univ, one_smul]
      rw [integral_congr_ae h1_u, integral_const, probReal_univ, one_smul]
  linarith [hlhs_eq, h1]

private def twoReplicaPairIntegral (m : ℕ) (f : ℝ →ᵇ ℝ) (a : ℝ)
    (d₁ d₂ : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  let μu : Measure ℝ := betaMeasure (1 / 2) (1 / 2)
  let μζ : Measure (Fin (m + 2) → ℝ) := Measure.pi fun _ ↦ rademacherMeasure
  ∫ u₁, ∫ u₂, ∫ ζ₁, ∫ ζ₂,
    f ⟪WithLp.toLp 2 (sphereOfRadBetaDir (ζ₁, u₁, d₁)),
      WithLp.toLp 2 (sphereOfRadBetaDir (ζ₂, u₂, d₂))⟫_ℝ
    ∂μζ ∂μζ
    ∂(μu.tilted (fun u ↦ -a * (d₂ 0 * u)))
    ∂(μu.tilted (fun u ↦ -a * (d₁ 0 * u)))

private lemma measurable_twoReplica_sphereOfRadBetaDir {m : ℕ} (f : ℝ →ᵇ ℝ) :
    Measurable fun p : ((EuclideanSpace ℝ (Fin (m + 1)) ×
        EuclideanSpace ℝ (Fin (m + 1))) × ℝ × ℝ) ×
        ((Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ)) ↦
      f ⟪WithLp.toLp 2 (sphereOfRadBetaDir (p.2.1, p.1.2.1, p.1.1.1)),
        WithLp.toLp 2 (sphereOfRadBetaDir (p.2.2, p.1.2.2, p.1.1.2))⟫_ℝ := by
  have hm1 : Measurable fun p : ((EuclideanSpace ℝ (Fin (m + 1)) ×
      EuclideanSpace ℝ (Fin (m + 1))) × ℝ × ℝ) ×
      ((Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ)) ↦
      WithLp.toLp 2 (sphereOfRadBetaDir (p.2.1, p.1.2.1, p.1.1.1)) :=
    ((MeasurableEquiv.toLp 2 (Fin (m + 2) → ℝ)).measurable).comp
      (measurable_sphereOfRadBetaDir.comp
        ((measurable_fst.comp measurable_snd).prodMk
          ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
            (measurable_fst.comp (measurable_fst.comp measurable_fst)))))
  have hm2 : Measurable fun p : ((EuclideanSpace ℝ (Fin (m + 1)) ×
      EuclideanSpace ℝ (Fin (m + 1))) × ℝ × ℝ) ×
      ((Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ)) ↦
      WithLp.toLp 2 (sphereOfRadBetaDir (p.2.2, p.1.2.2, p.1.1.2)) :=
    ((MeasurableEquiv.toLp 2 (Fin (m + 2) → ℝ)).measurable).comp
      (measurable_sphereOfRadBetaDir.comp
        ((measurable_snd.comp measurable_snd).prodMk
          ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
            (measurable_snd.comp (measurable_fst.comp measurable_fst)))))
  have hinner_cont : Continuous
      (fun q : EuclideanSpace ℝ (Fin (m + 2)) × EuclideanSpace ℝ (Fin (m + 2)) ↦
        ⟪q.1, q.2⟫_ℝ) := continuous_fst.inner continuous_snd
  exact f.continuous.measurable.comp (hinner_cont.measurable.comp (hm1.prodMk hm2))

private lemma integrable_exp_neg_beta_mul_coord (t : ℝ) :
    Integrable (fun u : ℝ ↦ Real.exp (-t * u)) (betaMeasure (1 / 2) (1 / 2)) := by
  have _ : IsProbabilityMeasure (betaMeasure (1 / 2) (1 / 2)) :=
    isProbabilityMeasureBeta (by norm_num) (by norm_num)
  refine Integrable.of_bound
    (Real.measurable_exp.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
    (Real.exp |t|) ?_
  filter_upwards [ae_mem_Ioo_betaMeasure (1 / 2) (1 / 2)] with u hu
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  calc -t * u ≤ |(-t) * u| := le_abs_self _
    _ = |t| * u := by rw [abs_mul, abs_neg, abs_of_pos hu.1]
    _ ≤ |t| * 1 := mul_le_mul_of_nonneg_left hu.2.le (abs_nonneg _)
    _ = |t| := mul_one _

private lemma measurable_twoReplicaPairIntegral (m : ℕ) (f : ℝ →ᵇ ℝ) (a : ℝ)
    (M_f : ℝ) (hf_bdd : ∀ x : ℝ, |f x| ≤ M_f) :
    Measurable (Function.uncurry (twoReplicaPairIntegral m f a)) := by
  let μu : Measure ℝ := betaMeasure (1 / 2) (1 / 2)
  let μζ : Measure (Fin (m + 2) → ℝ) := Measure.pi fun _ ↦ rademacherMeasure
  have _ : IsProbabilityMeasure μu := isProbabilityMeasureBeta (by norm_num) (by norm_num)
  have _ : IsProbabilityMeasure μζ := by dsimp [μζ]; infer_instance
  let F_all : ((EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))) × ℝ × ℝ) ×
      ((Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ)) → ℝ := fun p ↦
    f ⟪WithLp.toLp 2 (sphereOfRadBetaDir (p.2.1, p.1.2.1, p.1.1.1)),
      WithLp.toLp 2 (sphereOfRadBetaDir (p.2.2, p.1.2.2, p.1.1.2))⟫_ℝ
  have hF_all : Measurable F_all := measurable_twoReplica_sphereOfRadBetaDir f
  have hM_nonneg : 0 ≤ M_f := (abs_nonneg _).trans (hf_bdd 0)
  have hrew : Function.uncurry (twoReplicaPairIntegral m f a) =
      fun p : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1)) ↦
        (∫ u₁, Real.exp (-a * (p.1 0 * u₁)) *
          ((∫ u₂, Real.exp (-a * (p.2 0 * u₂)) *
            ∫ q : (Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ),
              F_all ((p, u₁, u₂), q) ∂(μζ.prod μζ) ∂μu) /
          (∫ u₂, Real.exp (-a * (p.2 0 * u₂)) ∂μu)) ∂μu) /
        (∫ u₁, Real.exp (-a * (p.1 0 * u₁)) ∂μu) := by
    funext ⟨d₁, d₂⟩
    dsimp [Function.uncurry, twoReplicaPairIntegral]
    have hint_e_gen : ∀ t : ℝ, Integrable (fun u : ℝ ↦ Real.exp (-a * (t * u))) μu := fun t ↦ by
      have heq : (fun u : ℝ ↦ Real.exp (-a * (t * u))) = fun u ↦ Real.exp (-(a * t) * u) := by
        funext u; ring_nf
      rw [heq]
      exact integrable_exp_neg_beta_mul_coord (a * t)
    have hinner_t : ∀ u₁ : ℝ,
        (∫ u₂, ∫ ζ₁, ∫ ζ₂, f ⟪WithLp.toLp 2 (sphereOfRadBetaDir (ζ₁, u₁, d₁)),
          WithLp.toLp 2 (sphereOfRadBetaDir (ζ₂, u₂, d₂))⟫_ℝ ∂μζ ∂μζ
          ∂(μu.tilted (fun u ↦ -a * (d₂ 0 * u)))) =
        (∫ u₂, Real.exp (-a * (d₂ 0 * u₂)) *
          ∫ q : (Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ),
            F_all (((d₁, d₂), u₁, u₂), q) ∂(μζ.prod μζ) ∂μu) /
        (∫ u₂, Real.exp (-a * (d₂ 0 * u₂)) ∂μu) := by
      intro u₁
      have hg_rew : (fun u₂ ↦ ∫ ζ₁, ∫ ζ₂, f ⟪WithLp.toLp 2 (sphereOfRadBetaDir (ζ₁, u₁, d₁)),
            WithLp.toLp 2 (sphereOfRadBetaDir (ζ₂, u₂, d₂))⟫_ℝ ∂μζ ∂μζ) =
          fun u₂ ↦ ∫ q : (Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ),
            F_all (((d₁, d₂), u₁, u₂), q) ∂(μζ.prod μζ) := by
        funext u₂
        have hm_q : Measurable (fun q : (Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ) ↦
            F_all (((d₁, d₂), u₁, u₂), q)) :=
          hF_all.comp (measurable_const.prodMk measurable_id)
        exact (integral_prod _
          (Integrable.of_bound hm_q.aestronglyMeasurable M_f
            (ae_of_all _ fun _ ↦ hf_bdd _))).symm
      rw [hg_rew]
      refine integral_tilted_eq μu
        (measurable_const.mul (measurable_const.mul measurable_id)) ?_
      have hm_u2 : Measurable (fun u₂ : ℝ ↦
          ∫ q : (Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ),
            F_all (((d₁, d₂), u₁, u₂), q) ∂(μζ.prod μζ)) :=
        (hF_all.comp
          (((measurable_const.prodMk
            (measurable_const.prodMk measurable_id)).comp measurable_fst).prodMk
            measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
      refine ((hint_e_gen (d₂ 0)).bdd_mul (c := M_f) hm_u2.aestronglyMeasurable
        (ae_of_all _ fun u₂ ↦ ?_)).congr (ae_of_all _ fun _ ↦ mul_comm _ _)
      rw [Real.norm_eq_abs]
      have hm_q : Measurable (fun q : (Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ) ↦
          F_all (((d₁, d₂), u₁, u₂), q)) :=
        hF_all.comp (measurable_const.prodMk measurable_id)
      calc |∫ q, F_all (((d₁, d₂), u₁, u₂), q) ∂(μζ.prod μζ)|
          ≤ ∫ q, |F_all (((d₁, d₂), u₁, u₂), q)| ∂(μζ.prod μζ) := abs_integral_le_integral_abs
        _ ≤ ∫ _, M_f ∂(μζ.prod μζ) :=
            integral_mono (Integrable.of_bound hm_q.aestronglyMeasurable M_f
              (ae_of_all _ fun _ ↦ hf_bdd _)).abs (integrable_const _) (fun _ ↦ hf_bdd _)
        _ = M_f := by rw [integral_const, probReal_univ, one_smul]
    have houter_rew :
        (∫ u₁, ∫ u₂, ∫ ζ₁, ∫ ζ₂, f ⟪WithLp.toLp 2 (sphereOfRadBetaDir (ζ₁, u₁, d₁)),
            WithLp.toLp 2 (sphereOfRadBetaDir (ζ₂, u₂, d₂))⟫_ℝ ∂μζ ∂μζ
            ∂(μu.tilted (fun u ↦ -a * (d₂ 0 * u)))
            ∂(μu.tilted (fun u ↦ -a * (d₁ 0 * u)))) =
        ∫ u₁, (∫ u₂, Real.exp (-a * (d₂ 0 * u₂)) *
            ∫ q : (Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ),
              F_all (((d₁, d₂), u₁, u₂), q) ∂(μζ.prod μζ) ∂μu) /
          (∫ u₂, Real.exp (-a * (d₂ 0 * u₂)) ∂μu)
          ∂(μu.tilted (fun u ↦ -a * (d₁ 0 * u))) :=
      integral_congr_ae (.of_forall hinner_t)
    change (∫ u₁, ∫ u₂, ∫ ζ₁, ∫ ζ₂, f ⟪WithLp.toLp 2 (sphereOfRadBetaDir (ζ₁, u₁, d₁)),
        WithLp.toLp 2 (sphereOfRadBetaDir (ζ₂, u₂, d₂))⟫_ℝ ∂μζ ∂μζ
        ∂(μu.tilted (fun u ↦ -a * (d₂ 0 * u)))
        ∂(μu.tilted (fun u ↦ -a * (d₁ 0 * u)))) = _
    rw [houter_rew]
    refine integral_tilted_eq μu
      (measurable_const.mul (measurable_const.mul measurable_id)) ?_
    have hZ2_pos : 0 < ∫ u₂, Real.exp (-a * (d₂ 0 * u₂)) ∂μu :=
      integral_exp_pos (hint_e_gen (d₂ 0))
    have hm_outer : Measurable (fun u₁ : ℝ ↦
        (∫ u₂, Real.exp (-a * (d₂ 0 * u₂)) *
          ∫ q : (Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ),
            F_all (((d₁, d₂), u₁, u₂), q) ∂(μζ.prod μζ) ∂μu) /
        (∫ u₂, Real.exp (-a * (d₂ 0 * u₂)) ∂μu)) := by
      refine Measurable.div_const ?_ _
      have hm_prod : Measurable (fun r : ℝ × ℝ ↦ Real.exp (-a * (d₂ 0 * r.2)) *
          ∫ q : (Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ),
            F_all (((d₁, d₂), r.1, r.2), q) ∂(μζ.prod μζ)) := by
        refine (Real.measurable_exp.comp
          (measurable_const.mul (measurable_const.mul measurable_snd))).mul ?_
        exact (hF_all.comp
          ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
          ).stronglyMeasurable.integral_prod_right'.measurable
      exact hm_prod.stronglyMeasurable.integral_prod_right'.measurable
    refine ((hint_e_gen (d₁ 0)).bdd_mul (c := M_f) hm_outer.aestronglyMeasurable
      (ae_of_all _ fun u₁ ↦ ?_)).congr (ae_of_all _ fun _ ↦ mul_comm _ _)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hZ2_pos, div_le_iff₀ hZ2_pos]
    have hb2 : ∀ u₂ : ℝ, |∫ q : (Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ),
        F_all (((d₁, d₂), u₁, u₂), q) ∂(μζ.prod μζ)| ≤ M_f := fun u₂ ↦ by
      have hm_q : Measurable (fun q : (Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ) ↦
          F_all (((d₁, d₂), u₁, u₂), q)) :=
        hF_all.comp (measurable_const.prodMk measurable_id)
      calc |∫ q, F_all (((d₁, d₂), u₁, u₂), q) ∂(μζ.prod μζ)|
          ≤ ∫ q, |F_all (((d₁, d₂), u₁, u₂), q)| ∂(μζ.prod μζ) := abs_integral_le_integral_abs
        _ ≤ ∫ _, M_f ∂(μζ.prod μζ) :=
            integral_mono (Integrable.of_bound hm_q.aestronglyMeasurable M_f
              (ae_of_all _ fun _ ↦ hf_bdd _)).abs (integrable_const _) (fun _ ↦ hf_bdd _)
        _ = M_f := by rw [integral_const, probReal_univ, one_smul]
    have hint_prod2 : Integrable (fun u₂ : ℝ ↦ Real.exp (-a * (d₂ 0 * u₂)) *
        ∫ q : (Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ),
          F_all (((d₁, d₂), u₁, u₂), q) ∂(μζ.prod μζ)) μu := by
      have hm_qint : Measurable (fun u₂ : ℝ ↦
          ∫ q : (Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ),
            F_all (((d₁, d₂), u₁, u₂), q) ∂(μζ.prod μζ)) :=
        (hF_all.comp
          (((measurable_const.prodMk
            (measurable_const.prodMk measurable_id)).comp measurable_fst).prodMk
            measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
      exact ((hint_e_gen (d₂ 0)).bdd_mul (c := M_f) hm_qint.aestronglyMeasurable
        (ae_of_all _ hb2)).congr (ae_of_all _ fun _ ↦ mul_comm _ _)
    calc |∫ u₂, Real.exp (-a * (d₂ 0 * u₂)) *
          ∫ q, F_all (((d₁, d₂), u₁, u₂), q) ∂(μζ.prod μζ) ∂μu|
        ≤ ∫ u₂, |Real.exp (-a * (d₂ 0 * u₂)) *
          ∫ q, F_all (((d₁, d₂), u₁, u₂), q) ∂(μζ.prod μζ)| ∂μu :=
            abs_integral_le_integral_abs
      _ ≤ ∫ u₂, Real.exp (-a * (d₂ 0 * u₂)) * M_f ∂μu := by
          refine integral_mono hint_prod2.abs ((hint_e_gen (d₂ 0)).mul_const M_f) fun u₂ ↦ ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left (hb2 u₂) (Real.exp_pos _).le
      _ = M_f * ∫ u₂, Real.exp (-a * (d₂ 0 * u₂)) ∂μu := by rw [integral_mul_const, mul_comm]
  rw [hrew]
  have hm_exp : Measurable (fun q : EuclideanSpace ℝ (Fin (m + 1)) × ℝ ↦
      Real.exp (-a * (q.1 0 * q.2))) :=
    Real.measurable_exp.comp (measurable_const.mul (Measurable.mul
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).continuous.measurable).comp
        measurable_fst)
      measurable_snd))
  have hm_den : Measurable (fun d : EuclideanSpace ℝ (Fin (m + 1)) ↦
      ∫ u, Real.exp (-a * (d 0 * u)) ∂μu) :=
    hm_exp.stronglyMeasurable.integral_prod_right'.measurable
  have hm_inner_all : Measurable (fun q : (EuclideanSpace ℝ (Fin (m + 1)) ×
      EuclideanSpace ℝ (Fin (m + 1))) × ℝ ↦
      (∫ u₂, Real.exp (-a * (q.1.2 0 * u₂)) *
        ∫ z : (Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ),
          F_all ((q.1, q.2, u₂), z) ∂(μζ.prod μζ) ∂μu) /
      (∫ u₂, Real.exp (-a * (q.1.2 0 * u₂)) ∂μu)) := by
    refine Measurable.div ?_ (hm_den.comp (measurable_snd.comp measurable_fst))
    have hm_in2 : Measurable (fun r : ((EuclideanSpace ℝ (Fin (m + 1)) ×
        EuclideanSpace ℝ (Fin (m + 1))) × ℝ) × ℝ ↦
        Real.exp (-a * (r.1.1.2 0 * r.2)) *
          ∫ z : (Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ),
            F_all ((r.1.1, r.1.2, r.2), z) ∂(μζ.prod μζ)) := by
      refine (hm_exp.comp ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
        measurable_snd)).mul ?_
      have harg : Measurable (fun w : (((EuclideanSpace ℝ (Fin (m + 1)) ×
          EuclideanSpace ℝ (Fin (m + 1))) × ℝ) × ℝ) ×
          ((Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ)) ↦
          ((w.1.1.1, w.1.1.2, w.1.2), w.2)) :=
        ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
          ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
            (measurable_snd.comp measurable_fst))).prodMk measurable_snd
      exact (hF_all.comp harg).stronglyMeasurable.integral_prod_right'.measurable
    exact hm_in2.stronglyMeasurable.integral_prod_right'.measurable
  exact (((hm_exp.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
    hm_inner_all).stronglyMeasurable.integral_prod_right'.measurable).div
    (hm_den.comp measurable_fst)

private lemma abs_integral_le_of_abs_le {α : Type} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {g : α → ℝ} (hg : Measurable g) {M : ℝ} (hb : ∀ x, |g x| ≤ M) :
    |∫ x, g x ∂μ| ≤ M := by
  have hint : Integrable g μ := Integrable.of_bound hg.aestronglyMeasurable M (ae_of_all _ hb)
  calc |∫ x, g x ∂μ| ≤ ∫ x, |g x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _ : α, M ∂μ := integral_mono hint.abs (integrable_const _) hb
    _ = M := by rw [integral_const, probReal_univ, one_smul]

private lemma integral_measurable_and_abs_le {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure β) [IsProbabilityMeasure ν] {F : α × β → ℝ} (hF : Measurable F)
    {M : ℝ} (hb : ∀ x y, |F (x, y)| ≤ M) :
    Measurable (fun x ↦ ∫ y, F (x, y) ∂ν) ∧ ∀ x, |∫ y, F (x, y) ∂ν| ≤ M :=
  ⟨hF.stronglyMeasurable.integral_prod_right'.measurable,
    fun x ↦ abs_integral_le_of_abs_le ν (hF.comp (measurable_const.prodMk measurable_id)) (hb x)⟩

private lemma abs_four_integral_le_of_abs_le {α₁ α₂ α₃ α₄ : Type}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace α₃] [MeasurableSpace α₄]
    (μ₁ : Measure α₁) (μ₂ : Measure α₂) (μ₃ : Measure α₃) (μ₄ : Measure α₄)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure μ₃] [IsProbabilityMeasure μ₄]
    {F : α₁ × α₂ × α₃ × α₄ → ℝ} (hF : Measurable F)
    {M : ℝ} (hb : ∀ x₁ x₂ x₃ x₄, |F (x₁, x₂, x₃, x₄)| ≤ M) :
    |∫ x₁, ∫ x₂, ∫ x₃, ∫ x₄, F (x₁, x₂, x₃, x₄) ∂μ₄ ∂μ₃ ∂μ₂ ∂μ₁| ≤ M := by
  let F3 : (α₁ × α₂ × α₃) × α₄ → ℝ := fun p ↦ F (p.1.1, p.1.2.1, p.1.2.2, p.2)
  have hF3 : Measurable F3 :=
    hF.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
        ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)))
  obtain ⟨hm3, hb3⟩ := integral_measurable_and_abs_le μ₄ hF3 (fun x y ↦ hb x.1 x.2.1 x.2.2 y)
  let F2 : (α₁ × α₂) × α₃ → ℝ := fun p ↦ ∫ x₄, F (p.1.1, p.1.2, p.2, x₄) ∂μ₄
  have hF2 : Measurable F2 :=
    hm3.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  obtain ⟨hm2, hb2⟩ := integral_measurable_and_abs_le μ₃ hF2 (fun x y ↦ hb3 (x.1, x.2, y))
  obtain ⟨hm1, hb1⟩ := integral_measurable_and_abs_le μ₂ hm2 (fun x y ↦ hb2 (x, y))
  exact abs_integral_le_of_abs_le μ₁ hm1 hb1

private lemma abs_twoReplicaPairIntegral_le (m : ℕ) (f : ℝ →ᵇ ℝ) (a : ℝ)
    (M_f : ℝ) (hf_bdd : ∀ x : ℝ, |f x| ≤ M_f)
    (d₁ d₂ : EuclideanSpace ℝ (Fin (m + 1))) :
    |twoReplicaPairIntegral m f a d₁ d₂| ≤ M_f := by
  have _ : IsProbabilityMeasure (betaMeasure (1 / 2) (1 / 2)) :=
    isProbabilityMeasureBeta (by norm_num) (by norm_num)
  have hprob_t : ∀ t : ℝ, IsProbabilityMeasure
      ((betaMeasure (1 / 2) (1 / 2)).tilted (fun u ↦ -a * (t * u))) := fun t ↦ by
    refine isProbabilityMeasure_tilted ?_
    have heq : (fun u : ℝ ↦ Real.exp (-a * (t * u))) = fun u ↦ Real.exp (-(a * t) * u) := by
      funext u; ring_nf
    rw [heq]
    exact integrable_exp_neg_beta_mul_coord (a * t)
  have _ : IsProbabilityMeasure
      ((betaMeasure (1 / 2) (1 / 2)).tilted (fun u ↦ -a * (d₁ 0 * u))) := hprob_t (d₁ 0)
  have _ : IsProbabilityMeasure
      ((betaMeasure (1 / 2) (1 / 2)).tilted (fun u ↦ -a * (d₂ 0 * u))) := hprob_t (d₂ 0)
  have _ : IsProbabilityMeasure (Measure.pi fun _ : Fin (m + 2) ↦ rademacherMeasure) := by
    infer_instance
  have hm1 : Measurable (fun w : ℝ × ℝ × (Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ) ↦
      WithLp.toLp 2 (sphereOfRadBetaDir (w.2.2.1, w.1, d₁))) :=
    ((MeasurableEquiv.toLp 2 (Fin (m + 2) → ℝ)).measurable).comp
      (measurable_sphereOfRadBetaDir.comp
        ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
          (measurable_fst.prodMk measurable_const)))
  have hm2 : Measurable (fun w : ℝ × ℝ × (Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ) ↦
      WithLp.toLp 2 (sphereOfRadBetaDir (w.2.2.2, w.2.1, d₂))) :=
    ((MeasurableEquiv.toLp 2 (Fin (m + 2) → ℝ)).measurable).comp
      (measurable_sphereOfRadBetaDir.comp
        ((measurable_snd.comp (measurable_snd.comp measurable_snd)).prodMk
          ((measurable_fst.comp measurable_snd).prodMk measurable_const)))
  have hinner_cont : Continuous
      (fun q : EuclideanSpace ℝ (Fin (m + 2)) × EuclideanSpace ℝ (Fin (m + 2)) ↦
        ⟪q.1, q.2⟫_ℝ) := continuous_fst.inner continuous_snd
  have hF : Measurable (fun w : ℝ × ℝ × (Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ) ↦
      f ⟪WithLp.toLp 2 (sphereOfRadBetaDir (w.2.2.1, w.1, d₁)),
        WithLp.toLp 2 (sphereOfRadBetaDir (w.2.2.2, w.2.1, d₂))⟫_ℝ) :=
    f.continuous.measurable.comp (hinner_cont.measurable.comp (hm1.prodMk hm2))
  unfold twoReplicaPairIntegral
  exact abs_four_integral_le_of_abs_le
    ((betaMeasure (1 / 2) (1 / 2)).tilted (fun u ↦ -a * (d₁ 0 * u)))
    ((betaMeasure (1 / 2) (1 / 2)).tilted (fun u ↦ -a * (d₂ 0 * u)))
    (Measure.pi fun _ ↦ rademacherMeasure) (Measure.pi fun _ ↦ rademacherMeasure)
    hF (fun _ _ _ _ ↦ hf_bdd _)

/-- **Theorem 2 (`\label{thm:over}`, lines 189–203)**: under `HasTwoSpikeSemicircleRigidity X J c`
with `1 < J` and `1 < β * J`, the two-replica overlap distribution
`overlapLaw (Nat.succ_pos n) (X (n + 1)) β` converges weakly to `limitingOverlapLaw β J c`
as `n → ∞`. -/
theorem tendsto_overlapLaw_of_hasTwoSpikeSemicircleRigidity
    {X : ∀ n, Matrix (Fin n) (Fin n) ℝ} {J c β : ℝ}
    (hJ : 1 < J) (hβJ : 1 < β * J) (hrigid : HasTwoSpikeSemicircleRigidity X J c) :
    Tendsto (fun n : ℕ ↦ overlapLaw (Nat.succ_pos n) (X (n + 1)) β)
      atTop (𝓝 (limitingOverlapLaw β J c)) := by
  have hJ0 : 0 < J := zero_lt_one.trans hJ
  have hβ : 0 < β := pos_of_mul_pos_left (zero_lt_one.trans hβJ) hJ0.le
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  rw [Metric.tendsto_atTop]
  intro η hη
  let M_f : ℝ := ‖f‖ + 1
  have hM_f : 0 < M_f := by positivity
  have hf_bdd : ∀ x : ℝ, |f x| ≤ M_f := fun x ↦
    (f.norm_coe_le_norm x).trans (by dsimp [M_f]; linarith)
  let r₀Hat : ℝ := rHatZero β J
  obtain ⟨hr₀_pos, hr₀_lt1⟩ := rHatZero_pos_and_lt_one hβ hJ0 hβJ
  -- Uniform continuity of `f` on `[-3, 3]`
  have huc : UniformContinuousOn f (Set.Icc (-3 : ℝ) 3) :=
    isCompact_Icc.uniformContinuousOn_of_continuous f.continuous.continuousOn
  obtain ⟨δ_uc, hδ_uc_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (η / 6) (by positivity)
  let δ_bulk : ℝ := δ_uc / 2
  have hδ_bulk_pos : 0 < δ_bulk := half_pos hδ_uc_pos
  -- Choose `K_min` large enough so `rHat 0` is near `r₀Hat` and bulk block weights are small
  let C_r0 : ℝ := ((J + J⁻¹ - 2)⁻¹ - (J + J⁻¹ + 2)⁻¹) / β
  let C_r : ℝ := (β * (J + J⁻¹ - 2))⁻¹
  have h2_lt : 2 < J + J⁻¹ := by
    have hid : J + J⁻¹ - 2 = (J - 1) ^ 2 / J := by field_simp [hJ0.ne']; ring
    linarith [show 0 < (J - 1) ^ 2 / J by positivity]
  have hC_r0_nonneg : 0 ≤ C_r0 := by
    dsimp [C_r0]
    refine div_nonneg (sub_nonneg.mpr ?_) hβ.le
    exact inv_anti₀ (by linarith) (by linarith)
  have hC_r_pos : 0 < C_r := inv_pos.mpr (by positivity)
  obtain ⟨ρ_weak, hρ_weak_pos, hρ_weak⟩ :=
    Metric.tendsto_nhds_nhds.mp (tendsto_integral_limitingOverlapLawAt β J c f)
      (η / 6) (by positivity)
  let ρ_rad : ℝ := min (min (r₀Hat / 4) ((1 - r₀Hat) / 4)) ρ_weak
  have hρ_rad_pos : 0 < ρ_rad := by positivity
  obtain ⟨K₀_pos, _, hK₀_pos⟩ := exists_K₀_simplexOptimizer_zero_pos hJ hβJ
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (C_r0 / ρ_rad)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (C_r / ((η / (48 * M_f)) * δ_bulk ^ 2))
  let K_min : ℕ := max (max K₀_pos 1) (max N₁ N₂)
  -- Choose `epsTilde > 0` independent of `K`
  let a : ℝ := c * β / 2
  obtain ⟨N_eps1, hN_eps1⟩ := exists_nat_gt (1 / ρ_rad)
  obtain ⟨N_eps2, hN_eps2⟩ := exists_nat_gt (1 / ((η / (48 * M_f)) * δ_bulk ^ 2))
  obtain ⟨N_eps3, hN_eps3⟩ := exists_nat_gt (16 / δ_bulk ^ 2)
  obtain ⟨N_eps4, hN_eps4⟩ := exists_nat_gt (2 * |a| / Real.log (1 + η / (24 * M_f)))
  let epsTilde : ℝ := 1 / ((max (max N_eps1 N_eps2) (max N_eps3 N_eps4) : ℕ) + 1 : ℝ)
  have hepsTilde_pos : 0 < epsTilde := by positivity
  have heps_r0 : epsTilde < ρ_rad := by
    have h1 : 1 / (ρ_rad) <
        ((max (max N_eps1 N_eps2) (max N_eps3 N_eps4) : ℕ) : ℝ) + 1 := by
      have hle : (N_eps1 : ℝ) ≤ (max (max N_eps1 N_eps2) (max N_eps3 N_eps4) : ℕ) :=
        Nat.cast_le.mpr (le_trans (le_max_left _ _) (le_max_left _ _))
      linarith
    dsimp [epsTilde]
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ (by positivity : 0 < ρ_rad)).mp h1
    linarith
  have heps_bulk : epsTilde < (η / (48 * M_f)) * δ_bulk ^ 2 := by
    have h1 : 1 / ((η / (48 * M_f)) * δ_bulk ^ 2) <
        ((max (max N_eps1 N_eps2) (max N_eps3 N_eps4) : ℕ) : ℝ) + 1 := by
      have hle : (N_eps2 : ℝ) ≤ (max (max N_eps1 N_eps2) (max N_eps3 N_eps4) : ℕ) :=
        Nat.cast_le.mpr (le_trans (le_max_right _ _) (le_max_left _ _))
      linarith
    dsimp [epsTilde]
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ (by positivity : 0 < (η / (48 * M_f)) * δ_bulk ^ 2)).mp h1
    linarith
  have heps_sqrt : 2 * Real.sqrt (2 * epsTilde) < δ_bulk := by
    have h1 : 16 / δ_bulk ^ 2 <
        ((max (max N_eps1 N_eps2) (max N_eps3 N_eps4) : ℕ) : ℝ) + 1 := by
      have hle : (N_eps3 : ℝ) ≤ (max (max N_eps1 N_eps2) (max N_eps3 N_eps4) : ℕ) :=
        Nat.cast_le.mpr (le_trans (le_max_left _ _) (le_max_right _ _))
      linarith
    have h2 : 8 * epsTilde < δ_bulk ^ 2 := by
      dsimp [epsTilde]
      have hmul := (div_lt_iff₀ (sq_pos_of_pos hδ_bulk_pos)).mp h1
      rw [mul_one_div, div_lt_iff₀ (by positivity)]
      linarith
    have hsq : (2 * Real.sqrt (2 * epsTilde)) ^ 2 = 8 * epsTilde := by
      calc (2 * Real.sqrt (2 * epsTilde)) ^ 2
          = 4 * (Real.sqrt (2 * epsTilde) * Real.sqrt (2 * epsTilde)) := by ring
        _ = 4 * (2 * epsTilde) := by rw [Real.mul_self_sqrt (by positivity)]
        _ = 8 * epsTilde := by ring
    rw [← Real.sqrt_sq hδ_bulk_pos.le]
    calc 2 * Real.sqrt (2 * epsTilde)
        = Real.sqrt ((2 * Real.sqrt (2 * epsTilde)) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ < Real.sqrt (δ_bulk ^ 2) := Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have heps_tilt : 4 * M_f * (Real.exp (2 * |a| * epsTilde) - 1) ≤ η / 6 := by
    have hlog_pos : 0 < Real.log (1 + η / (24 * M_f)) :=
      Real.log_pos (by linarith [show 0 < η / (24 * M_f) by positivity])
    have h1 : 2 * |a| / Real.log (1 + η / (24 * M_f)) <
        ((max (max N_eps1 N_eps2) (max N_eps3 N_eps4) : ℕ) : ℝ) + 1 := by
      have hle : (N_eps4 : ℝ) ≤ (max (max N_eps1 N_eps2) (max N_eps3 N_eps4) : ℕ) :=
        Nat.cast_le.mpr (le_trans (le_max_right _ _) (le_max_right _ _))
      linarith
    have h2 : 2 * |a| * epsTilde ≤ Real.log (1 + η / (24 * M_f)) := by
      dsimp [epsTilde]
      have hmul := (div_lt_iff₀ hlog_pos).mp h1
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    have hexp : Real.exp (2 * |a| * epsTilde) ≤ 1 + η / (24 * M_f) := by
      calc Real.exp (2 * |a| * epsTilde)
          ≤ Real.exp (Real.log (1 + η / (24 * M_f))) := Real.exp_le_exp.mpr h2
        _ = 1 + η / (24 * M_f) := Real.exp_log (by positivity)
    have h3 : 4 * M_f * (Real.exp (2 * |a| * epsTilde) - 1) ≤
        4 * M_f * (η / (24 * M_f)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hid : 4 * M_f * (η / (24 * M_f)) = η / 6 := by field_simp [hM_f.ne']; ring
    linarith
  -- Choose `ε > 0` and `δ > 0` so `dropConst β J * epsTilde ^ 2 - 4 * (β * ε + δ) > 0`
  have hdrop_pos : 0 < dropConst β J := dropConst_pos hβ hJ
  let margin : ℝ := (1 / 2) * dropConst β J * epsTilde ^ 2
  have hmargin_pos : 0 < margin := by positivity
  let ε : ℝ := margin / (8 * β)
  let δ : ℝ := margin / 8
  have hε : 0 < ε := by positivity
  have hδ : 0 < δ := by positivity
  have hdrop_gap : margin ≤ dropConst β J * epsTilde ^ 2 - 4 * (β * ε + δ) := by
    dsimp [margin, ε, δ]
    field_simp [hβ.ne']
    linarith
  obtain ⟨K, lamTilde, hgrid, hK_ge, hev_rigid⟩ := hrigid.2.2 ε hε K_min
  have hK : 0 < K := hgrid.1
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK_pos_le : K₀_pos ≤ K :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK_ge
  have hN1_le : N₁ ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hK_ge
  have hN2_le : N₂ ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hK_ge
  let rHat : Fin (K + 1) → ℝ := simplexOptimizer β J K lamTilde
  have hrHat0_pos : 0 < rHat 0 := hK₀_pos K hK_pos_le lamTilde hgrid
  have hrHat0_close : |rHat 0 - r₀Hat| < ρ_rad := by
    have hb := simplexOptimizer_zero_bounds hβ hJ hgrid
    have hdiv_eq : ((J + J⁻¹ - 2)⁻¹ - (J + J⁻¹ + 2)⁻¹) / (β * (K : ℝ)) = C_r0 / (K : ℝ) := by
      dsimp [C_r0]; rw [div_div]
    have habs : |rHat 0 - r₀Hat| ≤ C_r0 / (K : ℝ) := by
      have hrHat_eq : rHat 0 = simplexOptimizer β J K lamTilde 0 := rfl
      have hr0_eq : r₀Hat = 1 - (β * J)⁻¹ := rfl
      rw [abs_le]
      exact ⟨by linarith [hb.1, hdiv_eq, hrHat_eq, hr0_eq],
        by linarith [hb.2, hdiv_eq, hrHat_eq, hr0_eq]⟩
    have h1 : C_r0 / (ρ_rad) < (K : ℝ) :=
      lt_of_lt_of_le hN₁ (Nat.cast_le.mpr hN1_le)
    have h2 : C_r0 / (K : ℝ) < ρ_rad := by
      rw [div_lt_iff₀ hK_pos]
      have := (div_lt_iff₀ (by positivity : 0 < ρ_rad)).mp h1
      linarith
    exact lt_of_le_of_lt habs h2
  have hCr_lt : C_r / (K : ℝ) < (η / (48 * M_f)) * δ_bulk ^ 2 := by
    have h1 : C_r / ((η / (48 * M_f)) * δ_bulk ^ 2) < (K : ℝ) :=
      lt_of_lt_of_le hN₂ (Nat.cast_le.mpr hN2_le)
    rw [div_lt_iff₀ hK_pos]
    have := (div_lt_iff₀ (by positivity : 0 < (η / (48 * M_f)) * δ_bulk ^ 2)).mp h1
    linarith
  have hev_nbhd := eventually_diagGibbsMeasure_compl_optimizerBlockNbhd_le (c := c)
    hK hJ hβJ hε hδ hepsTilde_pos hgrid hrHat0_pos
  have hev_tail_small : ∀ᶠ n : ℕ in atTop,
      2 * Real.exp (-((n : ℝ) / 2) * (dropConst β J * epsTilde ^ 2 - 4 * (β * ε + δ))) ≤
        η / (24 * M_f) := by
    have hlim : Tendsto (fun n : ℕ ↦
        2 * Real.exp (-((n : ℝ) / 2) * margin)) atTop (𝓝 0) := by
      have hlin : Tendsto (fun n : ℕ ↦ -((n : ℝ) / 2) * margin) atTop atBot := by
        have hhalf : Tendsto (fun n : ℕ ↦ (n : ℝ) / 2) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_div_const two_pos
        have hmul : Tendsto (fun n : ℕ ↦ ((n : ℝ) / 2) * margin) atTop atTop :=
          hhalf.atTop_mul_const hmargin_pos
        exact (tendsto_neg_atTop_atBot.comp hmul).congr
          (fun n ↦ (neg_mul ((n : ℝ) / 2) margin).symm)
      simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul 2
    refine (hlim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < η / (24 * M_f)))).mono
      fun n hn ↦ ?_
    have hexp_le : Real.exp (-((n : ℝ) / 2) * (dropConst β J * epsTilde ^ 2 - 4 * (β * ε + δ))) ≤
        Real.exp (-((n : ℝ) / 2) * margin) := by
      refine Real.exp_le_exp.mpr ?_
      have hnn : 0 ≤ (n : ℝ) / 2 := by positivity
      nlinarith
    linarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((hev_rigid.and hev_nbhd).and hev_tail_small)
  refine ⟨max N₀ (4 * K + 2), fun n hn_ge ↦ ?_⟩
  cases n with
  | zero =>
    have := le_trans (le_max_right _ _) hn_ge
    omega
  | succ m =>
    have hn_4K : 4 * K + 2 ≤ m + 1 := le_trans (le_max_right _ _) hn_ge
    have hn_N0 : N₀ ≤ m + 1 := le_trans (le_max_left _ _) hn_ge
    obtain ⟨⟨hrig_n, hnbhd_n⟩, htail_n⟩ := hN₀ (m + 2) (by omega)
    have hX : (X (m + 2)).IsHermitian := hrigid.1 (m + 2) (by omega)
    have hspikes := hrigid.2.1 (m + 2) (by omega) hX
    let lam : Fin (m + 2) → ℝ := sortedEigenvalues hX
    have hcompl_le : (diagGibbsMeasure lam β).real
        (optimizerBlockNbhd (m + 2) K hK rHat epsTilde)ᶜ ≤ η / (24 * M_f) :=
      (hnbhd_n (by omega) lam hspikes.1 hspikes.2 (fun r ↦ hrig_n (by omega) hX r)).trans htail_n
    -- Rewrite `overlapLaw (Nat.succ_pos (m + 1)) (X (m + 2)) β` via `diagOverlapLaw`
    rw [Real.dist_eq, overlapLaw_eq_diagOverlapLaw_sortedEigenvalues (Nat.succ_pos (m + 1)) hX]
    change |∫ x, f x ∂(diagOverlapLaw (by omega) lam β : Measure ℝ) -
        ∫ x, f x ∂(limitingOverlapLaw β J c : Measure ℝ)| < η
    let μG : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) :=
      diagGibbsMeasure lam β
    have _ : Nontrivial (EuclideanSpace ℝ (Fin (m + 2))) := inferInstance
    have _ : IsProbabilityMeasure μG := isProbabilityMeasure_diagGibbsMeasure (by omega) lam β
    let A_n : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) :=
      optimizerBlockNbhd (m + 2) K hK rHat epsTilde
    have hA_meas : MeasurableSet A_n := measurableSet_optimizerBlockNbhd (m + 2) K hK rHat epsTilde
    have hA_compl : μG.real A_nᶜ ≤ η / (24 * M_f) := hcompl_le
    -- Bound the contribution from `(A_n ×ˢ A_n)ᶜ`
    have hprod_compl : (μG.prod μG).real (A_n ×ˢ A_n)ᶜ ≤ η / (6 * M_f) := by
      have hsub : (A_n ×ˢ A_n)ᶜ ⊆ (A_nᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ A_nᶜ) := by
        intro p hp
        simp only [Set.mem_compl_iff, Set.mem_prod, not_and_or] at hp
        rcases hp with h1 | h2
        · left; exact ⟨h1, Set.mem_univ _⟩
        · right; exact ⟨Set.mem_univ _, h2⟩
      have hpos : 0 ≤ η / M_f := div_nonneg hη.le hM_f.le
      calc (μG.prod μG).real (A_n ×ˢ A_n)ᶜ
          ≤ (μG.prod μG).real ((A_nᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ A_nᶜ)) :=
            measureReal_mono hsub
        _ ≤ (μG.prod μG).real (A_nᶜ ×ˢ Set.univ) + (μG.prod μG).real (Set.univ ×ˢ A_nᶜ) :=
            measureReal_union_le _ _
        _ = μG.real A_nᶜ * μG.real Set.univ + μG.real Set.univ * μG.real A_nᶜ := by
            simp [Measure.real, Measure.prod_prod]
        _ = μG.real A_nᶜ + μG.real A_nᶜ := by simp [probReal_univ]
        _ ≤ η / (24 * M_f) + η / (24 * M_f) := add_le_add hA_compl hA_compl
        _ = (η / M_f) * (1 / 12) := by field_simp; ring
        _ ≤ (η / M_f) * (1 / 6) := mul_le_mul_of_nonneg_left (by norm_num) hpos
        _ = η / (6 * M_f) := by field_simp
    -- Evaluate `∫ x, f x ∂(diagOverlapLaw (by omega) lam β)`
    have hlaw_int : ∫ x, f x ∂(diagOverlapLaw (by omega) lam β : Measure ℝ) =
        ∫ p, f (overlap p.1 p.2) ∂(μG.prod μG) := by
      rw [diagOverlapLaw_def,
        integral_map measurable_overlap.aemeasurable f.continuous.aestronglyMeasurable]
    -- Decompose `f(overlap σ₁ σ₂)` into `A_n ×ˢ A_n` vs `(A_n ×ˢ A_n)ᶜ`
    let μdG : Measure (EuclideanSpace ℝ (Fin (m + 1))) := spikeDirichletGibbs lam c β
    let μu : Measure ℝ := betaMeasure (1 / 2) (1 / 2)
    let μζ : Measure (Fin (m + 2) → ℝ) := Measure.pi fun _ ↦ rademacherMeasure
    have _ : IsProbabilityMeasure μdG := isProbabilityMeasure_spikeDirichletGibbs lam c β
    have _ : IsProbabilityMeasure μu := isProbabilityMeasureBeta (by norm_num) (by norm_num)
    have _ : IsProbabilityMeasure μζ := by dsimp [μζ]; infer_instance
    -- Define the good set `D_good` for `d : EuclideanSpace ℝ (Fin (m + 1))`
    let D_good : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
      spikeDirichletGoodSet m K hK rHat epsTilde
    have hD_meas : MeasurableSet D_good :=
      measurableSet_spikeDirichletGoodSet m K hK rHat epsTilde
    have hD_iff := mem_spikeDirichletGoodSet_iff_sphereOfRadBetaDir m K hK rHat epsTilde
    have hD_to_A : ∀ (d : EuclideanSpace ℝ (Fin (m + 1))) (u : ℝ) (ζ : Fin (m + 2) → ℝ),
        d ∈ D_good → u ∈ Set.Icc (0 : ℝ) 1 → (∀ j, ζ j = 1 ∨ ζ j = -1) →
        ∀ l : Fin (K + 1),
          |(∑ j with spikeBlockMap (m + 2) K hK j = l,
              (sphereOfRadBetaDir (ζ, u, d) j) ^ 2) - rHat l| ≤ epsTilde :=
      fun d u ζ hd hu hζ ↦ (hD_iff d u ζ hd.1 hd.2.1 hu hζ).mp hd
    -- Bound `μdG.real D_goodᶜ ≤ η / (24 * M_f)` via `integral_diagGibbs_eq_spikeDirichletGibbs`
    have hD_compl : μdG.real D_goodᶜ ≤ η / (24 * M_f) :=
      spikeDirichletGibbs_real_compl_spikeDirichletGoodSet_le m K hK rHat (lam := lam) (J := J)
        hspikes hcompl_le
    -- Compare `∫ x, f x ∂(diagOverlapLaw lam β)` against
    -- `∫ x, f x ∂(limitingOverlapLawAt (rHat 0) β c)`
    -- and then `limitingOverlapLawAt (rHat 0) β c` against `limitingOverlapLaw β J c`
    have hrHat0_mem : rHat 0 ∈ Set.Icc (0 : ℝ) 1 := by
      have h1 : |rHat 0 - r₀Hat| < r₀Hat / 4 :=
        lt_of_lt_of_le hrHat0_close (le_trans (min_le_left _ _) (min_le_left _ _))
      have h2 : |rHat 0 - r₀Hat| < (1 - r₀Hat) / 4 :=
        lt_of_lt_of_le hrHat0_close (le_trans (min_le_left _ _) (min_le_right _ _))
      dsimp only [r₀Hat] at h1 h2
      rw [abs_lt] at h1 h2
      exact ⟨by linarith [hr₀_pos], by linarith [hr₀_lt1]⟩
    have hweak_rHat0 :
        |∫ x, f x ∂(limitingOverlapLawAt (rHat 0) β c : Measure ℝ) -
          ∫ x, f x ∂(limitingOverlapLaw β J c : Measure ℝ)| < η / 6 := by
      have hdist : dist (rHat 0) (rHatZero β J) < ρ_weak := by
        rw [Real.dist_eq]
        exact lt_of_lt_of_le hrHat0_close (min_le_right _ _)
      rw [← Real.dist_eq]
      exact hρ_weak hdist
    let Φ_f : (Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ) → ℝ := fun q ↦
      f ⟪WithLp.toLp 2 q.1, WithLp.toLp 2 q.2⟫_ℝ
    have hΦ_f_meas : Measurable Φ_f := by
      unfold Φ_f
      fun_prop
    have h_two_rep := twoReplica_integral_diagGibbs_eq (β := β) hspikes.1 hspikes.2
      hΦ_f_meas M_f (fun q ↦ hf_bdd _)
    have hlaw_eq_iter :
        ∫ x, f x ∂(diagOverlapLaw (by omega) lam β : Measure ℝ) =
        ∫ d₁, ∫ d₂, ∫ u₁, ∫ u₂, ∫ ζ₁, ∫ ζ₂,
          f ⟪WithLp.toLp 2 (sphereOfRadBetaDir (ζ₁, u₁, d₁)),
            WithLp.toLp 2 (sphereOfRadBetaDir (ζ₂, u₂, d₂))⟫_ℝ
          ∂μζ ∂μζ
          ∂(μu.tilted (fun u ↦ -a * (d₂ 0 * u)))
          ∂(μu.tilted (fun u ↦ -a * (d₁ 0 * u)))
          ∂μdG ∂μdG := by
      rw [hlaw_int]
      have htoLp_eq :
          (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 ×
              Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 ↦
            f (overlap p.1 p.2)) =
          fun p ↦ Φ_f (fun i ↦ p.1.val.ofLp i, fun i ↦ p.2.val.ofLp i) := by
        funext p
        dsimp [Φ_f]
        simp only [overlap_def]
      rw [htoLp_eq, h_two_rep]
    let I_pair : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
      twoReplicaPairIntegral m f a
    have hI_meas : Measurable (Function.uncurry I_pair) :=
      measurable_twoReplicaPairIntegral m f a M_f hf_bdd
    have hI_bdd : ∀ d₁ d₂, |I_pair d₁ d₂| ≤ M_f :=
      abs_twoReplicaPairIntegral_le m f a M_f hf_bdd
    have hL0_bdd : |∫ x, f x ∂(limitingOverlapLawAt (rHat 0) β c : Measure ℝ)| ≤ M_f := by
      calc |∫ x, f x ∂(limitingOverlapLawAt (rHat 0) β c : Measure ℝ)|
          ≤ ∫ x, |f x| ∂(limitingOverlapLawAt (rHat 0) β c : Measure ℝ) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _ : ℝ, M_f ∂(limitingOverlapLawAt (rHat 0) β c : Measure ℝ) :=
            integral_mono (Integrable.of_bound f.continuous.aestronglyMeasurable M_f
              (ae_of_all _ hf_bdd)).abs (integrable_const _) hf_bdd
        _ = M_f := by simp
    have hrHat_succ_le : ∀ i : Fin K, rHat i.succ ≤ (β * (J + J⁻¹ - 2))⁻¹ / (K : ℝ) := fun i ↦
      (simplexOptimizer_succ_pos_and_le hβ hJ hgrid i).2.trans_eq (by
        rw [mul_assoc, mul_inv, mul_comm ((K : ℝ)⁻¹), ← div_eq_mul_inv])
    have hCr_bulk_le : (β * (J + J⁻¹ - 2))⁻¹ / (K : ℝ) + epsTilde ≤
        (η / (24 * M_f)) * δ_bulk ^ 2 := by
      have hCr_eq : (β * (J + J⁻¹ - 2))⁻¹ / (K : ℝ) = C_r / (K : ℝ) := rfl
      have hsum : (η / (48 * M_f)) * δ_bulk ^ 2 + (η / (48 * M_f)) * δ_bulk ^ 2 =
          (η / (24 * M_f)) * δ_bulk ^ 2 := by
        field_simp [hM_f.ne']
        ring
      linarith [hCr_lt, heps_bulk, hCr_eq, hsum]
    have havg := avg_d_integral_close μdG hD_meas hI_meas hM_f hη hI_bdd hL0_bdd hD_compl
      (fun d₁ hd₁ d₂ hd₂ ↦ pair_d_good_integral_close hK hβ hJ hepsTilde_pos hδ_bulk_pos
        hM_f hη rfl heps_sqrt heps_tilt hrHat0_mem hf_bdd hδ_uc
        hrHat_succ_le hCr_bulk_le
        hd₁.1 hd₁.2.1 hd₁.2.2.1 hd₁.2.2.2
        hd₂.1 hd₂.2.1 hd₂.2.2.1)
    have hlaw_eq_pair :
        ∫ x, f x ∂(diagOverlapLaw (by omega) lam β : Measure ℝ) =
          ∫ d₁, ∫ d₂, I_pair d₁ d₂ ∂μdG ∂μdG := hlaw_eq_iter
    have htri_fin := abs_add_le
      ((∫ d₁, ∫ d₂, I_pair d₁ d₂ ∂μdG ∂μdG) -
        ∫ x, f x ∂(limitingOverlapLawAt (rHat 0) β c : Measure ℝ))
      ((∫ x, f x ∂(limitingOverlapLawAt (rHat 0) β c : Measure ℝ)) -
        ∫ x, f x ∂(limitingOverlapLaw β J c : Measure ℝ))
    have hsub_eq :
        (∫ d₁, ∫ d₂, I_pair d₁ d₂ ∂μdG ∂μdG) -
          ∫ x, f x ∂(limitingOverlapLaw β J c : Measure ℝ) =
        ((∫ d₁, ∫ d₂, I_pair d₁ d₂ ∂μdG ∂μdG) -
          ∫ x, f x ∂(limitingOverlapLawAt (rHat 0) β c : Measure ℝ)) +
        ((∫ x, f x ∂(limitingOverlapLawAt (rHat 0) β c : Measure ℝ)) -
          ∫ x, f x ∂(limitingOverlapLaw β J c : Measure ℝ)) := by ring
    rw [hlaw_eq_pair, hsub_eq]
    linarith

/-- **Theorem 2 (`\label{thm:over}`, almost sure random-matrix form, lines 189–203)**:
for any sequence of random interaction matrices `X : ∀ n, Ω → Matrix (Fin n) (Fin n) ℝ`
satisfying `HasTwoSpikeSemicircleRigidity` almost surely under `P` with `1 < J` and
`1 < β * J`, `overlapLaw (Nat.succ_pos n) (X (n + 1) ω) β → limitingOverlapLaw β J c`
weakly almost surely. -/
theorem ae_tendsto_overlapLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ∀ n, Ω → Matrix (Fin n) (Fin n) ℝ} {J c β : ℝ}
    (hJ : 1 < J) (hβJ : 1 < β * J)
    (hae : ∀ᵐ ω ∂P, HasTwoSpikeSemicircleRigidity (fun n ↦ X n ω) J c) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ overlapLaw (Nat.succ_pos n) (X (n + 1) ω) β)
      atTop (𝓝 (limitingOverlapLaw β J c)) := by
  refine Filter.Eventually.mono hae fun _ h ↦ ?_
  have h1 := tendsto_overlapLaw_of_hasTwoSpikeSemicircleRigidity hJ hβJ h
  beta_reduce at h1
  exact h1

/-- **Full RSB corollary (`\label{def:replica}`, line 203)**: under
`HasTwoSpikeSemicircleRigidity X J c` with `1 < J` and `1 < β * J`, the overlap distribution
sequence exhibits full replica symmetry breaking (`IsFullRSB`). -/
theorem isFullRSB_of_hasTwoSpikeSemicircleRigidity
    {X : ∀ n, Matrix (Fin n) (Fin n) ℝ} {J c β : ℝ}
    (hJ : 1 < J) (hβJ : 1 < β * J) (hrigid : HasTwoSpikeSemicircleRigidity X J c) :
    IsFullRSB (fun n : ℕ ↦ overlapLaw (Nat.succ_pos n) (X (n + 1)) β) :=
  isFullRSB_of_tendsto_noAtoms
    (tendsto_overlapLaw_of_hasTwoSpikeSemicircleRigidity hJ hβJ hrigid)
    (nullSingletonClass_limitingOverlapLaw hJ hβJ c)

/-- Almost sure full replica symmetry breaking for random interaction matrices satisfying
`HasTwoSpikeSemicircleRigidity` almost surely. -/
theorem ae_isFullRSB
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ∀ n, Ω → Matrix (Fin n) (Fin n) ℝ} {J c β : ℝ}
    (hJ : 1 < J) (hβJ : 1 < β * J)
    (hae : ∀ᵐ ω ∂P, HasTwoSpikeSemicircleRigidity (fun n ↦ X n ω) J c) :
    ∀ᵐ ω ∂P, IsFullRSB (fun n : ℕ ↦ overlapLaw (Nat.succ_pos n) (X (n + 1) ω) β) := by
  refine Filter.Eventually.mono hae fun _ h ↦ ?_
  have h1 := isFullRSB_of_hasTwoSpikeSemicircleRigidity hJ hβJ h
  beta_reduce at h1
  exact h1

end OverlapConvergence

end Papers.arxiv_2511_18439
