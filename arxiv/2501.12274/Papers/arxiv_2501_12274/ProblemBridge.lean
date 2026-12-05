module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avital Boruchovsky, Ohad Elishco, Ryan
   Gabrys, Anina Gruica, Itzhak Tamo, Eitan Yaakobi, "Making It to First: The Random Access
   Problem in DNA Storage", arXiv:2501.12274, https://arxiv.org/abs/2501.12274, DOI:
   https://doi.org/10.1109/tit.2026.3699871. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_12274.Defs
public import Papers.arxiv_2501_12274.MatrixReductions

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.FieldTheory.Finite.Basic
import PaperLib.Probability.CoveringHittingTimes.MeanHitting
import PaperLib.Probability.CoveringHittingTimes.MonotoneFamily
import Papers.arxiv_2501_12274.HittingFormula
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Equivalence of the Matrix and Projective-Distribution Random Access Problems

Establishes the empirical distribution embedding (`Tbar ≤ Tq`), rational matrix approximation of
projective distributions (`Tq ≤ Tbar`), the exact equivalence `Tq q k = Tbar q k = TbarField F k`,
and asymptotic `TAsymp` reduction helpers from Section 2 (`Preliminaries`) of Boruchovsky et al.,
"Making It to First: The Random Access Problem in DNA Storage" (`arXiv:2501.12274v2`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2501_12274

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

/-! ### Empirical projective distribution of a matrix (`Tbar ≤ Tq`) -/

private lemma infinitePiNat_eq_infinitePi {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] :
    (Measure.infinitePiNat fun _ : ℕ ↦ ν) = (Measure.infinitePi fun _ : ℕ ↦ ν) :=
  (Measure.isProjectiveLimit_infinitePiNat (fun _ : ℕ ↦ ν)).unique
    (Measure.isProjectiveLimit_infinitePi (fun _ : ℕ ↦ ν))

private lemma pos_width_of_rank_eq'' {F : Type*} [Field F] {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} (hG : G.rank = k) (hk : 0 < k) : 0 < n := by
  by_contra hn
  obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn
  have hzero : G.rank = 0 := by
    rw [Matrix.rank_eq_finrank_span_cols, Set.range_eq_empty, Submodule.span_empty, finrank_bot]
  omega

private lemma measurable_tauDist {F : Type*} [Field F] [Finite F] {k : ℕ}
    [m : MeasurableSpace (Projectivization F (Fin k → F))] (hm : m = ⊤) (i : Fin k) :
    Measurable (tauDist (F := F) i) := by
  classical
  subst hm
  let _ : MeasurableSpace (Projectivization F (Fin k → F)) := ⊤
  let _ : DiscreteMeasurableSpace (Projectivization F (Fin k → F)) := ⟨fun _ ↦ trivial⟩
  have heq : tauDist (F := F) i = MeasureTheory.familyHittingTime (recoveryFamilyPG i) := by
    ext ω; rw [tauDist_def, MeasureTheory.familyHittingTime_def]
    simp only [MeasureTheory.prefixFinset_def]
  rw [heq]; exact MeasureTheory.measurable_familyHittingTime (recoveryFamilyPG i)

private lemma tauDist_comp_toProj_eq_tauMatrix {F : Type*} [Field F] {k m : ℕ}
    (G : Matrix (Fin k) (Fin m) F) (hcol : ∀ j : Fin m, G.col j ≠ 0)
    (i : Fin k) (ω : ℕ → Fin m) :
    tauDist i (fun t ↦ Projectivization.mk F (G.col (ω t)) (hcol (ω t))) = tauMatrix G i ω := by
  classical
  let toProj : Fin m → Projectivization F (Fin k → F) := fun j ↦
    Projectivization.mk F (G.col j) (hcol j)
  apply WithTop.eq_of_forall_le_coe_iff; intro s
  change tauDist i (fun t ↦ toProj (ω t)) ≤ (s : WithTop ℕ) ↔ tauMatrix G i ω ≤ (s : WithTop ℕ)
  rw [tauDist_le_coe_iff, tauMatrix_le_coe_iff, mem_recoveryFamilyPG, mem_recoveryFamilyMatrix]
  have himg : (Finset.range s).image (fun t ↦ toProj (ω t)) =
      ((Finset.range s).image ω).image toProj := by ext P; simp
  have hsup : (⨆ P ∈ ((Finset.range s).image ω).image toProj, P.submodule) =
      Submodule.span F (G.col '' (((Finset.range s).image ω : Finset (Fin m)) : Set (Fin m))) := by
    have hleft : (⨆ P ∈ ((Finset.range s).image ω).image toProj, P.submodule) =
        ⨆ j ∈ (Finset.range s).image ω, (toProj j).submodule := by
      refine le_antisymm (iSup₂_le fun P hP ↦ ?_) (iSup₂_le fun j hj ↦ ?_)
      · rcases Finset.mem_image.mp hP with ⟨j, hj, rfl⟩
        exact le_iSup₂ (f := fun j _ ↦ (toProj j).submodule) j hj
      · exact le_iSup₂ (f := fun P _ ↦ P.submodule) (toProj j) (Finset.mem_image_of_mem _ hj)
    rw [hleft]
    have hsubm : ∀ j : Fin m, (toProj j).submodule = Submodule.span F {G.col j} := fun j ↦
      Projectivization.submodule_mk (G.col j) (hcol j)
    simp_rw [hsubm, ← Submodule.span_iUnion]
    congr 1; ext v; simp [eq_comm]
  rw [himg, hsup]

private lemma tauExpDist_empiricalPMF_eq_tauExpMatrix {F : Type*} [Field F] [Finite F]
    {k m : ℕ} (hm : 0 < m) (G : Matrix (Fin k) (Fin m) F) (hcol : ∀ j : Fin m, G.col j ≠ 0)
    (i : Fin k) :
    let _ : Fintype (Projectivization F (Fin k → F)) := Fintype.ofFinite _
    let _ : DecidableEq (Projectivization F (Fin k → F)) := Classical.decEq _
    let toProj : Fin m → Projectivization F (Fin k → F) := fun j ↦
      Projectivization.mk F (G.col j) (hcol j)
    let empF : Projectivization F (Fin k → F) → ℝ≥0∞ := fun P ↦
      ((Finset.univ.filter fun j : Fin m ↦ toProj j = P).card : ℝ≥0∞) / (m : ℝ≥0∞)
    have hsum : ∑ P : Projectivization F (Fin k → F), empF P = 1 := by
      simp_rw [empF, div_eq_mul_inv]
      rw [← Finset.sum_mul, ← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise
        (f := toProj) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _),
        Finset.card_fin, ← div_eq_mul_inv]
      exact ENNReal.div_self (Nat.cast_ne_zero.mpr hm.ne') (ENNReal.natCast_ne_top m)
    tauExpDist (PMF.ofFintype empF hsum) i = tauExpMatrix G i := by
  intro _ _ toProj empF hsum
  let μ : PMF (Projectivization F (Fin k → F)) := PMF.ofFintype empF hsum
  let _ : MeasurableSpace (Projectivization F (Fin k → F)) := ⊤
  let _ : MeasurableSingletonClass (Projectivization F (Fin k → F)) := ⟨fun _ ↦ trivial⟩
  have hmeas_toProj : Measurable toProj := measurable_of_finite toProj
  have hmap_μ : μ.toMeasure = (uniformOn (Set.univ : Set (Fin m))).map toProj := by
    refine Measure.ext_of_singleton fun P ↦ ?_
    rw [PMF.toMeasure_apply_singleton μ P (measurableSet_singleton P), PMF.ofFintype_apply,
      Measure.map_apply hmeas_toProj (measurableSet_singleton P),
      ProbabilityTheory.uniformOn_univ]
    have hpre : toProj ⁻¹' {P} = ((Finset.univ.filter fun j : Fin m ↦ toProj j = P :
        Finset (Fin m)) : Set (Fin m)) := by ext j; simp
    rw [hpre, Measure.count_apply_finset, Fintype.card_fin, ENNReal.div_eq_inv_mul, mul_comm]
    rfl
  have hprob_u : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin m))) :=
    have : NeZero m := ⟨hm.ne'⟩; inferInstance
  have : NeZero m := ⟨hm.ne'⟩
  have hmap_pi : (Measure.infinitePiNat fun _ : ℕ ↦ μ.toMeasure) =
      (iidColMeasure m).map (fun ω t ↦ toProj (ω t)) := by
    rw [infinitePiNat_eq_infinitePi, iidColMeasure_eq_infinitePi,
      Measure.infinitePi_map_pi _ (fun _ ↦ hmeas_toProj)]
    simp_rw [hmap_μ]
  rw [tauExpDist_eq_lintegral rfl μ i, hmap_pi, tauExpMatrix_eq_of_pos hm]
  have hmeas_tau : Measurable (fun ω ↦ ENat.toENNReal (tauDist (F := F) i ω)) :=
    (measurable_of_countable _).comp (measurable_tauDist rfl i)
  rw [MeasureTheory.lintegral_map hmeas_tau (by fun_prop)]
  refine lintegral_congr fun ω ↦ ?_
  rw [tauDist_comp_toProj_eq_tauMatrix]

/-- Every full-rank generator matrix `G` with `1 ≤ k` rows over a finite field `F` satisfies
`TbarField F k ≤ TmaxMatrix G`. -/
theorem TbarField_le_TmaxMatrix {F : Type*} [Field F] [Finite F] {k n : ℕ} (hk : 1 ≤ k)
    {G : Matrix (Fin k) (Fin n) F} (hG : G.rank = k) :
    TbarField F k ≤ TmaxMatrix G := by
  cases k with
  | zero => omega
  | succ k' =>
    let _ : Fintype F := Fintype.ofFinite F
    let G' := nonzeroSubmatrix G
    have hG' : G'.rank = k' + 1 := rank_nonzeroSubmatrix hG
    have hm : 0 < (nonzeroCols G).card := pos_width_of_rank_eq'' hG' (Nat.succ_pos k')
    have hcol' : ∀ c, G'.col c ≠ 0 := col_ne_zero_nonzeroSubmatrix G
    let _ : Fintype (Projectivization F (Fin (k' + 1) → F)) := Fintype.ofFinite _
    let _ : DecidableEq (Projectivization F (Fin (k' + 1) → F)) := Classical.decEq _
    let toProj : Fin (nonzeroCols G).card → Projectivization F (Fin (k' + 1) → F) := fun c ↦
      Projectivization.mk F (G'.col c) (hcol' c)
    let empF : Projectivization F (Fin (k' + 1) → F) → ℝ≥0∞ := fun P ↦
      ((Finset.univ.filter fun c ↦ toProj c = P).card : ℝ≥0∞) / ((nonzeroCols G).card : ℝ≥0∞)
    have hsum : ∑ P : Projectivization F (Fin (k' + 1) → F), empF P = 1 := by
      simp_rw [empF, div_eq_mul_inv]
      rw [← Finset.sum_mul, ← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise
        (f := toProj) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _),
        Finset.card_fin, ← div_eq_mul_inv]
      exact ENNReal.div_self (Nat.cast_ne_zero.mpr hm.ne')
        (ENNReal.natCast_ne_top (nonzeroCols G).card)
    have hdist : TmaxDist F (k' + 1) (PMF.ofFintype empF hsum) = TmaxMatrix G' := by
      simp only [TmaxDist_def, TmaxMatrix_def]
      exact iSup_congr fun i ↦ tauExpDist_empiricalPMF_eq_tauExpMatrix hm G' hcol' i
    exact (TbarField_le (PMF.ofFintype empF hsum)).trans
      (hdist.le.trans (TmaxMatrix_nonzeroSubmatrix_le hG))

/-- For any finite field `F` and `1 ≤ k`, `TbarField F k ≤ TqnField F n k`. -/
theorem TbarField_le_TqnField {F : Type*} [Field F] [Finite F] (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    TbarField F k ≤ TqnField F n k := by
  rw [TqnField_def]
  exact le_iInf₂ fun _ hG ↦ TbarField_le_TmaxMatrix hk hG

/-- For any finite field `F` of cardinality `q` and `1 ≤ k`, `TbarField F k ≤ Tq q k`. -/
theorem TbarField_le_Tq {F : Type*} [Field F] [Fintype F] {q k : ℕ}
    (hcard : Fintype.card F = q) (hk : 1 ≤ k) :
    TbarField F k ≤ Tq q k := by
  rw [Tq_def]
  refine Filter.le_liminf_of_le (by isBoundedDefault) (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [Tqn_eq_TqnField hcard]
  exact TbarField_le_TqnField n hk

/-! ### Rational matrix approximation of projective distributions (`Tq ≤ Tbar`) -/

private lemma recoveryFamilyPG_supp_of_TmaxDist_lt_top {F : Type*} [Field F] [Finite F]
    {k : ℕ} {μ : PMF (Projectivization F (Fin k → F))} (hfin : TmaxDist F k μ < ⊤)
    (i : Fin k) :
    let _ : Fintype (Projectivization F (Fin k → F)) := Fintype.ofFinite _
    let _ : DecidableEq (Projectivization F (Fin k → F)) := Classical.decEq _
    (Finset.univ.filter fun P : Projectivization F (Fin k → F) ↦ 0 < μ P) ∈
      recoveryFamilyPG i := by
  intro _ _
  let supp : Finset (Projectivization F (Fin k → F)) := Finset.univ.filter fun P ↦ 0 < μ P
  by_contra hnot
  let _ : MeasurableSpace (Projectivization F (Fin k → F)) := ⊤
  let _ : DiscreteMeasurableSpace (Projectivization F (Fin k → F)) := ⟨fun _ ↦ trivial⟩
  let ν : Measure (ℕ → Projectivization F (Fin k → F)) := Measure.infinitePiNat fun _ ↦ μ.toMeasure
  have hsum_supp : ∑ P ∈ supp, μ P = 1 := by
    have htot : ∑ P : Projectivization F (Fin k → F), μ P = 1 := by
      rw [← tsum_eq_sum (L := SummationFilter.unconditional _)
        (fun P hP ↦ absurd (Finset.mem_univ P) hP)]
      exact μ.tsum_coe
    rw [← htot]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun P _ hPs ↦ ?_
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
      nonpos_iff_eq_zero] at hPs
    exact hPs
  have hbound : ∀ m : ℕ, (m : ℝ≥0∞) ≤ tauExpDist μ i := fun m ↦ by
    let E : Set (ℕ → Projectivization F (Fin k → F)) :=
      (Finset.range m).restrict ⁻¹' (Set.univ.pi fun _ ↦ (supp : Set _))
    have hmeasPi :
        MeasurableSet (Set.univ.pi fun _ : Finset.range m ↦
          (supp : Set (Projectivization F (Fin k → F)))) :=
      MeasurableSet.univ_pi fun _ ↦ MeasurableSet.of_discrete
    have hmeasE : MeasurableSet E := hmeasPi.preimage (Finset.measurable_restrict _)
    have hνE : ν E = 1 := by
      rw [← Measure.map_apply (Finset.measurable_restrict _) hmeasPi,
        Measure.infinitePiNat_map_restrict _ (Finset.range m), Measure.pi_pi, Finset.prod_const,
        PMF.toMeasure_apply_finset μ supp, hsum_supp, one_pow]
    have hsub : E ⊆ {ω | ((m : ℕ) : WithTop ℕ) ≤ tauDist i ω} := by
      intro ω hω
      have himg : (Finset.range m).image ω ⊆ supp := by
        intro P hP
        rcases Finset.mem_image.mp hP with ⟨t, ht, rfl⟩
        exact hω ⟨t, ht⟩ (Set.mem_univ _)
      have hnot_img : (Finset.range m).image ω ∉ recoveryFamilyPG i := fun hrec ↦
        hnot (isUpperSet_recoveryFamilyPG i himg hrec)
      have hsucc : ((m + 1 : ℕ) : WithTop ℕ) ≤ tauDist i ω :=
        (coe_succ_le_tauDist_iff i ω m).mpr hnot_img
      exact le_trans (WithTop.coe_le_coe.mpr (Nat.le_succ m)) hsucc
    have hm_le : (m : ℝ≥0∞) * ν E ≤ ∫⁻ ω, ENat.toENNReal (tauDist i ω) ∂ν := by
      calc (m : ℝ≥0∞) * ν E
          = ∫⁻ _ in E, (m : ℝ≥0∞) ∂ν := (MeasureTheory.setLIntegral_const E m).symm
        _ ≤ ∫⁻ ω in E, ENat.toENNReal (tauDist i ω) ∂ν :=
            MeasureTheory.setLIntegral_mono' hmeasE fun ω hω ↦ by
              have hle : ((m : ℕ) : ℕ∞) ≤ (tauDist i ω : ℕ∞) := hsub hω
              rw [← ENat.toENNReal_coe m]
              exact ENat.toENNReal_mono hle
        _ ≤ ∫⁻ ω, ENat.toENNReal (tauDist i ω) ∂ν := MeasureTheory.setLIntegral_le_lintegral _ _
    rw [tauExpDist_eq_lintegral rfl μ i]
    simpa [hνE] using hm_le
  have htop_le : (⊤ : ℝ≥0∞) ≤ tauExpDist μ i := by
    rw [← ENNReal.iSup_natCast]
    exact iSup_le hbound
  exact hfin.not_ge (htop_le.trans (tauExpDist_le_TmaxDist μ i))

private lemma tailSet_eq_preimage_restrict {F : Type*} [Field F] {k : ℕ}
    (i : Fin k) (m : ℕ) :
    let _ : DecidableEq (Projectivization F (Fin k → F)) := Classical.decEq _
    {ω : ℕ → Projectivization F (Fin k → F) | ((m : ℕ) : WithTop ℕ) < tauDist i ω} =
      (Finset.range m).restrict ⁻¹'
        {x : Finset.range m → Projectivization F (Fin k → F) |
          Finset.univ.image x ∉ recoveryFamilyPG i} := by
  intro _
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  have hiff : ((m : ℕ) : WithTop ℕ) < tauDist i ω ↔ ((m + 1 : ℕ) : WithTop ℕ) ≤ tauDist i ω := by
    cases tauDist i ω with
    | top => simp [WithTop.natCast_lt_top]
    | coe a =>
      change ((m : ℕ) : WithTop ℕ) < (a : WithTop ℕ) ↔ ((m + 1 : ℕ) : WithTop ℕ) ≤ (a : WithTop ℕ)
      exact (Nat.cast_lt (α := WithTop ℕ)).trans
        (Nat.lt_iff_add_one_le.trans (Nat.cast_le (α := WithTop ℕ)).symm)
  rw [hiff, coe_succ_le_tauDist_iff]
  have himg : (Finset.range m).image ω = Finset.univ.image ((Finset.range m).restrict ω) := by
    ext P; simp [Finset.restrict_def]
  rw [himg]

private noncomputable def tailProbPG {F : Type*} [Field F] {k : ℕ}
    (μ : PMF (Projectivization F (Fin k → F))) (i : Fin k) (m : ℕ) : ℝ :=
  let _ : MeasurableSpace (Projectivization F (Fin k → F)) := ⊤
  ((Measure.infinitePiNat fun _ : ℕ ↦ μ.toMeasure)
    {ω | ((m : ℕ) : WithTop ℕ) < tauDist i ω}).toReal

private lemma tailProbPG_nonneg {F : Type*} [Field F] {k : ℕ}
    (μ : PMF (Projectivization F (Fin k → F))) (i : Fin k) (m : ℕ) :
    0 ≤ tailProbPG μ i m :=
  ENNReal.toReal_nonneg

private lemma tailProbPG_eq_sum {F : Type*} [Field F] [Finite F] {k : ℕ}
    (μ : PMF (Projectivization F (Fin k → F))) (i : Fin k) (m : ℕ) :
    let _ : Fintype (Projectivization F (Fin k → F)) := Fintype.ofFinite _
    let _ : DecidableEq (Projectivization F (Fin k → F)) := Classical.decEq _
    let _ : DecidablePred (fun S : Finset (Projectivization F (Fin k → F)) ↦
      S ∈ recoveryFamilyPG i) := Classical.decPred _
    tailProbPG μ i m =
      ∑ x : Finset.range m → Projectivization F (Fin k → F),
        if Finset.univ.image x ∉ recoveryFamilyPG i then
          ∏ t : Finset.range m, (μ (x t)).toReal
        else 0 := by
  classical
  intro _ _ _
  let _ : MeasurableSpace (Projectivization F (Fin k → F)) := ⊤
  let _ : DiscreteMeasurableSpace (Projectivization F (Fin k → F)) := ⟨fun _ ↦ trivial⟩
  let I := Finset.range m
  let S : Finset (I → Projectivization F (Fin k → F)) :=
    Finset.univ.filter fun x ↦ Finset.univ.image x ∉ recoveryFamilyPG i
  have hS : {ω : ℕ → Projectivization F (Fin k → F) | ((m : ℕ) : WithTop ℕ) < tauDist i ω} =
      I.restrict ⁻¹' (S : Set (I → Projectivization F (Fin k → F))) := by
    rw [tailSet_eq_preimage_restrict]
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_coe, S, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rfl
  have hmeasS : MeasurableSet (S : Set (I → Projectivization F (Fin k → F))) :=
    (Set.toFinite _).measurableSet
  have hpi : (Measure.infinitePiNat fun _ : ℕ ↦ μ.toMeasure)
      {ω | ((m : ℕ) : WithTop ℕ) < tauDist i ω} =
      ∑ x ∈ S, ∏ t : I, μ (x t) := by
    rw [hS, ← Measure.map_apply (Finset.measurable_restrict I) hmeasS,
      Measure.infinitePiNat_map_restrict _ I]
    have hbi : (S : Set (I → Projectivization F (Fin k → F))) = ⋃ x ∈ S, ({x} : Set _) := by
      ext x; simp
    have hdisj : Set.PairwiseDisjoint (S : Set (I → Projectivization F (Fin k → F)))
        fun x ↦ ({x} : Set _) := fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy
    rw [hbi, measure_biUnion_finset hdisj (fun x _ ↦ measurableSet_singleton x)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hbox : ({x} : Set (I → Projectivization F (Fin k → F))) =
        Set.univ.pi fun t : I ↦ ({x t} : Set _) := by
      ext y; simp [funext_iff]
    rw [hbox, Measure.pi_pi]
    exact Finset.prod_congr rfl fun t _ ↦ PMF.toMeasure_apply_singleton μ (x t)
      (measurableSet_singleton (x t))
  simp only [tailProbPG, hpi]
  rw [ENNReal.toReal_sum (fun x _ ↦ ENNReal.prod_ne_top fun t _ ↦ μ.apply_ne_top (x t))]
  dsimp only [S, I]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs <;> simp [ENNReal.toReal_prod]

private lemma tauExpDist_eq_tsum_ofReal_tailProbPG {F : Type*} [Field F] [Finite F] {k : ℕ}
    (μ : PMF (Projectivization F (Fin k → F))) (i : Fin k) :
    tauExpDist μ i = ∑' m : ℕ, ENNReal.ofReal (tailProbPG μ i m) := by
  let _ : MeasurableSpace (Projectivization F (Fin k → F)) := ⊤
  let ν : Measure (ℕ → Projectivization F (Fin k → F)) := Measure.infinitePiNat fun _ ↦ μ.toMeasure
  rw [tauExpDist_eq_lintegral rfl μ i,
    lintegral_toENNReal_eq_tsum_measure_gt ν (measurable_tauDist rfl i)]
  refine tsum_congr fun m ↦ ?_
  have hne : ν {ω | ((m : ℕ) : WithTop ℕ) < tauDist i ω} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one
  exact (ENNReal.ofReal_toReal hne).symm

private lemma toReal_tauExpDist_eq_of_summable_tailProbPG {F : Type*} [Field F] [Finite F] {k : ℕ}
    {μ : PMF (Projectivization F (Fin k → F))} (i : Fin k)
    (hsum : Summable (tailProbPG μ i)) :
    tauExpDist μ i = ENNReal.ofReal (∑' m : ℕ, tailProbPG μ i m) ∧
      (tauExpDist μ i).toReal = ∑' m : ℕ, tailProbPG μ i m := by
  have heq : tauExpDist μ i = ENNReal.ofReal (∑' m : ℕ, tailProbPG μ i m) := by
    rw [tauExpDist_eq_tsum_ofReal_tailProbPG,
      ENNReal.ofReal_tsum_of_nonneg (tailProbPG_nonneg μ i) hsum]
  exact ⟨heq, heq ▸ ENNReal.toReal_ofReal (tsum_nonneg (tailProbPG_nonneg μ i))⟩

private lemma tailProbPG_le_pow_div {F : Type*} [Field F] [Finite F] {k : ℕ}
    {supp : Finset (Projectivization F (Fin k → F))} (hsupp_ne : supp.Nonempty)
    {i : Fin k} (hsupp_rec : supp ∈ recoveryFamilyPG i)
    {δ : ℝ} (hδ_nn : 0 ≤ δ) (hδ_le : δ ≤ 1)
    (η : PMF (Projectivization F (Fin k → F)))
    (hη_ge : ∀ P ∈ supp, δ ≤ (η P).toReal) (m : ℕ) :
    tailProbPG η i m ≤ (1 - δ ^ supp.card) ^ (m / supp.card) := by
  classical
  let D : ℕ := supp.card
  have hD_pos : 0 < D := Finset.card_pos.mpr hsupp_ne
  let _ : MeasurableSpace (Projectivization F (Fin k → F)) := ⊤
  let _ : DiscreteMeasurableSpace (Projectivization F (Fin k → F)) := ⟨fun _ ↦ trivial⟩
  let ν : Measure (ℕ → Projectivization F (Fin k → F)) := Measure.infinitePiNat fun _ ↦ η.toMeasure
  let e : Fin D ≃ supp := supp.equivFin.symm
  let t : ℕ := m / D
  let eD : ℕ × Fin D ≃ ℕ :=
    { toFun := fun p ↦ p.1 * D + p.2.1
      invFun := fun r ↦ (r / D, ⟨r % D, Nat.mod_lt r hD_pos⟩)
      left_inv := fun ⟨j, r, hr⟩ ↦ by
        have hmul : j * D + r = r + D * j := by rw [Nat.mul_comm, Nat.add_comm]
        ext
        · simp [hmul, Nat.add_mul_div_left _ _ hD_pos, Nat.div_eq_of_lt hr]
        · simp [hmul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
      right_inv := fun r ↦ by simpa [Nat.mul_comm] using Nat.div_add_mod r D }
  let φ : (ℕ → Projectivization F (Fin k → F)) → (ℕ → Fin D → Projectivization F (Fin k → F)) :=
    fun ω j r ↦ ω (j * D + r.1)
  have hφ_eq : φ = (MeasurableEquiv.curry ℕ (Fin D) (Projectivization F (Fin k → F))) ∘
      (MeasurableEquiv.piCongrLeft (fun _ ↦ Projectivization F (Fin k → F)) eD).symm := by
    ext ω j r; rfl
  let μ₀ : Measure (Fin D → Projectivization F (Fin k → F)) :=
    Measure.infinitePi fun _ : Fin D ↦ η.toMeasure
  have hν_eq : ν = Measure.infinitePi fun _ : ℕ ↦ η.toMeasure :=
    infinitePiNat_eq_infinitePi η.toMeasure
  have hφ_map : ν.map φ = Measure.infinitePi fun _ : ℕ ↦ μ₀ := by
    rw [hν_eq, hφ_eq, ← Measure.map_map (by fun_prop) (by fun_prop)]
    have hmap1 : (Measure.infinitePi fun _ : ℕ ↦ η.toMeasure).map
        (MeasurableEquiv.piCongrLeft (fun _ ↦ Projectivization F (Fin k → F)) eD).symm =
        Measure.infinitePi fun _ : ℕ × Fin D ↦ η.toMeasure := by
      rw [MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq]
      have hsymm : ((MeasurableEquiv.piCongrLeft
          (fun _ ↦ Projectivization F (Fin k → F)) eD).symm).symm =
          MeasurableEquiv.piCongrLeft (fun _ ↦ Projectivization F (Fin k → F)) eD := rfl
      rw [hsymm]
      exact (Measure.infinitePi_map_piCongrLeft (fun _ ↦ η.toMeasure) eD).symm
    rw [hmap1]
    exact Measure.infinitePi_map_curry fun _ _ ↦ η.toMeasure
  let target : Fin D → Projectivization F (Fin k → F) := fun r ↦ (e r).1
  let T : Set (Fin D → Projectivization F (Fin k → F)) := {f | f ≠ target}
  have hT_compl : Tᶜ = ((Finset.univ : Finset (Fin D)) : Set (Fin D)).pi
      fun r ↦ ({target r} : Set _) := by
    ext f
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, Set.mem_pi, Finset.coe_univ,
      Set.mem_univ, Set.mem_singleton_iff, true_implies, T, funext_iff]
  have hμ₀_compl : μ₀ Tᶜ = ∏ r : Fin D, η (target r) := by
    rw [hT_compl, Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton _]
    exact Finset.prod_congr rfl fun r _ ↦
      PMF.toMeasure_apply_singleton η _ (measurableSet_singleton _)
  have hμ₀_T : μ₀ T = 1 - ∏ r : Fin D, η (target r) := by
    have hprob : IsProbabilityMeasure μ₀ := inferInstance
    have hcompl := prob_compl_eq_one_sub (μ := μ₀) (Set.toFinite Tᶜ).measurableSet
    rwa [compl_compl, hμ₀_compl] at hcompl
  have hsub : {ω : ℕ → Projectivization F (Fin k → F) | ((m : ℕ) : WithTop ℕ) < tauDist i ω} ⊆
      φ ⁻¹' ((Finset.range t : Set ℕ).pi fun _ ↦ T) := by
    intro ω hω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    intro j hj
    by_contra hnot
    simp only [Set.mem_ofPred_eq, not_not, T, φ] at hnot
    have hsupp_sub : supp ⊆ (Finset.range m).image ω := by
      intro P hP
      let r : Fin D := e.symm ⟨P, hP⟩
      have hjD : j * D + r.1 < m := by
        have hstep1 : j * D + r.1 < (j + 1) * D := by
          rw [Nat.add_mul, one_mul]; omega
        have hstep2 : (j + 1) * D ≤ t * D := Nat.mul_le_mul_right D hj
        have hstep3 : t * D ≤ m := Nat.div_mul_le_self m D
        omega
      refine Finset.mem_image.mpr ⟨j * D + r.1, Finset.mem_range.mpr hjD, ?_⟩
      have hr_eq := congrFun hnot r
      simpa [target, r] using hr_eq
    have hmem : (Finset.range m).image ω ∈ recoveryFamilyPG i :=
      isUpperSet_recoveryFamilyPG i hsupp_sub hsupp_rec
    have hle_tau : tauDist i ω ≤ (m : WithTop ℕ) := (tauDist_le_coe_iff i ω m).mpr hmem
    exact not_lt_of_ge hle_tau hω
  have hmeas_T : MeasurableSet ((Finset.range t : Set ℕ).pi fun _ ↦ T) :=
    .pi (Finset.countable_toSet _) fun _ _ ↦ (Set.toFinite _).measurableSet
  have hν_le : ν {ω | ((m : ℕ) : WithTop ℕ) < tauDist i ω} ≤ (μ₀ T) ^ t := by
    calc ν {ω | ((m : ℕ) : WithTop ℕ) < tauDist i ω}
        ≤ ν (φ ⁻¹' ((Finset.range t : Set ℕ).pi fun _ ↦ T)) := measure_mono hsub
      _ = (ν.map φ) ((Finset.range t : Set ℕ).pi fun _ ↦ T) := by
          rw [Measure.map_apply (by fun_prop) hmeas_T]
      _ = (Measure.infinitePi fun _ : ℕ ↦ μ₀) ((Finset.range t : Set ℕ).pi fun _ ↦ T) := by
          rw [hφ_map]
      _ = (μ₀ T) ^ t := by
          rw [Measure.infinitePi_pi _ fun _ _ ↦ (Set.toFinite _).measurableSet,
            Finset.prod_const, Finset.card_range]
  have hρ_nn : 0 ≤ 1 - δ ^ D := sub_nonneg.mpr (pow_le_one₀ hδ_nn hδ_le)
  have hμ₀_le : μ₀ T ≤ ENNReal.ofReal (1 - δ ^ D) := by
    rw [hμ₀_T, ENNReal.ofReal_sub _ (pow_nonneg hδ_nn D), ENNReal.ofReal_one,
      ENNReal.ofReal_pow hδ_nn]
    refine tsub_le_tsub_left ?_ 1
    have hprod_le : (ENNReal.ofReal δ) ^ D ≤ ∏ r : Fin D, η (target r) := by
      have hconst : (ENNReal.ofReal δ) ^ D = ∏ _r : Fin D, ENNReal.ofReal δ := by
        rw [Finset.prod_const, Finset.card_fin]
      rw [hconst]
      refine Finset.prod_le_prod fun r _ ↦ ?_
      have hr_le : ENNReal.ofReal δ ≤ ENNReal.ofReal (η (target r)).toReal :=
        ENNReal.ofReal_le_ofReal (hη_ge (target r) (e r).2)
      rwa [ENNReal.ofReal_toReal (η.apply_ne_top _)] at hr_le
    exact hprod_le
  have hpow_le :
      ν {ω | ((m : ℕ) : WithTop ℕ) < tauDist i ω} ≤ ENNReal.ofReal ((1 - δ ^ D) ^ t) := by
    refine hν_le.trans ((pow_left_mono t hμ₀_le).trans_eq ?_)
    exact (ENNReal.ofReal_pow hρ_nn t).symm
  exact ENNReal.toReal_le_of_le_ofReal (pow_nonneg hρ_nn t) hpow_le

private lemma summable_pow_nat_div {ρ : ℝ} (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1) {D : ℕ}
    (hD : 0 < D) :
    Summable fun m : ℕ ↦ ρ ^ (m / D) := by
  let e : ℕ × Fin D ≃ ℕ :=
    { toFun := fun p ↦ p.1 * D + p.2.1
      invFun := fun m ↦ (m / D, ⟨m % D, Nat.mod_lt m hD⟩)
      left_inv := fun ⟨j, r, hr⟩ ↦ by
        have hmul : j * D + r = r + D * j := by rw [Nat.mul_comm, Nat.add_comm]
        ext
        · simp [hmul, Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt hr]
        · simp [hmul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
      right_inv := fun m ↦ by simpa [Nat.mul_comm] using Nat.div_add_mod m D }
  rw [← e.summable_iff]
  have hcomp : ((fun m : ℕ ↦ ρ ^ (m / D)) ∘ e) = fun p : ℕ × Fin D ↦ ρ ^ p.1 := by
    ext ⟨j, r, hr⟩
    have hmul : j * D + r = r + D * j := by rw [Nat.mul_comm, Nat.add_comm]
    dsimp [e]
    rw [hmul, Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt hr, zero_add]
  rw [hcomp]
  have hinner : Summable fun j : ℕ ↦ ρ ^ j := summable_geometric_of_lt_one hρ_nn hρ_lt
  exact (summable_prod_of_nonneg (fun p ↦ pow_nonneg hρ_nn p.1)).mpr
    ⟨fun _ ↦ Summable.of_finite, by
      simpa only [tsum_fintype, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, smul_eq_mul] using
        hinner.const_smul (D : ℝ)⟩

/-- For any finite field `F` of cardinality `q` and any projective distribution `μ`,
`Tq q k ≤ TmaxDist F k μ`. -/
theorem Tq_le_TmaxDist {F : Type*} [Field F] [Fintype F] {q k : ℕ}
    (hcard : Fintype.card F = q) (μ : PMF (Projectivization F (Fin k → F))) :
    Tq q k ≤ TmaxDist F k μ := by
  classical
  cases k with
  | zero =>
    have h0 : Tq q 0 = 0 := by
      rw [Tq_def]
      refine le_antisymm ?_ bot_le
      refine Filter.liminf_le_of_frequently_le (Filter.Frequently.of_forall fun n ↦ ?_)
      rw [Tqn_eq_TqnField hcard]
      let G₀ : Matrix (Fin 0) (Fin n) F := Matrix.of fun i _ ↦ Fin.elim0 i
      have hrank₀ : G₀.rank = 0 := by
        rw [Matrix.rank_eq_finrank_span_cols]
        exact Nat.le_zero.mp ((Submodule.finrank_le _).trans_eq (by simp))
      have hT₀ : TmaxMatrix G₀ = 0 := by simp [TmaxMatrix_def]
      exact (TqnField_le_of_rank_eq hrank₀).trans_eq hT₀
    exact h0.le.trans bot_le
  | succ k' =>
    by_cases htop : TmaxDist F (k' + 1) μ = ⊤
    · rw [htop]; exact le_top
    have hfin : TmaxDist F (k' + 1) μ < ⊤ := lt_top_iff_ne_top.mpr htop
    let _ : Fintype (Projectivization F (Fin (k' + 1) → F)) := Fintype.ofFinite _
    let _ : MeasurableSpace (Projectivization F (Fin (k' + 1) → F)) := ⊤
    let supp : Finset (Projectivization F (Fin (k' + 1) → F)) :=
      Finset.univ.filter fun P ↦ 0 < μ P
    have hsupp_rec : ∀ i : Fin (k' + 1), supp ∈ recoveryFamilyPG i := fun i ↦ by
      simpa [supp] using recoveryFamilyPG_supp_of_TmaxDist_lt_top hfin i
    have hsupp_ne : supp.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      exact empty_notMem_recoveryFamilyPG (0 : Fin (k' + 1)) (hempty ▸ hsupp_rec 0)
    let D : ℕ := supp.card
    have hD_pos : 0 < D := Finset.card_pos.mpr hsupp_ne
    have hsum_real : ∑ P ∈ supp, (μ P).toReal = 1 := by
      have htot : ∑ P : Projectivization F (Fin (k' + 1) → F), μ P = 1 := by
        rw [← tsum_eq_sum (L := SummationFilter.unconditional _)
          (fun P hP ↦ absurd (Finset.mem_univ P) hP)]
        exact μ.tsum_coe
      have hsupp_eq : ∑ P ∈ supp, μ P = 1 := by
        rw [← htot]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun P _ hPs ↦ ?_
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
          nonpos_iff_eq_zero] at hPs
        exact hPs
      rw [← ENNReal.toReal_sum (fun P _ ↦ μ.apply_ne_top P), hsupp_eq, ENNReal.toReal_one]
    let mMin : ℝ := supp.inf' hsupp_ne fun P ↦ (μ P).toReal
    have hmMin_pos : 0 < mMin := by
      rw [Finset.lt_inf'_iff]
      intro P hP
      have hpos : 0 < μ P := (Finset.mem_filter.mp hP).2
      exact ENNReal.toReal_pos hpos.ne' (μ.apply_ne_top P)
    have hmMin_le_one : mMin ≤ 1 := by
      obtain ⟨P₀, hP₀⟩ := hsupp_ne
      exact (Finset.inf'_le (fun P ↦ (μ P).toReal) hP₀).trans
        (ENNReal.toReal_mono ENNReal.one_ne_top (μ.coe_le_one P₀))
    let δ : ℝ := (1 / 2) * mMin
    have hδ_pos : 0 < δ := by positivity
    have hδ_le_half : δ ≤ 1 / 2 := by dsimp [δ]; linarith
    have hδ_le_one : δ ≤ 1 := by linarith
    let ρ : ℝ := 1 - δ ^ D
    have hδD_pos : 0 < δ ^ D := pow_pos hδ_pos D
    have hρ_nn : 0 ≤ ρ := by
      dsimp [ρ]
      exact sub_nonneg.mpr (pow_le_one₀ hδ_pos.le hδ_le_one)
    have hρ_lt : ρ < 1 := by dsimp [ρ]; linarith
    let c : ℕ → Projectivization F (Fin (k' + 1) → F) → ℕ := fun N P ↦
      if P ∈ supp then Nat.ceil ((N : ℝ) * (μ P).toReal) else 0
    let n : ℕ → ℕ := fun N ↦ ∑ P ∈ supp, c N P
    have hc_pos : ∀ {N : ℕ} {P}, 1 ≤ N → P ∈ supp → 1 ≤ c N P := by
      intro N P hN hP
      simp only [c, hP, ↓reduceIte, Nat.one_le_ceil_iff]
      have hμP : 0 < (μ P).toReal :=
        ENNReal.toReal_pos (Finset.mem_filter.mp hP).2.ne' (μ.apply_ne_top P)
      exact mul_pos (Nat.cast_pos.mpr hN) hμP
    have hn_ge : ∀ N : ℕ, N ≤ n N := fun N ↦ by
      have hreal : (N : ℝ) ≤ (n N : ℝ) := by
        calc (N : ℝ)
            = (N : ℝ) * ∑ P ∈ supp, (μ P).toReal := by rw [hsum_real, mul_one]
          _ = ∑ P ∈ supp, (N : ℝ) * (μ P).toReal := Finset.mul_sum _ _ _
          _ ≤ ∑ P ∈ supp, (c N P : ℝ) := Finset.sum_le_sum fun P hP ↦ by
                simp only [c, hP, ↓reduceIte]; exact Nat.le_ceil _
          _ = (n N : ℝ) := by simp [n]
      exact_mod_cast hreal
    have hn_lt : ∀ N : ℕ, (n N : ℝ) < N + D := fun N ↦ by
      have hlt_each : ∀ P ∈ supp, (c N P : ℝ) < (N : ℝ) * (μ P).toReal + 1 := fun P hP ↦ by
        simp only [c, hP, ↓reduceIte]
        exact Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg N) ENNReal.toReal_nonneg)
      calc (n N : ℝ)
          = ∑ P ∈ supp, (c N P : ℝ) := by simp [n]
        _ < ∑ P ∈ supp, ((N : ℝ) * (μ P).toReal + 1) :=
            Finset.sum_lt_sum_of_nonempty hsupp_ne hlt_each
        _ = (N : ℝ) * ∑ P ∈ supp, (μ P).toReal + D := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = N + D := by rw [hsum_real, mul_one]
    let μN : ℕ → PMF (Projectivization F (Fin (k' + 1) → F)) := fun N ↦
      if hN : 1 ≤ N then
        have hn_pos : 0 < n N := lt_of_lt_of_le hN (hn_ge N)
        let fN : Projectivization F (Fin (k' + 1) → F) → ℝ≥0∞ := fun P ↦
          ((c N P : ℝ≥0∞) / (n N : ℝ≥0∞))
        have hfN : ∑ P : Projectivization F (Fin (k' + 1) → F), fN P = 1 := by
          simp_rw [fN, div_eq_mul_inv]
          rw [← Finset.sum_mul, ← Nat.cast_sum]
          have hsum_c : ∑ P : Projectivization F (Fin (k' + 1) → F), c N P = n N := by
            dsimp only [n]
            symm
            refine Finset.sum_subset (Finset.subset_univ supp) fun P _ hPs ↦ ?_
            simp [c, hPs]
          rw [hsum_c, ← div_eq_mul_inv]
          exact ENNReal.div_self (Nat.cast_ne_zero.mpr hn_pos.ne') (ENNReal.natCast_ne_top (n N))
        PMF.ofFintype fN hfN
      else μ
    have hμN_apply : ∀ {N : ℕ}, 1 ≤ N → ∀ P, μN N P = (c N P : ℝ≥0∞) / (n N : ℝ≥0∞) := by
      intro N hN P
      simp [μN, hN]
    have hμN_real_ge : ∀ {N : ℕ}, D ≤ N → ∀ P ∈ supp, δ ≤ (μN N P).toReal := by
      intro N hND P hP
      have hN1 : 1 ≤ N := le_trans hD_pos hND
      have hn_pos : 0 < (n N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hN1 (hn_ge N))
      rw [hμN_apply hN1, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
      have hnum : (N : ℝ) * mMin ≤ (c N P : ℝ) := by
        calc (N : ℝ) * mMin
            ≤ (N : ℝ) * (μ P).toReal := mul_le_mul_of_nonneg_left
                (Finset.inf'_le (fun Q ↦ (μ Q).toReal) hP) (Nat.cast_nonneg N)
          _ ≤ (c N P : ℝ) := by simp only [c, hP, ↓reduceIte]; exact Nat.le_ceil _
      have hden : (n N : ℝ) ≤ 2 * (N : ℝ) := by
        have hD_le : (D : ℝ) ≤ N := Nat.cast_le.mpr hND
        linarith [hn_lt N]
      calc δ
          = (N : ℝ) * mMin / (2 * (N : ℝ)) := by
              have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              dsimp [δ]; field_simp [hN0]
        _ ≤ (c N P : ℝ) / (n N : ℝ) := div_le_div₀ (by positivity) hnum hn_pos hden
    have hμN_tendsto :
        ∀ P, Filter.Tendsto (fun N ↦ (μN N P).toReal) Filter.atTop (𝓝 (μ P).toReal) := by
      intro P
      by_cases hP : P ∈ supp
      · have hev : ∀ᶠ N in Filter.atTop, 1 ≤ N := Filter.eventually_ge_atTop 1
        have h_lo : ∀ᶠ N : ℕ in Filter.atTop,
            ((N : ℝ) / ((N : ℝ) + D)) * (μ P).toReal ≤ (μN N P).toReal := by
          filter_upwards [hev] with N hN
          rw [hμN_apply hN, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
          have hnum : (N : ℝ) * (μ P).toReal ≤ (c N P : ℝ) := by
            simp only [c, hP, ↓reduceIte]; exact Nat.le_ceil _
          have hn_pos : 0 < (n N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hN (hn_ge N))
          calc ((N : ℝ) / ((N : ℝ) + D)) * (μ P).toReal
              = ((N : ℝ) * (μ P).toReal) / ((N : ℝ) + D) := by ring
            _ ≤ (c N P : ℝ) / (n N : ℝ) :=
                div_le_div₀ (Nat.cast_nonneg (c N P))
                  hnum hn_pos (hn_lt N).le
        have h_hi : ∀ᶠ N : ℕ in Filter.atTop, (μN N P).toReal ≤ (μ P).toReal + (N : ℝ)⁻¹ := by
          filter_upwards [hev] with N hN
          rw [hμN_apply hN, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
          have hnum : (c N P : ℝ) ≤ (N : ℝ) * (μ P).toReal + 1 := by
            simp only [c, hP, ↓reduceIte]
            exact (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg N)
              ENNReal.toReal_nonneg)).le
          have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
          have hn_ge_real : (N : ℝ) ≤ (n N : ℝ) := Nat.cast_le.mpr (hn_ge N)
          calc (c N P : ℝ) / (n N : ℝ)
              ≤ ((N : ℝ) * (μ P).toReal + 1) / (N : ℝ) :=
                  div_le_div₀ (by positivity) hnum hN_pos hn_ge_real
            _ = (μ P).toReal + (N : ℝ)⁻¹ := by
                have hN0 : (N : ℝ) ≠ 0 := hN_pos.ne'
                field_simp [hN0]
        have hlim_lo : Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) / ((N : ℝ) + D)) * (μ P).toReal)
            Filter.atTop (𝓝 (μ P).toReal) := by
          have hdiv : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) / ((N : ℝ) + D)) Filter.atTop (𝓝 1) := by
            have hev0 : ∀ᶠ N : ℕ in Filter.atTop,
                (N : ℝ) / ((N : ℝ) + D) = (1 + (D : ℝ) * (N : ℝ)⁻¹)⁻¹ := by
              filter_upwards [hev] with N hN
              have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              have hND : (N : ℝ) + D ≠ 0 := by positivity
              field_simp [hN0, hND]
            have hinv : Filter.Tendsto (fun N : ℕ ↦ (1 + (D : ℝ) * (N : ℝ)⁻¹)⁻¹)
                Filter.atTop (𝓝 ((1 + (D : ℝ) * 0)⁻¹)) :=
              (tendsto_const_nhds.add (tendsto_const_nhds.mul
                (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))).inv₀ (by norm_num)
            exact (hinv.congr' (hev0.mono fun _ h ↦ h.symm)).trans (by norm_num)
          simpa using hdiv.mul_const (μ P).toReal
        have hlim_hi : Filter.Tendsto (fun N : ℕ ↦ (μ P).toReal + (N : ℝ)⁻¹)
            Filter.atTop (𝓝 (μ P).toReal) := by
          simpa using (tendsto_const_nhds (x := (μ P).toReal)).add
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi h_lo h_hi
      · have hμP : (μ P).toReal = 0 := by
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
            nonpos_iff_eq_zero] at hP
          simp [hP]
        have hev0 : ∀ᶠ N in Filter.atTop, (μN N P).toReal = 0 := by
          filter_upwards [Filter.eventually_ge_atTop 1] with N hN
          rw [hμN_apply hN, show c N P = 0 by simp [c, hP]]
          simp
        rw [hμP]
        exact tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm)
    have hμ_ge_delta : ∀ P ∈ supp, δ ≤ (μ P).toReal := fun P hP ↦ by
      have hm_le := Finset.inf'_le (fun Q ↦ (μ Q).toReal) hP
      dsimp [δ, mMin] at hm_le ⊢
      linarith
    have hsumm_pow : Summable fun m : ℕ ↦ ρ ^ (m / D) :=
      summable_pow_nat_div hρ_nn hρ_lt hD_pos
    have htail_bound_μ : ∀ i m, tailProbPG μ i m ≤ ρ ^ (m / D) := fun i m ↦
      tailProbPG_le_pow_div hsupp_ne (hsupp_rec i) hδ_pos.le hδ_le_one μ hμ_ge_delta m
    have htail_bound_μN : ∀ N, D ≤ N → ∀ i m, tailProbPG (μN N) i m ≤ ρ ^ (m / D) :=
      fun N hND i m ↦
        tailProbPG_le_pow_div hsupp_ne (hsupp_rec i) hδ_pos.le hδ_le_one (μN N)
          (hμN_real_ge hND) m
    have hsumm_μ : ∀ i, Summable (tailProbPG μ i) := fun i ↦
      Summable.of_nonneg_of_le (tailProbPG_nonneg μ i) (htail_bound_μ i) hsumm_pow
    have hsumm_μN : ∀ N i, Summable (tailProbPG (μN N) i) := fun N i ↦ by
      by_cases hND : D ≤ N
      · exact Summable.of_nonneg_of_le (tailProbPG_nonneg (μN N) i)
          (htail_bound_μN N hND i) hsumm_pow
      · by_cases hN1 : 1 ≤ N
        · have hpos_card : 0 < (n N) := lt_of_lt_of_le hN1 (hn_ge N)
          let mMinN : ℝ := supp.inf' hsupp_ne fun P ↦ (μN N P).toReal
          have hmMinN_pos : 0 < mMinN := by
            rw [Finset.lt_inf'_iff]
            intro P hP
            rw [hμN_apply hN1, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
            exact div_pos (Nat.cast_pos.mpr (hc_pos hN1 hP)) (Nat.cast_pos.mpr hpos_card)
          have hmMinN_le_one : mMinN ≤ 1 := by
            obtain ⟨P₀, hP₀⟩ := hsupp_ne
            exact (Finset.inf'_le (fun Q ↦ (μN N Q).toReal) hP₀).trans
              (ENNReal.toReal_mono ENNReal.one_ne_top ((μN N).coe_le_one P₀))
          let ρN := 1 - mMinN ^ D
          have hρN_nn : 0 ≤ ρN := sub_nonneg.mpr (pow_le_one₀ hmMinN_pos.le hmMinN_le_one)
          have hρN_lt : ρN < 1 := by dsimp [ρN]; linarith [pow_pos hmMinN_pos D]
          refine Summable.of_nonneg_of_le (tailProbPG_nonneg (μN N) i) (fun m ↦ ?_)
            (summable_pow_nat_div hρN_nn hρN_lt hD_pos)
          exact tailProbPG_le_pow_div hsupp_ne (hsupp_rec i) hmMinN_pos.le hmMinN_le_one
            (μN N) (fun P hP ↦ Finset.inf'_le (fun Q ↦ (μN N Q).toReal) hP) m
        · have heqμ : μN N = μ := by simp [μN, hN1]
          simpa [heqμ] using hsumm_μ i
    have htail_tendsto : ∀ i m,
        Filter.Tendsto (fun N ↦ tailProbPG (μN N) i m) Filter.atTop (𝓝 (tailProbPG μ i m)) := by
      intro i m
      simp_rw [tailProbPG_eq_sum]
      have hsum_t : ∀ (s : Finset (Finset.range m → Projectivization F (Fin (k' + 1) → F)))
          (f : (Finset.range m → Projectivization F (Fin (k' + 1) → F)) → ℕ → ℝ)
          (g : (Finset.range m → Projectivization F (Fin (k' + 1) → F)) → ℝ),
          (∀ x ∈ s, Filter.Tendsto (f x) Filter.atTop (𝓝 (g x))) →
          Filter.Tendsto (fun N ↦ ∑ x ∈ s, f x N) Filter.atTop (𝓝 (∑ x ∈ s, g x)) := by
        intro s f g hs
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          have hfa := hs a (Finset.mem_insert_self a s)
          have ihs := ih fun b hb ↦ hs b (Finset.mem_insert_of_mem hb)
          simpa only [Finset.sum_insert ha] using hfa.add ihs
      have hprod_t : ∀ (s : Finset (Finset.range m))
          (f : Finset.range m → ℕ → ℝ) (g : Finset.range m → ℝ),
          (∀ t ∈ s, Filter.Tendsto (f t) Filter.atTop (𝓝 (g t))) →
          Filter.Tendsto (fun N ↦ ∏ t ∈ s, f t N) Filter.atTop (𝓝 (∏ t ∈ s, g t)) := by
        intro s f g hs
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          have hfa := hs a (Finset.mem_insert_self a s)
          have ihs := ih fun b hb ↦ hs b (Finset.mem_insert_of_mem hb)
          simpa only [Finset.prod_insert ha] using hfa.mul ihs
      refine hsum_t Finset.univ _ _ fun x _ ↦ ?_
      by_cases hx : Finset.univ.image x ∉ recoveryFamilyPG i
      · simp only [hx]
        exact hprod_t Finset.univ _ _ fun t _ ↦ hμN_tendsto (x t)
      · simp only [hx, ite_false]
        exact tendsto_const_nhds
    have htsum_tendsto : ∀ i : Fin (k' + 1),
        Filter.Tendsto (fun N ↦ (tauExpDist (μN N) i).toReal) Filter.atTop
          (𝓝 (tauExpDist μ i).toReal) := by
      intro i
      have hbound_ev : ∀ᶠ N in Filter.atTop, ∀ m : ℕ,
          ‖tailProbPG (μN N) i m‖ ≤ ρ ^ (m / D) := by
        filter_upwards [Filter.eventually_ge_atTop D] with N hND m
        rw [Real.norm_of_nonneg (tailProbPG_nonneg (μN N) i m)]
        exact htail_bound_μN N hND i m
      have htsum := tendsto_tsum_of_dominated_convergence hsumm_pow (htail_tendsto i) hbound_ev
      rw [(toReal_tauExpDist_eq_of_summable_tailProbPG i (hsumm_μ i)).2]
      refine htsum.congr' (Filter.Eventually.of_forall fun N ↦ ?_)
      exact (toReal_tauExpDist_eq_of_summable_tailProbPG i (hsumm_μN N i)).2.symm
    have hTq_le_muN : ∀ {N : ℕ}, 1 ≤ N → Tq q (k' + 1) ≤ TmaxDist F (k' + 1) (μN N) := by
      intro N hN1
      let mN : ℕ := n N
      have hmN_pos : 0 < mN := lt_of_lt_of_le hN1 (hn_ge N)
      have hcard_sigma : Fintype.card (Σ P : supp, Fin (c N P.1)) = mN := by
        rw [Fintype.card_sigma]
        simp only [Fintype.card_fin]
        exact Finset.sum_attach supp (fun P ↦ c N P)
      let eN : Fin mN ≃ Σ P : supp, Fin (c N P.1) := (Fintype.equivFinOfCardEq hcard_sigma).symm
      let G_N : Matrix (Fin (k' + 1)) (Fin mN) F := Matrix.of fun r j ↦ (eN j).1.1.rep r
      have hcol_ne : ∀ j : Fin mN, G_N.col j ≠ 0 := fun j ↦ by
        change (eN j).1.1.rep ≠ 0
        exact Projectivization.rep_ne_zero _
      have hG_rank : G_N.rank = k' + 1 := by
        have hspan : Submodule.span F (Set.range G_N.col) = ⊤ := by
          refine eq_top_iff.mpr fun v _ ↦ ?_
          have hbasis : ∀ i : Fin (k' + 1),
              (Pi.single i (1 : F) : Fin (k' + 1) → F) ∈ Submodule.span F (Set.range G_N.col) := by
            intro i
            have hmem := (mem_recoveryFamilyPG_iff_span_rep i supp).mp (hsupp_rec i)
            refine Submodule.span_mono ?_ hmem
            rintro w ⟨P, hP, rfl⟩
            have hcP : 1 ≤ c N P := hc_pos hN1 (Finset.mem_coe.mp hP)
            let j₀ : Fin mN := eN.symm ⟨⟨P, Finset.mem_coe.mp hP⟩, ⟨0, hcP⟩⟩
            refine ⟨j₀, ?_⟩
            ext r
            simp [Matrix.col_apply, G_N, j₀]
          have hv : v = ∑ i : Fin (k' + 1), v i • (Pi.single i (1 : F) : Fin (k' + 1) → F) := by
            ext r
            simp [Finset.sum_apply, Pi.single_apply]
          rw [hv]
          exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hbasis i)
        rw [Matrix.rank_eq_finrank_span_cols, hspan, finrank_top, Module.finrank_fin_fun]
      have htoProj_eq : ∀ j : Fin mN,
          Projectivization.mk F (G_N.col j) (hcol_ne j) = (eN j).1.1 := fun j ↦ by
        have hcol_rep : G_N.col j = (eN j).1.1.rep := by ext r; rfl
        simp_rw [hcol_rep]
        exact Projectivization.mk_rep _
      have hμN_emp : ∀ P : Projectivization F (Fin (k' + 1) → F),
          μN N P = ((Finset.univ.filter fun j : Fin mN ↦
            Projectivization.mk F (G_N.col j) (hcol_ne j) = P).card : ℝ≥0∞) / (mN : ℝ≥0∞) := by
        intro P
        rw [hμN_apply hN1]
        congr 1
        by_cases hP : P ∈ supp
        · have himg : (Finset.univ.filter fun j : Fin mN ↦
              Projectivization.mk F (G_N.col j) (hcol_ne j) = P) =
              Finset.univ.map ⟨fun t : Fin (c N P) ↦ eN.symm ⟨⟨P, hP⟩, t⟩,
                fun _ _ h ↦ by simpa using eN.symm.injective h⟩ := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, htoProj_eq, Finset.mem_map]
            constructor
            · intro hj
              rcases hsig : eN j with ⟨⟨Q, hQ⟩, t⟩
              have hQP : Q = P := by
                change (eN j).1.1 = P at hj
                rw [hsig] at hj
                exact hj
              subst hQP
              refine ⟨t, ?_⟩
              change eN.symm ⟨⟨Q, hQ⟩, t⟩ = j
              rw [← hsig, eN.symm_apply_apply]
            · rintro ⟨t, rfl⟩
              change (eN (eN.symm ⟨⟨P, hP⟩, t⟩)).1.1 = P
              rw [eN.apply_symm_apply]
          rw [himg, Finset.card_map, Finset.card_fin]
        · have heq_empty : (Finset.univ.filter fun j : Fin mN ↦
              Projectivization.mk F (G_N.col j) (hcol_ne j) = P) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro j _
            rw [htoProj_eq j]
            intro heq
            exact hP (heq ▸ (eN j).1.2)
          rw [heq_empty, Finset.card_empty]
          simp [c, hP]
      have hdist_eq : TmaxDist F (k' + 1) (μN N) = TmaxMatrix G_N := by
        simp only [TmaxDist_def, TmaxMatrix_def]
        refine iSup_congr fun i ↦ ?_
        have hemp := tauExpDist_empiricalPMF_eq_tauExpMatrix hmN_pos G_N hcol_ne i
        dsimp only at hemp
        rw [← hemp]
        congr 1
        ext P
        rw [PMF.ofFintype_apply]
        exact hμN_emp P
      rw [hdist_eq, Tq_def]
      refine Filter.liminf_le_of_frequently_le ?_
      rw [Filter.frequently_atTop]
      intro a
      refine ⟨mN * (a + 1), ?_, ?_⟩
      · exact Nat.le_trans (Nat.le_succ a) (Nat.le_mul_of_pos_left (a + 1) hmN_pos)
      · rw [Tqn_eq_TqnField hcard]
        exact TqnField_mul_le_TmaxMatrix hG_rank (Nat.succ_pos a)
    have hTq_eps : ∀ ε : ℝ, 0 < ε →
        Tq q (k' + 1) ≤ ENNReal.ofReal ((TmaxDist F (k' + 1) μ).toReal + ε) := by
      intro ε hε
      have hev_i : ∀ i : Fin (k' + 1), ∀ᶠ N in Filter.atTop,
          (tauExpDist (μN N) i).toReal ≤ (TmaxDist F (k' + 1) μ).toReal + ε := by
        intro i
        have hle_i : (tauExpDist μ i).toReal ≤ (TmaxDist F (k' + 1) μ).toReal :=
          ENNReal.toReal_mono htop (tauExpDist_le_TmaxDist μ i)
        have hlt : (tauExpDist μ i).toReal < (TmaxDist F (k' + 1) μ).toReal + ε := by linarith
        exact ((htsum_tendsto i).eventually_le_const hlt)
      have hev_all : ∀ᶠ N in Filter.atTop,
          1 ≤ N ∧ ∀ i : Fin (k' + 1),
            (tauExpDist (μN N) i).toReal ≤ (TmaxDist F (k' + 1) μ).toReal + ε :=
        (Filter.eventually_ge_atTop 1).and (Filter.eventually_all.mpr hev_i)
      obtain ⟨N, hN1, hN_all⟩ := hev_all.exists
      refine (hTq_le_muN hN1).trans (TmaxDist_le_iff.mpr fun i ↦ ?_)
      have hsumm_i := hsumm_μN N i
      have hfin_i : tauExpDist (μN N) i ≠ ⊤ := by
        rw [(toReal_tauExpDist_eq_of_summable_tailProbPG i hsumm_i).1]
        exact ENNReal.ofReal_ne_top
      rw [← ENNReal.ofReal_toReal hfin_i]
      exact ENNReal.ofReal_le_ofReal (hN_all i)
    have hTq_ne_top : Tq q (k' + 1) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hTq_eps 1 zero_lt_one)
    have hTq_real_le : (Tq q (k' + 1)).toReal ≤ (TmaxDist F (k' + 1) μ).toReal := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      exact ENNReal.toReal_le_of_le_ofReal (add_nonneg ENNReal.toReal_nonneg hε.le) (hTq_eps ε hε)
    rw [← ENNReal.ofReal_toReal hTq_ne_top, ← ENNReal.ofReal_toReal htop]
    exact ENNReal.ofReal_le_ofReal hTq_real_le

/-- Equivalence between matrix and projective-distribution random access formulations
(`Tq q k = Tbar q k`) for any prime power `q` and positive `k`. -/
theorem Tq_eq_Tbar {q k : ℕ} (hq : IsPrimePow q) (hk : 1 ≤ k) :
    Tq q k = Tbar q k := by
  rw [isPrimePow_nat_iff] at hq
  rcases hq with ⟨p, m, hp, hm, rfl⟩
  have : Fact p.Prime := ⟨hp⟩
  let F : Type := GaloisField p m
  have : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = p ^ m := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p m hm.ne'
  rw [Tbar_eq_TbarField hcard]
  refine le_antisymm ?_ (TbarField_le_Tq hcard hk)
  rw [TbarField_def]
  exact le_iInf fun μ ↦ Tq_le_TmaxDist hcard μ

/-- For any finite field `F` of cardinality `q` and positive `k`, `Tq q k = TbarField F k`. -/
theorem Tq_eq_TbarField {F : Type*} [Field F] [Fintype F] {q k : ℕ}
    (hcard : Fintype.card F = q) (hk : 1 ≤ k) :
    Tq q k = TbarField F k := by
  have hq : IsPrimePow q := hcard ▸ FiniteField.isPrimePow_card F
  rw [Tq_eq_Tbar hq hk, Tbar_eq_TbarField hcard]

/-- Any full-rank `k × n` generator matrix `G` over a finite field `F` of cardinality `q` (`1 ≤ k`)
upper-bounds `Tq q k` by `TmaxMatrix G`. -/
theorem Tq_le_TmaxMatrix_of_rank_eq {F : Type*} [Field F] [Fintype F] {q k n : ℕ}
    (hcard : Fintype.card F = q) (hk : 1 ≤ k) {G : Matrix (Fin k) (Fin n) F}
    (hG : G.rank = k) :
    Tq q k ≤ TmaxMatrix G :=
  (Tq_eq_TbarField hcard hk).le.trans (TbarField_le_TmaxMatrix hk hG)

/-- If arbitrarily large prime powers `q` admit `Tq q k ≤ b`, then `TAsymp k ≤ b`. -/
theorem TAsymp_le_of_forall_exists {k : ℕ} {b : ℝ≥0∞}
    (h : ∀ N : ℕ, ∃ q ≥ N, IsPrimePow q ∧ Tq q k ≤ b) :
    TAsymp k ≤ b := by
  rw [TAsymp_def]
  refine Filter.liminf_le_of_frequently_le ?_
  rw [Filter.frequently_inf_principal, Filter.frequently_atTop]
  intro N
  obtain ⟨q, hqN, hqp, hqb⟩ := h N
  exact ⟨q, hqN, hqp, hqb⟩

end Papers.arxiv_2501_12274
