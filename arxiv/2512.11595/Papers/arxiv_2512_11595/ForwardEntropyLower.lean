module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niels Langeveld, David Ralston, "On a tree
   of rational functions related to continued fractions", arXiv:2512.11595 (v1),
   https://arxiv.org/abs/2512.11595. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import Papers.arxiv_2512_11595.ForwardEntropy
public import Papers.arxiv_2512_11595.ForwardNaturalExtensionIsomorphism

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ShannonMcMillan
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Kolmogorov–Sinai Entropy Lower Bound and Rokhlin Formula (`arXiv:2512.11595`)

Formalizes the lower Kolmogorov–Sinai entropy bound and full Proposition 2.1(2) Rokhlin entropy
formula for the forward $x$-Gauss map `forwardGaussMap x` (`x ≥ 1`) of Niels Langeveld and David
Ralston, *On a tree of rational functions related to continued fractions* (`arXiv:2512.11595v1`),
proved under standard Lean axioms.

## Main declarations

* `le_kolmogorovSinaiEntropy_forwardGaussMap`: Lower bound
  `ENNReal.ofReal (forwardEntropy x) ≤`
  `kolmogorovSinaiEntropy (forwardGaussMap x) (GenContFract.genGaussMeasure x)`
  for `x ≥ 1` via block upper distortion bounds on `forwardTruncPartition x M`, strong induction
  on dynamical refinement atoms, Shannon–McMillan–Breiman, Birkhoff's ergodic theorem, and
  dominated convergence.
* `kolmogorovSinaiEntropy_forwardGaussMap`, `kolmogorovSinaiEntropy_forwardGaussMapIcc`:
  Full Proposition 2.1(2) equality on both `(ℝ, genGaussMeasure x)` and the Borel subtype
  `(↑(Set.Icc 0 1), genGaussMeasureIcc x)`.
* `kolmogorovSinaiEntropy_forwardGaussMap_eq_integral`,
  `kolmogorovSinaiEntropy_forwardGaussMap_eq_dilogarithm`,
  `kolmogorovSinaiEntropy_forwardGaussMap_eq_re_polylog`: Integral and dilogarithm forms of the
  Rokhlin entropy formula.
-/

public section

namespace Papers.arxiv_2512_11595

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

/-! ### Block upper distortion bound on forward cylinders (`x ≥ 1`) -/

private noncomputable def truncDistortConst (x : ℝ) : ℝ :=
  4 * (x + 1) / x

private lemma four_le_truncDistortConst {x : ℝ} (hx : 0 < x) :
    4 ≤ truncDistortConst x := by
  rw [truncDistortConst, mul_div_assoc]
  exact le_mul_of_one_le_right (by norm_num) ((one_le_div hx).mpr (by linarith))

private lemma one_lt_truncDistortConst {x : ℝ} (hx : 0 < x) :
    1 < truncDistortConst x :=
  lt_of_lt_of_le (by norm_num) (four_le_truncDistortConst hx)

private lemma truncDistortConst_pos {x : ℝ} (hx : 0 < x) :
    0 < truncDistortConst x :=
  lt_trans zero_lt_one (one_lt_truncDistortConst hx)

private lemma inv_prod_deriv_ge_of_mem_forwardCylinder {x : ℝ} (hx : 1 ≤ x) {r : ℕ}
    (u : Fin r → ℕ) {t : ℝ} (htC : t ∈ forwardCylinder x r u) :
    x ^ r / (forwardConvQ x r u) ^ 2 ≤
      4 * (∏ k : Fin r, x / ((forwardGaussMap x)^[k.1] t) ^ 2)⁻¹ := by
  have hx0 : 0 < x := by linarith
  have hprod_eq := prod_forwardGaussMap_deriv_eq_of_mem_forwardCylinder hx0 u htC
  have hq := forwardConvQ_pos hx0 r u
  have hqp := forwardConvQPrev_nonneg hx0 r u
  have hq_le := forwardConvQPrev_le_forwardConvQ hx r u
  have hTn0 : 0 ≤ (forwardGaussMap x)^[r] t := by
    cases r with
    | zero => exact ((mem_forwardCylinder_iff x 0 u t).mp htC).1.1.le
    | succ m =>
      rw [Function.iterate_succ_apply']
      exact forwardGaussMap_nonneg x _
  have hTn1 : (forwardGaussMap x)^[r] t ≤ 1 := by
    cases r with
    | zero => exact ((mem_forwardCylinder_iff x 0 u t).mp htC).1.2
    | succ m =>
      rw [Function.iterate_succ_apply']
      exact (forwardGaussMap_lt_one x _).le
  have hsum_le : forwardConvQ x r u + (forwardGaussMap x)^[r] t * forwardConvQPrev x r u ≤
      2 * forwardConvQ x r u := by
    nlinarith
  have hsq_le : (forwardConvQ x r u + (forwardGaussMap x)^[r] t * forwardConvQPrev x r u) ^ 2 ≤
      4 * (forwardConvQ x r u) ^ 2 := by
    have hsum0 :
        0 ≤ forwardConvQ x r u + (forwardGaussMap x)^[r] t * forwardConvQPrev x r u := by
      nlinarith
    nlinarith
  have hprod_pos : 0 < ∏ k : Fin r, x / ((forwardGaussMap x)^[k.1] t) ^ 2 := by
    rw [hprod_eq]
    have hsum_pos :
        0 < forwardConvQ x r u + (forwardGaussMap x)^[r] t * forwardConvQPrev x r u := by
      nlinarith
    positivity
  have hprod_le : ∏ k : Fin r, x / ((forwardGaussMap x)^[k.1] t) ^ 2 ≤
      4 * (forwardConvQ x r u) ^ 2 / x ^ r := by
    rw [hprod_eq]
    exact div_le_div_of_nonneg_right hsq_le (pow_nonneg hx0.le r)
  have hinv := inv_anti₀ hprod_pos hprod_le
  rw [inv_div] at hinv
  have hmul := mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 4)
  refine le_trans ?_ hmul
  have hq0 : (forwardConvQ x r u) ^ 2 ≠ 0 := (sq_pos_of_pos hq).ne'
  field_simp [hq0]
  norm_num

private lemma genGaussMeasure_real_forwardCylinder_inter_preimage_le {x : ℝ} (hx : 1 ≤ x)
    (r : ℕ) (u : Fin r → ℕ) {t : ℝ} (htC : t ∈ forwardCylinder x r u)
    {E : Set ℝ} (hE : MeasurableSet E) :
    (GenContFract.genGaussMeasure x).real
        (forwardCylinder x r u ∩ (forwardGaussMap x)^[r] ⁻¹' E) ≤
      truncDistortConst x * (∏ k : Fin r, x / ((forwardGaussMap x)^[k.1] t) ^ 2)⁻¹ *
        (GenContFract.genGaussMeasure x).real E := by
  have hx0 : 0 < x := by linarith
  have hc_pos : 0 < GenContFract.genGaussNormConst x :=
    GenContFract.genGaussNormConst_pos hx0
  have hq := forwardConvQ_pos hx0 r u
  have hqp := forwardConvQPrev_nonneg hx0 r u
  rw [genGaussMeasure_real_forwardCylinder_inter_preimage hx0 r u hE]
  have hvol_le : volume (Ioo (0 : ℝ) 1 ∩ E) ≤ volume (Ioo (0 : ℝ) 1) :=
    measure_mono inter_subset_left
  have hfin : volume (Ioo (0 : ℝ) 1 ∩ E) < ⊤ := lt_of_le_of_lt hvol_le (by simp)
  have hup_mem : ∀ y ∈ Ioo (0 : ℝ) 1 ∩ E,
      (x ^ r / (forwardConvQ x r u + y * forwardConvQPrev x r u) ^ 2) *
          GenContFract.genGaussDensity x (forwardBranchIter x r u y) ≤
        (GenContFract.genGaussNormConst x / x) * (x ^ r / (forwardConvQ x r u) ^ 2) := by
    intro y hy
    have hψ := forwardBranchIter_mem_unit_Ioo hx0 r u hy.1
    have hyqp : 0 ≤ y * forwardConvQPrev x r u := mul_nonneg hy.1.1.le hqp
    have hden_le : (forwardConvQ x r u) ^ 2 ≤
        (forwardConvQ x r u + y * forwardConvQPrev x r u) ^ 2 := by nlinarith
    have h1 : x ^ r / (forwardConvQ x r u + y * forwardConvQPrev x r u) ^ 2 ≤
        x ^ r / (forwardConvQ x r u) ^ 2 :=
      div_le_div_of_nonneg_left (pow_nonneg hx0.le r) (sq_pos_of_pos hq) hden_le
    have h2 : GenContFract.genGaussDensity x (forwardBranchIter x r u y) ≤
        GenContFract.genGaussNormConst x / x := by
      rw [GenContFract.genGaussDensity_def]
      exact div_le_div_of_nonneg_left hc_pos.le hx0 (by linarith [hψ.1])
    have hprod := mul_le_mul h1 h2 (GenContFract.genGaussDensity_nonneg hx0 hψ.1.le)
      (by positivity)
    exact (mul_comm (GenContFract.genGaussNormConst x / x) _).symm ▸ hprod
  have hint_f : IntegrableOn
      (fun y : ℝ ↦ (x ^ r / (forwardConvQ x r u + y * forwardConvQPrev x r u) ^ 2) *
        GenContFract.genGaussDensity x (forwardBranchIter x r u y))
      (Ioo 0 1 ∩ E) volume := by
    refine MeasureTheory.IntegrableOn.of_bound hfin ?_
      ((GenContFract.genGaussNormConst x / x) * (x ^ r / (forwardConvQ x r u) ^ 2)) ?_
    · have h1 : Measurable fun y : ℝ ↦
          x ^ r / (forwardConvQ x r u + y * forwardConvQPrev x r u) ^ 2 :=
        measurable_const.div
          (((measurable_const.add (measurable_id.mul measurable_const))).pow_const 2)
      have hψ := measurable_forwardBranchIter x r u
      exact (h1.mul ((GenContFract.measurable_genGaussDensity x).comp hψ)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (measurableSet_Ioo.inter hE)] with y hy
      have hψ := forwardBranchIter_mem_unit_Ioo hx0 r u hy.1
      have hnn : 0 ≤ (x ^ r / (forwardConvQ x r u + y * forwardConvQPrev x r u) ^ 2) *
          GenContFract.genGaussDensity x (forwardBranchIter x r u y) :=
        mul_nonneg (div_nonneg (pow_nonneg hx0.le r) (sq_nonneg _))
          (GenContFract.genGaussDensity_nonneg hx0 hψ.1.le)
      rw [Real.norm_of_nonneg hnn]
      exact hup_mem y hy
  have hint_c : IntegrableOn
      (fun _ : ℝ ↦ (GenContFract.genGaussNormConst x / x) *
        (x ^ r / (forwardConvQ x r u) ^ 2)) (Ioo 0 1 ∩ E) volume :=
    integrableOn_const hfin.ne
  have htop_int :
      ∫ y in Ioo 0 1 ∩ E,
          (x ^ r / (forwardConvQ x r u + y * forwardConvQPrev x r u) ^ 2) *
            GenContFract.genGaussDensity x (forwardBranchIter x r u y) ≤
        (GenContFract.genGaussNormConst x / x) * (x ^ r / (forwardConvQ x r u) ^ 2) *
          volume.real (Ioo 0 1 ∩ E) := by
    calc ∫ y in Ioo 0 1 ∩ E,
            (x ^ r / (forwardConvQ x r u + y * forwardConvQPrev x r u) ^ 2) *
              GenContFract.genGaussDensity x (forwardBranchIter x r u y)
        ≤ ∫ _ in Ioo 0 1 ∩ E,
            (GenContFract.genGaussNormConst x / x) * (x ^ r / (forwardConvQ x r u) ^ 2) :=
          setIntegral_mono_on hint_f hint_c (measurableSet_Ioo.inter hE) hup_mem
      _ = (GenContFract.genGaussNormConst x / x) * (x ^ r / (forwardConvQ x r u) ^ 2) *
            volume.real (Ioo 0 1 ∩ E) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hE_eq : (GenContFract.genGaussMeasure x).real E =
      ∫ y in Ioo (0 : ℝ) 1 ∩ E, GenContFract.genGaussDensity x y := by
    rw [GenContFract.genGaussMeasure_real_apply hx0 hE]
    refine setIntegral_congr_set ?_
    have hnull : (({0, 1} : Set ℝ) : Set ℝ)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]
      exact measure_union_null Real.volume_singleton Real.volume_singleton
    filter_upwards [hnull] with y hy
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hy
    simp only [mem_inter_iff, mem_Icc, mem_Ioo]
    exact ⟨fun ⟨hE', h0, h1⟩ ↦
        ⟨⟨lt_of_le_of_ne h0 (Ne.symm hy.1), lt_of_le_of_ne h1 hy.2⟩, hE'⟩,
      fun ⟨⟨h0, h1⟩, hE'⟩ ↦ ⟨hE', h0.le, h1.le⟩⟩
  have hE_low :
      (GenContFract.genGaussNormConst x / (x + 1)) * volume.real (Ioo (0 : ℝ) 1 ∩ E) ≤
        (GenContFract.genGaussMeasure x).real E := by
    rw [hE_eq]
    have hint_cE : IntegrableOn (fun _ : ℝ ↦ GenContFract.genGaussNormConst x / (x + 1))
        (Ioo 0 1 ∩ E) volume := integrableOn_const hfin.ne
    have hint_dE : IntegrableOn (GenContFract.genGaussDensity x) (Ioo 0 1 ∩ E) volume :=
      (GenContFract.integrableOn_genGaussDensity_unit hx0).mono_set
        (inter_subset_left.trans Ioo_subset_Icc_self)
    calc (GenContFract.genGaussNormConst x / (x + 1)) * volume.real (Ioo (0 : ℝ) 1 ∩ E)
        = ∫ _ in Ioo 0 1 ∩ E, GenContFract.genGaussNormConst x / (x + 1) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ y in Ioo 0 1 ∩ E, GenContFract.genGaussDensity x y := by
          refine setIntegral_mono_on hint_cE hint_dE (measurableSet_Ioo.inter hE) fun y hy ↦ ?_
          rw [GenContFract.genGaussDensity_def]
          exact div_le_div_of_nonneg_left hc_pos.le (by linarith [hy.1.1]) (by linarith [hy.1.2])
  have hvol_bound : volume.real (Ioo (0 : ℝ) 1 ∩ E) ≤
      ((x + 1) / GenContFract.genGaussNormConst x) * (GenContFract.genGaussMeasure x).real E := by
    have hfac : 0 < (x + 1) / GenContFract.genGaussNormConst x := by positivity
    have hmul := mul_le_mul_of_nonneg_left hE_low hfac.le
    refine le_trans ?_ hmul
    have hx1 : x + 1 ≠ 0 := by linarith
    field_simp [hx1, hc_pos.ne']
    exact le_rfl
  calc ∫ y in Ioo 0 1 ∩ E,
          (x ^ r / (forwardConvQ x r u + y * forwardConvQPrev x r u) ^ 2) *
            GenContFract.genGaussDensity x (forwardBranchIter x r u y)
      ≤ (GenContFract.genGaussNormConst x / x) * (x ^ r / (forwardConvQ x r u) ^ 2) *
          volume.real (Ioo 0 1 ∩ E) := htop_int
    _ ≤ (GenContFract.genGaussNormConst x / x) * (x ^ r / (forwardConvQ x r u) ^ 2) *
          (((x + 1) / GenContFract.genGaussNormConst x) *
            (GenContFract.genGaussMeasure x).real E) := by
        gcongr
    _ = ((x + 1) / x) * (x ^ r / (forwardConvQ x r u) ^ 2) *
          (GenContFract.genGaussMeasure x).real E := by
        field_simp [hx0.ne', hc_pos.ne']
    _ ≤ ((x + 1) / x) * (4 * (∏ k : Fin r, x / ((forwardGaussMap x)^[k.1] t) ^ 2)⁻¹) *
          (GenContFract.genGaussMeasure x).real E := by
        gcongr
        exact inv_prod_deriv_ge_of_mem_forwardCylinder hx u htC
    _ = truncDistortConst x * (∏ k : Fin r, x / ((forwardGaussMap x)^[k.1] t) ^ 2)⁻¹ *
          (GenContFract.genGaussMeasure x).real E := by
        rw [truncDistortConst]
        ring

private lemma genGaussMeasure_real_forwardCylinder_le {x : ℝ} (hx : 1 ≤ x)
    (r : ℕ) (u : Fin r → ℕ) {t : ℝ} (htC : t ∈ forwardCylinder x r u) :
    (GenContFract.genGaussMeasure x).real (forwardCylinder x r u) ≤
      truncDistortConst x * (∏ k : Fin r, x / ((forwardGaussMap x)^[k.1] t) ^ 2)⁻¹ := by
  have hx0 : 0 < x := by linarith
  have : IsProbabilityMeasure (GenContFract.genGaussMeasure x) :=
    GenContFract.isProbabilityMeasure_genGaussMeasure hx0
  have h := genGaussMeasure_real_forwardCylinder_inter_preimage_le hx r u htC MeasurableSet.univ
  simpa using h

/-! ### Truncated lower observable and strong induction on `P_M`-atoms -/

private noncomputable def truncLowerObs (x : ℝ) (M : ℕ) (s : ℝ) : ℝ :=
  if s ∈ Ioc (x / (x + (M : ℝ))) 1 then Real.log (x / s ^ 2)
  else if s ∈ Ioc 0 (x / (x + (M : ℝ))) then -Real.log (truncDistortConst x)
  else 0

private lemma truncLowerObs_apply (x : ℝ) (M : ℕ) (s : ℝ) :
    truncLowerObs x M s =
      if s ∈ Ioc (x / (x + (M : ℝ))) 1 then Real.log (x / s ^ 2)
      else if s ∈ Ioc 0 (x / (x + (M : ℝ))) then -Real.log (truncDistortConst x)
      else 0 :=
  rfl

private lemma exp_neg_truncLowerObs_of_mem_Ioc_trunc {x : ℝ} (hx : 0 < x) (M : ℕ) {s : ℝ}
    (hs : s ∈ Ioc (x / (x + (M : ℝ))) 1) :
    Real.exp (-truncLowerObs x M s) = (x / s ^ 2)⁻¹ := by
  have hM : 0 < x + (M : ℝ) := by positivity
  have hs0 : 0 < s := lt_trans (div_pos hx hM) hs.1
  have hpos : 0 < x / s ^ 2 := div_pos hx (sq_pos_of_pos hs0)
  rw [truncLowerObs_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hs h), Real.exp_neg,
    Real.exp_log hpos]

private lemma exp_neg_truncLowerObs_of_notMem_Ioc_trunc {x : ℝ} (hx : 0 < x) (M : ℕ) {s : ℝ}
    (hs0 : s ∈ Ioc 0 1) (hs_not : s ∉ Ioc (x / (x + (M : ℝ))) 1) :
    Real.exp (-truncLowerObs x M s) = truncDistortConst x := by
  have htail : s ∈ Ioc 0 (x / (x + (M : ℝ))) := by
    refine ⟨hs0.1, ?_⟩
    by_contra hlt
    push Not at hlt
    exact hs_not ⟨hlt, hs0.2⟩
  rw [truncLowerObs_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hs_not),
    ite_eq_left_iff.mpr (fun h ↦ absurd htail h), neg_neg,
    Real.exp_log (truncDistortConst_pos hx)]

private def atomSet (x : ℝ) (M : ℕ) (t : ℝ) (n : ℕ) : Set ℝ :=
  {s : ℝ | ∀ k < n, forwardTruncIndex x M ((forwardGaussMap x)^[k] s) =
    forwardTruncIndex x M ((forwardGaussMap x)^[k] t)}

private lemma measurableSet_forwardTruncIndex_fiber {x : ℝ} (hx : 0 < x) (M : ℕ) (y : ℝ) :
    MeasurableSet (forwardTruncIndex x M ⁻¹' {forwardTruncIndex x M y}) := by
  have hpart : forwardTruncIndex x M ⁻¹' {forwardTruncIndex x M y} ∈
      (forwardTruncPartition x M).parts := by
    rw [forwardTruncPartition_apply]
    exact Finpartition.mem_ofFibers_parts.mpr ⟨y, rfl⟩
  exact measurableSet_of_mem_forwardTruncPartition hx M hpart

private lemma measurableSet_atomSet {x : ℝ} (hx : 0 < x) (M : ℕ) (t : ℝ) (n : ℕ) :
    MeasurableSet (atomSet x M t n) := by
  have heq : atomSet x M t n = ⋂ k : Fin n,
      (forwardGaussMap x)^[k.1] ⁻¹'
        (forwardTruncIndex x M ⁻¹' {forwardTruncIndex x M ((forwardGaussMap x)^[k.1] t)}) := by
    ext s
    simp [atomSet, Fin.forall_iff]
  rw [heq]
  exact MeasurableSet.iInter fun k ↦
    (measurableSet_forwardTruncIndex_fiber hx M _).preimage
      ((measurable_forwardGaussMap x).iterate k.1)

private lemma measureReal_inter_Ioc_eq (x : ℝ) (A : Set ℝ) :
    (GenContFract.genGaussMeasure x).real (A ∩ Ioc 0 1) =
      (GenContFract.genGaussMeasure x).real A := by
  set μ := GenContFract.genGaussMeasure x
  have hcompl : μ (Ioc (0 : ℝ) 1)ᶜ = 0 := by
    have hsub : (Ioc (0 : ℝ) 1)ᶜ ⊆ (Icc (0 : ℝ) 1)ᶜ ∪ {0} := fun t ht ↦ by
      by_cases ht0 : t = 0
      · exact Or.inr ht0
      · exact Or.inl fun hIcc ↦ ht ⟨lt_of_le_of_ne hIcc.1 (Ne.symm ht0), hIcc.2⟩
    exact measure_mono_null hsub (measure_union_null (GenContFract.genGaussMeasure_compl_Icc x)
      (GenContFract.genGaussMeasure_singleton x 0))
  have hmeas_eq : μ (A ∩ Ioc 0 1) = μ A := by
    refine le_antisymm (measure_mono inter_subset_left) ?_
    have hsub : A ⊆ (A ∩ Ioc 0 1) ∪ (Ioc (0 : ℝ) 1)ᶜ := fun s hs ↦ by
      by_cases hIoc : s ∈ Ioc (0 : ℝ) 1
      · exact Or.inl ⟨hs, hIoc⟩
      · exact Or.inr hIoc
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by rw [hcompl, add_zero]))
  simp [measureReal_def, hmeas_eq]

private lemma mem_forwardCylinder_of_trunc {x : ℝ} (hx : 0 < x) (M : ℕ) (r : ℕ) {t : ℝ}
    (ht0 : t ∈ Ioc 0 1)
    (ht : ∀ k < r, (forwardGaussMap x)^[k] t ∈ Ioc (x / (x + (M : ℝ))) 1) :
    t ∈ forwardCylinder x r (fun k ↦ forwardDigit x ((forwardGaussMap x)^[k.1] t) - 1) := by
  rw [mem_forwardCylinder_iff]
  refine ⟨ht0, fun k ↦ ?_⟩
  have htk := ((mem_Ioc_trunc_iff hx M).mpr (ht k.1 k.2)).1
  have hpos := forwardDigit_pos (x := x) htk
  omega

private lemma atomSet_inter_Ioc_subset_forwardCylinder {x : ℝ} (hx : 0 < x) (M : ℕ) {r n : ℕ}
    (hrn : r ≤ n) {t : ℝ}
    (ht : ∀ k < r, (forwardGaussMap x)^[k] t ∈ Ioc (x / (x + (M : ℝ))) 1) :
    atomSet x M t n ∩ Ioc 0 1 ⊆
      forwardCylinder x r (fun k ↦ forwardDigit x ((forwardGaussMap x)^[k.1] t) - 1) := by
  intro s ⟨hs_atom, hs_Ioc⟩
  rw [mem_forwardCylinder_iff]
  refine ⟨hs_Ioc, fun k ↦ ?_⟩
  have htc : 0 < (forwardGaussMap x)^[k.1] t ∧ (forwardGaussMap x)^[k.1] t ≤ 1 ∧
      forwardDigit x ((forwardGaussMap x)^[k.1] t) ≤ M :=
    (mem_Ioc_trunc_iff hx M).mpr (ht k.1 k.2)
  have hpos_t : 1 ≤ forwardDigit x ((forwardGaussMap x)^[k.1] t) :=
    forwardDigit_pos (x := x) htc.1
  let j : Fin M := ⟨forwardDigit x ((forwardGaussMap x)^[k.1] t) - 1, by omega⟩
  have ht_idx : forwardTruncIndex x M ((forwardGaussMap x)^[k.1] t) = j.castSucc := by
    rw [forwardTruncIndex_apply, dite_eq_left htc]
    exact Fin.ext rfl
  have hs_idx : forwardTruncIndex x M ((forwardGaussMap x)^[k.1] s) = j.castSucc :=
    (hs_atom k.1 (lt_of_lt_of_le k.2 hrn)).trans ht_idx
  have hs_mem := (forwardTruncIndex_eq_castSucc_iff hx j).mp hs_idx
  have hj0 : 0 < x + (j : ℝ) := by positivity
  have hj1 : 0 < x + (j : ℝ) + 1 := by positivity
  have hs_kIoc : (forwardGaussMap x)^[k.1] s ∈ Ioc (0 : ℝ) 1 :=
    ⟨lt_trans (div_pos hx hj1) hs_mem.1,
      hs_mem.2.trans ((div_le_one hj0).mpr (by linarith [Nat.cast_nonneg (α := ℝ) j.1]))⟩
  have hdig := (forwardDigit_eq_add_one_iff_mem_Ioc hx hs_kIoc j.1).mpr hs_mem
  simpa [j] using hdig

private lemma prod_split_at {m r : ℕ} (hrm : r < m + 1) (g : ℕ → ℝ) :
    (∏ k : Fin r, g k.1) * g r * (∏ j : Fin (m - r), g (r + 1 + j.1)) =
      ∏ k : Fin (m + 1), g k.1 := by
  rw [Fin.prod_univ_eq_prod_range g r,
    Fin.prod_univ_eq_prod_range (fun j ↦ g (r + 1 + j)) (m - r),
    Fin.prod_univ_eq_prod_range g (m + 1)]
  have hadd : r + 1 + (m - r) = m + 1 := by omega
  conv_rhs => rw [← hadd, Finset.prod_range_add, Finset.prod_range_succ]

private lemma measureReal_atomSet_le {x : ℝ} (hx : 1 ≤ x) (M : ℕ) :
    ∀ (n : ℕ) (t : ℝ), (∀ k : ℕ, (forwardGaussMap x)^[k] t ∈ Ioc 0 1) →
      (GenContFract.genGaussMeasure x).real (atomSet x M t n) ≤
        truncDistortConst x *
          ∏ k : Fin n, Real.exp (-truncLowerObs x M ((forwardGaussMap x)^[k.1] t)) := by
  have hx0 : 0 < x := by linarith
  set μ := GenContFract.genGaussMeasure x
  set T := forwardGaussMap x
  have : IsProbabilityMeasure μ := GenContFract.isProbabilityMeasure_genGaussMeasure hx0
  have hT : MeasurePreserving T μ μ := measurePreserving_forwardGaussMap hx0
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t ht
    cases n with
    | zero =>
      have h1 : μ.real (atomSet x M t 0) ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      have h2 : 1 ≤ truncDistortConst x := (one_lt_truncDistortConst hx0).le
      simpa using h1.trans h2
    | succ m =>
      by_cases ht0 : t ∈ Ioc (x / (x + (M : ℝ))) 1
      · let S : Finset ℕ := (Finset.range (m + 1)).filter
          fun k ↦ T^[k] t ∉ Ioc (x / (x + (M : ℝ))) 1
        by_cases hS : S.Nonempty
        · let r : ℕ := S.min' hS
          have hr_mem : r ∈ S := Finset.min'_mem S hS
          have hr_lt : r < m + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1
          have htr_not : T^[r] t ∉ Ioc (x / (x + (M : ℝ))) 1 :=
            (Finset.mem_filter.mp hr_mem).2
          have hr_all : ∀ k < r, T^[k] t ∈ Ioc (x / (x + (M : ℝ))) 1 := by
            intro k hk
            by_contra hk_bad
            have hk_mem : k ∈ S :=
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans hk hr_lt), hk_bad⟩
            have hrk : r ≤ k := Finset.min'_le S k hk_mem
            omega
          let u : Fin r → ℕ := fun k ↦ forwardDigit x (T^[k.1] t) - 1
          have htC : t ∈ forwardCylinder x r u :=
            mem_forwardCylinder_of_trunc hx0 M r (ht 0) hr_all
          have hsub_cyl : atomSet x M t (m + 1) ∩ Ioc 0 1 ⊆
              forwardCylinder x r u ∩ T^[r] ⁻¹' (atomSet x M (T^[r] t) (m + 1 - r)) := by
            intro s hs
            refine ⟨atomSet_inter_Ioc_subset_forwardCylinder hx0 M hr_lt.le hr_all hs, ?_⟩
            rw [mem_preimage, atomSet, mem_ofPred_eq]
            intro j hj
            have hsj := hs.1 (r + j) (by omega)
            rwa [add_comm r j, Function.iterate_add_apply, Function.iterate_add_apply] at hsj
          have hstep1 : μ.real (atomSet x M t (m + 1)) ≤
              truncDistortConst x * (∏ k : Fin r, x / (T^[k.1] t) ^ 2)⁻¹ *
                μ.real (atomSet x M (T^[r] t) (m + 1 - r)) := by
            rw [← measureReal_inter_Ioc_eq x (atomSet x M t (m + 1))]
            exact (measureReal_mono hsub_cyl).trans
              (genGaussMeasure_real_forwardCylinder_inter_preimage_le hx r u htC
                (measurableSet_atomSet hx0 M (T^[r] t) (m + 1 - r)))
          have hsub_shift : atomSet x M (T^[r] t) (m + 1 - r) ⊆
              T ⁻¹' (atomSet x M (T^[r + 1] t) (m - r)) := by
            intro s hs
            rw [mem_preimage, atomSet, mem_ofPred_eq]
            intro j hj
            have hsj := hs (j + 1) (by omega)
            rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at hsj
            rwa [Function.iterate_succ_apply']
          have hstep2 : μ.real (atomSet x M (T^[r] t) (m + 1 - r)) ≤
              μ.real (atomSet x M (T^[r + 1] t) (m - r)) := by
            calc μ.real (atomSet x M (T^[r] t) (m + 1 - r))
                ≤ μ.real (T ⁻¹' (atomSet x M (T^[r + 1] t) (m - r))) :=
                  measureReal_mono hsub_shift
              _ = μ.real (atomSet x M (T^[r + 1] t) (m - r)) :=
                  hT.measureReal_preimage
                    (measurableSet_atomSet hx0 M (T^[r + 1] t) (m - r)).nullMeasurableSet
          have horb_tail : ∀ k : ℕ, T^[k] (T^[r + 1] t) ∈ Ioc 0 1 := fun k ↦ by
            rw [← Function.iterate_add_apply]
            exact ht _
          have hih := ih (m - r) (by omega) (T^[r + 1] t) horb_tail
          have hfront : (∏ k : Fin r, x / (T^[k.1] t) ^ 2)⁻¹ =
              ∏ k : Fin r, Real.exp (-truncLowerObs x M (T^[k.1] t)) := by
            rw [← Finset.prod_inv_distrib]
            refine Finset.prod_congr rfl fun k _ ↦ ?_
            exact (exp_neg_truncLowerObs_of_mem_Ioc_trunc hx0 M (hr_all k.1 k.2)).symm
          have hmid : truncDistortConst x = Real.exp (-truncLowerObs x M (T^[r] t)) :=
            (exp_neg_truncLowerObs_of_notMem_Ioc_trunc hx0 M (ht r) htr_not).symm
          have htail_prod :
              (∏ j : Fin (m - r), Real.exp (-truncLowerObs x M (T^[j.1] (T^[r + 1] t)))) =
                ∏ j : Fin (m - r), Real.exp (-truncLowerObs x M (T^[r + 1 + j.1] t)) := by
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            rw [← Function.iterate_add_apply, add_comm j.1 (r + 1)]
          have hsplit := prod_split_at hr_lt (fun k ↦ Real.exp (-truncLowerObs x M (T^[k] t)))
          have hnonneg : 0 ≤ truncDistortConst x * (∏ k : Fin r, x / (T^[k.1] t) ^ 2)⁻¹ := by
            have h1 := truncDistortConst_pos hx0
            have h2 : 0 ≤ ∏ k : Fin r, x / (T^[k.1] t) ^ 2 :=
              Finset.prod_nonneg fun k _ ↦ div_nonneg hx0.le (sq_nonneg _)
            positivity
          calc μ.real (atomSet x M t (m + 1))
              ≤ truncDistortConst x * (∏ k : Fin r, x / (T^[k.1] t) ^ 2)⁻¹ *
                  μ.real (atomSet x M (T^[r] t) (m + 1 - r)) := hstep1
            _ ≤ truncDistortConst x * (∏ k : Fin r, x / (T^[k.1] t) ^ 2)⁻¹ *
                  (truncDistortConst x *
                    ∏ j : Fin (m - r), Real.exp (-truncLowerObs x M (T^[j.1] (T^[r + 1] t)))) :=
                mul_le_mul_of_nonneg_left (hstep2.trans hih) hnonneg
            _ = truncDistortConst x *
                  ((∏ k : Fin r, Real.exp (-truncLowerObs x M (T^[k.1] t))) *
                    Real.exp (-truncLowerObs x M (T^[r] t)) *
                    (∏ j : Fin (m - r),
                      Real.exp (-truncLowerObs x M (T^[r + 1 + j.1] t)))) := by
                rw [hfront, htail_prod]
                nth_rw 2 [hmid]
                ring
            _ = truncDistortConst x *
                  ∏ k : Fin (m + 1), Real.exp (-truncLowerObs x M (T^[k.1] t)) := by
                rw [hsplit]
        · have hr_all : ∀ k < m + 1, T^[k] t ∈ Ioc (x / (x + (M : ℝ))) 1 := by
            intro k hk
            by_contra hk_bad
            exact hS ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hk_bad⟩⟩
          let u : Fin (m + 1) → ℕ := fun k ↦ forwardDigit x (T^[k.1] t) - 1
          have htC : t ∈ forwardCylinder x (m + 1) u :=
            mem_forwardCylinder_of_trunc hx0 M (m + 1) (ht 0) hr_all
          have hsub_cyl : atomSet x M t (m + 1) ∩ Ioc 0 1 ⊆ forwardCylinder x (m + 1) u :=
            atomSet_inter_Ioc_subset_forwardCylinder hx0 M le_rfl hr_all
          have hstep : μ.real (atomSet x M t (m + 1)) ≤
              truncDistortConst x * (∏ k : Fin (m + 1), x / (T^[k.1] t) ^ 2)⁻¹ := by
            rw [← measureReal_inter_Ioc_eq x (atomSet x M t (m + 1))]
            exact (measureReal_mono hsub_cyl).trans
              (genGaussMeasure_real_forwardCylinder_le hx (m + 1) u htC)
          refine hstep.trans_eq ?_
          congr 1
          rw [← Finset.prod_inv_distrib]
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          exact (exp_neg_truncLowerObs_of_mem_Ioc_trunc hx0 M (hr_all k.1 k.2)).symm
      · have hsub_shift : atomSet x M t (m + 1) ⊆ T ⁻¹' (atomSet x M (T t) m) := by
          intro s hs
          rw [mem_preimage, atomSet, mem_ofPred_eq]
          intro k hk
          have hsk := hs (k + 1) (Nat.succ_lt_succ hk)
          simpa [Function.iterate_succ_apply] using hsk
        have hstep : μ.real (atomSet x M t (m + 1)) ≤ μ.real (atomSet x M (T t) m) := by
          calc μ.real (atomSet x M t (m + 1))
              ≤ μ.real (T ⁻¹' (atomSet x M (T t) m)) := measureReal_mono hsub_shift
            _ = μ.real (atomSet x M (T t) m) :=
                hT.measureReal_preimage
                  (measurableSet_atomSet hx0 M (T t) m).nullMeasurableSet
        have horb_tail : ∀ k : ℕ, T^[k] (T t) ∈ Ioc 0 1 := fun k ↦ by
          rw [← Function.iterate_succ_apply]
          exact ht (k + 1)
        have hih := ih m (Nat.lt_succ_self m) (T t) horb_tail
        have h0 : Real.exp (-truncLowerObs x M t) = truncDistortConst x :=
          exp_neg_truncLowerObs_of_notMem_Ioc_trunc hx0 M (ht 0) ht0
        have h1_le : 1 ≤ Real.exp (-truncLowerObs x M t) :=
          h0 ▸ (one_lt_truncDistortConst hx0).le
        have hprod_succ :
            ∏ k : Fin (m + 1), Real.exp (-truncLowerObs x M (T^[k.1] t)) =
              Real.exp (-truncLowerObs x M t) *
                ∏ k : Fin m, Real.exp (-truncLowerObs x M (T^[k.1] (T t))) := by
          simp only [Fin.prod_univ_succ, Fin.val_zero, Function.iterate_zero_apply, Fin.val_succ,
            Function.iterate_succ_apply]
        have htail_nn : 0 ≤ truncDistortConst x *
            ∏ k : Fin m, Real.exp (-truncLowerObs x M (T^[k.1] (T t))) := by
          have hpos := truncDistortConst_pos hx0
          have hprod_nn : 0 ≤ ∏ k : Fin m, Real.exp (-truncLowerObs x M (T^[k.1] (T t))) :=
            Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
          positivity
        calc μ.real (atomSet x M t (m + 1))
            ≤ μ.real (atomSet x M (T t) m) := hstep
          _ ≤ truncDistortConst x *
                ∏ k : Fin m, Real.exp (-truncLowerObs x M (T^[k.1] (T t))) := hih
          _ ≤ Real.exp (-truncLowerObs x M t) *
                (truncDistortConst x *
                  ∏ k : Fin m, Real.exp (-truncLowerObs x M (T^[k.1] (T t)))) :=
              le_mul_of_one_le_left htail_nn h1_le
          _ = truncDistortConst x *
                ∏ k : Fin (m + 1), Real.exp (-truncLowerObs x M (T^[k.1] t)) := by
              rw [hprod_succ]
              ring

/-! ### Integrability, Shannon–McMillan–Breiman, Birkhoff, and Dominated Convergence -/

private lemma measurable_truncLowerObs (x : ℝ) (M : ℕ) : Measurable (truncLowerObs x M) := by
  have heq : truncLowerObs x M = fun s ↦
      if s ∈ Ioc (x / (x + (M : ℝ))) 1 then Real.log (x / s ^ 2)
      else if s ∈ Ioc 0 (x / (x + (M : ℝ))) then -Real.log (truncDistortConst x)
      else 0 := funext fun _ ↦ rfl
  rw [heq]
  exact ((measurable_const.div (measurable_id.pow_const 2)).log).ite measurableSet_Ioc
    (measurable_const.ite measurableSet_Ioc measurable_const)

private lemma abs_truncLowerObs_le {x : ℝ} (hx : 1 ≤ x) (M : ℕ) (s : ℝ) :
    |truncLowerObs x M s| ≤ |forwardLogObs x s| + Real.log (truncDistortConst x) := by
  have hx0 : 0 < x := by linarith
  have hC_pos : 0 < Real.log (truncDistortConst x) :=
    Real.log_pos (one_lt_truncDistortConst hx0)
  by_cases h1 : s ∈ Ioc (x / (x + (M : ℝ))) 1
  · have hM_pos : 0 < x + (M : ℝ) := by positivity
    have hs_Ioc : s ∈ Ioc (0 : ℝ) 1 := ⟨lt_trans (div_pos hx0 hM_pos) h1.1, h1.2⟩
    rw [truncLowerObs_apply, ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
      forwardLogObs_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hs_Ioc h)]
    linarith
  · by_cases h2 : s ∈ Ioc 0 (x / (x + (M : ℝ)))
    · rw [truncLowerObs_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), abs_neg, abs_of_pos hC_pos]
      linarith [abs_nonneg (forwardLogObs x s)]
    · rw [truncLowerObs_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2), abs_zero]
      linarith [abs_nonneg (forwardLogObs x s), hC_pos]

private lemma integrable_truncLowerObs {x : ℝ} (hx : 1 ≤ x) (M : ℕ) :
    Integrable (truncLowerObs x M) (GenContFract.genGaussMeasure x) := by
  have hx0 : 0 < x := by linarith
  set μ := GenContFract.genGaussMeasure x
  have : IsProbabilityMeasure μ := GenContFract.isProbabilityMeasure_genGaussMeasure hx0
  have hdom : Integrable (fun s ↦ |forwardLogObs x s| + Real.log (truncDistortConst x)) μ :=
    (integrable_forwardLogObs hx0).abs.add (integrable_const _)
  refine hdom.mono' (measurable_truncLowerObs x M).aestronglyMeasurable ?_
  filter_upwards with s
  rw [Real.norm_eq_abs]
  exact abs_truncLowerObs_le hx M s

private lemma tendsto_truncLowerObs {x : ℝ} (hx : 0 < x) (s : ℝ) :
    Tendsto (fun M : ℕ ↦ truncLowerObs x M s) atTop (𝓝 (forwardLogObs x s)) := by
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · have hlim : Tendsto (fun M : ℕ ↦ x / (x + (M : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop)
    have hev : ∀ᶠ M : ℕ in atTop, x / (x + (M : ℝ)) < s :=
      hlim.eventually (Iio_mem_nhds hs.1)
    refine tendsto_const_nhds.congr' (hev.mono fun M hM ↦ ?_)
    have h1 : s ∈ Ioc (x / (x + (M : ℝ))) 1 := ⟨hM, hs.2⟩
    dsimp only
    rw [truncLowerObs_apply, ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
      forwardLogObs_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hs h)]
  · refine tendsto_const_nhds.congr fun M ↦ ?_
    have hM_pos : 0 < x + (M : ℝ) := by positivity
    have hx_div_pos : 0 < x / (x + (M : ℝ)) := div_pos hx hM_pos
    have hx_div_le : x / (x + (M : ℝ)) ≤ 1 :=
      (div_le_one hM_pos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) M])
    have h1 : s ∉ Ioc (x / (x + (M : ℝ))) 1 := fun hm ↦
      hs ⟨lt_trans hx_div_pos hm.1, hm.2⟩
    have h2 : s ∉ Ioc 0 (x / (x + (M : ℝ))) := fun hm ↦
      hs ⟨hm.1, hm.2.trans hx_div_le⟩
    rw [truncLowerObs_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
      forwardLogObs_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hs)]

private lemma birkhoffSum_eq_sum_fin {α : Type*} (T : α → α) (g : α → ℝ) (n : ℕ) (t : α) :
    birkhoffSum T g n t = ∑ k : Fin n, g (T^[k.1] t) := by
  induction n with
  | zero => simp [birkhoffSum_zero_apply]
  | succ n ih =>
    rw [birkhoffSum_succ_apply, ih, Fin.sum_univ_castSucc]
    rfl

private lemma integral_truncLowerObs_le_dynamicalPartitionEntropy {x : ℝ} (hx : 1 ≤ x) (M : ℕ) :
    ∫ s, truncLowerObs x M s ∂(GenContFract.genGaussMeasure x) ≤
      dynamicalPartitionEntropy (forwardGaussMap x) (GenContFract.genGaussMeasure x)
        (forwardTruncPartition x M) := by
  have hx0 : 0 < x := by linarith
  set μ := GenContFract.genGaussMeasure x
  set T := forwardGaussMap x
  set P := forwardTruncPartition x M
  have : IsProbabilityMeasure μ := GenContFract.isProbabilityMeasure_genGaussMeasure hx0
  have hE : Ergodic T μ := ergodic_forwardGaussMap hx
  have hP : ∀ A ∈ P.parts, MeasurableSet A :=
    fun _ hA ↦ measurableSet_of_mem_forwardTruncPartition hx0 M hA
  have hae_pos : ∀ᵐ t ∂μ, ∀ n : ℕ,
      ∀ A ∈ ((P.dynamicalRefinement T n).parts : Set (Set ℝ)), t ∈ A → 0 < μ.real A := by
    rw [ae_all_iff]
    intro n
    rw [ae_ball_iff (P.dynamicalRefinement T n).parts.countable_toSet]
    intro A _
    by_cases h0 : μ.real A = 0
    · have hμ0 : μ A = 0 := by
        rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h0
        exact h0.resolve_right (measure_ne_top μ A)
      have hae : ∀ᵐ t ∂μ, t ∉ A := by rw [ae_iff]; simpa using hμ0
      filter_upwards [hae] with t ht htA using absurd htA ht
    · exact Eventually.of_forall fun _ _ ↦ lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
  have hcomb := (ae_orbit_mem_Ioc hx0).and
    (hae_pos.and ((hE.ae_tendsto_infoFun_dynamicalRefinement_div hP).and
      (hE.ae_tendsto_birkhoffAverage_integral (integrable_truncLowerObs hx M))))
  obtain ⟨t, ht_orb, ht_pos, ht_smb, ht_birk⟩ := hcomb.exists
  have hineq : ∀ n : ℕ, 1 ≤ n →
      -(Real.log (truncDistortConst x)) / (n : ℝ) +
          birkhoffAverage ℝ T (truncLowerObs x M) n t ≤
        (1 / (n : ℝ)) * infoFun μ (P.dynamicalRefinement T n) t := by
    intro n hn
    have hsup : (⋃ A ∈ (P.dynamicalRefinement T n).parts, A) = Set.univ := by
      simpa [Finset.sup_id_set_eq_sUnion] using (P.dynamicalRefinement T n).sup_parts
    obtain ⟨A, hA_parts, htA⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ t)
    have hA_pos : 0 < μ.real A := ht_pos n A hA_parts htA
    have hA_eq : A = atomSet x M t n := by
      dsimp only [P] at hA_parts
      rw [forwardTruncPartition_apply] at hA_parts
      exact mem_parts_dynamicalRefinement_ofFibers (forwardTruncIndex x M) T n hA_parts htA
    have hmeas_le : μ.real A ≤ truncDistortConst x *
        Real.exp (-∑ k : Fin n, truncLowerObs x M (T^[k.1] t)) := by
      have h0 := hA_eq ▸ measureReal_atomSet_le hx M n t ht_orb
      simpa only [← Finset.sum_neg_distrib, Real.exp_sum] using h0
    have hrhs_pos : 0 < truncDistortConst x *
        Real.exp (-∑ k : Fin n, truncLowerObs x M (T^[k.1] t)) :=
      mul_pos (truncDistortConst_pos hx0) (Real.exp_pos _)
    have hlog_le : -Real.log (truncDistortConst x *
          Real.exp (-∑ k : Fin n, truncLowerObs x M (T^[k.1] t))) ≤
        -Real.log (μ.real A) :=
      neg_le_neg (Real.log_le_log hA_pos hmeas_le)
    rw [Real.log_mul (truncDistortConst_pos hx0).ne' (Real.exp_pos _).ne',
      Real.log_exp, ← infoFun_apply_of_mem μ hA_parts htA] at hlog_le
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hdiv := div_le_div_of_nonneg_right hlog_le hn_pos.le
    have hlhs : (- (Real.log (truncDistortConst x) +
          -∑ k : Fin n, truncLowerObs x M (T^[k.1] t))) / (n : ℝ) =
        -(Real.log (truncDistortConst x)) / (n : ℝ) +
          birkhoffAverage ℝ T (truncLowerObs x M) n t := by
      rw [birkhoffAverage, smul_eq_mul, birkhoffSum_eq_sum_fin]
      ring
    have hrhs : infoFun μ (P.dynamicalRefinement T n) t / (n : ℝ) =
        (1 / (n : ℝ)) * infoFun μ (P.dynamicalRefinement T n) t := by
      rw [one_div, div_eq_inv_mul]
    rw [hlhs, hrhs] at hdiv
    exact hdiv
  have ht_lhs : Tendsto (fun n : ℕ ↦
        -(Real.log (truncDistortConst x)) / (n : ℝ) +
          birkhoffAverage ℝ T (truncLowerObs x M) n t) atTop
      (𝓝 (0 + ∫ s, truncLowerObs x M s ∂μ)) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add ht_birk
  rw [zero_add] at ht_lhs
  exact le_of_tendsto_of_tendsto ht_lhs ht_smb ((eventually_ge_atTop 1).mono hineq)

/-! ### Lower entropy bound and full Proposition 2.1(2) Rokhlin formula -/

/-- **Proposition 2.1(2) (lower Kolmogorov–Sinai entropy bound for `x ≥ 1`)**:
`ENNReal.ofReal (forwardEntropy x) ≤ h_{μ_x}(T_x)`. -/
theorem le_kolmogorovSinaiEntropy_forwardGaussMap {x : ℝ} (hx : 1 ≤ x) :
    ENNReal.ofReal (forwardEntropy x) ≤
      kolmogorovSinaiEntropy (forwardGaussMap x) (GenContFract.genGaussMeasure x) := by
  have hx0 : 0 < x := by linarith
  set μ := GenContFract.genGaussMeasure x
  set T := forwardGaussMap x
  have : IsProbabilityMeasure μ := GenContFract.isProbabilityMeasure_genGaussMeasure hx0
  have hM_le : ∀ M : ℕ, ENNReal.ofReal (∫ s, truncLowerObs x M s ∂μ) ≤
      kolmogorovSinaiEntropy T μ := fun M ↦ by
    have h1 := ENNReal.ofReal_le_ofReal (integral_truncLowerObs_le_dynamicalPartitionEntropy hx M)
    have h2 : ENNReal.ofReal (dynamicalPartitionEntropy T μ (forwardTruncPartition x M)) ≤
        kolmogorovSinaiEntropy T μ := by
      rw [kolmogorovSinaiEntropy_def]
      exact le_iSup₂ (f := fun (P₁ : Finpartition (Set.univ : Set ℝ))
        (_ : ∀ A ∈ P₁.parts, MeasurableSet A) ↦
          ENNReal.ofReal (dynamicalPartitionEntropy T μ P₁))
        (forwardTruncPartition x M)
        (fun _ hA ↦ measurableSet_of_mem_forwardTruncPartition hx0 M hA)
    exact h1.trans h2
  have hdom_int : Integrable (fun s ↦ |forwardLogObs x s| + Real.log (truncDistortConst x)) μ :=
    (integrable_forwardLogObs hx0).abs.add (integrable_const _)
  have hdom_tendsto : Tendsto (fun M : ℕ ↦ ∫ s, truncLowerObs x M s ∂μ) atTop
      (𝓝 (∫ s, forwardLogObs x s ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun s ↦ |forwardLogObs x s| + Real.log (truncDistortConst x))
      (fun M ↦ (measurable_truncLowerObs x M).aestronglyMeasurable) hdom_int
      (fun M ↦ Eventually.of_forall fun s ↦ ?_)
      (Eventually.of_forall fun s ↦ tendsto_truncLowerObs hx0 s)
    rw [Real.norm_eq_abs]
    exact abs_truncLowerObs_le hx M s
  have henn_tendsto : Tendsto (fun M : ℕ ↦ ENNReal.ofReal (∫ s, truncLowerObs x M s ∂μ))
      atTop (𝓝 (ENNReal.ofReal (∫ s, forwardLogObs x s ∂μ))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hdom_tendsto
  have hle : ENNReal.ofReal (∫ s, forwardLogObs x s ∂μ) ≤ kolmogorovSinaiEntropy T μ :=
    le_of_tendsto henn_tendsto (Eventually.of_forall hM_le)
  rwa [integral_forwardLogObs hx0, ← forwardEntropy_eq_integral_div hx0] at hle

/-- **Proposition 2.1(2) (Rokhlin entropy formula for `x ≥ 1`)**:
`h_{μ_x}(T_x) = ENNReal.ofReal (forwardEntropy x)`. -/
theorem kolmogorovSinaiEntropy_forwardGaussMap {x : ℝ} (hx : 1 ≤ x) :
    kolmogorovSinaiEntropy (forwardGaussMap x) (GenContFract.genGaussMeasure x) =
      ENNReal.ofReal (forwardEntropy x) :=
  le_antisymm (kolmogorovSinaiEntropy_forwardGaussMap_le hx)
    (le_kolmogorovSinaiEntropy_forwardGaussMap hx)

/-- **Proposition 2.1(2) (Rokhlin log-Jacobian integral form for `x ≥ 1`)**:
`h_{μ_x}(T_x) = ENNReal.ofReal ((1 / log ((x + 1) / x)) * ∫ t in 0..1, log (x / t^2) / (x + t))`.
-/
theorem kolmogorovSinaiEntropy_forwardGaussMap_eq_integral {x : ℝ} (hx : 1 ≤ x) :
    kolmogorovSinaiEntropy (forwardGaussMap x) (GenContFract.genGaussMeasure x) =
      ENNReal.ofReal ((1 / Real.log ((x + 1) / x)) *
        ∫ t in (0 : ℝ)..1, Real.log (x / t ^ 2) / (x + t)) := by
  have hx0 : 0 < x := by linarith
  rw [kolmogorovSinaiEntropy_forwardGaussMap hx, forwardEntropy_eq_integral_div hx0]

/-- **Proposition 2.1(2) (dilogarithm form for `x ≥ 1`)**:
`h_{μ_x}(T_x)` in terms of the paper's Spence dilogarithm `paperLi2 (x + 1)`. -/
theorem kolmogorovSinaiEntropy_forwardGaussMap_eq_dilogarithm {x : ℝ} (hx : 1 ≤ x) :
    kolmogorovSinaiEntropy (forwardGaussMap x) (GenContFract.genGaussMeasure x) =
      ENNReal.ofReal ((1 / Real.log ((x + 1) / x)) *
        (2 * Real.pi ^ 2 / 3 + 2 * paperLi2 (x + 1) + Real.log (x + 1) * Real.log x)) := by
  rw [kolmogorovSinaiEntropy_forwardGaussMap hx, forwardEntropy_apply]

/-- **Proposition 2.1(2) (complex dilogarithm form for `x ≥ 1`)**:
`h_{μ_x}(T_x)` expressed via the real part of `TauCeti.Polylog.polylog 2 (-x)`. -/
theorem kolmogorovSinaiEntropy_forwardGaussMap_eq_re_polylog {x : ℝ} (hx : 1 ≤ x) :
    kolmogorovSinaiEntropy (forwardGaussMap x) (GenContFract.genGaussMeasure x) =
      ENNReal.ofReal ((1 / Real.log ((x + 1) / x)) *
        (Real.pi ^ 2 / 3 + 2 * (TauCeti.Polylog.polylog 2 (-(x : ℂ))).re +
          Real.log (x + 1) * Real.log x)) := by
  have hx0 : 0 ≤ x := by linarith
  rw [kolmogorovSinaiEntropy_forwardGaussMap_eq_dilogarithm hx, paperLi2_add_one_eq_re_polylog hx0]
  ring_nf

private lemma kolmogorovSinaiEntropy_le_of_ae_semiconj
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}
    {T : X → X} {S : Y → Y} {φ : X → Y}
    (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S ν ν)
    (hφ : MeasurePreserving φ μ ν) (hsemi : φ ∘ T =ᵐ[μ] S ∘ φ) :
    kolmogorovSinaiEntropy S ν ≤ kolmogorovSinaiEntropy T μ := by
  classical
  let E : Set X := {t : X | ∀ k : ℕ, φ (T (T^[k] t)) = S (φ (T^[k] t))}
  have hE_ae : ∀ᵐ t ∂μ, t ∈ E :=
    ae_all_iff.mpr fun k ↦ (hT.iterate k).quasiMeasurePreserving.ae hsemi
  have hE_null : μ Eᶜ = 0 := ae_iff.mp hE_ae
  have hE_T : ∀ {t : X}, t ∈ E → T t ∈ E := fun {t} ht k ↦ by
    simpa only [← Function.iterate_succ_apply, ← Function.iterate_succ_apply'] using ht (k + 1)
  have hE_semi : ∀ {t : X}, t ∈ E → φ (T t) = S (φ t) := fun ht ↦ ht 0
  have hmeas_eq (A : Set X) : μ A = μ (A ∩ E) := by
    refine le_antisymm ?_ (measure_mono inter_subset_left)
    calc
      μ A ≤ μ ((A ∩ E) ∪ Eᶜ) := measure_mono fun t ht ↦ by
        by_cases h : t ∈ E <;> [exact Or.inl ⟨ht, h⟩; exact Or.inr h]
      _ ≤ μ (A ∩ E) + μ Eᶜ := measure_union_le _ _
      _ = μ (A ∩ E) := by rw [hE_null, add_zero]
  have hreal_eq (A : Set X) : μ.real A = μ.real (A ∩ E) := by
    simp only [measureReal_def, hmeas_eq A]
  let SameTrace (Q₁ Q₂ : Finpartition (Set.univ : Set X)) : Prop :=
    ∀ C : Set X, C.Nonempty → ((∃ A ∈ Q₁.parts, A ∩ E = C) ↔ (∃ B ∈ Q₂.parts, B ∩ E = C))
  have htrace_ent : ∀ {Q₁ Q₂ : Finpartition (Set.univ : Set X)}, SameTrace Q₁ Q₂ →
      partitionEntropy μ Q₁ = partitionEntropy μ Q₂ := by
    intro Q₁ Q₂ hST
    let S₁ := Q₁.parts.filter (fun A ↦ (A ∩ E).Nonempty)
    let S₂ := Q₂.parts.filter (fun B ↦ (B ∩ E).Nonempty)
    have hsum1 : partitionEntropy μ Q₁ = ∑ A ∈ S₁, Real.negMulLog (μ.real (A ∩ E)) := by
      rw [partitionEntropy_def]
      calc
        ∑ A ∈ Q₁.parts, Real.negMulLog (μ.real A)
          = ∑ A ∈ Q₁.parts, Real.negMulLog (μ.real (A ∩ E)) := by
            refine Finset.sum_congr rfl fun A _ ↦ by rw [hreal_eq A]
        _ = ∑ A ∈ S₁, Real.negMulLog (μ.real (A ∩ E)) := by
            refine (Finset.sum_filter_of_ne fun A _ hne ↦ ?_).symm
            by_contra hemp
            rw [Set.not_nonempty_iff_eq_empty] at hemp
            exact hne (by simp [hemp])
    have hsum2 : partitionEntropy μ Q₂ = ∑ B ∈ S₂, Real.negMulLog (μ.real (B ∩ E)) := by
      rw [partitionEntropy_def]
      calc
        ∑ B ∈ Q₂.parts, Real.negMulLog (μ.real B)
          = ∑ B ∈ Q₂.parts, Real.negMulLog (μ.real (B ∩ E)) := by
            refine Finset.sum_congr rfl fun B _ ↦ by rw [hreal_eq B]
        _ = ∑ B ∈ S₂, Real.negMulLog (μ.real (B ∩ E)) := by
            refine (Finset.sum_filter_of_ne fun B _ hne ↦ ?_).symm
            by_contra hemp
            rw [Set.not_nonempty_iff_eq_empty] at hemp
            exact hne (by simp [hemp])
    have hinj1 : Set.InjOn (· ∩ E) S₁ := by
      intro A₁ hA₁ A₂ hA₂ heq
      change A₁ ∩ E = A₂ ∩ E at heq
      simp only [S₁, Finset.mem_coe, Finset.mem_filter] at hA₁ hA₂
      by_contra hne
      obtain ⟨t, ht⟩ := hA₁.2
      have ht2 : t ∈ A₂ ∩ E := heq ▸ ht
      exact (Set.disjoint_left.mp (Q₁.disjoint hA₁.1 hA₂.1 hne)) ht.1 ht2.1
    have hinj2 : Set.InjOn (· ∩ E) S₂ := by
      intro B₁ hB₁ B₂ hB₂ heq
      change B₁ ∩ E = B₂ ∩ E at heq
      simp only [S₂, Finset.mem_coe, Finset.mem_filter] at hB₁ hB₂
      by_contra hne
      obtain ⟨t, ht⟩ := hB₁.2
      have ht2 : t ∈ B₂ ∩ E := heq ▸ ht
      exact (Set.disjoint_left.mp (Q₂.disjoint hB₁.1 hB₂.1 hne)) ht.1 ht2.1
    have himg : S₁.image (· ∩ E) = S₂.image (· ∩ E) := by
      ext C
      simp only [Finset.mem_image, Finset.mem_filter, S₁, S₂]
      constructor
      · rintro ⟨A, ⟨hA, hAne⟩, rfl⟩
        obtain ⟨B, hB, hBC⟩ := (hST (A ∩ E) hAne).mp ⟨A, hA, rfl⟩
        exact ⟨B, ⟨hB, hBC ▸ hAne⟩, hBC⟩
      · rintro ⟨B, ⟨hB, hBne⟩, rfl⟩
        obtain ⟨A, hA, hAC⟩ := (hST (B ∩ E) hBne).mpr ⟨B, hB, rfl⟩
        exact ⟨A, ⟨hA, hAC ▸ hBne⟩, hAC⟩
    rw [hsum1, ← Finset.sum_image (f := fun C ↦ Real.negMulLog (μ.real C)) hinj1, himg,
      Finset.sum_image (f := fun C ↦ Real.negMulLog (μ.real C)) hinj2, ← hsum2]
  have htrace_inf : ∀ {Q₁ Q₁' Q₂ Q₂' : Finpartition (Set.univ : Set X)},
      SameTrace Q₁ Q₁' → SameTrace Q₂ Q₂' → SameTrace (Q₁ ⊓ Q₂) (Q₁' ⊓ Q₂') := by
    intro Q₁ Q₁' Q₂ Q₂' h1 h2 C hC
    have mem_inf_iff (P₁ P₂ : Finpartition (Set.univ : Set X)) (D : Set X) :
        D ∈ (P₁ ⊓ P₂).parts ↔ D ≠ ∅ ∧ ∃ A₁ ∈ P₁.parts, ∃ A₂ ∈ P₂.parts, A₁ ∩ A₂ = D := by
      rw [Finpartition.parts_inf, Finset.mem_erase, Finset.mem_image, bot_eq_empty]
      constructor
      · rintro ⟨hD, ⟨⟨A₁, A₂⟩, hmem, rfl⟩⟩
        rw [Finset.mem_product] at hmem
        exact ⟨hD, A₁, hmem.1, A₂, hmem.2, rfl⟩
      · rintro ⟨hD, A₁, hA₁, A₂, hA₂, rfl⟩
        exact ⟨hD, ⟨(A₁, A₂), Finset.mem_product.mpr ⟨hA₁, hA₂⟩, rfl⟩⟩
    constructor
    · rintro ⟨A, hA, rfl⟩
      rcases (mem_inf_iff Q₁ Q₂ A).mp hA with ⟨_, A₁, hA₁, A₂, hA₂, rfl⟩
      have hne1 : (A₁ ∩ E).Nonempty := let ⟨t, ht⟩ := hC; ⟨t, ht.1.1, ht.2⟩
      have hne2 : (A₂ ∩ E).Nonempty := let ⟨t, ht⟩ := hC; ⟨t, ht.1.2, ht.2⟩
      obtain ⟨B₁, hB₁, hE1⟩ := (h1 (A₁ ∩ E) hne1).mp ⟨A₁, hA₁, rfl⟩
      obtain ⟨B₂, hB₂, hE2⟩ := (h2 (A₂ ∩ E) hne2).mp ⟨A₂, hA₂, rfl⟩
      have hB_eq : (B₁ ∩ B₂) ∩ E = (A₁ ∩ A₂) ∩ E := by
        ext t; simp only [Set.mem_inter_iff]
        have ht1 : t ∈ B₁ ∧ t ∈ E ↔ t ∈ A₁ ∧ t ∈ E := Set.ext_iff.mp hE1 t
        have ht2 : t ∈ B₂ ∧ t ∈ E ↔ t ∈ A₂ ∧ t ∈ E := Set.ext_iff.mp hE2 t
        tauto
      have hBne : B₁ ∩ B₂ ≠ ∅ := Set.nonempty_iff_ne_empty.mp
        (let ⟨t, ht⟩ := hC; ⟨t, (hB_eq ▸ ht).1⟩)
      exact ⟨B₁ ∩ B₂, (mem_inf_iff Q₁' Q₂' (B₁ ∩ B₂)).mpr ⟨hBne, B₁, hB₁, B₂, hB₂, rfl⟩, hB_eq⟩
    · rintro ⟨B, hB, rfl⟩
      rcases (mem_inf_iff Q₁' Q₂' B).mp hB with ⟨_, B₁, hB₁, B₂, hB₂, rfl⟩
      have hne1 : (B₁ ∩ E).Nonempty := let ⟨t, ht⟩ := hC; ⟨t, ht.1.1, ht.2⟩
      have hne2 : (B₂ ∩ E).Nonempty := let ⟨t, ht⟩ := hC; ⟨t, ht.1.2, ht.2⟩
      obtain ⟨A₁, hA₁, hE1⟩ := (h1 (B₁ ∩ E) hne1).mpr ⟨B₁, hB₁, rfl⟩
      obtain ⟨A₂, hA₂, hE2⟩ := (h2 (B₂ ∩ E) hne2).mpr ⟨B₂, hB₂, rfl⟩
      have hA_eq : (A₁ ∩ A₂) ∩ E = (B₁ ∩ B₂) ∩ E := by
        ext t; simp only [Set.mem_inter_iff]
        have ht1 : t ∈ A₁ ∧ t ∈ E ↔ t ∈ B₁ ∧ t ∈ E := Set.ext_iff.mp hE1 t
        have ht2 : t ∈ A₂ ∧ t ∈ E ↔ t ∈ B₂ ∧ t ∈ E := Set.ext_iff.mp hE2 t
        tauto
      have hAne : A₁ ∩ A₂ ≠ ∅ := Set.nonempty_iff_ne_empty.mp
        (let ⟨t, ht⟩ := hC; ⟨t, (hA_eq ▸ ht).1⟩)
      exact ⟨A₁ ∩ A₂, (mem_inf_iff Q₁ Q₂ (A₁ ∩ A₂)).mpr ⟨hAne, A₁, hA₁, A₂, hA₂, rfl⟩, hA_eq⟩
  have htrace_pre : ∀ {Q₁ Q₂ : Finpartition (Set.univ : Set X)},
      SameTrace Q₁ Q₂ → SameTrace (Q₁.preimage T) (Q₂.preimage T) := by
    intro Q₁ Q₂ hQ C hC
    constructor
    · rintro ⟨A, hA, rfl⟩
      rcases (Finpartition.mem_parts_preimage_iff).mp hA with ⟨_, A₀, hA₀, rfl⟩
      have hne0 : (A₀ ∩ E).Nonempty := let ⟨t, ht⟩ := hC; ⟨T t, ht.1, hE_T ht.2⟩
      obtain ⟨B₀, hB₀, hEB⟩ := (hQ (A₀ ∩ E) hne0).mp ⟨A₀, hA₀, rfl⟩
      have hB_eq : (T ⁻¹' B₀) ∩ E = (T ⁻¹' A₀) ∩ E := by
        ext t
        simp only [Set.mem_inter_iff, Set.mem_preimage]
        exact ⟨fun ⟨htB, htE⟩ ↦ ⟨(Set.ext_iff.mp hEB (T t)).mp ⟨htB, hE_T htE⟩ |>.1, htE⟩,
          fun ⟨htA, htE⟩ ↦ ⟨(Set.ext_iff.mp hEB (T t)).mpr ⟨htA, hE_T htE⟩ |>.1, htE⟩⟩
      have hBne : T ⁻¹' B₀ ≠ ∅ := Set.nonempty_iff_ne_empty.mp
        (let ⟨t, ht⟩ := hC; ⟨t, (hB_eq ▸ ht).1⟩)
      exact ⟨T ⁻¹' B₀, Finpartition.mem_parts_preimage_iff.mpr ⟨hBne, B₀, hB₀, rfl⟩, hB_eq⟩
    · rintro ⟨B, hB, rfl⟩
      rcases (Finpartition.mem_parts_preimage_iff).mp hB with ⟨_, B₀, hB₀, rfl⟩
      have hne0 : (B₀ ∩ E).Nonempty := let ⟨t, ht⟩ := hC; ⟨T t, ht.1, hE_T ht.2⟩
      obtain ⟨A₀, hA₀, hEA⟩ := (hQ (B₀ ∩ E) hne0).mpr ⟨B₀, hB₀, rfl⟩
      have hA_eq : (T ⁻¹' A₀) ∩ E = (T ⁻¹' B₀) ∩ E := by
        ext t
        simp only [Set.mem_inter_iff, Set.mem_preimage]
        exact ⟨fun ⟨htA, htE⟩ ↦ ⟨(Set.ext_iff.mp hEA (T t)).mp ⟨htA, hE_T htE⟩ |>.1, htE⟩,
          fun ⟨htB, htE⟩ ↦ ⟨(Set.ext_iff.mp hEA (T t)).mpr ⟨htB, hE_T htE⟩ |>.1, htE⟩⟩
      have hAne : T ⁻¹' A₀ ≠ ∅ := Set.nonempty_iff_ne_empty.mp
        (let ⟨t, ht⟩ := hC; ⟨t, (hA_eq ▸ ht).1⟩)
      exact ⟨T ⁻¹' A₀, Finpartition.mem_parts_preimage_iff.mpr ⟨hAne, A₀, hA₀, rfl⟩, hA_eq⟩
  have htrace_semi : ∀ R : Finpartition (Set.univ : Set Y),
      SameTrace ((R.preimage S).preimage φ) ((R.preimage φ).preimage T) := by
    intro R C hC
    rw [← Finpartition.preimage_comp, ← Finpartition.preimage_comp]
    constructor
    · rintro ⟨A, hA, rfl⟩
      rcases Finpartition.mem_parts_preimage_iff.mp hA with ⟨_, D, hD, rfl⟩
      have hB_eq : ((φ ∘ T) ⁻¹' D) ∩ E = ((S ∘ φ) ⁻¹' D) ∩ E := by
        ext t
        simp only [Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply]
        exact ⟨fun ⟨ht1, htE⟩ ↦ ⟨(hE_semi htE) ▸ ht1, htE⟩,
          fun ⟨ht1, htE⟩ ↦ ⟨(hE_semi htE).symm ▸ ht1, htE⟩⟩
      have hBne : (φ ∘ T) ⁻¹' D ≠ ∅ := Set.nonempty_iff_ne_empty.mp
        (let ⟨t, ht⟩ := hC; ⟨t, (hB_eq ▸ ht).1⟩)
      exact ⟨(φ ∘ T) ⁻¹' D, Finpartition.mem_parts_preimage_iff.mpr ⟨hBne, D, hD, rfl⟩, hB_eq⟩
    · rintro ⟨B, hB, rfl⟩
      rcases Finpartition.mem_parts_preimage_iff.mp hB with ⟨_, D, hD, rfl⟩
      have hA_eq : ((S ∘ φ) ⁻¹' D) ∩ E = ((φ ∘ T) ⁻¹' D) ∩ E := by
        ext t
        simp only [Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply]
        exact ⟨fun ⟨ht1, htE⟩ ↦ ⟨(hE_semi htE).symm ▸ ht1, htE⟩,
          fun ⟨ht1, htE⟩ ↦ ⟨(hE_semi htE) ▸ ht1, htE⟩⟩
      have hAne : (S ∘ φ) ⁻¹' D ≠ ∅ := Set.nonempty_iff_ne_empty.mp
        (let ⟨t, ht⟩ := hC; ⟨t, (hA_eq ▸ ht).1⟩)
      exact ⟨(S ∘ φ) ⁻¹' D, Finpartition.mem_parts_preimage_iff.mpr ⟨hAne, D, hD, rfl⟩, hA_eq⟩
  have htrace_dyn : ∀ (P : Finpartition (Set.univ : Set Y)) (n : ℕ),
      SameTrace ((P.dynamicalRefinement S n).preimage φ)
        ((P.preimage φ).dynamicalRefinement T n) := by
    intro P n
    induction n with
    | zero =>
      rw [Finpartition.dynamicalRefinement_zero, Finpartition.dynamicalRefinement_zero,
        Finpartition.preimage_top]
      exact fun _ _ ↦ Iff.rfl
    | succ n ih =>
      rw [Finpartition.dynamicalRefinement_succ, Finpartition.dynamicalRefinement_succ,
        Finpartition.preimage_inf]
      refine htrace_inf (fun _ _ ↦ Iff.rfl) ?_
      intro C hC
      exact (htrace_semi (P.dynamicalRefinement S n) C hC).trans (htrace_pre ih C hC)
  rw [kolmogorovSinaiEntropy_def]
  refine iSup₂_le fun P hP ↦ ?_
  have hdpe : dynamicalPartitionEntropy S ν P = dynamicalPartitionEntropy T μ (P.preimage φ) := by
    rw [dynamicalPartitionEntropy_def, dynamicalPartitionEntropy_def]
    congr 1; ext r
    simp only [Set.mem_image]
    refine exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
    have hPm : ∀ A ∈ (P.dynamicalRefinement S n).parts, MeasurableSet A :=
      fun _ ↦ P.measurableSet_of_mem_dynamicalRefinement hP hS.measurable n
    rw [← hφ.partitionEntropy_preimage hPm, htrace_ent (htrace_dyn P n)]
  rw [hdpe, kolmogorovSinaiEntropy_def]
  exact le_iSup₂ (f := fun (P₁ : Finpartition (Set.univ : Set X))
    (_ : ∀ A ∈ P₁.parts, MeasurableSet A) ↦ ENNReal.ofReal (dynamicalPartitionEntropy T μ P₁))
    (P.preimage φ) (fun _ ↦ Finpartition.measurableSet_of_mem_preimage hP hφ.measurable)

/-- **Proposition 2.1(2) on the Borel subtype `[0, 1]` (`x ≥ 1`)**: `kolmogorovSinaiEntropy` of
`forwardGaussMapIcc x` with respect to `genGaussMeasureIcc x` equals
`ENNReal.ofReal (forwardEntropy x)`. -/
theorem kolmogorovSinaiEntropy_forwardGaussMapIcc {x : ℝ} (hx : 1 ≤ x) :
    kolmogorovSinaiEntropy (forwardGaussMapIcc x) (genGaussMeasureIcc x) =
      ENNReal.ofReal (forwardEntropy x) := by
  have hx0 : 0 < x := by linarith
  have hprob_real : IsProbabilityMeasure (GenContFract.genGaussMeasure x) :=
    GenContFract.isProbabilityMeasure_genGaussMeasure hx0
  have hprob_icc : IsProbabilityMeasure (genGaussMeasureIcc x) :=
    isProbabilityMeasure_genGaussMeasureIcc hx0
  have hT_real : MeasurePreserving (forwardGaussMap x) (GenContFract.genGaussMeasure x)
      (GenContFract.genGaussMeasure x) := measurePreserving_forwardGaussMap hx0
  have hT_icc : MeasurePreserving (forwardGaussMapIcc x) (genGaussMeasureIcc x)
      (genGaussMeasureIcc x) := measurePreserving_forwardGaussMapIcc hx0
  obtain ⟨φ, _, hφ, _, _, _, hsemi⟩ :=
    isMeasurablyIsomorphic_iff.mp (isMeasurablyIsomorphic_forwardGaussMapIcc hx0)
  have hle : kolmogorovSinaiEntropy (forwardGaussMapIcc x) (genGaussMeasureIcc x) ≤
      kolmogorovSinaiEntropy (forwardGaussMap x) (GenContFract.genGaussMeasure x) :=
    kolmogorovSinaiEntropy_le_of_ae_semiconj hT_real hT_icc hφ hsemi.1
  have hge : kolmogorovSinaiEntropy (forwardGaussMap x) (GenContFract.genGaussMeasure x) ≤
      kolmogorovSinaiEntropy (forwardGaussMapIcc x) (genGaussMeasureIcc x) :=
    hT_real.kolmogorovSinaiEntropy_le_of_semiconj
      ⟨measurable_subtype_coe, map_coe_genGaussMeasureIcc x⟩
      (fun t ↦ by simp [forwardGaussMapIcc_coe])
  rw [le_antisymm hle hge, kolmogorovSinaiEntropy_forwardGaussMap hx]

end Papers.arxiv_2512_11595
