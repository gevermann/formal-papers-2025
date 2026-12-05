module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Alberto Cabada and Paula Cambeses-Franco, "Reflection equation with piecewise constant
   arguments", arXiv:2501.11652 (v2), https://arxiv.org/abs/2501.11652. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2501_11652.Defs
public import Papers.arxiv_2501_11652.Comparison
public import Papers.arxiv_2501_11652.ReflectionGreen
public import Papers.arxiv_2501_11652.PeriodicPiecewise
public import Papers.arxiv_2501_11652.ConstantSignUnit
public import Papers.arxiv_2501_11652.ConstantSignGeneral
public import Papers.arxiv_2501_11652.ConstantSignGeneralMin

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Papers.arxiv_2501_11652.ConstantSignUnitMin
import Papers.arxiv_2501_11652.ConstantSignUnitRegions
import Papers.arxiv_2501_11652.ReflectionGreenSign
import Papers.arxiv_2501_11652.SecondOrderGreen

/-!
# General-`T` Minimum Restriction, Conjecture, and Fixed-Point Approximation

Formalization of the second part of Section 5.4 of `arXiv:2501.11652v2`
(`Artigo-reflection-piecewise-periodico-v2.tex`, compiled lines 2013–2229):

- Proposition 5.22 (`reflPieceGreen_min_restriction_neg_param`,
  `reflPieceGreen_min_restriction_pos_param`, `reflPieceGreen_min_restriction_of_pos`,
  lines 2016–2028): restriction of candidate minimum points of `\overline{H}_{m, M}` when
  `m < 0` or `m > 0`.
- Conjecture 5.23 (`qBarAtZeroLeft`, `qBarAtZeroLeft_def`, `tendsto_qBar_zero_left_general`,
  `tendsto_qBar_zero_right_general`, `qBarAtZeroLeft_eq_qBarZeroLeft_of_le_one`,
  `reflPieceGreenMinConjecture`, `reflPieceGreenMinConjecture_def`, and the verified `0 < T ≤ 1`
  specialization `reflPieceGreenMinConjecture_of_le_one`, lines 2152–2154).
- Section 5.4.2 (`\label{secnume}`, lines 2168–2212): piecewise sum formula
  `fixedPointOpZero_reflPieceGreen_eq_sum`, Case 1 equivalence
  `reflPieceGreen_pos_iff_min_cands_pos_of_pos_params`, Case 2 bound
  `exists_fixedPointOpZero_lt_of_neg_param`, and Case 3 bound
  `lt_fixedPointOpZero_of_pos_param`.

Verified under standard Lean axioms. Source discrepancies: none in lines 2013–2229.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2501_11652

public section

private lemma neg_mem_Icc_local {T x : ℝ} (hx : x ∈ Icc (-T) T) : -x ∈ Icc (-T) T :=
  ⟨by linarith [hx.2], by linarith [hx.1]⟩

private lemma volume_pieceInterval_eq_zero_of_not_Ioo_local {T : ℝ} {k : PieceIndex T}
    (hk : (k.1 : ℝ) ∉ Ioo (-T) T) : volume (pieceInterval T k.1) = 0 := by
  have hcc := pieceIndex_coe_mem_Icc k
  let k0 : ℤ := k.1; change volume (pieceInterval T k0) = 0
  rcases eq_or_lt_of_le hcc.1 with hleft | hlt1
  · have hkn : k0 ≤ 0 := by exact_mod_cast (by linarith [hcc.2] : (k0 : ℝ) ≤ 0)
    let N : ℕ := (-k0).toNat; have hkN : k0 = -(N : ℤ) := by omega
    have hcast : (k0 : ℝ) = -(N : ℝ) := by exact_mod_cast hkN
    rw [show T = (N : ℝ) by linarith, hkN]; exact volume_pieceInterval_neg_natCast N
  · have hright : (k0 : ℝ) = T := le_antisymm hcc.2 (not_lt.mp fun hlt2 ↦ hk ⟨hlt1, hlt2⟩)
    have hkp : 0 ≤ k0 := by exact_mod_cast (by linarith [hcc.1, hcc.2] : (0 : ℝ) ≤ k0)
    let N : ℕ := k0.toNat; have hkN : k0 = (N : ℤ) := by omega
    have hcast : (k0 : ℝ) = (N : ℝ) := by exact_mod_cast hkN
    rw [show T = (N : ℝ) by linarith, hkN]; exact volume_pieceInterval_natCast N

private lemma pieceMatrix_inv_col_of_not_Ioo_local {T m M : ℝ}
    (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det) {j : PieceIndex T}
    (hj : (j.1 : ℝ) ∉ Ioo (-T) T) (i : PieceIndex T) :
    (pieceMatrix T M (reflGreen T m))⁻¹ i j = if i = j then 1 else 0 := by
  have hvol := volume_pieceInterval_eq_zero_of_not_Ioo_local hj
  have hcol : ∀ k, pieceMatrix T M (reflGreen T m) k j = if k = j then 1 else 0 := fun k ↦ by
    rw [pieceMatrix_apply, setIntegral_measure_zero _ hvol, mul_zero, add_zero]
  have hmul : ((pieceMatrix T M (reflGreen T m))⁻¹ * pieceMatrix T M (reflGreen T m)) i j =
      if i = j then 1 else 0 := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_apply]
  rwa [Matrix.mul_apply, Finset.sum_eq_single j (fun k _ hk ↦ by rw [hcol k]; simp [hk])
    (fun h ↦ absurd (Finset.mem_univ j) h), hcol j, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    mul_one] at hmul

/-! ### 1. Proposition at lines 2016–2028: Minimum restriction for `m < 0` and `m > 0` -/

private lemma continuousOn_snd_piece_modified {T m M t a b : ℝ} (hT : 0 < T)
    (hab : a < b) (ha : -T ≤ a) (hb : b ≤ T)
    (hIoo : ∀ x ∈ Ioo a b, x ∉ reflBreakSet T ∧ x ≠ t)
    {L : ℝ} (hleft : Tendsto (reflPieceGreen T m M t) (𝓝[<] b) (𝓝 L)) :
    ContinuousOn (fun x ↦ if x = b then L else reflPieceGreen T m M t x) (Icc a b) := by
  let g : ℝ → ℝ := fun x ↦ if x = b then L else reflPieceGreen T m M t x
  have hg_eq : ∀ x ∈ Ioo a b, g x = reflPieceGreen T m M t x := fun x hx ↦ ite_eq_right hx.2.ne
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · have hIcc_ins : Icc a b = insert a (Ioc a b) := (Set.insert_left_Ioc hab.le).symm
    rw [ContinuousWithinAt, hIcc_ins, nhdsWithin_insert, tendsto_sup]
    refine ⟨tendsto_pure_nhds g a, ?_⟩
    have hlim : Tendsto g (𝓝[Ioc a b] a) (𝓝 (reflPieceGreen T m M t a)) :=
      ((tendsto_reflPieceGreen_snd_right_general hT.le m M t a).mono_left
        (nhdsWithin_mono a (Ioc_subset_Ioi_self : Ioc a b ⊆ Ioi a))).congr' ?_
    · simpa only [g, ite_eq_right hab.ne] using hlim
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hab), self_mem_nhdsWithin] with y hy1 hy2
      exact (hg_eq y ⟨hy2.1, hy1⟩).symm
  · rcases eq_or_lt_of_le hx.2 with rfl | hxb
    · have hIcc_ins : Icc a x = insert x (Ico a x) := (Set.insert_right_Ico hab.le).symm
      rw [ContinuousWithinAt, hIcc_ins, nhdsWithin_insert, tendsto_sup]
      refine ⟨tendsto_pure_nhds g x, ?_⟩
      have hlim : Tendsto g (𝓝[Ico a x] x) (𝓝 L) :=
        (hleft.mono_left (nhdsWithin_mono x (Ico_subset_Iio_self : Ico a x ⊆ Iio x))).congr' ?_
      · simpa only [g, ↓reduceIte] using hlim
      · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hab), self_mem_nhdsWithin] with y hy1 hy2
        exact (hg_eq y ⟨hy1, hy2.2⟩).symm
    · have hx_sub := hIoo x ⟨hax, hxb⟩
      have hx_oo : x ∈ Ioo (-T) T := ⟨ha.trans_lt hax, hxb.trans_le hb⟩
      have hopen : IsOpen (Ioo (-T) T \ ({t} ∪ reflBreakSet T)) :=
        isOpen_Ioo.sdiff ((Set.finite_singleton t).union
          ((Set.finite_range (fun k : PieceIndex T ↦ (k.1 : ℝ))).subset fun _ h ↦
            let ⟨k, hk⟩ := mem_reflBreakSet.mp h; ⟨k, hk.symm⟩)).isClosed
      have hnhds : Icc (-T) T \ ({t} ∪ reflBreakSet T) ∈ 𝓝 x :=
        Filter.mem_of_superset (hopen.mem_nhds
          ⟨hx_oo, fun h ↦ h.elim (fun ht' ↦ hx_sub.2 (mem_singleton_iff.mp ht')) hx_sub.1⟩)
          fun y hy ↦ ⟨Ioo_subset_Icc_self hy.1, hy.2⟩
      have hcont := (continuousOn_reflPieceGreen_snd_off_pt_break hT.le m M t).continuousAt hnhds
      exact (hcont.congr_of_eventuallyEq
        (Eventually.mono (Ioo_mem_nhds hax hxb) fun y hy ↦ hg_eq y hy)).continuousWithinAt

private lemma tendsto_reflPieceGreen_snd_T_left_general {T m M t : ℝ} (hT : 0 < T)
    (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det) (ht : t ∈ Icc (-T) T) :
    Tendsto (reflPieceGreen T m M t) (𝓝[<] T)
      (𝓝 (if t = T then reflPieceGreenLowerAt T m M T else reflPieceGreen T m M t T)) := by
  have hfn : ∀ s, reflPieceGreen T m M t s = reflGreen T m t s -
      M * ∑ j ∈ Finset.univ.filter (fun j : PieceIndex T ↦ (j.1 : ℝ) < T), ∑ i : PieceIndex T,
        reflGreen T m j.1 s * (pieceMatrix T M (reflGreen T m))⁻¹ i j *
          ∫ r in pieceInterval T i.1, reflGreen T m t r := fun s ↦ by
    rw [reflPieceGreen_eq_sum_pieceInterval hT.le]
    congr 2
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : PieceIndex T ↦ (j.1 : ℝ) < T)]
    suffices h0 : ∑ j ∈ Finset.univ.filter (fun j : PieceIndex T ↦ ¬(j.1 : ℝ) < T),
        ∑ i : PieceIndex T, reflGreen T m j.1 s *
          (pieceMatrix T M (reflGreen T m))⁻¹ i j *
          ∫ r in pieceInterval T i.1, reflGreen T m t r = 0 by rw [h0, add_zero]
    refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun i _ ↦ ?_
    have hj_not : (j.1 : ℝ) ∉ Ioo (-T) T := fun h ↦ (Finset.mem_filter.mp hj).2 h.2
    rw [pieceMatrix_inv_col_of_not_Ioo_local hdet hj_not i]
    split_ifs with hij
    · subst hij
      rw [setIntegral_measure_zero _ (volume_pieceInterval_eq_zero_of_not_Ioo_local hj_not),
        mul_zero]
    · simp
  have htail : Tendsto (fun s ↦ M *
      ∑ j ∈ Finset.univ.filter (fun j : PieceIndex T ↦ (j.1 : ℝ) < T), ∑ i : PieceIndex T,
        reflGreen T m j.1 s * (pieceMatrix T M (reflGreen T m))⁻¹ i j *
          ∫ r in pieceInterval T i.1, reflGreen T m t r) (𝓝[<] T)
      (𝓝 (M * ∑ j ∈ Finset.univ.filter (fun j : PieceIndex T ↦ (j.1 : ℝ) < T), ∑ i : PieceIndex T,
        reflGreen T m j.1 T * (pieceMatrix T M (reflGreen T m))⁻¹ i j *
          ∫ r in pieceInterval T i.1, reflGreen T m t r)) := by
    refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun j hj ↦ tendsto_finsetSum _ fun _ _ ↦ ?_)
    have hj_lt : (j.1 : ℝ) < T := (Finset.mem_filter.mp hj).2
    have hcont : ContinuousAt (reflGreen T m j.1) T :=
      ((by simp only [reflGreenUpper_def]; fun_prop :
        Continuous (fun s ↦ reflGreenUpper T m j.1 s)).continuousAt.congr
        (Eventually.mono (Ioi_mem_nhds hj_lt) fun s (hs : (j.1 : ℝ) < s) ↦
          (reflGreen_of_le hs.le).symm))
    exact ((hcont.tendsto.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds).mul
      tendsto_const_nhds
  by_cases htT : t = T
  · simp only [htT, ↓reduceIte]
    have hlow_eq : reflPieceGreenLowerAt T m M T = reflGreenLower T m T T -
        M * ∑ j ∈ Finset.univ.filter (fun j : PieceIndex T ↦ (j.1 : ℝ) < T), ∑ i : PieceIndex T,
          reflGreen T m j.1 T * (pieceMatrix T M (reflGreen T m))⁻¹ i j *
            ∫ r in pieceInterval T i.1, reflGreen T m T r := by
      have h1 := hfn T
      rw [htT, reflPieceGreen_eq_sum_pieceInterval hT.le, reflGreen_of_le le_rfl] at h1
      rw [reflPieceGreenLowerAt_def]; linarith
    rw [hlow_eq]
    simpa only [htT] using ((tendsto_reflGreen_snd_left T m T).sub
      (htT ▸ htail)).congr fun s ↦ (htT ▸ hfn s).symm
  · simp only [htT, ↓reduceIte]
    have hlt_T : t < T := ht.2.lt_of_ne htT
    have hhead : Tendsto (reflGreen T m t) (𝓝[<] T) (𝓝 (reflGreen T m t T)) := by
      rw [reflGreen_of_le hlt_T.le]
      exact ((by simp only [reflGreenUpper_def]; fun_prop :
        Continuous (fun s ↦ reflGreenUpper T m t s)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).congr' (Eventually.mono (nhdsWithin_le_nhds (Ioi_mem_nhds hlt_T))
        fun s (hs : t < s) ↦ (reflGreen_of_le hs.le).symm)
    rw [hfn T]
    exact (hhead.sub htail).congr fun s ↦ (hfn s).symm

private lemma reflPieceGreen_period_snd_neg_T_T {T m M : ℝ} (hT : 0 < T)
    (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det)
    (hsin : Real.sin (m * T) ≠ 0) :
    reflPieceGreen T m M (-T) T - reflPieceGreen T m M (-T) (-T) = 1 ∧
      reflPieceGreenLowerAt T m M T - reflPieceGreen T m M T T = 1 := by
  have h1 : reflPieceGreen T m M (-T) (-T) = qBar T m M T := by
    rw [qBar_period_general hT hdet, qBar_eq_reflPieceGreen_diag hT.le]
  have hTT : reflPieceGreen T m M T T = reflPieceGreenUpperAt T m M T := by
    rw [← qBar_eq_reflPieceGreen_diag hT.le, qBar_def]
  refine ⟨?_, by rw [hTT]; exact reflPieceGreenLowerAt_sub_reflPieceGreenUpperAt hsin T⟩
  have h2 : reflPieceGreen T m M (-T) T = reflPieceGreenLowerAt T m M T := by
    have hfn : ∀ u, reflPieceGreen T m M u T = reflGreen T m u T -
        M * ∑ j ∈ Finset.univ.filter (fun j : PieceIndex T ↦ (j.1 : ℝ) ∈ Ioo (-T) T),
          ∑ i : PieceIndex T, reflGreen T m j.1 T * (pieceMatrix T M (reflGreen T m))⁻¹ i j *
            ∫ r in pieceInterval T i.1, reflGreen T m u r := fun u ↦ by
      rw [reflPieceGreen_eq_sum_pieceInterval hT.le]
      congr 2
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : PieceIndex T ↦ (j.1 : ℝ) ∈ Ioo (-T) T)]
      suffices h0 : ∑ j ∈ Finset.univ.filter (fun j : PieceIndex T ↦ (j.1 : ℝ) ∉ Ioo (-T) T),
          ∑ i : PieceIndex T, reflGreen T m j.1 T *
            (pieceMatrix T M (reflGreen T m))⁻¹ i j *
            ∫ r in pieceInterval T i.1, reflGreen T m u r = 0 by rw [h0, add_zero]
      refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun i _ ↦ ?_
      have hj_not := (Finset.mem_filter.mp hj).2
      rw [pieceMatrix_inv_col_of_not_Ioo_local hdet hj_not i]
      split_ifs with hij
      · subst hij
        rw [setIntegral_measure_zero _ (volume_pieceInterval_eq_zero_of_not_Ioo_local hj_not),
          mul_zero]
      · simp
    have hhead : reflGreen T m (-T) T = reflGreenLower T m T T := by
      rw [reflGreen_of_le (by linarith : -T ≤ T), reflGreenUpper_def, reflGreenLower_def,
        show -T + T = 0 by ring, show T + T = 2 * T by ring, abs_zero, sub_zero,
        abs_of_nonneg (by linarith), show T - 2 * T = -T by ring, show T - T + -T = -T by ring,
        show 2 * T - T = T by ring, mul_neg, Real.cos_neg, Real.sin_neg, sub_neg_eq_add]
    have hint_eq : ∀ i : PieceIndex T,
        ∫ r in pieceInterval T i.1, reflGreen T m (-T) r =
          ∫ r in pieceInterval T i.1, reflGreen T m T r := fun i ↦ by
      refine setIntegral_congr_ae (measurableSet_pieceInterval T i.1) ?_
      filter_upwards [show ∀ᵐ r : ℝ, r ≠ -T by simp [ae_iff, measure_singleton],
        show ∀ᵐ r : ℝ, r ≠ T by simp [ae_iff, measure_singleton]] with r hr1 hr2 hr
      have hm := pieceInterval_subset_Icc T i.1 hr
      exact (reflGreen_period_fst ⟨hm.1.lt_of_ne' hr1, hm.2.lt_of_ne hr2⟩).symm
    have hlow_T := hfn T
    rw [reflPieceGreen_eq_sum_pieceInterval hT.le, reflGreen_of_le le_rfl] at hlow_T
    rw [hfn (-T), hhead, reflPieceGreenLowerAt_def]
    have hsum_eq : (∑ j ∈ Finset.univ.filter (fun j : PieceIndex T ↦ (j.1 : ℝ) ∈ Ioo (-T) T),
          ∑ i : PieceIndex T, reflGreen T m j.1 T * (pieceMatrix T M (reflGreen T m))⁻¹ i j *
            ∫ r in pieceInterval T i.1, reflGreen T m (-T) r) =
        ∑ j ∈ Finset.univ.filter (fun j : PieceIndex T ↦ (j.1 : ℝ) ∈ Ioo (-T) T),
          ∑ i : PieceIndex T, reflGreen T m j.1 T * (pieceMatrix T M (reflGreen T m))⁻¹ i j *
            ∫ r in pieceInterval T i.1, reflGreen T m T r :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hint_eq i]
    rw [hsum_eq]; linarith
  rw [h1, h2, qBar_def]
  exact reflPieceGreenLowerAt_sub_reflPieceGreenUpperAt hsin T

private lemma seg_step_right_neg_param {T m M t a b : ℝ} (hT : 0 < T) (hm0 : m < 0)
    (hnn_all : ∀ u ∈ Icc (-T) T, ∀ v ∈ Icc (-T) T, 0 ≤ reflPieceGreen T m M u v)
    (ht : t ∈ Icc (-T) T) (hab : a < b) (ha : -T ≤ a) (hb : b ≤ T)
    (hIoo : ∀ x ∈ Ioo a b, x ∉ reflBreakSet T ∧ x ≠ t)
    {L : ℝ} (hleft : Tendsto (reflPieceGreen T m M t) (𝓝[<] b) (𝓝 L)) :
    L ≤ reflPieceGreen T m M t a ∧
      ((∀ u ∈ Icc (-T) T, ∀ v ∈ Icc (-T) T, 0 < reflPieceGreen T m M u v) →
        L < reflPieceGreen T m M t a) := by
  let g : ℝ → ℝ := fun x ↦ if x = b then L else reflPieceGreen T m M t x
  have hg_cont : ContinuousOn g (Icc a b) :=
    continuousOn_snd_piece_modified hT hab ha hb hIoo hleft
  have hx_deriv : ∀ x ∈ Ioo a b, x ≠ -t →
      HasDerivAt g (m * reflPieceGreen T m M t (-x)) x := fun x hx hnt ↦ by
    have hx_sub := hIoo x hx
    have hxD : x ∉ reflBreakSetAt T t := by
      rw [mem_reflBreakSetAt]; rintro (h | h | h)
      · exact hx_sub.1 h
      · exact hx_sub.2 h
      · exact hnt h
    exact (hasDerivAt_reflPieceGreen_snd (M := M) hT.le hxD).congr_of_eventuallyEq
      (Eventually.mono (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ ite_eq_right hy.2.ne)
  have hanti : AntitoneOn g (Icc a b) := by
    by_cases hnt_in : -t ∈ Ioo a b
    · have h1 : AntitoneOn g (Icc a (-t)) :=
        antitoneOn_of_deriv_nonpos (convex_Icc a (-t))
          (hg_cont.mono (Icc_subset_Icc_right hnt_in.2.le))
          (fun x hx ↦
            have hx' : x ∈ Ioo a (-t) := interior_Icc (α := ℝ) (a := a) (b := -t) ▸ hx
            (hx_deriv x ⟨hx'.1, hx'.2.trans hnt_in.2⟩ hx'.2.ne).differentiableAt
              |>.differentiableWithinAt)
          fun x hx ↦ by
            have hx' : x ∈ Ioo a (-t) := interior_Icc (α := ℝ) (a := a) (b := -t) ▸ hx
            rw [(hx_deriv x ⟨hx'.1, hx'.2.trans hnt_in.2⟩ hx'.2.ne).deriv]
            exact mul_nonpos_of_nonpos_of_nonneg hm0.le
              (hnn_all t ht (-x) (neg_mem_Icc_local ⟨ha.trans hx'.1.le,
                (hx'.2.trans hnt_in.2).le.trans hb⟩))
      have h2 : AntitoneOn g (Icc (-t) b) :=
        antitoneOn_of_deriv_nonpos (convex_Icc (-t) b)
          (hg_cont.mono (Icc_subset_Icc_left hnt_in.1.le))
          (fun x hx ↦
            have hx' : x ∈ Ioo (-t) b := interior_Icc (α := ℝ) (a := -t) (b := b) ▸ hx
            (hx_deriv x ⟨hnt_in.1.trans hx'.1, hx'.2⟩ hx'.1.ne').differentiableAt
              |>.differentiableWithinAt)
          fun x hx ↦ by
            have hx' : x ∈ Ioo (-t) b := interior_Icc (α := ℝ) (a := -t) (b := b) ▸ hx
            rw [(hx_deriv x ⟨hnt_in.1.trans hx'.1, hx'.2⟩ hx'.1.ne').deriv]
            exact mul_nonpos_of_nonpos_of_nonneg hm0.le
              (hnn_all t ht (-x) (neg_mem_Icc_local ⟨ha.trans (hnt_in.1.trans hx'.1).le,
                hx'.2.le.trans hb⟩))
      intro x hx y hy hxy
      rcases le_or_gt x (-t) with hxt | htx
      · rcases le_or_gt y (-t) with hyt | hty
        · exact h1 ⟨hx.1, hxt⟩ ⟨hy.1, hyt⟩ hxy
        · exact (h2 ⟨le_rfl, hnt_in.2.le⟩ ⟨hty.le, hy.2⟩ hty.le).trans
            (h1 ⟨hx.1, hxt⟩ ⟨hnt_in.1.le, le_rfl⟩ hxt)
      · exact h2 ⟨htx.le, hx.2⟩ ⟨htx.le.trans hxy, hy.2⟩ hxy
    · exact antitoneOn_of_deriv_nonpos (convex_Icc a b) hg_cont
        (fun x hx ↦
          have hx' : x ∈ Ioo a b := interior_Icc (α := ℝ) (a := a) (b := b) ▸ hx
          (hx_deriv x hx' fun h ↦ hnt_in (h ▸ hx')).differentiableAt.differentiableWithinAt)
        fun x hx ↦ by
          have hx' : x ∈ Ioo a b := interior_Icc (α := ℝ) (a := a) (b := b) ▸ hx
          rw [(hx_deriv x hx' fun h ↦ hnt_in (h ▸ hx')).deriv]
          exact mul_nonpos_of_nonpos_of_nonneg hm0.le
            (hnn_all t ht (-x) (neg_mem_Icc_local ⟨ha.trans hx'.1.le, hx'.2.le.trans hb⟩))
  have hle := hanti (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
  simp only [g, ↓reduceIte, ite_eq_right hab.ne] at hle
  refine ⟨hle, fun hpos ↦ ?_⟩
  let c := if -t ∈ Ioo a b then (a + (-t)) / 2 else (a + b) / 2
  have hc_gt : a < c ∧ c < b ∧ ∀ x ∈ Ioo a c, x ≠ -t := by
    by_cases hnt : -t ∈ Ioo a b
    · simp only [c, hnt, ↓reduceIte]
      exact ⟨by linarith [hnt.1], by linarith [hnt.1, hnt.2],
        fun x hx h ↦ by linarith [hx.2, hnt.1]⟩
    · simp only [c, hnt, ↓reduceIte]
      exact ⟨by linarith, by linarith, fun x hx h ↦ hnt (h ▸ ⟨hx.1, by linarith [hx.2]⟩)⟩
  have hstrict : StrictAntiOn g (Icc a c) :=
    strictAntiOn_of_deriv_neg (convex_Icc a c)
      (hg_cont.mono (Icc_subset_Icc_right hc_gt.2.1.le)) fun x hx ↦ by
        have hx' : x ∈ Ioo a c := interior_Icc (α := ℝ) (a := a) (b := c) ▸ hx
        rw [(hx_deriv x ⟨hx'.1, hx'.2.trans hc_gt.2.1⟩ (hc_gt.2.2 x hx')).deriv]
        exact mul_neg_of_neg_of_pos hm0
          (hpos t ht (-x) (neg_mem_Icc_local ⟨ha.trans hx'.1.le,
            (hx'.2.trans hc_gt.2.1).le.trans hb⟩))
  have hlt := hstrict (left_mem_Icc.mpr hc_gt.1.le) (right_mem_Icc.mpr hc_gt.1.le) hc_gt.1
  have hle2 := hanti ⟨hc_gt.1.le, hc_gt.2.1.le⟩ (right_mem_Icc.mpr hab.le) hc_gt.2.1.le
  simp only [g, ↓reduceIte, ite_eq_right hab.ne] at hlt hle2
  exact hle2.trans_lt hlt

private lemma seg_step_left_pos_param {T m M t a b : ℝ} (hT : 0 < T) (hm0 : 0 < m)
    (hnn_all : ∀ u ∈ Icc (-T) T, ∀ v ∈ Icc (-T) T, 0 ≤ reflPieceGreen T m M u v)
    (ht : t ∈ Icc (-T) T) (hab : a < b) (ha : -T ≤ a) (hb : b ≤ T)
    (hIoo : ∀ x ∈ Ioo a b, x ∉ reflBreakSet T ∧ x ≠ t)
    {L : ℝ} (hleft : Tendsto (reflPieceGreen T m M t) (𝓝[<] b) (𝓝 L)) :
    reflPieceGreen T m M t a ≤ L ∧
      ((∀ u ∈ Icc (-T) T, ∀ v ∈ Icc (-T) T, 0 < reflPieceGreen T m M u v) →
        reflPieceGreen T m M t a < L) := by
  let g : ℝ → ℝ := fun x ↦ if x = b then L else reflPieceGreen T m M t x
  have hg_cont : ContinuousOn g (Icc a b) :=
    continuousOn_snd_piece_modified hT hab ha hb hIoo hleft
  have hx_deriv : ∀ x ∈ Ioo a b, x ≠ -t →
      HasDerivAt g (m * reflPieceGreen T m M t (-x)) x := fun x hx hnt ↦ by
    have hx_sub := hIoo x hx
    have hxD : x ∉ reflBreakSetAt T t := by
      rw [mem_reflBreakSetAt]; rintro (h | h | h)
      · exact hx_sub.1 h
      · exact hx_sub.2 h
      · exact hnt h
    exact (hasDerivAt_reflPieceGreen_snd (M := M) hT.le hxD).congr_of_eventuallyEq
      (Eventually.mono (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ ite_eq_right hy.2.ne)
  have hmono : MonotoneOn g (Icc a b) := by
    by_cases hnt_in : -t ∈ Ioo a b
    · have h1 : MonotoneOn g (Icc a (-t)) :=
        monotoneOn_of_deriv_nonneg (convex_Icc a (-t))
          (hg_cont.mono (Icc_subset_Icc_right hnt_in.2.le))
          (fun x hx ↦
            have hx' : x ∈ Ioo a (-t) := interior_Icc (α := ℝ) (a := a) (b := -t) ▸ hx
            (hx_deriv x ⟨hx'.1, hx'.2.trans hnt_in.2⟩ hx'.2.ne).differentiableAt
              |>.differentiableWithinAt)
          fun x hx ↦ by
            have hx' : x ∈ Ioo a (-t) := interior_Icc (α := ℝ) (a := a) (b := -t) ▸ hx
            rw [(hx_deriv x ⟨hx'.1, hx'.2.trans hnt_in.2⟩ hx'.2.ne).deriv]
            exact mul_nonneg hm0.le
              (hnn_all t ht (-x) (neg_mem_Icc_local ⟨ha.trans hx'.1.le,
                (hx'.2.trans hnt_in.2).le.trans hb⟩))
      have h2 : MonotoneOn g (Icc (-t) b) :=
        monotoneOn_of_deriv_nonneg (convex_Icc (-t) b)
          (hg_cont.mono (Icc_subset_Icc_left hnt_in.1.le))
          (fun x hx ↦
            have hx' : x ∈ Ioo (-t) b := interior_Icc (α := ℝ) (a := -t) (b := b) ▸ hx
            (hx_deriv x ⟨hnt_in.1.trans hx'.1, hx'.2⟩ hx'.1.ne').differentiableAt
              |>.differentiableWithinAt)
          fun x hx ↦ by
            have hx' : x ∈ Ioo (-t) b := interior_Icc (α := ℝ) (a := -t) (b := b) ▸ hx
            rw [(hx_deriv x ⟨hnt_in.1.trans hx'.1, hx'.2⟩ hx'.1.ne').deriv]
            exact mul_nonneg hm0.le
              (hnn_all t ht (-x) (neg_mem_Icc_local ⟨ha.trans (hnt_in.1.trans hx'.1).le,
                hx'.2.le.trans hb⟩))
      intro x hx y hy hxy
      rcases le_or_gt x (-t) with hxt | htx
      · rcases le_or_gt y (-t) with hyt | hty
        · exact h1 ⟨hx.1, hxt⟩ ⟨hy.1, hyt⟩ hxy
        · exact (h1 ⟨hx.1, hxt⟩ ⟨hnt_in.1.le, le_rfl⟩ hxt).trans
            (h2 ⟨le_rfl, hnt_in.2.le⟩ ⟨hty.le, hy.2⟩ hty.le)
      · exact h2 ⟨htx.le, hx.2⟩ ⟨htx.le.trans hxy, hy.2⟩ hxy
    · exact monotoneOn_of_deriv_nonneg (convex_Icc a b) hg_cont
        (fun x hx ↦
          have hx' : x ∈ Ioo a b := interior_Icc (α := ℝ) (a := a) (b := b) ▸ hx
          (hx_deriv x hx' fun h ↦ hnt_in (h ▸ hx')).differentiableAt.differentiableWithinAt)
        fun x hx ↦ by
          have hx' : x ∈ Ioo a b := interior_Icc (α := ℝ) (a := a) (b := b) ▸ hx
          rw [(hx_deriv x hx' fun h ↦ hnt_in (h ▸ hx')).deriv]
          exact mul_nonneg hm0.le
            (hnn_all t ht (-x) (neg_mem_Icc_local ⟨ha.trans hx'.1.le, hx'.2.le.trans hb⟩))
  have hle := hmono (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
  simp only [g, ↓reduceIte, ite_eq_right hab.ne] at hle
  refine ⟨hle, fun hpos ↦ ?_⟩
  let c := if -t ∈ Ioo a b then (a + (-t)) / 2 else (a + b) / 2
  have hc_gt : a < c ∧ c < b ∧ ∀ x ∈ Ioo a c, x ≠ -t := by
    by_cases hnt : -t ∈ Ioo a b
    · simp only [c, hnt, ↓reduceIte]
      exact ⟨by linarith [hnt.1], by linarith [hnt.1, hnt.2],
        fun x hx h ↦ by linarith [hx.2, hnt.1]⟩
    · simp only [c, hnt, ↓reduceIte]
      exact ⟨by linarith, by linarith, fun x hx h ↦ hnt (h ▸ ⟨hx.1, by linarith [hx.2]⟩)⟩
  have hstrict : StrictMonoOn g (Icc a c) :=
    strictMonoOn_of_deriv_pos (convex_Icc a c)
      (hg_cont.mono (Icc_subset_Icc_right hc_gt.2.1.le)) fun x hx ↦ by
        have hx' : x ∈ Ioo a c := interior_Icc (α := ℝ) (a := a) (b := c) ▸ hx
        rw [(hx_deriv x ⟨hx'.1, hx'.2.trans hc_gt.2.1⟩ (hc_gt.2.2 x hx')).deriv]
        exact mul_pos hm0
          (hpos t ht (-x) (neg_mem_Icc_local ⟨ha.trans hx'.1.le,
            (hx'.2.trans hc_gt.2.1).le.trans hb⟩))
  have hlt := hstrict (left_mem_Icc.mpr hc_gt.1.le) (right_mem_Icc.mpr hc_gt.1.le) hc_gt.1
  have hle2 := hmono ⟨hc_gt.1.le, hc_gt.2.1.le⟩ (right_mem_Icc.mpr hab.le) hc_gt.2.1.le
  simp only [g, ↓reduceIte, ite_eq_right hab.ne] at hlt hle2
  exact hlt.trans_le hle2

private lemma neg_param_interval_step {T m M t s : ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det)
    (hm0 : m < 0)
    (hnn_all : ∀ u ∈ Icc (-T) T, ∀ v ∈ Icc (-T) T, 0 ≤ reflPieceGreen T m M u v)
    (ht : t ∈ Icc (-T) T) (hs : s ∈ Ico (-T) T) (hsD : s ∉ reflBreakSet T) :
    (∃ n : PieceIndex T, reflPieceGreenSndBreakLeft T m M t n ≤ reflPieceGreen T m M t s ∧
        ((∀ u ∈ Icc (-T) T, ∀ v ∈ Icc (-T) T, 0 < reflPieceGreen T m M u v) →
          reflPieceGreenSndBreakLeft T m M t n < reflPieceGreen T m M t s)) ∨
      (0 < s ∧
        (if t = T then reflPieceGreenLowerAt T m M T else reflPieceGreen T m M t T) ≤
          reflPieceGreen T m M t s ∧
        ((∀ u ∈ Icc (-T) T, ∀ v ∈ Icc (-T) T, 0 < reflPieceGreen T m M u v) →
          (if t = T then reflPieceGreenLowerAt T m M T else reflPieceGreen T m M t T) <
            reflPieceGreen T m M t s)) := by
  have ⟨_, hsin⟩ := (nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp hm
  let brks : Finset ℝ := insert T (Finset.image (fun n : PieceIndex T ↦ (n.1 : ℝ)) Finset.univ)
  have h0_brk : (0 : ℝ) ∈ brks := Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨zeroPieceIndex hT.le, Finset.mem_univ _, by simp⟩)
  have hsingle : ∀ u : ℝ, ∀ hu : u ∈ Ico (-T) T, u ∉ reflBreakSet T →
      let pts : Finset ℝ := insert t brks
      have hp_ne : (pts.filter (u < ·)).Nonempty :=
        ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hu.2⟩⟩
      let b := (pts.filter (u < ·)).min' hp_ne
      ((u < 0 → b ≤ 0) ∧
        ((b ∈ brks ∧
          ((∃ n : PieceIndex T, (n.1 : ℝ) = b ∧
              reflPieceGreenSndBreakLeft T m M t n ≤ reflPieceGreen T m M t u ∧
              ((∀ x ∈ Icc (-T) T, ∀ y ∈ Icc (-T) T, 0 < reflPieceGreen T m M x y) →
                reflPieceGreenSndBreakLeft T m M t n < reflPieceGreen T m M t u)) ∨
            (0 < u ∧ b = T ∧
              (if t = T then reflPieceGreenLowerAt T m M T else reflPieceGreen T m M t T) ≤
                reflPieceGreen T m M t u ∧
              ((∀ x ∈ Icc (-T) T, ∀ y ∈ Icc (-T) T, 0 < reflPieceGreen T m M x y) →
                (if t = T then reflPieceGreenLowerAt T m M T else reflPieceGreen T m M t T) <
                  reflPieceGreen T m M t u)))) ∨
        (b = t ∧ b ∉ brks ∧ u < t ∧ t < T ∧
          reflPieceGreen T m M t t < reflPieceGreen T m M t u))) := by
    intro u hu huD pts hp_ne b
    have hb_mem := Finset.mem_filter.mp (Finset.min'_mem (pts.filter (u < ·)) hp_ne)
    have hub : u < b := hb_mem.2
    have hb_le : b ≤ T := Finset.min'_le (pts.filter (u < ·)) T
      (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hu.2⟩)
    have hb_le0 : u < 0 → b ≤ 0 := fun hu0 ↦ Finset.min'_le (pts.filter (u < ·)) 0
      (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem h0_brk, hu0⟩)
    refine ⟨hb_le0, ?_⟩
    have hIoo : ∀ x ∈ Ioo u b, x ∉ reflBreakSet T ∧ x ≠ t := fun x hx ↦
      ⟨fun ⟨n, hn⟩ ↦ (Finset.min'_le (pts.filter (u < ·)) n.1
        (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨n, Finset.mem_univ n, rfl⟩)), hn ▸ hx.1⟩)).not_gt (hn ▸ hx.2),
       fun hxt ↦ (Finset.min'_le (pts.filter (u < ·)) t
        (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hxt ▸ hx.1⟩)).not_gt (hxt ▸ hx.2)⟩
    by_cases hb_brk : b ∈ brks
    · left; refine ⟨hb_brk, ?_⟩
      rcases Finset.mem_insert.mp hb_brk with hbT | hb_img
      · right
        have hu0 : 0 < u := by
          rcases lt_trichotomy u 0 with hlt | rfl | hgt
          · linarith [hb_le0 hlt, hbT, hT]
          · exact absurd ⟨zeroPieceIndex hT.le, by simp⟩ huD
          · exact hgt
        have hstep := seg_step_right_neg_param hT hm0 hnn_all ht (hbT ▸ hub) hu.1 le_rfl
          (hbT ▸ hIoo) (tendsto_reflPieceGreen_snd_T_left_general hT hdet ht)
        exact ⟨hu0, hbT, hstep.1, hstep.2⟩
      · left
        rcases Finset.mem_image.mp hb_img with ⟨n, _, hn⟩
        have hstep := seg_step_right_neg_param hT hm0 hnn_all ht (hn ▸ hub) hu.1
          (hn ▸ hb_le) (hn ▸ hIoo) (tendsto_reflPieceGreen_snd_break_left hT.le m M t n)
        exact ⟨n, hn, hstep.1, hstep.2⟩
    · right
      have hbt : b = t := (Finset.mem_insert.mp hb_mem.1).resolve_right hb_brk
      have htD : t ∉ reflBreakSet T := fun ⟨n, hn⟩ ↦ hb_brk (by
        rw [hbt, hn]
        exact Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨n, Finset.mem_univ n, rfl⟩))
      have ht_lt : t < T := (hbt ▸ hb_le).lt_of_ne fun h ↦ hb_brk (hbt ▸ h ▸
        Finset.mem_insert_self _ _)
      have hstep := seg_step_right_neg_param hT hm0 hnn_all ht (hbt ▸ hub) hu.1 ht.2
        (hbt ▸ hIoo) (tendsto_reflPieceGreen_snd_left hT.le htD)
      have hjump := reflPieceGreenLowerAt_sub_reflPieceGreenUpperAt (M := M) hsin t
      rw [← qBar_def, qBar_eq_reflPieceGreen_diag hT.le] at hjump
      exact ⟨hbt, hb_brk, hbt ▸ hub, ht_lt, by linarith [hstep.1]⟩
  obtain ⟨hs_le0, hs_case⟩ := hsingle s hs hsD
  rcases hs_case with ⟨_, hcase⟩ | ⟨hbt, hb_nbrk, _, ht_lt, hlt_ut⟩
  · rcases hcase with ⟨n, _, hle, hlt⟩ | ⟨hs0, _, hle, hlt⟩
    · exact Or.inl ⟨n, hle, hlt⟩
    · exact Or.inr ⟨hs0, hle, hlt⟩
  · have htD : t ∉ reflBreakSet T := fun ⟨n, hn⟩ ↦ hb_nbrk (by
      rw [hbt, hn]
      exact Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨n, Finset.mem_univ n, rfl⟩))
    obtain ⟨_, ht_case⟩ := hsingle t ⟨ht.1, ht_lt⟩ htD
    rcases ht_case with ⟨_, hcase⟩ | ⟨_, _, hlt_self, _, _⟩
    · rcases hcase with ⟨n, _, hle, _⟩ | ⟨ht0, _, hle, _⟩
      · exact Or.inl ⟨n, hle.trans hlt_ut.le, fun _ ↦ hle.trans_lt hlt_ut⟩
      · have hs0 : 0 < s := by
          rcases lt_trichotomy s 0 with hlt | rfl | hgt
          · linarith [hs_le0 hlt, hbt, ht0]
          · exact absurd ⟨zeroPieceIndex hT.le, by simp⟩ hsD
          · exact hgt
        exact Or.inr ⟨hs0, hle.trans hlt_ut.le, fun _ ↦ hle.trans_lt hlt_ut⟩
    · exact absurd hlt_self (lt_irrefl _)

/-- Candidate minimum restriction in the `m < 0` case:
when `m < 0` and `\overline{H}_{m, M} ≥ 0` off `D_t`, for every `(t, s) ∈ [-T, T]^2` there exists
`n : PieceIndex T` such that `\overline{H}_{m, M}(t, s)` is bounded below by one of the integer
lateral values `\overline{H}_{m, M}(t, n^+)` or `\overline{H}_{m, M}(t, n^-)`. Moreover, when
`0 < \overline{H}_{m, M}` everywhere on `[-T, T]^2`, the inequality is strict for every `s ∉ D`. -/
theorem reflPieceGreen_min_restriction_neg_param {T m M : ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det)
    (hm0 : m < 0)
    (hnn : ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, s ∉ reflBreakSetAt T t →
      0 ≤ reflPieceGreen T m M t s) :
    (∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, ∃ n : PieceIndex T,
      min (reflPieceGreen T m M t n.1) (reflPieceGreenSndBreakLeft T m M t n) ≤
        reflPieceGreen T m M t s) ∧
    ((∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, 0 < reflPieceGreen T m M t s) →
      ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, s ∉ reflBreakSet T →
        ∃ n : PieceIndex T,
          min (reflPieceGreen T m M t n.1) (reflPieceGreenSndBreakLeft T m M t n) <
            reflPieceGreen T m M t s) := by
  have ⟨_, hsin⟩ := (nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp hm
  have hnn_all := reflPieceGreen_ge_of_off_breakSet_general hT hdet hnn
  have hT_jump := reflPieceGreen_period_snd_neg_T_T (M := M) hT hdet hsin
  have wrap_T : ∀ t ∈ Icc (-T) T,
      (∃ n : PieceIndex T,
        min (reflPieceGreen T m M t n.1) (reflPieceGreenSndBreakLeft T m M t n) ≤
          reflPieceGreen T m M t T ∧
        (T ∉ reflBreakSet T →
          (∀ u ∈ Icc (-T) T, ∀ v ∈ Icc (-T) T, 0 < reflPieceGreen T m M u v) →
            min (reflPieceGreen T m M t n.1) (reflPieceGreenSndBreakLeft T m M t n) <
              reflPieceGreen T m M t T)) ∧
      (∃ n : PieceIndex T,
        min (reflPieceGreen T m M t n.1) (reflPieceGreenSndBreakLeft T m M t n) ≤
          (if t = T then reflPieceGreenLowerAt T m M T else reflPieceGreen T m M t T) ∧
        (T ∉ reflBreakSet T →
          (∀ u ∈ Icc (-T) T, ∀ v ∈ Icc (-T) T, 0 < reflPieceGreen T m M u v) →
            min (reflPieceGreen T m M t n.1) (reflPieceGreenSndBreakLeft T m M t n) <
              (if t = T then reflPieceGreenLowerAt T m M T else reflPieceGreen T m M t T))) := by
    intro t ht
    by_cases hTD : T ∈ reflBreakSet T
    · obtain ⟨n, hn⟩ := hTD
      have hnT_D : -T ∈ reflBreakSet T := ⟨pieceIndexNeg T n, by simp [← hn]⟩
      obtain ⟨n', hn'⟩ := hnT_D
      have hTD' : T ∈ reflBreakSet T := ⟨n, hn⟩
      refine ⟨⟨n, by rw [← hn]; exact min_le_left _ _, fun h _ ↦ absurd hTD' h⟩, ?_⟩
      by_cases htT : t = T
      · refine ⟨n, ?_, fun h _ ↦ absurd hTD' h⟩
        simp only [htT, ↓reduceIte]
        rw [← hn]; exact (min_le_left _ _).trans (by linarith [hT_jump.2])
      · rcases eq_or_lt_of_le ht.1 with htnT | ht_gt
        · refine ⟨n', ?_, fun h _ ↦ absurd hTD' h⟩
          simp only [htT, ↓reduceIte]
          rw [← htnT, ← hn']; exact (min_le_left _ _).trans (by linarith [hT_jump.1])
        · refine ⟨n, ?_, fun h _ ↦ absurd hTD' h⟩
          simp only [htT, ↓reduceIte, ← hn]
          exact min_le_left _ _
    · have hnT_notD : -T ∉ reflBreakSet T := fun ⟨k, hk⟩ ↦ hTD ⟨pieceIndexNeg T k, by
        simp only [pieceIndexNeg_apply_val, Int.cast_neg]; linarith⟩
      rcases neg_param_interval_step hT hm hdet hm0 hnn_all ht ⟨le_rfl, by linarith⟩ hnT_notD with
        ⟨n, hle, hlt⟩ | ⟨hnT_pos, _, _⟩
      · have hle_base := (min_le_right (reflPieceGreen T m M t n.1) _).trans hle
        refine ⟨⟨n, ?_, fun _ hpos ↦ ?_⟩, ⟨n, ?_, fun _ hpos ↦ ?_⟩⟩
        · rcases eq_or_lt_of_le ht.1 with htnT | ht_gt
          · rw [← htnT] at hle_base ⊢; linarith [hT_jump.1]
          · rwa [reflPieceGreen_period_snd_Ioc hT hdet ⟨ht_gt, ht.2⟩]
        · have hlt' := (min_le_right (reflPieceGreen T m M t n.1) _).trans_lt (hlt hpos)
          rcases eq_or_lt_of_le ht.1 with htnT | ht_gt
          · rw [← htnT] at hlt' ⊢; linarith [hT_jump.1]
          · rwa [reflPieceGreen_period_snd_Ioc hT hdet ⟨ht_gt, ht.2⟩]
        · by_cases htT : t = T
          · simp only [htT, ↓reduceIte]; rw [htT] at hle_base
            linarith [hT_jump.2,
              reflPieceGreen_period_snd_Ioc (M := M) hT hdet ⟨by linarith, le_rfl⟩]
          · simp only [htT, ↓reduceIte]
            rcases eq_or_lt_of_le ht.1 with htnT | ht_gt
            · rw [← htnT] at hle_base ⊢; linarith [hT_jump.1]
            · rwa [reflPieceGreen_period_snd_Ioc hT hdet ⟨ht_gt, ht.2⟩]
        · have hlt' := (min_le_right (reflPieceGreen T m M t n.1) _).trans_lt (hlt hpos)
          by_cases htT : t = T
          · simp only [htT, ↓reduceIte]; rw [htT] at hlt'
            linarith [hT_jump.2,
              reflPieceGreen_period_snd_Ioc (M := M) hT hdet ⟨by linarith, le_rfl⟩]
          · simp only [htT, ↓reduceIte]
            rcases eq_or_lt_of_le ht.1 with htnT | ht_gt
            · rw [← htnT] at hlt' ⊢; linarith [hT_jump.1]
            · rwa [reflPieceGreen_period_snd_Ioc hT hdet ⟨ht_gt, ht.2⟩]
      · linarith
  refine ⟨fun t ht s hs ↦ ?_, fun hpos t ht s hs hsD ↦ ?_⟩
  · by_cases hsD : s ∈ reflBreakSet T
    · rcases hsD with ⟨n, rfl⟩; exact ⟨n, min_le_left _ _⟩
    · rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
      · obtain ⟨⟨n, hle, _⟩, _⟩ := wrap_T t ht
        exact ⟨n, hle⟩
      · rcases neg_param_interval_step hT hm hdet hm0 hnn_all ht ⟨hs.1, hs_lt⟩ hsD with
          ⟨n, hle, _⟩ | ⟨_, hle, _⟩
        · exact ⟨n, (min_le_right _ _).trans hle⟩
        · obtain ⟨_, ⟨n, hn, _⟩⟩ := wrap_T t ht
          exact ⟨n, hn.trans hle⟩
  · rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
    · obtain ⟨⟨n, _, hltT⟩, _⟩ := wrap_T t ht
      exact ⟨n, hltT hsD hpos⟩
    · rcases neg_param_interval_step hT hm hdet hm0 hnn_all ht ⟨hs.1, hs_lt⟩ hsD with
        ⟨n, _, hlt⟩ | ⟨_, _, hlt⟩
      · exact ⟨n, (min_le_right _ _).trans_lt (hlt hpos)⟩
      · obtain ⟨_, ⟨n, hn, _⟩⟩ := wrap_T t ht
        exact ⟨n, hn.trans_lt (hlt hpos)⟩

private lemma pos_param_interval_step {T m M t s : ℝ} (hT : 0 < T)
    (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det) (hm0 : 0 < m)
    (hnn_all : ∀ u ∈ Icc (-T) T, ∀ v ∈ Icc (-T) T, 0 ≤ reflPieceGreen T m M u v)
    (ht : t ∈ Icc (-T) T) (hs : s ∈ Ioc (-T) T) (hsD : s ∉ reflBreakSet T) (hst : s ≠ t) :
    (∃ n : PieceIndex T, reflPieceGreen T m M t n.1 ≤ reflPieceGreen T m M t s ∧
        ((∀ u ∈ Icc (-T) T, ∀ v ∈ Icc (-T) T, 0 < reflPieceGreen T m M u v) →
          reflPieceGreen T m M t n.1 < reflPieceGreen T m M t s)) ∨
      (qBar T m M t ≤ reflPieceGreen T m M t s ∧
        ((∀ u ∈ Icc (-T) T, ∀ v ∈ Icc (-T) T, 0 < reflPieceGreen T m M u v) →
          qBar T m M t < reflPieceGreen T m M t s)) ∨
      (s < 0 ∧ reflPieceGreen T m M t (-T) ≤ reflPieceGreen T m M t s ∧
        ((∀ u ∈ Icc (-T) T, ∀ v ∈ Icc (-T) T, 0 < reflPieceGreen T m M u v) →
          reflPieceGreen T m M t (-T) < reflPieceGreen T m M t s)) := by
  let brks : Finset ℝ := insert (-T) (Finset.image (fun n : PieceIndex T ↦ (n.1 : ℝ)) Finset.univ)
  have h0_brk : (0 : ℝ) ∈ brks := Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨zeroPieceIndex hT.le, Finset.mem_univ _, by simp⟩)
  let pts : Finset ℝ := insert t brks
  have hlo_ne : (pts.filter (· < s)).Nonempty :=
    ⟨-T, Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hs.1⟩⟩
  let a := (pts.filter (· < s)).max' hlo_ne
  have ha_mem := Finset.mem_filter.mp (Finset.max'_mem (pts.filter (· < s)) hlo_ne)
  have has : a < s := ha_mem.2
  have ha_ge : -T ≤ a := Finset.le_max' (pts.filter (· < s)) (-T)
    (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hs.1⟩)
  have ha_ge0 : 0 < s → 0 ≤ a := fun hs0 ↦ Finset.le_max' (pts.filter (· < s)) 0
    (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem h0_brk, hs0⟩)
  have hIoo : ∀ x ∈ Ioo a s, x ∉ reflBreakSet T ∧ x ≠ t := fun x hx ↦
    ⟨fun ⟨n, hn⟩ ↦ (Finset.le_max' (pts.filter (· < s)) n.1
      (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨n, Finset.mem_univ n, rfl⟩)), hn ▸ hx.2⟩)).not_gt (hn ▸ hx.1),
     fun hxt ↦ (Finset.le_max' (pts.filter (· < s)) t
      (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hxt ▸ hx.2⟩)).not_gt (hxt ▸ hx.1)⟩
  have hleft_s : Tendsto (reflPieceGreen T m M t) (𝓝[<] s) (𝓝 (reflPieceGreen T m M t s)) := by
    rcases eq_or_lt_of_le hs.2 with hex | hs_lt
    · subst hex
      simpa only [ite_eq_right hst.symm] using
        tendsto_reflPieceGreen_snd_T_left_general (m := m) (M := M) hT hdet ht
    · have hs_oo : s ∈ Ioo (-T) T := ⟨hs.1, hs_lt⟩
      have hopen : IsOpen (Ioo (-T) T \ ({t} ∪ reflBreakSet T)) :=
        isOpen_Ioo.sdiff ((Set.finite_singleton t).union
          ((Set.finite_range (fun k : PieceIndex T ↦ (k.1 : ℝ))).subset fun _ h ↦
            let ⟨k, hk⟩ := mem_reflBreakSet.mp h; ⟨k, hk.symm⟩)).isClosed
      have hnhds : Icc (-T) T \ ({t} ∪ reflBreakSet T) ∈ 𝓝 s :=
        Filter.mem_of_superset (hopen.mem_nhds
          ⟨hs_oo, fun h ↦ h.elim (fun ht' ↦ hst (mem_singleton_iff.mp ht')) hsD⟩)
          fun y hy ↦ ⟨Ioo_subset_Icc_self hy.1, hy.2⟩
      exact ((continuousOn_reflPieceGreen_snd_off_pt_break hT.le m M t).continuousAt
        hnhds).tendsto.mono_left nhdsWithin_le_nhds
  have hstep := seg_step_left_pos_param hT hm0 hnn_all ht has ha_ge hs.2 hIoo hleft_s
  dsimp only [a] at hstep
  rcases Finset.mem_insert.mp ha_mem.1 with hat | ha_brk
  · right; left
    rw [hat, ← qBar_eq_reflPieceGreen_diag hT.le] at hstep
    exact hstep
  · rcases Finset.mem_insert.mp ha_brk with hanT | ha_img
    · right; right
      have hs0 : s < 0 := by
        rcases lt_trichotomy s 0 with hlt | rfl | hgt
        · exact hlt
        · exact absurd ⟨zeroPieceIndex hT.le, by simp⟩ hsD
        · linarith [ha_ge0 hgt, hanT, hT]
      rw [hanT] at hstep
      exact ⟨hs0, hstep.1, hstep.2⟩
    · left
      rcases Finset.mem_image.mp ha_img with ⟨n, _, hn⟩
      rw [← hn] at hstep
      exact ⟨n, hstep.1, hstep.2⟩

/-- Candidate minimum restriction in the `m > 0` case:
when `m > 0` and `\overline{H}_{m, M} ≥ 0` off `D_t`, every value `\overline{H}_{m, M}(t, s)` on
`[-T, T]^2` is bounded below either by `\overline{q}(s')` for some `s' ∈ [-T, T]` or by one of
the integer lateral values `\overline{H}_{m, M}(t, n^+)` / `\overline{H}_{m, M}(t, n^-)`
(`n : PieceIndex T`), with strict inequality away from `s ∈ D ∪ {t}` and `(t, s) = (T, -T)`
whenever `0 < \overline{H}_{m, M}` everywhere on `[-T, T]^2`. -/
theorem reflPieceGreen_min_restriction_pos_param {T m M : ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det)
    (hm0 : 0 < m)
    (hnn : ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, s ∉ reflBreakSetAt T t →
      0 ≤ reflPieceGreen T m M t s) :
    (∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T,
      (∃ s' ∈ Icc (-T) T, qBar T m M s' ≤ reflPieceGreen T m M t s) ∨
      (∃ n : PieceIndex T,
        min (reflPieceGreen T m M t n.1) (reflPieceGreenSndBreakLeft T m M t n) ≤
          reflPieceGreen T m M t s)) ∧
    ((∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, 0 < reflPieceGreen T m M t s) →
      ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, s ∉ reflBreakSet T → s ≠ t → ¬(t = T ∧ s = -T) →
        (∃ s' ∈ Icc (-T) T, qBar T m M s' < reflPieceGreen T m M t s) ∨
        (∃ n : PieceIndex T,
          min (reflPieceGreen T m M t n.1) (reflPieceGreenSndBreakLeft T m M t n) <
            reflPieceGreen T m M t s)) := by
  have ⟨_, hsin⟩ := (nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp hm
  have hnn_all := reflPieceGreen_ge_of_off_breakSet_general hT hdet hnn
  have hT_jump := reflPieceGreen_period_snd_neg_T_T (M := M) hT hdet hsin
  have wrap_negT : ∀ t ∈ Icc (-T) T,
      ((∃ s' ∈ Icc (-T) T, qBar T m M s' ≤ reflPieceGreen T m M t (-T)) ∨
        (∃ n : PieceIndex T,
          min (reflPieceGreen T m M t n.1) (reflPieceGreenSndBreakLeft T m M t n) ≤
            reflPieceGreen T m M t (-T))) ∧
      ((-T : ℝ) ∉ reflBreakSet T → t ≠ -T → t ≠ T →
        (∀ u ∈ Icc (-T) T, ∀ v ∈ Icc (-T) T, 0 < reflPieceGreen T m M u v) →
          (∃ s' ∈ Icc (-T) T, qBar T m M s' < reflPieceGreen T m M t (-T)) ∨
          (∃ n : PieceIndex T,
            min (reflPieceGreen T m M t n.1) (reflPieceGreenSndBreakLeft T m M t n) <
              reflPieceGreen T m M t (-T))) := by
    intro t ht
    by_cases hnTD : (-T : ℝ) ∈ reflBreakSet T
    · rcases hnTD with ⟨n, hn⟩
      exact ⟨Or.inr ⟨n, by rw [← hn]; exact min_le_left _ _⟩, fun h _ _ _ ↦ absurd ⟨n, hn⟩ h⟩
    · have hTD : T ∉ reflBreakSet T := fun ⟨k, hk⟩ ↦ hnTD ⟨pieceIndexNeg T k, by
        simp only [pieceIndexNeg_apply_val, Int.cast_neg]; linarith⟩
      by_cases ht_nT : t = -T
      · refine ⟨Or.inl ⟨-T, ⟨le_rfl, by linarith⟩, ?_⟩, fun _ hne _ _ ↦ absurd ht_nT hne⟩
        rw [ht_nT, qBar_eq_reflPieceGreen_diag hT.le]
      · have ht_gt : -T < t := ht.1.lt_of_ne' ht_nT
        have hper := reflPieceGreen_period_snd_Ioc (M := M) hT hdet ⟨ht_gt, ht.2⟩
        by_cases htT : t = T
        · refine ⟨Or.inl ⟨T, ⟨by linarith, le_rfl⟩, ?_⟩, fun _ _ hneT _ ↦ absurd htT hneT⟩
          rw [htT, ← reflPieceGreen_period_snd_Ioc (M := M) hT hdet ⟨by linarith, le_rfl⟩,
            qBar_eq_reflPieceGreen_diag hT.le]
        · have hneT : T ≠ t := Ne.symm htT
          rcases pos_param_interval_step hT hdet hm0 hnn_all ht ⟨by linarith, le_rfl⟩ hTD hneT with
            ⟨n, hle, hlt⟩ | ⟨hle, hlt⟩ | ⟨hT_neg, _, _⟩
          · exact ⟨Or.inr ⟨n, (min_le_left _ _).trans (hper ▸ hle)⟩,
              fun _ _ _ hpos ↦ Or.inr ⟨n, (min_le_left _ _).trans_lt (hper ▸ hlt hpos)⟩⟩
          · exact ⟨Or.inl ⟨t, ht, hper ▸ hle⟩,
              fun _ _ _ hpos ↦ Or.inl ⟨t, ht, hper ▸ hlt hpos⟩⟩
          · linarith
  refine ⟨fun t ht s hs ↦ ?_, fun hpos t ht s hs hsD hst hnotTT ↦ ?_⟩
  · by_cases hsD : s ∈ reflBreakSet T
    · rcases hsD with ⟨n, rfl⟩; exact Or.inr ⟨n, min_le_left _ _⟩
    · by_cases hst : s = t
      · subst hst; exact Or.inl ⟨s, hs, (qBar_eq_reflPieceGreen_diag hT.le m M s).le⟩
      · rcases eq_or_lt_of_le hs.1 with hs_nT | hs_gt
        · rw [← hs_nT]; exact (wrap_negT t ht).1
        · rcases pos_param_interval_step hT hdet hm0 hnn_all ht ⟨hs_gt, hs.2⟩ hsD hst with
            ⟨n, hle, _⟩ | ⟨hle, _⟩ | ⟨_, hle, _⟩
          · exact Or.inr ⟨n, (min_le_left _ _).trans hle⟩
          · exact Or.inl ⟨t, ht, hle⟩
          · rcases (wrap_negT t ht).1 with ⟨s', hs', hle'⟩ | ⟨n, hle'⟩
            · exact Or.inl ⟨s', hs', hle'.trans hle⟩
            · exact Or.inr ⟨n, hle'.trans hle⟩
  · rcases eq_or_lt_of_le hs.1 with hs_nT | hs_gt
    · have hs_eq : s = -T := hs_nT.symm
      rw [hs_eq]
      exact (wrap_negT t ht).2 (hs_eq ▸ hsD) (fun h ↦ hst (hs_eq.trans h.symm))
        (fun h ↦ hnotTT ⟨h, hs_eq⟩) hpos
    · rcases pos_param_interval_step hT hdet hm0 hnn_all ht ⟨hs_gt, hs.2⟩ hsD hst with
        ⟨n, _, hlt⟩ | ⟨_, hlt⟩ | ⟨_, _, hlt⟩
      · exact Or.inr ⟨n, (min_le_left _ _).trans_lt (hlt hpos)⟩
      · exact Or.inl ⟨t, ht, hlt hpos⟩
      · rcases (wrap_negT t ht).1 with ⟨s', hs', hle'⟩ | ⟨n, hle'⟩
        · exact Or.inl ⟨s', hs', hle'.trans_lt (hlt hpos)⟩
        · exact Or.inr ⟨n, hle'.trans_lt (hlt hpos)⟩

/-- Combined theorem restricting candidate minimum points of `\overline{H}_{m, M}` when
`\overline{H}_{m, M} ≥ 0` off `D_t`, covering both `m < 0` and `m > 0`. -/
theorem reflPieceGreen_min_restriction_of_pos {T m M : ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det)
    (hnn : ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, s ∉ reflBreakSetAt T t →
      0 ≤ reflPieceGreen T m M t s) :
    (m < 0 → ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, ∃ n : PieceIndex T,
      min (reflPieceGreen T m M t n.1) (reflPieceGreenSndBreakLeft T m M t n) ≤
        reflPieceGreen T m M t s) ∧
    (0 < m → ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T,
      (∃ s' ∈ Icc (-T) T, qBar T m M s' ≤ reflPieceGreen T m M t s) ∨
      (∃ n : PieceIndex T,
        min (reflPieceGreen T m M t n.1) (reflPieceGreenSndBreakLeft T m M t n) ≤
          reflPieceGreen T m M t s)) :=
  ⟨fun hm0 ↦ (reflPieceGreen_min_restriction_neg_param hT hm hdet hm0 hnn).1,
   fun hm0 ↦ (reflPieceGreen_min_restriction_pos_param hT hm hdet hm0 hnn).1⟩

/-! ### 2. Conjecture 5.23 and verified `T ∈ (0, 1]` specialization -/

/-- General left lateral limit `\overline{q}(0^-) = \lim_{s → 0^-} \overline{q}(s)` for arbitrary
`T ≥ 0`, defined as `qBarLeftLimit T m M 0`. -/
@[expose] noncomputable def qBarAtZeroLeft (T m M : ℝ) : ℝ := qBarLeftLimit T m M 0

/-- Definitional unfolding of `qBarAtZeroLeft`. -/
theorem qBarAtZeroLeft_def (T m M : ℝ) : qBarAtZeroLeft T m M = qBarLeftLimit T m M 0 := rfl

/-- Left lateral limit `\overline{q}(s) → \overline{q}(0^-)` as `s → 0^-` for any `0 ≤ T`. -/
theorem tendsto_qBar_zero_left_general {T : ℝ} (hT : 0 ≤ T) (m M : ℝ) :
    Tendsto (qBar T m M) (𝓝[<] 0) (𝓝 (qBarAtZeroLeft T m M)) :=
  tendsto_qBar_left hT m M 0

/-- Right lateral limit `\overline{q}(s) → \overline{q}(0^+) = \overline{q}(0)` as `s → 0^+` for
any `0 ≤ T`. -/
theorem tendsto_qBar_zero_right_general {T : ℝ} (hT : 0 ≤ T) (m M : ℝ) :
    Tendsto (qBar T m M) (𝓝[>] 0) (𝓝 (qBar T m M 0)) :=
  tendsto_qBar_right hT m M 0

/-- For `0 < T ≤ 1`, `qBarAtZeroLeft T m M` agrees with the closed-form `qBarZeroLeft T m M`. -/
theorem qBarAtZeroLeft_eq_qBarZeroLeft_of_le_one {T m M : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hmM : m + M ≠ 0) :
    qBarAtZeroLeft T m M = qBarZeroLeft T m M :=
  tendsto_nhds_unique (tendsto_qBar_zero_left_general hT.le m M)
    (tendsto_qBar_zero_left hT hT1 hm hmM)

/-- Minimum-point conjecture for arbitrary `T > 0`:
whenever `0 < \overline{H}_{m, M}(t, s)` for all `(t, s) ∈ [-T, T] × [-T, T]`, the global infimum
of `\overline{H}_{m, M}` on `[-T, T] × [-T, T]` equals `\overline{q}(0^-)` (`qBarAtZeroLeft T m M`)
when `M > 0` and `\overline{q}(0^+)` (`qBar T m M 0`, attained at `(0, 0)`) when `M < 0`. -/
def reflPieceGreenMinConjecture (T m M : ℝ) : Prop :=
  0 < T → (∀ k : ℤ, m ≠ k * Real.pi / T) → IsUnit (pieceMatrix T M (reflGreen T m)).det →
    (∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, 0 < reflPieceGreen T m M t s) →
    (0 < M → IsGLB (Function.uncurry (reflPieceGreen T m M) '' (Icc (-T) T ×ˢ Icc (-T) T))
      (qBarAtZeroLeft T m M)) ∧
    (M < 0 → IsLeast (Function.uncurry (reflPieceGreen T m M) '' (Icc (-T) T ×ˢ Icc (-T) T))
      (qBar T m M 0))

/-- Definitional unfolding of `reflPieceGreenMinConjecture`. -/
theorem reflPieceGreenMinConjecture_def (T m M : ℝ) :
    reflPieceGreenMinConjecture T m M ↔
      (0 < T → (∀ k : ℤ, m ≠ k * Real.pi / T) → IsUnit (pieceMatrix T M (reflGreen T m)).det →
        (∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, 0 < reflPieceGreen T m M t s) →
        (0 < M → IsGLB (Function.uncurry (reflPieceGreen T m M) '' (Icc (-T) T ×ˢ Icc (-T) T))
          (qBarAtZeroLeft T m M)) ∧
        (M < 0 → IsLeast (Function.uncurry (reflPieceGreen T m M) '' (Icc (-T) T ×ˢ Icc (-T) T))
          (qBar T m M 0))) := Iff.rfl

/-- Unconditional verification of `reflPieceGreenMinConjecture` in the base regime `T ≤ 1`. -/
theorem reflPieceGreenMinConjecture_of_le_one {T m M : ℝ} (hT1 : T ≤ 1) :
    reflPieceGreenMinConjecture T m M := by
  intro hT hm hdet hpos
  have ⟨hm_ne, _⟩ := (nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp hm
  have hmM_pos : 0 < m + M :=
    add_pos_of_reflPieceGreen_pos hT hm hdet fun t ht s hs _ ↦ hpos t ht s hs
  obtain ⟨hmT, _, _⟩ :=
    (reflPieceGreen_pointwise_pos_iff_of_le_one hT hT1 hm hmM_pos.ne').mp hpos
  have hq_nn : ∀ s ∈ Icc (-T) T, 0 ≤ qBar T m M s := fun s hs ↦ by
    rw [qBar_eq_reflPieceGreen_diag hT.le]; exact (hpos s hs s hs).le
  have hglb := isGlb_qBar_of_le_one hT hT1 hmT hm_ne hmM_pos hq_nn
  refine ⟨fun hM ↦ ?_, fun hM ↦ ?_⟩
  · rw [qBarAtZeroLeft_eq_qBarZeroLeft_of_le_one hT hT1 hm hmM_pos.ne']
    obtain ⟨hglb_q, hgt_q⟩ := hglb.1 hM
    refine ⟨fun _ ⟨⟨t, s⟩, ⟨ht, hs⟩, hrfl⟩ ↦ hrfl ▸
      (hgt_q s hs).le.trans (qBar_le_reflPieceGreen_of_le_one hT hT1 hmT hm_ne hmM_pos.ne' ht hs),
      fun b hb ↦ hglb_q.2 fun _ ⟨s, hs, hrfl⟩ ↦ ?_⟩
    rw [← hrfl, qBar_eq_reflPieceGreen_diag hT.le]
    exact hb ⟨(s, s), ⟨hs, hs⟩, rfl⟩
  · have hleast_q := hglb.2.1 hM
    rw [← qBar_zero_eq hT hT1 hm hmM_pos.ne'] at hleast_q
    refine ⟨⟨(0, 0), ⟨⟨by linarith, hT.le⟩, ⟨by linarith, hT.le⟩⟩,
        (qBar_eq_reflPieceGreen_diag hT.le m M 0).symm⟩,
      fun _ ⟨⟨t, s⟩, ⟨ht, hs⟩, hrfl⟩ ↦ hrfl ▸
        (hleast_q.2 ⟨s, hs, rfl⟩).trans
          (qBar_le_reflPieceGreen_of_le_one hT hT1 hmT hm_ne hmM_pos.ne' ht hs)⟩

/-! ### 3. Section 5.4.2: Fixed-point piecewise sum and region bounds -/

/-- When `m > 0`, `M ≥ 0`, and `\overline{H}_{m, M} ≥ 0` off `D_t`, the global infimum of
`\overline{H}_{m, M}` on `[-T, T]^2` equals the finite candidate minimum
`\min\{\overline{q}(T), \overline{q}(n^+), \overline{q}(n^-)\}`, and uniform strict positivity of
`\overline{H}_{m, M}` on `[-T, T]^2` holds iff that finite minimum is strictly positive
(furthermore, `0 < cands.min' hne` implies pointwise strict positivity
`0 < \overline{H}_{m, M}(t, s)` everywhere on `[-T, T]^2`). -/
theorem reflPieceGreen_pos_iff_min_cands_pos_of_pos_params {T m M : ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det)
    (hm0 : 0 < m) (hM0 : 0 ≤ M)
    (hnn : ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, s ∉ reflBreakSetAt T t →
      0 ≤ reflPieceGreen T m M t s) :
    let cands : Finset ℝ := insert (qBar T m M T)
      (Finset.image (fun n : PieceIndex T ↦ qBar T m M n.1) Finset.univ ∪
        Finset.image (qBarBreakLeft T m M) Finset.univ)
    have hne : cands.Nonempty := ⟨qBar T m M T, Finset.mem_insert_self _ _⟩
    IsGLB (Function.uncurry (reflPieceGreen T m M) '' (Icc (-T) T ×ˢ Icc (-T) T))
        (cands.min' hne) ∧
      ((∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, c ≤ reflPieceGreen T m M t s) ↔
        0 < cands.min' hne) ∧
      (0 < cands.min' hne → ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, 0 < reflPieceGreen T m M t s) := by
  intro cands hne
  obtain ⟨hle_all, _, _⟩ := reflPieceGreen_min_candidates_of_pos_params hT hm hdet hm0 hM0 hnn
  have hub_cands : ∀ b,
      b ∈ lowerBounds (Function.uncurry (reflPieceGreen T m M) '' (Icc (-T) T ×ˢ Icc (-T) T)) →
        b ≤ cands.min' hne := fun b hb ↦ by
    refine Finset.le_min' cands hne b fun y hy ↦ ?_
    rcases Finset.mem_insert.mp hy with rfl | hy_u
    · rw [qBar_eq_reflPieceGreen_diag hT.le]
      exact hb ⟨(T, T), ⟨⟨by linarith, le_rfl⟩, ⟨by linarith, le_rfl⟩⟩, rfl⟩
    · rcases Finset.mem_union.mp hy_u with hy1 | hy2
      · rcases Finset.mem_image.mp hy1 with ⟨n, _, rfl⟩
        have hn_cc := pieceIndex_coe_mem_Icc n
        rw [qBar_eq_reflPieceGreen_diag hT.le]
        exact hb ⟨(n.1, n.1), ⟨hn_cc, hn_cc⟩, rfl⟩
      · rcases Finset.mem_image.mp hy2 with ⟨n, _, rfl⟩
        have hn_cc := pieceIndex_coe_mem_Icc n
        by_cases hn_gt : (-T : ℝ) < n.1
        · rw [qBarBreakLeft_def]
          refine ge_of_tendsto (tendsto_qBar_left hT.le m M n.1) ?_
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hn_gt), self_mem_nhdsWithin] with
            x hx1 hx2
          have hx_cc : x ∈ Icc (-T) T := ⟨hx1.le, hx2.le.trans hn_cc.2⟩
          rw [qBar_eq_reflPieceGreen_diag hT.le]
          exact hb ⟨(x, x), ⟨hx_cc, hx_cc⟩, rfl⟩
        · have hn_not : (n.1 : ℝ) ∉ Ioo (-T) T := fun h ↦ hn_gt h.1
          rw [qBarBreakLeft_eq_self_of_not_Ioo hdet hn_not, qBar_eq_reflPieceGreen_diag hT.le]
          exact hb ⟨(n.1, n.1), ⟨hn_cc, hn_cc⟩, rfl⟩
  have hglb : IsGLB (Function.uncurry (reflPieceGreen T m M) '' (Icc (-T) T ×ˢ Icc (-T) T))
      (cands.min' hne) :=
    ⟨fun _ ⟨⟨t, s⟩, ⟨ht, hs⟩, hrfl⟩ ↦ hrfl ▸ hle_all t ht s hs, hub_cands⟩
  refine ⟨hglb, ⟨fun ⟨c, hc, h⟩ ↦ hc.trans_le (hub_cands c fun _ ⟨⟨t, s⟩, ⟨ht, hs⟩, hrfl⟩ ↦
      hrfl ▸ h t ht s hs),
    fun hc ↦ ⟨cands.min' hne, hc, hle_all⟩⟩,
    fun hc t ht s hs ↦ hc.trans_le (hle_all t ht s hs)⟩

/-- Piecewise decomposition of the zero-reference fixed-point operator
`\overline{T}_m^0(M, t, s)` into a finite sum over `PieceIndex T`. -/
theorem fixedPointOpZero_reflPieceGreen_eq_sum {T m M t s : ℝ} (hT : 0 ≤ T) :
    fixedPointOpZero T (reflGreen T m) (reflPieceGreen T m M) t s =
      reflGreen T m t s /
        ∑ k : PieceIndex T,
          reflPieceGreen T m M k.1 s * ∫ r in pieceInterval T k.1, reflGreen T m t r := by
  have hG_int : IntegrableOn (reflGreen T m t) (Icc (-T) T) :=
    (integrableOn_const (C := 1 / |Real.sin (m * T)|) measure_Icc_lt_top.ne).mono'
      ((measurable_reflGreen T m).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable.restrict
      (Eventually.of_forall fun r ↦ by rw [Real.norm_eq_abs]; exact abs_reflGreen_le T m t r)
  rw [fixedPointOpZero_def,
    intervalIntegral_mul_truncZero hT (v := fun k : ℤ ↦ reflPieceGreen T m M k s) hG_int]

/-- When `M₀ > 0` and `\overline{H}_{m, M₀} > 0` on `[-T, T]^2`, at any point
`(t_m, s_m) ∈ [-T, T]^2` with `\overline{G}_m(t_m, s_m) < 0` we have
`∫_{-T}^T \overline{G}_m(t_m, r) \overline{H}_{m, M₀}([r], s_m) dr < 0` and
`fixedPointOpZero T (reflGreen T m) (reflPieceGreen T m M₀) t_m s_m < M₀`. Furthermore, for every
non-eigenvalue `m < 0`, such a point `(t_m, s_m) ∈ [-T, T]^2` exists. -/
theorem exists_fixedPointOpZero_lt_of_neg_param {T m M₀ : ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hdet : IsUnit (pieceMatrix T M₀ (reflGreen T m)).det)
    (hm0 : m < 0) (hM0 : 0 < M₀)
    (hpos : ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, 0 < reflPieceGreen T m M₀ t s) :
    (∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, reflGreen T m t s < 0 →
      (∫ r in (-T)..T, reflGreen T m t r * reflPieceGreen T m M₀ (truncZero r) s) < 0 ∧
        fixedPointOpZero T (reflGreen T m) (reflPieceGreen T m M₀) t s < M₀) ∧
    (∃ t ∈ Icc (-T) T, ∃ s ∈ Icc (-T) T, reflGreen T m t s < 0 ∧
      fixedPointOpZero T (reflGreen T m) (reflPieceGreen T m M₀) t s < M₀) := by
  have hpt : ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, reflGreen T m t s < 0 →
      (∫ r in (-T)..T, reflGreen T m t r * reflPieceGreen T m M₀ (truncZero r) s) < 0 ∧
        fixedPointOpZero T (reflGreen T m) (reflPieceGreen T m M₀) t s < M₀ := fun t ht s hs hG ↦ by
    have hvar := reflPieceGreen_eq_reflGreen_sub_integral hT.le hdet t s
    have hH := hpos t ht s hs
    let I := ∫ r in (-T)..T, reflGreen T m t r * reflPieceGreen T m M₀ (truncZero r) s
    have hMI : M₀ * I < 0 := by dsimp [I]; linarith
    have hI_neg : I < 0 := by
      by_contra hge; linarith [mul_nonneg hM0.le (not_lt.mp hge)]
    refine ⟨hI_neg, ?_⟩
    rw [fixedPointOpZero_def, show (∫ r in (-T)..T, reflGreen T m t r *
      reflPieceGreen T m M₀ (truncZero r) s) = I from rfl, div_lt_iff_of_neg hI_neg, mul_comm]
    linarith
  refine ⟨hpt, ?_⟩
  rcases lt_trichotomy (m * T) (-(Real.pi / 4)) with hlt | heq | hgt
  · have hnot : m * T ∉ Icc (-(Real.pi / 4)) (Real.pi / 4) := fun h ↦ hlt.not_ge h.1
    obtain ⟨_, ⟨⟨t, s⟩, ⟨ht, hs⟩, hG⟩⟩ := reflGreen_changes_sign_on_square_of_not_mem_Icc hT hm hnot
    exact ⟨t, ht, s, hs, hG, (hpt t ht s hs hG).2⟩
  · have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT.le⟩
    have hG : reflGreen T m 0 0 < 0 := by
      rw [reflGreen_of_le le_rfl]
      exact (reflGreenUpper_diag_le_neg_one_of_eq_neg_pi_div_four hT heq h0).trans_lt
        (by norm_num : (-1 : ℝ) < 0)
    exact ⟨0, h0, 0, h0, hG, (hpt 0 h0 0 h0 hG).2⟩
  · have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT.le⟩
    have hG := ((reflGreen_neg_of_mem_Ioo_neg_pi_div_four_zero hT hgt
      (mul_neg_of_neg_of_pos hm0 hT)).2 0 h0 0 h0).2.1
    exact ⟨0, h0, 0, h0, hG, (hpt 0 h0 0 h0 hG).2⟩

/-- When `0 < m * T < π / 4` and `\overline{H}_{m, M₀} > 0` on `[-T, T]^2`
(in particular for `M₀ < 0`), for every `(t, s) ∈ [-T, T]^2` we have
`0 < ∫_{-T}^T \overline{G}_m(t, r) \overline{H}_{m, M₀}([r], s) dr` and
`M₀ < fixedPointOpZero T (reflGreen T m) (reflPieceGreen T m M₀) t s`. -/
theorem lt_fixedPointOpZero_of_pos_param {T m M₀ : ℝ} (hT : 0 < T)
    (hdet : IsUnit (pieceMatrix T M₀ (reflGreen T m)).det)
    (hmT0 : 0 < m * T) (hmT : m * T < Real.pi / 4)
    (hpos : ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, 0 < reflPieceGreen T m M₀ t s) :
    ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T,
      0 < (∫ r in (-T)..T, reflGreen T m t r * reflPieceGreen T m M₀ (truncZero r) s) ∧
        M₀ < fixedPointOpZero T (reflGreen T m) (reflPieceGreen T m M₀) t s := by
  have hm0 : 0 < m := pos_of_mul_pos_left hmT0 hT.le
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hmT0 (by linarith [Real.pi_pos])
  have hm : ∀ k : ℤ, m ≠ k * Real.pi / T :=
    (nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mpr ⟨hm0.ne', hsin_pos.ne'⟩
  obtain ⟨_, hG_all⟩ := reflGreen_pos_of_mem_Ioo_zero_pi_div_four hT hmT0 hmT
  intro t ht s hs
  have hG_int : IntegrableOn (reflGreen T m t) (Icc (-T) T) :=
    (integrableOn_const (C := 1 / |Real.sin (m * T)|) measure_Icc_lt_top.ne).mono'
      ((measurable_reflGreen T m).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable.restrict
      (Eventually.of_forall fun r ↦ by rw [Real.norm_eq_abs]; exact abs_reflGreen_le T m t r)
  have hcH_ne : (Finset.image (fun k : PieceIndex T ↦ reflPieceGreen T m M₀ k.1 s)
      Finset.univ).Nonempty :=
    ⟨reflPieceGreen T m M₀ (zeroPieceIndex hT.le).1 s,
      Finset.mem_image.mpr ⟨zeroPieceIndex hT.le, Finset.mem_univ _, rfl⟩⟩
  let cH : ℝ :=
    (Finset.image (fun k : PieceIndex T ↦ reflPieceGreen T m M₀ k.1 s) Finset.univ).min' hcH_ne
  have hcH_pos : 0 < cH := (Finset.lt_min'_iff _ _).mpr fun _ hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
    exact hpos k.1 (pieceIndex_coe_mem_Icc k) s hs
  have hsum_int : ∑ k : PieceIndex T, ∫ r in pieceInterval T k.1, reflGreen T m t r = 1 / m := by
    have h1 := intervalIntegral_mul_truncZero hT.le (v := fun _ : ℤ ↦ (1 : ℝ)) hG_int
    simpa only [mul_one, one_mul, integral_reflGreen_eq_inv hT hm ht] using h1.symm
  have hI_pos : 0 < ∫ r in (-T)..T, reflGreen T m t r * reflPieceGreen T m M₀ (truncZero r) s := by
    rw [intervalIntegral_mul_truncZero hT.le (v := fun k : ℤ ↦ reflPieceGreen T m M₀ k s) hG_int]
    have hge : ∑ k : PieceIndex T, cH * ∫ r in pieceInterval T k.1, reflGreen T m t r ≤
        ∑ k : PieceIndex T,
          reflPieceGreen T m M₀ k.1 s * ∫ r in pieceInterval T k.1, reflGreen T m t r :=
      Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
        (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩))
        (setIntegral_nonneg (measurableSet_pieceInterval T k.1) fun r hr ↦
          (hG_all t ht r (pieceInterval_subset_Icc T k.1 hr)).2.le)
    rw [← Finset.mul_sum, hsum_int] at hge
    exact (mul_pos hcH_pos (div_pos zero_lt_one hm0)).trans_le hge
  refine ⟨hI_pos, ?_⟩
  have hvar := reflPieceGreen_eq_reflGreen_sub_integral hT.le hdet t s
  have hH := hpos t ht s hs
  rw [fixedPointOpZero_def, lt_div_iff₀ hI_pos]
  linarith

end

end Papers.arxiv_2501_11652
