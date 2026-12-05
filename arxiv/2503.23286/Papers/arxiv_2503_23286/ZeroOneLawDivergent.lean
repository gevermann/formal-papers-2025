module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Li, "Diophantine approximation of
   multiple zeta-star values", arXiv:2503.23286, https://arxiv.org/abs/2503.23286. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23286.TwoPieceLimit

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Divergent Zero-One Law for Multiple Zeta-Star Values

This module formalizes, under standard Lean axioms, Lemma `\label{div}` (`lines 1003–1130`),
Theorem `\label{eq01}`(ii) (`lines 643, 1132–1157`), Theorem `\label{01}`(ii) (`line 165`), the
complete Khinchin Zero-One Law (`Theorem \label{01}` and `Theorem \label{eq01}`), and convergent /
divergent intended-domain benchmarks from Jiangtao Li, *Diophantine approximation of multiple
zeta-star values*
(`Diophantine_approximation_of_multiple_zeta-star_values.tex`,
`arXiv:2503.23286`).

## Main declarations

- `Papers.arxiv_2503_23286.measure_Ioi_diff_frequently_zetaStarCoord_ge_natFloor_eq_zero`,
  `Papers.arxiv_2503_23286.measure_Ioi_diff_frequently_zetaStarCoord_ge_eq_zero`,
  `Papers.arxiv_2503_23286.ae_Ioi_frequently_zetaStarCoord_ge`: Lemma `\label{div}`
  (`lines 1003–1130`).
- `Papers.arxiv_2503_23286.measure_Ioi_diff_iInter_iUnion_zetaStarApproximationLevel_eq_zero`,
  `Papers.arxiv_2503_23286.measure_Ioi_diff_zetaStarApproximationSet_eq_zero`:
  Theorem `\label{eq01}`(ii) (`line 643`) and Theorem `\label{01}`(ii) (`line 165`).
- `Papers.arxiv_2503_23286.zero_one_law_zetaStarApproximationSet`,
  `Papers.arxiv_2503_23286.zero_one_law_zetaStarApproximationLevel`,
  `Papers.arxiv_2503_23286.measure_zetaStarApproximationSet_dichotomy`: full Zero-One Law
  (`lines 159–166, 641–644`) together with `measure_zetaStarApproximationSet_id_eq_zero` and
  `measure_Ioi_diff_zetaStarApproximationSet_const_one_eq_zero`.

## Source correspondence

Corresponds to Section 1 (`lines 159–166`) and Section 4 (`lines 641–644, 1003–1157`) of
`Diophantine_approximation_of_multiple_zeta-star_values.tex`:
- **Lemma `\label{div}` (`lines 1003–1130`)**:
  `measure_Ioi_diff_frequently_zetaStarCoord_ge_natFloor_eq_zero`,
  `measure_Ioi_diff_frequently_zetaStarCoord_ge_eq_zero`, `ae_Ioi_frequently_zetaStarCoord_ge`.
- **Theorem `\label{eq01}`(ii) (`lines 643, 1132–1157`)**:
  `measure_Ioi_diff_iInter_iUnion_zetaStarApproximationLevel_eq_zero`.
- **Theorem `\label{01}`(ii) & full Zero-One Law (`lines 159–166, 641–644`)**:
  `measure_Ioi_diff_zetaStarApproximationSet_eq_zero`, `zero_one_law_zetaStarApproximationSet`,
  `zero_one_law_zetaStarApproximationLevel`, `measure_zetaStarApproximationSet_dichotomy`.

## Formalization Notes

None in Lemma `\label{div}` or Theorems `\label{eq01}` and `\label{01}`.
-/

public section

namespace Papers.arxiv_2503_23286

open Filter Finset MeasureTheory Set
open scoped Topology ENNReal

private abbrev AntiSeqD (r : ℕ) := {n : Fin r → ℕ // Antitone n}

/-! ### Lemma `\label{div}`: Almost-Everywhere Infinitely Many Large Coordinates -/

section LemmaDiv

private def raisedMinExpD {t : ℕ} (j i : Fin t) : ℕ :=
  (if i.1 = 0 then 2 else 1) + (if i = j then 1 else 0)

private def raisedTupleD {t : ℕ} (j : Fin t) (m : Fin t → ℕ) : List ℕ :=
  List.ofFn (fun i : Fin t ↦ m i + raisedMinExpD j i)

private lemma exists_raisedTupleD_of_ne {t : ℕ} (ht : 1 ≤ t) {k : List ℕ}
    (hk : IsAdmissibleIndex k) (hlen : k.length = t)
    (hne : k ≠ 2 :: List.replicate (t - 1) 1) :
    ∃ (j : Fin t) (m : Fin t → ℕ), k = raisedTupleD j m := by
  have hlen_rep : k.length = (2 :: List.replicate (t - 1) 1).length := by simp [hlen]; omega
  obtain ⟨j0, hj0_lt, hj0_lt', _, hdiff⟩ := exists_first_diff_of_ne hne hlen_rep
  let j : Fin t := ⟨j0, hlen ▸ hj0_lt⟩
  have hbase : ∀ i : Fin t, (if i.1 = 0 then 2 else 1) ≤ k[i.1]'(hlen ▸ i.2) := fun i ↦ by
    split_ifs with h0
    · simpa [h0, List.head_eq_getElem_zero hk.ne_nil] using hk.two_le_head hk.ne_nil
    · exact hk.one_le_mem (List.getElem_mem _)
  have hrep_j0 : (2 :: List.replicate (t - 1) 1)[j0]'hj0_lt' = if j0 = 0 then 2 else 1 := by
    rcases j0 with _ | _ <;> simp
  have hge : ∀ i : Fin t, raisedMinExpD j i ≤ k[i.1]'(hlen ▸ i.2) := fun i ↦ by
    have hb := hbase i; dsimp only [raisedMinExpD]
    by_cases hij : i = j
    · subst hij
      rw [hrep_j0] at hdiff
      simp only [↓reduceIte]
      dsimp [j] at hb ⊢
      omega
    · simp only [hij, ↓reduceIte, add_zero]; exact hb
  refine ⟨j, fun i ↦ (k[i.1]'(hlen ▸ i.2)) - raisedMinExpD j i,
    List.ext_getElem (by simp [raisedTupleD, hlen]) fun i _ _ ↦ ?_⟩
  simp only [raisedTupleD, List.getElem_ofFn]
  exact (Nat.sub_add_cancel (hge ⟨i, by omega⟩)).symm

private lemma isAdmissibleIndex_append_of_one_leD {k w : List ℕ} (hk : IsAdmissibleIndex k)
    (hw : ∀ x ∈ w, 1 ≤ x) : IsAdmissibleIndex (k ++ w) := by
  induction w generalizing k with
  | nil => simpa using hk
  | cons a tl ih =>
    have ha : 1 ≤ a := hw a List.mem_cons_self
    have htl : ∀ x ∈ tl, 1 ≤ x := fun x hx ↦ hw x (List.mem_cons_of_mem a hx)
    simpa using ih (hk.append_singleton ha) htl

private lemma isAdmissibleIndex_raisedTupleD_append {t : ℕ} (ht : 2 ≤ t) (j : Fin t)
    (m : Fin t → ℕ) {w : List ℕ} (hw : ∀ x ∈ w, 1 ≤ x) :
    IsAdmissibleIndex (raisedTupleD j m ++ w) ∧
      raisedTupleD j m ++ w ≠
        2 :: List.replicate ((raisedTupleD j m ++ w).length - 1) 1 := by
  have hadm0 : IsAdmissibleIndex (raisedTupleD j m) := by
    obtain ⟨t', ht'⟩ : ∃ t', t = t' + 1 := ⟨t - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    subst ht'
    simp only [raisedTupleD, List.ofFn_succ, isAdmissibleIndex_cons_iff]
    refine ⟨by dsimp [raisedMinExpD]; omega, fun x hx ↦ ?_⟩
    rcases List.mem_ofFn.mp hx with ⟨_, rfl⟩
    dsimp [raisedMinExpD]; split_ifs <;> omega
  refine ⟨isAdmissibleIndex_append_of_one_leD hadm0 hw, fun heq ↦ ?_⟩
  have hget_l : (raisedTupleD j m ++ w)[j.1]'(by simp [raisedTupleD]; omega) =
      m j + raisedMinExpD j j := by
    rw [List.getElem_append_left (by simp [raisedTupleD])]
    simp [raisedTupleD]
  have hget_r : (2 :: List.replicate ((raisedTupleD j m ++ w).length - 1) 1)[j.1]'(by
        simp [raisedTupleD]; omega) = if j.1 = 0 then 2 else 1 := by
    rcases j with ⟨_ | _, _⟩ <;> simp
  have haux : ∀ (u v : List ℕ) (_ : u = v) (hu : j.1 < u.length) (hv : j.1 < v.length),
      u[j.1]'hu = v[j.1]'hv := by rintro _ _ rfl _ _; rfl
  have hcongr := haux _ _ heq (by simp [raisedTupleD]; omega) (by simp [raisedTupleD]; omega)
  rw [hget_l, hget_r] at hcongr
  dsimp [raisedMinExpD] at hcongr
  split_ifs at hcongr <;> omega

private lemma sum_fin_one_div_pow {x : ℝ} (hx : 2 ≤ x) :
    ∀ K : ℕ, (∑ a : Fin K, 1 / (x ^ (a.1 + 1))) = (1 - (1 / x) ^ K) / (x - 1)
  | 0 => by simp
  | K + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [sum_fin_one_div_pow hx K, one_div_pow, one_div_pow, pow_succ x K]
    have hx0 : x ≠ 0 := by linarith
    have hx1 : x - 1 ≠ 0 := by linarith
    field_simp [hx0, hx1]
    ring

private lemma ennreal_sum_tsum {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    (∑ i ∈ s, ∑' a, f i a) = ∑' a, ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, ih, ← tsum_add]
    exact tsum_congr fun a ↦ by rw [Finset.sum_insert hi]

private lemma ennreal_tsum_pi_fin_prodD :
    ∀ (r : ℕ) (g : Fin r → ℕ → ℝ≥0∞),
      (∑' m : Fin r → ℕ, ∏ i : Fin r, g i (m i)) = ∏ i : Fin r, ∑' a : ℕ, g i a
  | 0, _ => by rw [tsum_fintype]; simp
  | r + 1, g => by
    let eqv : (ℕ × (Fin r → ℕ)) ≃ (Fin (r + 1) → ℕ) :=
      ⟨fun p ↦ Fin.cons p.1 p.2, fun m ↦ (m 0, fun i ↦ m i.succ),
        fun _ ↦ Prod.ext rfl (funext fun _ ↦ rfl),
        fun m ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i⟩
    rw [← eqv.tsum_eq, tsum_prod']
    have hstep : ∀ a : ℕ, (∑' m' : Fin r → ℕ, ∏ i : Fin (r + 1), g i (eqv (a, m') i)) =
        g 0 a * ∏ i : Fin r, ∑' b : ℕ, g i.succ b := fun a ↦ by
      have hprod : ∀ m' : Fin r → ℕ, (∏ i : Fin (r + 1), g i (eqv (a, m') i)) =
          g 0 a * ∏ i : Fin r, g i.succ (m' i) := fun _ ↦ Fin.prod_univ_succ _
      simp_rw [hprod, ENNReal.tsum_mul_left, ennreal_tsum_pi_fin_prodD r (fun i ↦ g i.succ)]
    simp_rw [hstep, ENNReal.tsum_mul_right, Fin.prod_univ_succ]

private lemma ennreal_tsum_geom_shiftD (d b : ℕ) :
    (∑' a : ℕ, ENNReal.ofReal (1 / (((d + 2 : ℕ) : ℝ) ^ (a + (b + 1))))) =
      ENNReal.ofReal (1 / ((((d + 2 : ℕ) : ℝ) ^ b) * ((d + 1 : ℕ) : ℝ))) := by
  set x : ℝ := ((d + 2 : ℕ) : ℝ)
  have hx1 : (1 : ℝ) < x := by dsimp [x]; exact_mod_cast (by omega : 1 < d + 2)
  have h1x_lt : 1 / x < 1 := (div_lt_one (by linarith)).mpr hx1
  have hrew : (fun a : ℕ ↦ 1 / (x ^ (a + (b + 1)))) =
      fun a : ℕ ↦ (1 / x ^ (b + 1)) * (1 / x) ^ a := funext fun _ ↦ by
    rw [one_div_pow, one_div_mul_one_div, ← pow_add, add_comm]
  have hsum : Summable (fun a : ℕ ↦ 1 / (x ^ (a + (b + 1)))) := by
    rw [hrew]; exact (summable_geometric_of_lt_one (by positivity) h1x_lt).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum, hrew, tsum_mul_left,
    tsum_geometric_of_lt_one (by positivity) h1x_lt]
  have hsub : x - 1 = ((d + 1 : ℕ) : ℝ) := by dsimp [x]; push_cast; ring
  congr 1; rw [← hsub, pow_succ x b]
  field_simp [(by linarith : x ≠ 0), (by linarith : x - 1 ≠ 0)]

private lemma volume_bounded_coord_set_eq_zero {M : ℕ → ℕ}
    (hM : ∀ r : ℕ, 1 ≤ r → 1 ≤ M r)
    (hdiv : ¬ Summable (fun r : ℕ ↦ 1 / (2 : ℝ) ^ (M (r + 1) : ℝ)))
    {t : ℕ} (ht : 2 ≤ t) :
    volume {α : ℝ | ∃ hα : 1 < α,
      α < MultipleZeta.multipleZetaStar (2 :: List.replicate (t - 1) 1) ∧
        ∀ r ≥ t, zetaStarCoord α hα (r + 1) ≤ M r} = 0 := by
  set E := {α : ℝ | ∃ hα : 1 < α,
    α < MultipleZeta.multipleZetaStar (2 :: List.replicate (t - 1) 1) ∧
      ∀ r ≥ t, zetaStarCoord α hα (r + 1) ≤ M r}
  let h : ℕ → ℝ := fun r ↦ (M r : ℝ)
  have hh : ∀ r : ℕ, 1 ≤ r → 1 ≤ h r := fun r hr ↦ by dsimp [h]; exact_mod_cast hM r hr
  have hbound_d : ∀ d : ℕ,
      volume E ≤ ENNReal.ofReal ((t : ℝ) * ∑' n, twoPcTerm h t d n) := fun d ↦ by
    let TailBox := (i : Fin (d + 1)) → Fin (M (t + i.1))
    let cellIdx (j : Fin t) (m : Fin t → ℕ) (c : TailBox) : List ℕ :=
      raisedTupleD j m ++ List.ofFn (fun i : Fin (d + 1) ↦ (c i).1 + 1)
    have hcov : E ⊆ ⋃ (j : Fin t) (m : Fin t → ℕ) (c : TailBox),
        zetaStarCell (cellIdx j m c) := by
      rintro α ⟨hα, hα_lt, hcoord⟩
      let l := zetaStarSeq α hα
      let s := prefixList l.1 ((t + d) + 1)
      have hs_len : s.length = (t + d) + 1 := length_prefixList l.1 _
      have hs_adm : IsAdmissibleIndex s := l.2.isAdmissibleIndex_prefixList (t + d)
      have htake_eq : s.take t = prefixList l.1 t := by
        refine List.ext_getElem (by simp [hs_len]; omega) fun i _ _ ↦ ?_
        rw [List.getElem_take, getElem_prefixList, getElem_prefixList]
      have htake_adm : IsAdmissibleIndex (s.take t) := hs_adm.take (by omega)
      have htake_len : (s.take t).length = t := by simp [hs_len]; omega
      have htake_ne : s.take t ≠ 2 :: List.replicate (t - 1) 1 := by
        intro heq
        have hlt := multipleZetaStar_prefixList_lt_zetaStarCorrespondence l (t - 1)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ t), zetaStarCorrespondence_zetaStarSeq hα,
          ← htake_eq, heq] at hlt
        linarith
      obtain ⟨j, m, hm_eq⟩ := exists_raisedTupleD_of_ne (by omega) htake_adm htake_len htake_ne
      let c : TailBox := fun i ↦
        ⟨l.1 (t + i.1) - 1, by
          have h1 := l.2.one_le (t + i.1)
          have hle := hcoord (t + i.1) (Nat.le_add_right t i.1)
          rw [zetaStarCoord_succ] at hle
          dsimp [l] at h1 ⊢
          omega⟩
      have hs_cell : s = cellIdx j m c := by
        dsimp only [cellIdx]
        rw [← hm_eq]
        refine List.ext_getElem (by simp [hs_len, htake_len]; omega) fun i h1 _ ↦ ?_
        by_cases hit : i < t
        · rw [List.getElem_append_left (by rw [htake_len]; exact hit), List.getElem_take]
        · rw [List.getElem_append_right (by rw [htake_len]; omega)]
          simp only [htake_len, List.getElem_ofFn, c]
          dsimp only [s]
          rw [getElem_prefixList]
          have h1_ge := l.2.one_le i
          have hidx : t + (i - t) = i := by omega
          rw [hidx, Nat.sub_add_cancel h1_ge]
      have hw_one : ∀ x ∈ List.ofFn (fun i : Fin (d + 1) ↦ (c i).1 + 1), 1 ≤ x := by
        intro x hx; rcases List.mem_ofFn.mp hx with ⟨_, rfl⟩; omega
      obtain ⟨hcell_adm, hcell_ne⟩ := isAdmissibleIndex_raisedTupleD_append ht j m hw_one
      have hmem : α ∈ zetaStarCell (cellIdx j m c) := by
        refine (mem_zetaStarCell_iff_prefixList_zetaStarSeq hα hcell_adm hcell_ne).mpr ?_
        have hcell_len : (cellIdx j m c).length = (t + d) + 1 := by
          simp [cellIdx, raisedTupleD]; omega
        rw [hcell_len]; exact hs_cell
      exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨c, hmem⟩⟩⟩
    have hj_bound : ∀ j : Fin t,
        (∑' m : Fin t → ℕ, ∑ c : TailBox, volume (zetaStarCell (cellIdx j m c))) ≤
          ENNReal.ofReal (∑' n, twoPcTerm h t d n) := fun j ↦ by
      let pFactor (m : Fin t → ℕ) (n : AntiSeqD ((t + d) + 1)) : ℝ≥0∞ :=
        ∏ i : Fin t, ENNReal.ofReal
          (1 / (((n.1 ⟨i.1, by omega⟩ + 2 : ℕ) : ℝ) ^ (m i + raisedMinExpD j i)))
      let cFactor (c : TailBox) (n : AntiSeqD ((t + d) + 1)) : ℝ≥0∞ :=
        ∏ i : Fin (d + 1), ENNReal.ofReal
          (1 / (((n.1 ⟨t + i.1, by omega⟩ + 2 : ℕ) : ℝ) ^ ((c i).1 + 1)))
      let lastNum (n : AntiSeqD ((t + d) + 1)) : ℝ≥0∞ :=
        ENNReal.ofReal (((n.1 ⟨t + d, by omega⟩ + 2 : ℕ) : ℝ) - 1)
      have hcell_eq : ∀ (m : Fin t → ℕ) (c : TailBox),
          volume (zetaStarCell (cellIdx j m c)) =
            ∑' n : AntiSeqD ((t + d) + 1), lastNum n * pFactor m n * cFactor c n := fun m c ↦ by
        have hw_one : ∀ x ∈ List.ofFn (fun i : Fin (d + 1) ↦ (c i).1 + 1), 1 ≤ x := by
          intro x hx; rcases List.mem_ofFn.mp hx with ⟨_, rfl⟩; omega
        obtain ⟨hadm_s, hne_s⟩ := isAdmissibleIndex_raisedTupleD_append ht j m hw_one
        have hlen_s : (cellIdx j m c).length = t + (d + 1) := by
          simp [cellIdx, raisedTupleD]
        have hlen_s' : (t + d) + 1 = (cellIdx j m c).length := by omega
        rw [volume_zetaStarCell hadm_s hne_s]
        have hsum_s := summable_zetaStarCell_series hadm_s hne_s
        rw [ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (by
          have : (2 : ℝ) ≤ ((n.1 ⟨(cellIdx j m c).length - 1,
              Nat.sub_lt hadm_s.one_le_length zero_lt_one⟩ + 2 : ℕ) : ℝ) := by
            exact_mod_cast Nat.le_add_left 2 _
          linarith) (Finset.prod_nonneg fun _ _ ↦ by positivity)) hsum_s]
        let eqv : AntiSeqD ((t + d) + 1) ≃
            {n : Fin (cellIdx j m c).length → ℕ // Antitone n} :=
          { toFun := fun n ↦ ⟨fun i ↦ n.1 (i.cast hlen_s'.symm), fun _ _ hij ↦ n.2 hij⟩
            invFun := fun n ↦ ⟨fun i ↦ n.1 (i.cast hlen_s'), fun _ _ hij ↦ n.2 hij⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [← eqv.tsum_eq]
        refine tsum_congr fun n ↦ ?_
        rw [ENNReal.ofReal_mul (by
          have : (2 : ℝ) ≤ (((eqv n).1 ⟨(cellIdx j m c).length - 1,
              Nat.sub_lt hadm_s.one_le_length zero_lt_one⟩ + 2 : ℕ) : ℝ) := by
            exact_mod_cast Nat.le_add_left 2 _
          linarith), ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ by positivity, mul_assoc]
        congr 1
        · dsimp only [lastNum, eqv]
          have hlast_idx : (eqv n).1 ⟨(cellIdx j m c).length - 1,
              Nat.sub_lt hadm_s.one_le_length zero_lt_one⟩ = n.1 ⟨t + d, by omega⟩ :=
            congrArg n.1 (Fin.ext (by dsimp; omega))
          exact congrArg (fun k : ℕ ↦ ENNReal.ofReal (((k + 2 : ℕ) : ℝ) - 1)) hlast_idx
        · rw [← (finCongr hlen_s.symm).prod_comp, Fin.prod_univ_add]
          dsimp only [pFactor, cFactor]
          congr 1
          · refine Finset.prod_congr rfl fun i _ ↦ ?_
            have hn_eq : (eqv n).1 ((finCongr hlen_s.symm) (Fin.castAdd (d + 1) i)) =
                n.1 ⟨i.1, by omega⟩ :=
              congrArg n.1 (Fin.ext (by dsimp))
            have hget : (cellIdx j m c)[((finCongr hlen_s.symm) (Fin.castAdd (d + 1) i)).1] =
                m i + raisedMinExpD j i := by
              simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd, cellIdx]
              rw [List.getElem_append_left (by simp [raisedTupleD])]
              simp [raisedTupleD]
            exact congrArg₂ (fun (a b : ℕ) ↦ ENNReal.ofReal (1 / (((a + 2 : ℕ) : ℝ) ^ b)))
              hn_eq hget
          · refine Finset.prod_congr rfl fun i _ ↦ ?_
            have hn_eq : (eqv n).1 ((finCongr hlen_s.symm) (Fin.natAdd t i)) =
                n.1 ⟨t + i.1, by omega⟩ :=
              congrArg n.1 (Fin.ext (by dsimp))
            have hget : (cellIdx j m c)[((finCongr hlen_s.symm) (Fin.natAdd t i)).1] =
                (c i).1 + 1 := by
              simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd, cellIdx]
              rw [List.getElem_append_right (by simp [raisedTupleD])]
              have hlen_rt : (raisedTupleD j m).length = t := by simp [raisedTupleD]
              simp only [hlen_rt, Nat.add_sub_cancel_left]
              rw [List.getElem_ofFn]
            exact congrArg₂ (fun (a b : ℕ) ↦ ENNReal.ofReal (1 / (((a + 2 : ℕ) : ℝ) ^ b)))
              hn_eq hget
      have hcomm :
          (∑' m : Fin t → ℕ, ∑ c : TailBox, volume (zetaStarCell (cellIdx j m c))) =
            ∑' n : AntiSeqD ((t + d) + 1),
              lastNum n * (∑' m : Fin t → ℕ, pFactor m n) *
                (∑ c : TailBox, cFactor c n) := by
        simp_rw [hcell_eq]
        have hstep1 : ∀ m : Fin t → ℕ,
            (∑ c : TailBox, ∑' n, lastNum n * pFactor m n * cFactor c n) =
              ∑' n, lastNum n * pFactor m n * ∑ c : TailBox, cFactor c n := fun m ↦ by
          rw [ennreal_sum_tsum]
          exact tsum_congr fun n ↦ (Finset.mul_sum _ _ _).symm
        simp_rw [hstep1]
        rw [tsum_comm]
        refine tsum_congr fun n ↦ ?_
        have hpull : ∀ m : Fin t → ℕ,
            lastNum n * pFactor m n * (∑ c : TailBox, cFactor c n) =
              (lastNum n * ∑ c : TailBox, cFactor c n) * pFactor m n := fun _ ↦ by ring
        simp_rw [hpull, ENNReal.tsum_mul_left]
        ring
      rw [hcomm, ENNReal.ofReal_tsum_of_nonneg (twoPcTerm_nonneg hh ht d)
        (summable_twoPcTerm hh ht d)]
      refine tsum_le_tsum fun n ↦ ?_
      have hc_sum : lastNum n * (∑ c : TailBox, cFactor c n) =
          ENNReal.ofReal
            ((∏ k : Fin d,
              (1 - (1 / ((n.1 ⟨t + k.1, by omega⟩ + 2 : ℕ) : ℝ)) ^ h (t + k.1)) /
                ((n.1 ⟨t + k.1, by omega⟩ + 1 : ℕ) : ℝ)) *
            (1 - (1 / ((n.1 ⟨t + d, by omega⟩ + 2 : ℕ) : ℝ)) ^ h (t + d))) := by
        have hprod_sum_c : (∑ c : TailBox, cFactor c n) =
            ∏ i : Fin (d + 1), ∑ a : Fin (M (t + i.1)),
              ENNReal.ofReal
                (1 / (((n.1 ⟨t + i.1, by omega⟩ + 2 : ℕ) : ℝ) ^ (a.1 + 1))) :=
          (Fintype.prod_sum fun (i : Fin (d + 1)) (a : Fin (M (t + i.1))) ↦
            ENNReal.ofReal (1 / (((n.1 ⟨t + i.1, by omega⟩ + 2 : ℕ) : ℝ) ^ (a.1 + 1)))).symm
        rw [hprod_sum_c, Fin.prod_univ_castSucc]
        have hgeom : ∀ i : Fin (d + 1),
            (∑ a : Fin (M (t + i.1)), ENNReal.ofReal
              (1 / (((n.1 ⟨t + i.1, by omega⟩ + 2 : ℕ) : ℝ) ^ (a.1 + 1)))) =
              ENNReal.ofReal
                ((1 - (1 / ((n.1 ⟨t + i.1, by omega⟩ + 2 : ℕ) : ℝ)) ^ h (t + i.1)) /
                  ((n.1 ⟨t + i.1, by omega⟩ + 1 : ℕ) : ℝ)) := fun i ↦ by
          rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity,
            sum_fin_one_div_pow (by exact_mod_cast Nat.le_add_left 2 _)]
          congr 1
          have hsub : ((n.1 ⟨t + i.1, by omega⟩ + 2 : ℕ) : ℝ) - 1 =
              ((n.1 ⟨t + i.1, by omega⟩ + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [hsub]; dsimp [h]; rw [Real.rpow_natCast]
        simp_rw [hgeom]
        rw [← ENNReal.ofReal_prod_of_nonneg fun k _ ↦ div_nonneg
          (one_sub_inv_rpow_bounds
            (x := ((n.1 ⟨t + k.1, by omega⟩ + 2 : ℕ) : ℝ))
            (by exact_mod_cast Nat.le_add_left 2 _)
            (hh _ (by omega))).1 (by positivity)]
        dsimp only [lastNum]
        rw [mul_left_comm, ← ENNReal.ofReal_mul (by
          have : (2 : ℝ) ≤ ((n.1 ⟨t + d, by omega⟩ + 2 : ℕ) : ℝ) := by
            exact_mod_cast Nat.le_add_left 2 _
          linarith)]
        have hcancel : (((n.1 ⟨t + d, by omega⟩ + 2 : ℕ) : ℝ) - 1) *
            ((1 - (1 / ((n.1 ⟨t + (Fin.last d).1, by omega⟩ + 2 : ℕ) : ℝ)) ^
                h (t + (Fin.last d).1)) /
              ((n.1 ⟨t + (Fin.last d).1, by omega⟩ + 1 : ℕ) : ℝ)) =
            1 - (1 / ((n.1 ⟨t + d, by omega⟩ + 2 : ℕ) : ℝ)) ^ h (t + d) := by
          simp only [Fin.val_last]
          have hsub : ((n.1 ⟨t + d, by omega⟩ + 2 : ℕ) : ℝ) - 1 =
              ((n.1 ⟨t + d, by omega⟩ + 1 : ℕ) : ℝ) := by push_cast; ring
          have hpos : ((n.1 ⟨t + d, by omega⟩ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          rw [hsub, mul_div_cancel₀ _ hpos]
        rw [hcancel, ← ENNReal.ofReal_mul (Finset.prod_nonneg fun k _ ↦ div_nonneg
          (one_sub_inv_rpow_bounds
            (x := ((n.1 ⟨t + k.1, by omega⟩ + 2 : ℕ) : ℝ))
            (by exact_mod_cast Nat.le_add_left 2 _)
            (hh _ (by omega))).1 (by positivity))]
        rfl
      have hm_sum : (∑' m : Fin t → ℕ, pFactor m n) ≤
          ENNReal.ofReal
            (1 / (((n.1 0 + 2 : ℕ) : ℝ) *
              (∏ i : Fin t, ((n.1 ⟨i.1, by omega⟩ + 1 : ℕ) : ℝ)) *
              ((n.1 ⟨t - 1, by omega⟩ + 2 : ℕ) : ℝ))) := by
        have hpi_prod : (∑' m : Fin t → ℕ, pFactor m n) =
            ∏ i : Fin t, ∑' a : ℕ, ENNReal.ofReal
              (1 / (((n.1 ⟨i.1, by omega⟩ + 2 : ℕ) : ℝ) ^ (a + raisedMinExpD j i))) :=
          ennreal_tsum_pi_fin_prodD t fun i a ↦ ENNReal.ofReal
            (1 / (((n.1 ⟨i.1, by omega⟩ + 2 : ℕ) : ℝ) ^ (a + raisedMinExpD j i)))
        rw [hpi_prod]
        let i0 : Fin t := ⟨0, by omega⟩
        let bExp : Fin t → ℕ := fun i ↦ (if i = i0 then 1 else 0) + (if i = j then 1 else 0)
        have hmin_eq : ∀ i : Fin t, raisedMinExpD j i = bExp i + 1 := fun i ↦ by
          have h0 : (i = i0) ↔ i.1 = 0 := Fin.ext_iff
          dsimp [raisedMinExpD, bExp]; simp only [h0]; split_ifs <;> omega
        simp_rw [hmin_eq, ennreal_tsum_geom_shiftD]
        rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ by positivity]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsingle : ∀ idx : Fin t,
            (∏ i : Fin t, 1 / (((n.1 ⟨i.1, by omega⟩ + 2 : ℕ) : ℝ) ^
              (if i = idx then 1 else 0))) =
              1 / ((n.1 ⟨idx.1, by omega⟩ + 2 : ℕ) : ℝ) := fun idx ↦ by
          simp_rw [fun i : Fin t ↦ (show 1 / (((n.1 ⟨i.1, by omega⟩ + 2 : ℕ) : ℝ) ^
            (if i = idx then 1 else 0)) =
            if i = idx then 1 / ((n.1 ⟨idx.1, by omega⟩ + 2 : ℕ) : ℝ) else 1
            by split_ifs with hi <;> simp [hi])]
          simp
        have hp1 : ∀ i : Fin t,
            1 / ((((n.1 ⟨i.1, by omega⟩ + 2 : ℕ) : ℝ) ^ bExp i) *
                ((n.1 ⟨i.1, by omega⟩ + 1 : ℕ) : ℝ)) =
              (1 / (((n.1 ⟨i.1, by omega⟩ + 2 : ℕ) : ℝ) ^ (if i = i0 then 1 else 0))) *
                ((1 / (((n.1 ⟨i.1, by omega⟩ + 2 : ℕ) : ℝ) ^ (if i = j then 1 else 0))) *
                  (1 / ((n.1 ⟨i.1, by omega⟩ + 1 : ℕ) : ℝ))) := fun i ↦ by
          dsimp only [bExp]; rw [pow_add, one_div_mul_one_div, one_div_mul_one_div, mul_assoc]
        simp_rw [hp1, Finset.prod_mul_distrib, hsingle i0, hsingle j]
        have hanti : ((n.1 ⟨t - 1, by omega⟩ + 2 : ℕ) : ℝ) ≤
            ((n.1 ⟨j.1, by omega⟩ + 2 : ℕ) : ℝ) := by
          exact_mod_cast Nat.add_le_add_right (n.2 (Fin.mk_le_mk.mpr (by omega))) 2
        have hrew_prod : (∏ i : Fin t, 1 / ((n.1 ⟨i.1, by omega⟩ + 1 : ℕ) : ℝ)) =
            1 / ∏ i : Fin t, ((n.1 ⟨i.1, by omega⟩ + 1 : ℕ) : ℝ) := by
          simp [one_div, Finset.prod_inv_distrib]
        rw [hrew_prod]
        have hi0 : (⟨i0.1, by omega⟩ : Fin ((t + d) + 1)) = 0 := rfl
        rw [hi0, ← mul_assoc, one_div_mul_one_div, one_div_mul_one_div]
        rw [mul_right_comm ((n.1 0 + 2 : ℕ) : ℝ) ((n.1 ⟨j.1, by omega⟩ + 2 : ℕ) : ℝ)]
        gcongr
      calc
        lastNum n * (∑' m : Fin t → ℕ, pFactor m n) * (∑ c : TailBox, cFactor c n) =
            (∑' m : Fin t → ℕ, pFactor m n) * (lastNum n * ∑ c : TailBox, cFactor c n) := by ring
        _ ≤ ENNReal.ofReal
              (1 / (((n.1 0 + 2 : ℕ) : ℝ) *
                (∏ i : Fin t, ((n.1 ⟨i.1, by omega⟩ + 1 : ℕ) : ℝ)) *
                ((n.1 ⟨t - 1, by omega⟩ + 2 : ℕ) : ℝ))) *
            ENNReal.ofReal
              ((∏ k : Fin d,
                (1 - (1 / ((n.1 ⟨t + k.1, by omega⟩ + 2 : ℕ) : ℝ)) ^ h (t + k.1)) /
                  ((n.1 ⟨t + k.1, by omega⟩ + 1 : ℕ) : ℝ)) *
              (1 - (1 / ((n.1 ⟨t + d, by omega⟩ + 2 : ℕ) : ℝ)) ^ h (t + d))) := by
          rw [hc_sum]; gcongr
        _ = ENNReal.ofReal (twoPcTerm h t d n) := by
          rw [← ENNReal.ofReal_mul (by positivity), twoPcTerm_def]
          congr 1; ring
    refine (measure_mono hcov).trans ((measure_iUnion_fintype_le _ _).trans ?_)
    refine (Finset.sum_le_sum fun j _ ↦ (measure_iUnion_le _).trans
      ((tsum_le_tsum fun m ↦ measure_iUnion_fintype_le _ _).trans (hj_bound j))).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg t)]
  have htend_ennreal : Tendsto
      (fun d : ℕ ↦ ENNReal.ofReal ((t : ℝ) * ∑' n, twoPcTerm h t d n))
      atTop (𝓝 0) := by
    have htend_real : Tendsto (fun d : ℕ ↦ (t : ℝ) * ∑' n, twoPcTerm h t d n)
        atTop (𝓝 0) := by
      simpa using (tendsto_tsum_twoPcTerm_zero hh hdiv ht).const_mul (t : ℝ)
    simpa [Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_real
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto htend_ennreal (Eventually.of_forall hbound_d))

/-- **Lemma `\label{div}`** (`Nat.floor` form, `lines 1003–1130`): for $f : \mathbb{N} \to
[1, +\infty)$ with $\sum_{r \ge 1} \frac{1}{2^{f(r)}}$ divergent,
$m\left((1, +\infty) \setminus \{\alpha > 1 \mid \exists^\infty r,\,
\lfloor f(r) \rfloor_+ + 2 \le k_{r+1}(\alpha)\}\right) = 0$. -/
theorem measure_Ioi_diff_frequently_zetaStarCoord_ge_natFloor_eq_zero {f : ℕ → ℝ}
    (hf : ∀ r : ℕ, 1 ≤ r → 1 ≤ f r)
    (hdiv : ¬ Summable (fun r : ℕ ↦ 1 / (2 : ℝ) ^ f (r + 1))) :
    volume (Ioi (1 : ℝ) \
      {α : ℝ | ∃ hα : 1 < α, ∃ᶠ r : ℕ in atTop,
        ⌊f r⌋₊ + 2 ≤ zetaStarCoord α hα (r + 1)}) = 0 := by
  let M : ℕ → ℕ := fun r ↦ ⌊f r⌋₊ + 1
  have hM : ∀ r : ℕ, 1 ≤ r → 1 ≤ M r := fun _ _ ↦ Nat.le_add_left 1 _
  have hdiv_M : ¬ Summable (fun r : ℕ ↦ 1 / (2 : ℝ) ^ (M (r + 1) : ℝ)) := by
    intro hsum_M
    apply hdiv
    refine (hsum_M.mul_left 2).of_nonneg_of_le (fun _ ↦ by positivity) fun r ↦ ?_
    have hf_nn : 0 ≤ f (r + 1) := le_trans zero_le_one (hf (r + 1) (Nat.succ_pos r))
    have hM_le : (M (r + 1) : ℝ) ≤ f (r + 1) + 1 := by
      dsimp [M]; push_cast; linarith [Nat.floor_le hf_nn]
    have hpow_le : (2 : ℝ) ^ (M (r + 1) : ℝ) ≤ 2 * (2 : ℝ) ^ f (r + 1) := by
      calc
        (2 : ℝ) ^ (M (r + 1) : ℝ) ≤ (2 : ℝ) ^ (f (r + 1) + 1) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hM_le
        _ = 2 * (2 : ℝ) ^ f (r + 1) := by rw [Real.rpow_add two_pos, Real.rpow_one, mul_comm]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (M (r + 1) : ℝ) := by positivity
    calc
      1 / (2 : ℝ) ^ f (r + 1) = 2 / (2 * (2 : ℝ) ^ f (r + 1)) := by
        field_simp [(by positivity : (2 : ℝ) ^ f (r + 1) ≠ 0)]
      _ ≤ 2 / (2 : ℝ) ^ (M (r + 1) : ℝ) := div_le_div_of_nonneg_left zero_le_two hpos hpow_le
      _ = 2 * (1 / (2 : ℝ) ^ (M (r + 1) : ℝ)) := by ring
  let Et (k : ℕ) : Set ℝ := {α : ℝ | ∃ hα : 1 < α,
    α < MultipleZeta.multipleZetaStar (2 :: List.replicate ((k + 2) - 1) 1) ∧
      ∀ r ≥ k + 2, zetaStarCoord α hα (r + 1) ≤ M r}
  have hcov : Ioi (1 : ℝ) \
      {α : ℝ | ∃ hα : 1 < α, ∃ᶠ r : ℕ in atTop,
        ⌊f r⌋₊ + 2 ≤ zetaStarCoord α hα (r + 1)} ⊆ ⋃ k : ℕ, Et k := by
    rintro α ⟨hα, hnot⟩
    have hnot_freq : ¬ ∃ᶠ r : ℕ in atTop, M r + 1 ≤ zetaStarCoord α hα (r + 1) := fun hf' ↦
      hnot ⟨hα, hf'⟩
    rw [Filter.not_frequently] at hnot_freq
    obtain ⟨s0, hs0⟩ := Filter.eventually_atTop.mp hnot_freq
    obtain ⟨p, hp⟩ := exists_nat_gt α
    let k := max s0 p
    have hle_mzs := le_multipleZetaStar_two_cons_replicate_one (p := k + 2) (by omega)
    refine mem_iUnion.mpr ⟨k, hα, ?_, fun r hr ↦ ?_⟩
    · have hp_le : (p : ℝ) < ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : p < k + 2)
      exact lt_of_lt_of_le (lt_trans hp hp_le) hle_mzs
    · have hlt := hs0 r (by omega)
      omega
  exact measure_mono_null hcov (measure_iUnion_null_iff.mpr fun k ↦
    volume_bounded_coord_set_eq_zero hM hdiv_M (by omega : 2 ≤ k + 2))

/-- **Lemma `\label{div}`** (`Int.floor` form matching `\lfloor f(r) \rfloor` verbatim, `lines
1003–1017`): for $f : \mathbb{N} \to [1, +\infty)$ with $\sum_{r \ge 1} \frac{1}{2^{f(r)}}$
divergent, $m\left((1, +\infty) \setminus \{\alpha > 1 \mid \exists^\infty r,\,
\lfloor f(r) \rfloor + 2 \le k_{r+1}(\alpha)\}\right) = 0$. -/
theorem measure_Ioi_diff_frequently_zetaStarCoord_ge_eq_zero {f : ℕ → ℝ}
    (hf : ∀ r : ℕ, 1 ≤ r → 1 ≤ f r)
    (hdiv : ¬ Summable (fun r : ℕ ↦ 1 / (2 : ℝ) ^ f (r + 1))) :
    volume (Ioi (1 : ℝ) \
      {α : ℝ | ∃ hα : 1 < α, ∃ᶠ r : ℕ in atTop,
        ⌊f r⌋ + 2 ≤ (zetaStarCoord α hα (r + 1) : ℤ)}) = 0 := by
  have heq : {α : ℝ | ∃ hα : 1 < α, ∃ᶠ r : ℕ in atTop,
        ⌊f r⌋ + 2 ≤ (zetaStarCoord α hα (r + 1) : ℤ)} =
      {α : ℝ | ∃ hα : 1 < α, ∃ᶠ r : ℕ in atTop,
        ⌊f r⌋₊ + 2 ≤ zetaStarCoord α hα (r + 1)} := by
    ext α; simp only [Set.mem_ofPred]
    refine exists_congr fun hα ↦ Filter.frequently_congr ?_
    filter_upwards [eventually_ge_atTop 1] with r hr
    have hf0 : 0 ≤ f r := le_trans zero_le_one (hf r hr)
    rw [← Int.natCast_floor_eq_floor hf0]
    exact_mod_cast Iff.rfl
  rw [heq]
  exact measure_Ioi_diff_frequently_zetaStarCoord_ge_natFloor_eq_zero hf hdiv

/-- Almost-everywhere formulation of **Lemma `\label{div}`** (`lines 1012–1016`): for almost all
$\alpha \in (1, +\infty)$, $k_{r+1}(\alpha) \ge \lfloor f(r) \rfloor + 2$ holds for infinitely many
$r$. -/
theorem ae_Ioi_frequently_zetaStarCoord_ge {f : ℕ → ℝ}
    (hf : ∀ r : ℕ, 1 ≤ r → 1 ≤ f r)
    (hdiv : ¬ Summable (fun r : ℕ ↦ 1 / (2 : ℝ) ^ f (r + 1))) :
    ∀ᵐ α ∂(volume.restrict (Ioi (1 : ℝ))), ∀ hα : 1 < α,
      ∃ᶠ r : ℕ in atTop, ⌊f r⌋ + 2 ≤ (zetaStarCoord α hα (r + 1) : ℤ) := by
  rw [ae_restrict_iff' measurableSet_Ioi, eventually_iff_exists_mem]
  refine ⟨(Ioi (1 : ℝ) \ {α : ℝ | ∃ hα : 1 < α, ∃ᶠ r : ℕ in atTop,
      ⌊f r⌋ + 2 ≤ (zetaStarCoord α hα (r + 1) : ℤ)})ᶜ,
    mem_ae_iff.mpr (by
      rw [compl_compl]
      exact measure_Ioi_diff_frequently_zetaStarCoord_ge_eq_zero hf hdiv),
    fun α hmem _ hα ↦ ?_⟩
  by_contra hnot
  exact hmem ⟨hα, fun ⟨_, hf'⟩ ↦ hnot hf'⟩

end LemmaDiv

/-! ### Divergent Half and Complete Zero-One Law (Theorems `\label{eq01}` and `\label{01}`) -/

section DivergentAndFullZeroOneLaw

/-- **Theorem `\label{01}`(ii)** (`lines 165, 1132–1157`): for $f : \mathbb{N} \to [1, +\infty)$, if
$\sum_{r \ge 1} \frac{1}{2^{f(r)}}$ is divergent, then $m((1, +\infty) \setminus F_f) = 0$. -/
theorem measure_Ioi_diff_zetaStarApproximationSet_eq_zero {f : ℕ → ℝ}
    (hf : ∀ r : ℕ, 1 ≤ r → 1 ≤ f r)
    (hdiv : ¬ Summable (fun r : ℕ ↦ 1 / (2 : ℝ) ^ f (r + 1))) :
    volume (Ioi (1 : ℝ) \ zetaStarApproximationSet f) = 0 := by
  have hsub : Ioi (1 : ℝ) \ zetaStarApproximationSet f ⊆
      Ioi (1 : ℝ) \ {α : ℝ | ∃ hα : 1 < α, ∃ᶠ r : ℕ in atTop,
        ⌊f r⌋₊ + 2 ≤ zetaStarCoord α hα (r + 1)} := by
    refine Set.sdiff_subset_sdiff_right fun α ⟨hα, hfreq⟩ ↦ ?_
    rw [mem_zetaStarApproximationSet_iff]
    refine ⟨hα, ((hfreq.and_eventually (eventually_ge_atTop 1)).mono fun r ⟨hge, hr⟩ ↦ ?_)⟩
    set k := zetaStarSeq α hα
    set s := prefixList k.1 r
    have hs : IsAdmissibleIndex s := by
      have heq : s = prefixList k.1 ((r - 1) + 1) := by simp [s, Nat.sub_add_cancel hr]
      rw [heq]; exact k.2.isAdmissibleIndex_prefixList (r - 1)
    have hs_len : s.length = r := length_prefixList k.1 r
    have hlow : MultipleZeta.multipleZetaStar s < α := by
      have hlt := multipleZetaStar_prefixList_lt_zetaStarCorrespondence k (r - 1)
      rwa [Nat.sub_add_cancel hr, zetaStarCorrespondence_zetaStarSeq hα] at hlt
    let m : ℕ := ⌊f r⌋₊ + 1
    have hhigh : α ≤ MultipleZeta.multipleZetaStar (s ++ [m]) :=
      (add_one_le_zetaStarCoord_succ_iff hα hr (Nat.le_add_left 1 _)).mp hge
    have hdiff_m := multipleZetaStar_append_singleton_sub hs (k := m) (Nat.le_add_left 1 _)
    have habs_le : |α - MultipleZeta.multipleZetaStar s| ≤
        unsignedZetaStarFromAppendReal 2 s (m : ℝ) := by
      rw [abs_of_pos (sub_pos.mpr hlow), unsignedZetaStarFromAppendReal_natCast]
      linarith
    have hstrict : unsignedZetaStarFromAppendReal 2 s (m : ℝ) <
        unsignedZetaStarFromAppendReal 2 s (f r) := by
      refine unsignedZetaStarFromAppendReal_strictAnti hs (hf r hr) ?_
      dsimp [m]; push_cast
      exact Nat.lt_floor_add_one (f r)
    exact ⟨s, hs, hs_len, lt_of_le_of_lt habs_le hstrict⟩
  exact measure_mono_null hsub
    (measure_Ioi_diff_frequently_zetaStarCoord_ge_natFloor_eq_zero hf hdiv)

/-- **Theorem `\label{eq01}`(ii)** (`lines 643, 1132–1157`): for $f : \mathbb{N} \to [1, +\infty)$,
if $\sum_{r \ge 1} \frac{1}{2^{f(r)}}$ is divergent, then
$m\left((1, +\infty) \setminus \bigcap_{s \ge 1} \bigcup_{r \ge s} \mathcal{V}_r(f)\right) = 0$. -/
theorem measure_Ioi_diff_iInter_iUnion_zetaStarApproximationLevel_eq_zero {f : ℕ → ℝ}
    (hf : ∀ r : ℕ, 1 ≤ r → 1 ≤ f r)
    (hdiv : ¬ Summable (fun r : ℕ ↦ 1 / (2 : ℝ) ^ f (r + 1))) :
    volume (Ioi (1 : ℝ) \
      ⋂ (s : ℕ) (_ : 1 ≤ s), ⋃ (r : ℕ) (_ : s ≤ r), zetaStarApproximationLevel f r) = 0 := by
  rw [← zetaStarApproximationSet_eq_biInter_biUnion]
  exact measure_Ioi_diff_zetaStarApproximationSet_eq_zero hf hdiv

/-- **Theorem `\label{01}`** (full Zero-One Law for $F_f$, `lines 159–166`): for every
$f : \mathbb{N} \to [1, +\infty)$, convergence of $\sum_{r \ge 1} \frac{1}{2^{f(r)}}$ implies
$m(F_f) = 0$, and divergence implies $m((1, +\infty) \setminus F_f) = 0$. -/
theorem zero_one_law_zetaStarApproximationSet {f : ℕ → ℝ}
    (hf : ∀ r : ℕ, 1 ≤ r → 1 ≤ f r) :
    (Summable (fun r : ℕ ↦ 1 / (2 : ℝ) ^ f (r + 1)) →
        volume (zetaStarApproximationSet f) = 0) ∧
      (¬ Summable (fun r : ℕ ↦ 1 / (2 : ℝ) ^ f (r + 1)) →
        volume (Ioi (1 : ℝ) \ zetaStarApproximationSet f) = 0) :=
  ⟨measure_zetaStarApproximationSet_eq_zero hf,
    measure_Ioi_diff_zetaStarApproximationSet_eq_zero hf⟩

/-- **Theorem `\label{eq01}`** (full limsup Zero-One Law for $\mathcal{V}_r(f)$,
`lines 641–644`). -/
theorem zero_one_law_zetaStarApproximationLevel {f : ℕ → ℝ}
    (hf : ∀ r : ℕ, 1 ≤ r → 1 ≤ f r) :
    (Summable (fun r : ℕ ↦ 1 / (2 : ℝ) ^ f (r + 1)) →
        volume (⋂ (s : ℕ) (_ : 1 ≤ s), ⋃ (r : ℕ) (_ : s ≤ r),
          zetaStarApproximationLevel f r) = 0) ∧
      (¬ Summable (fun r : ℕ ↦ 1 / (2 : ℝ) ^ f (r + 1)) →
        volume (Ioi (1 : ℝ) \
          ⋂ (s : ℕ) (_ : 1 ≤ s), ⋃ (r : ℕ) (_ : s ≤ r),
            zetaStarApproximationLevel f r) = 0) :=
  ⟨measure_iInter_iUnion_zetaStarApproximationLevel_eq_zero hf,
    measure_Ioi_diff_iInter_iUnion_zetaStarApproximationLevel_eq_zero hf⟩

/-- Measure dichotomy corollary of **Theorem `\label{01}`**: for every $f : \mathbb{N} \to
[1, +\infty)$, either $F_f$ or $(1, +\infty) \setminus F_f$ has Lebesgue measure zero. -/
theorem measure_zetaStarApproximationSet_dichotomy {f : ℕ → ℝ}
    (hf : ∀ r : ℕ, 1 ≤ r → 1 ≤ f r) :
    volume (zetaStarApproximationSet f) = 0 ∨
      volume (Ioi (1 : ℝ) \ zetaStarApproximationSet f) = 0 := by
  by_cases h : Summable (fun r : ℕ ↦ 1 / (2 : ℝ) ^ f (r + 1))
  · exact Or.inl (measure_zetaStarApproximationSet_eq_zero hf h)
  · exact Or.inr (measure_Ioi_diff_zetaStarApproximationSet_eq_zero hf h)

end DivergentAndFullZeroOneLaw

/-! ### Intended-Domain Non-Vacuity Benchmarks -/

section Benchmarks

/-- Convergent intended-domain benchmark ($f(r) = r$): the hypotheses of Theorem `\label{01}`(i) are
jointly satisfied on $f(r) = r$, yielding $m(F_f) = 0$ and $m(B_f) = 0$. -/
theorem measure_zetaStarApproximationSet_id_eq_zero :
    volume (zetaStarApproximationSet (fun r : ℕ ↦ (r : ℝ))) = 0 ∧
      volume (dyadicZetaStarApproximationSet (fun r : ℕ ↦ (r : ℝ))) = 0 := by
  have hf : ∀ r : ℕ, 1 ≤ r → 1 ≤ ((r : ℕ) : ℝ) := fun r hr ↦ by exact_mod_cast hr
  have hconv : Summable (fun r : ℕ ↦ 1 / (2 : ℝ) ^ ((r + 1 : ℕ) : ℝ)) := by
    have hrew : (fun r : ℕ ↦ 1 / (2 : ℝ) ^ ((r + 1 : ℕ) : ℝ)) =
        fun r : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ r := funext fun r ↦ by
      rw [Real.rpow_natCast, pow_succ', ← one_div_mul_one_div, one_div_pow]
    rw [hrew]
    exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
  exact ⟨measure_zetaStarApproximationSet_eq_zero hf hconv,
    measure_dyadicZetaStarApproximationSet_eq_zero hf hconv⟩

/-- Divergent intended-domain benchmark ($f(r) = 1$): the hypotheses of Lemma `\label{2pc}`, Lemma
`\label{div}`, and Theorem `\label{01}`(ii) are jointly satisfied on $f(r) = 1$, yielding
$m((1, +\infty) \setminus F_1) = 0$. -/
theorem measure_Ioi_diff_zetaStarApproximationSet_const_one_eq_zero :
    volume (Ioi (1 : ℝ) \ zetaStarApproximationSet (fun _ : ℕ ↦ (1 : ℝ))) = 0 := by
  have hf : ∀ r : ℕ, 1 ≤ r → (1 : ℝ) ≤ 1 := fun _ _ ↦ le_rfl
  have hdiv : ¬ Summable (fun _ : ℕ ↦ 1 / (2 : ℝ) ^ (1 : ℝ)) := by
    rw [Real.rpow_one]
    exact mt Summable.tendsto_atTop_zero fun ht ↦
      absurd (tendsto_nhds_unique ht tendsto_const_nhds) (by norm_num)
  exact measure_Ioi_diff_zetaStarApproximationSet_eq_zero hf hdiv

end Benchmarks

end Papers.arxiv_2503_23286
