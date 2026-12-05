module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Sobota, "A small remark on
   small-dimensional normed barrelled spaces", arXiv:2511.13355,
   https://arxiv.org/abs/2511.13355. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13355.Defs
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Mixed-Radix Product Measure, Barrelled Dual Lemma, and Dense-Span Main Theorem

This module formalizes the measure-theoretic and functional-analytic core of `arXiv:2511.13355`
(`main-rev-02.tex`):

1. **Mixed-radix product space `IntervalProd I` and uniform product measure
   `intervalProdMeasure hI`**, together with cylinder probabilities and the pushforward
   measure-preserving identification from Lebesgue measure on `[0, 1]` (`[Kec95, Theorem 17.41]`
   for countable discrete finite spaces), avoiding any external megatheorem.
2. **`exists_unbounded_mem_of_barrelledSpace_span`** (`[BS24, Lemma 4.1]`): an unbounded
   sequence of continuous dual functionals on a normed space with a dense barrelled span `span A`
   must be unbounded at some generator `x ∈ A`.
3. **`thm_main_of_daggerPrime_dense`**: given property $(\dagger')$ on `E` and a dense barrelled
   subspace `span A`, `#A ≥ Cardinal.lift covLebesgueNull`.
4. **`thm_main_literal_false`**: explicit counterexample showing that without density of `span A`,
   the literal statement of `thm:main` fails even on `E = ℓ²(ℕ)` and a singleton `A`.

All declarations in this module use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2511_13355

open MeasureTheory Set Filter
open scoped ENNReal Topology Cardinal

universe u

/-! ### 1. Mixed-radix product space and measure -/

/-- The mixed-radix product space `∏ m, {i : ℕ // i ∈ I m}` associated to a partition `I`. -/
abbrev IntervalProd (I : ℕ → Finset ℕ) : Type :=
  ∀ m : ℕ, {i : ℕ // i ∈ I m}

/-- Uniform probability mass function on the `m`-th block `{i : ℕ // i ∈ I m}` of an interval
partition `I`. -/
noncomputable def intervalUniformPMF {I : ℕ → Finset ℕ} (hI : IsIntervalPartition I) (m : ℕ) :
    PMF {i : ℕ // i ∈ I m} :=
  PMF.ofFintype (fun _ : {i : ℕ // i ∈ I m} ↦ ((I m).card : ℝ≥0∞)⁻¹) (by
    have hpos : 0 < (I m).card := card_pos_of_isIntervalPartition hI m
    have hne0 : ((I m).card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    have hnetop : ((I m).card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel hne0 hnetop)

/-- Unfolding lemma for `intervalUniformPMF` evaluation. -/
@[simp]
theorem intervalUniformPMF_apply {I : ℕ → Finset ℕ} (hI : IsIntervalPartition I) (m : ℕ)
    (x : {i : ℕ // i ∈ I m}) :
    intervalUniformPMF hI m x = ((I m).card : ℝ≥0∞)⁻¹ := by
  simp [intervalUniformPMF]

/-- Product probability measure `P` on `IntervalProd I` with uniform marginals on each block. -/
noncomputable def intervalProdMeasure {I : ℕ → Finset ℕ} (hI : IsIntervalPartition I) :
    Measure (IntervalProd I) :=
  Measure.infinitePi fun m ↦ (intervalUniformPMF hI m).toMeasure

private theorem intervalUniformPMF_toMeasure_apply {I : ℕ → Finset ℕ} (hI : IsIntervalPartition I)
    (m : ℕ) (S : Set {i : ℕ // i ∈ I m}) [DecidablePred (· ∈ S)] :
    (intervalUniformPMF hI m).toMeasure S =
      ((Finset.univ.filter fun x : {i : ℕ // i ∈ I m} ↦ x ∈ S).card : ℝ≥0∞) /
        ((I m).card : ℝ≥0∞) := by
  have hS : MeasurableSet S := (Set.to_countable S).measurableSet
  rw [PMF.toMeasure_apply _ hS,
    tsum_eq_sum (s := Finset.univ) (fun x hx ↦ absurd (Finset.mem_univ x) hx)]
  have hsum :
      ∑ x : {i : ℕ // i ∈ I m}, S.indicator (intervalUniformPMF hI m) x =
        ∑ _x ∈ Finset.univ.filter (fun x : {i : ℕ // i ∈ I m} ↦ x ∈ S),
          ((I m).card : ℝ≥0∞)⁻¹ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs with hx <;> simp [hx]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Single-coordinate cylinder probability under `intervalProdMeasure`. -/
theorem intervalProdMeasure_cylinder_singleton {I : ℕ → Finset ℕ} (hI : IsIntervalPartition I)
    (m : ℕ) (S : Finset {i : ℕ // i ∈ I m}) :
    intervalProdMeasure hI {f | f m ∈ S} = (S.card : ℝ≥0∞) / ((I m).card : ℝ≥0∞) := by
  classical
  let T : (j : ℕ) → Set {i : ℕ // i ∈ I j} :=
    fun j ↦ if h : j = m then h ▸ (S : Set {i : ℕ // i ∈ I m}) else Set.univ
  have hset : {f : IntervalProd I | f m ∈ S} = Set.pi ({m} : Finset ℕ) T := by
    ext f; simp [T]
  rw [hset, intervalProdMeasure,
    Measure.infinitePi_pi _ (fun j _ ↦ (Set.to_countable _).measurableSet),
    Finset.prod_singleton]
  have hTm : T m = (S : Set {i : ℕ // i ∈ I m}) := by simp [T]
  rw [hTm, intervalUniformPMF_toMeasure_apply hI m (S : Set {i : ℕ // i ∈ I m})]
  refine congrArg (fun n : ℕ ↦ (n : ℝ≥0∞) / ((I m).card : ℝ≥0∞)) (congrArg Finset.card ?_)
  ext x; simp

private noncomputable def blockEquiv (I : ℕ → Finset ℕ) (m : ℕ) :
    {i : ℕ // i ∈ I m} ≃ Fin (I m).card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe (I m))

private def radixProd (I : ℕ → Finset ℕ) (n : ℕ) : ℕ :=
  ∏ j ∈ Finset.range n, (I j).card

private theorem radixProd_pos {I : ℕ → Finset ℕ} (hI : IsIntervalPartition I) (n : ℕ) :
    0 < radixProd I n :=
  Finset.prod_pos fun j _ ↦ card_pos_of_isIntervalPartition hI j

private noncomputable def mixedRadixMap {I : ℕ → Finset ℕ} (hI : IsIntervalPartition I)
    (t : ℝ) (m : ℕ) : {i : ℕ // i ∈ I m} :=
  (blockEquiv I m).symm
    ⟨if 0 ≤ t ∧ t < 1 then ⌊t * (radixProd I (m + 1) : ℝ)⌋₊ % (I m).card else 0, by
      split_ifs <;> [exact Nat.mod_lt _ (card_pos_of_isIntervalPartition hI m);
        exact card_pos_of_isIntervalPartition hI m]⟩

private theorem measurable_mixedRadixMap {I : ℕ → Finset ℕ} (hI : IsIntervalPartition I) :
    Measurable (mixedRadixMap hI) := by
  rw [measurable_pi_iff]
  intro m
  have hfin : Measurable (fun t : ℝ ↦
      (if 0 ≤ t ∧ t < 1 then ⌊t * (radixProd I (m + 1) : ℝ)⌋₊ % (I m).card else 0 : ℕ)) :=
    Measurable.ite (measurableSet_Ico (a := (0 : ℝ)) (b := 1))
      ((measurable_of_countable (fun n : ℕ ↦ n % (I m).card)).comp
        (Nat.floor_mono.measurable.comp (measurable_id.mul_const _)))
      measurable_const
  let f : ℝ → Fin (I m).card := fun t ↦
    ⟨if 0 ≤ t ∧ t < 1 then ⌊t * (radixProd I (m + 1) : ℝ)⌋₊ % (I m).card else 0, by
      split_ifs <;> [exact Nat.mod_lt _ (card_pos_of_isIntervalPartition hI m);
        exact card_pos_of_isIntervalPartition hI m]⟩
  have hcoord : Measurable f := by
    intro s _
    have heq : f ⁻¹' s = (fun t : ℝ ↦ (f t).1) ⁻¹' (Fin.val '' s) := by
      ext t
      exact ⟨fun h ↦ ⟨f t, h, rfl⟩, fun ⟨_, hx, hval⟩ ↦ show f t ∈ s from Fin.ext hval ▸ hx⟩
    rw [heq]
    exact hfin (Set.to_countable _).measurableSet
  exact (measurable_of_countable (blockEquiv I m).symm).comp hcoord

private def mixedIdx {I : ℕ → Finset ℕ} :
    ∀ (n : ℕ), (∀ j : Fin n, Fin (I j.1).card) → ℕ
  | 0, _ => 0
  | n + 1, a => mixedIdx n (fun j : Fin n ↦ a j.castSucc) * (I n).card + (a (Fin.last n)).1

private theorem mixedIdx_lt_radixProd {I : ℕ → Finset ℕ} (hI : IsIntervalPartition I) :
    ∀ (n : ℕ) (a : ∀ j : Fin n, Fin (I j.1).card), mixedIdx n a < radixProd I n
  | 0, _ => by simp [mixedIdx, radixProd]
  | n + 1, a => by
      have hprev := mixedIdx_lt_radixProd hI n (fun j : Fin n ↦ a j.castSucc)
      have hlast : (a (Fin.last n)).1 < (I n).card := (a (Fin.last n)).2
      rw [mixedIdx, radixProd, Finset.prod_range_succ]
      calc mixedIdx n (fun j : Fin n ↦ a j.castSucc) * (I n).card + (a (Fin.last n)).1
          < mixedIdx n (fun j : Fin n ↦ a j.castSucc) * (I n).card + (I n).card := by omega
        _ = (mixedIdx n (fun j : Fin n ↦ a j.castSucc) + 1) * (I n).card := by ring
        _ ≤ (∏ j ∈ Finset.range n, (I j).card) * (I n).card := Nat.mul_le_mul_right _ hprev

private theorem nat_floor_mul_div_eq {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 0 < d) :
    ⌊x * (d : ℝ)⌋₊ / d = ⌊x⌋₊ := by
  have hlo : ⌊x⌋₊ * d ≤ ⌊x * (d : ℝ)⌋₊ := Nat.le_floor (by
    push_cast; exact mul_le_mul_of_nonneg_right (Nat.floor_le hx) (Nat.cast_nonneg d))
  have hhi : ⌊x * (d : ℝ)⌋₊ < (⌊x⌋₊ + 1) * d :=
    (Nat.floor_lt' (Nat.mul_ne_zero (Nat.succ_ne_zero _) hd.ne')).mpr (by
      push_cast; exact mul_lt_mul_of_pos_right (Nat.lt_floor_add_one x) (Nat.cast_pos.mpr hd))
  have hdiv_lo : ⌊x⌋₊ ≤ ⌊x * (d : ℝ)⌋₊ / d := (Nat.le_div_iff_mul_le hd).mpr hlo
  have hdiv_hi : ⌊x * (d : ℝ)⌋₊ / d < ⌊x⌋₊ + 1 := (Nat.div_lt_iff_lt_mul hd).mpr hhi
  omega

private theorem forall_mod_iff_floor_eq {I : ℕ → Finset ℕ} (hI : IsIntervalPartition I)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∀ (n : ℕ) (a : ∀ j : Fin n, Fin (I j.1).card),
      (∀ j : Fin n, ⌊t * (radixProd I (j.1 + 1) : ℝ)⌋₊ % (I j.1).card = (a j).1) ↔
        ⌊t * (radixProd I n : ℝ)⌋₊ = mixedIdx n a
  | 0, a => by
      have hfl : ⌊t * (radixProd I 0 : ℝ)⌋₊ = 0 := by simp [radixProd, Nat.floor_eq_zero, ht1]
      simp [mixedIdx, hfl]
  | n + 1, a => by
      have ih := forall_mod_iff_floor_eq hI ht0 ht1 n (fun j : Fin n ↦ a j.castSucc)
      have hsplit :
          (∀ j : Fin (n + 1), ⌊t * (radixProd I (j.1 + 1) : ℝ)⌋₊ % (I j.1).card = (a j).1) ↔
            (∀ j : Fin n, ⌊t * (radixProd I (j.1 + 1) : ℝ)⌋₊ % (I j.1).card =
                (a j.castSucc).1) ∧
              ⌊t * (radixProd I (n + 1) : ℝ)⌋₊ % (I n).card = (a (Fin.last n)).1 := by
        rw [Fin.forall_fin_succ']; rfl
      rw [hsplit, ih, mixedIdx]
      set q := ⌊t * (radixProd I (n + 1) : ℝ)⌋₊
      have hd : 0 < (I n).card := card_pos_of_isIntervalPartition hI n
      have hdiv : q / (I n).card = ⌊t * (radixProd I n : ℝ)⌋₊ := by
        have h := nat_floor_mul_div_eq (mul_nonneg ht0 (Nat.cast_nonneg (radixProd I n))) hd
        simpa [q, radixProd, Finset.prod_range_succ, Nat.cast_mul, mul_assoc] using h
      have hdm : (I n).card * (q / (I n).card) + q % (I n).card = q :=
        Nat.div_add_mod q (I n).card
      have hlt : (a (Fin.last n)).1 < (I n).card := (a (Fin.last n)).2
      exact ⟨fun ⟨h1, h2⟩ ↦ by rw [← hdm, hdiv, h1, h2, mul_comm], fun hq ↦
        ⟨by rw [← hdiv, hq, mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt hlt, add_zero],
         by rw [hq, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]⟩⟩

private theorem forall_mod_iff_mem_Ico {I : ℕ → Finset ℕ} (hI : IsIntervalPartition I)
    (n : ℕ) (a : ∀ j : Fin n, Fin (I j.1).card) (t : ℝ) :
    (t ∈ Set.Ico (0 : ℝ) 1 ∧
      ∀ j : Fin n, ⌊t * (radixProd I (j.1 + 1) : ℝ)⌋₊ % (I j.1).card = (a j).1) ↔
      t ∈ Set.Ico ((mixedIdx n a : ℝ) / (radixProd I n : ℝ))
        (((mixedIdx n a + 1 : ℕ) : ℝ) / (radixProd I n : ℝ)) := by
  have hPpos : (0 : ℝ) < (radixProd I n : ℝ) := Nat.cast_pos.mpr (radixProd_pos hI n)
  have hk_le : ((mixedIdx n a + 1 : ℕ) : ℝ) / (radixProd I n : ℝ) ≤ 1 := by
    rw [div_le_one hPpos]; exact_mod_cast Nat.succ_le_of_lt (mixedIdx_lt_radixProd hI n a)
  have hk_nonneg : (0 : ℝ) ≤ (mixedIdx n a : ℝ) / (radixProd I n : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hPpos.le
  constructor
  · rintro ⟨⟨ht0, ht1⟩, hmod⟩
    have hbounds := (Nat.floor_eq_iff (mul_nonneg ht0 hPpos.le)).mp
      ((forall_mod_iff_floor_eq hI ht0 ht1 n a).mp hmod)
    exact ⟨(div_le_iff₀ hPpos).mpr hbounds.1, (lt_div_iff₀ hPpos).mpr (by simpa using hbounds.2)⟩
  · intro ht
    have ht0 : 0 ≤ t := hk_nonneg.trans ht.1
    refine ⟨⟨ht0, lt_of_lt_of_le ht.2 hk_le⟩, (forall_mod_iff_floor_eq hI ht0
      (lt_of_lt_of_le ht.2 hk_le) n a).mpr ?_⟩
    rw [Nat.floor_eq_iff (mul_nonneg ht0 hPpos.le)]
    exact ⟨(div_le_iff₀ hPpos).mp ht.1, by simpa using (lt_div_iff₀ hPpos).mp ht.2⟩

private theorem volume_map_mixedRadixMap_eq {I : ℕ → Finset ℕ} (hI : IsIntervalPartition I) :
    (MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1)).map (mixedRadixMap hI) =
      intervalProdMeasure hI := by
  classical
  refine Measure.eq_infinitePi (fun m ↦ (intervalUniformPMF hI m).toMeasure) fun s T _ ↦ ?_
  let N : ℕ := s.sup id + 1
  have hsN : ∀ m ∈ s, m < N := fun m hm ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hm)
  let FinSetT : ∀ m : ℕ, Finset (Fin (I m).card) :=
    fun m ↦ Finset.univ.filter fun x ↦ (blockEquiv I m).symm x ∈ T m
  let F : Finset (∀ j : Fin N, Fin (I j.1).card) :=
    Fintype.piFinset fun j : Fin N ↦ if j.1 ∈ s then FinSetT j.1 else Finset.univ
  let Icell : (∀ j : Fin N, Fin (I j.1).card) → Set ℝ := fun a ↦
    Set.Ico ((mixedIdx N a : ℝ) / (radixProd I N : ℝ))
      (((mixedIdx N a + 1 : ℕ) : ℝ) / (radixProd I N : ℝ))
  have hpre :
      (mixedRadixMap hI) ⁻¹' ((s : Set ℕ).pi T) ∩ Set.Ico (0 : ℝ) 1 = ⋃ a ∈ F, Icell a := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_iUnion,
      exists_prop]
    constructor
    · rintro ⟨htT, htIco⟩
      let a : ∀ j : Fin N, Fin (I j.1).card :=
        fun j ↦ blockEquiv I j.1 (mixedRadixMap hI t j.1)
      have haF : a ∈ F := by
        rw [Fintype.mem_piFinset]
        intro j
        split_ifs with hj
        · simpa [FinSetT, a] using htT j.1 hj
        · exact Finset.mem_univ _
      refine ⟨a, haF, (forall_mod_iff_mem_Ico hI N a t).mp ⟨htIco, fun j ↦ ?_⟩⟩
      have hcomp : a j = ⟨⌊t * (radixProd I (j.1 + 1) : ℝ)⌋₊ % (I j.1).card,
          Nat.mod_lt _ (card_pos_of_isIntervalPartition hI j.1)⟩ := by
        simp [a, mixedRadixMap, htIco.1, htIco.2]
      simpa using congrArg Fin.val hcomp.symm
    · rintro ⟨a, haF, htCell⟩
      obtain ⟨htIco, hmod⟩ := (forall_mod_iff_mem_Ico hI N a t).mpr htCell
      refine ⟨fun m hm ↦ ?_, htIco⟩
      let j : Fin N := ⟨m, hsN m hm⟩
      have hbm : blockEquiv I m (mixedRadixMap hI t m) = a j := by
        apply Fin.ext
        simpa [mixedRadixMap, htIco.1, htIco.2] using hmod j
      have haj : a j ∈ FinSetT m := by
        simpa [j, hm] using Fintype.mem_piFinset.mp haF j
      have hsymm : mixedRadixMap hI t m = (blockEquiv I m).symm (a j) :=
        (Equiv.eq_symm_apply (blockEquiv I m)).mpr hbm
      rw [hsymm]
      exact (Finset.mem_filter.mp haj).2
  have hdisj : Set.PairwiseDisjoint (F : Set (∀ j : Fin N, Fin (I j.1).card)) Icell := by
    intro a _ b _ hab
    rw [Function.onFun, Set.disjoint_left]
    intro t hta htb
    apply hab
    funext j
    exact Fin.ext (((forall_mod_iff_mem_Ico hI N a t).mpr hta).2 j |>.symm.trans
      (((forall_mod_iff_mem_Ico hI N b t).mpr htb).2 j))
  have hcell_vol : ∀ a : ∀ j : Fin N, Fin (I j.1).card,
      MeasureTheory.volume (Icell a) = (radixProd I N : ℝ≥0∞)⁻¹ := by
    intro a
    have hPpos : (0 : ℝ) < (radixProd I N : ℝ) := Nat.cast_pos.mpr (radixProd_pos hI N)
    rw [Real.volume_Ico]
    have hdiff : ((mixedIdx N a + 1 : ℕ) : ℝ) / (radixProd I N : ℝ) -
        (mixedIdx N a : ℝ) / (radixProd I N : ℝ) = ((radixProd I N : ℝ))⁻¹ := by
      push_cast; ring
    rw [hdiff, ENNReal.ofReal_inv_of_pos hPpos, ENNReal.ofReal_natCast]
  have hmap :
      ((MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1)).map (mixedRadixMap hI))
          ((s : Set ℕ).pi T) =
        (F.card : ℝ≥0∞) / (radixProd I N : ℝ≥0∞) := by
    rw [Measure.map_apply (measurable_mixedRadixMap hI)
        (MeasurableSet.pi s.countable_toSet fun _ _ ↦ (Set.to_countable _).measurableSet),
      Measure.restrict_apply' measurableSet_Ico, hpre,
      MeasureTheory.measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ico)]
    simp_rw [hcell_vol]
    rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [hmap]
  let c : ℕ → ℝ≥0∞ :=
    fun m ↦ if m ∈ s then ((FinSetT m).card : ℝ≥0∞) / ((I m).card : ℝ≥0∞) else 1
  have hFprod : (F.card : ℝ≥0∞) = (∏ j : Fin N, c j.1) * (radixProd I N : ℝ≥0∞) := by
    have hFcard : (F.card : ℝ≥0∞) =
        ∏ j : Fin N, ((if j.1 ∈ s then (FinSetT j.1).card else (I j.1).card) : ℝ≥0∞) := by
      rw [Fintype.card_piFinset]; push_cast
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    have hrad : (radixProd I N : ℝ≥0∞) = ∏ j : Fin N, ((I j.1).card : ℝ≥0∞) := by
      rw [radixProd, Nat.cast_prod, Fin.prod_univ_eq_prod_range (fun j ↦ ((I j).card : ℝ≥0∞))]
    rw [hFcard, hrad, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp only [c]
    split_ifs with hj
    · have hd0 : ((I j.1).card : ℝ≥0∞) ≠ 0 :=
        Nat.cast_ne_zero.mpr (card_pos_of_isIntervalPartition hI j.1).ne'
      exact (ENNReal.div_mul_cancel hd0 (ENNReal.natCast_ne_top _)).symm
    · simp
  have hP0 : (radixProd I N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (radixProd_pos hI N).ne'
  rw [hFprod, div_eq_mul_inv, mul_assoc, ENNReal.mul_inv_cancel hP0 (ENNReal.natCast_ne_top _),
    mul_one, Fin.prod_univ_eq_prod_range (f := c),
    ← Finset.prod_subset (fun m hm ↦ Finset.mem_range.mpr (hsN m hm))
      (fun m _ hm ↦ by simp [c, hm])]
  refine Finset.prod_congr rfl fun m hm ↦ ?_
  simp only [c, hm, ↓reduceIte, intervalUniformPMF_toMeasure_apply]
  congr 2
  refine Finset.card_bij (fun x _ ↦ (blockEquiv I m).symm x)
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ _ _ hxy ↦ (blockEquiv I m).symm.injective hxy) ?_
  intro y hy
  exact ⟨blockEquiv I m y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using
    (Finset.mem_filter.mp hy).2⟩, by simp⟩

/-- Any family of fewer than `covLebesgueNull` many `intervalProdMeasure hI`-null sets in
`IntervalProd I` leaves some point uncovered. -/
theorem exists_notMem_iUnion_of_intervalProdMeasure_eq_zero {I : ℕ → Finset ℕ}
    (hI : IsIntervalPartition I) {α : Type u} {N : α → Set (IntervalProd I)}
    (hnull : ∀ x, intervalProdMeasure hI (N x) = 0)
    (hlt : #α < Cardinal.lift.{u, 0} covLebesgueNull) :
    ∃ g : IntervalProd I, g ∉ ⋃ x, N x := by
  have hM : ∀ x : α, ∃ M : Set (IntervalProd I),
      N x ⊆ M ∧ MeasurableSet M ∧ intervalProdMeasure hI M = 0 :=
    fun x ↦ exists_measurable_superset_of_null (hnull x)
  choose M hNM hMm hM0 using hM
  let B : α → Set ℝ := fun x ↦ (mixedRadixMap hI) ⁻¹' (M x) ∩ Set.Icc (0 : ℝ) 1
  have hB : ∀ x : α, MeasureTheory.volume (B x) = 0 := by
    intro x
    have h1 : MeasureTheory.volume (B x) =
        (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) ((mixedRadixMap hI) ⁻¹' (M x)) := by
      rw [Measure.restrict_apply' measurableSet_Icc]
    rw [h1, ← MeasureTheory.restrict_Ico_eq_restrict_Icc,
      ← Measure.map_apply (measurable_mixedRadixMap hI) (hMm x),
      volume_map_mixedRadixMap_eq hI]
    exact hM0 x
  obtain ⟨t, htIcc, htnot⟩ :=
    PaperLib.Cardinal.exists_notMem_iUnion_Icc_of_card_lt_covLebesgueNull hB hlt
  refine ⟨mixedRadixMap hI t, ?_⟩
  rw [Set.mem_iUnion]
  rintro ⟨x, hx⟩
  exact htnot (Set.mem_iUnion.mpr ⟨x, hNM x hx, htIcc⟩)

/-! ### 2. Barrelled dual-sequence lemma (`[BS24, Lemma 4.1]`) -/

/-- If a sequence of continuous linear functionals on `E` is unbounded in operator norm while
`Submodule.span 𝕜 A` is barrelled and dense in `E`, then the sequence is pointwise unbounded on
some element `x ∈ A`. -/
theorem exists_unbounded_mem_of_barrelledSpace_span {𝕜 : Type*} {E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (A : Set E)
    (hb : BarrelledSpace 𝕜 (Submodule.span 𝕜 A))
    (hd : Dense (Submodule.span 𝕜 A : Set E)) (y : ℕ → StrongDual 𝕜 E)
    (hsup : ¬ BddAbove (Set.range fun m ↦ ‖y m‖)) :
    ∃ x ∈ A, ¬ BddAbove (Set.range fun m ↦ ‖y m x‖) := by
  by_contra! hbdd
  have hspan : ∀ z ∈ Submodule.span 𝕜 A, BddAbove (Set.range fun m ↦ ‖y m z‖) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx => exact hbdd x hx
    | zero => exact ⟨0, by rintro _ ⟨m, rfl⟩; simp⟩
    | add u v _ _ hu hv =>
        obtain ⟨C₁, hC₁⟩ := hu
        obtain ⟨C₂, hC₂⟩ := hv
        refine ⟨C₁ + C₂, ?_⟩
        rintro _ ⟨m, rfl⟩
        calc ‖y m (u + v)‖ = ‖y m u + y m v‖ := by rw [map_add]
          _ ≤ ‖y m u‖ + ‖y m v‖ := norm_add_le _ _
          _ ≤ C₁ + C₂ := add_le_add (hC₁ ⟨m, rfl⟩) (hC₂ ⟨m, rfl⟩)
    | smul c u _ hu =>
        obtain ⟨C, hC⟩ := hu
        refine ⟨‖c‖ * C, ?_⟩
        rintro _ ⟨m, rfl⟩
        calc ‖y m (c • u)‖ = ‖c • y m u‖ := by rw [map_smul]
          _ = ‖c‖ * ‖y m u‖ := norm_smul c _
          _ ≤ ‖c‖ * C := mul_le_mul_of_nonneg_left (hC ⟨m, rfl⟩) (norm_nonneg c)
  let S := Submodule.span 𝕜 A
  let p : ℕ → Seminorm 𝕜 S := fun m ↦ (normSeminorm 𝕜 𝕜).comp ((y m).toLinearMap.comp S.subtype)
  have hp_cont : ∀ m : ℕ, Continuous (p m) := fun m ↦
    continuous_norm.comp ((y m).continuous.comp continuous_subtype_val)
  have hp_bdd : BddAbove (Set.range p) := by
    rw [Seminorm.bddAbove_range_iff]
    intro z
    exact hspan z.1 z.2
  let q : Seminorm 𝕜 S := ⨆ m : ℕ, p m
  have hq_cont : Continuous q := by
    simpa only [q, Seminorm.coe_iSup_eq hp_bdd] using Seminorm.continuous_iSup p hp_cont hp_bdd
  obtain ⟨C, _, hC⟩ := Seminorm.bound_of_continuous_normedSpace q hq_cont
  have hbound_span : ∀ m : ℕ, ∀ z ∈ Submodule.span 𝕜 A, ‖y m z‖ ≤ C * ‖z‖ :=
    fun m z hz ↦ (le_ciSup hp_bdd m ⟨z, hz⟩).trans (hC ⟨z, hz⟩)
  have hbound_all : ∀ m : ℕ, ∀ x : E, ‖y m x‖ ≤ C * ‖x‖ := by
    intro m x
    have hclosed : IsClosed {u : E | ‖y m u‖ ≤ C * ‖u‖} :=
      isClosed_le (continuous_norm.comp (y m).continuous) (continuous_const.mul continuous_norm)
    exact hclosed.closure_subset_iff.mpr (fun z hz ↦ hbound_span m z hz) (hd x)
  apply hsup
  refine ⟨max C 0, ?_⟩
  rintro _ ⟨m, rfl⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (le_max_right C 0) fun x ↦ ?_
  exact (hbound_all m x).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg x))

/-! ### 3. Main theorem under dense span (`thm:main`) -/

private theorem intervalProdMeasure_unbdd_eq_zero {𝕜 : Type*} {E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {I : ℕ → Finset ℕ} (hI : IsIntervalPartition I)
    {eStar : ℕ → StrongDual 𝕜 E}
    (hsumm : ∀ e : E, ‖e‖ = 1 →
      Summable fun m : ℕ ↦
        (((I m).filter fun i ↦ (1 : ℝ) / ((m : ℝ) + 1) ≤ ‖eStar i e‖).card : ℝ) /
          ((I m).card : ℝ))
    (x : E) :
    intervalProdMeasure hI
      {f : IntervalProd I |
        ¬ BddAbove (Set.range fun m : ℕ ↦ ‖((((m : ℝ) + 1 : ℝ) : 𝕜) • eStar (f m).1) x‖)} =
      0 := by
  let y : IntervalProd I → ℕ → StrongDual 𝕜 E :=
    fun f m ↦ (((m : ℝ) + 1 : ℝ) : 𝕜) • eStar (f m).1
  by_cases hx0 : x = 0
  · have hEmpty : {f : IntervalProd I | ¬ BddAbove (Set.range fun m : ℕ ↦ ‖y f m x‖)} = ∅ := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      exact ⟨0, by rintro _ ⟨m, rfl⟩; simp [hx0]⟩
    change intervalProdMeasure hI
      {f : IntervalProd I | ¬ BddAbove (Set.range fun m : ℕ ↦ ‖y f m x‖)} = 0
    rw [hEmpty, measure_empty]
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let e : E := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
    have he1 : ‖e‖ = 1 := by
      dsimp only [e]
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hxpos),
        inv_mul_cancel₀ hxpos.ne']
    let a : ℕ → ℝ := fun m ↦
      (((I m).filter fun i ↦ (1 : ℝ) / ((m : ℝ) + 1) ≤ ‖eStar i e‖).card : ℝ) /
        ((I m).card : ℝ)
    let EM : ℕ → Set (IntervalProd I) :=
      fun m ↦ {f : IntervalProd I | (1 : ℝ) / ((m : ℝ) + 1) ≤ ‖eStar (f m).1 e‖}
    have hEM_meas : ∀ m : ℕ, intervalProdMeasure hI (EM m) = ENNReal.ofReal (a m) := by
      intro m
      let S : Finset {i : ℕ // i ∈ I m} :=
        Finset.univ.filter fun i ↦ (1 : ℝ) / ((m : ℝ) + 1) ≤ ‖eStar i.1 e‖
      have hEM_eq : EM m = {f : IntervalProd I | f m ∈ S} := by ext f; simp [EM, S]
      rw [hEM_eq, intervalProdMeasure_cylinder_singleton hI m S]
      have hScard : S.card =
          ((I m).filter fun i ↦ (1 : ℝ) / ((m : ℝ) + 1) ≤ ‖eStar i e‖).card :=
        Finset.card_bij (fun i _ ↦ i.1)
          (fun i hi ↦ Finset.mem_filter.mpr ⟨i.2, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ _ _ hij ↦ Subtype.ext hij)
          (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, rfl⟩)
      rw [hScard]
      dsimp only [a]
      rw [ENNReal.ofReal_div_of_pos (card_cast_pos_of_isIntervalPartition hI m),
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    have hN_sub : ∀ M : ℕ,
        {f : IntervalProd I | ¬ BddAbove (Set.range fun m : ℕ ↦ ‖y f m x‖)} ⊆
          ⋃ k : ℕ, EM (k + M) := by
      intro M f hf
      let bound := max (∑ k ∈ Finset.range M, ‖y f k x‖) ‖x‖
      have hnot_bd : ¬ (∀ m : ℕ, ‖y f m x‖ ≤ bound) := fun hle ↦
        hf ⟨bound, by rintro _ ⟨m, rfl⟩; exact hle m⟩
      push Not at hnot_bd
      obtain ⟨m, hm_gt⟩ := hnot_bd
      have hm_ge : M ≤ m := by
        by_contra! hm_lt
        have hle_sum : ‖y f m x‖ ≤ ∑ k ∈ Finset.range M, ‖y f k x‖ :=
          Finset.single_le_sum (f := fun k ↦ ‖y f k x‖) (fun k _ ↦ norm_nonneg _)
            (Finset.mem_range.mpr hm_lt)
        linarith [le_max_left (∑ k ∈ Finset.range M, ‖y f k x‖) ‖x‖]
      have hm_norm : ‖x‖ ≤ ‖y f m x‖ :=
        (le_max_right (∑ k ∈ Finset.range M, ‖y f k x‖) ‖x‖).trans hm_gt.le
      have hval : ‖y f m x‖ = ((m : ℝ) + 1) * ‖x‖ * ‖eStar (f m).1 e‖ := by
        have hx_eq : x = ((‖x‖ : ℝ) : 𝕜) • e := by
          dsimp only [e]
          rw [smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hxpos.ne',
            RCLike.ofReal_one, one_smul]
        conv_lhs => rw [hx_eq]
        dsimp only [y]
        rw [smul_apply, map_smul, norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal,
          abs_of_pos (by positivity), abs_of_pos hxpos, mul_assoc]
      rw [hval] at hm_norm
      have hinv : (1 : ℝ) / ((m : ℝ) + 1) ≤ ‖eStar (f m).1 e‖ := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
        have hpos_m : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        nlinarith
      rw [Set.mem_iUnion]
      exact ⟨m - M, by simpa [EM, Nat.sub_add_cancel hm_ge] using hinv⟩
    have htsum_ne_top : (∑' m : ℕ, ENNReal.ofReal (a m)) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ div_nonneg (Nat.cast_nonneg _)
        (Nat.cast_nonneg _)) (hsumm e he1)]
      exact ENNReal.ofReal_ne_top
    have htail : Tendsto (fun M : ℕ ↦ ∑' k : ℕ, ENNReal.ofReal (a (k + M))) atTop (𝓝 0) :=
      ENNReal.tendsto_sum_nat_add (fun m ↦ ENNReal.ofReal (a m)) htsum_ne_top
    have hle_tail : ∀ M : ℕ,
        intervalProdMeasure hI {f : IntervalProd I | ¬ BddAbove (Set.range fun m : ℕ ↦ ‖y f m x‖)} ≤
          ∑' k : ℕ, ENNReal.ofReal (a (k + M)) := fun M ↦
      (measure_mono (hN_sub M)).trans ((measure_iUnion_le _).trans (by simp_rw [hEM_meas]; rfl))
    exact le_bot_iff.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds htail hle_tail)

/-- If `E` satisfies $(\dagger')$ and `A ⊆ E` spans a dense barrelled subspace, then
`#A ≥ Cardinal.lift covLebesgueNull`. -/
theorem thm_main_of_daggerPrime_dense {𝕜 : Type*} {E : Type u} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (hdp : SatisfiesDaggerPrime 𝕜 E)
    (A : Set E) (hb : BarrelledSpace 𝕜 (Submodule.span 𝕜 A))
    (hd : Dense (Submodule.span 𝕜 A : Set E)) :
    Cardinal.lift.{u, 0} PaperLib.Cardinal.covLebesgueNull ≤ #A := by
  obtain ⟨eStar, I, heStar, hI, hsumm⟩ := (satisfiesDaggerPrime_iff 𝕜 E).mp hdp
  by_contra! hlt
  let y : IntervalProd I → ℕ → StrongDual 𝕜 E :=
    fun f m ↦ (((m : ℝ) + 1 : ℝ) : 𝕜) • eStar (f m).1
  have hy_unbdd : ∀ f : IntervalProd I, ¬ BddAbove (Set.range fun m : ℕ ↦ ‖y f m‖) := by
    intro f ⟨C, hC⟩
    obtain ⟨m, hm⟩ := exists_nat_gt C
    have hm_le : ‖y f m‖ ≤ C := hC ⟨m, rfl⟩
    have hnorm : ‖y f m‖ = (m : ℝ) + 1 := by
      dsimp only [y]
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (by positivity), heStar (f m).1, mul_one]
    linarith
  obtain ⟨g, hg⟩ := exists_notMem_iUnion_of_intervalProdMeasure_eq_zero hI
    (fun x : A ↦ intervalProdMeasure_unbdd_eq_zero hI hsumm x.1) hlt
  have hpoint : ∀ x ∈ A, BddAbove (Set.range fun m : ℕ ↦ ‖y g m x‖) := fun x hx ↦
    not_not.mp fun hmem ↦ hg (Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hmem⟩)
  obtain ⟨x, hx, hx_unbdd⟩ :=
    exists_unbounded_mem_of_barrelledSpace_span A hb hd (y g) (hy_unbdd g)
  exact hx_unbdd (hpoint x hx)

/-! ### 4. Counterexample to the literal statement of `thm:main` without density -/

private theorem not_finiteDimensional_lp_two :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfin
  let v : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n (1 : ℝ)
  have hli : LinearIndependent ℝ v := by
    rw [linearIndependent_iff']
    intro s c hsum n hn
    have heval : (∑ i ∈ s, c i • v i) n = 0 := by rw [hsum]; rfl
    have hcoord : (∑ i ∈ s, c i • v i) n = c n := by
      rw [lp.coeFn_sum]
      simp only [Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, v,
        lp.coeFn_single]
      rw [Finset.sum_eq_single n (fun i _ hin ↦ by simp [Pi.single_eq_of_ne (Ne.symm hin)])
        (fun hns ↦ absurd hn hns)]
      simp
    linarith
  let k := Module.finrank ℝ (lp (fun _ : ℕ ↦ ℝ) 2) + 1
  have hle := (hli.comp (fun i : Fin k ↦ i.1) Fin.val_injective).fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

/-- Literal statement of `thm:main` in `main-rev-02.tex:325-327` fails without assuming that
`Submodule.span ℝ A` is dense in `E`: in `E = ℓ²(ℕ)` (an infinite-dimensional real Banach space),
the singleton `A = {lp.single 2 0 1}` has finite-dimensional (hence barrelled) span of
cardinality `1 < cov(𝓝)`. -/
theorem thm_main_literal_false :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (A : Set E),
      ¬ FiniteDimensional ℝ E ∧ A.Nonempty ∧ (∃ x ∈ A, x ≠ 0) ∧
        BarrelledSpace ℝ (Submodule.span ℝ A) ∧ #A < PaperLib.Cardinal.covLebesgueNull := by
  let E := lp (fun _ : ℕ ↦ ℝ) 2
  let x₀ : E := lp.single 2 0 (1 : ℝ)
  have hx₀_ne : x₀ ≠ 0 := by
    intro h
    have h0 : (x₀ : ℕ → ℝ) 0 = 0 := by rw [h]; rfl
    simp [x₀] at h0
  have hfin : FiniteDimensional ℝ (Submodule.span ℝ ({x₀} : Set E)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_singleton x₀)
  have hcomp : CompleteSpace (Submodule.span ℝ ({x₀} : Set E)) :=
    FiniteDimensional.completeSpace ℝ _
  refine ⟨E, inferInstance, inferInstance, inferInstance, {x₀},
    not_finiteDimensional_lp_two, Set.singleton_nonempty x₀, ⟨x₀, rfl, hx₀_ne⟩,
    BaireSpace.instBarrelledSpace, ?_⟩
  rw [Cardinal.mk_singleton]
  exact Cardinal.one_lt_aleph0.trans
    (Cardinal.aleph0_lt_aleph_one.trans_le PaperLib.Cardinal.aleph_one_le_covLebesgueNull)

end Papers.arxiv_2511_13355
