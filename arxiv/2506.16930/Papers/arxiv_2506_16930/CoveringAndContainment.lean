module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ariel Elperin and Aryeh Kontorovich,
"Bounded variation separates weak and strong average Lipschitz", arXiv:2506.16930 (v1),
https://arxiv.org/abs/2506.16930v1. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2506_16930/README.md.
-/

public import Papers.arxiv_2506_16930.Defs

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Topology.Compactness.Compact

/-!
# Finite Interval Covering, Right-Continuous Reduction, and Quantitative Containment

This module formalizes Lemma 1, Lemma 2, and
Theorem 1.2 together with their tightness witnesses from Section 1
and Section 2 of Ariel Elperin and Aryeh Kontorovich, *"Bounded variation separates weak and
strong average Lipschitz"* (`arXiv:2506.16930v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `exists_pairwiseDisjoint_subfamily_measure_ge` and
  `exists_pairwiseDisjoint_subfamily_half_measure_le`: finite closed-interval covering lemma on
  $\mathbb{R}$ extracting a pairwise disjoint subfamily capturing at least half the Lebesgue
  measure of the union (Lemma 1).
* `cumVariation`, `realCumVariation`, `monotone_cumVariation`,
  `variation_realCumVariation`, `localSlope_le_localSlope_realCumVariation`,
  `weakAvgSmoothness_le_weakAvgSmoothness_realCumVariation`: cumulative total variation
  $T_f(x) = V_f([0, x])$ and reduction of weak average smoothness bounds to monotone functions.
* `weakAvgSmoothness_le_two_mul_variation_of_monotone_rightContinuous_reduction`: reduction from
  arbitrary functions $f : [0, 1] \to \mathbb{R}$ to monotone right-continuous functions via
  right-limit modification and $\varepsilon$-extension rescaling (Lemma 2).
* `half_weakAvgSmoothness_le_variation`, `weakAvgSmoothness_le_two_mul_variation`,
  `variation_le_strongAvgSmoothness`, and `theorem_containment`: quantitative containment
  inequalities $\frac{1}{2}\|f\|_{\mathrm{W}} \le V(f) \le \|f\|_{\mathrm{S}}$ for every
  $f : [0, 1] \to \mathbb{R}$ (Theorem 1.2).
* `weakAvgSmoothness_stepHalf`, `half_weakAvgSmoothness_stepHalf_eq_variation`, and
  `variation_coe_eq_strongAvgSmoothness_coe`: exact sharpness witnesses for both inequalities.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Pointwise Topology unitInterval

namespace Papers.arxiv_2506_16930

/-! ### 1. Finite Closed-Interval Covering Lemma -/

section IntervalCovering

private lemma exists_pairwiseDisjoint_finset_Icc {n : ℕ} (a b : Fin n → ℝ)
    (K : Finset (Fin n)) (hab : ∀ i ∈ K, a i ≤ b i) :
    ∃ J : Finset (Fin n), J ⊆ K ∧
      PairwiseDisjoint (J : Set (Fin n)) (fun i ↦ Set.Icc (a i) (b i)) ∧
      (volume : Measure ℝ) (⋃ i ∈ K, Set.Icc (a i) (b i)) ≤
        2 * ∑ i ∈ J, (volume : Measure ℝ) (Set.Icc (a i) (b i)) := by
  induction hcard : K.card generalizing K with
  | zero =>
    have hK := Finset.card_eq_zero.mp hcard; subst hK
    exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
  | succ m ih =>
    by_cases hred : ∃ i ∈ K, Set.Icc (a i) (b i) ⊆ ⋃ j ∈ K.erase i, Set.Icc (a j) (b j)
    · obtain ⟨i, hiK, hisub⟩ := hred
      obtain ⟨J, hJK', hdisj, hvol⟩ := ih (K.erase i)
        (fun j hj ↦ hab j (Finset.mem_of_mem_erase hj))
        (by rw [Finset.card_erase_of_mem hiK, hcard, Nat.add_sub_cancel])
      have hunion : (⋃ j ∈ K, Set.Icc (a j) (b j)) = ⋃ j ∈ K.erase i, Set.Icc (a j) (b j) := by
        ext x; simp only [mem_iUnion, exists_prop]
        refine ⟨fun ⟨j, hjK, hxj⟩ ↦ ?_, fun ⟨j, hj, hxj⟩ ↦ ⟨j, Finset.mem_of_mem_erase hj, hxj⟩⟩
        by_cases hji : j = i
        · subst hji; simpa only [mem_iUnion, exists_prop] using hisub hxj
        · exact ⟨j, Finset.mem_erase.mpr ⟨hji, hjK⟩, hxj⟩
      rw [hunion]; exact ⟨J, hJK'.trans (Finset.erase_subset _ _), hdisj, hvol⟩
    · push Not at hred
      let e : Fin (m + 1) ≃ K := (K.equivFinOfCardEq hcard).symm
      let perm : Equiv.Perm (Fin (m + 1)) := Tuple.sort (fun k : Fin (m + 1) ↦ a (e k).1)
      let f : Fin (m + 1) → Fin n := fun k ↦ (e (perm k)).1
      have hf_inj : Function.Injective f :=
        Subtype.val_injective.comp (e.injective.comp perm.injective)
      have hf_mem : ∀ k : Fin (m + 1), f k ∈ K := fun k ↦ (e (perm k)).2
      have ha_mono : Monotone (fun k ↦ a (f k)) := fun _ _ hkl ↦
        Tuple.monotone_sort (fun j : Fin (m + 1) ↦ a (e j).1) hkl
      have hb_strict : StrictMono (fun k ↦ b (f k)) := by
        intro k l hkl; by_contra hle; push Not at hle
        exact hred (f l) (hf_mem l) fun x hx ↦ mem_iUnion.mpr
          ⟨f k, mem_iUnion.mpr ⟨Finset.mem_erase.mpr ⟨fun h ↦ hkl.ne (hf_inj h), hf_mem k⟩,
            Set.Icc_subset_Icc (ha_mono hkl.le) hle hx⟩⟩
      have hgap : ∀ k l : Fin (m + 1), k.val + 2 ≤ l.val → b (f k) < a (f l) := by
        intro k l hkl; by_contra hle; push Not at hle
        let mid : Fin (m + 1) := ⟨k.val + 1, by omega⟩
        have hk_mid : k < mid := Fin.mk_lt_mk.mpr (by omega)
        have hmid_l : mid < l := Fin.mk_lt_mk.mpr (by omega)
        refine hred (f mid) (hf_mem mid) fun x hx ↦ ?_
        rcases le_or_gt x (b (f k)) with hxk | hxk
        · exact mem_iUnion.mpr ⟨f k, mem_iUnion.mpr
            ⟨Finset.mem_erase.mpr ⟨fun h ↦ hk_mid.ne (hf_inj h), hf_mem k⟩,
              ⟨(ha_mono hk_mid.le).trans hx.1, hxk⟩⟩⟩
        · exact mem_iUnion.mpr ⟨f l, mem_iUnion.mpr
            ⟨Finset.mem_erase.mpr ⟨fun h ↦ hmid_l.ne' (hf_inj h), hf_mem l⟩,
              ⟨hle.trans hxk.le, hx.2.trans (hb_strict hmid_l).le⟩⟩⟩
      let JE : Finset (Fin n) := (Finset.univ.filter fun k : Fin (m + 1) ↦ k.val % 2 = 0).image f
      let JO : Finset (Fin n) := (Finset.univ.filter fun k : Fin (m + 1) ↦ k.val % 2 = 1).image f
      have hJE_sub : JE ⊆ K := Finset.image_subset_iff.mpr fun k _ ↦ hf_mem k
      have hJO_sub : JO ⊆ K := Finset.image_subset_iff.mpr fun k _ ↦ hf_mem k
      have hdisj_parity : ∀ (r : ℕ) (P : Finset (Fin (m + 1))), (∀ k ∈ P, k.val % 2 = r) →
          PairwiseDisjoint ((P.image f : Finset (Fin n)) : Set (Fin n))
            (fun i ↦ Set.Icc (a i) (b i)) := by
        intro r P hP; rw [Finset.coe_image]; rintro _ ⟨k, hkP, rfl⟩ _ ⟨l, hlP, rfl⟩ hij
        have hkl_ne : k ≠ l := fun h ↦ hij (congrArg f h)
        have hmod_k := hP k hkP; have hmod_l := hP l hlP
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hkl_ne) with hlt | hgt
        · exact Set.disjoint_left.mpr fun _ hxk hxl ↦ by
            linarith [hxk.2, hxl.1, hgap k l (by omega)]
        · exact Set.disjoint_left.mpr fun _ hxk hxl ↦ by
            linarith [hxl.2, hxk.1, hgap l k (by omega)]
      have hdisjE : PairwiseDisjoint (JE : Set (Fin n)) (fun i ↦ Set.Icc (a i) (b i)) :=
        hdisj_parity 0 _ fun _ hk ↦ (Finset.mem_filter.mp hk).2
      have hdisjO : PairwiseDisjoint (JO : Set (Fin n)) (fun i ↦ Set.Icc (a i) (b i)) :=
        hdisj_parity 1 _ fun _ hk ↦ (Finset.mem_filter.mp hk).2
      have hK_eq : K = JE ∪ JO := by
        ext i; refine ⟨fun hiK ↦ ?_, fun hi ↦ (Finset.mem_union.mp hi).elim (hJE_sub ·) (hJO_sub ·)⟩
        let k : Fin (m + 1) := perm.symm (e.symm ⟨i, hiK⟩)
        have hfk : f k = i := by simp [f, k]
        rcases Nat.mod_two_eq_zero_or_one k.val with h0 | h1
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, h0⟩, hfk⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, h1⟩, hfk⟩)
      have hunion_bound : (volume : Measure ℝ) (⋃ i ∈ K, Set.Icc (a i) (b i)) ≤
          (∑ i ∈ JE, (volume : Measure ℝ) (Set.Icc (a i) (b i))) +
            (∑ i ∈ JO, (volume : Measure ℝ) (Set.Icc (a i) (b i))) := by
        rw [show (⋃ i ∈ K, Set.Icc (a i) (b i)) =
              (⋃ i ∈ JE, Set.Icc (a i) (b i)) ∪ (⋃ i ∈ JO, Set.Icc (a i) (b i)) by
            ext x; simp only [mem_iUnion, mem_union, hK_eq, Finset.mem_union, exists_prop,
              or_and_right, exists_or],
          ← measure_biUnion_finset hdisjE (fun _ _ ↦ measurableSet_Icc),
          ← measure_biUnion_finset hdisjO (fun _ _ ↦ measurableSet_Icc)]
        exact measure_union_le _ _
      rcases le_total (∑ i ∈ JE, (volume : Measure ℝ) (Set.Icc (a i) (b i)))
          (∑ i ∈ JO, (volume : Measure ℝ) (Set.Icc (a i) (b i))) with hEO | hOE
      · exact ⟨JO, hJO_sub, hdisjO,
          hunion_bound.trans (by rw [two_mul]; exact add_le_add hEO le_rfl)⟩
      · exact ⟨JE, hJE_sub, hdisjE,
          hunion_bound.trans (by rw [two_mul]; exact add_le_add le_rfl hOE)⟩

/-- **Finite closed-interval covering lemma**: for any finite sequence
$s_1, \dots, s_n$ of closed segments in $\mathbb{R}$, there exists a subset of indices
$J \subseteq \{1, \dots, n\}$ such that the segments $\{s_i\}_{i \in J}$ are pairwise disjoint and
$m\bigl(\bigcup_{i=1}^n s_i\bigr) \le 2 \sum_{i \in J} m(s_i)$. -/
theorem exists_pairwiseDisjoint_subfamily_measure_ge {n : ℕ} (s : Fin n → Set ℝ)
    (hs : ∀ i : Fin n, ∃ a b : ℝ, a ≤ b ∧ s i = Set.Icc a b) :
    ∃ J : Finset (Fin n), PairwiseDisjoint (J : Set (Fin n)) s ∧
      (volume : Measure ℝ) (⋃ i : Fin n, s i) ≤ 2 * ∑ i ∈ J, (volume : Measure ℝ) (s i) := by
  choose a b hab hs_eq using hs
  obtain ⟨J, _, hdisj, hvol⟩ :=
    exists_pairwiseDisjoint_finset_Icc a b Finset.univ (fun i _ ↦ hab i)
  refine ⟨J, fun i hi j hj hij ↦ ?_, ?_⟩
  · dsimp only [Function.onFun]; rw [hs_eq i, hs_eq j]; exact hdisj hi hj hij
  · have hunion : (⋃ i : Fin n, s i) =
        ⋃ i ∈ (Finset.univ : Finset (Fin n)), Set.Icc (a i) (b i) := by ext x; simp [hs_eq]
    rw [hunion, ← Finset.sum_congr rfl fun i _ ↦ by rw [hs_eq i]]
    exact hvol

/-- Equivalent half-measure formulation of `exists_pairwiseDisjoint_subfamily_measure_ge`:
$\frac{1}{2} m\bigl(\bigcup_{i=1}^n s_i\bigr) \le \sum_{i \in J} m(s_i)$. -/
theorem exists_pairwiseDisjoint_subfamily_half_measure_le {n : ℕ} (s : Fin n → Set ℝ)
    (hs : ∀ i : Fin n, ∃ a b : ℝ, a ≤ b ∧ s i = Set.Icc a b) :
    ∃ J : Finset (Fin n), PairwiseDisjoint (J : Set (Fin n)) s ∧
      (1 / 2 : ℝ≥0∞) * (volume : Measure ℝ) (⋃ i : Fin n, s i) ≤
        ∑ i ∈ J, (volume : Measure ℝ) (s i) := by
  obtain ⟨J, hdisj, hvol⟩ := exists_pairwiseDisjoint_subfamily_measure_ge s hs
  refine ⟨J, hdisj, (mul_le_mul_right hvol _).trans_eq ?_⟩
  rw [← mul_assoc, one_div, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

end IntervalCovering

/-! ### 2. Cumulative Total Variation and Right-Continuous Reduction -/

section RightContinuousReduction

private lemma volume_unitInterval_eq_volume_image (S : Set I) (hS : MeasurableSet S) :
    (volume : Measure I) S = (volume : Measure ℝ) (Subtype.val '' S) := by
  have hS_real : MeasurableSet (Subtype.val '' S : Set ℝ) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hS
  have hsub : (Subtype.val '' S : Set ℝ) ⊆ Set.Icc (0 : ℝ) 1 := by
    rintro _ ⟨x, _, rfl⟩; exact x.2
  have hpre := unitInterval.measurePreserving_coe.measure_preimage hS_real.nullMeasurableSet
  rw [Set.preimage_image_eq S Subtype.val_injective] at hpre
  rw [hpre, Measure.restrict_apply hS_real, Set.inter_eq_left.mpr hsub]

private lemma weakAvgSmoothness_mono_ae {f g : I → ℝ}
    (hae : localSlope f ≤ᵐ[(volume : Measure I)] localSlope g) :
    weakAvgSmoothness f ≤ weakAvgSmoothness g := by
  rw [weakAvgSmoothness_eq_iSup, weakAvgSmoothness_eq_iSup]
  refine iSup_le fun t ↦ iSup_le fun ht ↦ ?_
  let A : Set I := {x : I | ENNReal.ofReal t ≤ localSlope f x}
  let B : Set I := {x : I | ENNReal.ofReal t ≤ localSlope g x}
  have hnull : (volume : Measure I) (A \ B) = 0 := measure_mono_null
    (fun x hx ↦ show ¬ localSlope f x ≤ localSlope g x from fun hle ↦ hx.2 (hx.1.trans hle))
    (ae_iff.mp hae)
  have hmeas_le : (volume : Measure I) A ≤ (volume : Measure I) B :=
    ((measure_mono fun x hx ↦ by by_cases h : x ∈ B <;> simp [hx, h]).trans
      (measure_union_le B (A \ B))).trans_eq (by rw [hnull, add_zero])
  exact (mul_le_mul_right hmeas_le _).trans (le_iSup_of_le t (le_iSup_of_le ht le_rfl))

/-- The extended cumulative total variation $T_f(x) = V_f([0, x]) \in [0, \infty]$ of a function
$f : [0, 1] \to \mathbb{R}$ at $x \in [0, 1]$. -/
def cumVariation (f : I → ℝ) (x : I) : ℝ≥0∞ := eVariationOn f (Set.Iic x)

/-- Explicit equational unfolding of `cumVariation`. -/
lemma cumVariation_def (f : I → ℝ) (x : I) : cumVariation f x = eVariationOn f (Set.Iic x) := rfl

/-- The real-valued cumulative total variation $T_f(x) = V_f([0, x]).\mathrm{toReal}$
on $[0, 1]$. -/
def realCumVariation (f : I → ℝ) (x : I) : ℝ := (cumVariation f x).toReal

/-- Explicit equational unfolding of `realCumVariation`. -/
lemma realCumVariation_def (f : I → ℝ) (x : I) :
    realCumVariation f x = (cumVariation f x).toReal := rfl

@[simp] theorem cumVariation_zero (f : I → ℝ) : cumVariation f 0 = 0 := by
  rw [cumVariation_def]
  exact eVariationOn.subsingleton f fun x hx y hy ↦
    le_antisymm (le_trans hx y.2.1) (le_trans hy x.2.1)

@[simp] theorem cumVariation_one (f : I → ℝ) : cumVariation f 1 = variation f := by
  rw [cumVariation_def, variation_def]; congr 1; ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ x.2.2⟩

/-- `cumVariation f` is monotone non-decreasing on $[0, 1]$ for every
$f : [0, 1] \to \mathbb{R}$. -/
theorem monotone_cumVariation (f : I → ℝ) : Monotone (cumVariation f) :=
  fun _ _ hxy ↦ eVariationOn.mono f (Set.Iic_subset_Iic.mpr hxy)

/-- Interval additivity of cumulative total variation: for $x \le y$ in $[0, 1]$,
$T_f(x) + V_f([x, y]) = T_f(y)$. -/
theorem cumVariation_add_eVariationOn_Icc (f : I → ℝ) {x y : I} (hxy : x ≤ y) :
    cumVariation f x + eVariationOn f (Set.Icc x y) = cumVariation f y := by
  have hunion : Set.Iic x ∪ Set.Icc x y = Set.Iic y := by
    ext z; simp only [mem_union, mem_Iic, mem_Icc]
    exact ⟨fun h ↦ h.elim (fun hzx ↦ hzx.trans hxy) (·.2),
      fun hzy ↦ (le_total z x).imp id (fun hxz ↦ ⟨hxz, hzy⟩)⟩
  rw [cumVariation_def, cumVariation_def, ← hunion]
  exact (eVariationOn.union f (⟨le_rfl, fun _ hz ↦ hz⟩ : IsGreatest (Set.Iic x) x)
    (⟨⟨le_rfl, hxy⟩, fun _ hz ↦ hz.1⟩ : IsLeast (Set.Icc x y) x)).symm

/-- When $V(f) < \infty$, `realCumVariation f` is monotone non-decreasing on $[0, 1]$. -/
theorem monotone_realCumVariation {f : I → ℝ} (hf : variation f < ⊤) :
    Monotone (realCumVariation f) := fun _ y hxy ↦
  ENNReal.toReal_mono
    (((monotone_cumVariation f y.2.2).trans_eq (cumVariation_one f)).trans_lt hf).ne
    (monotone_cumVariation f hxy)

/-- When $V(f) < \infty$, the real-valued cumulative variation function $T_f$ has the exact same
total variation as $f$: $V(T_f) = V(f)$. -/
theorem variation_realCumVariation {f : I → ℝ} (hf : variation f < ⊤) :
    variation (realCumVariation f) = variation f := by
  rw [variation_eq_of_monotone (monotone_realCumVariation hf),
    realCumVariation_def, realCumVariation_def, cumVariation_zero, ENNReal.toReal_zero, zero_sub,
    abs_neg, abs_of_nonneg ENNReal.toReal_nonneg, cumVariation_one, ENNReal.ofReal_toReal hf.ne]

/-- When $V(f) < \infty$, increments of $f$ are dominated by increments of $T_f$:
`edist (f x) (f y) ≤ edist (realCumVariation f x) (realCumVariation f y)`. -/
theorem edist_le_edist_realCumVariation {f : I → ℝ} (hf : variation f < ⊤) (x y : I) :
    edist (f x) (f y) ≤ edist (realCumVariation f x) (realCumVariation f y) := by
  wlog hxy : x ≤ y generalizing x y
  · rw [edist_comm, edist_comm (realCumVariation f x)]; exact this y x (le_of_not_ge hxy)
  have hx_ne : cumVariation f x ≠ ⊤ :=
    ((monotone_cumVariation f x.2.2).trans_eq (cumVariation_one f)).trans_lt hf |>.ne
  have hy_ne : cumVariation f y ≠ ⊤ :=
    ((monotone_cumVariation f y.2.2).trans_eq (cumVariation_one f)).trans_lt hf |>.ne
  calc edist (f x) (f y)
    _ ≤ eVariationOn f (Set.Icc x y) :=
      eVariationOn.edist_le f (Set.left_mem_Icc.mpr hxy) (Set.right_mem_Icc.mpr hxy)
    _ = cumVariation f y - cumVariation f x := ENNReal.eq_sub_of_add_eq hx_ne
      ((add_comm _ _).trans (cumVariation_add_eVariationOn_Icc f hxy))
    _ = ENNReal.ofReal (realCumVariation f y - realCumVariation f x) := by
      rw [realCumVariation_def, realCumVariation_def, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hy_ne, ENNReal.ofReal_toReal hx_ne]
    _ = edist (realCumVariation f x) (realCumVariation f y) := by
      rw [edist_dist, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (monotone_realCumVariation hf hxy))]

/-- When $V(f) < \infty$, the local slope of $T_f$ dominates the local slope of $f$ everywhere on
$[0, 1]$: $\Lambda_f(x) \le \Lambda_{T_f}(x)$. -/
theorem localSlope_le_localSlope_realCumVariation {f : I → ℝ} (hf : variation f < ⊤) (x : I) :
    localSlope f x ≤ localSlope (realCumVariation f) x := by
  rw [localSlope_def, PaperLib.Metric.globalLocalSlope_def, iSup₂_le_iff]; intro y _
  exact (ENNReal.div_le_div_right (edist_le_edist_realCumVariation hf x y) _).trans
    (edist_div_le_localSlope (realCumVariation f) x y)

/-- When $V(f) < \infty$, $\|f\|_{\mathrm{W}} \le \|T_f\|_{\mathrm{W}}$. -/
theorem weakAvgSmoothness_le_weakAvgSmoothness_realCumVariation {f : I → ℝ} (hf : variation f < ⊤) :
    weakAvgSmoothness f ≤ weakAvgSmoothness (realCumVariation f) := by
  rw [weakAvgSmoothness_def, weakAvgSmoothness_def]
  exact PaperLib.MeasureTheory.eWeakL1Norm_mono (localSlope_le_localSlope_realCumVariation hf)
    (volume : Measure I)

private lemma ofReal_abs_sub_div_eq_edist_div (u v : ℝ) {x y : I} (hxy : x ≠ y) :
    ENNReal.ofReal (|u - v| / |(x : ℝ) - (y : ℝ)|) = edist u v / edist x y := by
  rw [ENNReal.ofReal_div_of_pos (abs_pos.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hxy))),
    edist_dist, edist_dist, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]

private lemma ofReal_abs_sub_div_le_localSlope (f : I → ℝ) {x y : I} (hxy : x ≠ y) :
    ENNReal.ofReal (|f x - f y| / |(x : ℝ) - (y : ℝ)|) ≤ localSlope f x :=
  (ofReal_abs_sub_div_eq_edist_div (f x) (f y) hxy).trans_le (edist_div_le_localSlope f x y)

private lemma ofReal_add_coe_le_add {q : ℝ} {b : ℝ≥0∞} (hq : 0 ≤ q) (hb : ENNReal.ofReal q ≤ b)
    (ε : ℝ≥0) : ENNReal.ofReal (q + (ε : ℝ)) ≤ b + (ε : ℝ≥0∞) := by
  rw [ENNReal.ofReal_add hq (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]
  exact add_le_add hb le_rfl

private lemma div_le_div_add_eps {num r ε : ℝ} (hnum : 0 ≤ num) (hr : 0 < r) (hε : 0 < ε) :
    let δ : ℝ := ε * r ^ 2 / (num + 1)
    0 < δ ∧ num / r ≤ num / (r + δ) + ε := by
  intro δ; have hpos1 : 0 < num + 1 := by linarith
  have hδ : 0 < δ := div_pos (mul_pos hε (sq_pos_of_pos hr)) hpos1
  refine ⟨hδ, ?_⟩
  have hrδ : 0 < r + δ := by linarith
  have hident : num / r = num / (r + δ) + num * δ / (r * (r + δ)) := by
    rw [div_add_div _ _ hrδ.ne' (mul_pos hr hrδ).ne',
      div_eq_div_iff hr.ne' (mul_ne_zero hrδ.ne' (mul_pos hr hrδ).ne')]; ring
  have herr : num * δ / (r * (r + δ)) ≤ ε := by
    rw [div_le_iff₀ (mul_pos hr hrδ)]
    calc num * δ ≤ (num + 1) * δ := by nlinarith
      _ = ε * r ^ 2 := mul_div_cancel₀ _ hpos1.ne'
      _ ≤ ε * (r * (r + δ)) := mul_le_mul_of_nonneg_left (by nlinarith) hε.le
  linarith

private lemma weakAvgSmoothness_le_rightLim_of_rightLim_zero_eq {f : I → ℝ} (hf : Monotone f)
    (hf0 : Function.rightLim f 0 = f 0) :
    weakAvgSmoothness f ≤ weakAvgSmoothness (hf.stieltjesFunction : I → ℝ) := by
  let g : I → ℝ := hf.stieltjesFunction
  have hge : ∀ x : I, f x ≤ g x := fun x ↦ hf.le_rightLim le_rfl
  have hslope : ∀ x : I, ContinuousAt f x → localSlope f x ≤ localSlope g x := by
    intro x hx
    have hgx : g x = f x := hf.continuousWithinAt_Ioi_iff_rightLim_eq.mp hx.continuousWithinAt
    rw [localSlope_eq_iSup, iSup₂_le_iff]; intro y hy
    have hy_ne : y ≠ x := hy
    rcases lt_or_gt_of_ne hy_ne with hyx | hxy
    · rcases eq_or_ne y 0 with rfl | hy0
      · exact (show ENNReal.ofReal (|f x - f 0| / |(x : ℝ) - ((0 : I) : ℝ)|) =
          ENNReal.ofReal (|g x - g 0| / |(x : ℝ) - ((0 : I) : ℝ)|) by
          rw [hgx, show g 0 = f 0 from hf0]).trans_le
          (ofReal_abs_sub_div_le_localSlope g hy_ne.symm)
      · have hy_pos : (0 : I) < y := lt_of_le_of_ne y.2.1 hy0.symm
        have hden_pos : 0 < (x : ℝ) - (y : ℝ) := sub_pos.mpr (Subtype.coe_lt_coe.mpr hyx)
        have hnum_nonneg : 0 ≤ f x - f y := sub_nonneg.mpr (hf hyx.le)
        refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
        obtain ⟨hδ₀_pos, hdiff_base⟩ :=
          div_le_div_add_eps hnum_nonneg hden_pos (NNReal.coe_pos.mpr hε)
        let δ₀ : ℝ := (ε : ℝ) * ((x : ℝ) - (y : ℝ)) ^ 2 / (f x - f y + 1)
        let δ : ℝ := min ((y : ℝ) / 2) δ₀
        have hδ_pos : 0 < δ := lt_min (half_pos (Subtype.coe_lt_coe.mpr hy_pos)) hδ₀_pos
        let z : I := ⟨(y : ℝ) - δ,
          ⟨by linarith [y.2.1, show δ ≤ (y : ℝ) / 2 from min_le_left _ _], by linarith [y.2.2]⟩⟩
        have hzy : z < y := Subtype.mk_lt_mk.mpr (by linarith)
        have hzx : z ≠ x := (hzy.trans hyx).ne
        have hnum_le : f x - f y ≤ |g x - g z| := by
          rw [hgx]; change f x - f y ≤ |f x - Function.rightLim f z|
          rw [abs_of_nonneg (sub_nonneg.mpr ((hf.rightLim_le hzy).trans (hf hyx.le)))]
          linarith [hf.rightLim_le hzy]
        have hden_eq : |(x : ℝ) - (z : ℝ)| = ((x : ℝ) - (y : ℝ)) + δ := by
          rw [abs_of_pos (show 0 < (x : ℝ) - (z : ℝ) by
            change 0 < (x : ℝ) - ((y : ℝ) - δ); linarith)]
          change (x : ℝ) - ((y : ℝ) - δ) = ((x : ℝ) - (y : ℝ)) + δ; ring
        have hdiff_real : |f x - f y| / |(x : ℝ) - (y : ℝ)| ≤
            |g x - g z| / |(x : ℝ) - (z : ℝ)| + (ε : ℝ) := by
          rw [abs_of_nonneg hnum_nonneg, abs_of_pos hden_pos, hden_eq]
          have h1 : (f x - f y) / (((x : ℝ) - (y : ℝ)) + δ₀) ≤
              (f x - f y) / (((x : ℝ) - (y : ℝ)) + δ) :=
            div_le_div_of_nonneg_left hnum_nonneg (by linarith)
              (by linarith [show δ ≤ δ₀ from min_le_right _ _])
          have h2 : (f x - f y) / (((x : ℝ) - (y : ℝ)) + δ) ≤
              |g x - g z| / (((x : ℝ) - (y : ℝ)) + δ) :=
            div_le_div_of_nonneg_right hnum_le (by linarith)
          exact hdiff_base.trans (add_le_add (h1.trans h2) le_rfl)
        exact (ENNReal.ofReal_le_ofReal hdiff_real).trans
          (ofReal_add_coe_le_add (div_nonneg (abs_nonneg _) (abs_nonneg _))
            (ofReal_abs_sub_div_le_localSlope g hzx.symm) ε)
    · have hnum_le : |f x - f y| ≤ |g x - g y| := by
        rw [hgx, abs_sub_comm, abs_sub_comm (f x), abs_of_nonneg (sub_nonneg.mpr (hf hxy.le)),
          abs_of_nonneg (sub_nonneg.mpr ((hf hxy.le).trans (hge y)))]; linarith [hge y]
      exact (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hnum_le (abs_nonneg _))).trans
        (ofReal_abs_sub_div_le_localSlope g hy_ne.symm)
  refine weakAvgSmoothness_mono_ae ?_; rw [Filter.EventuallyLE, ae_iff]
  exact measure_mono_null (fun x hx ↦ fun hcont ↦ hx (hslope x hcont))
    (hf.countable_not_continuousAt.measure_zero volume)

private def rescaleExtension (f : I → ℝ) (ε : ℝ) (hε : 0 < ε) (u : I) : ℝ :=
  let α : ℝ := ε / (1 + ε)
  if hu : (u : ℝ) < α then f 0
  else
    have h1 : 0 < 1 - α := by dsimp [α]; rw [sub_pos, div_lt_one (by linarith)]; linarith
    f ⟨((u : ℝ) - α) / (1 - α),
      ⟨div_nonneg (by linarith) h1.le, (div_le_one h1).mpr (by linarith [u.2.2])⟩⟩

private lemma monotone_rescaleExtension {f : I → ℝ} (hf : Monotone f) {ε : ℝ} (hε : 0 < ε) :
    Monotone (rescaleExtension f ε hε) := by
  intro u v huv; dsimp only [rescaleExtension]
  have h1 : 0 < 1 - ε / (1 + ε) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
  split_ifs with hu hv hv
  · exact le_rfl
  · exact hf (Subtype.mk_le_mk.mpr (div_nonneg (by linarith) h1.le))
  · exact absurd (hv.trans_le' (Subtype.coe_le_coe.mpr huv)) hu
  · exact hf (Subtype.mk_le_mk.mpr
      (div_le_div_of_nonneg_right (by linarith [Subtype.coe_le_coe.mpr huv]) h1.le))

private lemma rescaleExtension_zero {f : I → ℝ} {ε : ℝ} (hε : 0 < ε) :
    rescaleExtension f ε hε 0 = f 0 := by
  dsimp only [rescaleExtension]; split_ifs with h
  · rfl
  · exact absurd (show (0 : ℝ) < ε / (1 + ε) by positivity) h

private lemma rescaleExtension_one {f : I → ℝ} {ε : ℝ} (hε : 0 < ε) :
    rescaleExtension f ε hε 1 = f 1 := by
  dsimp only [rescaleExtension]; split_ifs with h
  · exact absurd h (not_lt_of_ge ((div_lt_one (by linarith)).mpr (by linarith)).le)
  · congr 1; ext
    exact div_self (sub_ne_zero.mpr ((div_lt_one (by linarith)).mpr (by linarith)).ne')

private lemma rightLim_rescaleExtension_zero {f : I → ℝ} {ε : ℝ} (hε : 0 < ε) :
    Function.rightLim (rescaleExtension f ε hε) 0 = rescaleExtension f ε hε 0 := by
  let α : ℝ := ε / (1 + ε)
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_lt : α < 1 := by dsimp [α]; rw [div_lt_one (by linarith)]; linarith
  have hmem : Set.Iio (⟨α, ⟨hα_pos.le, hα_lt.le⟩⟩ : I) ∈ 𝓝 (0 : I) :=
    Iio_mem_nhds (Subtype.mk_lt_mk.mpr hα_pos)
  have hcont : ContinuousAt (rescaleExtension f ε hε) 0 := by
    refine (continuousAt_const (y := f 0)).congr (Filter.eventuallyEq_of_mem hmem fun u hu ↦ ?_)
    dsimp only [rescaleExtension]; split_ifs with h
    · rfl
    · exact absurd (show (u : ℝ) < α from hu) h
  exact hcont.continuousWithinAt.rightLim_eq

private lemma rescaleExtension_affine_eq {f : I → ℝ} {ε : ℝ} (hε : 0 < ε) (x : I) :
    let α : ℝ := ε / (1 + ε)
    have hmem : α + (1 - α) * (x : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      have hα0 : 0 < α := by dsimp [α]; positivity
      have hα1 : α < 1 := by dsimp [α]; rw [div_lt_one (by linarith)]; linarith
      exact ⟨by nlinarith [x.2.1], by nlinarith [x.2.2]⟩
    rescaleExtension f ε hε ⟨α + (1 - α) * (x : ℝ), hmem⟩ = f x := by
  intro α hmem
  have h1α : 0 < 1 - α := by dsimp [α]; rw [sub_pos, div_lt_one (by linarith)]; linarith
  dsimp only [rescaleExtension]; split_ifs with h
  · exfalso; change α + (1 - α) * (x : ℝ) < α at h; nlinarith [x.2.1]
  · congr 1; ext; change (α + (1 - α) * (x : ℝ) - α) / (1 - α) = (x : ℝ)
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ h1α.ne']

private lemma weakAvgSmoothness_le_weakAvgSmoothness_rescaleExtension (f : I → ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ENNReal.ofReal ((1 + ε)⁻¹) * weakAvgSmoothness f ≤
      weakAvgSmoothness (rescaleExtension f ε hε) := by
  let α : ℝ := ε / (1 + ε)
  have hα0 : 0 < α := by dsimp [α]; positivity
  have hα1 : α < 1 := by dsimp [α]; rw [div_lt_one (by linarith)]; linarith
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1α_eq : 1 - α = (1 + ε)⁻¹ := by dsimp [α]; field_simp; ring
  let emb : I → I := fun x ↦ ⟨α + (1 - α) * (x : ℝ), ⟨by nlinarith [x.2.1], by nlinarith [x.2.2]⟩⟩
  have hemb_inj : Function.Injective emb := fun x y hxy ↦
    Subtype.ext (mul_left_cancel₀ h1α.ne' (by linarith [congrArg Subtype.val hxy]))
  have hslope_emb : ∀ x : I, localSlope f x ≤ localSlope (rescaleExtension f ε hε) (emb x) := by
    intro x; rw [localSlope_eq_iSup, iSup₂_le_iff]; intro y hy
    have hne : emb y ≠ emb x := fun h ↦ hy (hemb_inj h)
    have hdist_eq : |(emb x : ℝ) - (emb y : ℝ)| = (1 - α) * |(x : ℝ) - (y : ℝ)| := by
      dsimp [emb]; rw [show α + (1 - α) * (x : ℝ) - (α + (1 - α) * (y : ℝ)) =
        (1 - α) * ((x : ℝ) - (y : ℝ)) by ring, abs_mul, abs_of_pos h1α]
    have hle_real : |f x - f y| / |(x : ℝ) - (y : ℝ)| ≤
        |rescaleExtension f ε hε (emb x) - rescaleExtension f ε hε (emb y)| /
          |(emb x : ℝ) - (emb y : ℝ)| := by
      rw [rescaleExtension_affine_eq hε x, rescaleExtension_affine_eq hε y,
        hdist_eq, mul_comm (1 - α), ← div_div]
      exact le_div_self (div_nonneg (abs_nonneg _) (abs_nonneg _)) h1α (sub_le_self 1 hα0.le)
    exact (ENNReal.ofReal_le_ofReal hle_real).trans
      (ofReal_abs_sub_div_le_localSlope (rescaleExtension f ε hε) hne.symm)
  have hmeas_emb : ∀ S : Set I, MeasurableSet S →
      ENNReal.ofReal (1 - α) * (volume : Measure I) S ≤ (volume : Measure I) (emb '' S) := by
    intro S hS
    have hS_real : MeasurableSet (Subtype.val '' S : Set ℝ) :=
      (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hS
    have himg_eq : (Subtype.val '' (emb '' S) : Set ℝ) =
        (fun t : ℝ ↦ -α + t) ⁻¹' ((1 - α) • (Subtype.val '' S)) := by
      ext r; simp only [mem_image, emb, mem_preimage, mem_smul_set, smul_eq_mul]
      exact ⟨fun ⟨_, ⟨x, hxS, rfl⟩, hxr⟩ ↦ ⟨(x : ℝ), ⟨x, hxS, rfl⟩, by linarith⟩,
        fun ⟨t, ⟨x, hxS, hxt⟩, htr⟩ ↦ ⟨emb x, ⟨x, hxS, rfl⟩, by dsimp [emb]; rw [hxt]; linarith⟩⟩
    have himg_real : MeasurableSet (Subtype.val '' (emb '' S) : Set ℝ) := by
      have heq : (Subtype.val '' (emb '' S) : Set ℝ) =
          (fun t : ℝ ↦ α + (1 - α) * t) '' (Subtype.val '' S) := by
        ext r; simp only [mem_image, emb]
        exact ⟨fun ⟨_, ⟨x, hxS, rfl⟩, hxr⟩ ↦ ⟨(x : ℝ), ⟨x, hxS, rfl⟩, hxr⟩,
          fun ⟨_, ⟨x, hxS, rfl⟩, hxr⟩ ↦ ⟨emb x, ⟨x, hxS, rfl⟩, hxr⟩⟩
      rw [heq]; exact (((Homeomorph.mulLeft₀ (1 - α) h1α.ne').trans
        (Homeomorph.addLeft α)).measurableEmbedding).measurableSet_image.mpr hS_real
    have himg_meas : MeasurableSet (emb '' S) := by
      rw [(Set.preimage_image_eq (emb '' S) Subtype.val_injective).symm]
      exact continuous_subtype_val.measurable himg_real
    rw [volume_unitInterval_eq_volume_image S hS,
      volume_unitInterval_eq_volume_image (emb '' S) himg_meas, himg_eq, measure_preimage_add,
      Measure.addHaar_smul_of_nonneg (volume : Measure ℝ) h1α.le]
    simp only [Module.finrank_self, pow_one, le_rfl]
  rw [weakAvgSmoothness_eq_iSup, ENNReal.mul_iSup]
  refine iSup_le fun t ↦ ?_; rw [ENNReal.mul_iSup]; refine iSup_le fun ht ↦ ?_
  let S : Set I := {x : I | ENNReal.ofReal t ≤ localSlope f x}
  let T : Set I := {u : I | ENNReal.ofReal t ≤ localSlope (rescaleExtension f ε hε) u}
  have hsub : emb '' S ⊆ T := fun _ ⟨x, hxS, hx_eq⟩ ↦ hx_eq ▸ hxS.trans (hslope_emb x)
  calc ENNReal.ofReal ((1 + ε)⁻¹) * (ENNReal.ofReal t * (volume : Measure I) S)
    _ = ENNReal.ofReal t * (ENNReal.ofReal (1 - α) * (volume : Measure I) S) := by
      rw [h1α_eq, ← mul_assoc, ← mul_assoc, mul_comm (ENNReal.ofReal ((1 + ε)⁻¹))]
    _ ≤ ENNReal.ofReal t * (volume : Measure I) (emb '' S) :=
      mul_le_mul_right (hmeas_emb S (measurable_localSlope f measurableSet_Ici)) _
    _ ≤ ENNReal.ofReal t * (volume : Measure I) T := mul_le_mul_right (measure_mono hsub) _
    _ ≤ weakAvgSmoothness (rescaleExtension f ε hε) :=
      mul_volume_ge_le_weakAvgSmoothness (rescaleExtension f ε hε) ht

/-- **Right-continuous monotone reduction**: if
$\|g\|_{\mathrm{W}} \le 2 V(g)$ holds for every monotone right-continuous function
$g : [0, 1] \to \mathbb{R}$, then $\|f\|_{\mathrm{W}} \le 2 V(f)$ holds for every function
$f : [0, 1] \to \mathbb{R}$. -/
theorem weakAvgSmoothness_le_two_mul_variation_of_monotone_rightContinuous_reduction
    (hrc : ∀ g : I → ℝ, Monotone g → (∀ x : I, ContinuousWithinAt g (Set.Ici x) x) →
      weakAvgSmoothness g ≤ 2 * variation g)
    (f : I → ℝ) :
    weakAvgSmoothness f ≤ 2 * variation f := by
  rcases eq_top_or_lt_top (variation f) with htop | hfin
  · rw [htop]; exact le_top.trans_eq (by simp)
  suffices hmono_bound : ∀ h : I → ℝ, Monotone h → weakAvgSmoothness h ≤ 2 * variation h by
    calc weakAvgSmoothness f
      _ ≤ weakAvgSmoothness (realCumVariation f) :=
        weakAvgSmoothness_le_weakAvgSmoothness_realCumVariation hfin
      _ ≤ 2 * variation (realCumVariation f) :=
        hmono_bound (realCumVariation f) (monotone_realCumVariation hfin)
      _ = 2 * variation f := by rw [variation_realCumVariation hfin]
  intro h hh
  have hstep : ∀ k : ℕ, ENNReal.ofReal ((1 + (1 / ((k : ℝ) + 1)))⁻¹) * weakAvgSmoothness h ≤
      2 * variation h := by
    intro k; let ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := by dsimp [ε]; positivity
    let hε_fn : I → ℝ := rescaleExtension h ε hε
    have hhε_mono : Monotone hε_fn := monotone_rescaleExtension hh hε
    let g : I → ℝ := hhε_mono.stieltjesFunction
    have hg0 : g 0 = h 0 := by
      change Function.rightLim hε_fn 0 = h 0
      rw [rightLim_rescaleExtension_zero hε, rescaleExtension_zero hε]
    have hg1 : g 1 = h 1 := by
      change Function.rightLim hε_fn 1 = h 1
      have h1_bot : (𝓝[>] (1 : I)) = ⊥ := nhdsGT_eq_bot_iff.mpr (Or.inl isTop_top)
      rw [rightLim_eq_of_eq_bot _ h1_bot]; exact rescaleExtension_one hε
    have hvar_g : variation g = variation h := by
      rw [variation_eq_of_monotone hhε_mono.stieltjesFunction.mono, variation_eq_of_monotone hh]
      change ENNReal.ofReal |g 0 - g 1| = ENNReal.ofReal |h 0 - h 1|; rw [hg0, hg1]
    calc ENNReal.ofReal ((1 + ε)⁻¹) * weakAvgSmoothness h
      _ ≤ weakAvgSmoothness hε_fn := weakAvgSmoothness_le_weakAvgSmoothness_rescaleExtension h hε
      _ ≤ weakAvgSmoothness g :=
        weakAvgSmoothness_le_rightLim_of_rightLim_zero_eq hhε_mono
          (rightLim_rescaleExtension_zero hε)
      _ ≤ 2 * variation g :=
        hrc g hhε_mono.stieltjesFunction.mono hhε_mono.stieltjesFunction.right_continuous
      _ = 2 * variation h := by rw [hvar_g]
  rcases eq_top_or_lt_top (weakAvgSmoothness h) with hw_top | hw_fin
  · have h0 := hstep 0; rw [hw_top] at h0 ⊢
    rwa [ENNReal.mul_top (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; norm_num)] at h0
  · have htend : Tendsto
        (fun k : ℕ ↦ ENNReal.ofReal ((1 + (1 / ((k : ℝ) + 1)))⁻¹) * weakAvgSmoothness h)
        atTop (𝓝 (weakAvgSmoothness h)) := by
      have hsum : Tendsto (fun k : ℕ ↦ (1 : ℝ) + (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 1) := by
        simpa only [add_zero] using
          (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((1 + (1 / ((k : ℝ) + 1)))⁻¹))
          atTop (𝓝 1) := by
        simpa only [Function.comp_def, ENNReal.ofReal_one, inv_one] using
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hsum.inv₀ one_ne_zero)
      simpa only [one_mul] using ENNReal.Tendsto.mul_const h2 (Or.inr hw_fin.ne)
    exact le_of_tendsto' htend hstep

end RightContinuousReduction

/-! ### 3. Quantitative Containment Theorem -/

section ContainmentTheorem

private def toStieltjesI (f : I → ℝ) (hf_mono : Monotone f)
    (hf_rc : ∀ x : I, ContinuousWithinAt f (Set.Ici x) x) : StieltjesFunction I where
  toFun := f; mono' := hf_mono; right_continuous' := hf_rc

private def clipI (y : ℝ) : I := Set.projIcc 0 1 zero_le_one y

private lemma le_of_clipI_le {y : ℝ} (hy1 : y < 1) {z : I} (hz : clipI y ≤ z) : y ≤ (z : ℝ) := by
  rw [← Subtype.coe_le_coe] at hz; change max 0 (min 1 y) ≤ (z : ℝ) at hz
  rw [max_le_iff, min_le_iff] at hz; exact hz.2.elim (fun h1 ↦ by linarith [z.2.2]) id

private lemma le_of_le_clipI {z : I} {y : ℝ} (hy0 : 0 < y) (hz : z ≤ clipI y) : (z : ℝ) ≤ y := by
  rw [← Subtype.coe_le_coe] at hz; change (z : ℝ) ≤ max 0 (min 1 y) at hz
  rw [le_max_iff, le_min_iff] at hz; exact hz.elim (fun h0 ↦ by linarith [z.2.1]) (·.2)

private def maximalFun (μ : Measure I) (x : I) : ℝ≥0∞ :=
  ⨆ (r₁ : ℝ) (_ : 0 < r₁) (r₂ : ℝ) (_ : 0 < r₂),
    μ (Set.Icc (clipI ((x : ℝ) - r₁)) (clipI ((x : ℝ) + r₂))) / ENNReal.ofReal (r₁ + r₂)

private lemma isOpen_maximalFun_gt (μ : Measure I) (t : ℝ) :
    IsOpen {x : I | ENNReal.ofReal t < maximalFun μ x} := by
  rw [isOpen_iff_mem_nhds]; intro x hx
  simp only [mem_ofPred_eq, maximalFun, lt_iSup_iff] at hx
  obtain ⟨r₁, hr₁, r₂, hr₂, hlt⟩ := hx
  let a : ℝ := (x : ℝ) - r₁; let b : ℝ := (x : ℝ) + r₂
  have hmem : Subtype.val ⁻¹' Set.Ioo a b ∈ 𝓝 x :=
    (isOpen_Ioo.preimage continuous_subtype_val).mem_nhds
      ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  refine Filter.mem_of_superset hmem fun y hy ↦ ?_
  simp only [mem_preimage, mem_Ioo] at hy
  let r₁' : ℝ := (y : ℝ) - a; let r₂' : ℝ := b - (y : ℝ)
  have hle : μ (Set.Icc (clipI ((x : ℝ) - r₁)) (clipI ((x : ℝ) + r₂))) /
      ENNReal.ofReal (r₁ + r₂) ≤ maximalFun μ y := by
    rw [show (x : ℝ) - r₁ = (y : ℝ) - r₁' by dsimp [r₁', a]; ring,
      show (x : ℝ) + r₂ = (y : ℝ) + r₂' by dsimp [r₂', b]; ring,
      show r₁ + r₂ = r₁' + r₂' by dsimp [r₁', r₂', a, b]; ring]
    exact le_iSup_of_le r₁' (le_iSup_of_le (sub_pos.mpr hy.1)
      (le_iSup_of_le r₂' (le_iSup_of_le (sub_pos.mpr hy.2) le_rfl)))
  exact hlt.trans_le hle

private lemma le_maximalFun_of_interval {μ : Measure I} {x : I} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) {v : ℝ}
    (hmeas : ENNReal.ofReal v ≤ μ (Set.Icc (clipI ((x : ℝ) - r₁)) (clipI ((x : ℝ) + r₂)))) :
    ENNReal.ofReal (v / (r₁ + r₂)) ≤ maximalFun μ x := by
  rw [ENNReal.ofReal_div_of_pos (add_pos hr₁ hr₂)]
  exact (ENNReal.div_le_div_right hmeas _).trans
    (le_iSup_of_le r₁ (le_iSup_of_le hr₁ (le_iSup_of_le r₂ (le_iSup_of_le hr₂ le_rfl))))

private lemma localSlope_le_maximalFun (f : I → ℝ) (hf_mono : Monotone f)
    (hf_rc : ∀ x : I, ContinuousWithinAt f (Set.Ici x) x) (x : I) :
    localSlope f x ≤ maximalFun (toStieltjesI f hf_mono hf_rc).measure x := by
  let S := toStieltjesI f hf_mono hf_rc
  rw [localSlope_eq_iSup, iSup₂_le_iff]; intro y hy
  rcases lt_or_gt_of_ne hy with hyx | hxy
  · have hden_pos : 0 < (x : ℝ) - (y : ℝ) := sub_pos.mpr (Subtype.coe_lt_coe.mpr hyx)
    have hnum_nonneg : 0 ≤ f x - f y := sub_nonneg.mpr (hf_mono hyx.le)
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨hδ_pos, hdiff_base⟩ := div_le_div_add_eps hnum_nonneg hden_pos (NNReal.coe_pos.mpr hε)
    let r₁ : ℝ := (x : ℝ) - (y : ℝ); let δ : ℝ := (ε : ℝ) * r₁ ^ 2 / (f x - f y + 1)
    let l : I := clipI ((x : ℝ) - r₁); let u : I := clipI ((x : ℝ) + δ)
    have hl_eq : l = y := by
      ext; dsimp [l, clipI]; rw [show (x : ℝ) - r₁ = (y : ℝ) by dsimp [r₁]; ring,
        Set.projIcc_of_mem zero_le_one y.2]
    have hx_le_u : x ≤ u := by
      rw [← Subtype.coe_le_coe]; change (x : ℝ) ≤ max 0 (min 1 ((x : ℝ) + δ))
      exact le_max_of_le_right (le_min x.2.2 (by linarith))
    have hmeas_ge : ENNReal.ofReal (f x - f y) ≤ S.measure (Set.Icc l u) := by
      rw [S.measure_Icc, hl_eq]
      change ENNReal.ofReal (f x - f y) ≤ ENNReal.ofReal (f u - Function.leftLim f y)
      exact ENNReal.ofReal_le_ofReal
        (by linarith [hf_mono.leftLim_le (x := y) le_rfl, hf_mono hx_le_u])
    have hstep : |f x - f y| / |(x : ℝ) - (y : ℝ)| ≤ (f x - f y) / (r₁ + δ) + (ε : ℝ) := by
      rw [abs_of_nonneg hnum_nonneg, abs_of_pos hden_pos]; exact hdiff_base
    exact (ENNReal.ofReal_le_ofReal hstep).trans
      (ofReal_add_coe_le_add (div_nonneg hnum_nonneg (by linarith))
        (le_maximalFun_of_interval hden_pos hδ_pos hmeas_ge) ε)
  · have hden_pos : 0 < (y : ℝ) - (x : ℝ) := sub_pos.mpr (Subtype.coe_lt_coe.mpr hxy)
    have hnum_nonneg : 0 ≤ f y - f x := sub_nonneg.mpr (hf_mono hxy.le)
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨hδ₀_pos, hdiff_base⟩ := div_le_div_add_eps hnum_nonneg hden_pos (NNReal.coe_pos.mpr hε)
    let r₂ : ℝ := (y : ℝ) - (x : ℝ); let δ₀ : ℝ := (ε : ℝ) * r₂ ^ 2 / (f y - f x + 1)
    let u : I := clipI ((x : ℝ) + r₂)
    have hu_eq : u = y := by
      ext; dsimp [u, clipI]; rw [show (x : ℝ) + r₂ = (y : ℝ) by dsimp [r₂]; ring,
        Set.projIcc_of_mem zero_le_one y.2]
    rcases eq_or_ne x 0 with rfl | hx0
    · let l : I := clipI (((0 : I) : ℝ) - δ₀)
      have hl_eq : l = 0 := by
        ext; change max 0 (min 1 ((0 : ℝ) - δ₀)) = 0
        rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      have hmeas_ge : ENNReal.ofReal (f y - f 0) ≤ S.measure (Set.Icc l u) := by
        rw [S.measure_Icc, hl_eq, hu_eq]
        change ENNReal.ofReal (f y - f 0) ≤ ENNReal.ofReal (f y - Function.leftLim f (⊥ : I))
        rw [leftLim_eq_of_isBot isBot_bot]; exact le_rfl
      have hstep : |f 0 - f y| / |((0 : I) : ℝ) - (y : ℝ)| ≤
          (f y - f 0) / (δ₀ + r₂) + (ε : ℝ) := by
        rw [abs_sub_comm (f 0), abs_sub_comm ((0 : I) : ℝ), abs_of_nonneg hnum_nonneg,
          abs_of_pos hden_pos, add_comm δ₀ r₂]; exact hdiff_base
      exact (ENNReal.ofReal_le_ofReal hstep).trans
        (ofReal_add_coe_le_add (div_nonneg hnum_nonneg (add_pos hδ₀_pos hden_pos).le)
          (le_maximalFun_of_interval hδ₀_pos hden_pos hmeas_ge) ε)
    · have hx_pos : 0 < (x : ℝ) := lt_of_le_of_ne x.2.1 (fun h ↦ hx0 (Subtype.ext h.symm))
      let δ : ℝ := min ((x : ℝ) / 2) δ₀
      have hδ_pos : 0 < δ := lt_min (half_pos hx_pos) hδ₀_pos
      let l : I := clipI ((x : ℝ) - δ)
      have hl_lt : l < x := by
        rw [← Subtype.coe_lt_coe]; dsimp [l, clipI]
        rw [Set.projIcc_of_mem zero_le_one
          ⟨by linarith [show δ ≤ (x : ℝ) / 2 from min_le_left _ _], by linarith [x.2.2]⟩]
        linarith
      have hmeas_ge : ENNReal.ofReal (f y - f x) ≤ S.measure (Set.Icc l u) := by
        rw [S.measure_Icc, hu_eq]
        change ENNReal.ofReal (f y - f x) ≤ ENNReal.ofReal (f y - Function.leftLim f l)
        exact ENNReal.ofReal_le_ofReal
          (by linarith [hf_mono.leftLim_le (x := l) le_rfl, hf_mono hl_lt.le])
      have hmono_den : (f y - f x) / (r₂ + δ₀) ≤ (f y - f x) / (δ + r₂) :=
        div_le_div_of_nonneg_left hnum_nonneg (by dsimp [r₂]; linarith)
          (by linarith [show δ ≤ δ₀ from min_le_right _ _])
      have hstep : |f x - f y| / |(x : ℝ) - (y : ℝ)| ≤ (f y - f x) / (δ + r₂) + (ε : ℝ) := by
        rw [abs_sub_comm (f x), abs_sub_comm (x : ℝ), abs_of_nonneg hnum_nonneg,
          abs_of_pos hden_pos]; linarith
      exact (ENNReal.ofReal_le_ofReal hstep).trans
        (ofReal_add_coe_le_add (div_nonneg hnum_nonneg (by linarith))
          (le_maximalFun_of_interval hδ_pos hden_pos hmeas_ge) ε)

private lemma weakAvgSmoothness_le_two_mul_variation_of_monotone_rightContinuous (f : I → ℝ)
    (hf_mono : Monotone f) (hf_rc : ∀ x : I, ContinuousWithinAt f (Set.Ici x) x) :
    weakAvgSmoothness f ≤ 2 * variation f := by
  let S := toStieltjesI f hf_mono hf_rc
  have hS_univ : S.measure Set.univ = variation f := by
    rw [S.measure_univ (by rw [atBot_eq_pure_of_isBot isBot_bot]; exact tendsto_pure_nhds f 0)
        (by rw [atTop_eq_pure_of_isTop isTop_top]; exact tendsto_pure_nhds f 1),
      variation_eq_of_monotone hf_mono, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (hf_mono zero_le_one))]
  rw [weakAvgSmoothness_eq_iSup_gt, iSup₂_le_iff]; intro t ht
  let U : Set I := {x : I | ENNReal.ofReal t < maximalFun S.measure x}
  have hsub_U : {x : I | ENNReal.ofReal t < localSlope f x} ⊆ U := fun x hx ↦
    hx.trans_le (localSlope_le_maximalFun f hf_mono hf_rc x)
  have hcompact_bound : ∀ K : Set I, K ⊆ U → IsCompact K →
      ENNReal.ofReal t * (volume : Measure I) K ≤ 2 * variation f := by
    intro K hKU hK
    have hex : ∀ x : K, ∃ r : ℝ × ℝ, 0 < r.1 ∧ 0 < r.2 ∧
        ENNReal.ofReal t <
          S.measure (Set.Icc (clipI ((x.1 : ℝ) - r.1)) (clipI ((x.1 : ℝ) + r.2))) /
            ENNReal.ofReal (r.1 + r.2) := by
      rintro ⟨x, hxK⟩; have hxU := hKU hxK
      simp only [U, mem_ofPred_eq, maximalFun, lt_iSup_iff] at hxU
      obtain ⟨r₁, hr₁, r₂, hr₂, hlt⟩ := hxU; exact ⟨(r₁, r₂), hr₁, hr₂, hlt⟩
    choose r hr₁ hr₂ hlt using hex
    obtain ⟨F, hKF⟩ := hK.elim_finite_subcover
      (fun x : K ↦ Subtype.val ⁻¹' Set.Ioo ((x.1 : ℝ) - (r x).1) ((x.1 : ℝ) + (r x).2))
      (fun _ ↦ isOpen_Ioo.preimage continuous_subtype_val) fun x hxK ↦
        mem_iUnion.mpr ⟨⟨x, hxK⟩, by
          simp only [mem_preimage, mem_Ioo]
          exact ⟨by linarith [hr₁ ⟨x, hxK⟩], by linarith [hr₂ ⟨x, hxK⟩]⟩⟩
    let e : Fin F.card ≃ F := (F.equivFin).symm
    let a : Fin F.card → ℝ := fun i ↦ ((e i).1.1 : ℝ) - (r (e i).1).1
    let b : Fin F.card → ℝ := fun i ↦ ((e i).1.1 : ℝ) + (r (e i).1).2
    let s : Fin F.card → Set ℝ := fun i ↦ Set.Icc (a i) (b i)
    obtain ⟨J, hJ_disj, hJ_vol⟩ := exists_pairwiseDisjoint_subfamily_measure_ge s
      (fun i ↦ ⟨a i, b i, by dsimp [a, b]; linarith [hr₁ (e i).1, hr₂ (e i).1], rfl⟩)
    have hK_img_sub : (Subtype.val '' K : Set ℝ) ⊆ ⋃ i : Fin F.card, s i := by
      rintro _ ⟨x, hxK, rfl⟩
      obtain ⟨x₀, hxO⟩ := mem_iUnion.mp (hKF hxK); rw [mem_iUnion] at hxO
      obtain ⟨hx₀F, hxO'⟩ := hxO
      let i : Fin F.card := F.equivFin ⟨x₀, hx₀F⟩
      have hei : e i = ⟨x₀, hx₀F⟩ := by simp [e, i]
      refine mem_iUnion.mpr ⟨i, ?_⟩
      simp only [s, a, b, hei, mem_Icc]; simp only [mem_preimage, mem_Ioo] at hxO'
      exact ⟨hxO'.1.le, hxO'.2.le⟩
    have hdisj_I : PairwiseDisjoint (J : Set (Fin F.card))
        (fun i ↦ Set.Icc (clipI (a i)) (clipI (b i))) := fun i hi j hj hij ↦
      Set.disjoint_left.mpr fun _ hzi hzj ↦ Set.disjoint_left.mp (hJ_disj hi hj hij)
        ⟨le_of_clipI_le (by dsimp [a]; linarith [(e i).1.1.2.2, hr₁ (e i).1]) hzi.1,
          le_of_le_clipI (by dsimp [b]; linarith [(e i).1.1.2.1, hr₂ (e i).1]) hzi.2⟩
        ⟨le_of_clipI_le (by dsimp [a]; linarith [(e j).1.1.2.2, hr₁ (e j).1]) hzj.1,
          le_of_le_clipI (by dsimp [b]; linarith [(e j).1.1.2.1, hr₂ (e j).1]) hzj.2⟩
    have hi_bound : ∀ i : Fin F.card,
        ENNReal.ofReal t * (volume : Measure ℝ) (s i) ≤
          S.measure (Set.Icc (clipI (a i)) (clipI (b i))) := by
      intro i
      rw [show (volume : Measure ℝ) (s i) = ENNReal.ofReal ((r (e i).1).1 + (r (e i).1).2) by
        dsimp [s, a, b]; rw [Real.volume_Icc]; congr 1; ring]
      exact (ENNReal.le_div_iff_mul_le
        (Or.inl (ENNReal.ofReal_pos.mpr (add_pos (hr₁ (e i).1) (hr₂ (e i).1))).ne')
        (Or.inl ENNReal.ofReal_ne_top)).mp (hlt (e i).1).le
    calc ENNReal.ofReal t * (volume : Measure I) K
      _ = ENNReal.ofReal t * (volume : Measure ℝ) (Subtype.val '' K) := by
        rw [volume_unitInterval_eq_volume_image K hK.measurableSet]
      _ ≤ ENNReal.ofReal t * (volume : Measure ℝ) (⋃ i : Fin F.card, s i) :=
        mul_le_mul_right (measure_mono hK_img_sub) _
      _ ≤ ENNReal.ofReal t * (2 * ∑ i ∈ J, (volume : Measure ℝ) (s i)) :=
        mul_le_mul_right hJ_vol _
      _ = 2 * ∑ i ∈ J, (ENNReal.ofReal t * (volume : Measure ℝ) (s i)) := by
        rw [← mul_assoc, mul_comm (ENNReal.ofReal t) 2, mul_assoc, Finset.mul_sum]
      _ ≤ 2 * ∑ i ∈ J, S.measure (Set.Icc (clipI (a i)) (clipI (b i))) :=
        mul_le_mul_right (Finset.sum_le_sum fun i _ ↦ hi_bound i) _
      _ = 2 * S.measure (⋃ i ∈ J, Set.Icc (clipI (a i)) (clipI (b i))) := by
        rw [measure_biUnion_finset hdisj_I (fun _ _ ↦ measurableSet_Icc)]
      _ ≤ 2 * S.measure Set.univ := mul_le_mul_right (measure_mono (Set.subset_univ _)) _
      _ = 2 * variation f := by rw [hS_univ]
  calc ENNReal.ofReal t * (volume : Measure I) {x : I | ENNReal.ofReal t < localSlope f x}
    _ ≤ ENNReal.ofReal t * (volume : Measure I) U := mul_le_mul_right (measure_mono hsub_U) _
    _ = ENNReal.ofReal t *
          ⨆ (K : Set I) (_ : K ⊆ U) (_ : IsCompact K), (volume : Measure I) K := by
      rw [(MeasureTheory.innerRegularWRT_isCompact_isOpen (volume : Measure I)).measure_eq_iSup
        (isOpen_maximalFun_gt S.measure t)]
    _ = ⨆ (K : Set I) (_ : K ⊆ U) (_ : IsCompact K), ENNReal.ofReal t * (volume : Measure I) K := by
      simp only [ENNReal.mul_iSup]
    _ ≤ 2 * variation f := iSup₂_le fun K hKU ↦ iSup_le fun hK ↦ hcompact_bound K hKU hK

/-- **Weak average smoothness bound in Theorem 1.2**:
$\|f\|_{\mathrm{W}} \le 2 V(f)$ for every $f : [0, 1] \to \mathbb{R}$. -/
theorem weakAvgSmoothness_le_two_mul_variation (f : I → ℝ) :
    weakAvgSmoothness f ≤ 2 * variation f :=
  weakAvgSmoothness_le_two_mul_variation_of_monotone_rightContinuous_reduction
    weakAvgSmoothness_le_two_mul_variation_of_monotone_rightContinuous f

/-- **First inequality of Theorem 1.2**:
$\frac{1}{2} \|f\|_{\mathrm{W}} \le V(f)$ for every $f : [0, 1] \to \mathbb{R}$. -/
theorem half_weakAvgSmoothness_le_variation (f : I → ℝ) :
    (1 / 2 : ℝ≥0∞) * weakAvgSmoothness f ≤ variation f := by
  calc (1 / 2 : ℝ≥0∞) * weakAvgSmoothness f
    _ ≤ (1 / 2 : ℝ≥0∞) * (2 * variation f) :=
      mul_le_mul_right (weakAvgSmoothness_le_two_mul_variation f) _
    _ = variation f := by
      rw [← mul_assoc, one_div, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

private lemma secant_le_localSlope_on_Icc (f : I → ℝ) {a b x : I} (hab : a < b)
    (hx : x ∈ Set.Icc a b) :
    ENNReal.ofReal (|f b - f a| / ((b : ℝ) - (a : ℝ))) ≤ localSlope f x := by
  have hba_pos : 0 < (b : ℝ) - (a : ℝ) := sub_pos.mpr (Subtype.coe_lt_coe.mpr hab)
  rcases hx.1.eq_or_lt with rfl | hax
  · rw [abs_sub_comm (f b), ← abs_of_pos hba_pos, abs_sub_comm (b : ℝ)]
    exact ofReal_abs_sub_div_le_localSlope f hab.ne
  · rcases hx.2.eq_or_lt with rfl | hxb
    · rw [← abs_of_pos hba_pos]; exact ofReal_abs_sub_div_le_localSlope f hax.ne'
    · have hxa_pos : 0 < (x : ℝ) - (a : ℝ) := sub_pos.mpr (Subtype.coe_lt_coe.mpr hax)
      have hbx_pos : 0 < (b : ℝ) - (x : ℝ) := sub_pos.mpr (Subtype.coe_lt_coe.mpr hxb)
      let q₁ : ℝ := |f x - f a| / ((x : ℝ) - (a : ℝ))
      let q₂ : ℝ := |f b - f x| / ((b : ℝ) - (x : ℝ))
      have hq₁ : ENNReal.ofReal q₁ ≤ localSlope f x := by
        dsimp [q₁]; rw [← abs_of_pos hxa_pos]; exact ofReal_abs_sub_div_le_localSlope f hax.ne'
      have hq₂ : ENNReal.ofReal q₂ ≤ localSlope f x := by
        dsimp [q₂]; rw [abs_sub_comm (f b), ← abs_of_pos hbx_pos, abs_sub_comm (b : ℝ)]
        exact ofReal_abs_sub_div_le_localSlope f hxb.ne
      have hmax_real : |f b - f a| / ((b : ℝ) - (a : ℝ)) ≤ max q₁ q₂ := by
        rw [div_le_iff₀ hba_pos]
        have htri : |f b - f a| ≤ |f x - f a| + |f b - f x| := by
          rw [show f b - f a = (f x - f a) + (f b - f x) by ring]; exact abs_add_le _ _
        have h1 := (div_mul_cancel₀ _ hxa_pos.ne').symm.trans_le
          (mul_le_mul_of_nonneg_right (le_max_left q₁ q₂) hxa_pos.le)
        have h2 := (div_mul_cancel₀ _ hbx_pos.ne').symm.trans_le
          (mul_le_mul_of_nonneg_right (le_max_right q₁ q₂) hbx_pos.le)
        dsimp [q₁, q₂] at h1 h2; linarith
      exact ((ENNReal.ofReal_le_ofReal hmax_real).trans_eq (ENNReal.ofReal_max q₁ q₂)).trans
        (max_le hq₁ hq₂)

/-- **Second inequality of Theorem 1.2**:
$V(f) \le \|f\|_{\mathrm{S}}$ for every $f : [0, 1] \to \mathbb{R}$. -/
theorem variation_le_strongAvgSmoothness (f : I → ℝ) :
    variation f ≤ strongAvgSmoothness f := by
  rw [variation_eq_iSup_strictMono, strongAvgSmoothness_def]
  refine iSup_le fun n ↦ iSup_le fun x ↦ iSup_le fun ⟨_, hx_strict⟩ ↦ ?_
  let seg : Fin n → Set I := fun i ↦ Set.Ioc (x i.castSucc) (x i.succ)
  have hseg_disj : PairwiseDisjoint ((Finset.univ : Finset (Fin n)) : Set (Fin n)) seg := by
    intro i _ j _ hij; rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Set.disjoint_left.mpr fun _ hzi hzj ↦
        not_lt_of_ge (hzi.2.trans (hx_strict.monotone (Fin.succ_le_castSucc_iff.mpr hlt))) hzj.1
    · exact Set.disjoint_left.mpr fun _ hzi hzj ↦
        not_lt_of_ge (hzj.2.trans (hx_strict.monotone (Fin.succ_le_castSucc_iff.mpr hgt))) hzi.1
  have hseg_vol : ∀ i : Fin n,
      (volume : Measure I) (seg i) = ENNReal.ofReal ((x i.succ : ℝ) - (x i.castSucc : ℝ)) := by
    intro i
    have himg : (Subtype.val '' seg i : Set ℝ) = Set.Ioc (x i.castSucc : ℝ) (x i.succ : ℝ) := by
      ext r; simp only [seg, mem_image, mem_Ioc]
      exact ⟨fun ⟨_, ⟨hz1, hz2⟩, hzr⟩ ↦ hzr ▸ ⟨hz1, hz2⟩,
        fun ⟨hr1, hr2⟩ ↦ ⟨⟨r, ⟨(x i.castSucc).2.1.trans hr1.le, hr2.trans (x i.succ).2.2⟩⟩,
          ⟨hr1, hr2⟩, rfl⟩⟩
    rw [volume_unitInterval_eq_volume_image (seg i) measurableSet_Ioc, himg, Real.volume_Ioc]
  have hterm : ∀ i : Fin n,
      ENNReal.ofReal |f (x i.succ) - f (x i.castSucc)| ≤
        ∫⁻ z in seg i, localSlope f z ∂(volume : Measure I) := by
    intro i
    have hlt : x i.castSucc < x i.succ := hx_strict Fin.castSucc_lt_succ
    have hden_pos : 0 < (x i.succ : ℝ) - (x i.castSucc : ℝ) :=
      sub_pos.mpr (Subtype.coe_lt_coe.mpr hlt)
    let c : ℝ≥0∞ := ENNReal.ofReal
      (|f (x i.succ) - f (x i.castSucc)| / ((x i.succ : ℝ) - (x i.castSucc : ℝ)))
    have hprod : ENNReal.ofReal |f (x i.succ) - f (x i.castSucc)| =
        c * (volume : Measure I) (seg i) := by
      rw [hseg_vol i, ← ENNReal.ofReal_mul (div_nonneg (abs_nonneg _) hden_pos.le)]
      congr 1; exact (div_mul_cancel₀ _ hden_pos.ne').symm
    rw [hprod, ← setLIntegral_const (seg i) c]
    exact setLIntegral_mono' measurableSet_Ioc fun _ hz ↦
      secant_le_localSlope_on_Icc f hlt (Set.Ioc_subset_Icc_self hz)
  calc ∑ i : Fin n, ENNReal.ofReal |f (x i.succ) - f (x i.castSucc)|
    _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin n)),
          ∫⁻ z in seg i, localSlope f z ∂(volume : Measure I) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = ∫⁻ z in (⋃ i ∈ (Finset.univ : Finset (Fin n)), seg i),
          localSlope f z ∂(volume : Measure I) :=
      (lintegral_biUnion_finset hseg_disj (fun _ _ ↦ measurableSet_Ioc) (localSlope f)).symm
    _ ≤ ∫⁻ z : I, localSlope f z ∂(volume : Measure I) := setLIntegral_le_lintegral _ _

/-- **Theorem 1.2**: for every function $f : [0, 1] \to \mathbb{R}$,
$\frac{1}{2} \|f\|_{\mathrm{W}} \le V(f) \le \|f\|_{\mathrm{S}}$. -/
theorem theorem_containment (f : I → ℝ) :
    (1 / 2 : ℝ≥0∞) * weakAvgSmoothness f ≤ variation f ∧
      variation f ≤ strongAvgSmoothness f :=
  ⟨half_weakAvgSmoothness_le_variation f, variation_le_strongAvgSmoothness f⟩

end ContainmentTheorem

/-! ### 4. Tightness Witnesses (`\label{right_continuity}` & Lines 565–567) -/

section TightnessWitnesses

/-- The canonical indicator step function `stepHalf` ($x \mapsto \mathbf{1}_{[x > 1/2]}$) has
weak average smoothness $\|f\|_{\mathrm{W}} = 2$. -/
@[simp] theorem weakAvgSmoothness_stepHalf : weakAvgSmoothness stepHalf = 2 := by
  refine le_antisymm ((weakAvgSmoothness_le_two_mul_variation stepHalf).trans_eq (by simp)) ?_
  have hall : ∀ x : I, (2 : ℝ≥0∞) ≤ localSlope stepHalf x := by
    intro x; rcases le_or_gt (x : ℝ) (1 / 2 : ℝ) with hx | hx
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      let δ : ℝ := min (1 / 4 : ℝ) ((ε : ℝ) / 8)
      have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (NNReal.coe_pos.mpr hε) (by norm_num))
      let y : I := ⟨1 / 2 + δ, ⟨by linarith [show δ ≤ 1 / 4 from min_le_left _ _],
        by linarith [show δ ≤ 1 / 4 from min_le_left _ _]⟩⟩
      have hxy : x ≠ y := fun h ↦ by have hv := congrArg Subtype.val h; dsimp [y] at hv; linarith
      have hden_pos : 0 < (y : ℝ) - (x : ℝ) := by dsimp [y]; linarith
      have hquot_le : ENNReal.ofReal (1 / ((y : ℝ) - (x : ℝ))) ≤ localSlope stepHalf x := by
        rw [show 1 / ((y : ℝ) - (x : ℝ)) = |stepHalf x - stepHalf y| / |(x : ℝ) - (y : ℝ)| by
          rw [stepHalf_of_le hx, stepHalf_of_gt (by dsimp [y]; linarith),
            zero_sub, abs_neg, abs_one, abs_sub_comm (x : ℝ), abs_of_pos hden_pos]]
        exact ofReal_abs_sub_div_le_localSlope stepHalf hxy
      have h2_le_real : (2 : ℝ) ≤ 1 / ((y : ℝ) - (x : ℝ)) + (ε : ℝ) := by
        have h1 := one_div_le_one_div_of_le hden_pos
          (show (y : ℝ) - (x : ℝ) ≤ 1 / 2 + δ by dsimp [y]; linarith [x.2.1])
        have hdiv := (le_div_iff₀ (show 0 < 1 / 2 + δ by linarith)).mpr
          (show 2 * (1 / 2 + δ) ≤ 1 + (ε : ℝ) * (1 / 2 + δ) by
            nlinarith [NNReal.coe_nonneg ε, show δ ≤ (ε : ℝ) / 8 from min_le_right _ _])
        rw [add_div, mul_div_cancel_right₀ _ (show (1 / 2 + δ) ≠ 0 by linarith)] at hdiv
        linarith
      exact (show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num).trans_le
        ((ENNReal.ofReal_le_ofReal h2_le_real).trans
          (ofReal_add_coe_le_add (one_div_nonneg.mpr hden_pos.le) hquot_le ε))
    · let mid : I := ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩
      have hxmid : x ≠ mid := fun h ↦ by
        have hv := congrArg Subtype.val h; dsimp [mid] at hv; linarith
      have hden_pos : 0 < (x : ℝ) - (1 / 2 : ℝ) := sub_pos.mpr hx
      have hquot_le : ENNReal.ofReal (1 / ((x : ℝ) - (1 / 2 : ℝ))) ≤ localSlope stepHalf x := by
        rw [show 1 / ((x : ℝ) - (1 / 2 : ℝ)) =
            |stepHalf x - stepHalf mid| / |(x : ℝ) - (mid : ℝ)| by
          rw [stepHalf_of_gt hx, stepHalf_of_le (x := mid) le_rfl,
            sub_zero, abs_one, abs_of_pos hden_pos]]
        exact ofReal_abs_sub_div_le_localSlope stepHalf hxmid
      have h2_le_real : (2 : ℝ) ≤ 1 / ((x : ℝ) - (1 / 2 : ℝ)) := by
        have := one_div_le_one_div_of_le hden_pos
          (show (x : ℝ) - (1 / 2 : ℝ) ≤ 1 / 2 by linarith [x.2.2])
        linarith [show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num]
      exact (show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num).trans_le
        ((ENNReal.ofReal_le_ofReal h2_le_real).trans hquot_le)
  have hmul := mul_volume_ge_le_weakAvgSmoothness stepHalf zero_lt_two
  rwa [show {x : I | ENNReal.ofReal 2 ≤ localSlope stepHalf x} = Set.univ by
      ext x; simp only [mem_ofPred_eq, mem_univ, iff_true, ENNReal.ofReal_ofNat]; exact hall x,
    ENNReal.ofReal_ofNat, measure_univ, mul_one] at hmul

/-- Tightness of the first inequality in Theorem 1.2 (`\label{thm:containment}` &
`\label{right_continuity}`): for `stepHalf` ($x \mapsto \mathbf{1}_{[x > 1/2]}$),
$\frac{1}{2} \|f\|_{\mathrm{W}} = V(f) = 1$. -/
theorem half_weakAvgSmoothness_stepHalf_eq_variation :
    (1 / 2 : ℝ≥0∞) * weakAvgSmoothness stepHalf = variation stepHalf := by
  rw [weakAvgSmoothness_stepHalf, variation_stepHalf, one_div,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- Tightness of the second inequality in Theorem 1.2:
for the identity inclusion $f(x) = x$ on $[0, 1]$, $V(f) = \|f\|_{\mathrm{S}} = 1$. -/
theorem variation_coe_eq_strongAvgSmoothness_coe :
    variation (fun x : I ↦ (x : ℝ)) = strongAvgSmoothness (fun x : I ↦ (x : ℝ)) := by
  rw [variation_coe, strongAvgSmoothness_coe]

end TightnessWitnesses

end Papers.arxiv_2506_16930
