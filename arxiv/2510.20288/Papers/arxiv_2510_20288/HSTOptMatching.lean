module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingxi Li, Ellen Vitercik, Mingwei Yang,
   "Smoothed Analysis of Online Metric Matching with a Single Sample: Beyond Metric Distortion",
   arXiv:2510.20288, https://arxiv.org/abs/2510.20288. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20288.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# HST Optimal Matching Structure (`arXiv:2510.20288`, Section 4, Fact `fact:hst-opt-sol`)

Exact characterization of minimum-cost perfect matchings on a `Δ`-ary `α`-HST leaf metric
(`HSTLeaf Δ h α hα`):

1. Proves that every perfect matching `π` satisfies
   `matchingCost S R π ≥ ∑_{v ≠ root} edgeLen(v) * |r̂(v) - ŝ(v)|`, with equality achieved by a
   bottom-up greedy partial matching (`optCost_hst_eq` and `isMinCostMatching_hst_iff`).
2. Deduces **Fact `fact:hst-opt-sol`** (`hst_opt_cross_subtree_count`) and the exact level-crossing
   identity `|{r : p(r, ℓ) = v ∧ L_π(r) ≥ ℓ}| = ∑_i (r̂(c_i(v)) - ŝ(c_i(v)))^+`
   (`hst_opt_lcaHeight_ge_count`) for every min-cost perfect matching `π`.
3. Proves the HST subtree diameter bound `dist u w ≤ 4 * α ^ (v.height - h)` for `α ≥ 2`
   (`hst_dist_le_four_mul_zpow_of_inSubtree`).

## Main definitions

* `Papers.arxiv_2510_20288.childNode`: child node `c_i(v)` of an internal node `v`.
* `Papers.arxiv_2510_20288.crossBoundaryCount`: pairs matched across the boundary of `T_v`.

## Main results

* `Papers.arxiv_2510_20288.optCost_hst_eq`: exact closed-form formula for `optCost` on an HST.
* `Papers.arxiv_2510_20288.isMinCostMatching_hst_iff`: exact cut characterization of min-cost
  perfect matchings on an HST.
* `Papers.arxiv_2510_20288.hst_opt_cross_subtree_count`: **Fact `fact:hst-opt-sol`**.
* `Papers.arxiv_2510_20288.hst_opt_lcaHeight_ge_count`: exact crossing count at every internal
  node in any min-cost matching.
-/

public section

namespace Papers.arxiv_2510_20288

open scoped BigOperators

section HSTOptMatching

variable {Δ h : ℕ} {α : ℝ} {hα : 1 ≤ α}

/-- The `i`-th child `c_i(v)` of an internal node `v` with height `1 ≤ v.height` (`v.1.1 < h`). -/
def childNode (v : HSTNode Δ h) (hv : v.1.1 < h) (i : Fin Δ) : HSTNode Δ h :=
  ⟨⟨v.1.1 + 1, Nat.succ_lt_succ hv⟩, Fin.snoc (α := fun _ ↦ Fin Δ) v.2 i⟩

lemma childNode_eq (v : HSTNode Δ h) (hv : v.1.1 < h) (i : Fin Δ) :
    childNode v hv i = ⟨⟨v.1.1 + 1, Nat.succ_lt_succ hv⟩, Fin.snoc (α := fun _ ↦ Fin Δ) v.2 i⟩ := by
  rfl

lemma childNode_inSubtree_iff (v : HSTNode Δ h) (hv : v.1.1 < h) (i : Fin Δ)
    (u : HSTLeaf Δ h α hα) :
    (childNode v hv i).inSubtree u ↔ v.inSubtree u ∧ u.coords ⟨v.1.1, hv⟩ = i := by
  constructor
  · intro hin
    refine ⟨fun j ↦ ?_, ?_⟩
    · have hj := hin j.castSucc
      simpa [childNode, Fin.snoc_castSucc] using hj
    · have hlast := hin (Fin.last v.1.1)
      simpa [childNode, Fin.snoc_last] using hlast
  · rintro ⟨hv_in, hcoord⟩ j
    refine Fin.lastCases ?_ (fun r ↦ ?_) j
    · simpa [childNode, Fin.snoc_last] using hcoord
    · simpa [childNode, Fin.snoc_castSucc] using hv_in r

lemma childNode_height (v : HSTNode Δ h) (hv : v.1.1 < h) (i : Fin Δ) :
    (childNode v hv i).height = v.height - 1 := by
  change h - (v.1.1 + 1) = h - v.1.1 - 1
  omega

lemma childNode_disjoint (v : HSTNode Δ h) (hv : v.1.1 < h) {i j : Fin Δ} (hij : i ≠ j)
    (u : HSTLeaf Δ h α hα) :
    ¬ ((childNode v hv i).inSubtree u ∧ (childNode v hv j).inSubtree u) := by
  rintro ⟨hi, hj⟩
  rw [childNode_inSubtree_iff] at hi hj
  exact hij (hi.2.symm.trans hj.2)

lemma sum_serverCount_children {n : ℕ} (S : Fin n → HSTLeaf Δ h α hα)
    (v : HSTNode Δ h) (hv : v.1.1 < h) :
    ∑ i : Fin Δ, serverCount S (childNode v hv i) = serverCount S v := by
  simp_rw [serverCount_eq_card]
  have hpart : (Finset.univ.filter fun k : Fin n ↦ v.inSubtree (S k)) =
      Finset.univ.biUnion fun i : Fin Δ ↦
        Finset.univ.filter fun k : Fin n ↦ (childNode v hv i).inSubtree (S k) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      childNode_inSubtree_iff]
    constructor
    · intro hk; exact ⟨(S k).coords ⟨v.1.1, hv⟩, hk, rfl⟩
    · rintro ⟨_, hk, _⟩; exact hk
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin Δ)) : Set (Fin Δ))
      (fun i : Fin Δ ↦ Finset.univ.filter fun k : Fin n ↦ (childNode v hv i).inSubtree (S k)) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro k hk1 hk2
    exact childNode_disjoint v hv hij (S k)
      ⟨(Finset.mem_filter.1 hk1).2, (Finset.mem_filter.1 hk2).2⟩
  rw [hpart, Finset.card_biUnion hdisj]

lemma sum_requestCount_children {n : ℕ} (R : Fin n → HSTLeaf Δ h α hα)
    (v : HSTNode Δ h) (hv : v.1.1 < h) :
    ∑ i : Fin Δ, requestCount R (childNode v hv i) = requestCount R v := by
  simpa [serverCount_eq_requestCount] using sum_serverCount_children R v hv

/-- Diameter bound for any two leaves inside a height-`v.height` subtree when `α ≥ 2`:
`dist u w ≤ 4 * α ^ (v.height - h)`. -/
lemma hst_dist_le_four_mul_zpow_of_inSubtree (hα2 : 2 ≤ α) {v : HSTNode Δ h}
    {u w : HSTLeaf Δ h α hα} (hu : v.inSubtree u) (hw : v.inSubtree w) :
    dist u w ≤ 4 * α ^ ((v.height : ℤ) - (h : ℤ)) := by
  have hd_le : v.1.1 ≤ HSTLeaf.lcaDepth u w := by
    refine HSTLeaf.le_lcaDepth_of_agree (Nat.le_of_lt_succ v.1.2) fun i hi ↦ ?_
    exact (hu ⟨i.1, hi⟩).trans (hw ⟨i.1, hi⟩).symm
  rw [HSTLeaf.dist_eq]
  have hsub : ∑ i ∈ Finset.Ico (HSTLeaf.lcaDepth u w) h, α ^ (-(i : ℤ)) ≤
      ∑ i ∈ Finset.Ico v.1.1 h, α ^ (-(i : ℤ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hd_le)
      fun _ _ _ ↦ zpow_nonneg (by linarith) _
  have hgeom : ∑ i ∈ Finset.Ico v.1.1 h, α ^ (-(i : ℤ)) ≤ 2 * α ^ (-(v.1.1 : ℤ)) := by
    have hα0 : (0 : ℝ) < α := by linarith
    have hinv_le : α⁻¹ ≤ (1 : ℝ) / 2 := by
      rw [inv_le_comm₀ hα0 (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith
    have hshift : ∑ i ∈ Finset.Ico v.1.1 h, α ^ (-(i : ℤ)) =
        α ^ (-(v.1.1 : ℤ)) * ∑ k ∈ Finset.range (h - v.1.1), (α⁻¹) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun i _ ↦ i - v.1.1) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega
      · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_Ico] at hi₁ hi₂; omega
      · intro k hk
        rw [Finset.mem_range] at hk
        exact ⟨v.1.1 + k, Finset.mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
      · intro i hi
        rw [Finset.mem_Ico] at hi
        rw [← zpow_natCast, inv_zpow, ← zpow_neg, ← zpow_add₀ (ne_of_gt hα0)]
        congr 1
        omega
    rw [hshift]
    have hsum_le : ∑ k ∈ Finset.range (h - v.1.1), (α⁻¹) ^ k ≤ 2 := by
      have h1 : ∑ k ∈ Finset.range (h - v.1.1), (α⁻¹) ^ k ≤
          ∑ k ∈ Finset.range (h - v.1.1), ((1 : ℝ) / 2) ^ k :=
        Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (inv_nonneg.2 hα0.le) hinv_le k
      have h2 : ∑ k ∈ Finset.range (h - v.1.1), ((1 : ℝ) / 2) ^ k ≤ 2 := by
        rw [geom_sum_eq (by norm_num : (1 : ℝ) / 2 ≠ 1)]
        have hp : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ (h - v.1.1) := by positivity
        have hrew : (((1 : ℝ) / 2) ^ (h - v.1.1) - 1) / ((1 : ℝ) / 2 - 1) =
            2 - 2 * ((1 : ℝ) / 2) ^ (h - v.1.1) := by ring
        linarith
      exact h1.trans h2
    calc
      α ^ (-(v.1.1 : ℤ)) * ∑ k ∈ Finset.range (h - v.1.1), (α⁻¹) ^ k
        ≤ α ^ (-(v.1.1 : ℤ)) * 2 :=
          mul_le_mul_of_nonneg_left hsum_le (zpow_nonneg hα0.le _)
      _ = 2 * α ^ (-(v.1.1 : ℤ)) := mul_comm _ _
  have hexp : ((v.height : ℤ) - (h : ℤ)) = -(v.1.1 : ℤ) := by
    have hv : v.1.1 ≤ h := Nat.le_of_lt_succ v.1.2
    change ((h - v.1.1 : ℕ) : ℤ) - (h : ℤ) = -(v.1.1 : ℤ)
    omega
  rw [hexp]
  linarith

/-- Number of pairs matched across the boundary of subtree `v` by bijection `π`. -/
def crossBoundaryCount {n : ℕ} (S R : Fin n → HSTLeaf Δ h α hα)
    (π : Equiv.Perm (Fin n)) (v : HSTNode Δ h) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ v.inSubtree (R i) ∧ ¬ v.inSubtree (S (π i))).card +
  (Finset.univ.filter fun i : Fin n ↦ ¬ v.inSubtree (R i) ∧ v.inSubtree (S (π i))).card

private lemma reqOut_sub_srvOut_eq {n : ℕ} (S R : Fin n → HSTLeaf Δ h α hα)
    (π : Equiv.Perm (Fin n)) (v : HSTNode Δ h) :
    let reqOut :=
      (Finset.univ.filter fun i : Fin n ↦ v.inSubtree (R i) ∧ ¬ v.inSubtree (S (π i))).card
    let srvOut :=
      (Finset.univ.filter fun i : Fin n ↦ ¬ v.inSubtree (R i) ∧ v.inSubtree (S (π i))).card
    let both :=
      (Finset.univ.filter fun i : Fin n ↦ v.inSubtree (R i) ∧ v.inSubtree (S (π i))).card
    requestCount R v = both + reqOut ∧ serverCount S v = both + srvOut := by
  dsimp only
  constructor
  · rw [requestCount_eq_card]
    have hpart : (Finset.univ.filter fun i : Fin n ↦ v.inSubtree (R i)) =
        (Finset.univ.filter fun i : Fin n ↦ v.inSubtree (R i) ∧ v.inSubtree (S (π i))) ∪
        (Finset.univ.filter fun i : Fin n ↦ v.inSubtree (R i) ∧ ¬ v.inSubtree (S (π i))) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      by_cases h' : v.inSubtree (S (π i)) <;> simp [h']
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin n ↦ v.inSubtree (R i) ∧ v.inSubtree (S (π i)))
        (Finset.univ.filter fun i : Fin n ↦ v.inSubtree (R i) ∧ ¬ v.inSubtree (S (π i))) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      exact (Finset.mem_filter.1 h2).2.2 (Finset.mem_filter.1 h1).2.2
    rw [hpart, Finset.card_union_of_disjoint hdisj]
  · rw [serverCount_eq_card]
    have hbij : (Finset.univ.filter fun j : Fin n ↦ v.inSubtree (S j)).card =
        (Finset.univ.filter fun i : Fin n ↦ v.inSubtree (S (π i))).card := by
      refine Finset.card_bij (fun j _ ↦ π⁻¹ j) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        simpa using hj
      · intro _ _ _ _ h; exact π⁻¹.injective h
      · intro i hi
        refine ⟨π i, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi
    rw [hbij]
    have hpart : (Finset.univ.filter fun i : Fin n ↦ v.inSubtree (S (π i))) =
        (Finset.univ.filter fun i : Fin n ↦ v.inSubtree (R i) ∧ v.inSubtree (S (π i))) ∪
        (Finset.univ.filter fun i : Fin n ↦ ¬ v.inSubtree (R i) ∧ v.inSubtree (S (π i))) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      by_cases h' : v.inSubtree (R i) <;> simp [h']
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin n ↦ v.inSubtree (R i) ∧ v.inSubtree (S (π i)))
        (Finset.univ.filter fun i : Fin n ↦ ¬ v.inSubtree (R i) ∧ v.inSubtree (S (π i))) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      exact (Finset.mem_filter.1 h2).2.1 (Finset.mem_filter.1 h1).2.1
    rw [hpart, Finset.card_union_of_disjoint hdisj]

private lemma crossBoundaryCount_ge_abs_diff {n : ℕ} (S R : Fin n → HSTLeaf Δ h α hα)
    (π : Equiv.Perm (Fin n)) (v : HSTNode Δ h) :
    ((requestCount R v - serverCount S v : ℕ) : ℝ) +
        ((serverCount S v - requestCount R v : ℕ) : ℝ) ≤
      (crossBoundaryCount S R π v : ℝ) := by
  obtain ⟨hr, hs⟩ := reqOut_sub_srvOut_eq S R π v
  unfold crossBoundaryCount
  exact_mod_cast (by omega :
    (requestCount R v - serverCount S v) + (serverCount S v - requestCount R v) ≤
      (Finset.univ.filter fun i : Fin n ↦ v.inSubtree (R i) ∧ ¬ v.inSubtree (S (π i))).card +
      (Finset.univ.filter fun i : Fin n ↦ ¬ v.inSubtree (R i) ∧ v.inSubtree (S (π i))).card)

private lemma dist_eq_sum_indicator_cross (u v : HSTLeaf Δ h α hα) :
    dist u v =
      ∑ j ∈ Finset.range h,
        α ^ (-((h - 1 - j : ℕ) : ℤ)) *
          ∑ w ∈ nodesAtHeight Δ h j,
            ((if w.inSubtree u ∧ ¬ w.inSubtree v then (1 : ℝ) else 0) +
             (if ¬ w.inSubtree u ∧ w.inSubtree v then (1 : ℝ) else 0)) := by
  rw [HSTLeaf.dist_eq]
  have hterm : ∀ j ∈ Finset.range h,
      ∑ w ∈ nodesAtHeight Δ h j,
        ((if w.inSubtree u ∧ ¬ w.inSubtree v then (1 : ℝ) else 0) +
         (if ¬ w.inSubtree u ∧ w.inSubtree v then (1 : ℝ) else 0)) =
      if HSTLeaf.lcaDepth u v ≤ h - 1 - j then 2 else 0 := by
    intro j hj
    have hj_lt : j < h := Finset.mem_range.1 hj
    have hj_le : j ≤ h := le_of_lt hj_lt
    let wu : HSTNode Δ h := u.ancestor j hj_le
    let wv : HSTNode Δ h := v.ancestor j hj_le
    have hwu_mem : wu ∈ nodesAtHeight Δ h j := mem_nodesAtHeight_iff.2 (u.ancestor_height j hj_le)
    have hwv_mem : wv ∈ nodesAtHeight Δ h j := mem_nodesAtHeight_iff.2 (v.ancestor_height j hj_le)
    have huniq_u : ∀ w ∈ nodesAtHeight Δ h j, w.inSubtree u ↔ w = wu := by
      intro w hw
      rw [HSTNode.inSubtree_iff_eq_ancestor]
      have hwh : w.height = j := mem_nodesAtHeight_iff.1 hw
      have heq : u.ancestor w.height w.height_le = wu := by simp only [wu, hwh]
      rw [heq, eq_comm]
    have huniq_v : ∀ w ∈ nodesAtHeight Δ h j, w.inSubtree v ↔ w = wv := by
      intro w hw
      rw [HSTNode.inSubtree_iff_eq_ancestor]
      have hwh : w.height = j := mem_nodesAtHeight_iff.1 hw
      have heq : v.ancestor w.height w.height_le = wv := by simp only [wv, hwh]
      rw [heq, eq_comm]
    have hwu_eq_wv_iff : wu = wv ↔ h - j ≤ HSTLeaf.lcaDepth u v := by
      constructor
      · intro heq
        refine HSTLeaf.le_lcaDepth_of_agree (by omega) fun r hr ↦ ?_
        have heq' : (⟨⟨h - j, by omega⟩, fun i ↦ u.coords ⟨i.1, by omega⟩⟩ : HSTNode Δ h) =
            ⟨⟨h - j, by omega⟩, fun i ↦ v.coords ⟨i.1, by omega⟩⟩ := by
          simpa only [wu, wv, HSTLeaf.ancestor_eq] using heq
        have heq2 := eq_of_heq (Sigma.mk.inj heq').2
        exact congrFun heq2 ⟨r.1, hr⟩
      · intro hle
        simp only [wu, wv, HSTLeaf.ancestor_eq]
        refine Sigma.ext rfl (heq_of_eq (funext fun r ↦ ?_))
        have hr_lt : r.1 < HSTLeaf.lcaDepth u v := lt_of_lt_of_le r.2 hle
        exact HSTLeaf.coords_eq_of_lt_lcaDepth (i := ⟨r.1, lt_of_lt_of_le r.2 (by omega)⟩) hr_lt
    by_cases hne : wu = wv
    · have hge : h - j ≤ HSTLeaf.lcaDepth u v := hwu_eq_wv_iff.1 hne
      have hnot : ¬ HSTLeaf.lcaDepth u v ≤ h - 1 - j := by omega
      simp only [hnot, ↓reduceIte]
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      simp only [huniq_u w hw, huniq_v w hw, hne]
      by_cases hww : w = wv <;> simp [hww]
    · have hlt : HSTLeaf.lcaDepth u v ≤ h - 1 - j := by
        have hnot : ¬ h - j ≤ HSTLeaf.lcaDepth u v := fun h' ↦ hne (hwu_eq_wv_iff.2 h')
        omega
      simp only [hlt, ↓reduceIte]
      rw [Finset.sum_add_distrib]
      have h1 : ∑ w ∈ nodesAtHeight Δ h j,
          (if w.inSubtree u ∧ ¬ w.inSubtree v then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single wu]
        · simp [huniq_u wu hwu_mem, huniq_v wu hwu_mem, hne]
        · intro w hw hww; simp [huniq_u w hw, hww]
        · intro h; exact absurd hwu_mem h
      have h2 : ∑ w ∈ nodesAtHeight Δ h j,
          (if ¬ w.inSubtree u ∧ w.inSubtree v then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single wv]
        · simp [huniq_u wv hwv_mem, huniq_v wv hwv_mem, Ne.symm hne]
        · intro w hw hww; simp [huniq_v w hw, hww]
        · intro h; exact absurd hwv_mem h
      rw [h1, h2]; norm_num
  have hrhs : ∑ j ∈ Finset.range h,
        α ^ (-((h - 1 - j : ℕ) : ℤ)) *
          ∑ w ∈ nodesAtHeight Δ h j,
            ((if w.inSubtree u ∧ ¬ w.inSubtree v then (1 : ℝ) else 0) +
             (if ¬ w.inSubtree u ∧ w.inSubtree v then (1 : ℝ) else 0)) =
      ∑ j ∈ Finset.range h,
        if HSTLeaf.lcaDepth u v ≤ h - 1 - j then 2 * α ^ (-((h - 1 - j : ℕ) : ℤ)) else 0 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hterm j hj]
    split_ifs <;> ring
  rw [hrhs, ← Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_bij (fun i hi ↦ h - 1 - i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_Ico] at hi
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  · intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.mem_Ico] at hi₁ hi₂
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    exact ⟨h - 1 - j, Finset.mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
  · intro i hi
    rw [Finset.mem_Ico] at hi
    have hinv : h - 1 - (h - 1 - i) = i := by omega
    rw [hinv]

/-- Exact edge-cut decomposition of `matchingCost` on an HST leaf metric. -/
lemma matchingCost_hst_eq_sum_cross {n : ℕ} (S R : Fin n → HSTLeaf Δ h α hα)
    (π : Equiv.Perm (Fin n)) :
    matchingCost S R π =
      ∑ j ∈ Finset.range h,
        α ^ (-((h - 1 - j : ℕ) : ℤ)) *
          ∑ w ∈ nodesAtHeight Δ h j, (crossBoundaryCount S R π w : ℝ) := by
  rw [matchingCost_eq]
  have hcomm : ∀ i : Fin n, dist (S (π i)) (R i) = dist (R i) (S (π i)) := fun i ↦ dist_comm _ _
  simp_rw [hcomm, dist_eq_sum_indicator_cross]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  unfold crossBoundaryCount
  rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole, Nat.cast_add]

/-- Every perfect matching on an HST has cost at least the edge-cut imbalance sum. -/
lemma matchingCost_hst_ge_imbalance {n : ℕ} (S R : Fin n → HSTLeaf Δ h α hα)
    (π : Equiv.Perm (Fin n)) :
    ∑ j ∈ Finset.range h,
        α ^ (-((h - 1 - j : ℕ) : ℤ)) *
          ∑ w ∈ nodesAtHeight Δ h j,
            (((requestCount R w - serverCount S w : ℕ) : ℝ) +
             ((serverCount S w - requestCount R w : ℕ) : ℝ)) ≤
      matchingCost S R π := by
  rw [matchingCost_hst_eq_sum_cross]
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun w _ ↦ crossBoundaryCount_ge_abs_diff S R π w)
    (zpow_nonneg (by linarith) _)

/-- Bottom-up greedy partial matching: for ANY `As Ar : Finset (Fin n)`, there exist subsets
`Mr ⊆ Ar` and `Ms ⊆ As` of cardinality `min Ar.card As.card` and a bijection `e : Mr ≃ Ms`
such that no subtree simultaneously has an excess request and an excess server. -/
private lemma exists_tight_partial_matching {n : ℕ} :
    ∀ (h' : ℕ) (S R : Fin n → Fin h' → Fin Δ) (As Ar : Finset (Fin n)),
      ∃ (Mr Ms : Finset (Fin n)) (e : {i // i ∈ Mr} ≃ {j // j ∈ Ms}),
        Mr ⊆ Ar ∧ Ms ⊆ As ∧
        Mr.card = min Ar.card As.card ∧
        Ms.card = min Ar.card As.card ∧
        ∀ (v : HSTNode Δ h'),
          let Pr : Fin n → Prop := fun i ↦ ∀ k : Fin v.1.1,
            R i ⟨k.1, lt_of_lt_of_le k.2 (Nat.le_of_lt_succ v.1.2)⟩ = v.2 k
          let Ps : Fin n → Prop := fun j ↦ ∀ k : Fin v.1.1,
            S j ⟨k.1, lt_of_lt_of_le k.2 (Nat.le_of_lt_succ v.1.2)⟩ = v.2 k
          ¬ (((∃ i ∈ Ar \ Mr, Pr i) ∨ (∃ i : {i // i ∈ Mr}, Pr i.1 ∧ ¬ Ps (e i).1)) ∧
             ((∃ j ∈ As \ Ms, Ps j) ∨ (∃ i : {i // i ∈ Mr}, ¬ Pr i.1 ∧ Ps (e i).1))) := by
  intro h'
  induction h' with
  | zero =>
    intro S R As Ar
    obtain ⟨Mr, hMr_sub, hMr_card⟩ :=
      Finset.exists_subset_card_eq (Nat.min_le_left Ar.card As.card)
    obtain ⟨Ms, hMs_sub, hMs_card⟩ :=
      Finset.exists_subset_card_eq (Nat.min_le_right Ar.card As.card)
    have hcard_eq : Fintype.card {i // i ∈ Mr} = Fintype.card {j // j ∈ Ms} := by
      simp [Fintype.card_coe, hMr_card, hMs_card]
    refine ⟨Mr, Ms, Fintype.equivOfCardEq hcard_eq, hMr_sub, hMs_sub, hMr_card, hMs_card, ?_⟩
    intro v
    dsimp only
    rintro ⟨hr, hs⟩
    have hv0 : v.1.1 = 0 := by have := v.1.2; omega
    have hall : ∀ (f : Fin 0 → Fin Δ) (k : Fin v.1.1),
        f ⟨k.1, lt_of_lt_of_le k.2 (Nat.le_of_lt_succ v.1.2)⟩ = v.2 k := by
      intro _ k; have hk := k.2; omega
    rcases hr with ⟨i, hi, _⟩ | ⟨i, _, hns⟩
    · rcases hs with ⟨j, hj, _⟩ | ⟨i, hnr, _⟩
      · by_cases hle : Ar.card ≤ As.card
        · have hMr_eq : Mr = Ar :=
            Finset.eq_of_subset_of_card_le hMr_sub (by rw [hMr_card, min_eq_left hle])
          rw [hMr_eq, Finset.sdiff_self] at hi; exact Finset.notMem_empty _ hi
        · have hMs_eq : Ms = As :=
            Finset.eq_of_subset_of_card_le hMs_sub
              (by rw [hMs_card, min_eq_right (le_of_not_ge hle)])
          rw [hMs_eq, Finset.sdiff_self] at hj; exact Finset.notMem_empty _ hj
      · exact hnr (hall _)
    · exact hns (hall _)
  | succ h' ih =>
    intro S R As Ar
    let Ar_c : Fin Δ → Finset (Fin n) := fun c ↦ Ar.filter fun i ↦ R i 0 = c
    let As_c : Fin Δ → Finset (Fin n) := fun c ↦ As.filter fun j ↦ S j 0 = c
    have hex_c : ∀ c : Fin Δ,
        ∃ (Mr_c Ms_c : Finset (Fin n)) (ec : {i // i ∈ Mr_c} ≃ {j // j ∈ Ms_c}),
          Mr_c ⊆ Ar_c c ∧ Ms_c ⊆ As_c c ∧
          Mr_c.card = min (Ar_c c).card (As_c c).card ∧
          Ms_c.card = min (Ar_c c).card (As_c c).card ∧
          ∀ (w : HSTNode Δ h'),
            let Pw_r : Fin n → Prop := fun i ↦ ∀ k : Fin w.1.1,
              R i (⟨k.1, lt_of_lt_of_le k.2 (Nat.le_of_lt_succ w.1.2)⟩ : Fin h').succ = w.2 k
            let Pw_s : Fin n → Prop := fun j ↦ ∀ k : Fin w.1.1,
              S j (⟨k.1, lt_of_lt_of_le k.2 (Nat.le_of_lt_succ w.1.2)⟩ : Fin h').succ = w.2 k
            ¬ (((∃ i ∈ Ar_c c \ Mr_c, Pw_r i) ∨
                (∃ i : {i // i ∈ Mr_c}, Pw_r i.1 ∧ ¬ Pw_s (ec i).1)) ∧
               ((∃ j ∈ As_c c \ Ms_c, Pw_s j) ∨
                (∃ i : {i // i ∈ Mr_c}, ¬ Pw_r i.1 ∧ Pw_s (ec i).1))) := fun c ↦
      ih (fun j k ↦ S j k.succ) (fun i k ↦ R i k.succ) (As_c c) (Ar_c c)
    choose Mr_c Ms_c ec hMr_c_sub hMs_c_sub hMr_c_card hMs_c_card hec using hex_c
    have hec_val_eq : ∀ {c₁ c₂ : Fin Δ} (h : c₁ = c₂) (x : {i // i ∈ Mr_c c₁})
        (y : {i // i ∈ Mr_c c₂}), x.1 = y.1 → (ec c₁ x).1 = (ec c₂ y).1 := by
      rintro c₁ _ rfl ⟨x, hx⟩ ⟨y, hy⟩ hxy
      dsimp only at hxy
      subst hxy
      rfl
    have hec_symm_val_eq : ∀ {c₁ c₂ : Fin Δ} (h : c₁ = c₂) (x : {j // j ∈ Ms_c c₁})
        (y : {j // j ∈ Ms_c c₂}), x.1 = y.1 → ((ec c₁).symm x).1 = ((ec c₂).symm y).1 := by
      rintro c₁ _ rfl ⟨x, hx⟩ ⟨y, hy⟩ hxy
      dsimp only at hxy
      subst hxy
      rfl
    let MrAll : Finset (Fin n) := Finset.univ.biUnion Mr_c
    let MsAll : Finset (Fin n) := Finset.univ.biUnion Ms_c
    have hdisj_r : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin Δ)) : Set (Fin Δ)) Mr_c := by
      intro c₁ _ c₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro i hi1 hi2
      exact hne (((Finset.mem_filter.1 (hMr_c_sub c₁ hi1)).2).symm.trans
        (Finset.mem_filter.1 (hMr_c_sub c₂ hi2)).2)
    have hdisj_s : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin Δ)) : Set (Fin Δ)) Ms_c := by
      intro c₁ _ c₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro j hj1 hj2
      exact hne (((Finset.mem_filter.1 (hMs_c_sub c₁ hj1)).2).symm.trans
        (Finset.mem_filter.1 (hMs_c_sub c₂ hj2)).2)
    have hMrAll_sub : MrAll ⊆ Ar := by
      intro i hi
      rcases Finset.mem_biUnion.1 hi with ⟨c, _, hc⟩
      exact (Finset.mem_filter.1 (hMr_c_sub c hc)).1
    have hMsAll_sub : MsAll ⊆ As := by
      intro j hj
      rcases Finset.mem_biUnion.1 hj with ⟨c, _, hc⟩
      exact (Finset.mem_filter.1 (hMs_c_sub c hc)).1
    have hMAll_card : MrAll.card = MsAll.card := by
      rw [Finset.card_biUnion hdisj_r, Finset.card_biUnion hdisj_s]
      exact Finset.sum_congr rfl fun c _ ↦ (hMr_c_card c).trans (hMs_c_card c).symm
    let Lr : Finset (Fin n) := Ar \ MrAll
    let Ls : Finset (Fin n) := As \ MsAll
    obtain ⟨Kr, hKr_sub, hKr_card⟩ :=
      Finset.exists_subset_card_eq (Nat.min_le_left Lr.card Ls.card)
    obtain ⟨Ks, hKs_sub, hKs_card⟩ :=
      Finset.exists_subset_card_eq (Nat.min_le_right Lr.card Ls.card)
    have hK_card_eq : Fintype.card {i // i ∈ Kr} = Fintype.card {j // j ∈ Ks} := by
      simp [Fintype.card_coe, hKr_card, hKs_card]
    let erem : {i // i ∈ Kr} ≃ {j // j ∈ Ks} := Fintype.equivOfCardEq hK_card_eq
    let Mr : Finset (Fin n) := MrAll ∪ Kr
    let Ms : Finset (Fin n) := MsAll ∪ Ks
    have hdisj_Kr : Disjoint MrAll Kr := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      exact (Finset.mem_sdiff.1 (hKr_sub hi2)).2 hi1
    have hdisj_Ks : Disjoint MsAll Ks := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      exact (Finset.mem_sdiff.1 (hKs_sub hj2)).2 hj1
    have hMr_sub : Mr ⊆ Ar :=
      Finset.union_subset hMrAll_sub (hKr_sub.trans Finset.sdiff_subset)
    have hMs_sub : Ms ⊆ As :=
      Finset.union_subset hMsAll_sub (hKs_sub.trans Finset.sdiff_subset)
    have hMr_card : Mr.card = min Ar.card As.card := by
      rw [Finset.card_union_of_disjoint hdisj_Kr, hKr_card]
      have hLr : Lr.card = Ar.card - MrAll.card := Finset.card_sdiff_of_subset hMrAll_sub
      have hLs : Ls.card = As.card - MsAll.card := Finset.card_sdiff_of_subset hMsAll_sub
      have h1 : MrAll.card ≤ Ar.card := Finset.card_le_card hMrAll_sub
      have h2 : MsAll.card ≤ As.card := Finset.card_le_card hMsAll_sub
      rw [hLr, hLs, ← hMAll_card]; omega
    have hMs_card : Ms.card = min Ar.card As.card := by
      rw [Finset.card_union_of_disjoint hdisj_Ks, hKs_card, ← hMAll_card]
      have hLr : Lr.card = Ar.card - MrAll.card := Finset.card_sdiff_of_subset hMrAll_sub
      have hLs : Ls.card = As.card - MsAll.card := Finset.card_sdiff_of_subset hMsAll_sub
      have h1 : MrAll.card ≤ Ar.card := Finset.card_le_card hMrAll_sub
      have h2 : MsAll.card ≤ As.card := Finset.card_le_card hMsAll_sub
      rw [hLr, hLs, ← hMAll_card]; omega
    have hmem_MrAll_iff : ∀ {i : Fin n}, i ∈ MrAll ↔ i ∈ Mr_c (R i 0) := by
      intro i
      constructor
      · intro hi
        rcases Finset.mem_biUnion.1 hi with ⟨c, _, hc⟩
        rwa [(Finset.mem_filter.1 (hMr_c_sub c hc)).2]
      · intro hi; exact Finset.mem_biUnion.2 ⟨R i 0, Finset.mem_univ _, hi⟩
    have hmem_MsAll_iff : ∀ {j : Fin n}, j ∈ MsAll ↔ j ∈ Ms_c (S j 0) := by
      intro j
      constructor
      · intro hj
        rcases Finset.mem_biUnion.1 hj with ⟨c, _, hc⟩
        rwa [(Finset.mem_filter.1 (hMs_c_sub c hc)).2]
      · intro hj; exact Finset.mem_biUnion.2 ⟨S j 0, Finset.mem_univ _, hj⟩
    let toFun : {i // i ∈ Mr} → {j // j ∈ Ms} := fun i ↦
      if hi : i.1 ∈ MrAll then
        let j := ec (R i.1 0) ⟨i.1, hmem_MrAll_iff.1 hi⟩
        ⟨j.1, Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨R i.1 0, Finset.mem_univ _, j.2⟩)⟩
      else
        let j := erem ⟨i.1, (Finset.mem_union.1 i.2).resolve_left hi⟩
        ⟨j.1, Finset.mem_union_right _ j.2⟩
    let invFun : {j // j ∈ Ms} → {i // i ∈ Mr} := fun j ↦
      if hj : j.1 ∈ MsAll then
        let i := (ec (S j.1 0)).symm ⟨j.1, hmem_MsAll_iff.1 hj⟩
        ⟨i.1, Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨S j.1 0, Finset.mem_univ _, i.2⟩)⟩
      else
        let i := erem.symm ⟨j.1, (Finset.mem_union.1 j.2).resolve_left hj⟩
        ⟨i.1, Finset.mem_union_right _ i.2⟩
    have hleft : Function.LeftInverse invFun toFun := by
      intro i
      by_cases hi : i.1 ∈ MrAll
      · let j := ec (R i.1 0) ⟨i.1, hmem_MrAll_iff.1 hi⟩
        have hto : toFun i =
            ⟨j.1, Finset.mem_union_left _
              (Finset.mem_biUnion.2 ⟨R i.1 0, Finset.mem_univ _, j.2⟩)⟩ := by
          simp [toFun, hi, j]
        have hj_in : j.1 ∈ MsAll := Finset.mem_biUnion.2 ⟨R i.1 0, Finset.mem_univ _, j.2⟩
        have hj0 : S j.1 0 = R i.1 0 := (Finset.mem_filter.1 (hMs_c_sub (R i.1 0) j.2)).2
        rw [hto]
        apply Subtype.ext
        have hinv : (invFun ⟨j.1, Finset.mem_union_left _ hj_in⟩).1 =
            ((ec (S j.1 0)).symm ⟨j.1, hmem_MsAll_iff.1 hj_in⟩).1 := by
          simp [invFun, hj_in]
        rw [hinv, hec_symm_val_eq hj0 ⟨j.1, hmem_MsAll_iff.1 hj_in⟩ j rfl]
        exact congrArg Subtype.val ((ec (R i.1 0)).symm_apply_apply ⟨i.1, hmem_MrAll_iff.1 hi⟩)
      · let j := erem ⟨i.1, (Finset.mem_union.1 i.2).resolve_left hi⟩
        have hto : toFun i = ⟨j.1, Finset.mem_union_right _ j.2⟩ := by simp [toFun, hi, j]
        have hj_not : j.1 ∉ MsAll := Finset.disjoint_right.1 hdisj_Ks j.2
        rw [hto]
        apply Subtype.ext
        have hinv : (invFun ⟨j.1, Finset.mem_union_right _ j.2⟩).1 =
            (erem.symm j).1 := by
          simp [invFun, hj_not]
        rw [hinv]
        exact congrArg Subtype.val
          (erem.symm_apply_apply ⟨i.1, (Finset.mem_union.1 i.2).resolve_left hi⟩)
    have hright : Function.RightInverse invFun toFun := by
      intro j
      by_cases hj : j.1 ∈ MsAll
      · let i := (ec (S j.1 0)).symm ⟨j.1, hmem_MsAll_iff.1 hj⟩
        have hinv : invFun j =
            ⟨i.1, Finset.mem_union_left _
              (Finset.mem_biUnion.2 ⟨S j.1 0, Finset.mem_univ _, i.2⟩)⟩ := by
          simp [invFun, hj, i]
        have hi_in : i.1 ∈ MrAll := Finset.mem_biUnion.2 ⟨S j.1 0, Finset.mem_univ _, i.2⟩
        have hi0 : R i.1 0 = S j.1 0 := (Finset.mem_filter.1 (hMr_c_sub (S j.1 0) i.2)).2
        rw [hinv]
        apply Subtype.ext
        have hto : (toFun ⟨i.1, Finset.mem_union_left _ hi_in⟩).1 =
            (ec (R i.1 0) ⟨i.1, hmem_MrAll_iff.1 hi_in⟩).1 := by
          simp [toFun, hi_in]
        rw [hto, hec_val_eq hi0 ⟨i.1, hmem_MrAll_iff.1 hi_in⟩ i rfl]
        exact congrArg Subtype.val ((ec (S j.1 0)).apply_symm_apply ⟨j.1, hmem_MsAll_iff.1 hj⟩)
      · let i := erem.symm ⟨j.1, (Finset.mem_union.1 j.2).resolve_left hj⟩
        have hinv : invFun j = ⟨i.1, Finset.mem_union_right _ i.2⟩ := by simp [invFun, hj, i]
        have hi_not : i.1 ∉ MrAll := Finset.disjoint_right.1 hdisj_Kr i.2
        rw [hinv]
        apply Subtype.ext
        have hto : (toFun ⟨i.1, Finset.mem_union_right _ i.2⟩).1 = (erem i).1 := by
          simp [toFun, hi_not]
        rw [hto]
        exact congrArg Subtype.val
          (erem.apply_symm_apply ⟨j.1, (Finset.mem_union.1 j.2).resolve_left hj⟩)
    let e : {i // i ∈ Mr} ≃ {j // j ∈ Ms} := ⟨toFun, invFun, hleft, hright⟩
    refine ⟨Mr, Ms, e, hMr_sub, hMs_sub, hMr_card, hMs_card, ?_⟩
    intro v
    dsimp only
    rintro ⟨hxr, hxs⟩
    rcases Nat.eq_zero_or_pos v.1.1 with hv0 | hvpos
    · have hall : ∀ (f : Fin (h' + 1) → Fin Δ) (k : Fin v.1.1),
          f ⟨k.1, lt_of_lt_of_le k.2 (Nat.le_of_lt_succ v.1.2)⟩ = v.2 k := by
        intro _ k; have hk := k.2; omega
      rcases hxr with ⟨i, hi, _⟩ | ⟨i, _, hns⟩
      · rcases hxs with ⟨j, hj, _⟩ | ⟨i, hnr, _⟩
        · by_cases hle : Ar.card ≤ As.card
          · have hMr_eq : Mr = Ar :=
              Finset.eq_of_subset_of_card_le hMr_sub (by rw [hMr_card, min_eq_left hle])
            rw [hMr_eq, Finset.sdiff_self] at hi; exact Finset.notMem_empty _ hi
          · have hMs_eq : Ms = As :=
              Finset.eq_of_subset_of_card_le hMs_sub
                (by rw [hMs_card, min_eq_right (le_of_not_ge hle)])
            rw [hMs_eq, Finset.sdiff_self] at hj; exact Finset.notMem_empty _ hj
        · exact hnr (hall _)
      · exact hns (hall _)
    · let c : Fin Δ := v.2 ⟨0, hvpos⟩
      let w : HSTNode Δ h' :=
        ⟨⟨v.1.1 - 1, by have := v.1.2; omega⟩,
          fun k ↦ v.2 ⟨k.1 + 1, by have hk := k.2; dsimp only at hk; omega⟩⟩
      have hw1 : w.1.1 = v.1.1 - 1 := rfl
      have hpred_iff : ∀ (f : Fin (h' + 1) → Fin Δ),
          (∀ k : Fin v.1.1, f ⟨k.1, lt_of_lt_of_le k.2 (Nat.le_of_lt_succ v.1.2)⟩ = v.2 k) ↔
          f 0 = c ∧ ∀ k : Fin w.1.1,
            f (⟨k.1, lt_of_lt_of_le k.2 (Nat.le_of_lt_succ w.1.2)⟩ : Fin h').succ = w.2 k := by
        intro f
        constructor
        · intro hall
          refine ⟨hall ⟨0, hvpos⟩, fun k ↦ ?_⟩
          have hk := k.2
          exact hall ⟨k.1 + 1, by omega⟩
        · rintro ⟨h0, htail⟩ k
          by_cases hk0 : k.1 = 0
          · have hk : k = ⟨0, hvpos⟩ := Fin.ext hk0
            subst hk; exact h0
          · have hk := k.2
            have hspec := htail ⟨k.1 - 1, by omega⟩
            have hk_eq : (⟨(k.1 - 1) + 1, by omega⟩ : Fin v.1.1) = k :=
              Fin.ext (by dsimp; omega)
            have hidx : ((⟨k.1 - 1, by omega⟩ : Fin h').succ : Fin (h' + 1)) =
                ⟨k.1, lt_of_lt_of_le k.2 (Nat.le_of_lt_succ v.1.2)⟩ :=
              Fin.ext (by simp only [Fin.val_succ]; omega)
            simpa [w, hk_eq, hidx] using hspec
      apply hec c w
      constructor
      · rcases hxr with ⟨i, hi, hPr⟩ | ⟨i, hPr, hns⟩
        · obtain ⟨hri0, hPwr⟩ := (hpred_iff (R i)).1 hPr
          left
          refine ⟨i, Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hi).1, hri0⟩,
            fun hmem ↦ (Finset.mem_sdiff.1 hi).2
              (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _, hmem⟩))⟩, hPwr⟩
        · obtain ⟨hri0, hPwr⟩ := (hpred_iff (R i.1)).1 hPr
          by_cases hiAll : i.1 ∈ MrAll
          · have hic : i.1 ∈ Mr_c c := by rwa [← hri0, ← hmem_MrAll_iff]
            have he_eq : (e i).1 = (ec c ⟨i.1, hic⟩).1 := by
              have hto : (e i).1 = (ec (R i.1 0) ⟨i.1, hmem_MrAll_iff.1 hiAll⟩).1 := by
                simp [e, toFun, hiAll]
              rw [hto]
              exact hec_val_eq hri0 ⟨i.1, hmem_MrAll_iff.1 hiAll⟩ ⟨i.1, hic⟩ rfl
            have hjs0 : S (ec c ⟨i.1, hic⟩).1 0 = c :=
              (Finset.mem_filter.1 (hMs_c_sub c (ec c ⟨i.1, hic⟩).2)).2
            have hnPws : ¬ (∀ k : Fin w.1.1,
                S (ec c ⟨i.1, hic⟩).1
                  (⟨k.1, lt_of_lt_of_le k.2 (Nat.le_of_lt_succ w.1.2)⟩ : Fin h').succ = w.2 k) := by
              intro hPws
              apply hns
              rw [he_eq]
              exact (hpred_iff _).2 ⟨hjs0, hPws⟩
            right
            exact ⟨⟨i.1, hic⟩, hPwr, hnPws⟩
          · left
            refine ⟨i.1, Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨hMr_sub i.2, hri0⟩,
              fun hmem ↦ hiAll (Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _, hmem⟩)⟩, hPwr⟩
      · rcases hxs with ⟨j, hj, hPs⟩ | ⟨i, hnr, hPs⟩
        · obtain ⟨hsj0, hPws⟩ := (hpred_iff (S j)).1 hPs
          left
          refine ⟨j, Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hj).1, hsj0⟩,
            fun hmem ↦ (Finset.mem_sdiff.1 hj).2
              (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _, hmem⟩))⟩, hPws⟩
        · obtain ⟨hsj0, hPws⟩ := (hpred_iff (S (e i).1)).1 hPs
          by_cases hiAll : i.1 ∈ MrAll
          · have hri0_eq : R i.1 0 = c := by
              have hjs : (e i).1 ∈ Ms_c (R i.1 0) := by
                have : (e i).1 = (ec (R i.1 0) ⟨i.1, hmem_MrAll_iff.1 hiAll⟩).1 := by
                  simp [e, toFun, hiAll]
                rw [this]
                exact (ec (R i.1 0) ⟨i.1, hmem_MrAll_iff.1 hiAll⟩).2
              exact ((Finset.mem_filter.1 (hMs_c_sub (R i.1 0) hjs)).2).symm.trans hsj0
            have hic : i.1 ∈ Mr_c c := by rwa [← hri0_eq, ← hmem_MrAll_iff]
            have he_eq : (e i).1 = (ec c ⟨i.1, hic⟩).1 := by
              have hto : (e i).1 = (ec (R i.1 0) ⟨i.1, hmem_MrAll_iff.1 hiAll⟩).1 := by
                simp [e, toFun, hiAll]
              rw [hto]
              exact hec_val_eq hri0_eq ⟨i.1, hmem_MrAll_iff.1 hiAll⟩ ⟨i.1, hic⟩ rfl
            have hnPwr : ¬ (∀ k : Fin w.1.1,
                R i.1 (⟨k.1, lt_of_lt_of_le k.2 (Nat.le_of_lt_succ w.1.2)⟩ : Fin h').succ =
                  w.2 k) := by
              intro hPwr
              exact hnr ((hpred_iff _).2 ⟨hri0_eq, hPwr⟩)
            right
            refine ⟨⟨i.1, hic⟩, hnPwr, ?_⟩
            rwa [← he_eq]
          · left
            have hjKs : (e i).1 ∈ Ks := by
              have : (e i).1 = (erem ⟨i.1, (Finset.mem_union.1 i.2).resolve_left hiAll⟩).1 := by
                simp [e, toFun, hiAll]
              rw [this]
              exact (erem ⟨i.1, (Finset.mem_union.1 i.2).resolve_left hiAll⟩).2
            have hjnot : (e i).1 ∉ MsAll := Finset.disjoint_right.1 hdisj_Ks hjKs
            refine ⟨(e i).1, Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨hMs_sub (e i).2, hsj0⟩,
              fun hmem ↦ hjnot (Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _, hmem⟩)⟩, hPws⟩

/-- Existence of a perfect matching achieving exact equality on every HST subtree cut. -/
private lemma exists_tight_matching {n : ℕ} (S R : Fin n → HSTLeaf Δ h α hα) :
    ∃ π : Equiv.Perm (Fin n), ∀ v : HSTNode Δ h,
      (Finset.univ.filter fun i : Fin n ↦ v.inSubtree (R i) ∧ ¬ v.inSubtree (S (π i))).card =
        requestCount R v - serverCount S v ∧
      (Finset.univ.filter fun i : Fin n ↦ ¬ v.inSubtree (R i) ∧ v.inSubtree (S (π i))).card =
        serverCount S v - requestCount R v := by
  obtain ⟨Mr, Ms, e, hMr_sub, hMs_sub, hMr_card, hMs_card, hno⟩ :=
    exists_tight_partial_matching h (fun j ↦ (S j).coords) (fun i ↦ (R i).coords)
      Finset.univ Finset.univ
  have hMr_eq : Mr = Finset.univ :=
    Finset.eq_of_subset_of_card_le hMr_sub (by rw [hMr_card, min_self])
  have hMs_eq : Ms = Finset.univ :=
    Finset.eq_of_subset_of_card_le hMs_sub (by rw [hMs_card, min_self])
  let π : Equiv.Perm (Fin n) :=
    (Equiv.subtypeUnivEquiv (p := fun i ↦ i ∈ Mr) (fun i ↦ hMr_eq ▸ Finset.mem_univ i)).symm.trans
      (e.trans (Equiv.subtypeUnivEquiv (p := fun j ↦ j ∈ Ms) (fun j ↦ hMs_eq ▸ Finset.mem_univ j)))
  refine ⟨π, fun v ↦ ?_⟩
  obtain ⟨hr, hs⟩ := reqOut_sub_srvOut_eq S R π v
  have hnot_both : ¬ ((∃ i : Fin n, v.inSubtree (R i) ∧ ¬ v.inSubtree (S (π i))) ∧
      (∃ i : Fin n, ¬ v.inSubtree (R i) ∧ v.inSubtree (S (π i)))) := by
    rintro ⟨⟨i₁, h1r, h1s⟩, ⟨i₂, h2r, h2s⟩⟩
    exact hno v ⟨Or.inr ⟨⟨i₁, hMr_eq ▸ Finset.mem_univ i₁⟩, h1r, h1s⟩,
      Or.inr ⟨⟨i₂, hMr_eq ▸ Finset.mem_univ i₂⟩, h2r, h2s⟩⟩
  by_cases h1 : (Finset.univ.filter fun i : Fin n ↦
      v.inSubtree (R i) ∧ ¬ v.inSubtree (S (π i))).Nonempty
  · have h2 : (Finset.univ.filter fun i : Fin n ↦
        ¬ v.inSubtree (R i) ∧ v.inSubtree (S (π i))).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i₂ _ h2'
      rcases h1 with ⟨i₁, hi₁⟩
      exact hnot_both ⟨⟨i₁, (Finset.mem_filter.1 hi₁).2⟩, ⟨i₂, h2'⟩⟩
    omega
  · have h1' : (Finset.univ.filter fun i : Fin n ↦
        v.inSubtree (R i) ∧ ¬ v.inSubtree (S (π i))).card = 0 := by
      rw [Finset.card_eq_zero, Finset.not_nonempty_iff_eq_empty.1 h1]
    omega

/-- Exact closed-form formula for the minimum perfect matching cost `optCost S R` on an HST. -/
theorem optCost_hst_eq {n : ℕ} (S R : Fin n → HSTLeaf Δ h α hα) :
    optCost S R =
      ∑ j ∈ Finset.range h,
        α ^ (-((h - 1 - j : ℕ) : ℤ)) *
          ∑ w ∈ nodesAtHeight Δ h j,
            (((requestCount R w - serverCount S w : ℕ) : ℝ) +
             ((serverCount S w - requestCount R w : ℕ) : ℝ)) := by
  apply le_antisymm
  · obtain ⟨π, hπ⟩ := exists_tight_matching S R
    calc
      optCost S R ≤ matchingCost S R π := optCost_le_matchingCost S R π
      _ = ∑ j ∈ Finset.range h,
            α ^ (-((h - 1 - j : ℕ) : ℤ)) *
              ∑ w ∈ nodesAtHeight Δ h j, (crossBoundaryCount S R π w : ℝ) :=
          matchingCost_hst_eq_sum_cross S R π
      _ = _ := by
          refine Finset.sum_congr rfl fun j _ ↦ congrArg _ (Finset.sum_congr rfl fun w _ ↦ ?_)
          unfold crossBoundaryCount
          rw [(hπ w).1, (hπ w).2, Nat.cast_add]
  · rw [le_optCost_iff]
    exact fun π ↦ matchingCost_hst_ge_imbalance S R π

/-- Exact cut characterization of min-cost perfect matchings on an HST: `π` is min-cost iff it
achieves the exact minimum crossing count on every subtree `w`. -/
theorem isMinCostMatching_hst_iff {n : ℕ} (S R : Fin n → HSTLeaf Δ h α hα)
    (π : Equiv.Perm (Fin n)) :
    IsMinCostMatching S R π ↔
      ∀ (w : HSTNode Δ h),
        (Finset.univ.filter fun i : Fin n ↦ w.inSubtree (R i) ∧ ¬ w.inSubtree (S (π i))).card =
          requestCount R w - serverCount S w ∧
        (Finset.univ.filter fun i : Fin n ↦ ¬ w.inSubtree (R i) ∧ w.inSubtree (S (π i))).card =
          serverCount S w - requestCount R w := by
  rw [isMinCostMatching_iff, matchingCost_hst_eq_sum_cross, optCost_hst_eq]
  constructor
  · intro heq w
    have hdiff_zero :
        ∑ j ∈ Finset.range h,
          α ^ (-((h - 1 - j : ℕ) : ℤ)) *
            ∑ u ∈ nodesAtHeight Δ h j,
              ((crossBoundaryCount S R π u : ℝ) -
                (((requestCount R u - serverCount S u : ℕ) : ℝ) +
                 ((serverCount S u - requestCount R u : ℕ) : ℝ))) = 0 := by
      have h1 : ∀ j ∈ Finset.range h,
          α ^ (-((h - 1 - j : ℕ) : ℤ)) *
            ∑ u ∈ nodesAtHeight Δ h j,
              ((crossBoundaryCount S R π u : ℝ) -
                (((requestCount R u - serverCount S u : ℕ) : ℝ) +
                 ((serverCount S u - requestCount R u : ℕ) : ℝ))) =
          α ^ (-((h - 1 - j : ℕ) : ℤ)) *
            ∑ u ∈ nodesAtHeight Δ h j, (crossBoundaryCount S R π u : ℝ) -
          α ^ (-((h - 1 - j : ℕ) : ℤ)) *
            ∑ u ∈ nodesAtHeight Δ h j,
              (((requestCount R u - serverCount S u : ℕ) : ℝ) +
               ((serverCount S u - requestCount R u : ℕ) : ℝ)) := by
        intro j _; rw [Finset.sum_sub_distrib, mul_sub]
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, sub_eq_zero]
      exact heq
    rcases Nat.eq_zero_or_pos w.1.1 with hw0 | hwpos
    · have hall : ∀ u : HSTLeaf Δ h α hα, w.inSubtree u := by
        intro u k; have hk := k.2; omega
      have hr : requestCount R w = n := by
        rw [requestCount_eq_card]; simp [hall]
      have hs : serverCount S w = n := by
        rw [serverCount_eq_card]; simp [hall]
      simp [hall, hr, hs]
    · have hw_lt : w.height < h := by
        change h - w.1.1 < h; have := w.1.2; omega
      have houter : ∀ j ∈ Finset.range h,
          0 ≤ α ^ (-((h - 1 - j : ℕ) : ℤ)) *
            ∑ u ∈ nodesAtHeight Δ h j,
              ((crossBoundaryCount S R π u : ℝ) -
                (((requestCount R u - serverCount S u : ℕ) : ℝ) +
                 ((serverCount S u - requestCount R u : ℕ) : ℝ))) := fun j _ ↦
        mul_nonneg (zpow_nonneg (by linarith) _)
          (Finset.sum_nonneg fun u _ ↦ sub_nonneg.2 (crossBoundaryCount_ge_abs_diff S R π u))
      have hj_zero :=
        (Finset.sum_eq_zero_iff_of_nonneg houter).1 hdiff_zero w.height (Finset.mem_range.2 hw_lt)
      have hα_pos : 0 < α ^ (-((h - 1 - w.height : ℕ) : ℤ)) := zpow_pos (by linarith) _
      have hinner_zero :
          ∑ u ∈ nodesAtHeight Δ h w.height,
            ((crossBoundaryCount S R π u : ℝ) -
              (((requestCount R u - serverCount S u : ℕ) : ℝ) +
               ((serverCount S u - requestCount R u : ℕ) : ℝ))) = 0 :=
        (mul_eq_zero.1 hj_zero).resolve_left (ne_of_gt hα_pos)
      have hw_zero :=
        (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
          sub_nonneg.2 (crossBoundaryCount_ge_abs_diff S R π u)).1 hinner_zero w
          (mem_nodesAtHeight_iff.2 rfl)
      have hcross_eq : crossBoundaryCount S R π w =
          (requestCount R w - serverCount S w) + (serverCount S w - requestCount R w) := by
        exact_mod_cast sub_eq_zero.1 hw_zero
      obtain ⟨hr, hs⟩ := reqOut_sub_srvOut_eq S R π w
      unfold crossBoundaryCount at hcross_eq
      omega
  · intro hall
    refine Finset.sum_congr rfl fun j _ ↦ congrArg _ (Finset.sum_congr rfl fun w _ ↦ ?_)
    unfold crossBoundaryCount
    rw [(hall w).1, (hall w).2, Nat.cast_add]

/-- **Fact `fact:hst-opt-sol`** (`main.tex` lines 636–641): in any min-cost perfect matching `π`
on an HST, the number of matched pairs whose two endpoints lie in different child subtrees of an
internal node `v` (`v.1.1 < h`) equals
`min (∑ i, (r̂(c_i(v)) - ŝ(c_i(v)))^+) (∑ i, (ŝ(c_i(v)) - r̂(c_i(v)))^+)`. -/
theorem hst_opt_cross_subtree_count {n : ℕ} (S R : Fin n → HSTLeaf Δ h α hα)
    (π : Equiv.Perm (Fin n)) (hπ : IsMinCostMatching S R π)
    (v : HSTNode Δ h) (hv : v.1.1 < h) :
    (Finset.univ.filter fun k : Fin n ↦
        v.inSubtree (R k) ∧ v.inSubtree (S (π k)) ∧
          (R k).coords ⟨v.1.1, hv⟩ ≠ (S (π k)).coords ⟨v.1.1, hv⟩).card =
      min (∑ i : Fin Δ, (requestCount R (childNode v hv i) - serverCount S (childNode v hv i)))
          (∑ i : Fin Δ,
            (serverCount S (childNode v hv i) - requestCount R (childNode v hv i))) := by
  have hcut := (isMinCostMatching_hst_iff S R π).1 hπ
  set Q := Finset.univ.filter fun k : Fin n ↦
    v.inSubtree (R k) ∧ v.inSubtree (S (π k)) ∧
      (R k).coords ⟨v.1.1, hv⟩ ≠ (S (π k)).coords ⟨v.1.1, hv⟩
  have hA : ∑ i : Fin Δ, (requestCount R (childNode v hv i) - serverCount S (childNode v hv i)) =
      Q.card + (requestCount R v - serverCount S v) := by
    have hchild : ∀ i : Fin Δ,
        requestCount R (childNode v hv i) - serverCount S (childNode v hv i) =
          (Finset.univ.filter fun k : Fin n ↦
            (childNode v hv i).inSubtree (R k) ∧ ¬ (childNode v hv i).inSubtree (S (π k))).card :=
      fun i ↦ (hcut (childNode v hv i)).1.symm
    simp_rw [hchild]
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin Δ)) : Set (Fin Δ))
        (fun i : Fin Δ ↦ Finset.univ.filter fun k : Fin n ↦
          (childNode v hv i).inSubtree (R k) ∧ ¬ (childNode v hv i).inSubtree (S (π k))) := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro k hk1 hk2
      exact childNode_disjoint v hv hij (R k)
        ⟨(Finset.mem_filter.1 hk1).2.1, (Finset.mem_filter.1 hk2).2.1⟩
    rw [← Finset.card_biUnion hdisj, ← (hcut v).1]
    have hpart : (Finset.univ.biUnion fun i : Fin Δ ↦ Finset.univ.filter fun k : Fin n ↦
          (childNode v hv i).inSubtree (R k) ∧ ¬ (childNode v hv i).inSubtree (S (π k))) =
        Q ∪ (Finset.univ.filter fun k : Fin n ↦ v.inSubtree (R k) ∧ ¬ v.inSubtree (S (π k))) := by
      ext k
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
        Finset.mem_union, childNode_inSubtree_iff, Q]
      constructor
      · rintro ⟨i, ⟨hvr, hrc⟩, hns⟩
        by_cases hvs : v.inSubtree (S (π k))
        · left; refine ⟨hvr, hvs, fun heq ↦ hns ⟨hvs, heq.symm.trans hrc⟩⟩
        · right; exact ⟨hvr, hvs⟩
      · rintro (⟨hvr, hvs, hne⟩ | ⟨hvr, hns⟩)
        · exact ⟨(R k).coords ⟨v.1.1, hv⟩, ⟨hvr, rfl⟩, fun ⟨_, heq⟩ ↦ hne heq.symm⟩
        · exact ⟨(R k).coords ⟨v.1.1, hv⟩, ⟨hvr, rfl⟩, fun ⟨hvs, _⟩ ↦ hns hvs⟩
    have hd : Disjoint Q
        (Finset.univ.filter fun k : Fin n ↦ v.inSubtree (R k) ∧ ¬ v.inSubtree (S (π k))) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      exact (Finset.mem_filter.1 hk2).2.2 (Finset.mem_filter.1 hk1).2.2.1
    rw [hpart, Finset.card_union_of_disjoint hd]
  have hB : ∑ i : Fin Δ, (serverCount S (childNode v hv i) - requestCount R (childNode v hv i)) =
      Q.card + (serverCount S v - requestCount R v) := by
    have hchild : ∀ i : Fin Δ,
        serverCount S (childNode v hv i) - requestCount R (childNode v hv i) =
          (Finset.univ.filter fun k : Fin n ↦
            ¬ (childNode v hv i).inSubtree (R k) ∧ (childNode v hv i).inSubtree (S (π k))).card :=
      fun i ↦ (hcut (childNode v hv i)).2.symm
    simp_rw [hchild]
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin Δ)) : Set (Fin Δ))
        (fun i : Fin Δ ↦ Finset.univ.filter fun k : Fin n ↦
          ¬ (childNode v hv i).inSubtree (R k) ∧ (childNode v hv i).inSubtree (S (π k))) := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro k hk1 hk2
      exact childNode_disjoint v hv hij (S (π k))
        ⟨(Finset.mem_filter.1 hk1).2.2, (Finset.mem_filter.1 hk2).2.2⟩
    rw [← Finset.card_biUnion hdisj, ← (hcut v).2]
    have hpart : (Finset.univ.biUnion fun i : Fin Δ ↦ Finset.univ.filter fun k : Fin n ↦
          ¬ (childNode v hv i).inSubtree (R k) ∧ (childNode v hv i).inSubtree (S (π k))) =
        Q ∪ (Finset.univ.filter fun k : Fin n ↦ ¬ v.inSubtree (R k) ∧ v.inSubtree (S (π k))) := by
      ext k
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
        Finset.mem_union, childNode_inSubtree_iff, Q]
      constructor
      · rintro ⟨i, hnr, ⟨hvs, hsc⟩⟩
        by_cases hvr : v.inSubtree (R k)
        · left; refine ⟨hvr, hvs, fun heq ↦ hnr ⟨hvr, heq.trans hsc⟩⟩
        · right; exact ⟨hvr, hvs⟩
      · rintro (⟨hvr, hvs, hne⟩ | ⟨hnr, hvs⟩)
        · exact ⟨(S (π k)).coords ⟨v.1.1, hv⟩, fun ⟨_, heq⟩ ↦ hne heq, ⟨hvs, rfl⟩⟩
        · exact ⟨(S (π k)).coords ⟨v.1.1, hv⟩, fun ⟨hvr, _⟩ ↦ hnr hvr, ⟨hvs, rfl⟩⟩
    have hd : Disjoint Q
        (Finset.univ.filter fun k : Fin n ↦ ¬ v.inSubtree (R k) ∧ v.inSubtree (S (π k))) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      exact (Finset.mem_filter.1 hk2).2.1 (Finset.mem_filter.1 hk1).2.1
    rw [hpart, Finset.card_union_of_disjoint hd]
  rw [hA, hB]
  omega

/-- Exact level-crossing identity in any min-cost matching `π` on an HST: for every internal node
`v` (`v.1.1 < h`), the number of requests `k` in `T_v` whose matched server has
`lcaHeight (R k) (S (π k)) ≥ v.height` equals `∑ i, (r̂(c_i(v)) - ŝ(c_i(v)))^+`. -/
theorem hst_opt_lcaHeight_ge_count {n : ℕ} (S R : Fin n → HSTLeaf Δ h α hα)
    (π : Equiv.Perm (Fin n)) (hπ : IsMinCostMatching S R π)
    (v : HSTNode Δ h) (hv : v.1.1 < h) :
    (Finset.univ.filter fun k : Fin n ↦
        v.inSubtree (R k) ∧ v.height ≤ HSTLeaf.lcaHeight (R k) (S (π k))).card =
      ∑ i : Fin Δ, (requestCount R (childNode v hv i) - serverCount S (childNode v hv i)) := by
  have hcut := (isMinCostMatching_hst_iff S R π).1 hπ
  have hchild : ∀ i : Fin Δ,
      requestCount R (childNode v hv i) - serverCount S (childNode v hv i) =
        (Finset.univ.filter fun k : Fin n ↦
          (childNode v hv i).inSubtree (R k) ∧ ¬ (childNode v hv i).inSubtree (S (π k))).card :=
    fun i ↦ (hcut (childNode v hv i)).1.symm
  simp_rw [hchild]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin Δ)) : Set (Fin Δ))
      (fun i : Fin Δ ↦ Finset.univ.filter fun k : Fin n ↦
        (childNode v hv i).inSubtree (R k) ∧ ¬ (childNode v hv i).inSubtree (S (π k))) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro k hk1 hk2
    exact childNode_disjoint v hv hij (R k)
      ⟨(Finset.mem_filter.1 hk1).2.1, (Finset.mem_filter.1 hk2).2.1⟩
  rw [← Finset.card_biUnion hdisj]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
    childNode_inSubtree_iff, HSTLeaf.lcaHeight_eq]
  have hv_h : v.height = h - v.1.1 := rfl
  have hlca_le : HSTLeaf.lcaDepth (R k) (S (π k)) ≤ h := HSTLeaf.lcaDepth_le _ _
  constructor
  · rintro ⟨hvr, hge⟩
    refine ⟨(R k).coords ⟨v.1.1, hv⟩, ⟨hvr, rfl⟩, fun ⟨hvs, hsc⟩ ↦ ?_⟩
    have hagree : v.1.1 + 1 ≤ HSTLeaf.lcaDepth (R k) (S (π k)) := by
      refine HSTLeaf.le_lcaDepth_of_agree hv fun r hr ↦ ?_
      by_cases hlt : r.1 < v.1.1
      · exact (hvr ⟨r.1, hlt⟩).trans (hvs ⟨r.1, hlt⟩).symm
      · have heq : r = ⟨v.1.1, hv⟩ := Fin.ext (by dsimp only; omega)
        subst heq; exact hsc.symm
    omega
  · rintro ⟨i, ⟨hvr, hrc⟩, hns⟩
    refine ⟨hvr, ?_⟩
    by_contra hlt
    have hge_d : v.1.1 + 1 ≤ HSTLeaf.lcaDepth (R k) (S (π k)) := by omega
    apply hns
    refine ⟨fun r ↦ ?_, ?_⟩
    · have hlt' : r.1 < HSTLeaf.lcaDepth (R k) (S (π k)) := by have := r.2; omega
      exact (HSTLeaf.coords_eq_of_lt_lcaDepth hlt').symm.trans (hvr r)
    · have hlt' : (⟨v.1.1, hv⟩ : Fin h).1 < HSTLeaf.lcaDepth (R k) (S (π k)) := by
        dsimp only; omega
      exact (HSTLeaf.coords_eq_of_lt_lcaDepth hlt').symm.trans hrc

end HSTOptMatching

end Papers.arxiv_2510_20288
