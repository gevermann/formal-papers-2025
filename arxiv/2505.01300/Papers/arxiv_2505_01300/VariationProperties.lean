module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianrui Zhang, "Differentiation theorems for
   BV functions of several variables, and applications", arXiv:2505.01300 (October 2025 revision),
   https://arxiv.org/abs/2505.01300. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original author
   is implied. See README.md. -/

public import Papers.arxiv_2505_01300.TotalVariation

/-!
# Properties and Splitting Additivity of Total Variation

This module develops subbox inequalities, the interior-disjoint rectangle characterization,
algebraic and monotonicity properties, exact evaluation on jointly monotone functions, and
coordinatewise hyperplane splitting additivity for Hardy-Krause total variation.

## Main declarations

* `Papers.arxiv_2505_01300.sum_eTotalVariation_le_of_pairwiseDisjoint_interior`,
  `Papers.arxiv_2505_01300.eTotalVariation_eq_iSup_pairwiseDisjoint_interior`,
  `Papers.arxiv_2505_01300.sum_totalVariation_le_of_pairwiseDisjoint_interior`,
  `Papers.arxiv_2505_01300.sum_abs_jointIncrement_le_totalVariation`.
* `Papers.arxiv_2505_01300.IsJointBVOn.add`,
  `Papers.arxiv_2505_01300.IsJointBVOn.sub`,
  `Papers.arxiv_2505_01300.IsJointBVOn.smul`,
  `Papers.arxiv_2505_01300.IsJointBVOn.mono_rect`.
* `Papers.arxiv_2505_01300.IsJointMonotoneOn.eTotalVariation_eq`,
  `Papers.arxiv_2505_01300.IsJointMonotoneOn.isJointBVOn`,
  `Papers.arxiv_2505_01300.IsJointMonotoneOn.totalVariation_eq`.
* `Papers.arxiv_2505_01300.eTotalVariation_split_coord`,
  `Papers.arxiv_2505_01300.isJointBVOn_split_coord_iff`,
  `Papers.arxiv_2505_01300.totalVariation_split_coord`.

## Source correspondence

Formalized from `main.tex` (Section 1, lines 78–87; coordinatewise
additivity stepping toward Lemma 2.3 and Theorem 1.4 at lines 632–701).
-/

public section

open Filter Set MeasureTheory
open scoped Topology BoxIntegral ENNReal Function

namespace Papers.arxiv_2505_01300

section PrepartitionBounds

variable {n : ℕ}

private def box_of_prepartition_subset {I J : BoxIntegral.Box (Fin n)} (hJI : J ≤ I)
    (π : BoxIntegral.Prepartition J) : BoxIntegral.Prepartition I where
  boxes := π.boxes
  le_of_mem' _ hK := (π.le_of_mem hK).trans hJI
  pairwiseDisjoint := π.pairwiseDisjoint

private lemma sum_eTotalVariation_le_prepartition_aux (f : (Fin n → ℝ) → ℝ)
    {I : BoxIntegral.Box (Fin n)} {κ : Type*} (B : κ → BoxIntegral.Box (Fin n))
    (hB_le : ∀ k, B k ≤ I)
    (hB_disj : Pairwise (Disjoint on fun k ↦ (B k : Set (Fin n → ℝ))))
    (s : Finset κ) :
    ∀ π : BoxIntegral.Prepartition I,
      Disjoint π.iUnion (⋃ k ∈ s, (B k : Set (Fin n → ℝ))) →
      (∑ J ∈ π.boxes, ENNReal.ofReal |jointIncrement f J.lower J.upper|) +
          ∑ k ∈ s, eTotalVariation f (B k).lower (B k).upper ≤
        eTotalVariation f I.lower I.upper := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro π _
    rw [Finset.sum_empty, add_zero, eTotalVariation_eq_iSup_prepartition f I.lower_lt_upper]
    exact le_iSup (fun π : BoxIntegral.Prepartition I ↦
      ∑ J ∈ π.boxes, ENNReal.ofReal |jointIncrement f J.lower J.upper|) π
  | insert k s hk ih =>
    intro π hdisj
    have hdisj_k : Disjoint π.iUnion (B k : Set (Fin n → ℝ)) :=
      hdisj.mono_right fun x hx ↦ Set.mem_biUnion (Finset.mem_insert_self k s) hx
    have hdisj_s : Disjoint π.iUnion (⋃ j ∈ s, (B j : Set (Fin n → ℝ))) :=
      hdisj.mono_right (Set.biUnion_subset_biUnion_left (Finset.subset_insert k s))
    rw [Finset.sum_insert hk, ← add_assoc]
    have hvar_k : eTotalVariation f (B k).lower (B k).upper =
        ⨆ πk : BoxIntegral.Prepartition (B k),
          ∑ J ∈ πk.boxes, ENNReal.ofReal |jointIncrement f J.lower J.upper| :=
      eTotalVariation_eq_iSup_prepartition f (B k).lower_lt_upper
    rw [hvar_k, ENNReal.add_iSup, ENNReal.iSup_add]
    refine iSup_le fun πk ↦ ?_
    have hdisj_boxes : Disjoint π.boxes πk.boxes := by
      refine Finset.disjoint_left.mpr fun J hJ₁ hJ₂ ↦ ?_
      exact hdisj_k.le_bot ⟨π.subset_iUnion hJ₁ J.upper_mem,
        πk.iUnion_subset (πk.subset_iUnion hJ₂ J.upper_mem)⟩
    let πk' := box_of_prepartition_subset (hB_le k) πk
    have hdisj_union : Disjoint π.iUnion πk'.iUnion :=
      hdisj_k.mono_right πk.iUnion_subset
    let π' := π.disjUnion πk' hdisj_union
    have hdisj'_s : Disjoint π'.iUnion (⋃ j ∈ s, (B j : Set (Fin n → ℝ))) := by
      rw [BoxIntegral.Prepartition.iUnion_disjUnion]
      refine Disjoint.union_left hdisj_s ?_
      refine Set.disjoint_iUnion₂_right.mpr fun j hj ↦ ?_
      have hne : k ≠ j := fun h ↦ hk (h ▸ hj)
      exact (hB_disj hne).mono_left πk.iUnion_subset
    have hsum_eq :
        (∑ J ∈ π.boxes, ENNReal.ofReal |jointIncrement f J.lower J.upper|) +
            ∑ J ∈ πk.boxes, ENNReal.ofReal |jointIncrement f J.lower J.upper| =
          ∑ J ∈ π'.boxes, ENNReal.ofReal |jointIncrement f J.lower J.upper| := by
      change _ = ∑ J ∈ π.boxes ∪ πk.boxes, ENNReal.ofReal |jointIncrement f J.lower J.upper|
      rw [Finset.sum_union hdisj_boxes]
    rw [hsum_eq]
    exact ih π' hdisj'_s

/-- For any finite collection of closed sub-rectangles `Icc (c k) (d k) ⊆ Icc a b` with pairwise
disjoint interiors, the sum of `eTotalVariation f (c k) (d k)` is at most
`eTotalVariation f a b`. -/
theorem sum_eTotalVariation_le_of_pairwiseDisjoint_interior {κ : Type*} [Fintype κ]
    (f : (Fin n → ℝ) → ℝ) {a b : Fin n → ℝ} {c d : κ → Fin n → ℝ}
    (hcd : ∀ k, c k ≤ d k) (hsub : ∀ k, Icc (c k) (d k) ⊆ Icc a b)
    (hdisj : Pairwise (Disjoint on fun k ↦ interior (Icc (c k) (d k)))) :
    ∑ k : κ, eTotalVariation f (c k) (d k) ≤ eTotalVariation f a b := by
  classical
  by_cases hab_lt : ∀ i, a i < b i
  · let I : BoxIntegral.Box (Fin n) := ⟨a, b, hab_lt⟩
    let posK := Finset.univ.filter fun k : κ ↦ ∀ i, c k i < d k i
    have hsplit : (∑ k : κ, eTotalVariation f (c k) (d k)) =
        ∑ k ∈ posK, eTotalVariation f (c k) (d k) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : κ ↦ ∀ i, c k i < d k i)]
      have hdeg : ∑ k ∈ Finset.univ.filter (fun k : κ ↦ ¬∀ i, c k i < d k i),
          eTotalVariation f (c k) (d k) = 0 :=
        Finset.sum_eq_zero fun k hk ↦
          eTotalVariation_eq_zero_of_not_lt f (Finset.mem_filter.mp hk).2
      rw [hdeg, add_zero]
    let B : {k : κ // k ∈ posK} → BoxIntegral.Box (Fin n) := fun k ↦
      ⟨c k.1, d k.1, (Finset.mem_filter.mp k.2).2⟩
    have hB_le : ∀ k, B k ≤ I := fun k ↦ BoxIntegral.Box.le_iff_Icc.mpr (hsub k.1)
    have hB_disj := pairwise_disjoint_box_of_interior B
      (hdisj.comp_of_injective Subtype.coe_injective)
    have hattach : ∑ k ∈ posK, eTotalVariation f (c k) (d k) =
        ∑ k : {k : κ // k ∈ posK}, eTotalVariation f (B k).lower (B k).upper := by
      rw [← Finset.sum_attach posK (fun k ↦ eTotalVariation f (c k) (d k))]; rfl
    rw [hsplit, hattach]
    have haux := sum_eTotalVariation_le_prepartition_aux f B hB_le hB_disj Finset.univ ⊥
      (by simp)
    simpa using haux
  · push Not at hab_lt
    rcases hab_lt with ⟨i₀, hi₀⟩
    have hzero : ∑ k : κ, eTotalVariation f (c k) (d k) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hc := hsub k (left_mem_Icc.mpr (hcd k))
      have hd := hsub k (right_mem_Icc.mpr (hcd k))
      exact eTotalVariation_eq_zero_of_le f ((hd.2 i₀).trans (hi₀.trans (hc.1 i₀)))
    rw [hzero]
    exact zero_le

/-- `eTotalVariation f a b` equals the supremum over all finite collections of closed
sub-rectangles inside `Icc a b` with pairwise disjoint interiors. -/
theorem eTotalVariation_eq_iSup_pairwiseDisjoint_interior (f : (Fin n → ℝ) → ℝ)
    (a b : Fin n → ℝ) :
    eTotalVariation f a b =
      ⨆ (m : ℕ) (c : Fin m → Fin n → ℝ) (d : Fin m → Fin n → ℝ)
        (_ : ∀ k, c k ≤ d k) (_ : ∀ k, Icc (c k) (d k) ⊆ Icc a b)
        (_ : Pairwise (Disjoint on fun k ↦ interior (Icc (c k) (d k)))),
        ∑ k : Fin m, ENNReal.ofReal |jointIncrement f (c k) (d k)| := by
  classical
  refine le_antisymm ?_ ?_
  · by_cases hab_lt : ∀ i, a i < b i
    · rw [eTotalVariation_eq_iSup_prepartition f hab_lt]
      refine iSup_le fun π ↦ ?_
      let m := π.boxes.card
      let e : Fin m ≃ π.boxes := (π.boxes.equivFin).symm
      let c : Fin m → Fin n → ℝ := fun k ↦ (e k).1.lower
      let d : Fin m → Fin n → ℝ := fun k ↦ (e k).1.upper
      have hcd : ∀ k, c k ≤ d k := fun k ↦ (e k).1.lower_le_upper
      have hsub : ∀ k, Icc (c k) (d k) ⊆ Icc a b :=
        fun k ↦ BoxIntegral.Box.le_iff_Icc.mp (π.le_of_mem (e k).2)
      have hdisj : Pairwise (Disjoint on fun k ↦ interior (Icc (c k) (d k))) := by
        intro k₁ k₂ hne
        have hbox_ne : (e k₁).1 ≠ (e k₂).1 := fun h ↦ hne (e.injective (Subtype.ext h))
        have hbox_disj := π.disjoint_coe_of_mem (e k₁).2 (e k₂).2 hbox_ne
        have hint_sub : ∀ k, interior (Icc (c k) (d k)) ⊆ ((e k).1 : Set (Fin n → ℝ)) := by
          intro k x hx
          rw [← pi_univ_Icc, interior_pi_set Set.finite_univ] at hx
          intro i
          have hxi := hx i trivial
          dsimp only at hxi
          rw [interior_Icc] at hxi
          exact Ioo_subset_Ioc_self hxi
        exact hbox_disj.mono (hint_sub k₁) (hint_sub k₂)
      refine le_iSup_of_le m <| le_iSup_of_le c <| le_iSup_of_le d <|
        le_iSup_of_le hcd <| le_iSup_of_le hsub <| le_iSup_of_le hdisj ?_
      have hsum : ∑ J ∈ π.boxes, ENNReal.ofReal |jointIncrement f J.lower J.upper| =
          ∑ k : Fin m, ENNReal.ofReal |jointIncrement f (c k) (d k)| := by
        rw [← Finset.sum_attach π.boxes (fun J ↦ ENNReal.ofReal |jointIncrement f J.lower J.upper|)]
        exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
      exact le_of_eq hsum
    · rw [eTotalVariation_eq_zero_of_not_lt f hab_lt]
      exact zero_le
  · refine iSup_le fun m ↦ iSup_le fun c ↦ iSup_le fun d ↦
      iSup_le fun hcd ↦ iSup_le fun hsub ↦ iSup_le fun hdisj ↦ ?_
    calc
      ∑ k : Fin m, ENNReal.ofReal |jointIncrement f (c k) (d k)|
          ≤ ∑ k : Fin m, eTotalVariation f (c k) (d k) :=
          Finset.sum_le_sum fun k _ ↦ ofReal_abs_jointIncrement_le_eTotalVariation f (hcd k)
      _ ≤ eTotalVariation f a b :=
          sum_eTotalVariation_le_of_pairwiseDisjoint_interior f hcd hsub hdisj

/-- For any finite collection of closed sub-rectangles `Icc (c k) (d k) ⊆ Icc a b` with pairwise
disjoint interiors, the sum of `totalVariation f (c k) (d k)` is bounded by
`totalVariation f a b` when `IsJointBVOn f a b`. -/
theorem sum_totalVariation_le_of_pairwiseDisjoint_interior {κ : Type*} [Fintype κ]
    {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ} (hf : IsJointBVOn f a b)
    {c d : κ → Fin n → ℝ} (hcd : ∀ k, c k ≤ d k) (hsub : ∀ k, Icc (c k) (d k) ⊆ Icc a b)
    (hdisj : Pairwise (Disjoint on fun k ↦ interior (Icc (c k) (d k)))) :
    ∑ k : κ, totalVariation f (c k) (d k) ≤ totalVariation f a b := by
  have hle := sum_eTotalVariation_le_of_pairwiseDisjoint_interior f hcd hsub hdisj
  have hfin : ∀ k ∈ (Finset.univ : Finset κ), eTotalVariation f (c k) (d k) ≠ ⊤ := fun k _ ↦
    ((Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ k)).trans hle
      |>.trans_lt hf.eTotalVariation_lt_top).ne
  simp only [totalVariation_def]
  rw [← ENNReal.toReal_sum hfin]
  exact ENNReal.toReal_mono hf.eTotalVariation_ne_top hle

/-- For any finite collection of closed sub-rectangles `Icc (c k) (d k) ⊆ Icc a b` with pairwise
disjoint interiors, the sum of `|jointIncrement f (c k) (d k)|` is bounded by
`totalVariation f a b` when `IsJointBVOn f a b`. -/
theorem sum_abs_jointIncrement_le_totalVariation {κ : Type*} [Fintype κ]
    {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ} (hf : IsJointBVOn f a b)
    {c d : κ → Fin n → ℝ} (hcd : ∀ k, c k ≤ d k) (hsub : ∀ k, Icc (c k) (d k) ⊆ Icc a b)
    (hdisj : Pairwise (Disjoint on fun k ↦ interior (Icc (c k) (d k)))) :
    ∑ k : κ, |jointIncrement f (c k) (d k)| ≤ totalVariation f a b := by
  have hle : ∑ k : κ, ENNReal.ofReal |jointIncrement f (c k) (d k)| ≤ eTotalVariation f a b :=
    (Finset.sum_le_sum fun k _ ↦ ofReal_abs_jointIncrement_le_eTotalVariation f (hcd k)).trans
      (sum_eTotalVariation_le_of_pairwiseDisjoint_interior f hcd hsub hdisj)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _),
    ENNReal.ofReal_le_iff_le_toReal hf.eTotalVariation_ne_top] at hle
  rwa [totalVariation_def]

end PrepartitionBounds

section AlgebraicAndMono

variable {n : ℕ}

/-! ### Congruence, algebraic laws, rectangle monotonicity, and joint monotonicity -/

/-- Extended total variation depends only on the values of `f` on `Icc a b`. -/
theorem eTotalVariation_congr {f g : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hfg : EqOn f g (Icc a b)) : eTotalVariation f a b = eTotalVariation g a b := by
  by_cases hab_lt : ∀ i, a i < b i
  · rw [eTotalVariation_def, eTotalVariation_def]
    refine iSup_congr fun N ↦ iSup_congr fun hN ↦ iSup_congr fun x ↦
      iSup_congr fun hx ↦ iSup_congr fun ha ↦ iSup_congr fun hb ↦ ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hle : (fun i ↦ x i (k i).castSucc) ≤ (fun i ↦ x i (k i).succ) :=
      fun i ↦ (hx i).monotone (k i).castSucc_lt_succ.le
    have hsub : Icc (fun i ↦ x i (k i).castSucc) (fun i ↦ x i (k i).succ) ⊆ Icc a b :=
      Icc_subset_Icc (fun i ↦ ha i ▸ (hx i).monotone (Fin.zero_le _))
        (fun i ↦ hb i ▸ (hx i).monotone (Fin.le_last _))
    rw [jointIncrement_congr hle (hfg.mono hsub)]
  · rw [eTotalVariation_eq_zero_of_not_lt f hab_lt, eTotalVariation_eq_zero_of_not_lt g hab_lt]

/-- Bounded variation is invariant under equality on `Icc a b`. -/
theorem IsJointBVOn.congr {f g : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hf : IsJointBVOn f a b) (hfg : EqOn f g (Icc a b)) : IsJointBVOn g a b := by
  rw [isJointBVOn_iff, ← eTotalVariation_congr hfg]; exact hf.eTotalVariation_lt_top

/-- Real-valued total variation depends only on the values of `f` on `Icc a b`. -/
theorem totalVariation_congr {f g : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hfg : EqOn f g (Icc a b)) : totalVariation f a b = totalVariation g a b := by
  simp only [totalVariation_def, eTotalVariation_congr hfg]

/-- Subadditivity of `eTotalVariation` under pointwise addition. -/
theorem eTotalVariation_add_le (f g : (Fin n → ℝ) → ℝ) (a b : Fin n → ℝ) :
    eTotalVariation (f + g) a b ≤ eTotalVariation f a b + eTotalVariation g a b := by
  rw [eTotalVariation_def]
  refine iSup₂_le fun N hN ↦ iSup_le fun x ↦ iSup_le fun hx ↦
    iSup_le fun ha ↦ iSup_le fun hb ↦ ?_
  have hterm : ∀ k : Fin n → Fin N,
      ENNReal.ofReal |jointIncrement (f + g)
          (fun i ↦ x i (k i).castSucc) (fun i ↦ x i (k i).succ)| ≤
        ENNReal.ofReal |jointIncrement f
            (fun i ↦ x i (k i).castSucc) (fun i ↦ x i (k i).succ)| +
          ENNReal.ofReal |jointIncrement g
            (fun i ↦ x i (k i).castSucc) (fun i ↦ x i (k i).succ)| := fun k ↦ by
    rw [jointIncrement_add, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)
  calc
    ∑ k : Fin n → Fin N, ENNReal.ofReal |jointIncrement (f + g)
          (fun i ↦ x i (k i).castSucc) (fun i ↦ x i (k i).succ)|
        ≤ ∑ k : Fin n → Fin N,
            (ENNReal.ofReal |jointIncrement f
                (fun i ↦ x i (k i).castSucc) (fun i ↦ x i (k i).succ)| +
              ENNReal.ofReal |jointIncrement g
                (fun i ↦ x i (k i).castSucc) (fun i ↦ x i (k i).succ)|) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (∑ k : Fin n → Fin N, ENNReal.ofReal |jointIncrement f
            (fun i ↦ x i (k i).castSucc) (fun i ↦ x i (k i).succ)|) +
          (∑ k : Fin n → Fin N, ENNReal.ofReal |jointIncrement g
            (fun i ↦ x i (k i).castSucc) (fun i ↦ x i (k i).succ)|) :=
        Finset.sum_add_distrib
    _ ≤ eTotalVariation f a b + eTotalVariation g a b := by
        refine add_le_add ?_ ?_ <;> rw [eTotalVariation_def] <;>
          exact le_iSup₂_of_le N hN <| le_iSup_of_le x <| le_iSup_of_le hx <|
            le_iSup_of_le ha <| le_iSup_of_le hb le_rfl

/-- Sum of two BV functions is BV on `Icc a b`. -/
theorem IsJointBVOn.add {f g : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hf : IsJointBVOn f a b) (hg : IsJointBVOn g a b) : IsJointBVOn (f + g) a b := by
  rw [isJointBVOn_iff]
  exact (eTotalVariation_add_le f g a b).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hf.eTotalVariation_lt_top, hg.eTotalVariation_lt_top⟩)

/-- Subadditivity of `totalVariation` for BV functions. -/
theorem totalVariation_add_le {f g : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hf : IsJointBVOn f a b) (hg : IsJointBVOn g a b) :
    totalVariation (f + g) a b ≤ totalVariation f a b + totalVariation g a b := by
  simp only [totalVariation_def]
  rw [← ENNReal.toReal_add hf.eTotalVariation_ne_top hg.eTotalVariation_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨hf.eTotalVariation_ne_top, hg.eTotalVariation_ne_top⟩) (eTotalVariation_add_le f g a b)

@[simp]
theorem eTotalVariation_neg (f : (Fin n → ℝ) → ℝ) (a b : Fin n → ℝ) :
    eTotalVariation (-f) a b = eTotalVariation f a b := by
  simp only [eTotalVariation_def, jointIncrement_neg, abs_neg]

theorem isJointBVOn_neg_iff (f : (Fin n → ℝ) → ℝ) (a b : Fin n → ℝ) :
    IsJointBVOn (-f) a b ↔ IsJointBVOn f a b := by
  simp only [isJointBVOn_iff, eTotalVariation_neg]

/-- Negation preserves bounded variation on `Icc a b`. -/
theorem IsJointBVOn.neg {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hf : IsJointBVOn f a b) : IsJointBVOn (-f) a b :=
  (isJointBVOn_neg_iff f a b).mpr hf

@[simp]
theorem totalVariation_neg (f : (Fin n → ℝ) → ℝ) (a b : Fin n → ℝ) :
    totalVariation (-f) a b = totalVariation f a b := by
  simp only [totalVariation_def, eTotalVariation_neg]

/-- Triangle inequality for `eTotalVariation` under subtraction. -/
theorem eTotalVariation_sub_le (f g : (Fin n → ℝ) → ℝ) (a b : Fin n → ℝ) :
    eTotalVariation (f - g) a b ≤ eTotalVariation f a b + eTotalVariation g a b := by
  rw [sub_eq_add_neg, ← eTotalVariation_neg g a b]
  exact eTotalVariation_add_le f (-g) a b

/-- Difference of two BV functions is BV on `Icc a b`. -/
theorem IsJointBVOn.sub {f g : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hf : IsJointBVOn f a b) (hg : IsJointBVOn g a b) : IsJointBVOn (f - g) a b := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

/-- Triangle inequality for `totalVariation` under subtraction of BV functions. -/
theorem totalVariation_sub_le {f g : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hf : IsJointBVOn f a b) (hg : IsJointBVOn g a b) :
    totalVariation (f - g) a b ≤ totalVariation f a b + totalVariation g a b := by
  rw [sub_eq_add_neg, ← totalVariation_neg g a b]
  exact totalVariation_add_le hf hg.neg

/-- Scaling law for `eTotalVariation`. -/
theorem eTotalVariation_smul (c : ℝ) (f : (Fin n → ℝ) → ℝ) (a b : Fin n → ℝ) :
    eTotalVariation (c • f) a b = ENNReal.ofReal |c| * eTotalVariation f a b := by
  simp only [eTotalVariation_def, jointIncrement_smul, abs_mul, ENNReal.ofReal_mul (abs_nonneg c),
    ← Finset.mul_sum, ENNReal.mul_iSup]

/-- Scalar multiplication preserves bounded variation on `Icc a b`. -/
theorem IsJointBVOn.smul {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hf : IsJointBVOn f a b) (c : ℝ) : IsJointBVOn (c • f) a b := by
  rw [isJointBVOn_iff, eTotalVariation_smul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eTotalVariation_lt_top

/-- Scaling law for `totalVariation`. -/
theorem totalVariation_smul (c : ℝ) (f : (Fin n → ℝ) → ℝ) (a b : Fin n → ℝ) :
    totalVariation (c • f) a b = |c| * totalVariation f a b := by
  rw [totalVariation_def, eTotalVariation_smul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg c), totalVariation_def]

/-- Monotonicity of `eTotalVariation` with respect to sub-rectangle inclusion. -/
theorem eTotalVariation_mono_rect (f : (Fin n → ℝ) → ℝ) {a b c d : Fin n → ℝ}
    (hac : a ≤ c) (hdb : d ≤ b) : eTotalVariation f c d ≤ eTotalVariation f a b := by
  by_cases hcd_lt : ∀ i, c i < d i
  · rw [eTotalVariation_eq_iSup_pairwiseDisjoint_interior f c d,
      eTotalVariation_eq_iSup_pairwiseDisjoint_interior f a b]
    have hIcc : Icc c d ⊆ Icc a b := Icc_subset_Icc hac hdb
    refine iSup_le fun m ↦ iSup_le fun u ↦ iSup_le fun v ↦ iSup_le fun huv ↦
      iSup_le fun hsub ↦ iSup_le fun hdisj ↦ ?_
    exact le_iSup_of_le m <| le_iSup_of_le u <| le_iSup_of_le v <|
      le_iSup_of_le huv <| le_iSup_of_le (fun k ↦ (hsub k).trans hIcc) <|
      le_iSup_of_le hdisj le_rfl
  · rw [eTotalVariation_eq_zero_of_not_lt f hcd_lt]
    exact zero_le

/-- Restriction of a BV function to a sub-rectangle `Icc c d ⊆ Icc a b` is BV. -/
theorem IsJointBVOn.mono_rect {f : (Fin n → ℝ) → ℝ} {a b c d : Fin n → ℝ}
    (hf : IsJointBVOn f a b) (hac : a ≤ c) (hdb : d ≤ b) : IsJointBVOn f c d := by
  rw [isJointBVOn_iff]
  exact (eTotalVariation_mono_rect f hac hdb).trans_lt hf.eTotalVariation_lt_top

/-- Monotonicity of `totalVariation` under sub-rectangle inclusion when `IsJointBVOn f a b`. -/
theorem totalVariation_mono_rect {f : (Fin n → ℝ) → ℝ} {a b c d : Fin n → ℝ}
    (hf : IsJointBVOn f a b) (hac : a ≤ c) (hdb : d ≤ b) :
    totalVariation f c d ≤ totalVariation f a b := by
  simp only [totalVariation_def]
  exact ENNReal.toReal_mono hf.eTotalVariation_ne_top (eTotalVariation_mono_rect f hac hdb)

/-- For a jointly monotone function on `s ⊇ Icc a b` (`a ≤ b`), `eTotalVariation f a b` equals
`ENNReal.ofReal (jointIncrement f a b)`. -/
theorem IsJointMonotoneOn.eTotalVariation_eq {f : (Fin n → ℝ) → ℝ} {s : Set (Fin n → ℝ)}
    (hf : IsJointMonotoneOn f s) {a b : Fin n → ℝ} (hab : a ≤ b) (hs : Icc a b ⊆ s) :
    eTotalVariation f a b = ENNReal.ofReal (jointIncrement f a b) := by
  have hnonneg : 0 ≤ jointIncrement f a b :=
    hf.nonneg (hs (left_mem_Icc.mpr hab)) (hs (right_mem_Icc.mpr hab)) hab
  refine le_antisymm ?_ ?_
  · rw [eTotalVariation_def]
    refine iSup₂_le fun N _ ↦ iSup_le fun x ↦ iSup_le fun hx ↦
      iSup_le fun ha ↦ iSup_le fun hb ↦ ?_
    have hcell_nonneg : ∀ k : Fin n → Fin N,
        0 ≤ jointIncrement f (fun i ↦ x i (k i).castSucc) (fun i ↦ x i (k i).succ) := by
      intro k
      have hle : (fun i ↦ x i (k i).castSucc) ≤ (fun i ↦ x i (k i).succ) :=
        fun i ↦ (hx i).monotone (k i).castSucc_lt_succ.le
      have hmem₁ : (fun i ↦ x i (k i).castSucc) ∈ Icc a b :=
        ⟨fun i ↦ ha i ▸ (hx i).monotone (Fin.zero_le _),
         fun i ↦ hb i ▸ (hx i).monotone (Fin.le_last _)⟩
      have hmem₂ : (fun i ↦ x i (k i).succ) ∈ Icc a b :=
        ⟨fun i ↦ ha i ▸ (hx i).monotone (Fin.zero_le _),
         fun i ↦ hb i ▸ (hx i).monotone (Fin.le_last _)⟩
      exact hf.nonneg (hs hmem₁) (hs hmem₂) hle
    have hsum_eq :
        ∑ k : Fin n → Fin N,
          ENNReal.ofReal |jointIncrement f
            (fun i ↦ x i (k i).castSucc) (fun i ↦ x i (k i).succ)| =
        ENNReal.ofReal (jointIncrement f a b) := by
      have h1 : (fun k : Fin n → Fin N ↦
            ENNReal.ofReal |jointIncrement f
              (fun i ↦ x i (k i).castSucc) (fun i ↦ x i (k i).succ)|) =
          fun k ↦ ENNReal.ofReal
            (jointIncrement f (fun i ↦ x i (k i).castSucc) (fun i ↦ x i (k i).succ)) := by
        ext k; rw [abs_of_nonneg (hcell_nonneg k)]
      rw [h1, ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hcell_nonneg k),
        ← jointIncrement_eq_sum_grid f x]
      have ha' : (fun i ↦ x i 0) = a := funext ha
      have hb' : (fun i ↦ x i (Fin.last N)) = b := funext hb
      rw [ha', hb']
    exact le_of_eq hsum_eq
  · rw [← abs_of_nonneg hnonneg]
    exact ofReal_abs_jointIncrement_le_eTotalVariation f hab

/-- Every jointly monotone function on `s ⊇ Icc a b` (`a ≤ b`) is of bounded variation on
`Icc a b`. -/
theorem IsJointMonotoneOn.isJointBVOn {f : (Fin n → ℝ) → ℝ} {s : Set (Fin n → ℝ)}
    (hf : IsJointMonotoneOn f s) {a b : Fin n → ℝ} (hab : a ≤ b) (hs : Icc a b ⊆ s) :
    IsJointBVOn f a b := by
  rw [isJointBVOn_iff, hf.eTotalVariation_eq hab hs]
  exact ENNReal.ofReal_lt_top

/-- For a jointly monotone function on `s ⊇ Icc a b` (`a ≤ b`), `totalVariation f a b` equals
`jointIncrement f a b`. -/
theorem IsJointMonotoneOn.totalVariation_eq {f : (Fin n → ℝ) → ℝ} {s : Set (Fin n → ℝ)}
    (hf : IsJointMonotoneOn f s) {a b : Fin n → ℝ} (hab : a ≤ b) (hs : Icc a b ⊆ s) :
    totalVariation f a b = jointIncrement f a b := by
  have hnonneg : 0 ≤ jointIncrement f a b :=
    hf.nonneg (hs (left_mem_Icc.mpr hab)) (hs (right_mem_Icc.mpr hab)) hab
  rw [totalVariation_def, hf.eTotalVariation_eq hab hs, ENNReal.toReal_ofReal hnonneg]

end AlgebraicAndMono

section CoordAdditivity

variable {n : ℕ}

/-! ### Coordinatewise splitting additivity of total variation -/

/-- Coordinatewise splitting additivity of `eTotalVariation` along hyperplane `x k = c`. -/
theorem eTotalVariation_split_coord (f : (Fin n → ℝ) → ℝ) {a b : Fin n → ℝ}
    (hab : a ≤ b) (k : Fin n) {c : ℝ} (hc : c ∈ Icc (a k) (b k)) :
    eTotalVariation f a b =
      eTotalVariation f a (Function.update b k c) +
        eTotalVariation f (Function.update a k c) b := by
  classical
  by_cases hab_lt : ∀ i, a i < b i
  · rcases eq_or_lt_of_le hc.1 with rfl | hac
    · have hzero : eTotalVariation f a (Function.update b k (a k)) = 0 :=
        eTotalVariation_eq_zero_of_le f (i := k) (by simp)
      have ha_upd : Function.update a k (a k) = a := Function.update_eq_self k a
      rw [hzero, zero_add, ha_upd]
    · rcases eq_or_lt_of_le hc.2 with rfl | hcb
      · have hzero : eTotalVariation f (Function.update a k (b k)) b = 0 :=
          eTotalVariation_eq_zero_of_le f (i := k) (by simp)
        have hb_upd : Function.update b k (b k) = b := Function.update_eq_self k b
        rw [hzero, add_zero, hb_upd]
      · have hck : c ∈ Ioo (a k) (b k) := ⟨hac, hcb⟩
        let I : BoxIntegral.Box (Fin n) := ⟨a, b, hab_lt⟩
        have hb'_lt : ∀ i, a i < Function.update b k c i := fun i ↦ by
          by_cases hi : i = k <;> simp [hi, hac, hab_lt i]
        have ha'_lt : ∀ i, Function.update a k c i < b i := fun i ↦ by
          by_cases hi : i = k <;> simp [hi, hcb, hab_lt i]
        let I₁ : BoxIntegral.Box (Fin n) := ⟨a, Function.update b k c, hb'_lt⟩
        let I₂ : BoxIntegral.Box (Fin n) := ⟨Function.update a k c, b, ha'_lt⟩
        have hI₁_eq : I.splitLower k c = ↑I₁ := BoxIntegral.Box.splitLower_def hck hb'_lt
        have hI₂_eq : I.splitUpper k c = ↑I₂ := BoxIntegral.Box.splitUpper_def hck ha'_lt
        have hI₁_le : I₁ ≤ I :=
          WithBot.coe_le_coe.mp (hI₁_eq ▸ BoxIntegral.Box.splitLower_le)
        have hI₂_le : I₂ ≤ I :=
          WithBot.coe_le_coe.mp (hI₂_eq ▸ BoxIntegral.Box.splitUpper_le)
        refine le_antisymm ?_ ?_
        · rw [eTotalVariation_eq_iSup_prepartition f hab_lt]
          refine iSup_le fun π ↦ ?_
          have hcell : ∀ J ∈ π.boxes,
              ENNReal.ofReal |jointIncrement f J.lower J.upper| ≤
                ∑ K ∈ (BoxIntegral.Prepartition.split J k c).boxes,
                  ENNReal.ofReal |jointIncrement f K.lower K.upper| := by
            intro J hJ
            rw [← sum_jointIncrement_partition f (BoxIntegral.Prepartition.isPartitionSplit J k c)]
            refine (ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)).trans_eq ?_
            exact ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _
          have hbox_mem : ∀ K : BoxIntegral.Box (Fin n),
              K ∈ (π ⊓ BoxIntegral.Prepartition.split I k c).boxes ↔
                K ∈ (π.restrict I₁).boxes ∨ K ∈ (π.restrict I₂).boxes := by
            intro K
            simp only [BoxIntegral.Prepartition.mem_boxes, BoxIntegral.Prepartition.mem_inf,
              BoxIntegral.Prepartition.mem_split_iff, BoxIntegral.Prepartition.mem_restrict,
              hI₁_eq, hI₂_eq]
            constructor
            · rintro ⟨J, hJ, L, hL | hL, hK⟩
              · left
                rw [WithBot.coe_inj] at hL; subst hL
                exact ⟨J, hJ, hK.trans (inf_comm _ _)⟩
              · right
                rw [WithBot.coe_inj] at hL; subst hL
                exact ⟨J, hJ, hK.trans (inf_comm _ _)⟩
            · rintro (⟨J, hJ, hK⟩ | ⟨J, hJ, hK⟩)
              · exact ⟨J, hJ, I₁, Or.inl rfl, hK.trans (inf_comm _ _)⟩
              · exact ⟨J, hJ, I₂, Or.inr rfl, hK.trans (inf_comm _ _)⟩
          have hboxes_eq : (π ⊓ BoxIntegral.Prepartition.split I k c).boxes =
              (π.restrict I₁).boxes ∪ (π.restrict I₂).boxes := by
            ext K; rw [Finset.mem_union]; exact hbox_mem K
          have hdisj_boxes : Disjoint (π.restrict I₁).boxes (π.restrict I₂).boxes := by
            refine Finset.disjoint_left.mpr fun K hK₁ hK₂ ↦ ?_
            have h₁ := (π.restrict I₁).le_of_mem hK₁ K.upper_mem
            have h₂ := (π.restrict I₂).le_of_mem hK₂ K.upper_mem
            have hle : K.upper k ≤ c := by simpa [I₁] using (h₁ k).2
            have hlt : c < K.upper k := by simpa [I₂] using (h₂ k).1
            exact hlt.not_ge hle
          calc
            ∑ J ∈ π.boxes, ENNReal.ofReal |jointIncrement f J.lower J.upper|
                ≤ ∑ J ∈ π.boxes, ∑ K ∈ (BoxIntegral.Prepartition.split J k c).boxes,
                    ENNReal.ofReal |jointIncrement f K.lower K.upper| :=
                Finset.sum_le_sum hcell
            _ = ∑ K ∈ (π ⊓ BoxIntegral.Prepartition.split I k c).boxes,
                  ENNReal.ofReal |jointIncrement f K.lower K.upper| := by
                rw [BoxIntegral.Prepartition.inf_split, BoxIntegral.Prepartition.biUnion_boxes,
                  BoxIntegral.Prepartition.sum_biUnion_boxes]
            _ = (∑ K ∈ (π.restrict I₁).boxes,
                    ENNReal.ofReal |jointIncrement f K.lower K.upper|) +
                  (∑ K ∈ (π.restrict I₂).boxes,
                    ENNReal.ofReal |jointIncrement f K.lower K.upper|) := by
                rw [hboxes_eq, Finset.sum_union hdisj_boxes]
            _ ≤ eTotalVariation f a (Function.update b k c) +
                  eTotalVariation f (Function.update a k c) b := by
                refine add_le_add ?_ ?_
                · rw [eTotalVariation_eq_iSup_prepartition f hb'_lt]
                  exact le_iSup (fun π : BoxIntegral.Prepartition I₁ ↦
                    ∑ K ∈ π.boxes, ENNReal.ofReal |jointIncrement f K.lower K.upper|)
                    (π.restrict I₁)
                · rw [eTotalVariation_eq_iSup_prepartition f ha'_lt]
                  exact le_iSup (fun π : BoxIntegral.Prepartition I₂ ↦
                    ∑ K ∈ π.boxes, ENNReal.ofReal |jointIncrement f K.lower K.upper|)
                    (π.restrict I₂)
        · let lo : Bool → Fin n → ℝ := fun ε ↦ if ε then Function.update a k c else a
          let hi : Bool → Fin n → ℝ := fun ε ↦ if ε then b else Function.update b k c
          have hle : ∀ ε, lo ε ≤ hi ε := fun ε ↦ by
            cases ε
            · exact fun i ↦ (hb'_lt i).le
            · exact fun i ↦ (ha'_lt i).le
          have hsub : ∀ ε, Icc (lo ε) (hi ε) ⊆ Icc a b := fun ε ↦ by
            cases ε
            · exact Icc_subset_Icc le_rfl (BoxIntegral.Box.le_iff_bounds.mp hI₁_le).2
            · exact Icc_subset_Icc (BoxIntegral.Box.le_iff_bounds.mp hI₂_le).1 le_rfl
          have hdisj : Pairwise (Disjoint on fun ε ↦ interior (Icc (lo ε) (hi ε))) := by
            intro ε₁ ε₂ hne
            rw [Function.onFun, Set.disjoint_left]
            intro y hy₁ hy₂
            rw [← pi_univ_Icc, interior_pi_set Set.finite_univ] at hy₁ hy₂
            have hk₁ := hy₁ k trivial
            have hk₂ := hy₂ k trivial
            dsimp only at hk₁ hk₂
            rw [interior_Icc] at hk₁ hk₂
            cases ε₁ <;> cases ε₂
            · exact hne rfl
            · have h1 : y k < c := by simpa [hi] using hk₁.2
              have h2 : c < y k := by simpa [lo] using hk₂.1
              exact h1.not_gt h2
            · have h1 : c < y k := by simpa [lo] using hk₁.1
              have h2 : y k < c := by simpa [hi] using hk₂.2
              exact h2.not_gt h1
            · exact hne rfl
          have hsum := sum_eTotalVariation_le_of_pairwiseDisjoint_interior f hle hsub hdisj
          simpa [lo, hi, add_comm] using hsum
  · push Not at hab_lt
    rcases hab_lt with ⟨i₀, hi₀⟩
    have hi₀_eq : a i₀ = b i₀ := le_antisymm (hab i₀) hi₀
    have hz1 : eTotalVariation f a (Function.update b k c) = 0 := by
      refine eTotalVariation_eq_zero_of_le f (i := i₀) ?_
      by_cases hk : i₀ = k
      · subst hk; simp only [Function.update_self]; exact hc.2.trans (le_of_eq hi₀_eq.symm)
      · simp [hk, hi₀]
    have hz2 : eTotalVariation f (Function.update a k c) b = 0 := by
      refine eTotalVariation_eq_zero_of_le f (i := i₀) ?_
      by_cases hk : i₀ = k
      · subst hk; simp only [Function.update_self]; exact (le_of_eq hi₀_eq.symm).trans hc.1
      · simp [hk, hi₀]
    rw [eTotalVariation_eq_zero_of_le f hi₀, hz1, hz2, add_zero]

/-- Characterization of `IsJointBVOn` under hyperplane splitting along `x k = c`. -/
theorem isJointBVOn_split_coord_iff (f : (Fin n → ℝ) → ℝ) {a b : Fin n → ℝ}
    (hab : a ≤ b) (k : Fin n) {c : ℝ} (hc : c ∈ Icc (a k) (b k)) :
    IsJointBVOn f a b ↔
      IsJointBVOn f a (Function.update b k c) ∧
        IsJointBVOn f (Function.update a k c) b := by
  simp only [isJointBVOn_iff, eTotalVariation_split_coord f hab k hc, ENNReal.add_lt_top]

/-- Coordinatewise splitting additivity of `totalVariation` along hyperplane `x k = c` when
`IsJointBVOn f a b`. -/
theorem totalVariation_split_coord {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hf : IsJointBVOn f a b) (hab : a ≤ b) (k : Fin n) {c : ℝ} (hc : c ∈ Icc (a k) (b k)) :
    totalVariation f a b =
      totalVariation f a (Function.update b k c) +
        totalVariation f (Function.update a k c) b := by
  have hbv := (isJointBVOn_split_coord_iff f hab k hc).mp hf
  simp only [totalVariation_def, eTotalVariation_split_coord f hab k hc]
  exact ENNReal.toReal_add hbv.1.eTotalVariation_ne_top hbv.2.eTotalVariation_ne_top

end CoordAdditivity

end Papers.arxiv_2505_01300
