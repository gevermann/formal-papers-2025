module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivor van der Hoog, Eva Rotenberg, Daniel
   Rutschmann, "A Combinatorial Proof of Universal Optimality for Computing a Planar Convex
   Hull", arXiv:2505.01194, https://arxiv.org/abs/2505.01194. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01194.BridgeFinding
public import Papers.arxiv_2505_01194.DowndraftRecursion

/-!
# Rooted Upper-Hull Kirkpatrick–McQueen–Seidel Subroutine (`arXiv:2505.01194`, Section 4.1)

Formalization of the canonical set-only median split, balanced quadrangle tree
(`obs:quadrangle_tree`, `main.tex:494-496`), recursive work functional `quadTreeWork`, and
Algorithm 1 (`algo:mcqueen_kirk_seidel`, `main.tex:420-464`) on a rooted upper set.

## Main definitions

* `Papers.arxiv_2505_01194.canonicalLexSplitPivot`,
  `Papers.arxiv_2505_01194.canonicalUpperQuadTree`: set-only median split pivot and balanced
  quadrangle tree independent of input ordering.
* `Papers.arxiv_2505_01194.quadTreeWork`: exact recursive work functional evaluated along a
  quadrangle tree.
* `Papers.arxiv_2505_01194.dtPartitionUpper`, `Papers.arxiv_2505_01194.kmsUpperTree`:
  linear-query quadrangle partitioning, witness assignment (`GiveWitness`), and upper-hull
  decision tree.

## Main results

* `Papers.arxiv_2505_01194.isBalancedQuadTree_canonicalUpperQuadTree` (Observation
  `obs:quadrangle_tree`, `main.tex:494-496`): the canonical quadrangle tree depends strictly on
  the point set `S` and is balanced.
* `Papers.arxiv_2505_01194.quadTreeWork_le_mcqueen`: McQueen recursion upper bound for
  `quadTreeWork`.
* `Papers.arxiv_2505_01194.kmsUpperTree_spec`: joint hull correctness, triangle-witness
  coverage, and `quadTreeWork 180` query bound for `kmsUpperTree`.
-/

public section

namespace Papers.arxiv_2505_01194

open Cslib

/-! ### Canonical Set-Only Median Split and Balanced Quadrangle Tree -/

private noncomputable def lexSort (S : Finset Point2D) : List Point2D := by
  classical
  have : IsTrans Point2D lexLe := ⟨fun _ _ _ ↦ lexLe_trans⟩
  have : Std.Antisymm lexLe := ⟨fun _ _ ↦ lexLe_antisymm⟩
  have : Std.Total lexLe := ⟨lexLe_total⟩
  exact S.sort lexLe

private lemma lexSort_length (S : Finset Point2D) : (lexSort S).length = S.card := by
  classical
  have : IsTrans Point2D lexLe := ⟨fun _ _ _ ↦ lexLe_trans⟩
  have : Std.Antisymm lexLe := ⟨fun _ _ ↦ lexLe_antisymm⟩
  have : Std.Total lexLe := ⟨lexLe_total⟩
  exact Finset.length_sort lexLe

private lemma lexSort_nodup (S : Finset Point2D) : (lexSort S).Nodup := by
  classical
  have : IsTrans Point2D lexLe := ⟨fun _ _ _ ↦ lexLe_trans⟩
  have : Std.Antisymm lexLe := ⟨fun _ _ ↦ lexLe_antisymm⟩
  have : Std.Total lexLe := ⟨lexLe_total⟩
  exact Finset.sort_nodup S lexLe

private lemma mem_lexSort {S : Finset Point2D} {p : Point2D} : p ∈ lexSort S ↔ p ∈ S := by
  classical
  have : IsTrans Point2D lexLe := ⟨fun _ _ _ ↦ lexLe_trans⟩
  have : Std.Antisymm lexLe := ⟨fun _ _ ↦ lexLe_antisymm⟩
  have : Std.Total lexLe := ⟨lexLe_total⟩
  exact Finset.mem_sort lexLe

private lemma lexLe_lexSort_getElem_iff {S : Finset Point2D}
    (i j : ℕ) (hi : i < (lexSort S).length) (hj : j < (lexSort S).length) :
    lexLe (lexSort S)[i] (lexSort S)[j] ↔ i ≤ j := by
  classical
  have : IsTrans Point2D lexLe := ⟨fun _ _ _ ↦ lexLe_trans⟩
  have : Std.Antisymm lexLe := ⟨fun _ _ ↦ lexLe_antisymm⟩
  have : Std.Total lexLe := ⟨lexLe_total⟩
  have hpw : (lexSort S).Pairwise lexLe := Finset.pairwise_sort S lexLe
  have hnd : (lexSort S).Nodup := lexSort_nodup S
  constructor
  · intro hle
    by_contra hgt
    have hji : j < i := Nat.lt_of_not_ge hgt
    have hge : lexLe (lexSort S)[j] (lexSort S)[i] :=
      List.pairwise_iff_getElem.mp hpw j i hj hi hji
    have heq : (lexSort S)[i] = (lexSort S)[j] := lexLe_antisymm hle hge
    have hij := (List.Nodup.getElem_inj_iff hnd).mp heq
    omega
  · intro hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact lexLe_refl _
    · exact List.pairwise_iff_getElem.mp hpw i j hi hj hlt

/-- Canonical median lexicographic pivot of a finite planar point set `S` with `2 ≤ S.card`:
element at index `(S.card - 1) / 2` in `lexSort S`, depending solely on `S`. -/
noncomputable def canonicalLexSplitPivot (S : Finset Point2D) (hS : 2 ≤ S.card) : Point2D :=
  (lexSort S)[(S.card - 1) / 2]'(by rw [lexSort_length]; omega)

/-- Left half of the canonical median split of `S`: points lexicographically `≤` the median. -/
noncomputable def canonicalLeft (S : Finset Point2D) (hS : 2 ≤ S.card) : Finset Point2D := by
  classical
  exact S.filter (fun p ↦ lexLe p (canonicalLexSplitPivot S hS))

/-- Right half of the canonical median split of `S`: points strictly greater than the median. -/
noncomputable def canonicalRight (S : Finset Point2D) (hS : 2 ≤ S.card) : Finset Point2D := by
  classical
  exact S.filter (fun p ↦ ¬ lexLe p (canonicalLexSplitPivot S hS))

/-- Membership characterization for `canonicalLeft`. -/
theorem mem_canonicalLeft_iff {S : Finset Point2D} (hS : 2 ≤ S.card) {p : Point2D} :
    p ∈ canonicalLeft S hS ↔ p ∈ S ∧ lexLe p (canonicalLexSplitPivot S hS) := by
  classical
  simp [canonicalLeft]

/-- Membership characterization for `canonicalRight`. -/
theorem mem_canonicalRight_iff {S : Finset Point2D} (hS : 2 ≤ S.card) {p : Point2D} :
    p ∈ canonicalRight S hS ↔ p ∈ S ∧ ¬ lexLe p (canonicalLexSplitPivot S hS) := by
  classical
  simp [canonicalRight]

/-- Cardinality of `canonicalLeft S hS` is `(S.card + 1) / 2`. -/
theorem card_canonicalLeft (S : Finset Point2D) (hS : 2 ≤ S.card) :
    (canonicalLeft S hS).card = (S.card + 1) / 2 := by
  classical
  let s := lexSort S
  have hslen : s.length = S.card := lexSort_length S
  have hk : (S.card - 1) / 2 < s.length := by rw [hslen]; omega
  have hpiv : canonicalLexSplitPivot S hS = s[(S.card - 1) / 2]'hk := rfl
  have hcard : (canonicalLeft S hS).card =
      (Finset.range ((S.card - 1) / 2 + 1)).card := by
    refine Finset.card_bij
      (fun p _ ↦ s.idxOf p)
      (fun p hp ↦ ?_)
      (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_)
      (fun j hj ↦ ?_)
    · rcases (mem_canonicalLeft_iff hS).mp hp with ⟨hpS, hple⟩
      have hps : p ∈ s := mem_lexSort.mpr hpS
      have hidx_lt : s.idxOf p < s.length := List.idxOf_lt_length_iff.mpr hps
      have hget : s[s.idxOf p]'hidx_lt = p := List.getElem_idxOf hidx_lt
      rw [hpiv, ← hget] at hple
      have hle_idx : s.idxOf p ≤ (S.card - 1) / 2 :=
        (lexLe_lexSort_getElem_iff (s.idxOf p) ((S.card - 1) / 2) hidx_lt hk).mp hple
      exact Finset.mem_range.mpr (by omega)
    · have hp₁s : p₁ ∈ s := mem_lexSort.mpr ((mem_canonicalLeft_iff hS).mp hp₁).1
      have hp₂s : p₂ ∈ s := mem_lexSort.mpr ((mem_canonicalLeft_iff hS).mp hp₂).1
      have h1 : s.idxOf p₁ < s.length := List.idxOf_lt_length_iff.mpr hp₁s
      have h2 : s.idxOf p₂ < s.length := List.idxOf_lt_length_iff.mpr hp₂s
      rw [← List.getElem_idxOf h1, ← List.getElem_idxOf h2]
      simp [hEq]
    · have hjle : j ≤ (S.card - 1) / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hjlt : j < s.length := by omega
      refine ⟨s[j]'hjlt, ?_, ?_⟩
      · rw [mem_canonicalLeft_iff]
        refine ⟨mem_lexSort.mp (List.getElem_mem hjlt), ?_⟩
        rw [hpiv]
        exact (lexLe_lexSort_getElem_iff j ((S.card - 1) / 2) hjlt hk).mpr hjle
      · exact List.Nodup.idxOf_getElem (lexSort_nodup S) j hjlt
  rw [hcard, Finset.card_range]
  omega

/-- Cardinality of `canonicalRight S hS` is `S.card / 2`. -/
theorem card_canonicalRight (S : Finset Point2D) (hS : 2 ≤ S.card) :
    (canonicalRight S hS).card = S.card / 2 := by
  classical
  have hunion : canonicalLeft S hS ∪ canonicalRight S hS = S := by
    ext p
    simp only [Finset.mem_union, mem_canonicalLeft_iff hS, mem_canonicalRight_iff hS]
    tauto
  have hdisj : Disjoint (canonicalLeft S hS) (canonicalRight S hS) :=
    Finset.disjoint_left.mpr fun p hpL hpR ↦
      ((mem_canonicalRight_iff hS).mp hpR).2 ((mem_canonicalLeft_iff hS).mp hpL).2
  have hsum : (canonicalLeft S hS).card + (canonicalRight S hS).card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hL := card_canonicalLeft S hS
  omega

/-- The canonical median partition `(canonicalLeft S hS, canonicalRight S hS)` is a valid
lexicographic split of `S`. -/
theorem isLexSplit_canonical (S : Finset Point2D) (hS : 2 ≤ S.card) :
    IsLexSplit S (canonicalLeft S hS) (canonicalRight S hS) where
  left_nonempty := Finset.card_pos.mp (by rw [card_canonicalLeft S hS]; omega)
  right_nonempty := Finset.card_pos.mp (by rw [card_canonicalRight S hS]; omega)
  union_eq := by
    ext p
    simp only [Finset.mem_union, mem_canonicalLeft_iff hS, mem_canonicalRight_iff hS]
    tauto
  all_lt := fun p hp q hq ↦ by
    have hp' := ((mem_canonicalLeft_iff hS).mp hp).2
    have hq' := ((mem_canonicalRight_iff hS).mp hq).2
    have hlt : lexLt (canonicalLexSplitPivot S hS) q := by
      rcases lexLt_or_eq_or_gt (canonicalLexSplitPivot S hS) q with h | rfl | h
      · exact h
      · exact absurd (lexLe_refl _) hq'
      · exact absurd (lexLt_iff_lexLe_and_ne.mp h).1 hq'
    rcases lexLt_or_eq_or_gt p (canonicalLexSplitPivot S hS) with hp1 | rfl | hp2
    · exact lexLt_trans hp1 hlt
    · exact hlt
    · exact absurd hp2 (lexLe_iff_not_lexLt.mp hp')

/-- Any `((S.card - 1) / 2)`-th lexicographic order statistic on a duplicate-free list `xs`
representing `S` under `I` maps to `canonicalLexSplitPivot S hS` — independent of the permutation
of `xs`. -/
theorem eq_canonicalLexSplitPivot_of_isOrderStatistic {n : ℕ} {S : Finset Point2D}
    (hS : 2 ≤ S.card) {I : PointArray n} {xs : List (Fin n)} (hnd : xs.Nodup)
    (hinj : ∀ x ∈ xs, ∀ y ∈ xs, I x = I y → x = y)
    (hsub : ∀ x ∈ xs, I x ∈ S) (hlen : xs.length = S.card)
    {y : Fin n}
    (hos : @List.IsOrderStatistic (Fin n) (fun a b ↦ lexLe (I a) (I b))
      (Classical.decRel _) xs ((S.card - 1) / 2) y) :
    I y = canonicalLexSplitPivot S hS := by
  classical
  have hmap_nd : (xs.map I).Nodup :=
    hnd.map_on fun x hx y hy hxy ↦ hinj x hx y hy hxy
  have htoFinset : (xs.map I).toFinset = S := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro p hp
      rcases List.mem_map.mp (List.mem_toFinset.mp hp) with ⟨x, hx, rfl⟩
      exact hsub x hx
    · rw [List.toFinset_card_of_nodup hmap_nd, List.length_map, hlen]
  have hcount_eq : ∀ (P : Point2D → Prop) [DecidablePred P],
      xs.countP (fun a ↦ decide (P (I a))) = (S.filter P).card := by
    intro P _
    have h1 : xs.countP (fun a ↦ decide (P (I a))) =
        (xs.map I).countP (fun p ↦ decide (P p)) := by
      rw [List.countP_map]; rfl
    rw [h1, List.countP_eq_length_filter]
    have hfilt_nd : ((xs.map I).filter (fun p ↦ decide (P p))).Nodup := hmap_nd.filter _
    rw [← List.toFinset_card_of_nodup hfilt_nd]
    congr 1
    ext p
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter]
    rw [← List.mem_toFinset, htoFinset]
  have hlt_le : (S.filter (fun p ↦ ¬ lexLe (I y) p)).card ≤ (S.card - 1) / 2 := by
    have h1 := hos.countP_lt_le
    have h2 : xs.countP (fun a ↦ !decide (lexLe (I y) (I a))) =
        xs.countP (fun a ↦ decide (¬ lexLe (I y) (I a))) :=
      List.countP_congr fun a _ ↦ by simp
    have h3 : xs.countP (fun a ↦ decide (¬ lexLe (I y) (I a))) =
        (S.filter (fun p ↦ ¬ lexLe (I y) p)).card := hcount_eq (fun p ↦ ¬ lexLe (I y) p)
    omega
  have hle_gt : (S.card - 1) / 2 < (S.filter (fun p ↦ lexLe p (I y))).card := by
    have h1 := hos.lt_countP_le
    have h2 : xs.countP (fun a ↦ decide (lexLe (I a) (I y))) =
        (S.filter (fun p ↦ lexLe p (I y))).card := hcount_eq (fun p ↦ lexLe p (I y))
    omega
  let s := lexSort S
  have hslen : s.length = S.card := lexSort_length S
  have hyS : I y ∈ S := hsub y hos.mem
  have hys : I y ∈ s := mem_lexSort.mpr hyS
  have hidx_lt : s.idxOf (I y) < s.length := List.idxOf_lt_length_iff.mpr hys
  have hget : s[s.idxOf (I y)]'hidx_lt = I y := List.getElem_idxOf hidx_lt
  have hcard_le : (S.filter (fun p ↦ lexLe p (I y))).card = s.idxOf (I y) + 1 := by
    rw [← Finset.card_range (s.idxOf (I y) + 1)]
    refine Finset.card_bij (fun p _ ↦ s.idxOf p) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_)
      (fun j hj ↦ ?_)
    · rcases Finset.mem_filter.mp hp with ⟨hpS, hple⟩
      have hps : p ∈ s := mem_lexSort.mpr hpS
      have hltp : s.idxOf p < s.length := List.idxOf_lt_length_iff.mpr hps
      rw [← List.getElem_idxOf hltp, ← hget] at hple
      have hle_j := (lexLe_lexSort_getElem_iff (s.idxOf p) (s.idxOf (I y)) hltp hidx_lt).mp hple
      exact Finset.mem_range.mpr (by omega)
    · have hp₁s : p₁ ∈ s := mem_lexSort.mpr (Finset.mem_filter.mp hp₁).1
      have hp₂s : p₂ ∈ s := mem_lexSort.mpr (Finset.mem_filter.mp hp₂).1
      have h1 : s.idxOf p₁ < s.length := List.idxOf_lt_length_iff.mpr hp₁s
      have h2 : s.idxOf p₂ < s.length := List.idxOf_lt_length_iff.mpr hp₂s
      rw [← List.getElem_idxOf h1, ← List.getElem_idxOf h2]
      simp [hEq]
    · have hjle : j ≤ s.idxOf (I y) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hjlt : j < s.length := by omega
      refine ⟨s[j]'hjlt, Finset.mem_filter.mpr
        ⟨mem_lexSort.mp (List.getElem_mem hjlt), ?_⟩,
        List.Nodup.idxOf_getElem (lexSort_nodup S) j hjlt⟩
      rw [← hget]
      exact (lexLe_lexSort_getElem_iff j (s.idxOf (I y)) hjlt hidx_lt).mpr hjle
  have hlt_eq_erase : S.filter (fun p ↦ ¬ lexLe (I y) p) =
      (S.filter (fun p ↦ lexLe p (I y))).erase (I y) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hpS, hnot⟩
      refine ⟨fun h ↦ hnot (h ▸ lexLe_refl _), hpS, ?_⟩
      exact (lexLe_total p (I y)).resolve_right hnot
    · rintro ⟨hne, hpS, hle⟩
      exact ⟨hpS, fun hge ↦ hne (lexLe_antisymm hle hge)⟩
  have hmem_f : I y ∈ S.filter (fun p ↦ lexLe p (I y)) :=
    Finset.mem_filter.mpr ⟨hyS, lexLe_refl _⟩
  have hcard_lt : (S.filter (fun p ↦ ¬ lexLe (I y) p)).card = s.idxOf (I y) := by
    rw [hlt_eq_erase, Finset.card_erase_of_mem hmem_f, hcard_le]
    omega
  have hidx_eq : s.idxOf (I y) = (S.card - 1) / 2 := by omega
  have hk : (S.card - 1) / 2 < s.length := by rw [hslen]; omega
  calc I y = s[s.idxOf (I y)]'hidx_lt := hget.symm
    _ = s[(S.card - 1) / 2]'hk := by simp [hidx_eq]
    _ = canonicalLexSplitPivot S hS := rfl

private lemma card_ge_two_of_rooted_lt {S : Finset Point2D} {p_ℓ p_r : Point2D}
    (hS : IsRootedUpperSet S p_ℓ p_r) (hlt : lexLt p_ℓ p_r) : 2 ≤ S.card := by
  have hne : p_ℓ ≠ p_r := (lexLt_iff_lexLe_and_ne.mp hlt).2
  have hsub : ({p_ℓ, p_r} : Finset Point2D) ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hS.left_mem
    · exact (Finset.mem_singleton.mp hx') ▸ hS.right_mem
  have hc : ({p_ℓ, p_r} : Finset Point2D).card = 2 := Finset.card_pair hne
  exact hc ▸ Finset.card_le_card hsub

/-- Canonical balanced quadrangle tree for a rooted upper set `(S, p_ℓ, p_r)`, constructed purely
from `S` using `canonicalLexSplitPivot` and the unique upper bridge (`obs:quadrangle_tree`,
`main.tex:494-496`). -/
noncomputable def canonicalUpperQuadTree (S : Finset Point2D) (p_ℓ p_r : Point2D) : QuadTree := by
  classical
  exact if h : InGeneralPosition S ∧ IsRootedUpperSet S p_ℓ p_r ∧ lexLt p_ℓ p_r then
    have h2 : 2 ≤ S.card := card_ge_two_of_rooted_lt h.2.1 h.2.2
    let L := canonicalLeft S h2
    let R := canonicalRight S h2
    have hsplit : IsLexSplit S L R := isLexSplit_canonical S h2
    have hbridge := existsUnique_upperBridge h.2.1 hsplit
    let p_i := hbridge.choose.1
    let p_j := hbridge.choose.2
    have hb : IsUpperBridge S L R p_i p_j := hbridge.choose_spec.1
    have _hL_card : (upperLeftSub S p_ℓ p_i).card < S.card := by
      have hsub := upperLeftSub_subset_left h.2.1 hsplit hb
      have hc := Finset.card_le_card hsub
      rw [card_canonicalLeft S h2] at hc
      omega
    have _hR_card : (upperRightSub S p_j p_r).card < S.card := by
      have hsub := upperRightSub_subset_right h.2.1 hsplit hb
      have hc := Finset.card_le_card hsub
      rw [card_canonicalRight S h2] at hc
      omega
    .node p_ℓ p_r p_i p_j
      (canonicalUpperQuadTree (upperLeftSub S p_ℓ p_i) p_ℓ p_i)
      (canonicalUpperQuadTree (upperRightSub S p_j p_r) p_j p_r)
  else
    .leaf p_ℓ
termination_by S.card
decreasing_by
  · exact _hL_card
  · exact _hR_card

/-- **Observation (`obs:quadrangle_tree`, `main.tex:494-496`)**: `canonicalUpperQuadTree S p_ℓ p_r`
is a balanced quadrangle tree depending solely on `(S, p_ℓ, p_r)`. -/
theorem isBalancedQuadTree_canonicalUpperQuadTree {S : Finset Point2D} {p_ℓ p_r : Point2D}
    (hS : IsRootedUpperSet S p_ℓ p_r) :
    IsBalancedQuadTree S p_ℓ p_r (canonicalUpperQuadTree S p_ℓ p_r) := by
  generalize hm : S.card = m
  induction m using Nat.strongRecOn generalizing S p_ℓ p_r with
  | ind m ih =>
    by_cases hlt : lexLt p_ℓ p_r
    · have hcond : InGeneralPosition S ∧ IsRootedUpperSet S p_ℓ p_r ∧ lexLt p_ℓ p_r :=
        ⟨hS.generalPos, hS, hlt⟩
      have h2 : 2 ≤ S.card := card_ge_two_of_rooted_lt hS hlt
      let L := canonicalLeft S h2
      let R := canonicalRight S h2
      have hsplit : IsLexSplit S L R := isLexSplit_canonical S h2
      have hbridge := existsUnique_upperBridge hS hsplit
      let p_i := hbridge.choose.1
      let p_j := hbridge.choose.2
      have hb : IsUpperBridge S L R p_i p_j := hbridge.choose_spec.1
      have he : IsUpperHullEdge S p_i p_j := (isUpperBridge_iff.mp hb).2.2
      have hcardL : (upperLeftSub S p_ℓ p_i).card ≤ (S.card + 1) / 2 := by
        have hc := Finset.card_le_card (upperLeftSub_subset_left hS hsplit hb)
        rwa [card_canonicalLeft S h2] at hc
      have hcardR : (upperRightSub S p_j p_r).card ≤ (S.card + 1) / 2 := by
        have hc := Finset.card_le_card (upperRightSub_subset_right hS hsplit hb)
        rw [card_canonicalRight S h2] at hc
        omega
      have hL_root := isRootedUpperSet_upperLeftSub hS he
      have hR_root := isRootedUpperSet_upperRightSub hS he
      have hL_bal := ih (upperLeftSub S p_ℓ p_i).card (by omega) hL_root rfl
      have hR_bal := ih (upperRightSub S p_j p_r).card (by omega) hR_root rfl
      have hdef : canonicalUpperQuadTree S p_ℓ p_r =
          .node p_ℓ p_r p_i p_j
            (canonicalUpperQuadTree (upperLeftSub S p_ℓ p_i) p_ℓ p_i)
            (canonicalUpperQuadTree (upperRightSub S p_j p_r) p_j p_r) := by
        conv_lhs => unfold canonicalUpperQuadTree
        classical
        rw [dite_eq_left hcond]
      rw [hdef]
      exact .node hS hlt he hcardL hcardR hL_bal hR_bal
    · have heq : p_ℓ = p_r := by
        rcases lexLt_or_eq_or_gt p_ℓ p_r with h1 | h2 | h3
        · exact absurd h1 hlt
        · exact h2
        · exact absurd h3 (lexLe_iff_not_lexLt.mp hS.left_le_right)
      subst heq
      have hsing : S = {p_ℓ} := hS.eq_singleton_of_eq rfl
      subst hsing
      have hdef : canonicalUpperQuadTree {p_ℓ} p_ℓ p_ℓ = .leaf p_ℓ := by
        conv_lhs => unfold canonicalUpperQuadTree
        classical
        have hnot : ¬ (InGeneralPosition ({p_ℓ} : Finset Point2D) ∧
            IsRootedUpperSet ({p_ℓ} : Finset Point2D) p_ℓ p_ℓ ∧ lexLt p_ℓ p_ℓ) :=
          fun h ↦ lexLt_irrefl p_ℓ h.2.2
        rw [dite_eq_right hnot]
      rw [hdef]
      exact .leaf p_ℓ

/-- Recursive work functional `quadTreeWork c S Q` charging `c * |S'|` at every internal node of
`Q` and `0` at leaves. -/
noncomputable def quadTreeWork (c : ℝ) : Finset Point2D → QuadTree → ℝ
  | _, .leaf _ => 0
  | S, .node p q r s L R =>
      quadTreeWork c (upperLeftSub S p r) L +
      quadTreeWork c (upperRightSub S s q) R + c * (S.card : ℝ)

/-- By Lemma `lem:mcqueen_recursion` (`mcqueen_recursion_bound`), `quadTreeWork c S Q` is bounded
by `3 * c * (|S| + |S| log₂ |S| - log₂ |OD(S, Q)|)` for every balanced quadrangle tree. -/
theorem quadTreeWork_le_mcqueen {S : Finset Point2D} {p q : Point2D} {Q : QuadTree}
    (hQ : IsBalancedQuadTree S p q Q) {c : ℝ} (hc : 0 ≤ c) :
    quadTreeWork c S Q ≤ 3 * c * ((S.card : ℝ) + (S.card : ℝ) * Real.logb 2 S.card -
      Real.logb 2 (Fintype.card (OrderedDowndraft S (hullVertices S) (quadLt Q)))) :=
  mcqueen_recursion_bound hQ hc (fun _ ↦ by simp [quadTreeWork, hc])
    (fun _ _ _ _ _ _ _ _ ↦ by simp [quadTreeWork])

/-! ### Algorithm 1 (`algo:mcqueen_kirk_seidel`) and `GiveWitness` Decision Trees -/

/-- Single-pass 3-way partition of `S_list` into `(S₁_list, S₂_list, W_here)` for quadrangle
`(i_ℓ, i_p, i_q, i_r)` (`main.tex:432-442`, `main.tex:448-451`), using at most `3 * S_list.length`
binary queries. -/
noncomputable def dtPartitionUpper {n : ℕ} (i_ℓ i_p i_q i_r : Fin n) :
    List (Fin n) →
    DecisionTree (PointArray n → Bool)
      (List (Fin n) × List (Fin n) × List (Fin n × Fin n × Fin n × Fin n))
  | [] => .leaf ([], [], [])
  | u :: rest => by
      classical
      let qL : PointArray n → Bool := fun I ↦
        if i_p = i_ℓ then decide (u = i_ℓ)
        else decide (0 ≤ orient (I i_ℓ) (I i_p) (I u))
      let qR : PointArray n → Bool := fun I ↦
        if i_q = i_r then decide (u = i_r)
        else decide (0 ≤ orient (I i_q) (I i_r) (I u))
      exact dtBind (dtQuery qL) fun inL ↦
        dtBind (dtQuery qR) fun inR ↦
        dtBind (dtPartitionUpper i_ℓ i_p i_q i_r rest) fun (s1, s2, ws) ↦
        if inL then
          .leaf (u :: s1, if inR then u :: s2 else s2, ws)
        else if inR then
          .leaf (s1, u :: s2, ws)
        else
          dtBind (dtQuery (fun I ↦ decide (0 < orient (I i_ℓ) (I i_q) (I u)))) fun aboveDiag ↦
          let w := if aboveDiag then (u, i_ℓ, i_p, i_q) else (u, i_ℓ, i_q, i_r)
          .leaf (s1, s2, w :: ws)

private lemma dtPathLen_dtPartitionUpper {n : ℕ} (i_ℓ i_p i_q i_r : Fin n)
    (xs : List (Fin n)) (I : PointArray n) :
    dtPathLen (dtPartitionUpper i_ℓ i_p i_q i_r xs) (fun q ↦ q I) ≤ 3 * xs.length := by
  induction xs with
  | nil => simp [dtPartitionUpper, dtPathLen_leaf]
  | cons u rest ih =>
    classical
    simp only [dtPartitionUpper, dtPathLen_dtBind, dtPathLen_dtQuery, List.length_cons]
    split_ifs <;>
      simp only [dtPathLen_leaf, dtPathLen_dtBind, dtPathLen_dtQuery] <;> omega

private lemma eval_dtPartitionUpper_spec {n : ℕ} {S : Finset Point2D}
    {p_ℓ p_r p_i p_j : Point2D}
    (hS : IsRootedUpperSet S p_ℓ p_r) (he : IsUpperHullEdge S p_i p_j)
    {I : PointArray n} {i_ℓ i_p i_q i_r : Fin n}
    (hℓ : I i_ℓ = p_ℓ) (hp : I i_p = p_i) (hq : I i_q = p_j) (hr : I i_r = p_r)
    {xs : List (Fin n)} (hnd : xs.Nodup)
    (hinj : ∀ x ∈ xs, ∀ y ∈ xs, I x = I y → x = y)
    (hsub : ∀ x ∈ xs, I x ∈ S)
    (hℓm : i_ℓ ∈ xs) (hrm : i_r ∈ xs) (hpm : i_p ∈ xs) (hqm : i_q ∈ xs) :
    let res := (dtPartitionUpper i_ℓ i_p i_q i_r xs).eval (fun q ↦ q I)
    res.1.Nodup ∧ res.2.1.Nodup ∧
    (∀ x, x ∈ res.1 ↔ x ∈ xs ∧ I x ∈ upperLeftSub S p_ℓ p_i) ∧
    (∀ x, x ∈ res.2.1 ↔ x ∈ xs ∧ I x ∈ upperRightSub S p_j p_r) ∧
    (∀ x ∈ xs, I x ∈ upperDiscarded S p_ℓ p_i p_j p_r →
      ∃ a b c, (x, a, b, c) ∈ res.2.2) ∧
    (∀ e ∈ res.2.2, e.1 ∈ xs ∧ IsTriangleWitness S (I e.1) (I e.2.1) (I e.2.2.1) (I e.2.2.2)) := by
  classical
  have hpi_eq : i_p = i_ℓ ↔ p_i = p_ℓ := ⟨fun h ↦ hp ▸ hℓ ▸ congrArg I h,
    fun h ↦ hinj i_p hpm i_ℓ hℓm (hp.trans (h.trans hℓ.symm))⟩
  have hqr_eq : i_q = i_r ↔ p_j = p_r := ⟨fun h ↦ hq ▸ hr ▸ congrArg I h,
    fun h ↦ hinj i_q hqm i_r hrm (hq.trans (h.trans hr.symm))⟩
  suffices h : ∀ ys : List (Fin n), ys.Nodup → (∀ x ∈ ys, x ∈ xs) →
      let res := (dtPartitionUpper i_ℓ i_p i_q i_r ys).eval (fun q ↦ q I)
      res.1.Nodup ∧ res.2.1.Nodup ∧
      (∀ x, x ∈ res.1 ↔ x ∈ ys ∧ I x ∈ upperLeftSub S p_ℓ p_i) ∧
      (∀ x, x ∈ res.2.1 ↔ x ∈ ys ∧ I x ∈ upperRightSub S p_j p_r) ∧
      (∀ x ∈ ys, I x ∈ upperDiscarded S p_ℓ p_i p_j p_r →
        ∃ a b c, (x, a, b, c) ∈ res.2.2) ∧
      (∀ e ∈ res.2.2, e.1 ∈ ys ∧
        IsTriangleWitness S (I e.1) (I e.2.1) (I e.2.2.1) (I e.2.2.2)) from
    h xs hnd (fun _ hx ↦ hx)
  intro ys hys_nd hys_sub
  induction ys with
  | nil => simp [dtPartitionUpper]
  | cons u rest ih =>
    rcases List.nodup_cons.mp hys_nd with ⟨hu_not, hrest_nd⟩
    have hu_xs : u ∈ xs := hys_sub u (List.mem_cons_self ..)
    have hrest_xs : ∀ x ∈ rest, x ∈ xs := fun x hx ↦ hys_sub x (List.mem_cons_of_mem u hx)
    rcases ih hrest_nd hrest_xs with ⟨hnd1, hnd2, hm1, hm2, hdisc, hwit⟩
    simp only [dtPartitionUpper, eval_dtBind, eval_dtQuery]
    set res' := (dtPartitionUpper i_ℓ i_p i_q i_r rest).eval (fun q ↦ q I)
    have huS : I u ∈ S := hsub u hu_xs
    have hqL_iff :
        (if i_p = i_ℓ then decide (u = i_ℓ)
          else decide (0 ≤ orient (I i_ℓ) (I i_p) (I u))) = true ↔
        I u ∈ upperLeftSub S p_ℓ p_i := by
      rw [mem_upperLeftSub_iff]
      by_cases h1 : i_p = i_ℓ
      · have hp1 : p_i = p_ℓ := hpi_eq.mp h1
        simp only [h1, ↓reduceIte, decide_eq_true_eq, hp1, ne_eq, not_true_eq_false, false_and,
          or_false, true_and]
        exact ⟨fun h ↦ h ▸ hℓ, fun h ↦ hinj u hu_xs i_ℓ hℓm (h.trans hℓ.symm)⟩
      · have hp1 : p_i ≠ p_ℓ := fun h ↦ h1 (hpi_eq.mpr h)
        simp only [h1, ↓reduceIte, decide_eq_true_eq, hp1, false_and, false_or, hℓ, hp]
        exact ⟨fun h ↦ ⟨hp1, huS, h⟩, fun h ↦ h.2.2⟩
    have hqR_iff :
        (if i_q = i_r then decide (u = i_r)
          else decide (0 ≤ orient (I i_q) (I i_r) (I u))) = true ↔
        I u ∈ upperRightSub S p_j p_r := by
      rw [mem_upperRightSub_iff]
      by_cases h1 : i_q = i_r
      · have hq1 : p_j = p_r := hqr_eq.mp h1
        simp only [h1, ↓reduceIte, decide_eq_true_eq, hq1, ne_eq, not_true_eq_false, false_and,
          or_false, true_and]
        exact ⟨fun h ↦ h ▸ hr, fun h ↦ hinj u hu_xs i_r hrm (h.trans hr.symm)⟩
      · have hq1 : p_j ≠ p_r := fun h ↦ h1 (hqr_eq.mpr h)
        simp only [h1, ↓reduceIte, decide_eq_true_eq, hq1, false_and, false_or, hq, hr]
        exact ⟨fun h ↦ ⟨hq1, huS, h⟩, fun h ↦ h.2.2⟩
    have hu_not1 : u ∉ res'.1 := fun h ↦ hu_not ((hm1 u).mp h).1
    have hu_not2 : u ∉ res'.2.1 := fun h ↦ hu_not ((hm2 u).mp h).1
    by_cases hL : (if i_p = i_ℓ then decide (u = i_ℓ)
        else decide (0 ≤ orient (I i_ℓ) (I i_p) (I u))) = true
    · have huL : I u ∈ upperLeftSub S p_ℓ p_i := hqL_iff.mp hL
      have hu_notR : I u ∉ upperRightSub S p_j p_r :=
        Finset.disjoint_left.mp (upperLeftSub_disjoint_upperRightSub hS he) huL
      have hRF : (if i_q = i_r then decide (u = i_r)
          else decide (0 ≤ orient (I i_q) (I i_r) (I u))) = false :=
        Bool.eq_false_iff.mpr (fun h ↦ hu_notR (hqR_iff.mp h))
      simp only [hL, hRF, Bool.false_eq_true, ↓reduceIte, DecisionTree.eval_leaf]
      refine ⟨List.nodup_cons.mpr ⟨hu_not1, hnd1⟩, hnd2, fun x ↦ ?_, fun x ↦ ?_,
        fun x hx hxd ↦ ?_, fun e he' ↦ ?_⟩
      · simp only [List.mem_cons, hm1]
        constructor
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨Or.inl rfl, huL⟩
          · exact ⟨Or.inr h1, h2⟩
        · rintro ⟨rfl | h1, h2⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨h1, h2⟩
      · simp only [List.mem_cons, hm2]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
        · rintro ⟨rfl | h1, h2⟩
          · exact absurd h2 hu_notR
          · exact ⟨h1, h2⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact absurd huL ((mem_upperDiscarded_iff.mp hxd).2.1)
        · exact hdisc x hx' hxd
      · rcases hwit e he' with ⟨h1, h2⟩
        exact ⟨List.mem_cons_of_mem u h1, h2⟩
    · have hLF : (if i_p = i_ℓ then decide (u = i_ℓ)
          else decide (0 ≤ orient (I i_ℓ) (I i_p) (I u))) = false := Bool.eq_false_iff.mpr hL
      have hu_notL : I u ∉ upperLeftSub S p_ℓ p_i := fun h ↦ hL (hqL_iff.mpr h)
      by_cases hR : (if i_q = i_r then decide (u = i_r)
          else decide (0 ≤ orient (I i_q) (I i_r) (I u))) = true
      · have huR : I u ∈ upperRightSub S p_j p_r := hqR_iff.mp hR
        simp only [hLF, hR, Bool.false_eq_true, ↓reduceIte, DecisionTree.eval_leaf]
        refine ⟨hnd1, List.nodup_cons.mpr ⟨hu_not2, hnd2⟩, fun x ↦ ?_, fun x ↦ ?_,
          fun x hx hxd ↦ ?_, fun e he' ↦ ?_⟩
        · simp only [List.mem_cons, hm1]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
          · rintro ⟨rfl | h1, h2⟩
            · exact absurd h2 hu_notL
            · exact ⟨h1, h2⟩
        · simp only [List.mem_cons, hm2]
          constructor
          · rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨Or.inl rfl, huR⟩
            · exact ⟨Or.inr h1, h2⟩
          · rintro ⟨rfl | h1, h2⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨h1, h2⟩
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact absurd huR ((mem_upperDiscarded_iff.mp hxd).2.2)
          · exact hdisc x hx' hxd
        · rcases hwit e he' with ⟨h1, h2⟩
          exact ⟨List.mem_cons_of_mem u h1, h2⟩
      · have hRF : (if i_q = i_r then decide (u = i_r)
            else decide (0 ≤ orient (I i_q) (I i_r) (I u))) = false := Bool.eq_false_iff.mpr hR
        have hu_notR : I u ∉ upperRightSub S p_j p_r := fun h ↦ hR (hqR_iff.mpr h)
        have hu_disc : I u ∈ upperDiscarded S p_ℓ p_i p_j p_r :=
          mem_upperDiscarded_iff.mpr ⟨huS, hu_notL, hu_notR⟩
        simp only [hLF, hRF, Bool.false_eq_true, ↓reduceIte, eval_dtBind, eval_dtQuery,
          DecisionTree.eval_leaf]
        refine ⟨hnd1, hnd2, fun x ↦ ?_, fun x ↦ ?_, fun x hx hxd ↦ ?_, fun e he' ↦ ?_⟩
        · simp only [List.mem_cons, hm1]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
          · rintro ⟨rfl | h1, h2⟩
            · exact absurd h2 hu_notL
            · exact ⟨h1, h2⟩
        · simp only [List.mem_cons, hm2]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
          · rintro ⟨rfl | h1, h2⟩
            · exact absurd h2 hu_notR
            · exact ⟨h1, h2⟩
        · rcases List.mem_cons.mp hx with hx1 | hx'
          · rw [hx1]
            by_cases hab : 0 < orient (I i_ℓ) (I i_q) (I u)
            · simp only [hab, decide_true, ↓reduceIte]
              exact ⟨i_ℓ, i_p, i_q, List.mem_cons_self ..⟩
            · simp only [hab, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact ⟨i_ℓ, i_q, i_r, List.mem_cons_self ..⟩
          · rcases hdisc x hx' hxd with ⟨a, b, c, habc⟩
            exact ⟨a, b, c, List.mem_cons_of_mem _ habc⟩
        · rcases List.mem_cons.mp he' with rfl | he''
          · have hquad := mem_interior_quadrangle_witness hS he hu_disc
            by_cases hab : 0 < orient (I i_ℓ) (I i_q) (I u)
            · simp only [hab, decide_true, ↓reduceIte]
              refine ⟨List.mem_cons_self .., ?_⟩
              rw [hℓ, hp, hq]
              rcases hquad with ⟨_, hw⟩ | ⟨hneg, _⟩
              · exact hw
              · rw [hℓ, hq] at hab; linarith
            · simp only [hab, decide_false, Bool.false_eq_true, ↓reduceIte]
              refine ⟨List.mem_cons_self .., ?_⟩
              rw [hℓ, hq, hr]
              rcases hquad with ⟨hpos, _⟩ | ⟨_, hw⟩
              · rw [hℓ, hq] at hab; exact absurd hpos hab
              · exact hw
          · rcases hwit e he'' with ⟨h1, h2⟩
            exact ⟨List.mem_cons_of_mem u h1, h2⟩

/-- **Algorithm 1 (`algo:mcqueen_kirk_seidel`, `main.tex:420-464`)** on a rooted upper set: returns
the list of upper-hull vertex indices (in strictly increasing lexicographic order from `i_ℓ` to
`i_r`) together with triangle witness entries `(u, a, b, c)` for all interior points. -/
noncomputable def kmsUpperTree {n : ℕ} (i_ℓ i_r : Fin n) (S_list : List (Fin n)) :
    DecisionTree (PointArray n → Bool)
      (List (Fin n) × List (Fin n × Fin n × Fin n × Fin n)) :=
  if _hbase : i_ℓ = i_r ∨ S_list.length ≤ 1 then
    .leaf ([i_ℓ], [])
  else
    dtBind (dtSelectLex ((S_list.length - 1) / 2) S_list) fun pivOpt ↦
    match pivOpt with
    | none => .leaf ([i_ℓ], [])
    | some piv =>
        dtBind (findBridgeTree piv S_list) fun (i_p, i_q) ↦
        dtBind (dtPartitionUpper i_ℓ i_p i_q i_r S_list) fun (s1, s2, wHere) ↦
        if _hdec : s1.length < S_list.length ∧ s2.length < S_list.length then
          dtBind (kmsUpperTree i_ℓ i_p s1) fun (h1, w1) ↦
          dtBind (kmsUpperTree i_q i_r s2) fun (h2, w2) ↦
          .leaf (h1 ++ h2, wHere ++ w1 ++ w2)
        else
          .leaf ([i_ℓ], [])
termination_by S_list.length
decreasing_by
  · exact _hdec.1
  · exact _hdec.2

/-- Joint correctness and recursive query-cost specification of `kmsUpperTree` on any rooted upper
set `S`: the returned hull list equals `hullVertices S` in strict `lexLt` order, every non-hull
point receives a valid triangle witness, and the number of binary queries is bounded by
`quadTreeWork 180 S (canonicalUpperQuadTree S p_ℓ p_r)`. -/
theorem kmsUpperTree_spec {n : ℕ} {S : Finset Point2D} {p_ℓ p_r : Point2D}
    (hS : IsRootedUpperSet S p_ℓ p_r) {I : PointArray n} {i_ℓ i_r : Fin n}
    (hℓ : I i_ℓ = p_ℓ) (hr : I i_r = p_r)
    {S_list : List (Fin n)} (hnd : S_list.Nodup)
    (hinj : ∀ x ∈ S_list, ∀ y ∈ S_list, I x = I y → x = y)
    (hsub : ∀ x ∈ S_list, I x ∈ S) (hlen : S_list.length = S.card)
    (hℓm : i_ℓ ∈ S_list) (hrm : i_r ∈ S_list) :
    let res := (kmsUpperTree i_ℓ i_r S_list).eval (fun q ↦ q I)
    res.1.Nodup ∧
    (res.1.map I).Pairwise lexLt ∧
    res.1.head? = some i_ℓ ∧
    res.1.getLast? = some i_r ∧
    (∀ x ∈ res.1, x ∈ S_list) ∧
    (∀ p, p ∈ res.1.map I ↔ p ∈ hullVertices S) ∧
    (∀ u ∈ S_list, I u ∉ hullVertices S → ∃ a b c, (u, a, b, c) ∈ res.2) ∧
    (∀ e ∈ res.2, e.1 ∈ S_list ∧
      IsTriangleWitness S (I e.1) (I e.2.1) (I e.2.2.1) (I e.2.2.2)) ∧
    (dtPathLen (kmsUpperTree i_ℓ i_r S_list) (fun q ↦ q I) : ℝ) ≤
      quadTreeWork 180 S (canonicalUpperQuadTree S p_ℓ p_r) := by
  generalize hm : S.card = m
  induction m using Nat.strongRecOn generalizing S p_ℓ p_r i_ℓ i_r S_list with
  | ind m ih =>
    have htoFinset : (S_list.map I).toFinset = S := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro p hp
        rcases List.mem_map.mp (List.mem_toFinset.mp hp) with ⟨x, hx, rfl⟩
        exact hsub x hx
      · have hmap_nd : (S_list.map I).Nodup :=
          hnd.map_on fun x hx y hy hxy ↦ hinj x hx y hy hxy
        rw [List.toFinset_card_of_nodup hmap_nd, List.length_map, hlen]
    have hmem_of_S : ∀ p ∈ S, ∃ x ∈ S_list, I x = p := fun p hp ↦ by
      rw [← htoFinset, List.mem_toFinset] at hp
      exact List.mem_map.mp hp
    by_cases hbase : i_ℓ = i_r ∨ S_list.length ≤ 1
    · have hpeq : p_ℓ = p_r := by
        rcases hbase with rfl | hle1
        · exact hℓ.symm.trans hr
        · by_contra hne
          have h2 : 2 ≤ S.card := card_ge_two_of_rooted_lt hS
            (lexLt_iff_lexLe_and_ne.mpr ⟨hS.left_le_right, hne⟩)
          omega
      subst hpeq
      have hsing : S = {p_ℓ} := hS.eq_singleton_of_eq rfl
      subst hsing
      have hieq : i_ℓ = i_r := hinj i_ℓ hℓm i_r hrm (hℓ.trans hr.symm)
      have hunfold : kmsUpperTree i_ℓ i_r S_list = .leaf ([i_ℓ], []) := by
        unfold kmsUpperTree
        rw [dite_eq_left hbase]
      have hqt_leaf : canonicalUpperQuadTree ({p_ℓ} : Finset Point2D) p_ℓ p_ℓ = .leaf p_ℓ := by
        conv_lhs => unfold canonicalUpperQuadTree
        classical
        have hnot : ¬ (InGeneralPosition ({p_ℓ} : Finset Point2D) ∧
            IsRootedUpperSet ({p_ℓ} : Finset Point2D) p_ℓ p_ℓ ∧ lexLt p_ℓ p_ℓ) :=
          fun h ↦ lexLt_irrefl p_ℓ h.2.2
        rw [dite_eq_right hnot]
      have hhull_sing : hullVertices ({p_ℓ} : Finset Point2D) = {p_ℓ} := by
        ext x
        rw [mem_hullVertices_iff, Finset.mem_singleton]
        constructor
        · exact fun h ↦ h.1
        · intro hx
          rw [hx]
          have hm := leftmost_mem_hullVertices (Finset.singleton_nonempty p_ℓ)
          have hlm : leftmost ({p_ℓ} : Finset Point2D) (Finset.singleton_nonempty p_ℓ) = p_ℓ :=
            Finset.mem_singleton.mp (leftmost_mem (Finset.singleton_nonempty p_ℓ))
          rw [hlm] at hm
          exact ⟨rfl, (mem_hullVertices_iff.mp hm).2⟩
      rw [hunfold, hqt_leaf]
      simp only [DecisionTree.eval_leaf, List.nodup_singleton, List.map_cons, List.map_nil,
        List.pairwise_singleton, List.head?_cons, List.getLast?_singleton, hieq, List.mem_singleton,
        List.not_mem_nil, dtPathLen_leaf, Nat.cast_zero, quadTreeWork, le_refl, true_and, and_true]
      refine ⟨fun x hx ↦ hx ▸ hrm, fun p ↦ ?_, fun u hu hu_not ↦ ?_, fun _ h ↦ False.elim h⟩
      · rw [hhull_sing, Finset.mem_singleton, hr]
      · exfalso
        have huS : I u = p_ℓ := Finset.mem_singleton.mp (hsub u hu)
        rw [hhull_sing, Finset.mem_singleton] at hu_not
        exact hu_not huS
    · push Not at hbase
      rcases hbase with ⟨hi_ne, hlen2⟩
      have hS2 : 2 ≤ S.card := by omega
      have hlt : lexLt p_ℓ p_r := lexLt_iff_lexLe_and_ne.mpr
        ⟨hS.left_le_right, fun h ↦ hi_ne (hinj i_ℓ hℓm i_r hrm (hℓ.trans (h.trans hr.symm)))⟩
      have hcond : InGeneralPosition S ∧ IsRootedUpperSet S p_ℓ p_r ∧ lexLt p_ℓ p_r :=
        ⟨hS.generalPos, hS, hlt⟩
      let L := canonicalLeft S hS2
      let R := canonicalRight S hS2
      have hsplit : IsLexSplit S L R := isLexSplit_canonical S hS2
      have hbridge_u := existsUnique_upperBridge hS hsplit
      let p_i := hbridge_u.choose.1
      let p_j := hbridge_u.choose.2
      have hb : IsUpperBridge S L R p_i p_j := hbridge_u.choose_spec.1
      have he : IsUpperHullEdge S p_i p_j := (isUpperBridge_iff.mp hb).2.2
      have hqt_node : canonicalUpperQuadTree S p_ℓ p_r =
          .node p_ℓ p_r p_i p_j
            (canonicalUpperQuadTree (upperLeftSub S p_ℓ p_i) p_ℓ p_i)
            (canonicalUpperQuadTree (upperRightSub S p_j p_r) p_j p_r) := by
        conv_lhs => unfold canonicalUpperQuadTree
        classical
        rw [dite_eq_left hcond]
      have hunfold : kmsUpperTree i_ℓ i_r S_list =
          dtBind (dtSelectLex ((S_list.length - 1) / 2) S_list) fun pivOpt ↦
          match pivOpt with
          | none => .leaf ([i_ℓ], [])
          | some piv =>
              dtBind (findBridgeTree piv S_list) fun (i_p, i_q) ↦
              dtBind (dtPartitionUpper i_ℓ i_p i_q i_r S_list) fun (s1, s2, wHere) ↦
              if _hdec : s1.length < S_list.length ∧ s2.length < S_list.length then
                dtBind (kmsUpperTree i_ℓ i_p s1) fun (h1, w1) ↦
                dtBind (kmsUpperTree i_q i_r s2) fun (h2, w2) ↦
                .leaf (h1 ++ h2, wHere ++ w1 ++ w2)
              else
                .leaf ([i_ℓ], []) := by
        conv_lhs => unfold kmsUpperTree
        have hnot : ¬ (i_ℓ = i_r ∨ S_list.length ≤ 1) := by omega
        rw [dite_eq_right hnot]
      have hk_lt : (S_list.length - 1) / 2 < S_list.length := by omega
      obtain ⟨piv, hpiv_eval, hpiv_os⟩ := dtSelectLex_correct hk_lt I
      have hpiv_os' : @List.IsOrderStatistic (Fin n) (fun a b ↦ lexLe (I a) (I b))
          (Classical.decRel _) S_list ((S.card - 1) / 2) piv := by
        simpa [hlen] using hpiv_os
      have hpiv_eq : I piv = canonicalLexSplitPivot S hS2 :=
        eq_canonicalLexSplitPivot_of_isOrderStatistic hS2 hnd hinj hsub hlen hpiv_os'
      have hL_piv : ∀ z ∈ S, z ∈ L ↔ lexLe z (I piv) := fun z hz ↦ by
        rw [mem_canonicalLeft_iff hS2, hpiv_eq]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hz, h⟩⟩
      have hR_piv : ∀ z ∈ S, z ∈ R ↔ ¬ lexLe z (I piv) := fun z hz ↦ by
        rw [mem_canonicalRight_iff hS2, hpiv_eq]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hz, h⟩⟩
      have hL_or : S.card = 2 ∨ 2 ≤ L.card := by
        rw [card_canonicalLeft S hS2]; omega
      obtain ⟨i_p, hip_mem, hip⟩ := hmem_of_S p_i he.left_mem
      obtain ⟨i_q, hiq_mem, hiq⟩ := hmem_of_S p_j he.right_mem
      have hbr_eval : (findBridgeTree piv S_list).eval (fun q ↦ q I) = (i_p, i_q) :=
        findBridgeTree_correct hS.generalPos hsplit hL_or hb hL_piv hR_piv hnd hinj hsub hlen
          hip_mem hiq_mem hip hiq
      have hpart := eval_dtPartitionUpper_spec hS he hℓ hip hiq hr hnd hinj hsub
        hℓm hrm hip_mem hiq_mem
      set partRes := (dtPartitionUpper i_ℓ i_p i_q i_r S_list).eval (fun q ↦ q I)
      rcases hpart_eq : partRes with ⟨s1, s2, wHere⟩
      rw [hpart_eq] at hpart
      rcases hpart with ⟨hnd1, hnd2, hm1, hm2, hdisc, hwit⟩
      have hS1_root := isRootedUpperSet_upperLeftSub hS he
      have hS2_root := isRootedUpperSet_upperRightSub hS he
      have hlen1 : s1.length = (upperLeftSub S p_ℓ p_i).card := by
        have hmap1_nd : (s1.map I).Nodup :=
          hnd1.map_on fun x hx y hy hxy ↦ hinj x ((hm1 x).mp hx).1 y ((hm1 y).mp hy).1 hxy
        have htf1 : (s1.map I).toFinset = upperLeftSub S p_ℓ p_i := by
          ext p
          simp only [List.mem_toFinset, List.mem_map]
          constructor
          · rintro ⟨x, hx, rfl⟩; exact ((hm1 x).mp hx).2
          · intro hp
            obtain ⟨x, hx, rfl⟩ := hmem_of_S p (upperLeftSub_subset hS.left_mem hp)
            exact ⟨x, (hm1 x).mpr ⟨hx, hp⟩, rfl⟩
        rw [← htf1, List.toFinset_card_of_nodup hmap1_nd, List.length_map]
      have hlen2' : s2.length = (upperRightSub S p_j p_r).card := by
        have hmap2_nd : (s2.map I).Nodup :=
          hnd2.map_on fun x hx y hy hxy ↦ hinj x ((hm2 x).mp hx).1 y ((hm2 y).mp hy).1 hxy
        have htf2 : (s2.map I).toFinset = upperRightSub S p_j p_r := by
          ext p
          simp only [List.mem_toFinset, List.mem_map]
          constructor
          · rintro ⟨x, hx, rfl⟩; exact ((hm2 x).mp hx).2
          · intro hp
            obtain ⟨x, hx, rfl⟩ := hmem_of_S p (upperRightSub_subset hS.right_mem hp)
            exact ⟨x, (hm2 x).mpr ⟨hx, hp⟩, rfl⟩
        rw [← htf2, List.toFinset_card_of_nodup hmap2_nd, List.length_map]
      have hcard1_lt : (upperLeftSub S p_ℓ p_i).card < S.card := by
        have hc := Finset.card_le_card (upperLeftSub_subset_left hS hsplit hb)
        rw [card_canonicalLeft S hS2] at hc; omega
      have hcard2_lt : (upperRightSub S p_j p_r).card < S.card := by
        have hc := Finset.card_le_card (upperRightSub_subset_right hS hsplit hb)
        rw [card_canonicalRight S hS2] at hc; omega
      have hdec : s1.length < S_list.length ∧ s2.length < S_list.length := by omega
      have hrec1 := ih (upperLeftSub S p_ℓ p_i).card (by omega) hS1_root hℓ hip hnd1
        (fun x hx y hy ↦ hinj x ((hm1 x).mp hx).1 y ((hm1 y).mp hy).1)
        (fun x hx ↦ ((hm1 x).mp hx).2) hlen1
        ((hm1 i_ℓ).mpr ⟨hℓm, hℓ ▸ hS1_root.left_mem⟩)
        ((hm1 i_p).mpr ⟨hip_mem, hip ▸ hS1_root.right_mem⟩) rfl
      have hrec2 := ih (upperRightSub S p_j p_r).card (by omega) hS2_root hiq hr hnd2
        (fun x hx y hy ↦ hinj x ((hm2 x).mp hx).1 y ((hm2 y).mp hy).1)
        (fun x hx ↦ ((hm2 x).mp hx).2) hlen2'
        ((hm2 i_q).mpr ⟨hiq_mem, hiq ▸ hS2_root.left_mem⟩)
        ((hm2 i_r).mpr ⟨hrm, hr ▸ hS2_root.right_mem⟩) rfl
      set r1 := (kmsUpperTree i_ℓ i_p s1).eval (fun q ↦ q I)
      set r2 := (kmsUpperTree i_q i_r s2).eval (fun q ↦ q I)
      rcases hrec1 with ⟨h1_nd, h1_pw, h1_head, _, h1_sub, h1_hull, h1_wcov, h1_wval, h1_cost⟩
      rcases hrec2 with ⟨h2_nd, h2_pw, _, h2_last, h2_sub, h2_hull, h2_wcov, h2_wval, h2_cost⟩
      have heval_eq : (kmsUpperTree i_ℓ i_r S_list).eval (fun q ↦ q I) =
          (r1.1 ++ r2.1, wHere ++ r1.2 ++ r2.2) := by
        rw [hunfold, eval_dtBind, hpiv_eval]
        dsimp only
        rw [eval_dtBind, hbr_eval]
        dsimp only
        rw [eval_dtBind, show (dtPartitionUpper i_ℓ i_p i_q i_r S_list).eval (fun q ↦ q I) =
          (s1, s2, wHere) from hpart_eq]
        dsimp only
        rw [dite_eq_left hdec, eval_dtBind, eval_dtBind, DecisionTree.eval_leaf]
      have hcross_lt : ∀ a ∈ r1.1.map I, ∀ b ∈ r2.1.map I, lexLt a b := by
        intro a ha b hb'
        have ha1 : a ∈ upperLeftSub S p_ℓ p_i := hullVertices_subset _ ((h1_hull a).mp ha)
        have hb2 : b ∈ upperRightSub S p_j p_r := hullVertices_subset _ ((h2_hull b).mp hb')
        have hle_a : lexLe a p_i := upperLeftSub_le hS he ha1
        have hle_b : lexLe p_j b := upperRightSub_ge hS he hb2
        have h1 : lexLt a p_j := by
          rcases lexLt_or_eq_or_gt a p_i with hlt1 | rfl | hgt1
          · exact lexLt_trans hlt1 he.lex_lt
          · exact he.lex_lt
          · exact absurd hgt1 (lexLe_iff_not_lexLt.mp hle_a)
        rcases lexLt_or_eq_or_gt p_j b with hlt2 | rfl | hgt2
        · exact lexLt_trans h1 hlt2
        · exact h1
        · exact absurd hgt2 (lexLe_iff_not_lexLt.mp hle_b)
      have hdisj_12 : ∀ x ∈ r1.1, ∀ y ∈ r2.1, x ≠ y := fun x hx y hy hxy ↦
        lexLt_irrefl (I x) (hxy ▸ hcross_lt (I x) (List.mem_map_of_mem hx)
          (I y) (List.mem_map_of_mem hy))
      have hcost_eq : dtPathLen (kmsUpperTree i_ℓ i_r S_list) (fun q ↦ q I) =
          dtPathLen (dtSelectLex ((S_list.length - 1) / 2) S_list) (fun q ↦ q I) +
          dtPathLen (findBridgeTree piv S_list) (fun q ↦ q I) +
          dtPathLen (dtPartitionUpper i_ℓ i_p i_q i_r S_list) (fun q ↦ q I) +
          dtPathLen (kmsUpperTree i_ℓ i_p s1) (fun q ↦ q I) +
          dtPathLen (kmsUpperTree i_q i_r s2) (fun q ↦ q I) := by
        rw [hunfold, dtPathLen_dtBind, hpiv_eval]
        dsimp only
        rw [dtPathLen_dtBind, hbr_eval]
        dsimp only
        rw [dtPathLen_dtBind, show (dtPartitionUpper i_ℓ i_p i_q i_r S_list).eval (fun q ↦ q I) =
          (s1, s2, wHere) from hpart_eq]
        dsimp only
        rw [dite_eq_left hdec, dtPathLen_dtBind, dtPathLen_dtBind, dtPathLen_leaf]
        omega
      dsimp only
      rw [heval_eq]
      refine ⟨List.nodup_append.mpr ⟨h1_nd, h2_nd, hdisj_12⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.map_append]
        exact List.pairwise_append.mpr ⟨h1_pw, h2_pw, hcross_lt⟩
      · cases hr1 : r1.1 with
        | nil => rw [hr1] at h1_head; simp at h1_head
        | cons a as => rw [hr1] at h1_head; simpa using h1_head
      · cases hr2 : r2.1 with
        | nil => rw [hr2] at h2_last; simp at h2_last
        | cons b bs =>
          rw [hr2] at h2_last
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b bs)]
          exact h2_last
      · intro x hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · exact ((hm1 x).mp (h1_sub x hx1)).1
        · exact ((hm2 x).mp (h2_sub x hx2)).1
      · intro p
        rw [List.map_append, List.mem_append, h1_hull, h2_hull,
          hullVertices_union_split hS he, Finset.mem_union]
      · intro u hu hu_not
        have huS : I u ∈ S := hsub u hu
        by_cases hu1 : I u ∈ upperLeftSub S p_ℓ p_i
        · have hu_not1 : I u ∉ hullVertices (upperLeftSub S p_ℓ p_i) := fun h ↦
            hu_not (hullVertices_union_split hS he ▸ Finset.mem_union_left _ h)
          rcases h1_wcov u ((hm1 u).mpr ⟨hu, hu1⟩) hu_not1 with ⟨a, b, c, hmem⟩
          exact ⟨a, b, c, List.mem_append_left _ (List.mem_append_right _ hmem)⟩
        · by_cases hu2 : I u ∈ upperRightSub S p_j p_r
          · have hu_not2 : I u ∉ hullVertices (upperRightSub S p_j p_r) := fun h ↦
              hu_not (hullVertices_union_split hS he ▸ Finset.mem_union_right _ h)
            rcases h2_wcov u ((hm2 u).mpr ⟨hu, hu2⟩) hu_not2 with ⟨a, b, c, hmem⟩
            exact ⟨a, b, c, List.mem_append_right _ hmem⟩
          · rcases hdisc u hu (mem_upperDiscarded_iff.mpr ⟨huS, hu1, hu2⟩) with ⟨a, b, c, hmem⟩
            exact ⟨a, b, c, List.mem_append_left _ (List.mem_append_left _ hmem)⟩
      · intro e he'
        rcases List.mem_append.mp he' with he12 | he2
        · rcases List.mem_append.mp he12 with hew | he1
          · exact hwit e hew
          · rcases h1_wval e he1 with ⟨he_s1, hw1⟩
            rcases isTriangleWitness_iff.mp hw1 with ⟨ha, hb', hc, hint⟩
            exact ⟨((hm1 e.1).mp he_s1).1, isTriangleWitness_iff.mpr
              ⟨upperLeftSub_subset hS.left_mem ha, upperLeftSub_subset hS.left_mem hb',
                upperLeftSub_subset hS.left_mem hc, hint⟩⟩
        · rcases h2_wval e he2 with ⟨he_s2, hw2⟩
          rcases isTriangleWitness_iff.mp hw2 with ⟨ha, hb', hc, hint⟩
          exact ⟨((hm2 e.1).mp he_s2).1, isTriangleWitness_iff.mpr
            ⟨upperRightSub_subset hS.right_mem ha, upperRightSub_subset hS.right_mem hb',
              upperRightSub_subset hS.right_mem hc, hint⟩⟩
      · rw [hqt_node, quadTreeWork, hcost_eq]
        have hc1 : dtPathLen (dtSelectLex ((S_list.length - 1) / 2) S_list) (fun q ↦ q I) ≤
            37 * S.card := hlen ▸ dtSelectLex_pathLength_le _ S_list I
        have hc2 : dtPathLen (findBridgeTree piv S_list) (fun q ↦ q I) ≤ 140 * S.card :=
          hlen ▸ findBridgeTree_pathLength_le piv S_list I
        have hc3 : dtPathLen (dtPartitionUpper i_ℓ i_p i_q i_r S_list) (fun q ↦ q I) ≤
            3 * S.card := hlen ▸ dtPathLen_dtPartitionUpper i_ℓ i_p i_q i_r S_list I
        have hc1_r : (dtPathLen (dtSelectLex ((S_list.length - 1) / 2) S_list) (fun q ↦ q I) : ℝ) ≤
            37 * (S.card : ℝ) := by exact_mod_cast hc1
        have hc2_r : (dtPathLen (findBridgeTree piv S_list) (fun q ↦ q I) : ℝ) ≤
            140 * (S.card : ℝ) := by exact_mod_cast hc2
        have hc3_r : (dtPathLen (dtPartitionUpper i_ℓ i_p i_q i_r S_list) (fun q ↦ q I) : ℝ) ≤
            3 * (S.card : ℝ) := by exact_mod_cast hc3
        push_cast
        linarith


end Papers.arxiv_2505_01194
