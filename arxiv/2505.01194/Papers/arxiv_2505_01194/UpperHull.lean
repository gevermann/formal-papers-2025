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

public import Papers.arxiv_2505_01194.PlanarGeometry

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.Basic

/-!
# Rooted Upper Point Sets, Bridges, and Upper–Lower Decomposition (`arXiv:2505.01194`, Section 4)

Upper-hull geometry supporting the Kirkpatrick–McQueen–Seidel algorithm (`main.tex:417-464`) and
quadrangle-tree decomposition (`main.tex:470-495`).

## Main definitions

* `Papers.arxiv_2505_01194.IsUpperHullEdge`: directed upper-hull edge `(u, v)` of `S`.
* `Papers.arxiv_2505_01194.IsRootedUpperSet`: general-position planar set `S` lying on or
  above/left of a base edge `(p_ℓ, p_r)`.
* `Papers.arxiv_2505_01194.IsLexSplit`: nonempty lexicographic partition `(L, R)` of `S`.
* `Papers.arxiv_2505_01194.IsUpperBridge`: upper-hull edge crossing a split `(L, R)`.
* `Papers.arxiv_2505_01194.upperLeftSub`, `Papers.arxiv_2505_01194.upperRightSub`,
  `Papers.arxiv_2505_01194.upperDiscarded`: the partition `(S₁, S₂, S*)` in Algorithm 1.
* `Papers.arxiv_2505_01194.upperHalfSet`, `Papers.arxiv_2505_01194.lowerHalfSet`: splitting an
  arbitrary general-position point set `P` along `(leftmost P, rightmost P)`.

## Main results

* `Papers.arxiv_2505_01194.existsUnique_upperBridge`: existence and uniqueness of the upper-hull
  bridge across any lexicographic split `(L, R)` of a rooted upper set.
* `Papers.arxiv_2505_01194.upperLeftSub_subset_left`,
  `Papers.arxiv_2505_01194.upperRightSub_subset_right`: `S₁ ⊆ L`, `S₂ ⊆ R`, and `Disjoint S₁ S₂`.
* `Papers.arxiv_2505_01194.mem_interior_quadrangle_witness`: every point in `S*` lies strictly
  inside a triangle of the bridge quadrangle `(p_ℓ, p_r, p_j, p_i)`.
* `Papers.arxiv_2505_01194.hullVertices_upperHalfSet`,
  `Papers.arxiv_2505_01194.hullVertices_lowerHalfSetNeg`: upper/lower hull vertices of `P`.
-/

public section

namespace Papers.arxiv_2505_01194

private lemma mem_interior_ball_iff' {s : Set Point2D} {p : Point2D} :
    p ∈ interior s ↔ ∃ ε > 0, Metric.ball p ε ⊆ s := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]

/-- A directed pair `(u, v)` is an *upper hull edge* of `S` if `u, v ∈ S`, `lexLt u v`, and every
point of `S` lies on or to the right of the directed line `u → v` (`orient u v w ≤ 0`). -/
def IsUpperHullEdge (S : Finset Point2D) (u v : Point2D) : Prop :=
  u ∈ S ∧ v ∈ S ∧ lexLt u v ∧ ∀ w ∈ S, orient u v w ≤ 0

/-- Characterization of an upper-hull edge. -/
theorem isUpperHullEdge_iff {S : Finset Point2D} {u v : Point2D} :
    IsUpperHullEdge S u v ↔ u ∈ S ∧ v ∈ S ∧ lexLt u v ∧ ∀ w ∈ S, orient u v w ≤ 0 := Iff.rfl

/-- Left endpoint of an upper-hull edge lies in `S`. -/
theorem IsUpperHullEdge.left_mem {S : Finset Point2D} {u v : Point2D}
    (he : IsUpperHullEdge S u v) : u ∈ S := he.1

/-- Right endpoint of an upper-hull edge lies in `S`. -/
theorem IsUpperHullEdge.right_mem {S : Finset Point2D} {u v : Point2D}
    (he : IsUpperHullEdge S u v) : v ∈ S := he.2.1

/-- An upper-hull edge is strictly oriented left-to-right lexicographically. -/
theorem IsUpperHullEdge.lex_lt {S : Finset Point2D} {u v : Point2D}
    (he : IsUpperHullEdge S u v) : lexLt u v := he.2.2.1

/-- Every point of `S` lies on or below/right of an upper-hull edge. -/
theorem IsUpperHullEdge.orient_le {S : Finset Point2D} {u v : Point2D}
    (he : IsUpperHullEdge S u v) {w : Point2D} (hw : w ∈ S) : orient u v w ≤ 0 := he.2.2.2 w hw

/-- A finite planar point set `S` rooted at `(p_ℓ, p_r)` is a *rooted upper set* if `S` is in
general position, `p_ℓ, p_r ∈ S`, `lexLe p_ℓ p_r`, every `p ∈ S` satisfies `lexLe p_ℓ p` and
`lexLe p p_r`, and `orient p_ℓ p_r p ≥ 0`. -/
structure IsRootedUpperSet (S : Finset Point2D) (p_ℓ p_r : Point2D) : Prop where
  generalPos : InGeneralPosition S
  left_mem : p_ℓ ∈ S
  right_mem : p_r ∈ S
  left_le_right : lexLe p_ℓ p_r
  le_mem : ∀ p ∈ S, lexLe p_ℓ p
  mem_le : ∀ p ∈ S, lexLe p p_r
  above_base : ∀ p ∈ S, 0 ≤ orient p_ℓ p_r p

theorem IsRootedUpperSet.nonempty {S : Finset Point2D} {p_ℓ p_r : Point2D}
    (hS : IsRootedUpperSet S p_ℓ p_r) : S.Nonempty := ⟨p_ℓ, hS.left_mem⟩

theorem IsRootedUpperSet.eq_singleton_of_eq {S : Finset Point2D} {p_ℓ p_r : Point2D}
    (hS : IsRootedUpperSet S p_ℓ p_r) (heq : p_ℓ = p_r) : S = {p_ℓ} := by
  ext p
  simp only [Finset.mem_singleton]
  constructor
  · intro hp
    exact lexLe_antisymm (heq ▸ hS.mem_le p hp) (hS.le_mem p hp)
  · rintro rfl; exact hS.left_mem

theorem IsRootedUpperSet.left_eq_leftmost {S : Finset Point2D} {p_ℓ p_r : Point2D}
    (hS : IsRootedUpperSet S p_ℓ p_r) : p_ℓ = leftmost S hS.nonempty :=
  eq_leftmost_of_le hS.nonempty hS.left_mem hS.le_mem

theorem IsRootedUpperSet.right_eq_rightmost {S : Finset Point2D} {p_ℓ p_r : Point2D}
    (hS : IsRootedUpperSet S p_ℓ p_r) : p_r = rightmost S hS.nonempty :=
  eq_rightmost_of_ge hS.nonempty hS.right_mem hS.mem_le

private lemma mem_hullVertices_of_supporting_line {S : Finset Point2D} {u v x : Point2D}
    (hx : x ∈ S) (huv : u ≠ v) (h0 : orient u v x = 0)
    (hall_S : ∀ w ∈ S, orient u v w ≤ 0) : x ∈ hullVertices S := by
  rw [mem_hullVertices_iff]
  refine ⟨hx, subset_closure (subset_convexHull ℝ _ hx), ?_⟩
  intro hint
  rcases mem_interior_ball_iff'.mp hint with ⟨ε, hε, hball⟩
  let d : Point2D := mkPoint (-(v 1 - u 1)) (v 0 - u 0)
  have hd_ne : ‖d‖ ≠ 0 := by
    intro hnd
    have hd0 : d = 0 := norm_eq_zero.mp hnd
    apply huv
    rw [point2D_ext_iff]
    have h0' := congr_arg (fun z : Point2D ↦ z 0) hd0
    have h1' := congr_arg (fun z : Point2D ↦ z 1) hd0
    simp only [d, mkPoint_zero, mkPoint_one, PiLp.zero_apply] at h0' h1'
    exact ⟨(sub_eq_zero.mp h1').symm, (sub_eq_zero.mp (neg_eq_zero.mp h0')).symm⟩
  have hd_pos : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg d) hd_ne.symm
  let q : Point2D := x + (ε / (2 * ‖d‖)) • d
  have hq : q ∈ convexHullRegion S := hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hε (by positivity))]
    have : ε / (2 * ‖d‖) * ‖d‖ = ε / 2 := by field_simp [hd_ne]
    linarith)
  have hall : ∀ y ∈ convexHullRegion S, orient u v y ≤ 0 := by
    have hconv : Convex ℝ {y : Point2D | orient u v y ≤ 0} := by
      intro y hy z hz a b ha hb hab
      have hlin := orient_affine_comb_three u v y z (0 : Point2D) (wa := a) (wb := b) (wc := 0)
        (by linarith)
      simp only [zero_smul, add_zero, zero_mul] at hlin
      simp only [Set.mem_ofPred_eq] at hy hz ⊢
      rw [hlin]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hy)
        (mul_nonpos_of_nonneg_of_nonpos hb hz)
    exact convexHull_min (fun y hy ↦ hall_S y (Finset.mem_coe.mp hy)) hconv
  have hqle := hall q hq
  have hor_q : orient u v q =
      orient u v x + (ε / (2 * ‖d‖)) * ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) := by
    simp only [orient_eq_det, q, d, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPoint_zero,
      mkPoint_one]
    ring
  have hsq : 0 < (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 := by
    have : (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 = ‖d‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, d]; ring
    rw [this]; positivity
  have hpos : 0 < orient u v q := by
    rw [hor_q, h0, zero_add]
    exact mul_pos (div_pos hε (by positivity)) hsq
  linarith

theorem IsUpperHullEdge.mem_hullVertices_left {S : Finset Point2D} {u v : Point2D}
    (he : IsUpperHullEdge S u v) : u ∈ hullVertices S :=
  mem_hullVertices_of_supporting_line he.1 (lexLt_iff_lexLe_and_ne.mp he.2.2.1).2 (by simp) he.2.2.2

theorem IsUpperHullEdge.mem_hullVertices_right {S : Finset Point2D} {u v : Point2D}
    (he : IsUpperHullEdge S u v) : v ∈ hullVertices S :=
  mem_hullVertices_of_supporting_line he.2.1 (lexLt_iff_lexLe_and_ne.mp he.2.2.1).2 (by simp)
    he.2.2.2

/-- An upper-hull bridge across a partition `(L, R)` of `S` is an upper-hull edge `(u, v)` with
`u ∈ L` and `v ∈ R`. -/
def IsUpperBridge (S L R : Finset Point2D) (u v : Point2D) : Prop :=
  u ∈ L ∧ v ∈ R ∧ IsUpperHullEdge S u v

/-- Characterization of an upper-hull bridge across `(L, R)`. -/
theorem isUpperBridge_iff {S L R : Finset Point2D} {u v : Point2D} :
    IsUpperBridge S L R u v ↔ u ∈ L ∧ v ∈ R ∧ IsUpperHullEdge S u v := Iff.rfl

/-- A lexicographic split `(L, R)` of `S` partitions `S` into two nonempty sets with every point
of `L` strictly lexicographically before every point of `R`. -/
structure IsLexSplit (S L R : Finset Point2D) : Prop where
  left_nonempty : L.Nonempty
  right_nonempty : R.Nonempty
  union_eq : L ∪ R = S
  all_lt : ∀ a ∈ L, ∀ b ∈ R, lexLt a b

theorem IsLexSplit.left_subset {S L R : Finset Point2D} (h : IsLexSplit S L R) : L ⊆ S :=
  h.union_eq ▸ Finset.subset_union_left

theorem IsLexSplit.right_subset {S L R : Finset Point2D} (h : IsLexSplit S L R) : R ⊆ S :=
  h.union_eq ▸ Finset.subset_union_right

theorem IsLexSplit.disjoint {S L R : Finset Point2D} (h : IsLexSplit S L R) : Disjoint L R := by
  rw [Finset.disjoint_left]
  intro a haL haR
  exact lexLt_irrefl a (h.all_lt a haL a haR)

private lemma exists_cwOrderLe_min (o : Point2D) {R : Finset Point2D} (hR : R.Nonempty) :
    ∃ v ∈ R, ∀ w ∈ R, cwOrderLe o v w := by
  induction hR using Finset.Nonempty.cons_induction with
  | singleton a =>
    refine ⟨a, by simp, fun w hw ↦ ?_⟩
    rw [Finset.mem_singleton.mp hw]
    exact cwOrderLe_refl o a
  | cons a s has hs ih =>
    rcases ih with ⟨m, hm, hmin⟩
    rcases cwOrderLe_total o a m with ham | hma
    · refine ⟨a, Finset.mem_cons_self a s, fun w hw ↦ ?_⟩
      rcases Finset.mem_cons.mp hw with hwa | hws
      · rw [hwa]; exact cwOrderLe_refl o a
      · exact cwOrderLe_trans ham (hmin w hws)
    · refine ⟨m, Finset.mem_cons_of_mem hm, fun w hw ↦ ?_⟩
      rcases Finset.mem_cons.mp hw with hwa | hws
      · rw [hwa]; exact hma
      · exact hmin w hws

private lemma exists_next_upperHullEdge {S : Finset Point2D} {p_ℓ p_r : Point2D}
    (hS : IsRootedUpperSet S p_ℓ p_r) {u : Point2D} (hu : u ∈ S) (hur : lexLt u p_r)
    (hu_top : ∀ a ∈ S, ∀ b ∈ S, lexLt a u → lexLt u b → orient a b u ≥ 0) :
    ∃ v ∈ S, lexLt u v ∧ (∀ w ∈ S, orient u v w ≤ 0) ∧
      (∀ a ∈ S, ∀ b ∈ S, lexLt a v → lexLt v b → orient a b v ≥ 0) := by
  classical
  let R := S.filter (fun w ↦ lexLt u w)
  have hRne : R.Nonempty := ⟨p_r, Finset.mem_filter.mpr ⟨hS.right_mem, hur⟩⟩
  obtain ⟨v, hvR, hvmin⟩ := exists_cwOrderLe_min u hRne
  rcases Finset.mem_filter.mp hvR with ⟨hvS, huv⟩
  have hle_all : ∀ w ∈ S, orient u v w ≤ 0 := by
    intro w hwS
    rcases lexLt_or_eq_or_gt u w with huw | rfl | hwu
    · exact orient_le_zero_of_cwOrderLe huv huw (hvmin w (Finset.mem_filter.mpr ⟨hwS, huw⟩))
    · simp
    · have := hu_top w hwS v hvS hwu huv
      have hcy : orient u v w = -orient w v u := by simp only [orient_eq_det]; ring
      linarith
  refine ⟨v, hvS, huv, hle_all, ?_⟩
  intro a haS b hbS hav hvb
  have hle_a := hle_all a haS
  have hle_b := hle_all b hbS
  by_cases hau : a = u
  · subst hau; rw [orient_swap_bc]; linarith
  have hvb_x : v 0 ≤ b 0 := by rcases hvb with h | ⟨h, _⟩ <;> linarith
  have hav_x : a 0 ≤ v 0 := by rcases hav with h | ⟨h, _⟩ <;> linarith
  have huv_x : u 0 ≤ v 0 := by rcases huv with h | ⟨h, _⟩ <;> linarith
  rcases eq_or_lt_of_le huv_x with huv0 | huv0
  · have huv1 : u 1 < v 1 := by
      rcases huv with h | ⟨_, h⟩
      · linarith
      · exact h
    have ha_ge : u 0 ≤ a 0 := by
      simp only [orient_eq_det, huv0, sub_self, zero_mul, zero_sub] at hle_a
      nlinarith
    have ha0 : a 0 = u 0 := by linarith
    have hor0 : orient u v a = 0 := by simp only [orient_eq_det, huv0, ha0]; ring
    exact absurd hor0 (hS.generalPos.orient_ne_zero hu hvS haS
      (lexLt_iff_lexLe_and_ne.mp huv).2 (Ne.symm hau)
      (Ne.symm (lexLt_iff_lexLe_and_ne.mp hav).2))
  · rcases eq_or_lt_of_le hvb_x with hvb0 | hvb0
    · have hvb1 : v 1 < b 1 := by
        rcases hvb with h | ⟨_, h⟩
        · linarith
        · exact h
      have hor_pos : 0 < orient u v b := by
        have : orient u v b = (v 0 - u 0) * (b 1 - v 1) := by
          simp only [orient_eq_det, ← hvb0]; ring
        rw [this]
        exact mul_pos (sub_pos.mpr huv0) (sub_pos.mpr hvb1)
      linarith
    · rcases eq_or_lt_of_le hav_x with hav0 | hav0
      · have hav1 : a 1 < v 1 := by
          rcases hav with h | ⟨_, h⟩
          · linarith
          · exact h
        have : orient a b v = (b 0 - v 0) * (v 1 - a 1) := by
          simp only [orient_eq_det, hav0]; ring
        rw [this]
        exact mul_nonneg (sub_pos.mpr hvb0).le (sub_pos.mpr hav1).le
      · have hid : (v 0 - u 0) * orient a b v =
            (v 0 - a 0) * (-orient u v b) + (b 0 - v 0) * (-orient u v a) := by
          simp only [orient_eq_det]; ring
        have hrhs : 0 ≤ (v 0 - a 0) * (-orient u v b) + (b 0 - v 0) * (-orient u v a) :=
          add_nonneg (mul_nonneg (sub_pos.mpr hav0).le (neg_nonneg.mpr hle_b))
            (mul_nonneg (sub_pos.mpr hvb0).le (neg_nonneg.mpr hle_a))
        nlinarith [sub_pos.mpr huv0]

/-- Existence and uniqueness of the upper-hull bridge across any lexicographic split `(L, R)` of
a rooted upper set `(S, p_ℓ, p_r)`. -/
theorem existsUnique_upperBridge {S L R : Finset Point2D} {p_ℓ p_r : Point2D}
    (hS : IsRootedUpperSet S p_ℓ p_r) (hsplit : IsLexSplit S L R) :
    ∃! e : Point2D × Point2D, IsUpperBridge S L R e.1 e.2 := by
  classical
  have hp_ℓ_L : p_ℓ ∈ L := by
    rcases Finset.mem_union.mp (hsplit.union_eq.symm ▸ hS.left_mem) with hL | hR
    · exact hL
    · rcases hsplit.left_nonempty with ⟨a, haL⟩
      exact absurd (hsplit.all_lt a haL p_ℓ hR)
        (lexLe_iff_not_lexLt.mp (hS.le_mem a (hsplit.left_subset haL)))
  have hp_r_R : p_r ∈ R := by
    rcases Finset.mem_union.mp (hsplit.union_eq.symm ▸ hS.right_mem) with hL | hR
    · rcases hsplit.right_nonempty with ⟨b, hbR⟩
      exact absurd (hsplit.all_lt p_r hL b hbR)
        (lexLe_iff_not_lexLt.mp (hS.mem_le b (hsplit.right_subset hbR)))
    · exact hR
  have hstep_exists : ∀ k : ℕ, ∀ u ∈ L,
      (S.filter (fun w ↦ lexLt u w)).card ≤ k →
      (∀ a ∈ S, ∀ b ∈ S, lexLt a u → lexLt u b → orient a b u ≥ 0) →
      ∃ u' v', IsUpperBridge S L R u' v' := by
    intro k
    induction k with
    | zero =>
      intro u huL hcard _
      have hur : lexLt u p_r := hsplit.all_lt u huL p_r hp_r_R
      have hpos : 0 < (S.filter (fun w ↦ lexLt u w)).card :=
        Finset.card_pos.mpr ⟨p_r, Finset.mem_filter.mpr ⟨hS.right_mem, hur⟩⟩
      omega
    | succ k ih =>
      intro u huL hcard hutop
      have huS : u ∈ S := hsplit.left_subset huL
      have hur : lexLt u p_r := hsplit.all_lt u huL p_r hp_r_R
      obtain ⟨v, hvS, huv, hle_all, hvtop⟩ := exists_next_upperHullEdge hS huS hur hutop
      rcases Finset.mem_union.mp (hsplit.union_eq.symm ▸ hvS) with hvL | hvR
      · apply ih v hvL _ hvtop
        have hss : S.filter (fun w ↦ lexLt v w) ⊂ S.filter (fun w ↦ lexLt u w) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun w hw ↦ ?_, fun heq ↦ ?_⟩
          · rcases Finset.mem_filter.mp hw with ⟨hwS, hvw⟩
            exact Finset.mem_filter.mpr ⟨hwS, lexLt_trans huv hvw⟩
          · have hv_in : v ∈ S.filter (fun w ↦ lexLt u w) := Finset.mem_filter.mpr ⟨hvS, huv⟩
            rw [← heq] at hv_in
            exact lexLt_irrefl v (Finset.mem_filter.mp hv_in).2
        have hlt := Finset.card_lt_card hss
        omega
      · exact ⟨u, v, huL, hvR, huS, hvS, huv, hle_all⟩
  obtain ⟨u, v, huv⟩ := hstep_exists S.card p_ℓ hp_ℓ_L (Finset.card_filter_le _ _)
    (fun a ha b _ hap _ ↦ absurd hap (lexLe_iff_not_lexLt.mp (hS.le_mem a ha)))
  refine ⟨(u, v), huv, ?_⟩
  rintro ⟨u', v'⟩ huv'
  rcases huv with ⟨huL, hvR, huS, hvS, huv_lt, hle⟩
  rcases huv' with ⟨hu'L, hv'R, hu'S, hv'S, huv'_lt, hle'⟩
  have h_case : ∀ (a₁ b₁ a₂ b₂ : Point2D),
      a₁ ∈ L → b₁ ∈ R → a₂ ∈ L → b₂ ∈ R →
      (∀ w ∈ S, orient a₁ b₁ w ≤ 0) → (∀ w ∈ S, orient a₂ b₂ w ≤ 0) →
      lexLt a₁ a₂ → False := by
    intro a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ H₁ H₂ ha12
    have ha₁S := hsplit.left_subset ha₁
    have hb₁S := hsplit.right_subset hb₁
    have ha₂S := hsplit.left_subset ha₂
    have hb₂S := hsplit.right_subset hb₂
    have ha₂b₁ : lexLt a₂ b₁ := hsplit.all_lt a₂ ha₂ b₁ hb₁
    have ha₂b₂ : lexLt a₂ b₂ := hsplit.all_lt a₂ ha₂ b₂ hb₂
    have ha₁b₁ : lexLt a₁ b₁ := hsplit.all_lt a₁ ha₁ b₁ hb₁
    have ha₁b₂ : lexLt a₁ b₂ := hsplit.all_lt a₁ ha₁ b₂ hb₂
    have hx_a1a2 : a₁ 0 ≤ a₂ 0 := by rcases ha12 with h | ⟨h, _⟩ <;> linarith
    have hx_a2b1 : a₂ 0 ≤ b₁ 0 := by rcases ha₂b₁ with h | ⟨h, _⟩ <;> linarith
    have hx_a2b2 : a₂ 0 ≤ b₂ 0 := by rcases ha₂b₂ with h | ⟨h, _⟩ <;> linarith
    have hxb2 : a₁ 0 < b₂ 0 := by
      rcases eq_or_lt_of_le (hx_a1a2.trans hx_a2b2) with heq | hlt
      · have ha20 : a₂ 0 = a₁ 0 := by linarith
        have hor0 : orient a₁ b₂ a₂ = 0 := by simp [orient_eq_det, ← heq, ha20]
        exact absurd hor0 (hS.generalPos.orient_ne_zero ha₁S hb₂S ha₂S
          (lexLt_iff_lexLe_and_ne.mp ha₁b₂).2 (lexLt_iff_lexLe_and_ne.mp ha12).2
          (Ne.symm (lexLt_iff_lexLe_and_ne.mp ha₂b₂).2))
      · exact hlt
    by_cases hb12 : b₁ = b₂
    · subst hb12
      have ho1 := H₁ a₂ ha₂S
      have ho2 := H₂ a₁ ha₁S
      have hswap : orient a₂ b₁ a₁ = -orient a₁ b₁ a₂ := by simp only [orient_eq_det]; ring
      have h0 : orient a₁ b₁ a₂ = 0 := by linarith
      exact hS.generalPos.orient_ne_zero ha₁S hb₁S ha₂S
        (lexLt_iff_lexLe_and_ne.mp ha₁b₁).2 (lexLt_iff_lexLe_and_ne.mp ha12).2
        (Ne.symm (lexLt_iff_lexLe_and_ne.mp ha₂b₁).2) h0
    have hs1 : orient a₁ b₁ a₂ < 0 := lt_of_le_of_ne (H₁ a₂ ha₂S)
      (hS.generalPos.orient_ne_zero ha₁S hb₁S ha₂S
        (lexLt_iff_lexLe_and_ne.mp ha₁b₁).2 (lexLt_iff_lexLe_and_ne.mp ha12).2
        (Ne.symm (lexLt_iff_lexLe_and_ne.mp ha₂b₁).2))
    have hs3 : orient a₂ b₂ a₁ < 0 := lt_of_le_of_ne (H₂ a₁ ha₁S)
      (hS.generalPos.orient_ne_zero ha₂S hb₂S ha₁S
        (lexLt_iff_lexLe_and_ne.mp ha₂b₂).2 (Ne.symm (lexLt_iff_lexLe_and_ne.mp ha12).2)
        (Ne.symm (lexLt_iff_lexLe_and_ne.mp ha₁b₂).2))
    have hs4 : orient a₂ b₂ b₁ < 0 := lt_of_le_of_ne (H₂ b₁ hb₁S)
      (hS.generalPos.orient_ne_zero ha₂S hb₂S hb₁S
        (lexLt_iff_lexLe_and_ne.mp ha₂b₂).2 (lexLt_iff_lexLe_and_ne.mp ha₂b₁).2 (Ne.symm hb12))
    rcases eq_or_lt_of_le hx_a2b2 with hx_eq2 | hxa2b2
    · have hy2 : a₂ 1 < b₂ 1 := by
        rcases ha₂b₂ with h | ⟨_, h⟩
        · linarith
        · exact h
      have hpos : 0 < orient a₂ b₂ a₁ := by
        have : orient a₂ b₂ a₁ = (b₂ 1 - a₂ 1) * (b₂ 0 - a₁ 0) := by
          simp only [orient_eq_det, ← hx_eq2]; ring
        rw [this]
        exact mul_pos (sub_pos.mpr hy2) (sub_pos.mpr hxb2)
      linarith
    have hid : (b₁ 0 - a₂ 0) * orient a₂ b₂ a₁ + (a₂ 0 - a₁ 0) * orient a₂ b₂ b₁ +
        (b₂ 0 - a₂ 0) * orient a₁ b₁ a₂ = 0 := by
      simp only [orient_eq_det]; ring
    have t1 : (b₁ 0 - a₂ 0) * orient a₂ b₂ a₁ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx_a2b1) hs3.le
    have t2 : (a₂ 0 - a₁ 0) * orient a₂ b₂ b₁ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx_a1a2) hs4.le
    have t3 : (b₂ 0 - a₂ 0) * orient a₁ b₁ a₂ < 0 :=
      mul_neg_of_pos_of_neg (sub_pos.mpr hxa2b2) hs1
    linarith
  have hu_eq : u' = u := by
    rcases lexLt_or_eq_or_gt u' u with hlt | heq | hgt
    · exact absurd (h_case u' v' u v hu'L hv'R huL hvR hle' hle hlt) id
    · exact heq
    · exact absurd (h_case u v u' v' huL hvR hu'L hv'R hle hle' hgt) id
  subst hu_eq
  have hv_eq : v' = v := by
    by_contra hne
    have h0 : orient u' v v' = 0 := by
      have hswap : orient u' v' v = -orient u' v v' := orient_swap_bc u' v v'
      have h1 := hle v' hv'S
      have h2 := hle' v hvS
      linarith
    exact hS.generalPos.orient_ne_zero hu'S hvS hv'S
      (lexLt_iff_lexLe_and_ne.mp huv_lt).2 (lexLt_iff_lexLe_and_ne.mp huv'_lt).2
      (Ne.symm hne) h0
  subst hv_eq
  rfl

/-- Partitioning a rooted upper set `(S, p_ℓ, p_r)` by an upper-hull edge `(p_i, p_j)`:
left subproblem `S₁` (points on or above/left of `p_ℓ → p_i`, or `{p_ℓ}` if `p_i = p_ℓ`). -/
noncomputable def upperLeftSub (S : Finset Point2D) (p_ℓ p_i : Point2D) : Finset Point2D := by
  classical
  exact if p_i = p_ℓ then {p_ℓ} else S.filter (fun p ↦ 0 ≤ orient p_ℓ p_i p)

/-- Right subproblem `S₂` (points on or above/left of `p_j → p_r`, or `{p_r}` if `p_j = p_r`). -/
noncomputable def upperRightSub (S : Finset Point2D) (p_j p_r : Point2D) : Finset Point2D := by
  classical
  exact if p_j = p_r then {p_r} else S.filter (fun p ↦ 0 ≤ orient p_j p_r p)

/-- Points strictly discarded in a bridge step: `S* = S \ (S₁ ∪ S₂)`. -/
noncomputable def upperDiscarded (S : Finset Point2D) (p_ℓ p_i p_j p_r : Point2D) :
    Finset Point2D := by
  classical
  exact (S \ upperLeftSub S p_ℓ p_i) \ upperRightSub S p_j p_r

theorem mem_upperLeftSub_iff {S : Finset Point2D} {p_ℓ p_i p : Point2D} :
    p ∈ upperLeftSub S p_ℓ p_i ↔
      (p_i = p_ℓ ∧ p = p_ℓ) ∨ (p_i ≠ p_ℓ ∧ p ∈ S ∧ 0 ≤ orient p_ℓ p_i p) := by
  classical
  unfold upperLeftSub
  split_ifs with h <;> simp [h]

theorem mem_upperRightSub_iff {S : Finset Point2D} {p_j p_r p : Point2D} :
    p ∈ upperRightSub S p_j p_r ↔
      (p_j = p_r ∧ p = p_r) ∨ (p_j ≠ p_r ∧ p ∈ S ∧ 0 ≤ orient p_j p_r p) := by
  classical
  unfold upperRightSub
  split_ifs with h <;> simp [h]

/-- Membership characterization for `upperDiscarded`. -/
theorem mem_upperDiscarded_iff {S : Finset Point2D} {p_ℓ p_i p_j p_r p : Point2D} :
    p ∈ upperDiscarded S p_ℓ p_i p_j p_r ↔
      p ∈ S ∧ p ∉ upperLeftSub S p_ℓ p_i ∧ p ∉ upperRightSub S p_j p_r := by
  classical
  simp [upperDiscarded, and_assoc]

theorem upperLeftSub_subset {S : Finset Point2D} {p_ℓ p_i : Point2D} (hp_ℓ : p_ℓ ∈ S) :
    upperLeftSub S p_ℓ p_i ⊆ S := by
  intro p hp
  rcases mem_upperLeftSub_iff.mp hp with ⟨_, rfl⟩ | ⟨_, hpS, _⟩
  · exact hp_ℓ
  · exact hpS

theorem upperRightSub_subset {S : Finset Point2D} {p_j p_r : Point2D} (hp_r : p_r ∈ S) :
    upperRightSub S p_j p_r ⊆ S := by
  intro p hp
  rcases mem_upperRightSub_iff.mp hp with ⟨_, rfl⟩ | ⟨_, hpS, _⟩
  · exact hp_r
  · exact hpS

/-- Every point of `S₁ = upperLeftSub S p_ℓ p_i` satisfies `lexLe p p_i`. -/
theorem upperLeftSub_le {S : Finset Point2D} {p_ℓ p_r p_i p_j : Point2D}
    (hS : IsRootedUpperSet S p_ℓ p_r) (he : IsUpperHullEdge S p_i p_j)
    {p : Point2D} (hp : p ∈ upperLeftSub S p_ℓ p_i) : lexLe p p_i := by
  rcases mem_upperLeftSub_iff.mp hp with ⟨hpi, rfl⟩ | ⟨hne, hpS, hge⟩
  · exact hpi ▸ lexLe_refl p_i
  · have hℓi : lexLt p_ℓ p_i := lexLt_iff_lexLe_and_ne.mpr ⟨hS.le_mem p_i he.1, Ne.symm hne⟩
    have hij : lexLt p_i p_j := he.2.2.1
    have hor_j : orient p_ℓ p_i p_j < 0 := by
      have hle_ℓ := he.2.2.2 p_ℓ hS.left_mem
      rw [orient_cyclic p_ℓ p_i p_j]
      exact lt_of_le_of_ne hle_ℓ (hS.generalPos.orient_ne_zero he.1 he.2.1 hS.left_mem
        (lexLt_iff_lexLe_and_ne.mp hij).2 hne
        (Ne.symm (lexLt_iff_lexLe_and_ne.mp (lexLt_trans hℓi hij)).2))
    have hle_p : orient p_i p_j p ≤ 0 := he.2.2.2 p hpS
    have hx_id : (-orient p_ℓ p_i p_j) * (p_i 0 - p 0) =
        (-orient p_i p_j p) * (p_i 0 - p_ℓ 0) + (orient p_ℓ p_i p) * (p_j 0 - p_i 0) := by
      simp only [orient_eq_det]; ring
    have hy_id : (-orient p_ℓ p_i p_j) * (p_i 1 - p 1) =
        (-orient p_i p_j p) * (p_i 1 - p_ℓ 1) + (orient p_ℓ p_i p) * (p_j 1 - p_i 1) := by
      simp only [orient_eq_det]; ring
    have hc0 : 0 < -orient p_ℓ p_i p_j := neg_pos.mpr hor_j
    have ca : 0 ≤ -orient p_i p_j p := neg_nonneg.mpr hle_p
    have cb : 0 ≤ orient p_ℓ p_i p := hge
    have hx1 : 0 ≤ p_i 0 - p_ℓ 0 := by rcases hℓi with h | ⟨h, _⟩ <;> linarith
    have hx2 : 0 ≤ p_j 0 - p_i 0 := by rcases hij with h | ⟨h, _⟩ <;> linarith
    have hpx_le : p 0 ≤ p_i 0 := by nlinarith
    rcases lt_or_eq_of_le hpx_le with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      have hterm1 : (-orient p_i p_j p) * (p_i 0 - p_ℓ 0) = 0 := by nlinarith
      have hterm2 : (orient p_ℓ p_i p) * (p_j 0 - p_i 0) = 0 := by nlinarith
      have hy1_ge : (-orient p_i p_j p) * (p_i 1 - p_ℓ 1) ≥ 0 := by
        rcases mul_eq_zero.mp hterm1 with h0 | hx0
        · rw [h0, zero_mul]
        · have hy1 : p_ℓ 1 < p_i 1 := by
            rcases hℓi with h | ⟨_, h⟩
            · linarith
            · exact h
          exact mul_nonneg ca (sub_pos.mpr hy1).le
      have hy2_ge : (orient p_ℓ p_i p) * (p_j 1 - p_i 1) ≥ 0 := by
        rcases mul_eq_zero.mp hterm2 with h0 | hx0
        · rw [h0, zero_mul]
        · have hy2 : p_i 1 < p_j 1 := by
            rcases hij with h | ⟨_, h⟩
            · linarith
            · exact h
          exact mul_nonneg cb (sub_pos.mpr hy2).le
      nlinarith

/-- Every point of `S₂ = upperRightSub S p_j p_r` satisfies `lexLe p_j p`. -/
theorem upperRightSub_ge {S : Finset Point2D} {p_ℓ p_r p_i p_j : Point2D}
    (hS : IsRootedUpperSet S p_ℓ p_r) (he : IsUpperHullEdge S p_i p_j)
    {p : Point2D} (hp : p ∈ upperRightSub S p_j p_r) : lexLe p_j p := by
  rcases mem_upperRightSub_iff.mp hp with ⟨hpj, rfl⟩ | ⟨hne, hpS, hge⟩
  · exact hpj ▸ lexLe_refl p_j
  · have hij : lexLt p_i p_j := he.2.2.1
    have hjr : lexLt p_j p_r := lexLt_iff_lexLe_and_ne.mpr ⟨hS.mem_le p_j he.2.1, hne⟩
    have hor_r : orient p_i p_j p_r < 0 :=
      lt_of_le_of_ne (he.2.2.2 p_r hS.right_mem)
        (hS.generalPos.orient_ne_zero he.1 he.2.1 hS.right_mem
          (lexLt_iff_lexLe_and_ne.mp hij).2
          (lexLt_iff_lexLe_and_ne.mp (lexLt_trans hij hjr)).2 hne)
    have hle_p : orient p_i p_j p ≤ 0 := he.2.2.2 p hpS
    have hx_id : (-orient p_i p_j p_r) * (p 0 - p_j 0) =
        (-orient p_i p_j p) * (p_r 0 - p_j 0) + (orient p_j p_r p) * (p_j 0 - p_i 0) := by
      simp only [orient_eq_det]; ring
    have hy_id : (-orient p_i p_j p_r) * (p 1 - p_j 1) =
        (-orient p_i p_j p) * (p_r 1 - p_j 1) + (orient p_j p_r p) * (p_j 1 - p_i 1) := by
      simp only [orient_eq_det]; ring
    have hc0 : 0 < -orient p_i p_j p_r := neg_pos.mpr hor_r
    have ca : 0 ≤ -orient p_i p_j p := neg_nonneg.mpr hle_p
    have cb : 0 ≤ orient p_j p_r p := hge
    have hx1 : 0 ≤ p_r 0 - p_j 0 := by rcases hjr with h | ⟨h, _⟩ <;> linarith
    have hx2 : 0 ≤ p_j 0 - p_i 0 := by rcases hij with h | ⟨h, _⟩ <;> linarith
    have hpx_ge : p_j 0 ≤ p 0 := by nlinarith
    rcases lt_or_eq_of_le hpx_ge with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      have hterm1 : (-orient p_i p_j p) * (p_r 0 - p_j 0) = 0 := by nlinarith
      have hterm2 : (orient p_j p_r p) * (p_j 0 - p_i 0) = 0 := by nlinarith
      have hy1_ge : (-orient p_i p_j p) * (p_r 1 - p_j 1) ≥ 0 := by
        rcases mul_eq_zero.mp hterm1 with h0 | hx0
        · rw [h0, zero_mul]
        · have hy1 : p_j 1 < p_r 1 := by
            rcases hjr with h | ⟨_, h⟩
            · linarith
            · exact h
          exact mul_nonneg ca (sub_pos.mpr hy1).le
      have hy2_ge : (orient p_j p_r p) * (p_j 1 - p_i 1) ≥ 0 := by
        rcases mul_eq_zero.mp hterm2 with h0 | hx0
        · rw [h0, zero_mul]
        · have hy2 : p_i 1 < p_j 1 := by
            rcases hij with h | ⟨_, h⟩
            · linarith
            · exact h
          exact mul_nonneg cb (sub_pos.mpr hy2).le
      nlinarith

theorem upperLeftSub_disjoint_upperRightSub {S : Finset Point2D} {p_ℓ p_r p_i p_j : Point2D}
    (hS : IsRootedUpperSet S p_ℓ p_r) (he : IsUpperHullEdge S p_i p_j) :
    Disjoint (upperLeftSub S p_ℓ p_i) (upperRightSub S p_j p_r) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  have h1 := upperLeftSub_le hS he hp1
  have h2 := upperRightSub_ge hS he hp2
  exact lexLe_iff_not_lexLt.mp (lexLe_trans h2 h1) he.2.2.1

theorem upperLeftSub_subset_left {S L R : Finset Point2D} {p_ℓ p_r p_i p_j : Point2D}
    (hS : IsRootedUpperSet S p_ℓ p_r) (hsplit : IsLexSplit S L R)
    (hb : IsUpperBridge S L R p_i p_j) : upperLeftSub S p_ℓ p_i ⊆ L := by
  intro p hp
  have hpS : p ∈ S := upperLeftSub_subset hS.left_mem hp
  have hle : lexLe p p_i := upperLeftSub_le hS hb.2.2 hp
  rcases Finset.mem_union.mp (hsplit.union_eq.symm ▸ hpS) with hL | hR
  · exact hL
  · exact absurd (hsplit.all_lt p_i hb.1 p hR) (lexLe_iff_not_lexLt.mp hle)

theorem upperRightSub_subset_right {S L R : Finset Point2D} {p_ℓ p_r p_i p_j : Point2D}
    (hS : IsRootedUpperSet S p_ℓ p_r) (hsplit : IsLexSplit S L R)
    (hb : IsUpperBridge S L R p_i p_j) : upperRightSub S p_j p_r ⊆ R := by
  intro p hp
  have hpS : p ∈ S := upperRightSub_subset hS.right_mem hp
  have hge : lexLe p_j p := upperRightSub_ge hS hb.2.2 hp
  rcases Finset.mem_union.mp (hsplit.union_eq.symm ▸ hpS) with hL | hR
  · exact absurd (hsplit.all_lt p hL p_j hb.2.1) (lexLe_iff_not_lexLt.mp hge)
  · exact hR

theorem isRootedUpperSet_upperLeftSub {S : Finset Point2D} {p_ℓ p_r p_i p_j : Point2D}
    (hS : IsRootedUpperSet S p_ℓ p_r) (he : IsUpperHullEdge S p_i p_j) :
    IsRootedUpperSet (upperLeftSub S p_ℓ p_i) p_ℓ p_i where
  generalPos := hS.generalPos.subset (upperLeftSub_subset hS.left_mem)
  left_mem := by
    rw [mem_upperLeftSub_iff]
    by_cases h : p_i = p_ℓ
    · exact Or.inl ⟨h, rfl⟩
    · exact Or.inr ⟨h, hS.left_mem, by simp⟩
  right_mem := by
    rw [mem_upperLeftSub_iff]
    by_cases h : p_i = p_ℓ
    · exact Or.inl ⟨h, h⟩
    · exact Or.inr ⟨h, he.1, by simp⟩
  left_le_right := hS.le_mem p_i he.1
  le_mem := fun p hp ↦ hS.le_mem p (upperLeftSub_subset hS.left_mem hp)
  mem_le := fun p hp ↦ upperLeftSub_le hS he hp
  above_base := fun p hp ↦ by
    rcases mem_upperLeftSub_iff.mp hp with ⟨hpi, rfl⟩ | ⟨_, _, hge⟩
    · subst hpi; simp
    · exact hge

theorem isRootedUpperSet_upperRightSub {S : Finset Point2D} {p_ℓ p_r p_i p_j : Point2D}
    (hS : IsRootedUpperSet S p_ℓ p_r) (he : IsUpperHullEdge S p_i p_j) :
    IsRootedUpperSet (upperRightSub S p_j p_r) p_j p_r where
  generalPos := hS.generalPos.subset (upperRightSub_subset hS.right_mem)
  left_mem := by
    rw [mem_upperRightSub_iff]
    by_cases h : p_j = p_r
    · exact Or.inl ⟨h, h⟩
    · exact Or.inr ⟨h, he.2.1, by simp⟩
  right_mem := by
    rw [mem_upperRightSub_iff]
    by_cases h : p_j = p_r
    · exact Or.inl ⟨h, rfl⟩
    · exact Or.inr ⟨h, hS.right_mem, by simp⟩
  left_le_right := hS.mem_le p_j he.2.1
  le_mem := fun p hp ↦ upperRightSub_ge hS he hp
  mem_le := fun p hp ↦ hS.mem_le p (upperRightSub_subset hS.right_mem hp)
  above_base := fun p hp ↦ by
    rcases mem_upperRightSub_iff.mp hp with ⟨hpj, rfl⟩ | ⟨_, _, hge⟩
    · subst hpj; simp
    · exact hge

/-- **Triangle witness assignment for discarded points (`GiveWitness`, Algorithm 1 line 462)**:
every point `p ∈ S* = S \ (S₁ ∪ S₂)` lies strictly inside either `△(p_ℓ, p_i, p_j)` (when
`0 < orient p_ℓ p_j p`) or `△(p_ℓ, p_j, p_r)` (when `orient p_ℓ p_j p < 0`). -/
theorem mem_interior_quadrangle_witness {S : Finset Point2D} {p_ℓ p_r p_i p_j p : Point2D}
    (hS : IsRootedUpperSet S p_ℓ p_r) (he : IsUpperHullEdge S p_i p_j)
    (hp : p ∈ upperDiscarded S p_ℓ p_i p_j p_r) :
    (0 < orient p_ℓ p_j p ∧ IsTriangleWitness S p p_ℓ p_i p_j) ∨
    (orient p_ℓ p_j p < 0 ∧ IsTriangleWitness S p p_ℓ p_j p_r) := by
  classical
  simp only [upperDiscarded, Finset.mem_sdiff] at hp
  rcases hp with ⟨⟨hpS, hp1⟩, hp2⟩
  have hp_ne_ℓ : p ≠ p_ℓ := fun h ↦ hp1 (by
    rw [mem_upperLeftSub_iff, h]
    by_cases hi : p_i = p_ℓ
    · exact Or.inl ⟨hi, rfl⟩
    · exact Or.inr ⟨hi, hS.left_mem, by simp⟩)
  have hp_ne_i : p ≠ p_i := fun h ↦ hp1 (by
    rw [mem_upperLeftSub_iff, h]
    by_cases hi : p_i = p_ℓ
    · exact Or.inl ⟨hi, hi⟩
    · exact Or.inr ⟨hi, he.1, by simp⟩)
  have hp_ne_j : p ≠ p_j := fun h ↦ hp2 (by
    rw [mem_upperRightSub_iff, h]
    by_cases hj : p_j = p_r
    · exact Or.inl ⟨hj, hj⟩
    · exact Or.inr ⟨hj, he.2.1, by simp⟩)
  have hp_ne_r : p ≠ p_r := fun h ↦ hp2 (by
    rw [mem_upperRightSub_iff, h]
    by_cases hj : p_j = p_r
    · exact Or.inl ⟨hj, rfl⟩
    · exact Or.inr ⟨hj, hS.right_mem, by simp⟩)
  have hℓr_ne : p_ℓ ≠ p_r := by
    intro h
    have := hS.eq_singleton_of_eq h
    rw [this, Finset.mem_singleton] at hpS
    exact hp_ne_ℓ hpS
  have hℓj_ne : p_ℓ ≠ p_j := by
    intro h
    have hij := lexLe_antisymm (lexLt_iff_lexLe_and_ne.mp he.2.2.1).1 (h ▸ hS.le_mem p_i he.1)
    exact (lexLt_iff_lexLe_and_ne.mp he.2.2.1).2 hij
  have hor_ℓr : 0 < orient p_ℓ p_r p :=
    lt_of_le_of_ne (hS.above_base p hpS)
      (Ne.symm (hS.generalPos.orient_ne_zero hS.left_mem hS.right_mem hpS hℓr_ne hp_ne_ℓ.symm
        hp_ne_r.symm))
  have hor_ij : orient p_i p_j p < 0 :=
    lt_of_le_of_ne (he.2.2.2 p hpS)
      (hS.generalPos.orient_ne_zero he.1 he.2.1 hpS
        (lexLt_iff_lexLe_and_ne.mp he.2.2.1).2 hp_ne_i.symm hp_ne_j.symm)
  have hor_ℓj_ne : orient p_ℓ p_j p ≠ 0 :=
    hS.generalPos.orient_ne_zero hS.left_mem he.2.1 hpS hℓj_ne hp_ne_ℓ.symm hp_ne_j.symm
  rcases lt_or_gt_of_ne hor_ℓj_ne with hneg | hpos
  · right
    refine ⟨hneg, isTriangleWitness_iff.mpr ⟨hS.left_mem, he.2.1, hS.right_mem, ?_⟩⟩
    rw [mem_interior_triangle_iff_orient]
    right
    have hjr_neg : orient p_j p_r p < 0 := by
      by_cases hjr : p_j = p_r
      · subst hjr; linarith [orient_swap_bc p_ℓ p_j p]
      · have hnot : ¬ (0 ≤ orient p_j p_r p) := fun hge ↦
          hp2 (mem_upperRightSub_iff.mpr (Or.inr ⟨hjr, hpS, hge⟩))
        exact lt_of_not_ge hnot
    have hrℓ_neg : orient p_r p_ℓ p < 0 := by rw [orient_swap_ab]; linarith
    exact ⟨hjr_neg, hrℓ_neg, hneg⟩
  · left
    refine ⟨hpos, isTriangleWitness_iff.mpr ⟨hS.left_mem, he.1, he.2.1, ?_⟩⟩
    rw [mem_interior_triangle_iff_orient]
    right
    have hℓi_neg : orient p_ℓ p_i p < 0 := by
      by_cases hℓi : p_i = p_ℓ
      · subst hℓi; linarith
      · have hnot : ¬ (0 ≤ orient p_ℓ p_i p) := fun hge ↦
          hp1 (mem_upperLeftSub_iff.mpr (Or.inr ⟨hℓi, hpS, hge⟩))
        exact lt_of_not_ge hnot
    have hjℓ_neg : orient p_j p_ℓ p < 0 := by rw [orient_swap_ab]; linarith
    exact ⟨hor_ij, hjℓ_neg, hℓi_neg⟩

/-- Upper half of a nonempty planar set `P`: points on or above/left of
`leftmost P → rightmost P`. -/
noncomputable def upperHalfSet (P : Finset Point2D) (hP : P.Nonempty) : Finset Point2D := by
  classical
  exact P.filter (fun p ↦ 0 ≤ orient (leftmost P hP) (rightmost P hP) p)

/-- Membership characterization for `upperHalfSet`. -/
theorem mem_upperHalfSet_iff {P : Finset Point2D} (hP : P.Nonempty) {p : Point2D} :
    p ∈ upperHalfSet P hP ↔ p ∈ P ∧ 0 ≤ orient (leftmost P hP) (rightmost P hP) p := by
  classical
  simp [upperHalfSet]

/-- `upperHalfSet P hP` is a subset of `P`. -/
theorem upperHalfSet_subset {P : Finset Point2D} (hP : P.Nonempty) :
    upperHalfSet P hP ⊆ P := by
  intro p hp
  exact (mem_upperHalfSet_iff hP).mp hp |>.1

/-- Lower half of `P`, reflected through the origin (`p ↦ -p`) so it is itself a rooted upper set
from `-rightmost P` to `-leftmost P`. -/
noncomputable def lowerHalfSetNeg (P : Finset Point2D) (hP : P.Nonempty) : Finset Point2D := by
  classical
  exact (P.filter (fun p ↦ 0 ≤ orient (rightmost P hP) (leftmost P hP) p)).image (fun p ↦ -p)

/-- Membership characterization for `lowerHalfSetNeg`. -/
theorem mem_lowerHalfSetNeg_iff {P : Finset Point2D} (hP : P.Nonempty) {x : Point2D} :
    x ∈ lowerHalfSetNeg P hP ↔
      ∃ p ∈ P, 0 ≤ orient (rightmost P hP) (leftmost P hP) p ∧ -p = x := by
  classical
  simp [lowerHalfSetNeg, and_assoc]

theorem isRootedUpperSet_upperHalfSet {P : Finset Point2D} (hP : P.Nonempty)
    (hgen : InGeneralPosition P) :
    IsRootedUpperSet (upperHalfSet P hP) (leftmost P hP) (rightmost P hP) where
  generalPos := hgen.subset (by classical exact Finset.filter_subset _ _)
  left_mem := by classical exact Finset.mem_filter.mpr ⟨leftmost_mem hP, by simp⟩
  right_mem := by classical exact Finset.mem_filter.mpr ⟨rightmost_mem hP, by simp⟩
  left_le_right := leftmost_le hP (rightmost_mem hP)
  le_mem := fun p hp ↦ leftmost_le hP (by classical exact (Finset.mem_filter.mp hp).1)
  mem_le := fun p hp ↦ le_rightmost hP (by classical exact (Finset.mem_filter.mp hp).1)
  above_base := fun p hp ↦ by classical exact (Finset.mem_filter.mp hp).2

theorem isRootedUpperSet_lowerHalfSetNeg {P : Finset Point2D} (hP : P.Nonempty)
    (hgen : InGeneralPosition P) :
    IsRootedUpperSet (lowerHalfSetNeg P hP) (-(rightmost P hP)) (-(leftmost P hP)) where
  generalPos := (hgen.subset (by classical exact Finset.filter_subset _ _)).neg
  left_mem := by
    classical
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨rightmost_mem hP, by simp⟩)
  right_mem := by
    classical
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨leftmost_mem hP, by simp⟩)
  left_le_right := lexLe_neg_iff.mpr (leftmost_le hP (rightmost_mem hP))
  le_mem := fun p hp ↦ by
    classical
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    exact lexLe_neg_iff.mpr (le_rightmost hP (Finset.mem_filter.mp hq).1)
  mem_le := fun p hp ↦ by
    classical
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    exact lexLe_neg_iff.mpr (leftmost_le hP (Finset.mem_filter.mp hq).1)
  above_base := fun p hp ↦ by
    classical
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    rw [orient_neg_points]
    exact (Finset.mem_filter.mp hq).2

/-- A point `p ∈ P` strictly above `leftmost P → rightmost P` cannot be in `hullVertices P` if it
has a witness in `upperHalfSet P hP`, and conversely `hullVertices (upperHalfSet P hP)` consists
precisely of `hullVertices P ∩ upperHalfSet P hP`. -/
theorem hullVertices_upperHalfSet {P : Finset Point2D} (hP : P.Nonempty)
    (hgen : InGeneralPosition P) :
    hullVertices (upperHalfSet P hP) = hullVertices P ∩ upperHalfSet P hP := by
  classical
  ext p
  simp only [Finset.mem_inter, mem_hullVertices_iff]
  constructor
  · rintro ⟨hpU, hpfrU⟩
    have hpP : p ∈ P := (Finset.mem_filter.mp hpU).1
    refine ⟨⟨hpP, ?_⟩, hpU⟩
    by_cases hlr : p = leftmost P hP ∨ p = rightmost P hP
    · rcases hlr with rfl | rfl
      · exact (mem_hullVertices_iff.mp (leftmost_mem_hullVertices hP)).2
      · exact (mem_hullVertices_iff.mp (rightmost_mem_hullVertices hP)).2
    · push Not at hlr
      have hp_pos : 0 < orient (leftmost P hP) (rightmost P hP) p :=
        lt_of_le_of_ne (Finset.mem_filter.mp hpU).2
          (Ne.symm (hgen.orient_ne_zero (leftmost_mem hP) (rightmost_mem hP) hpP
            (fun h ↦ hlr.1 (lexLe_antisymm (h ▸ le_rightmost hP hpP) (leftmost_le hP hpP)))
            hlr.1.symm hlr.2.symm))
      -- If p ∉ frontier (CH P), then p ∈ interior (CH P), hence p ∈ interior (CH P) ∩ {orient > 0}.
      -- Wait: every point of CH P with orient ≥ 0 actually lies in CH (upperHalfSet P hP)!
      -- Prove the stronger fact: CH(P) ∩ {x | 0 ≤ orient p_ℓ p_r x} ⊆ CH(upperHalfSet P hP)!
      by_contra hnotfr
      have hp_int : p ∈ interior (convexHullRegion P) := by
        by_contra hni
        exact hnotfr ⟨subset_closure (subset_convexHull ℝ _ hpP), hni⟩
      have hopen : IsOpen {x : Point2D | 0 < orient (leftmost P hP) (rightmost P hP) x} := by
        have hcont : Continuous (fun x : Point2D ↦ orient (leftmost P hP) (rightmost P hP) x) := by
          simp_rw [orient_eq_det]
          have hc0 : Continuous (fun q : Point2D ↦ q 0) :=
            PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
          have hc1 : Continuous (fun q : Point2D ↦ q 1) :=
            PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
          fun_prop
        exact isOpen_lt continuous_const hcont
      -- Show CH(P) ∩ {x | 0 ≤ orient p_ℓ p_r x} ⊆ CH(upperHalfSet P hP):
      have hcap : ∀ x ∈ convexHullRegion P,
          0 ≤ orient (leftmost P hP) (rightmost P hP) x →
            x ∈ convexHullRegion (upperHalfSet P hP) := by
        intro x hx hox
        -- Write x as convex combination of P; pair negative-orient points with positive-orient
        -- points along segment intersections with line p_ℓ p_r (which lie on segment p_ℓ p_r ⊆
        -- CH(U))!
        have hsub : convexHullRegion P ⊆
            convexHull ℝ (convexHullRegion (upperHalfSet P hP) ∪
              convexHull ℝ ((P.filter (fun q ↦ orient (leftmost P hP) (rightmost P hP) q ≤ 0) :
                Finset Point2D) : Set Point2D)) := by
          apply convexHull_mono
          intro q hq
          have hqP : q ∈ P := Finset.mem_coe.mp hq
          rcases le_total 0 (orient (leftmost P hP) (rightmost P hP) q) with hge | hle
          · exact Or.inl (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hqP,
            hge⟩)))
          · exact Or.inr (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hqP,
            hle⟩)))
        -- Any point in convexHull (A ∪ B) for convex A, B is (1-t)•a + t•b with a ∈ A, b ∈ B!
        have hx' := hsub hx
        let A := convexHullRegion (upperHalfSet P hP)
        let B := convexHull ℝ ((P.filter (fun q ↦ orient (leftmost P hP) (rightmost P hP) q ≤ 0) :
          Finset Point2D) : Set Point2D)
        have hAB : convexHull ℝ (A ∪ B) = {z | ∃ a ∈ A, ∃ b ∈ B, ∃ r s : ℝ,
            0 ≤ r ∧ 0 ≤ s ∧ r + s = 1 ∧ r • a + s • b = z} := by
          apply Set.Subset.antisymm
          · apply convexHull_min
            · intro z hz
              rcases hz with hA | hB
              · refine ⟨z, hA, leftmost P hP, subset_convexHull ℝ _ (Finset.mem_coe.mpr
                  (Finset.mem_filter.mpr ⟨leftmost_mem hP, by simp⟩)), 1, 0, zero_le_one, le_rfl,
                  add_zero 1, by simp⟩
              · refine ⟨leftmost P hP, subset_convexHull ℝ _ (Finset.mem_coe.mpr
                  (Finset.mem_filter.mpr ⟨leftmost_mem hP, by simp⟩)), z, hB, 0, 1, le_rfl,
                  zero_le_one, zero_add 1, by simp⟩
            · intro z₁ ⟨a₁, ha₁, b₁, hb₁, r₁, s₁, hr₁, hs₁, hrs₁, hz₁⟩
                z₂ ⟨a₂, ha₂, b₂, hb₂, r₂, s₂, hr₂, hs₂, hrs₂, hz₂⟩ u v hu hv huv
              let R := u * r₁ + v * r₂
              let S' := u * s₁ + v * s₂
              have hRS : R + S' = 1 := by
                simp only [R, S']; linear_combination u * hrs₁ + v * hrs₂ + huv
              have hR : 0 ≤ R := add_nonneg (mul_nonneg hu hr₁) (mul_nonneg hv hr₂)
              have hS' : 0 ≤ S' := add_nonneg (mul_nonneg hu hs₁) (mul_nonneg hv hs₂)
              by_cases hR0 : R = 0
              · have hur1 : u * r₁ = 0 := by nlinarith [mul_nonneg hu hr₁, mul_nonneg hv hr₂]
                have hvr2 : v * r₂ = 0 := by nlinarith [mul_nonneg hu hr₁, mul_nonneg hv hr₂]
                have hS1 : S' = 1 := by linarith
                refine ⟨leftmost P hP, subset_convexHull ℝ _ (Finset.mem_coe.mpr
                  (Finset.mem_filter.mpr ⟨leftmost_mem hP, by simp⟩)),
                  (u * s₁) • b₁ + (v * s₂) • b₂,
                  convex_convexHull ℝ _ hb₁ hb₂ (mul_nonneg hu hs₁) (mul_nonneg hv hs₂) hS1,
                  0, 1, le_rfl, zero_le_one, zero_add 1, ?_⟩
                rw [zero_smul, zero_add, one_smul, ← hz₁, ← hz₂, smul_add, smul_add,
                  smul_smul, smul_smul, smul_smul, smul_smul, hur1, hvr2, zero_smul, zero_smul,
                  zero_add, zero_add]
              · by_cases hS0 : S' = 0
                · have hus1 : u * s₁ = 0 := by nlinarith [mul_nonneg hu hs₁, mul_nonneg hv hs₂]
                  have hvs2 : v * s₂ = 0 := by nlinarith [mul_nonneg hu hs₁, mul_nonneg hv hs₂]
                  have hR1 : R = 1 := by linarith
                  refine ⟨(u * r₁) • a₁ + (v * r₂) • a₂,
                    convex_convexHull ℝ _ ha₁ ha₂ (mul_nonneg hu hr₁) (mul_nonneg hv hr₂) hR1,
                    leftmost P hP, subset_convexHull ℝ _ (Finset.mem_coe.mpr
                      (Finset.mem_filter.mpr ⟨leftmost_mem hP, by simp⟩)),
                    1, 0, zero_le_one, le_rfl, add_zero 1, ?_⟩
                  rw [one_smul, zero_smul, add_zero, ← hz₁, ← hz₂, smul_add, smul_add,
                    smul_smul, smul_smul, smul_smul, smul_smul, hus1, hvs2, zero_smul, zero_smul,
                    add_zero, add_zero]
                · have hRpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
                  have hSpos : 0 < S' := lt_of_le_of_ne hS' (Ne.symm hS0)
                  refine ⟨(u * r₁ / R) • a₁ + (v * r₂ / R) • a₂,
                    convex_convexHull ℝ _ ha₁ ha₂ (div_nonneg (mul_nonneg hu hr₁) hR)
                      (div_nonneg (mul_nonneg hv hr₂) hR) (by rw [← add_div, div_self hR0]),
                    (u * s₁ / S') • b₁ + (v * s₂ / S') • b₂,
                    convex_convexHull ℝ _ hb₁ hb₂ (div_nonneg (mul_nonneg hu hs₁) hS')
                      (div_nonneg (mul_nonneg hv hs₂) hS') (by rw [← add_div, div_self hS0]),
                    R, S', hR, hS', hRS, ?_⟩
                  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
                    mul_div_cancel₀ _ hR0, mul_div_cancel₀ _ hR0,
                    mul_div_cancel₀ _ hS0, mul_div_cancel₀ _ hS0,
                    ← hz₁, ← hz₂, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
                  abel
          · rintro z ⟨a, ha, b, hb, r, s, hr, hs, hrs, rfl⟩
            exact convex_convexHull ℝ (A ∪ B) (subset_convexHull ℝ _ (Or.inl ha))
              (subset_convexHull ℝ _ (Or.inr hb)) hr hs hrs
        rw [hAB] at hx'
        rcases hx' with ⟨a, haA, b, hbB, r, s, hr, hs, hrs, rfl⟩
        have hoa : 0 ≤ orient (leftmost P hP) (rightmost P hP) a := by
          have hconv : Convex ℝ {z : Point2D | 0 ≤ orient (leftmost P hP) (rightmost P hP) z} := by
            intro z₁ hz₁ z₂ hz₂ u v hu hv huv
            have hlin := orient_affine_comb_three (leftmost P hP) (rightmost P hP) z₁ z₂ 0
              (wa := u) (wb := v) (wc := 0) (by linarith)
            simp only [zero_smul, add_zero, zero_mul] at hlin
            simp only [Set.mem_ofPred_eq] at hz₁ hz₂ ⊢
            rw [hlin]
            exact add_nonneg (mul_nonneg hu hz₁) (mul_nonneg hv hz₂)
          exact convexHull_min
            (fun z hz ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2) hconv haA
        have hob : orient (leftmost P hP) (rightmost P hP) b ≤ 0 := by
          have hconv : Convex ℝ {z : Point2D | orient (leftmost P hP) (rightmost P hP) z ≤ 0} := by
            intro z₁ hz₁ z₂ hz₂ u v hu hv huv
            have hlin := orient_affine_comb_three (leftmost P hP) (rightmost P hP) z₁ z₂ 0
              (wa := u) (wb := v) (wc := 0) (by linarith)
            simp only [zero_smul, add_zero, zero_mul] at hlin
            simp only [Set.mem_ofPred_eq] at hz₁ hz₂ ⊢
            rw [hlin]
            exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hu hz₁)
              (mul_nonpos_of_nonneg_of_nonpos hv hz₂)
          exact convexHull_min
            (fun z hz ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2) hconv hbB
        -- If s = 0 then r = 1 and r•a + s•b = a ∈ A!
        by_cases hs0 : s = 0
        · have hr1 : r = 1 := by linarith
          simpa [hs0, hr1] using haA
        -- If hob = 0: b lies on segment [leftmost P, rightmost P] ⊆ A!
        -- Actually, in general, find point w on segment [a, b] with orient = 0:
        --   w = ((-hob) / (hoa - hob)) • a + (hoa / (hoa - hob)) • b!
        --   Wait: if hoa = hob = 0 then orient(r•a + s•b) = 0 and both a, b lie on segment
        -- [leftmost, rightmost]!
        have hlin_x : orient (leftmost P hP) (rightmost P hP) (r • a + s • b) =
            r * orient (leftmost P hP) (rightmost P hP) a +
            s * orient (leftmost P hP) (rightmost P hP) b := by
          have := orient_affine_comb_three (leftmost P hP) (rightmost P hP) a b 0
            (wa := r) (wb := s) (wc := 0) (by linarith)
          simpa using this
        -- Every point z ∈ CH(P) has leftmost 0 ≤ z 0 ≤ rightmost 0!
        have hbox : ∀ z ∈ convexHullRegion P,
            leftmost P hP 0 ≤ z 0 ∧ z 0 ≤ rightmost P hP 0 := by
          have hconv : Convex ℝ {z : Point2D | leftmost P hP 0 ≤ z 0 ∧ z 0 ≤ rightmost P hP 0} := by
            intro z₁ hz₁ z₂ hz₂ u v hu hv huv
            simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hz₁ hz₂ ⊢
            refine ⟨?_, ?_⟩
            · calc leftmost P hP 0 = (u + v) * leftmost P hP 0 := by rw [huv, one_mul]
                _ = u * leftmost P hP 0 + v * leftmost P hP 0 := add_mul u v _
                _ ≤ u * z₁ 0 + v * z₂ 0 := add_le_add (mul_le_mul_of_nonneg_left hz₁.1 hu)
                    (mul_le_mul_of_nonneg_left hz₂.1 hv)
            · calc u * z₁ 0 + v * z₂ 0 ≤ u * rightmost P hP 0 + v * rightmost P hP 0 :=
                    add_le_add (mul_le_mul_of_nonneg_left hz₁.2 hu)
                      (mul_le_mul_of_nonneg_left hz₂.2 hv)
                _ = (u + v) * rightmost P hP 0 := (add_mul u v _).symm
                _ = rightmost P hP 0 := by rw [huv, one_mul]
          refine convexHull_min (fun z hz ↦ ?_) hconv
          have hzP : z ∈ P := Finset.mem_coe.mp hz
          exact ⟨by rcases leftmost_le hP hzP with h | ⟨h, _⟩ <;> linarith,
                 by rcases le_rightmost hP hzP with h | ⟨h, _⟩ <;> linarith⟩
        have hseg_sub : ∀ z ∈ convexHullRegion P,
            orient (leftmost P hP) (rightmost P hP) z = 0 → z ∈ A := by
          intro z hzP hoz
          have hbx := hbox z hzP
          have hℓ_A : leftmost P hP ∈ A :=
            subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨leftmost_mem hP,
              by simp⟩))
          have hr_A : rightmost P hP ∈ A :=
            subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨rightmost_mem hP,
              by simp⟩))
          by_cases hxeq : leftmost P hP 0 = rightmost P hP 0
          · -- All points of P have same x-coord, so P has at most 2 points (general position)!
            have hz0 : z 0 = leftmost P hP 0 := by linarith
            -- Since leftmost ≤_lex q ≤_lex rightmost for all q ∈ P, every q ∈ P has q 0 = leftmost
            -- 0
            -- and leftmost 1 ≤ q 1 ≤ rightmost 1, hence orient = 0 for all q ∈ P, so P ⊆
            -- upperHalfSet!
            have hPU : P ⊆ upperHalfSet P hP := by
              intro q hqP
              refine Finset.mem_filter.mpr ⟨hqP, ?_⟩
              have hqx : q 0 = leftmost P hP 0 := by
                have h1 : leftmost P hP 0 ≤ q 0 := by
                  rcases leftmost_le hP hqP with h | ⟨h, _⟩ <;> linarith
                have h2 : q 0 ≤ rightmost P hP 0 := by
                  rcases le_rightmost hP hqP with h | ⟨h, _⟩ <;> linarith
                linarith
              simp [orient_eq_det, hxeq, hqx]
            exact convexHull_mono (Finset.coe_subset.mpr hPU) hzP
          · have hxlt : leftmost P hP 0 < rightmost P hP 0 :=
              lt_of_le_of_ne (by rcases leftmost_le hP (rightmost_mem hP) with h | ⟨h,
                _⟩ <;> linarith)
                hxeq
            let t := (z 0 - leftmost P hP 0) / (rightmost P hP 0 - leftmost P hP 0)
            have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hbx.1) (sub_pos.mpr hxlt).le
            have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hxlt)).mpr (by linarith [hbx.2])
            have hzeq : (1 - t) • leftmost P hP + t • rightmost P hP = z := by
              rw [point2D_ext_iff]
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
              have hne : rightmost P hP 0 - leftmost P hP 0 ≠ 0 := (sub_pos.mpr hxlt).ne'
              simp only [orient_eq_det] at hoz
              constructor
              · field_simp [hne]; ring
              · field_simp [hne]; linear_combination -hoz
            rw [← hzeq]
            exact convex_convexHull ℝ _ hℓ_A hr_A (sub_nonneg.mpr ht1) ht0 (by ring)
        by_cases hdiff : orient (leftmost P hP) (rightmost P hP) a -
            orient (leftmost P hP) (rightmost P hP) b = 0
        · have hoa0 : orient (leftmost P hP) (rightmost P hP) a = 0 := by linarith
          have hob0 : orient (leftmost P hP) (rightmost P hP) b = 0 := by linarith
          have hox0 : orient (leftmost P hP) (rightmost P hP) (r • a + s • b) = 0 := by
            rw [hlin_x, hoa0, hob0]; ring
          exact hseg_sub _ hx hox0
        · have hdpos : 0 < orient (leftmost P hP) (rightmost P hP) a -
              orient (leftmost P hP) (rightmost P hP) b :=
            lt_of_le_of_ne (by linarith) (Ne.symm hdiff)
          let α := (-orient (leftmost P hP) (rightmost P hP) b) /
            (orient (leftmost P hP) (rightmost P hP) a - orient (leftmost P hP) (rightmost P hP) b)
          let β := orient (leftmost P hP) (rightmost P hP) a /
            (orient (leftmost P hP) (rightmost P hP) a - orient (leftmost P hP) (rightmost P hP) b)
          have hα : 0 ≤ α := div_nonneg (neg_nonneg.mpr hob) hdpos.le
          have hβ : 0 ≤ β := div_nonneg hoa hdpos.le
          have hαβ : α + β = 1 := by
            simp only [α, β, ← add_div]
            rw [show -orient (leftmost P hP) (rightmost P hP) b +
              orient (leftmost P hP) (rightmost P hP) a =
              orient (leftmost P hP) (rightmost P hP) a -
              orient (leftmost P hP) (rightmost P hP) b by ring]
            exact div_self hdpos.ne'
          let w := α • a + β • b
          have hwP : w ∈ convexHullRegion P := by
            have haP' : a ∈ convexHullRegion P :=
              convexHull_mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)) haA
            have hbP' : b ∈ convexHullRegion P :=
              convexHull_mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)) hbB
            exact convex_convexHull ℝ _ haP' hbP' hα hβ hαβ
          have how : orient (leftmost P hP) (rightmost P hP) w = 0 := by
            have := orient_affine_comb_three (leftmost P hP) (rightmost P hP) a b 0
              (wa := α) (wb := β) (wc := 0) (by linarith)
            simp only [zero_smul, add_zero, zero_mul] at this
            rw [this]
            simp only [α, β]
            field_simp [hdpos.ne']
            ring
          have hwA : w ∈ A := hseg_sub w hwP how
          -- Now write r•a + s•b as a convex combination of a ∈ A and w ∈ A!
          -- Since orient(r•a + s•b) = r * hoa + s * hob ≥ 0 and hoa > 0 (since s > 0 and hob ≤ 0):
          -- Wait: if hoa = 0 then hob = 0 since r*hoa + s*hob ≥ 0 and s > 0, contradicts hdpos!
          have hoa_pos : 0 < orient (leftmost P hP) (rightmost P hP) a := by
            rcases eq_or_lt_of_le hoa with h0 | hpos
            · rw [← h0, mul_zero, zero_add] at hlin_x
              have : orient (leftmost P hP) (rightmost P hP) b = 0 := by
                have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
                nlinarith
              linarith
            · exact hpos
          have hβ_pos : 0 < β := div_pos hoa_pos hdpos
          let lam := s / β
          have hlam0 : 0 ≤ lam := div_nonneg hs hβ_pos.le
          have hlam1 : lam ≤ 1 := by
            rw [div_le_one hβ_pos]
            simp only [β]
            rw [le_div_iff₀ hdpos]
            nlinarith
          have hcomb : (1 - lam) • a + lam • w = r • a + s • b := by
            simp only [w, smul_add, smul_smul, lam]
            have h1 : s / β * β = s := div_mul_cancel₀ s hβ_pos.ne'
            have h2 : (1 - s / β) + s / β * α = r := by
              have hα1 : α = 1 - β := by linarith
              rw [hα1]
              field_simp [hβ_pos.ne']
              linear_combination -β * hrs
            rw [h1, ← add_assoc, ← add_smul, h2]
          rw [← hcomb]
          exact convex_convexHull ℝ _ haA hwA (sub_nonneg.mpr hlam1) hlam0 (by ring)
      have hp_intU : p ∈ interior (convexHullRegion (upperHalfSet P hP)) := by
        refine mem_interior.mpr ⟨interior (convexHullRegion P) ∩
          {x : Point2D | 0 < orient (leftmost P hP) (rightmost P hP) x}, ?_,
          isOpen_interior.inter hopen, ⟨hp_int, hp_pos⟩⟩
        intro x ⟨hxint, hxpos⟩
        exact hcap x (interior_subset hxint) hxpos.le
      exact hpfrU.2 hp_intU
  · rintro ⟨⟨_, hpfrP⟩, hpU⟩
    refine ⟨hpU, subset_closure (subset_convexHull ℝ _ hpU), ?_⟩
    intro hint
    have hsub : convexHullRegion (upperHalfSet P hP) ⊆ convexHullRegion P :=
      convexHull_mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    exact hpfrP.2 (interior_mono hsub hint)

/-- Symmetric characterization of the lower hull vertices (via `p ↦ -p`). -/
theorem hullVertices_lowerHalfSetNeg {P : Finset Point2D} (hP : P.Nonempty)
    (hgen : InGeneralPosition P) :
    hullVertices (lowerHalfSetNeg P hP) =
      (hullVertices P).image (fun p ↦ -p) ∩ lowerHalfSetNeg P hP := by
  classical
  -- Note: P.image (-·) has leftmost = -rightmost P and rightmost = -leftmost P,
  -- and upperHalfSet (P.image (-·)) = lowerHalfSetNeg P!
  let Q := P.image (fun p ↦ -p)
  have hQ : Q.Nonempty := hP.image _
  have hQgen : InGeneralPosition Q := hgen.neg
  have hQ_left : leftmost Q hQ = -(rightmost P hP) := by
    apply (eq_leftmost_of_le hQ (Finset.mem_image_of_mem _ (rightmost_mem hP)) (fun q hq ↦ ?_)).symm
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    exact lexLe_neg_iff.mpr (le_rightmost hP hp)
  have hQ_right : rightmost Q hQ = -(leftmost P hP) := by
    apply (eq_rightmost_of_ge hQ (Finset.mem_image_of_mem _ (leftmost_mem hP)) (fun q hq ↦ ?_)).symm
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    exact lexLe_neg_iff.mpr (leftmost_le hP hp)
  have hUQ : upperHalfSet Q hQ = lowerHalfSetNeg P hP := by
    ext x
    simp only [upperHalfSet, lowerHalfSetNeg, Finset.mem_filter, Finset.mem_image, Q, hQ_left,
      hQ_right]
    constructor
    · rintro ⟨⟨p, hpP, rfl⟩, hor⟩
      rw [orient_neg_points] at hor
      exact ⟨p, ⟨hpP, hor⟩, rfl⟩
    · rintro ⟨p, ⟨hpP, hor⟩, rfl⟩
      refine ⟨⟨p, hpP, rfl⟩, ?_⟩
      rwa [orient_neg_points]
  have hhullQ : hullVertices Q = (hullVertices P).image (fun p ↦ -p) := by
    have hchQ : convexHullRegion Q = (fun p : Point2D ↦ -p) '' convexHullRegion P := by
      rw [convexHullRegion_eq_convexHull, convexHullRegion_eq_convexHull]
      simp only [Q, Finset.coe_image]
      exact (LinearMap.image_convexHull
        (-LinearMap.id : Point2D →ₗ[ℝ] Point2D) (P : Set Point2D)).symm
    ext x
    simp only [mem_hullVertices_iff, Finset.mem_image, Q]
    constructor
    · rintro ⟨⟨p, hpP, rfl⟩, hpfr⟩
      refine ⟨p, ⟨hpP, ?_⟩, rfl⟩
      have hfr_eq : frontier ((fun z : Point2D ↦ -z) '' convexHullRegion P) =
          (fun z : Point2D ↦ -z) '' frontier (convexHullRegion P) :=
        (Homeomorph.neg Point2D).image_frontier (convexHullRegion P) |>.symm
      rw [hchQ, hfr_eq] at hpfr
      rcases hpfr with ⟨y, hyfr, hyx⟩
      exact (neg_inj.mp hyx) ▸ hyfr
    · rintro ⟨p, ⟨hpP, hpfr⟩, rfl⟩
      refine ⟨⟨p, hpP, rfl⟩, ?_⟩
      have hfr_eq : frontier ((fun z : Point2D ↦ -z) '' convexHullRegion P) =
          (fun z : Point2D ↦ -z) '' frontier (convexHullRegion P) :=
        (Homeomorph.neg Point2D).image_frontier (convexHullRegion P) |>.symm
      rw [hchQ, hfr_eq]
      exact ⟨p, hpfr, rfl⟩
  rw [← hUQ, hullVertices_upperHalfSet hQ hQgen, hhullQ]

end Papers.arxiv_2505_01194
