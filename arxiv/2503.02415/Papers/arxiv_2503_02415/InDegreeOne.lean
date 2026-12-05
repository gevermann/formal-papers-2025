module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroto Fujimaru, Shunsuke Inenaga, "On the
   sensitivity of CDAWG-grammars", arXiv:2503.02415, https://arxiv.org/abs/2503.02415. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02415.EdgeSensitivity
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Perturbation of In-Degree-One CDAWG Nodes: Partition and `z_i` Descent (Section 3.1)

This module formalizes the first half of Section 3.1 of Fujimaru and Inenaga (*On the sensitivity
of CDAWG-grammars*, `arXiv:2503.02415`): suffix links, unique incoming-edge structure for
in-degree-1 nodes, the partition `V₁`, `V₂`, `V₂a`, `V₂b`, `V₂c`, per-node deleted-edge
cancellation, Lemma 8 (`lem:x_inedge`), Definition 1 (`def:z_i`), and repaired Lemma 9
(`lem:position_of_z`).

## Main definitions
* `slink`: suffix link `q` of a non-source maximal repeat `x` in `CDAWG(T)`.
* `parentOf`: unique parent node `y` of an in-degree-1 node `x` in `CDAWG(T)`.
* `SingleEdit.V1`, `V2`, `V2a`, `V2b`, `V2c`: Section 3.1 partition of existing in-degree-1 nodes.
* `bestInEdge`, `zStep`, `zSeq`, `zLastAux`, `SingleEdit.zLast`: Definition 1 (`def:z_i`) descent.

## Main results
* `SingleEdit.card_V1_V2a_V2b_le_sum_deleted_outDeg`:
  `|V₁| + |V₂a| + |V₂b| ≤ ∑_{u ∈ MR(T) \ Q} D_T(u)`.
* `lem_x_inedge` (Lemma 8): at least one of two distinct in-neighbors has a non-prefix occurrence.
* `SingleEdit.lem_position_of_z` (repaired Lemma 9): `a_i < |x| - |q| ∧ |y| ≤ b_i` for every `z_i`.
* `SingleEdit.zLast_spec`: complete specification of the terminal node `z_l(x)` for `x ∈ V₂c`.
-/

namespace Papers.arxiv_2503_02415

public section

universe u
variable {α : Type u}

/-! ## Suffix Links and Unique Incoming-Edge API -/

/-- Convenience helper: an occurrence of `z` at `a` in `x` yields `z <+: x.drop a`. -/
theorem prefix_drop_of_occursAt {x z : List α} {a : ℕ} (hocc : OccursAt x z a) :
    z <+: x.drop a :=
  ⟨(x.drop a).drop z.length, by
    conv_lhs => arg 1; rw [← hocc.2]
    exact List.take_append_drop z.length (x.drop a)⟩

/-- The suffix link `q` of `v` in `CDAWG(T)`: the longest proper suffix of `v` in `M(T)`. -/
@[expose] def slink [DecidableEq α] (T v : List α) : List α :=
  v.drop (v.length - slinkLen T v)

theorem slink_eq_drop [DecidableEq α] (T v : List α) :
    slink T v = v.drop (v.length - slinkLen T v) := rfl

theorem slink_suffix [DecidableEq α] (T v : List α) : slink T v <:+ v :=
  List.drop_suffix _ v

theorem slink_length [DecidableEq α] {T v : List α} (hvne : v ≠ []) :
    (slink T v).length = slinkLen T v := by
  have hlt := slinkLen_lt_length (T := T) hvne
  rw [slink, List.length_drop]
  omega

theorem slink_mem_maximalSet [DecidableEq α] {T v : List α} (hvne : v ≠ []) :
    slink T v ∈ maximalSet T :=
  drop_slinkLen_mem_maximalSet hvne

theorem slink_ne_self [DecidableEq α] {T v : List α} (hvne : v ≠ []) :
    slink T v ≠ v := by
  intro h
  have hlen := congrArg List.length h
  rw [slink_length hvne] at hlen
  have hlt := slinkLen_lt_length (T := T) hvne
  omega

theorem slink_mem_maximalRepeatSet [DecidableEq α] {T v : List α}
    (hv : v ∈ maximalSet T) (hvne : v ≠ []) :
    slink T v ∈ maximalRepeatSet T := by
  rw [mem_maximalRepeatSet]
  refine ⟨mem_maximalSet.mp (slink_mem_maximalSet hvne), ?_⟩
  intro hT
  have hle : (slink T v).length < v.length := by
    rw [slink_length hvne]
    exact slinkLen_lt_length (T := T) hvne
  have hvle : v.length ≤ T.length := (mem_maximalSet.mp hv).1.1.length_le
  rw [hT] at hle
  omega

theorem eq_of_suffix_maximal_gt_slinkLen [DecidableEq α] {T v w : List α}
    (hw : Maximal T w) (hsuf : w <:+ v) (hgt : slinkLen T v < w.length) :
    w = v := by
  by_contra hne
  have hle := le_slinkLen_of_proper_suffix (mem_maximalSet.mpr hw) hsuf hne
  omega

theorem inDeg_pos_of_maximal_ne_nil [DecidableEq α] {T v : List α}
    (hv : Maximal T v) (hvne : v ≠ []) : 0 < inDeg T v := by
  have hcov := (exists_unique_inEdge_covering hv hvne).2
  have hpos : 0 < (nodeVal T v).length := List.length_pos_of_ne_nil (nodeVal_ne_nil hvne)
  obtain ⟨⟨e, _⟩, ⟨he, _, _⟩, _⟩ := hcov 0 hpos
  exact Finset.card_pos.mpr ⟨e, he⟩

theorem inDegOneSet_subset_maximalRepeatSet [DecidableEq α] {T : List α} {d : α}
    (hT : HasUniqueEndMarker T d) :
    inDegOneSet T ⊆ maximalRepeatSet T := by
  intro x hx
  rw [mem_inDegOneSet] at hx
  rw [mem_maximalRepeatSet]
  refine ⟨mem_maximalSet.mp hx.1, ?_⟩
  intro hEq
  subst hEq
  have h2 := two_le_inDeg_self hT
  omega

theorem ne_nil_of_mem_inDegOneSet [DecidableEq α] {T x : List α} (hx : x ∈ inDegOneSet T) :
    x ≠ [] := by
  intro h0
  rw [mem_inDegOneSet] at hx
  have := hx.2
  rw [h0, inDeg_nil_eq_zero] at this
  omega

private noncomputable def parentEdgeOfOpt [DecidableEq α] (T v : List α) :
    Option (List α × α) :=
  if h : (inEdges T v).Nonempty then some (Classical.choose h) else none

/-- Unique parent node `y` of an in-degree-1 node `v` in `CDAWG(T)` (`[]` if no incoming edge). -/
noncomputable def parentOf [DecidableEq α] (T v : List α) : List α :=
  match parentEdgeOfOpt T v with
  | some e => e.1
  | none => []

theorem exists_unique_inEdge_of_inDeg_eq_one [DecidableEq α] {T v : List α}
    (h1 : inDeg T v = 1) :
    ∃ a : α,
      (parentOf T v, a) ∈ inEdges T v ∧
      ∀ e ∈ inEdges T v, e = (parentOf T v, a) := by
  rw [inDeg_eq_card] at h1
  have hne : (inEdges T v).Nonempty := Finset.card_pos.mp (by omega)
  have hmem : Classical.choose hne ∈ inEdges T v := Classical.choose_spec hne
  have hopt : parentEdgeOfOpt T v = some (Classical.choose hne) := by
    simp [parentEdgeOfOpt, hne]
  have hp : parentOf T v = (Classical.choose hne).1 := by
    simp [parentOf, hopt]
  refine ⟨(Classical.choose hne).2, ?_, fun e he => ?_⟩
  · rw [hp]; simpa using hmem
  · rcases Finset.card_eq_one.mp h1 with ⟨e0, he0⟩
    have h1' : e = e0 := by simpa [he0] using he
    have h2' : Classical.choose hne = e0 := by simpa [he0] using hmem
    rw [hp, h1', ← h2']

theorem parentOf_eq_of_mem_inEdges [DecidableEq α] {T v : List α} {e : List α × α}
    (h1 : inDeg T v = 1) (he : e ∈ inEdges T v) :
    parentOf T v = e.1 := by
  obtain ⟨a, _, huniq⟩ := exists_unique_inEdge_of_inDeg_eq_one h1
  have := huniq e he
  rw [this]

/-- For an in-degree-1 node `v ∈ M(T)`, its unique incoming edge `(y, a)` starts at offset `0`,
has `rexp T (y ++ [a]) = v`, `y <+: v`, and spans the entire `nodeVal T v` of length
`|v| - slinkLen T v`. -/
theorem unique_inEdge_spec [DecidableEq α] {T v : List α}
    (hv : Maximal T v) (h1 : inDeg T v = 1) :
    ∃ a : α,
      (parentOf T v, a) ∈ inEdges T v ∧
      edgeOffset T v (parentOf T v, a) = 0 ∧
      rexp T (parentOf T v ++ [a]) = v ∧
      parentOf T v <+: v ∧
      edgeSpan T (parentOf T v, a) = v.length - slinkLen T v := by
  have hvne : v ≠ [] := by
    intro h0; rw [h0, inDeg_nil_eq_zero] at h1; omega
  obtain ⟨a, hmem, huniq⟩ := exists_unique_inEdge_of_inDeg_eq_one h1
  have hcov := exists_unique_inEdge_covering hv hvne
  have hpos : 0 < (nodeVal T v).length := List.length_pos_of_ne_nil (nodeVal_ne_nil hvne)
  obtain ⟨⟨e0, t0⟩, ⟨he0, _, hsum0⟩, _⟩ := hcov.2 0 hpos
  dsimp only at he0 hsum0
  have he0_eq : e0 = (parentOf T v, a) := huniq e0 he0
  subst he0_eq
  have hoff0 : edgeOffset T v (parentOf T v, a) = 0 := by omega
  have hrexp : rexp T (parentOf T v ++ [a]) = v := by
    have hdrop := drop_edgeOffset_eq_rexp hmem
    rw [hoff0, List.drop_zero] at hdrop
    exact hdrop.symm
  have hpre : parentOf T v <+: v := by
    rw [mem_inEdges] at hmem
    have hpre_ua := rexp_prefix (mem_rightExts.mp hmem.2.1)
    rw [hrexp] at hpre_ua
    exact (List.prefix_append _ _).trans hpre_ua
  have hbound : edgeOffset T v (parentOf T v, a) + edgeSpan T (parentOf T v, a) ≤
      (nodeVal T v).length := (hcov.1 _ hmem).1
  have hlast_lt : (nodeVal T v).length - 1 < (nodeVal T v).length := by omega
  obtain ⟨⟨eL, tL⟩, ⟨heL, htL, hsumL⟩, _⟩ := hcov.2 _ hlast_lt
  dsimp only at heL htL hsumL
  have heL_eq : eL = (parentOf T v, a) := huniq eL heL
  subst heL_eq
  have hspan : edgeSpan T (parentOf T v, a) = v.length - slinkLen T v := by
    rw [nodeVal_length hvne] at hbound hsumL
    omega
  exact ⟨a, hmem, hoff0, hrexp, hpre, hspan⟩

/-- If `x ∈ M(T)` has `inDeg T x = 1` with parent `y`, any `RightMax T` prefix `r` of `x.drop a`
(where `a < |x| - slinkLen T x`) strictly longer than `|y| - a` must equal `x.drop a`. -/
theorem rightMax_prefix_drop_eq_of_unique_inEdge [DecidableEq α] {T x r : List α}
    (hx : Maximal T x) (h1 : inDeg T x = 1) {a : ℕ}
    (ha : a < x.length - slinkLen T x)
    (hr_rm : RightMax T r) (hr_pre : r <+: x.drop a)
    (hr_gt : (parentOf T x).length - a < r.length) :
    r = x.drop a := by
  obtain ⟨c, hmem, _, hrexp, hpre_y, hspan⟩ := unique_inEdge_spec hx h1
  set y := parentOf T x
  have hmem' := mem_inEdges.mp hmem
  have hy_max : Maximal T y := (mem_maximalRepeatSet.mp hmem'.1).1
  have hyc_sub : (y ++ [c]) <:+: T := mem_rightExts.mp hmem'.2.1
  have hyc_pre : (y ++ [c]) <+: x := hrexp ▸ rexp_prefix hyc_sub
  have ha_le_y : a ≤ y.length := by
    by_cases hy0 : y = []
    · rw [hy0, edgeSpan_nil] at hspan; simp [hy0]; omega
    · rw [edgeSpan_of_ne_nil T hy0] at hspan; omega
  have hy_lexp : lexp T (y.drop a) = y := by
    by_cases hy0 : y = []
    · simp only [hy0, List.drop_nil]; exact lexp_eq_self (leftMax_nil T)
    · rw [edgeSpan_of_ne_nil T hy0] at hspan
      exact (lexp_drop_eq_self_iff hy_max (by omega)).mpr (by omega)
  have hy_end : endPos T y = endPos T (y.drop a) := by
    conv_lhs => rw [← hy_lexp]
    exact endPos_lexp (rightMax_suffix (List.drop_suffix a y) hy_max.2).1
  have hydc_pre : (y.drop a ++ [c]) <+: x.drop a := by
    rcases hyc_pre with ⟨s, hs⟩
    refine ⟨s, ?_⟩
    have h1' : (y ++ [c] ++ s).drop a = y.drop a ++ [c] ++ s := by
      rw [List.append_assoc, List.drop_append_of_le_length ha_le_y, List.append_assoc]
    rw [← hs, h1']
  have hydc_sub : (y.drop a ++ [c]) <:+: T :=
    hydc_pre.isInfix.trans ((List.drop_suffix a x).isInfix.trans hx.1.1)
  have hspec := rexp_of_same_endPos (List.drop_suffix a y) hy_end hydc_sub
  have hrexp_drop : rexp T (y.drop a ++ [c]) = x.drop a := by
    have hlen_ya : (y.drop a).length = y.length - a := List.length_drop
    have htake : y.take (y.length - (y.drop a).length) = y.take a := by
      congr 1; omega
    have h2 : y.take a ++ rexp T (y.drop a ++ [c]) = y.take a ++ x.drop a := by
      have h3 : x = y.take a ++ rexp T (y.drop a ++ [c]) := by
        simpa only [hrexp, htake] using hspec.2.1
      have htake_x : x.take a = y.take a := by
        rcases hpre_y with ⟨s, hs⟩
        rw [← hs, List.take_append_of_le_length ha_le_y]
      rw [← h3, ← htake_x, List.take_append_drop]
    exact List.append_cancel_left h2
  have hydc_pre_r : (y.drop a ++ [c]) <+: r := by
    rcases hydc_pre with ⟨s₁, hs₁⟩
    rcases hr_pre with ⟨s₂, hs₂⟩
    have hlen_le : (y.drop a ++ [c]).length ≤ r.length := by
      simp only [List.length_append, List.length_singleton, List.length_drop]; omega
    have htake_r : r.take (y.drop a ++ [c]).length = y.drop a ++ [c] := by
      calc
        r.take (y.drop a ++ [c]).length
          = (x.drop a).take (y.drop a ++ [c]).length := by
              rw [← hs₂, List.take_append_of_le_length hlen_le]
        _ = y.drop a ++ [c] := by rw [← hs₁, List.take_left]
    refine ⟨r.drop (y.drop a ++ [c]).length, ?_⟩
    conv_lhs => arg 1; rw [← htake_r]
    exact List.take_append_drop _ r
  have hpre_back : x.drop a <+: r := hrexp_drop ▸ rexp_prefix_of_prefix_rightMax hydc_pre_r hr_rm
  exact hr_pre.eq_of_length (le_antisymm hr_pre.length_le hpre_back.length_le)

/-- No proper substring `z ≠ y` of an in-degree-1 node `x ∈ M(T)` occurring at `[a, b)` with
`a < |x| - slinkLen T x` and `|y| ≤ b` can belong to `MR(T)`. -/
theorem not_mem_maximalRepeatSet_of_occursAt_unique_inEdge [DecidableEq α] {T x z : List α}
    (hx : Maximal T x) (h1 : inDeg T x = 1) {a b : ℕ}
    (hab : a + z.length = b) (hocc : OccursAt x z a)
    (ha : a < x.length - slinkLen T x) (hb : (parentOf T x).length ≤ b)
    (hzy : z ≠ parentOf T x) (hlt : z.length < x.length) :
    z ∉ maximalRepeatSet T := by
  intro hz_mr
  have hz_max : Maximal T z := (mem_maximalRepeatSet.mp hz_mr).1
  set y := parentOf T x
  obtain ⟨c, hmem, _, _, hpre_y, hspan⟩ := unique_inEdge_spec hx h1
  change (y, c) ∈ inEdges T x at hmem
  change y <+: x at hpre_y
  change edgeSpan T (y, c) = x.length - slinkLen T x at hspan
  have hy_max : Maximal T y := (mem_maximalRepeatSet.mp (mem_inEdges.mp hmem).1).1
  have hz_pre_drop : z <+: x.drop a := prefix_drop_of_occursAt hocc
  by_cases hby : b = y.length
  · by_cases hy0 : y = []
    · have hlen0 : z.length = 0 := by simp [hy0] at hby; omega
      exact hzy (List.eq_nil_of_length_eq_zero hlen0 |>.trans hy0.symm)
    · rw [edgeSpan_of_ne_nil T hy0] at hspan
      have hsl_lt : slinkLen T y < y.length := slinkLen_lt_length (T := T) hy0
      have hz_eq_drop : z = y.drop a := by
        rcases hpre_y with ⟨s, hs⟩
        have hdrop : x.drop a = y.drop a ++ s := by
          rw [← hs, List.drop_append_of_le_length (by omega)]
        rw [← hocc.2, hdrop, List.take_append_of_le_length (by simp only [List.length_drop]; omega)]
        exact List.take_of_length_le (by simp only [List.length_drop]; omega)
      have hlexp : lexp T (y.drop a) = y := (lexp_drop_eq_self_iff hy_max (by omega)).mpr (by omega)
      have hzeq : z = y := by
        rw [← lexp_eq_self hz_max.1, hz_eq_drop, hlexp]
      exact hzy hzeq
  · have hb_gt : y.length < b := by omega
    have ha_le_y : a ≤ y.length := by
      by_cases hy0 : y = []
      · rw [hy0, edgeSpan_nil] at hspan; simp [hy0]; omega
      · rw [edgeSpan_of_ne_nil T hy0] at hspan; omega
    have hreq : z = x.drop a :=
      rightMax_prefix_drop_eq_of_unique_inEdge hx h1 ha hz_max.2 hz_pre_drop
        (by change y.length - a < z.length; omega)
    have ha_lt_x : a < x.length := by have := hocc.1; omega
    have hlexp : lexp T (x.drop a) = x := (lexp_drop_eq_self_iff hx ha_lt_x).mpr ha
    have hzeq : z = x := by
      rw [← lexp_eq_self hz_max.1, hreq, hlexp]
    rw [hzeq] at hlt
    omega

/-! ## Section 3.1 Partition (`V₁`, `V₂`, `V₂a`, `V₂b`, `V₂c`) and Deleted-Edge Cancellation -/

namespace SingleEdit

/-- Case 1: in-degree-1 nodes of `CDAWG(T)` that are deleted in `CDAWG(T')`. -/
@[expose] def V1 [DecidableEq α] (e : SingleEdit α) : Finset (List α) :=
  (inDegOneSet e.orig).filter fun x => x ∉ maximalRepeatSet e.edited

/-- Case 2: in-degree-1 nodes of `CDAWG(T)` that survive in `CDAWG(T')` with in-degree `≥ 2`. -/
@[expose] def V2 [DecidableEq α] (e : SingleEdit α) : Finset (List α) :=
  (inDegOneSet e.orig).filter fun x => x ∈ maximalRepeatSet e.edited ∧ 2 ≤ inDeg e.edited x

theorem mem_V2 [DecidableEq α] {e : SingleEdit α} {x : List α} :
    x ∈ e.V2 ↔ x ∈ inDegOneSet e.orig ∧ x ∈ maximalRepeatSet e.edited ∧ 2 ≤ inDeg e.edited x :=
  Finset.mem_filter

/-- Case 2(a): `x ∈ V₂` whose unique parent `y` in `T` is deleted in `T'`. -/
@[expose] noncomputable def V2a [DecidableEq α] (e : SingleEdit α) : Finset (List α) :=
  e.V2.filter fun x => parentOf e.orig x ∉ maximalRepeatSet e.edited

/-- Case 2(b): `x ∈ V₂` whose parent `y` survives in `T'`, while suffix link `q` is deleted. -/
@[expose] noncomputable def V2b [DecidableEq α] (e : SingleEdit α) : Finset (List α) :=
  e.V2.filter fun x =>
    parentOf e.orig x ∈ maximalRepeatSet e.edited ∧ slink e.orig x ∉ maximalRepeatSet e.edited

/-- Case 2(c): `x ∈ V₂` whose parent `y` and suffix link `q` both survive in `T'`. -/
@[expose] noncomputable def V2c [DecidableEq α] (e : SingleEdit α) : Finset (List α) :=
  e.V2.filter fun x =>
    parentOf e.orig x ∈ maximalRepeatSet e.edited ∧ slink e.orig x ∈ maximalRepeatSet e.edited

theorem mem_V2c [DecidableEq α] {e : SingleEdit α} {x : List α} :
    x ∈ e.V2c ↔
      x ∈ e.V2 ∧ parentOf e.orig x ∈ maximalRepeatSet e.edited ∧
        slink e.orig x ∈ maximalRepeatSet e.edited :=
  Finset.mem_filter

theorem inDegOneSet_orig_card_eq [DecidableEq α] (e : SingleEdit α) :
    inDegOneCount e.orig =
      (inDegOneSet e.orig ∩ inDegOneSet e.edited).card + e.V1.card + e.V2.card := by
  have hpart : inDegOneSet e.orig =
      (inDegOneSet e.orig ∩ inDegOneSet e.edited) ∪ (e.V1 ∪ e.V2) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, V1, V2, Finset.mem_filter]
    constructor
    · intro hx
      by_cases hmr : x ∈ maximalRepeatSet e.edited
      · have hxne : x ≠ [] := ne_nil_of_mem_inDegOneSet hx
        have hpos : 0 < inDeg e.edited x :=
          inDeg_pos_of_maximal_ne_nil (mem_maximalRepeatSet.mp hmr).1 hxne
        by_cases h1 : inDeg e.edited x = 1
        · left
          refine ⟨hx, Finset.mem_filter.mpr
            ⟨mem_maximalSet.mpr (mem_maximalRepeatSet.mp hmr).1, h1⟩⟩
        · right; right; exact ⟨hx, hmr, by omega⟩
      · right; left; exact ⟨hx, hmr⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hd12 : Disjoint e.V1 e.V2 := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2.1
  have hd0 : Disjoint (inDegOneSet e.orig ∩ inDegOneSet e.edited) (e.V1 ∪ e.V2) := by
    rw [Finset.disjoint_left]
    intro x h0 h12
    have hx_ed := (Finset.mem_inter.mp h0).2
    have hmr_ed : x ∈ maximalRepeatSet e.edited :=
      inDegOneSet_subset_maximalRepeatSet e.edited_hasUniqueEndMarker hx_ed
    have h1_ed : inDeg e.edited x = 1 := (Finset.mem_filter.mp hx_ed).2
    rcases Finset.mem_union.mp h12 with h1 | h2
    · exact (Finset.mem_filter.mp h1).2 hmr_ed
    · have := (Finset.mem_filter.mp h2).2.2; omega
  conv_lhs => rw [inDegOneCount_eq_card, hpart]
  rw [Finset.card_union_of_disjoint hd0, Finset.card_union_of_disjoint hd12, Nat.add_assoc]

theorem card_V2_eq_sum [DecidableEq α] (e : SingleEdit α) :
    e.V2.card = e.V2a.card + e.V2b.card + e.V2c.card := by
  have hunion : e.V2 = e.V2a ∪ (e.V2b ∪ e.V2c) := by
    ext x
    simp only [Finset.mem_union, V2a, V2b, V2c, Finset.mem_filter]
    by_cases hy : parentOf e.orig x ∈ maximalRepeatSet e.edited <;>
      by_cases hq : slink e.orig x ∈ maximalRepeatSet e.edited <;> simp [hy, hq]
  have hd_bc : Disjoint e.V2b e.V2c := by
    rw [Finset.disjoint_left]
    intro x hb hc
    exact (Finset.mem_filter.mp hb).2.2 (Finset.mem_filter.mp hc).2.2
  have hd_a : Disjoint e.V2a (e.V2b ∪ e.V2c) := by
    rw [Finset.disjoint_left]
    intro x ha hbc
    rcases Finset.mem_union.mp hbc with hb | hc
    · exact (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2.1
    · exact (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hc).2.1
  rw [hunion, Finset.card_union_of_disjoint hd_a, Finset.card_union_of_disjoint hd_bc]
  omega

/-- Per-node deletion-edge cancellation: every deleted node `u ∈ MR(T) \ Q` contributes at most
`1` to `V₁` and at most `1` combined to `V₂a` (as parent) and `V₂b` (as suffix link), while
having `outDeg e.orig u ≥ 2` by Fact 1. -/
theorem card_V1_V2a_V2b_le_sum_deleted_outDeg [DecidableEq α] (e : SingleEdit α) :
    e.V1.card + e.V2a.card + e.V2b.card ≤
      ∑ u ∈ maximalRepeatSet e.orig \ e.Q, outDeg e.orig u := by
  set D := maximalRepeatSet e.orig \ e.Q
  have hD_iff : ∀ u, u ∈ D ↔ u ∈ maximalRepeatSet e.orig ∧ u ∉ maximalRepeatSet e.edited := by
    intro u
    simp only [D, Finset.mem_sdiff, mem_Q]
    tauto
  have hV1_sub : e.V1 ⊆ D := by
    intro x hx
    rw [V1, Finset.mem_filter] at hx
    exact (hD_iff x).mpr
      ⟨inDegOneSet_subset_maximalRepeatSet e.orig_hasUniqueEndMarker hx.1, hx.2⟩
  have hV2a_maps : ∀ x ∈ e.V2a, parentOf e.orig x ∈ D := by
    intro x hx
    rw [V2a, Finset.mem_filter, V2, Finset.mem_filter] at hx
    have hx_mr : x ∈ maximalRepeatSet e.orig :=
      inDegOneSet_subset_maximalRepeatSet e.orig_hasUniqueEndMarker hx.1.1
    have h1 : inDeg e.orig x = 1 := (Finset.mem_filter.mp hx.1.1).2
    obtain ⟨a, hmem, _⟩ := unique_inEdge_spec (mem_maximalRepeatSet.mp hx_mr).1 h1
    exact (hD_iff _).mpr ⟨(mem_inEdges.mp hmem).1, hx.2⟩
  have hV2b_maps : ∀ x ∈ e.V2b, slink e.orig x ∈ D := by
    intro x hx
    rw [V2b, Finset.mem_filter, V2, Finset.mem_filter] at hx
    have hx_mr : x ∈ maximalRepeatSet e.orig :=
      inDegOneSet_subset_maximalRepeatSet e.orig_hasUniqueEndMarker hx.1.1
    have hxne : x ≠ [] := ne_nil_of_mem_inDegOneSet hx.1.1
    exact (hD_iff _).mpr
      ⟨slink_mem_maximalRepeatSet (mem_maximalSet.mpr (mem_maximalRepeatSet.mp hx_mr).1) hxne,
       hx.2.2⟩
  have hlm_of_V2a : ∀ {u x : List α}, x ∈ e.V2a → parentOf e.orig x = u →
      LeftMax e.edited u ∧ u ≠ e.edited := by
    intro u x hx hpar
    rw [V2a, Finset.mem_filter, V2, Finset.mem_filter] at hx
    have hx_mr : x ∈ maximalRepeatSet e.orig :=
      inDegOneSet_subset_maximalRepeatSet e.orig_hasUniqueEndMarker hx.1.1
    have h1 : inDeg e.orig x = 1 := (Finset.mem_filter.mp hx.1.1).2
    obtain ⟨a, hmem, _, _, hpre, _⟩ := unique_inEdge_spec (mem_maximalRepeatSet.mp hx_mr).1 h1
    rw [hpar] at hpre hmem
    have hlt_x : u.length < x.length := by
      have := length_lt_edgeTarget (mem_rightExts.mp (mem_inEdges.mp hmem).2.1)
      rwa [(mem_inEdges.mp hmem).2.2] at this
    have hx_ed_le : x.length ≤ e.edited.length :=
      (mem_maximalRepeatSet.mp hx.1.2.1).1.1.1.length_le
    refine ⟨leftMax_prefix hpre (mem_maximalRepeatSet.mp hx.1.2.1).1.1, fun heq => by
      rw [heq] at hlt_x; omega⟩
  have hrm_of_V2b : ∀ {u x : List α}, x ∈ e.V2b → slink e.orig x = u →
      RightMax e.edited u ∧ u ≠ e.edited := by
    intro u x hx hsl
    rw [V2b, Finset.mem_filter, V2, Finset.mem_filter] at hx
    have hxne : x ≠ [] := ne_nil_of_mem_inDegOneSet hx.1.1
    have hsuf : u <:+ x := hsl ▸ slink_suffix e.orig x
    have hlt_x : u.length < x.length := by
      rw [← hsl, slink_length hxne]; exact slinkLen_lt_length (T := e.orig) hxne
    have hx_ed_le : x.length ≤ e.edited.length :=
      (mem_maximalRepeatSet.mp hx.1.2.1).1.1.1.length_le
    refine ⟨rightMax_suffix hsuf (mem_maximalRepeatSet.mp hx.1.2.1).1.2, fun heq => by
      rw [heq] at hlt_x; omega⟩
  have hca_le : ∀ u ∈ D, (e.V2a.filter fun x => parentOf e.orig x = u).card ≤ 1 := by
    intro u hu
    rw [Finset.card_le_one]
    intro x₁ hx₁ x₂ hx₂
    rw [Finset.mem_filter] at hx₁ hx₂
    by_contra hne
    have hu_not_ed : u ∉ maximalRepeatSet e.edited := ((hD_iff u).mp hu).2
    have ⟨hlm, hune⟩ := hlm_of_V2a hx₁.1 hx₁.2
    have hget : ∀ {x : List α}, x ∈ e.V2a → parentOf e.orig x = u →
        ∃ a : α, a ∈ rightExts e.edited u ∧ edgeTarget e.orig u a = x := by
      intro x hx hpar
      rw [V2a, Finset.mem_filter, V2, Finset.mem_filter] at hx
      have hx_mr := inDegOneSet_subset_maximalRepeatSet e.orig_hasUniqueEndMarker hx.1.1
      have h1 := (Finset.mem_filter.mp hx.1.1).2
      obtain ⟨a, hmem, _, hrexp, _, _⟩ := unique_inEdge_spec (mem_maximalRepeatSet.mp hx_mr).1 h1
      rw [hpar] at hmem hrexp
      have hua_pre : (u ++ [a]) <+: x :=
        hrexp ▸ rexp_prefix (mem_rightExts.mp (mem_inEdges.mp hmem).2.1)
      have hua_ed : (u ++ [a]) <:+: e.edited :=
        hua_pre.isInfix.trans (mem_maximalRepeatSet.mp hx.1.2.1).1.1.1
      exact ⟨a, mem_rightExts.mpr hua_ed, (mem_inEdges.mp hmem).2.2⟩
    obtain ⟨a₁, ha₁, ht₁⟩ := hget hx₁.1 hx₁.2
    obtain ⟨a₂, ha₂, ht₂⟩ := hget hx₂.1 hx₂.2
    have ha_ne : a₁ ≠ a₂ := fun heq => hne (ht₁.symm.trans (by rw [heq]; exact ht₂))
    have hrm : RightMax e.edited u :=
      ⟨hlm.1, Or.inl (two_le_card_rightExts_iff.mpr
        ⟨a₁, a₂, ha_ne, mem_rightExts.mp ha₁, mem_rightExts.mp ha₂⟩)⟩
    exact hu_not_ed (mem_maximalRepeatSet.mpr ⟨⟨hlm, hrm⟩, hune⟩)
  have hcb_le : ∀ u ∈ D, (e.V2b.filter fun x => slink e.orig x = u).card ≤ 1 := by
    intro u hu
    rw [Finset.card_le_one]
    intro x₁ hx₁ x₂ hx₂
    rw [Finset.mem_filter] at hx₁ hx₂
    by_contra hne
    have hu_not_ed : u ∉ maximalRepeatSet e.edited := ((hD_iff u).mp hu).2
    have ⟨hrm, hune⟩ := hrm_of_V2b hx₁.1 hx₁.2
    have hchar : ∀ {x : List α}, x ∈ e.V2b → slink e.orig x = u →
        ∃ c : α, (c :: u) <:+ x ∧ c ∈ leftExts e.edited u := by
      intro x hx hsl
      rw [V2b, Finset.mem_filter, V2, Finset.mem_filter] at hx
      have hxne : x ≠ [] := ne_nil_of_mem_inDegOneSet hx.1.1
      have hsuf : u <:+ x := hsl ▸ slink_suffix e.orig x
      have hlt : u.length < x.length := by
        rw [← hsl, slink_length hxne]; exact slinkLen_lt_length (T := e.orig) hxne
      rcases hsuf with ⟨p, hp⟩
      have hpne : p ≠ [] := by
        intro h0; have := congrArg List.length hp; simp [h0] at this; omega
      let c := p.getLast hpne
      have hcu_suf : (c :: u) <:+ x := ⟨p.dropLast, by
        calc
          p.dropLast ++ c :: u = (p.dropLast ++ [c]) ++ u := by
            rw [List.append_assoc, List.singleton_append]
          _ = p ++ u := by rw [List.dropLast_append_getLast hpne]
          _ = x := hp⟩
      have hcu_ed : (c :: u) <:+: e.edited :=
        hcu_suf.isInfix.trans (mem_maximalRepeatSet.mp hx.1.2.1).1.1.1
      exact ⟨c, hcu_suf, mem_leftExts.mpr hcu_ed⟩
    obtain ⟨c₁, hc₁_suf, hc₁_le⟩ := hchar hx₁.1 hx₁.2
    obtain ⟨c₂, hc₂_suf, hc₂_le⟩ := hchar hx₂.1 hx₂.2
    by_cases hceq : c₁ = c₂
    · subst hceq
      have hx₁_mr := inDegOneSet_subset_maximalRepeatSet e.orig_hasUniqueEndMarker
        (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁.1).1).1
      have hx₂_mr := inDegOneSet_subset_maximalRepeatSet e.orig_hasUniqueEndMarker
        (Finset.mem_filter.mp (Finset.mem_filter.mp hx₂.1).1).1
      have hx₁_ne := ne_nil_of_mem_inDegOneSet
        (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁.1).1).1
      have hx₂_ne := ne_nil_of_mem_inDegOneSet
        (Finset.mem_filter.mp (Finset.mem_filter.mp hx₂.1).1).1
      have hw_rm : RightMax e.orig (c₁ :: u) :=
        rightMax_suffix hc₁_suf (mem_maximalRepeatSet.mp hx₁_mr).1.2
      have hv_max : Maximal e.orig (lexp e.orig (c₁ :: u)) := lexp_maximal hw_rm
      have hv_suf₁ : lexp e.orig (c₁ :: u) <:+ x₁ :=
        lexp_suffix_of_suffix_leftMax hc₁_suf (mem_maximalRepeatSet.mp hx₁_mr).1.1
      have hv_suf₂ : lexp e.orig (c₁ :: u) <:+ x₂ :=
        lexp_suffix_of_suffix_leftMax hc₂_suf (mem_maximalRepeatSet.mp hx₂_mr).1.1
      have hv_len : u.length + 1 ≤ (lexp e.orig (c₁ :: u)).length := by
        have := (lexp_suffix hw_rm.1).length_le
        simpa using this
      have h1_eq : lexp e.orig (c₁ :: u) = x₁ :=
        eq_of_suffix_maximal_gt_slinkLen hv_max hv_suf₁
          (by rw [← slink_length hx₁_ne, hx₁.2]; omega)
      have h2_eq : lexp e.orig (c₁ :: u) = x₂ :=
        eq_of_suffix_maximal_gt_slinkLen hv_max hv_suf₂
          (by rw [← slink_length hx₂_ne, hx₂.2]; omega)
      exact hne (h1_eq.symm.trans h2_eq)
    · have hlm : LeftMax e.edited u :=
        ⟨hrm.1, Or.inl (two_le_card_leftExts_iff.mpr
          ⟨c₁, c₂, hceq, mem_leftExts.mp hc₁_le, mem_leftExts.mp hc₂_le⟩)⟩
      exact hu_not_ed (mem_maximalRepeatSet.mpr ⟨⟨hlm, hrm⟩, hune⟩)
  have hcab_le : ∀ u ∈ D,
      (e.V2a.filter fun x => parentOf e.orig x = u).card +
      (e.V2b.filter fun x => slink e.orig x = u).card ≤ 1 := by
    intro u hu
    have h1 := hca_le u hu
    have h2 := hcb_le u hu
    by_contra hgt
    have ha_pos : 0 < (e.V2a.filter fun x => parentOf e.orig x = u).card := by omega
    have hb_pos : 0 < (e.V2b.filter fun x => slink e.orig x = u).card := by omega
    obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp ha_pos
    obtain ⟨x₂, hx₂⟩ := Finset.card_pos.mp hb_pos
    rw [Finset.mem_filter] at hx₁ hx₂
    have ⟨hlm, hune⟩ := hlm_of_V2a hx₁.1 hx₁.2
    have ⟨hrm, _⟩ := hrm_of_V2b hx₂.1 hx₂.2
    exact ((hD_iff u).mp hu).2 (mem_maximalRepeatSet.mpr ⟨⟨hlm, hrm⟩, hune⟩)
  have hV1_sum : e.V1.card = ∑ u ∈ D, (if u ∈ e.V1 then 1 else 0) := by
    have hfilt : D.filter (· ∈ e.V1) = e.V1 := by
      ext u; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hV1_sub h, h⟩⟩
    conv_lhs => rw [← hfilt]
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hV2a_sum : e.V2a.card = ∑ u ∈ D, (e.V2a.filter fun x => parentOf e.orig x = u).card :=
    Finset.card_eq_sum_card_fiberwise hV2a_maps
  have hV2b_sum : e.V2b.card = ∑ u ∈ D, (e.V2b.filter fun x => slink e.orig x = u).card :=
    Finset.card_eq_sum_card_fiberwise hV2b_maps
  rw [hV1_sum, hV2a_sum, hV2b_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u hu => ?_
  have hdeg : 2 ≤ outDeg e.orig u := fact_outdegree e.orig_hasUniqueEndMarker ((hD_iff u).mp hu).1
  have hcab := hcab_le u hu
  split_ifs <;> omega

end SingleEdit

/-! ## Lemma 8 (`lem:x_inedge`) and Definition 1 (`def:z_i`) -/

/-- **Lemma 8 (`lem:x_inedge`)**: If `e₁ = (y₁, a₁)` and `e₂ = (y₂, a₂)` are incoming edges of
`x` in `CDAWG(T')` with distinct source nodes `y₁ ≠ y₂`, then at least one of `y₁, y₂` has a
non-prefix occurrence in `x`. -/
theorem lem_x_inedge [DecidableEq α] {T' x : List α} {e₁ e₂ : List α × α}
    (hx : Maximal T' x) (he₁ : e₁ ∈ inEdges T' x) (he₂ : e₂ ∈ inEdges T' x)
    (hne : e₁.1 ≠ e₂.1) :
    (∃ j > 0, OccursAt x e₁.1 j) ∨ (∃ j > 0, OccursAt x e₂.1 j) := by
  have hxne : x ≠ [] := by
    intro h0
    have hlt := length_lt_edgeTarget (mem_rightExts.mp (mem_inEdges.mp he₁).2.1)
    rw [(mem_inEdges.mp he₁).2.2, h0] at hlt
    simp at hlt
  have hocc_of : ∀ e ∈ inEdges T' x, OccursAt x e.1 (edgeOffset T' x e) := by
    intro e he
    have hdrop := drop_edgeOffset_eq_rexp he
    have hpre_ua := rexp_prefix (mem_rightExts.mp (mem_inEdges.mp he).2.1)
    have hpre_u : e.1 <+: rexp T' (e.1 ++ [e.2]) := (List.prefix_append _ _).trans hpre_ua
    have hlen_sum := edgeOffset_add_length_rexp he
    have hle : edgeOffset T' x e + e.1.length ≤ x.length := by
      have := hpre_u.length_le; omega
    refine ⟨hle, ?_⟩
    rw [hdrop]
    rcases hpre_u with ⟨s, hs⟩
    rw [← hs, List.take_left]
  by_cases h1 : 0 < edgeOffset T' x e₁
  · exact Or.inl ⟨edgeOffset T' x e₁, h1, hocc_of e₁ he₁⟩
  · by_cases h2 : 0 < edgeOffset T' x e₂
    · exact Or.inr ⟨edgeOffset T' x e₂, h2, hocc_of e₂ he₂⟩
    · exfalso
      have ho1 : edgeOffset T' x e₁ = 0 := by omega
      have ho2 : edgeOffset T' x e₂ = 0 := by omega
      have hcov := (exists_unique_inEdge_covering hx hxne).2 0
        (List.length_pos_of_ne_nil (nodeVal_ne_nil hxne))
      obtain ⟨p, _, huniq⟩ := hcov
      have hp1 : (e₁, 0) = p := huniq (e₁, 0) ⟨he₁, edgeSpan_pos T' e₁, by omega⟩
      have hp2 : (e₂, 0) = p := huniq (e₂, 0) ⟨he₂, edgeSpan_pos T' e₂, by omega⟩
      have heeq : e₁ = e₂ := congrArg Prod.fst (hp1.trans hp2.symm)
      exact hne (congrArg Prod.fst heeq)

/-- Strict comparison predicate for choosing `z_i` in Definition 1 (`def:z_i`):
prefer larger ending position `edgeOffset T' v e + e.1.length` in `v`, breaking ties by smaller
length `e.1.length`. -/
@[expose] def edgeBeats [DecidableEq α] (T' v : List α) (e₁ e₂ : List α × α) : Prop :=
  edgeOffset T' v e₂ + e₂.1.length < edgeOffset T' v e₁ + e₁.1.length ∨
    (edgeOffset T' v e₂ + e₂.1.length = edgeOffset T' v e₁ + e₁.1.length ∧
      e₁.1.length < e₂.1.length)

theorem edge_eq_of_same_end_and_len [DecidableEq α] {T' v : List α} {e₁ e₂ : List α × α}
    (he₁ : e₁ ∈ inEdges T' v) (he₂ : e₂ ∈ inEdges T' v)
    (hend : edgeOffset T' v e₁ + e₁.1.length = edgeOffset T' v e₂ + e₂.1.length)
    (hlen : e₁.1.length = e₂.1.length) :
    e₁ = e₂ := by
  have hoff : edgeOffset T' v e₁ = edgeOffset T' v e₂ := by omega
  have hd1 := drop_edgeOffset_eq_rexp he₁
  have hd2 := drop_edgeOffset_eq_rexp he₂
  have hreq : rexp T' (e₁.1 ++ [e₁.2]) = rexp T' (e₂.1 ++ [e₂.2]) := by
    rw [← hd1, ← hd2, hoff]
  have hp1 := rexp_prefix (mem_rightExts.mp (mem_inEdges.mp he₁).2.1)
  have hp2 := rexp_prefix (mem_rightExts.mp (mem_inEdges.mp he₂).2.1)
  rw [hreq] at hp1
  have htake1 : (rexp T' (e₂.1 ++ [e₂.2])).take (e₁.1.length + 1) = e₁.1 ++ [e₁.2] := by
    rcases hp1 with ⟨s, hs⟩
    rw [← hs]
    simpa [List.length_append] using List.take_left (l₁ := e₁.1 ++ [e₁.2]) (l₂ := s)
  have htake2 : (rexp T' (e₂.1 ++ [e₂.2])).take (e₂.1.length + 1) = e₂.1 ++ [e₂.2] := by
    rcases hp2 with ⟨s, hs⟩
    rw [← hs]
    simpa [List.length_append] using List.take_left (l₁ := e₂.1 ++ [e₂.2]) (l₂ := s)
  rw [hlen] at htake1
  have happ : e₁.1 ++ [e₁.2] = e₂.1 ++ [e₂.2] := htake1.symm.trans htake2
  exact Prod.ext (List.append_inj_left happ hlen)
    (List.singleton_inj.mp (List.append_inj_right happ hlen))

theorem exists_bestInEdge [DecidableEq α] {T' v : List α} (hne : (inEdges T' v).Nonempty) :
    ∃ e ∈ inEdges T' v, ∀ e' ∈ inEdges T' v, e' ≠ e → edgeBeats T' v e e' := by
  let score : List α × α → ℕ := fun e =>
    (edgeOffset T' v e + e.1.length) * (v.length + 1) + (v.length - e.1.length)
  obtain ⟨e, he, hmax⟩ := Finset.exists_max_image (inEdges T' v) score hne
  refine ⟨e, he, fun e' he' hne' => ?_⟩
  have hle := hmax e' he'
  have hlt1 : e.1.length < v.length := by
    have := length_lt_edgeTarget (mem_rightExts.mp (mem_inEdges.mp he).2.1)
    rwa [(mem_inEdges.mp he).2.2] at this
  have hlt2 : e'.1.length < v.length := by
    have := length_lt_edgeTarget (mem_rightExts.mp (mem_inEdges.mp he').2.1)
    rwa [(mem_inEdges.mp he').2.2] at this
  dsimp only [score] at hle
  by_cases hlt_end : edgeOffset T' v e' + e'.1.length < edgeOffset T' v e + e.1.length
  · exact Or.inl hlt_end
  · have hge_end : edgeOffset T' v e + e.1.length ≤ edgeOffset T' v e' + e'.1.length := by omega
    by_cases hgt_end : edgeOffset T' v e + e.1.length < edgeOffset T' v e' + e'.1.length
    · exfalso
      have hmul : (edgeOffset T' v e + e.1.length + 1) * (v.length + 1) ≤
          (edgeOffset T' v e' + e'.1.length) * (v.length + 1) :=
        Nat.mul_le_mul_right _ hgt_end
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    · have hend : edgeOffset T' v e' + e'.1.length = edgeOffset T' v e + e.1.length := by omega
      rw [hend] at hle
      have hlen_le : e.1.length ≤ e'.1.length := by omega
      have hlen_ne : e.1.length ≠ e'.1.length := fun heql =>
        hne' (edge_eq_of_same_end_and_len he' he hend heql.symm)
      exact Or.inr ⟨hend, by omega⟩

/-- The unique incoming edge of `v` in `CDAWG(T')` selected by Definition 1 (`def:z_i`). -/
noncomputable def bestInEdge [DecidableEq α] (T' v : List α)
    (hne : (inEdges T' v).Nonempty) : List α × α :=
  Classical.choose (exists_bestInEdge hne)

theorem bestInEdge_mem [DecidableEq α] {T' v : List α} (hne : (inEdges T' v).Nonempty) :
    bestInEdge T' v hne ∈ inEdges T' v :=
  (Classical.choose_spec (exists_bestInEdge hne)).1

theorem bestInEdge_beats [DecidableEq α] {T' v : List α} (hne : (inEdges T' v).Nonempty)
    {e' : List α × α} (he' : e' ∈ inEdges T' v) (hne' : e' ≠ bestInEdge T' v hne) :
    edgeBeats T' v (bestInEdge T' v hne) e' :=
  (Classical.choose_spec (exists_bestInEdge hne)).2 e' he' hne'

theorem bestInEdge_eq_of_beats [DecidableEq α] {T' v : List α} (hne : (inEdges T' v).Nonempty)
    {e : List α × α} (he : e ∈ inEdges T' v)
    (hbeats : ∀ e' ∈ inEdges T' v, e' ≠ e → edgeBeats T' v e e') :
    bestInEdge T' v hne = e := by
  by_contra hne_e
  have h1 := bestInEdge_beats hne he (Ne.symm hne_e)
  have h2 := hbeats (bestInEdge T' v hne) (bestInEdge_mem hne) hne_e
  unfold edgeBeats at h1 h2
  omega

theorem length_bestInEdge_lt [DecidableEq α] {T' v : List α} (hne : (inEdges T' v).Nonempty) :
    (bestInEdge T' v hne).1.length < v.length := by
  have hmem := mem_inEdges.mp (bestInEdge_mem hne)
  have hlt := length_lt_edgeTarget (mem_rightExts.mp hmem.2.1)
  rwa [hmem.2.2] at hlt

/-- One step of the `z_i` descent (`def:z_i`). -/
noncomputable def zStep [DecidableEq α] (T' cur : List α) : Option (List α) :=
  if hne : (inEdges T' cur).Nonempty then some (bestInEdge T' cur hne).1 else none

/-- The sequence `z₀, z₁, …` of Definition 1 (`def:z_i`), returning `none` once stopped. -/
noncomputable def zSeq [DecidableEq α] (T' y x : List α) : ℕ → Option (List α)
  | 0 => zStep T' x
  | i + 1 =>
    match zSeq T' y x i with
    | none => none
    | some z => if z <:+ y ∨ inDeg T' z ≤ 1 then none else zStep T' z

/-- Terminal node `z_l` of the descent `z₀, z₁, …` starting from `cur` (`def:z_i`). -/
noncomputable def zLastAux [DecidableEq α] (T' y cur : List α) : List α :=
  if hne : (inEdges T' cur).Nonempty then
    let z := (bestInEdge T' cur hne).1
    if z <:+ y ∨ inDeg T' z ≤ 1 then z
    else zLastAux T' y z
  else cur
termination_by cur.length
decreasing_by
  exact length_bestInEdge_lt hne

/-- The terminal node `z_l(x)` of Definition 1 for `x ∈ V₂c`. -/
noncomputable def SingleEdit.zLast [DecidableEq α] (e : SingleEdit α) (x : List α) : List α :=
  zLastAux e.edited (parentOf e.orig x) x

theorem SingleEdit.zLast_eq_of_stop [DecidableEq α] {e : SingleEdit α} {x : List α}
    (hne : (inEdges e.edited x).Nonempty)
    (hstop : (bestInEdge e.edited x hne).1 <:+ parentOf e.orig x ∨
      inDeg e.edited (bestInEdge e.edited x hne).1 ≤ 1) :
    e.zLast x = (bestInEdge e.edited x hne).1 := by
  rw [SingleEdit.zLast, zLastAux]
  simp only [hne, ↓reduceDIte, hstop, ↓reduceIte]

/-! ## Inductive Invariant for `z_i` (Repaired Lemma 9, `lem:position_of_z`) -/

/-- One-step position invariant for `bestInEdge` inside `x ∈ V₂c`. -/
private theorem z_step_invariant [DecidableEq α] {e : SingleEdit α} {x cur : List α} {a_c b_c : ℕ}
    (hx : x ∈ e.V2c)
    (hcur_mr : cur ∈ maximalRepeatSet e.edited)
    (hcur_deg : 2 ≤ inDeg e.edited cur)
    (hcur_ab : a_c + cur.length = b_c)
    (hcur_occ : OccursAt x cur a_c)
    (hcur_a : a_c < x.length - (slink e.orig x).length)
    (hcur_b : (parentOf e.orig x).length ≤ b_c)
    (hcur_not_suf : ¬ cur <:+ parentOf e.orig x) :
    ∃ (hne : (inEdges e.edited cur).Nonempty),
      let bEdge := bestInEdge e.edited cur hne
      let z := bEdge.1
      let a_z := a_c + edgeOffset e.edited cur bEdge
      let b_z := a_z + z.length
      z ∈ maximalRepeatSet e.edited ∧
      z.length < cur.length ∧
      b_z ≤ x.length ∧
      OccursAt x z a_z ∧
      a_z < x.length - (slink e.orig x).length ∧
      (parentOf e.orig x).length ≤ b_z ∧
      z ≠ parentOf e.orig x ∧
      z ∉ maximalRepeatSet e.orig := by
  have hne : (inEdges e.edited cur).Nonempty :=
    Finset.card_pos.mp (by rw [inDeg_eq_card] at hcur_deg; omega)
  refine ⟨hne, ?_⟩
  set y := parentOf e.orig x
  set q := slink e.orig x
  rw [SingleEdit.V2c, Finset.mem_filter, SingleEdit.V2, Finset.mem_filter] at hx
  have hx_mr_orig : x ∈ maximalRepeatSet e.orig :=
    inDegOneSet_subset_maximalRepeatSet e.orig_hasUniqueEndMarker hx.1.1
  have hx_max_orig : Maximal e.orig x := (mem_maximalRepeatSet.mp hx_mr_orig).1
  have hx_1 : inDeg e.orig x = 1 := (Finset.mem_filter.mp hx.1.1).2
  have hxne : x ≠ [] := ne_nil_of_mem_inDegOneSet hx.1.1
  have hy_mr_ed : y ∈ maximalRepeatSet e.edited := hx.2.1
  have hq_mr_ed : q ∈ maximalRepeatSet e.edited := hx.2.2
  have hq_len : q.length = slinkLen e.orig x := slink_length hxne
  obtain ⟨cy, hy_in, _, _, hy_pre, hspan_y⟩ := unique_inEdge_spec hx_max_orig hx_1
  change (y, cy) ∈ inEdges e.orig x at hy_in
  change y <+: x at hy_pre
  change edgeSpan e.orig (y, cy) = x.length - slinkLen e.orig x at hspan_y
  have hcur_ne : cur ≠ [] := by
    intro h0; rw [h0, inDeg_nil_eq_zero] at hcur_deg; omega
  have hcur_max : Maximal e.edited cur := (mem_maximalRepeatSet.mp hcur_mr).1
  have hall : ∀ ed ∈ inEdges e.edited cur,
      let off := edgeOffset e.edited cur ed
      a_c + off + ed.1.length ≤ x.length ∧
      OccursAt x ed.1 (a_c + off) ∧
      a_c + off < x.length - q.length ∧
      y.length ≤ a_c + off + ed.1.length := by
    intro ed hed
    set off := edgeOffset e.edited cur ed
    have hed_m := mem_inEdges.mp hed
    have hdrop := drop_edgeOffset_eq_rexp hed
    have hpre_uc := rexp_prefix (mem_rightExts.mp hed_m.2.1)
    have hpre_u : ed.1 <+: rexp e.edited (ed.1 ++ [ed.2]) := (List.prefix_append _ _).trans hpre_uc
    have hlen_sum : off + (rexp e.edited (ed.1 ++ [ed.2])).length = cur.length :=
      edgeOffset_add_length_rexp hed
    have hcur_le_x : a_c + cur.length ≤ x.length := hcur_occ.1
    have hocc_cur : OccursAt cur ed.1 off := by
      refine ⟨by have := hpre_u.length_le; omega, ?_⟩
      rw [hdrop]
      rcases hpre_u with ⟨s, hs⟩
      rw [← hs, List.take_left]
    have hocc_x : OccursAt x ed.1 (a_c + off) := by
      refine ⟨by have := hocc_cur.1; omega, ?_⟩
      have h1 : (x.drop (a_c + off)).take ed.1.length =
          (((x.drop a_c).take cur.length).drop off).take ed.1.length := by
        rw [List.drop_take, List.take_take, List.drop_drop,
          Nat.min_eq_left (by have := hocc_cur.1; omega)]
      rw [h1, hcur_occ.2, hocc_cur.2]
    have ha_lt : a_c + off < x.length - q.length := by
      have hcov_b := ((exists_unique_inEdge_covering hcur_max hcur_ne).1 ed hed).1
      rw [nodeVal_length hcur_ne] at hcov_b
      have hoff_lt_sl : off < cur.length - slinkLen e.edited cur := by
        have := edgeSpan_pos e.edited ed; omega
      have hxq_le_bc : x.length - q.length ≤ b_c := by
        by_cases hy0 : y = []
        · rw [hy0, edgeSpan_nil] at hspan_y
          have hpos : 1 ≤ cur.length := List.length_pos_of_ne_nil hcur_ne
          omega
        · rw [edgeSpan_of_ne_nil e.orig hy0] at hspan_y
          omega
      set s := cur.drop (x.length - q.length - a_c)
      have hs_suf : s <:+ cur := List.drop_suffix _ cur
      have hs_rm : RightMax e.edited s := rightMax_suffix hs_suf hcur_max.2
      have hs_pre_q : s <+: q := by
        have hq_eq : q = x.drop (x.length - q.length) := by rw [hq_len]; rfl
        have hs_eq : s = (x.drop (x.length - q.length)).take (b_c - (x.length - q.length)) := by
          calc
            s = ((x.drop a_c).take cur.length).drop (x.length - q.length - a_c) := by
                  rw [hcur_occ.2]
            _ = ((x.drop a_c).drop (x.length - q.length - a_c)).take
                  (cur.length - (x.length - q.length - a_c)) := List.drop_take
            _ = (x.drop (x.length - q.length)).take (b_c - (x.length - q.length)) := by
                  rw [List.drop_drop,
                    show a_c + (x.length - q.length - a_c) = x.length - q.length by omega,
                    show cur.length - (x.length - q.length - a_c) =
                      b_c - (x.length - q.length) by omega]
        rw [hs_eq, ← hq_eq]
        exact List.take_prefix _ q
      have hs_lm : LeftMax e.edited s :=
        leftMax_prefix hs_pre_q (mem_maximalRepeatSet.mp hq_mr_ed).1.1
      have hs_ne : s ≠ cur := by
        intro hEq
        have := congrArg List.length hEq
        simp only [s, List.length_drop] at this
        omega
      have hs_le : s.length ≤ slinkLen e.edited cur :=
        le_slinkLen_of_proper_suffix (mem_maximalSet.mpr ⟨hs_lm, hs_rm⟩) hs_suf hs_ne
      have hs_len : s.length = b_c - (x.length - q.length) := by
        simp only [s, List.length_drop]; omega
      have hcur_sl_lt : slinkLen e.edited cur < cur.length :=
        slinkLen_lt_length (T := e.edited) hcur_ne
      omega
    have hb_ge : y.length ≤ a_c + off + ed.1.length := by
      by_contra hlt_y
      have hlt_y' : a_c + off + ed.1.length < y.length := by omega
      have huc_pre_yd : (ed.1 ++ [ed.2]) <+: y.drop (a_c + off) := by
        have huc_pre_cur : (ed.1 ++ [ed.2]) <+: cur.drop off := hdrop ▸ hpre_uc
        have huc_pre_x : (ed.1 ++ [ed.2]) <+: x.drop (a_c + off) := by
          have hlen_uc : (ed.1 ++ [ed.2]).length ≤ cur.length - off := by
            have := huc_pre_cur.length_le; rw [List.length_drop] at this; exact this
          have htake : (x.drop (a_c + off)).take (ed.1 ++ [ed.2]).length = ed.1 ++ [ed.2] := by
            calc
              (x.drop (a_c + off)).take (ed.1 ++ [ed.2]).length
                = (((x.drop a_c).take cur.length).drop off).take (ed.1 ++ [ed.2]).length := by
                    rw [List.drop_take, List.take_take, List.drop_drop,
                      Nat.min_eq_left (by omega)]
              _ = (cur.drop off).take (ed.1 ++ [ed.2]).length := by rw [hcur_occ.2]
              _ = ed.1 ++ [ed.2] := by rcases huc_pre_cur with ⟨s, hs⟩; rw [← hs, List.take_left]
          refine ⟨(x.drop (a_c + off)).drop (ed.1 ++ [ed.2]).length, ?_⟩
          conv_lhs => arg 1; rw [← htake]
          exact List.take_append_drop _ _
        rcases hy_pre with ⟨s, hs⟩
        have hlen_uc : (ed.1 ++ [ed.2]).length ≤ (y.drop (a_c + off)).length := by
          simp only [List.length_append, List.length_singleton, List.length_drop]; omega
        have hx_drop : x.drop (a_c + off) = y.drop (a_c + off) ++ s := by
          rw [← hs, List.drop_append_of_le_length (by omega)]
        rw [hx_drop] at huc_pre_x
        rcases huc_pre_x with ⟨t, ht⟩
        have htake : (y.drop (a_c + off)).take (ed.1 ++ [ed.2]).length = ed.1 ++ [ed.2] := by
          calc
            (y.drop (a_c + off)).take (ed.1 ++ [ed.2]).length
              = (y.drop (a_c + off) ++ s).take (ed.1 ++ [ed.2]).length := by
                  rw [List.take_append_of_le_length hlen_uc]
            _ = ed.1 ++ [ed.2] := by rw [← ht, List.take_left]
        refine ⟨(y.drop (a_c + off)).drop (ed.1 ++ [ed.2]).length, ?_⟩
        conv_lhs => arg 1; rw [← htake]
        exact List.take_append_drop _ _
      have hyd_rm : RightMax e.edited (y.drop (a_c + off)) :=
        rightMax_suffix (List.drop_suffix _ y) (mem_maximalRepeatSet.mp hy_mr_ed).1.2
      have hr_pre_yd := rexp_prefix_of_prefix_rightMax huc_pre_yd hyd_rm
      have hr_len_le : (rexp e.edited (ed.1 ++ [ed.2])).length ≤ y.length - (a_c + off) := by
        have := hr_pre_yd.length_le; rwa [List.length_drop] at this
      have hbc_eq : b_c = y.length := by omega
      apply hcur_not_suf
      rcases hy_pre with ⟨s, hs⟩
      refine ⟨y.take a_c, ?_⟩
      have hcur_eq : cur = y.drop a_c := by
        have hx_drop : x.drop a_c = y.drop a_c ++ s := by
          rw [← hs, List.drop_append_of_le_length (by omega)]
        rw [← hcur_occ.2, hx_drop,
          List.take_append_of_le_length (by simp only [List.length_drop]; omega),
          List.take_of_length_le (by simp only [List.length_drop]; omega)]
      rw [hcur_eq, List.take_append_drop]
    exact ⟨hocc_x.1, hocc_x, ha_lt, hb_ge⟩
  set bEdge := bestInEdge e.edited cur hne
  have hb_mem := bestInEdge_mem hne
  have hb_all := hall bEdge hb_mem
  have hz_mr : bEdge.1 ∈ maximalRepeatSet e.edited := (mem_inEdges.mp hb_mem).1
  have hz_lt_cur : bEdge.1.length < cur.length := length_bestInEdge_lt hne
  have hz_ne_y : bEdge.1 ≠ y := by
    intro hzy
    have hy_max_orig : Maximal e.orig y := (mem_maximalRepeatSet.mp (mem_inEdges.mp hy_in).1).1
    have hy_lt_x : y.length < x.length := by
      have := length_lt_edgeTarget (mem_rightExts.mp (mem_inEdges.mp hy_in).2.1)
      rwa [(mem_inEdges.mp hy_in).2.2] at this
    have hy_a_zero : a_c + edgeOffset e.edited cur bEdge = 0 := by
      by_contra hpos
      have hy_occ : OccursAt x y (a_c + edgeOffset e.edited cur bEdge) := hzy ▸ hb_all.2.1
      have hy_pre_drop : y <+: x.drop (a_c + edgeOffset e.edited cur bEdge) :=
        prefix_drop_of_occursAt hy_occ
      have hy_pos : 0 < y.length := by
        by_contra hy0
        have hy_nil : y = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [hy_nil, edgeSpan_nil] at hspan_y
        have := hb_all.2.2.1
        omega
      have hreq : y = x.drop (a_c + edgeOffset e.edited cur bEdge) :=
        rightMax_prefix_drop_eq_of_unique_inEdge hx_max_orig hx_1 (hq_len ▸ hb_all.2.2.1)
          hy_max_orig.2 hy_pre_drop (by change y.length - _ < y.length; omega)
      have ha_lt_x : a_c + edgeOffset e.edited cur bEdge < x.length := by
        have := hy_occ.1; omega
      have hlexp : lexp e.orig (x.drop (a_c + edgeOffset e.edited cur bEdge)) = x :=
        (lexp_drop_eq_self_iff hx_max_orig ha_lt_x).mpr (hq_len ▸ hb_all.2.2.1)
      have hyx : y = x := by rw [← lexp_eq_self hy_max_orig.1, hreq, hlexp]
      rw [hyx] at hy_lt_x; omega
    have hgt1 : 1 < (inEdges e.edited cur).card := by rw [inDeg_eq_card] at hcur_deg; omega
    obtain ⟨ed', hed', hne'⟩ := Finset.exists_mem_ne hgt1 bEdge
    have hbeats := bestInEdge_beats hne hed' hne'
    have hed'_all := hall ed' hed'
    have ha_c_zero : a_c = 0 := by omega
    have hoff_b_zero : edgeOffset e.edited cur bEdge = 0 := by omega
    unfold edgeBeats at hbeats
    rw [hzy, hoff_b_zero] at hbeats
    have hed'_ge : y.length ≤ edgeOffset e.edited cur ed' + ed'.1.length := by
      simpa [ha_c_zero] using hed'_all.2.2.2
    omega
  have hz_lt_x : bEdge.1.length < x.length := by
    have := hcur_occ.1; omega
  have hz_not_mr : bEdge.1 ∉ maximalRepeatSet e.orig :=
    not_mem_maximalRepeatSet_of_occursAt_unique_inEdge hx_max_orig hx_1 rfl hb_all.2.1
      (hq_len ▸ hb_all.2.2.1) hb_all.2.2.2 hz_ne_y hz_lt_x
  exact ⟨hz_mr, hz_lt_cur, hb_all.1, hb_all.2.1, hb_all.2.2.1, hb_all.2.2.2, hz_ne_y, hz_not_mr⟩

namespace SingleEdit

/-- **Repaired Lemma 9 (`lem:position_of_z`)**: for every `x ∈ V₂c` and every defined step
`zSeq e.edited (parentOf e.orig x) x i = some z`, `z` occurs in `x` at `[a, b)` with
`a < |x| - |q|` and `|y| ≤ b`, `z ≠ y`, and `z ∉ MR(T)`. -/
theorem lem_position_of_z [DecidableEq α] {e : SingleEdit α} {x : List α}
    (hx : x ∈ e.V2c) :
    ∀ (i : ℕ) {z : List α}, zSeq e.edited (parentOf e.orig x) x i = some z →
      z ∈ maximalRepeatSet e.edited ∧
      ∃ a b, a + z.length = b ∧ b ≤ x.length ∧ OccursAt x z a ∧
        a < x.length - (slink e.orig x).length ∧
        (parentOf e.orig x).length ≤ b ∧
        z ≠ parentOf e.orig x ∧
        z ∉ maximalRepeatSet e.orig := by
  have hx_f := Finset.mem_filter.mp hx
  have hx_v2 := Finset.mem_filter.mp hx_f.1
  have hx_mr_orig : x ∈ maximalRepeatSet e.orig :=
    inDegOneSet_subset_maximalRepeatSet e.orig_hasUniqueEndMarker hx_v2.1
  have hx_1 : inDeg e.orig x = 1 := (Finset.mem_filter.mp hx_v2.1).2
  have hxne : x ≠ [] := ne_nil_of_mem_inDegOneSet hx_v2.1
  obtain ⟨_, hy_in, _, _, _, _⟩ := unique_inEdge_spec (mem_maximalRepeatSet.mp hx_mr_orig).1 hx_1
  have hy_lt_x : (parentOf e.orig x).length < x.length := by
    have := length_lt_edgeTarget (mem_rightExts.mp (mem_inEdges.mp hy_in).2.1)
    rwa [(mem_inEdges.mp hy_in).2.2] at this
  have hx_not_suf : ¬ x <:+ parentOf e.orig x := fun h => by
    have := h.length_le; omega
  have hxq_pos : 0 < x.length - (slink e.orig x).length := by
    rw [slink_length hxne]; have := slinkLen_lt_length (T := e.orig) hxne; omega
  intro i
  induction i with
  | zero =>
    intro z hz
    have hstep := z_step_invariant hx hx_v2.2.1 hx_v2.2.2 (a_c := 0) (b_c := x.length)
      (by omega) ⟨by omega, by simp⟩ hxq_pos (by omega) hx_not_suf
    obtain ⟨hne, hmr, _, hb, hocc, ha, hby, hne_y, hnot⟩ := hstep
    simp only [zSeq, zStep, hne, ↓reduceDIte, Option.some.injEq] at hz
    subst hz
    exact ⟨hmr, _, _, rfl, hb, hocc, ha, hby, hne_y, hnot⟩
  | succ i ih =>
    intro z hz
    simp only [zSeq] at hz
    cases hprev : zSeq e.edited (parentOf e.orig x) x i with
    | none => rw [hprev] at hz; simp at hz
    | some prev =>
      rw [hprev] at hz
      by_cases hstop : prev <:+ parentOf e.orig x ∨ inDeg e.edited prev ≤ 1
      · simp [hstop] at hz
      · simp only [hstop, ↓reduceIte] at hz
        push Not at hstop
        obtain ⟨hpmr, a_p, b_p, hab_p, hb_p, hocc_p, ha_p, hby_p, _, _⟩ := ih hprev
        have hstep := z_step_invariant hx hpmr (by omega) hab_p hocc_p ha_p hby_p hstop.1
        obtain ⟨hne, hmr, _, hb, hocc, ha, hby, hne_y, hnot⟩ := hstep
        simp only [zStep, hne, ↓reduceDIte, Option.some.injEq] at hz
        subst hz
        exact ⟨hmr, _, _, rfl, hb, hocc, ha, hby, hne_y, hnot⟩

/-- Complete specification of `e.zLast x` for `x ∈ e.V2c`. -/
theorem zLast_spec [DecidableEq α] {e : SingleEdit α} {x : List α} (hx : x ∈ e.V2c) :
    let z := e.zLast x
    z ∈ maximalRepeatSet e.edited ∧
    z ≠ [] ∧
    z ≠ parentOf e.orig x ∧
    z ∉ maximalRepeatSet e.orig ∧
    (z <:+ parentOf e.orig x ∨ inDeg e.edited z = 1) ∧
    ∃ a b, a + z.length = b ∧ b ≤ x.length ∧ OccursAt x z a ∧
      a < x.length - (slink e.orig x).length ∧
      (parentOf e.orig x).length ≤ b := by
  have hrec : ∀ (n : ℕ) (cur : List α) (a_c b_c : ℕ), cur.length ≤ n →
      cur ∈ maximalRepeatSet e.edited →
      2 ≤ inDeg e.edited cur →
      a_c + cur.length = b_c →
      OccursAt x cur a_c →
      a_c < x.length - (slink e.orig x).length →
      (parentOf e.orig x).length ≤ b_c →
      ¬ cur <:+ parentOf e.orig x →
      let z := zLastAux e.edited (parentOf e.orig x) cur
      z ∈ maximalRepeatSet e.edited ∧
      z ≠ [] ∧
      z ≠ parentOf e.orig x ∧
      z ∉ maximalRepeatSet e.orig ∧
      (z <:+ parentOf e.orig x ∨ inDeg e.edited z = 1) ∧
      ∃ a b, a + z.length = b ∧ b ≤ x.length ∧ OccursAt x z a ∧
        a < x.length - (slink e.orig x).length ∧
        (parentOf e.orig x).length ≤ b := by
    intro n
    induction n with
    | zero =>
      intro cur _ _ hlen _ hdeg _ _ _ _ _
      have h0 : cur = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [h0, inDeg_nil_eq_zero] at hdeg; omega
    | succ n ih =>
      intro cur a_c b_c hlen hmr hdeg hab hocc ha hby hnsuf
      have hstep := z_step_invariant hx hmr hdeg hab hocc ha hby hnsuf
      obtain ⟨hne, hz_mr, hz_lt, hz_ble, hz_occ, hz_a, hz_by, hz_ney, hz_not⟩ := hstep
      rw [zLastAux]
      simp only [hne, ↓reduceDIte]
      set z := (bestInEdge e.edited cur hne).1
      have hz_ne_nil : z ≠ [] := fun h0 =>
        hz_not (h0 ▸ mem_maximalRepeatSet.mpr
          ⟨maximal_nil _, e.orig_hasUniqueEndMarker.ne_nil.symm⟩)
      by_cases hstop : z <:+ parentOf e.orig x ∨ inDeg e.edited z ≤ 1
      · simp only [hstop, ↓reduceIte]
        have hstop' : z <:+ parentOf e.orig x ∨ inDeg e.edited z = 1 := by
          rcases hstop with hs | hle1
          · exact Or.inl hs
          · right
            have hpos := inDeg_pos_of_maximal_ne_nil (mem_maximalRepeatSet.mp hz_mr).1 hz_ne_nil
            omega
        exact ⟨hz_mr, hz_ne_nil, hz_ney, hz_not, hstop', _, _, rfl, hz_ble, hz_occ, hz_a, hz_by⟩
      · simp only [hstop, ↓reduceIte]
        push Not at hstop
        exact ih z _ _ (by omega) hz_mr (by omega) rfl hz_occ hz_a hz_by hstop.1
  have hx_f := Finset.mem_filter.mp hx
  have hx_v2 := Finset.mem_filter.mp hx_f.1
  have hx_mr_orig : x ∈ maximalRepeatSet e.orig :=
    inDegOneSet_subset_maximalRepeatSet e.orig_hasUniqueEndMarker hx_v2.1
  have hx_1 : inDeg e.orig x = 1 := (Finset.mem_filter.mp hx_v2.1).2
  have hxne : x ≠ [] := ne_nil_of_mem_inDegOneSet hx_v2.1
  obtain ⟨_, hy_in, _, _, _, _⟩ := unique_inEdge_spec (mem_maximalRepeatSet.mp hx_mr_orig).1 hx_1
  have hy_lt_x : (parentOf e.orig x).length < x.length := by
    have := length_lt_edgeTarget (mem_rightExts.mp (mem_inEdges.mp hy_in).2.1)
    rwa [(mem_inEdges.mp hy_in).2.2] at this
  have hxq_pos : 0 < x.length - (slink e.orig x).length := by
    rw [slink_length hxne]; have := slinkLen_lt_length (T := e.orig) hxne; omega
  exact hrec x.length x 0 x.length (le_refl _) hx_v2.2.1 hx_v2.2.2 (by omega)
    ⟨by omega, by simp⟩ hxq_pos (by omega) (fun h => by have := h.length_le; omega)

end SingleEdit

end

end Papers.arxiv_2503_02415
