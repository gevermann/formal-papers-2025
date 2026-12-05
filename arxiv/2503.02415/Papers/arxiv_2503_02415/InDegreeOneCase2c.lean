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

public import Papers.arxiv_2503_02415.InDegreeOne
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases

/-!
# Case 2(c) Analysis (`V₂c(I)`, `V₂c(II)`), Lemmas 10–15, and Section 3.1 Counterexamples

This module completes Section 3.1 of Fujimaru and Inenaga (*On the sensitivity of CDAWG-grammars*,
`arXiv:2503.02415`): Cases 2(c)(I) and 2(c)(II), Lemmas 10–15 (`lem:zl_injective`, repaired
`lem:P_q`, `lem:injective_y`, `lem:size_VY`, `lem:size_N2`, and `lem:arb_vone`), together with
public witnesses for the two Case-1 source discrepancies in Section 3.1.

## Main definitions
* `SingleEdit.V2c_I`, `V2c_II`, `Vy`, `Xy`, `Sy`: Case 2(c)(I)/(II) subsets and parent-degree sums.
* `SingleEdit.zlOfY`, `Vz`, `Vz2`, `Vz1`, `Vz0`: `z_l` nodes indexed by parents `y ∈ Vy` and
  classified by out-degree growth relative to `U*(z_l)`.

## Main results
* `SingleEdit.lem_zl_injective` (Lemma 10): `x ↦ z_l(x)` is injective on `V₂c(I)`.
* `SingleEdit.lem_P_q_repaired` (repaired Lemma 11): `U*(z_l) <:+ P_q ∨ U*(z_l) = y`.
* `SingleEdit.lem_injective_y` (Lemma 12): distinct parents `y₁ ≠ y₂` give distinct `z_l` and `U*`.
* `SingleEdit.lem_size_VY` (Lemma 13) and `SingleEdit.lem_size_N2` (Lemma 14):
  `|N₂| + |Vz₁| + 2|Vz₂| ≤ |M(T)|`.
* `SingleEdit.lem_arb_vone` (Lemma 15): `v₁(T) - v₁(T') ≤ |V₁| + |V₂a| + |V₂b| + X_y` and
  deleted-edge cancellation.
* `literal_lem_position_of_z_counterexample` and `literal_lem_P_q_counterexample`: public witnesses
  for the literal statements of Lemma 9 (`lem:position_of_z`) and Lemma 11 (`lem:P_q`).
-/

namespace Papers.arxiv_2503_02415

public section

universe u
variable {α : Type u}

namespace SingleEdit

/-! ## Case 2(c)(I) and Case 2(c)(II): Definitions and Lemmas 10–13 -/

/-- Case 2(c)(I): `x ∈ V₂c` where `z_l(x)` is NOT a suffix of `y` (hence has in-degree `1`). -/
@[expose] noncomputable def V2c_I [DecidableEq α] (e : SingleEdit α) : Finset (List α) :=
  e.V2c.filter fun x => ¬ e.zLast x <:+ parentOf e.orig x

/-- Case 2(c)(II): `x ∈ V₂c` where `z_l(x)` IS a suffix of `y`. -/
@[expose] noncomputable def V2c_II [DecidableEq α] (e : SingleEdit α) : Finset (List α) :=
  e.V2c.filter fun x => e.zLast x <:+ parentOf e.orig x

/-- `Valy(T)`: parents `y` of nodes `x ∈ V₂c(II)`. -/
@[expose] noncomputable def Vy [DecidableEq α] (e : SingleEdit α) : Finset (List α) :=
  e.V2c_II.image (parentOf e.orig)

/-- `Xy`: total number of incoming edges of `x ∈ V₂c(II)` (equals `|V₂c(II)|`). -/
@[expose] noncomputable def Xy [DecidableEq α] (e : SingleEdit α) : ℕ :=
  e.V2c_II.card

/-- `Sy`: sum of out-degrees in `CDAWG(T)` of all `y ∈ Vy`. -/
@[expose] noncomputable def Sy [DecidableEq α] (e : SingleEdit α) : ℕ :=
  ∑ y ∈ e.Vy, outDeg e.orig y

theorem Sy_eq_sum [DecidableEq α] (e : SingleEdit α) :
    e.Sy = ∑ y ∈ e.Vy, outDeg e.orig y := rfl

theorem card_V2c_eq_sum [DecidableEq α] (e : SingleEdit α) :
    e.V2c.card = e.V2c_I.card + e.V2c_II.card := by
  rw [V2c_I, V2c_II, add_comm]
  exact (Finset.card_filter_add_card_filter_not _).symm

/-- For every `x ∈ V₂c(I)`, `z_l(x)` is a new in-degree-1 node of `CDAWG(T')` and
`lexp e.orig (rexp e.orig (z_l(x))) = x`. -/
theorem lexp_rexp_zLast_eq_of_mem_V2c_I [DecidableEq α] {e : SingleEdit α} {x : List α}
    (hx : x ∈ e.V2c_I) :
    e.zLast x ∈ inDegOneSet e.edited \ maximalRepeatSet e.orig ∧
      lexp e.orig (rexp e.orig (e.zLast x)) = x := by
  rw [V2c_I, Finset.mem_filter] at hx
  obtain ⟨hz_mr, _, _, hz_not, hstop, a, b, hab, hble, hocc, ha, hby⟩ := e.zLast_spec hx.1
  have h1_ed : inDeg e.edited (e.zLast x) = 1 := by
    rcases hstop with hs | h1
    · exact absurd hs hx.2
    · exact h1
  have hz_mem_sdiff : e.zLast x ∈ inDegOneSet e.edited \ maximalRepeatSet e.orig :=
    Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨mem_maximalSet.mpr (mem_maximalRepeatSet.mp hz_mr).1, h1_ed⟩, hz_not⟩
  have hx_f := Finset.mem_filter.mp hx.1
  have hx_v2 := Finset.mem_filter.mp hx_f.1
  have hx_mr_orig : x ∈ maximalRepeatSet e.orig :=
    inDegOneSet_subset_maximalRepeatSet e.orig_hasUniqueEndMarker hx_v2.1
  have hx_max_orig : Maximal e.orig x := (mem_maximalRepeatSet.mp hx_mr_orig).1
  have hx_1 : inDeg e.orig x = 1 := (Finset.mem_filter.mp hx_v2.1).2
  have hxne : x ≠ [] := ne_nil_of_mem_inDegOneSet hx_v2.1
  obtain ⟨_, _, _, _, hy_pre, hspan_y⟩ := unique_inEdge_spec hx_max_orig hx_1
  set y := parentOf e.orig x
  have hb_gt : y.length < b := by
    by_contra hle
    have hbe : b = y.length := by omega
    apply hx.2
    rcases hy_pre with ⟨s, hs⟩
    refine ⟨y.take a, ?_⟩
    have hzeq : e.zLast x = y.drop a := by
      have hx_drop : x.drop a = y.drop a ++ s := by
        rw [← hs, List.drop_append_of_le_length (by omega)]
      rw [← hocc.2, hx_drop,
        List.take_append_of_le_length (by simp only [List.length_drop]; omega),
        List.take_of_length_le (by simp only [List.length_drop]; omega)]
    rw [hzeq, List.take_append_drop]
  have hz_pre_drop : e.zLast x <+: x.drop a := prefix_drop_of_occursAt hocc
  have hdrop_rm : RightMax e.orig (x.drop a) :=
    rightMax_suffix (List.drop_suffix a x) hx_max_orig.2
  have hr_pre : rexp e.orig (e.zLast x) <+: x.drop a :=
    rexp_prefix_of_prefix_rightMax hz_pre_drop hdrop_rm
  have hr_len_ge : (e.zLast x).length ≤ (rexp e.orig (e.zLast x)).length :=
    (rexp_prefix (hz_pre_drop.isInfix.trans hdrop_rm.1)).length_le
  have ha_le_y : a ≤ y.length := by
    change edgeSpan e.orig (y, _) = x.length - slinkLen e.orig x at hspan_y
    rw [slink_length hxne] at ha
    by_cases hy0 : y = []
    · rw [hy0, edgeSpan_nil] at hspan_y; simp [hy0]; omega
    · rw [edgeSpan_of_ne_nil e.orig hy0] at hspan_y; omega
  have hreq : rexp e.orig (e.zLast x) = x.drop a :=
    rightMax_prefix_drop_eq_of_unique_inEdge hx_max_orig hx_1 (slink_length hxne ▸ ha)
      (rexp_rightMax (hz_pre_drop.isInfix.trans hdrop_rm.1)) hr_pre
      (by change y.length - a < (rexp e.orig (e.zLast x)).length; omega)
  have ha_lt_x : a < x.length := by
    have := slinkLen_lt_length (T := e.orig) hxne
    rw [slink_length hxne] at ha
    omega
  have hlexp : lexp e.orig (x.drop a) = x :=
    (lexp_drop_eq_self_iff hx_max_orig ha_lt_x).mpr (slink_length hxne ▸ ha)
  exact ⟨hz_mem_sdiff, by rw [hreq, hlexp]⟩

/-- **Lemma 10 (`lem:\zl_injective`)**: `x ↦ z_l(x)` is injective on `V₂c(I)`. -/
theorem lem_zl_injective [DecidableEq α] (e : SingleEdit α) :
    Set.InjOn e.zLast (e.V2c_I : Set (List α)) := by
  intro x₁ hx₁ x₂ hx₂ heq
  have h1 := (e.lexp_rexp_zLast_eq_of_mem_V2c_I hx₁).2
  have h2 := (e.lexp_rexp_zLast_eq_of_mem_V2c_I hx₂).2
  rw [← h1, ← h2, heq]

/-- For every `x ∈ V₂c(II)` with parent `y := parentOf e.orig x`:
`z_l(x) ∈ N₁`, `lexp e.orig (z_l(x)) = y`, and `slinkLen e.orig y < |z_l(x)|`. -/
theorem zLast_V2c_II_props [DecidableEq α] {e : SingleEdit α} {x : List α} (hx : x ∈ e.V2c_II) :
    let y := parentOf e.orig x
    let z := e.zLast x
    y ∈ maximalRepeatSet e.orig ∧
    y ≠ [] ∧
    z ∈ e.N1 ∧
    z <:+ y ∧
    slinkLen e.orig y < z.length ∧
    lexp e.orig z = y := by
  rw [V2c_II, Finset.mem_filter] at hx
  obtain ⟨hz_mr, hz_ne, hz_ney, hz_not, _, a, b, hab, _, _, ha, hby⟩ := e.zLast_spec hx.1
  set y := parentOf e.orig x
  set z := e.zLast x
  have hz_suf_y : z <:+ y := hx.2
  have hx_f := Finset.mem_filter.mp hx.1
  have hx_v2 := Finset.mem_filter.mp hx_f.1
  have hx_mr_orig : x ∈ maximalRepeatSet e.orig :=
    inDegOneSet_subset_maximalRepeatSet e.orig_hasUniqueEndMarker hx_v2.1
  have hx_max_orig : Maximal e.orig x := (mem_maximalRepeatSet.mp hx_mr_orig).1
  have hx_1 : inDeg e.orig x = 1 := (Finset.mem_filter.mp hx_v2.1).2
  have hxne : x ≠ [] := ne_nil_of_mem_inDegOneSet hx_v2.1
  obtain ⟨_, hy_in, _, _, _, hspan_y⟩ := unique_inEdge_spec hx_max_orig hx_1
  have hy_mr : y ∈ maximalRepeatSet e.orig := (mem_inEdges.mp hy_in).1
  have hy_max : Maximal e.orig y := (mem_maximalRepeatSet.mp hy_mr).1
  have hy_ne : y ≠ [] := fun h0 => hz_ne (List.eq_nil_of_length_eq_zero
    (Nat.eq_zero_of_le_zero (by simpa [h0] using hz_suf_y.length_le)))
  change edgeSpan e.orig (y, _) = x.length - slinkLen e.orig x at hspan_y
  rw [edgeSpan_of_ne_nil e.orig hy_ne] at hspan_y
  have hsl_lt : slinkLen e.orig y < y.length := slinkLen_lt_length (T := e.orig) hy_ne
  have hz_gt_sl : slinkLen e.orig y < z.length := by
    change y.length ≤ b at hby
    rw [slink_length hxne] at ha; omega
  have hz_rm : RightMax e.orig z := rightMax_suffix hz_suf_y hy_max.2
  have hz_ne_orig : z ≠ e.orig := by
    intro hT
    have hle1 := hz_suf_y.length_le
    have hlt2 := length_lt_edgeTarget (mem_rightExts.mp (mem_inEdges.mp hy_in).2.1)
    rw [(mem_inEdges.mp hy_in).2.2] at hlt2
    dsimp only at hlt2
    change y.length < x.length at hlt2
    have hle3 := hx_max_orig.1.1.length_le
    rw [hT] at hle1
    omega
  have hz_not_mset : z ∉ maximalSet e.orig := fun hM =>
    hz_not (mem_maximalRepeatSet.mpr ⟨mem_maximalSet.mp hM, hz_ne_orig⟩)
  have hz_N1 : z ∈ e.N1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hz_mr, hz_not_mset⟩, hz_rm⟩
  have hlexp_eq : lexp e.orig z = y :=
    eq_of_suffix_maximal_gt_slinkLen (lexp_maximal hz_rm)
      (lexp_suffix_of_suffix_leftMax hz_suf_y hy_max.1)
      (by have := (lexp_suffix hz_rm.1).length_le; omega)
  exact ⟨hy_mr, hy_ne, hz_N1, hz_suf_y, hz_gt_sl, hlexp_eq⟩

/-- **Repaired Lemma 11 (`lem:P_q`)**: for every `x ∈ V₂c(II)` with parent `y := parentOf e.orig x`
and overlap `P_q := slink e.orig y`, the corresponding original maximal repeat `U*(z_l)` satisfies
`U*(z_l) <:+ P_q ∨ U*(z_l) = y`. -/
theorem lem_P_q_repaired [DecidableEq α] {e : SingleEdit α} {x : List α} (hx : x ∈ e.V2c_II) :
    e.U_star (e.zLast x) <:+ slink e.orig (parentOf e.orig x) ∨
      e.U_star (e.zLast x) = parentOf e.orig x := by
  obtain ⟨hy_mr, hy_ne, hz_N1, hz_suf_y, _, _⟩ := e.zLast_V2c_II_props hx
  set y := parentOf e.orig x
  set z := e.zLast x
  have hz_13 : z ∈ e.N1 ∪ e.N3A := Finset.mem_union_left _ hz_N1
  have hrp_suf_z : e.rightPartStar z <:+ z := e.rightPartStar_suffix hz_13
  have hrp_suf_y : e.rightPartStar z <:+ y := hrp_suf_z.trans hz_suf_y
  have hu_suf_y : e.U_star z <:+ y :=
    lexp_suffix_of_suffix_leftMax hrp_suf_y (mem_maximalRepeatSet.mp hy_mr).1.1
  have hu_mset : e.U_star z ∈ maximalSet e.orig := e.U_star_mem_maximalSet hz_13
  by_cases huy : e.U_star z = y
  · exact Or.inr huy
  · left
    have hle : (e.U_star z).length ≤ slinkLen e.orig y :=
      le_slinkLen_of_proper_suffix hu_mset hu_suf_y huy
    have hdrop_u : e.U_star z = y.drop (y.length - (e.U_star z).length) := by
      rcases hu_suf_y with ⟨p, hp⟩
      have hplen : p.length = y.length - (e.U_star z).length := by
        have := congrArg List.length hp; simp only [List.length_append] at this; omega
      rw [← hplen, ← hp, List.drop_left]
    rw [hdrop_u, slink_eq_drop]
    have hsub : y.drop (y.length - (e.U_star z).length) =
        (y.drop (y.length - slinkLen e.orig y)).drop
          (slinkLen e.orig y - (e.U_star z).length) := by
      rw [List.drop_drop]
      congr 1
      have := slinkLen_lt_length (T := e.orig) hy_ne
      omega
    rw [hsub]
    exact List.drop_suffix _ _

/-- **Lemma 12 (`lem:injective_y`)**: distinct parents `y₁ ≠ y₂` of nodes `x₁, x₂ ∈ V₂c(II)`
yield distinct `z_l(x₁) ≠ z_l(x₂)` and distinct `U*(z_l(x₁)) ≠ U*(z_l(x₂))`. -/
theorem lem_injective_y [DecidableEq α] {e : SingleEdit α} {x₁ x₂ : List α}
    (hx₁ : x₁ ∈ e.V2c_II) (hx₂ : x₂ ∈ e.V2c_II)
    (hne : parentOf e.orig x₁ ≠ parentOf e.orig x₂) :
    e.zLast x₁ ≠ e.zLast x₂ ∧ e.U_star (e.zLast x₁) ≠ e.U_star (e.zLast x₂) := by
  obtain ⟨_, _, hz1_N1, _, _, hlexp1⟩ := e.zLast_V2c_II_props hx₁
  obtain ⟨_, _, hz2_N1, _, _, hlexp2⟩ := e.zLast_V2c_II_props hx₂
  have hz_ne : e.zLast x₁ ≠ e.zLast x₂ := fun h => hne (hlexp1.symm.trans (h ▸ hlexp2))
  have hu_ne : e.U_star (e.zLast x₁) ≠ e.U_star (e.zLast x₂) := fun h =>
    hz_ne (e.U_star_injOn (Finset.mem_union_left _ hz1_N1) (Finset.mem_union_left _ hz2_N1) h)
  exact ⟨hz_ne, hu_ne⟩

/-- Representative `z_l` node attached to each parent `y ∈ e.Vy`. -/
noncomputable def zlOfY [DecidableEq α] (e : SingleEdit α) (y : List α) : List α :=
  if h : ∃ x ∈ e.V2c_II, parentOf e.orig x = y then e.zLast (Classical.choose h) else []

theorem zlOfY_props [DecidableEq α] {e : SingleEdit α} {y : List α} (hy : y ∈ e.Vy) :
    ∃ x ∈ e.V2c_II, parentOf e.orig x = y ∧ e.zlOfY y = e.zLast x := by
  have hex : ∃ x ∈ e.V2c_II, parentOf e.orig x = y := Finset.mem_image.mp hy
  refine ⟨Classical.choose hex, (Classical.choose_spec hex).1, (Classical.choose_spec hex).2, ?_⟩
  simp [zlOfY, hex]

/-- The image `Vz = {z_l(y) | y ∈ Vy} ⊆ N₁` of `Vy` under `zlOfY`. -/
@[expose] noncomputable def Vz [DecidableEq α] (e : SingleEdit α) : Finset (List α) :=
  e.Vy.image e.zlOfY

/-- `Vz₂`: `z ∈ Vz` with `D_{T'}(z) = D_T(U*(z)) + 2`. -/
@[expose] noncomputable def Vz2 [DecidableEq α] (e : SingleEdit α) : Finset (List α) :=
  e.Vz.filter fun z => outDeg e.edited z = outDeg e.orig (e.U_star z) + 2

/-- `Vz₁`: `z ∈ Vz` with `D_{T'}(z) = D_T(U*(z)) + 1`. -/
@[expose] noncomputable def Vz1 [DecidableEq α] (e : SingleEdit α) : Finset (List α) :=
  e.Vz.filter fun z => outDeg e.edited z = outDeg e.orig (e.U_star z) + 1

/-- `Vz₀`: `z ∈ Vz` with `D_{T'}(z) ≤ D_T(U*(z))`. -/
@[expose] noncomputable def Vz0 [DecidableEq α] (e : SingleEdit α) : Finset (List α) :=
  e.Vz.filter fun z => outDeg e.edited z ≤ outDeg e.orig (e.U_star z)

theorem Vz_subset_N1 [DecidableEq α] (e : SingleEdit α) : e.Vz ⊆ e.N1 := by
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
  obtain ⟨x, hx, _, heq⟩ := e.zlOfY_props hy
  rw [heq]
  exact (e.zLast_V2c_II_props hx).2.2.1

/-- **Lemma 13 (`lem:size_VY`)**: `|Vy| ≤ |Vz₂| + |Vz₁| + |Vz₀|` and
`|Vz₂| ≤ |Nmax|`, `|Vz₁| ≤ |Nmid|`, `|Vz₀| ≤ |Nless|`. -/
theorem lem_size_VY [DecidableEq α] (e : SingleEdit α) :
    e.Vy.card ≤ e.Vz2.card + e.Vz1.card + e.Vz0.card ∧
    e.Vz2.card ≤ e.Nmax.card ∧
    e.Vz1.card ≤ e.Nmid.card ∧
    e.Vz0.card ≤ e.Nless.card := by
  have hinj : Set.InjOn e.zlOfY (e.Vy : Set (List α)) := by
    intro y₁ hy₁ y₂ hy₂ heq
    obtain ⟨x₁, hx₁, hp₁, hz₁⟩ := e.zlOfY_props hy₁
    obtain ⟨x₂, hx₂, hp₂, hz₂⟩ := e.zlOfY_props hy₂
    have hl1 := (e.zLast_V2c_II_props hx₁).2.2.2.2.2
    have hl2 := (e.zLast_V2c_II_props hx₂).2.2.2.2.2
    rw [← hp₁, ← hp₂, ← hl1, ← hl2, ← hz₁, ← hz₂, heq]
  have hcard_eq : e.Vy.card = e.Vz.card := (Finset.card_image_of_injOn hinj).symm
  have hpart : e.Vz = e.Vz2 ∪ (e.Vz1 ∪ e.Vz0) := by
    ext z
    simp only [Finset.mem_union, Vz2, Vz1, Vz0, Finset.mem_filter]
    constructor
    · intro hz
      have hle2 := e.outDeg_le_outDeg_U_star_add_two (Finset.mem_union_left _ (e.Vz_subset_N1 hz))
      by_cases h2 : outDeg e.edited z = outDeg e.orig (e.U_star z) + 2
      · exact Or.inl ⟨hz, h2⟩
      · by_cases h1 : outDeg e.edited z = outDeg e.orig (e.U_star z) + 1
        · exact Or.inr (Or.inl ⟨hz, h1⟩)
        · exact Or.inr (Or.inr ⟨hz, by omega⟩)
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
  have hd10 : Disjoint e.Vz1 e.Vz0 := by
    rw [Finset.disjoint_left]
    intro z h1 h0
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h0).2
    omega
  have hd2 : Disjoint e.Vz2 (e.Vz1 ∪ e.Vz0) := by
    rw [Finset.disjoint_left]
    intro z h2 h10
    have := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h10 with h1 | h0
    · have := (Finset.mem_filter.mp h1).2; omega
    · have := (Finset.mem_filter.mp h0).2; omega
  have hsum : e.Vy.card = e.Vz2.card + e.Vz1.card + e.Vz0.card := by
    rw [hcard_eq, hpart, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd10, Nat.add_assoc]
  have hsub13 : e.Vz ⊆ e.N1 ∪ e.N3A := e.Vz_subset_N1.trans Finset.subset_union_left
  refine ⟨by omega,
    Finset.card_le_card (Finset.filter_subset_filter _ hsub13),
    Finset.card_le_card (Finset.filter_subset_filter _ hsub13),
    Finset.card_le_card (Finset.filter_subset_filter _ hsub13)⟩

/-! ## Lemmas 14 and 15 (`lem:size_N2`, `lem:arb_vone`) -/

private theorem left_prefix_orig (e : SingleEdit α) : e.left <+: e.orig :=
  ⟨e.orig.drop e.p, by rw [← e.orig_take_p, List.take_append_drop]⟩

private theorem left_prefix_edited (e : SingleEdit α) : e.left <+: e.edited :=
  ⟨e.edited.drop e.p, by rw [← e.edited_take_p, List.take_append_drop]⟩

private theorem oldRightExts_subset_U_star_of_mem_Vz [DecidableEq α] {e : SingleEdit α}
    {z : List α} (hz : z ∈ e.Vz) :
    e.oldRightExts z ⊆ rightExts e.orig (e.U_star z) := by
  rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
  obtain ⟨x, hx, hp_eq, hz_eq⟩ := e.zlOfY_props hy
  rw [hz_eq]
  obtain ⟨hy_mr, _, _, hz_suf_y, _, hlexp_z⟩ := e.zLast_V2c_II_props hx
  have hpq := e.lem_P_q_repaired hx
  rw [hp_eq] at hy_mr hz_suf_y hlexp_z hpq
  intro a ha
  have hza_orig : (e.zLast x ++ [a]) <:+: e.orig := (Finset.mem_filter.mp ha).2
  rw [mem_rightExts]
  rcases hpq with hu_pq | hu_y
  · have hu_suf_z : e.U_star (e.zLast x) <:+ e.zLast x := by
      have hpq_suf_y : slink e.orig y <:+ y := slink_suffix e.orig y
      have hu_suf_y : e.U_star (e.zLast x) <:+ y := hu_pq.trans hpq_suf_y
      have hle : (e.U_star (e.zLast x)).length ≤ (e.zLast x).length := by
        have h1 := hu_pq.length_le
        have h2 := (e.zLast_V2c_II_props hx).2.2.2.2.1
        have hy_ne := (e.zLast_V2c_II_props hx).2.1
        rw [hp_eq] at h2 hy_ne
        rw [slink_length hy_ne] at h1
        omega
      have hz_le_y : (e.zLast x).length ≤ y.length := hz_suf_y.length_le
      rcases hu_suf_y with ⟨p₁, hp₁⟩
      rcases hz_suf_y with ⟨p₂, hp₂⟩
      have hdrop_u : e.U_star (e.zLast x) = y.drop (y.length - (e.U_star (e.zLast x)).length) := by
        have hplen : p₁.length = y.length - (e.U_star (e.zLast x)).length := by
          have := congrArg List.length hp₁; simp only [List.length_append] at this; omega
        rw [← hplen, ← hp₁, List.drop_left]
      have hdrop_z : e.zLast x = y.drop (y.length - (e.zLast x).length) := by
        have hplen : p₂.length = y.length - (e.zLast x).length := by
          have := congrArg List.length hp₂; simp only [List.length_append] at this; omega
        rw [← hplen, ← hp₂, List.drop_left]
      conv_lhs => rw [hdrop_u]
      conv_rhs => rw [hdrop_z]
      have hsub : y.drop (y.length - (e.U_star (e.zLast x)).length) =
          (y.drop (y.length - (e.zLast x).length)).drop
            ((e.zLast x).length - (e.U_star (e.zLast x)).length) := by
        rw [List.drop_drop]; congr 1; omega
      rw [hsub]
      exact List.drop_suffix _ _
    rcases hu_suf_z with ⟨p, hp⟩
    have hsuf_a : (e.U_star (e.zLast x) ++ [a]) <:+ (e.zLast x ++ [a]) :=
      ⟨p, by rw [← List.append_assoc, hp]⟩
    exact hsuf_a.isInfix.trans hza_orig
  · rw [hu_y]
    have hz_orig : e.zLast x <:+: e.orig :=
      hz_suf_y.isInfix.trans (mem_maximalRepeatSet.mp hy_mr).1.1.1
    have hend : endPos e.orig y = endPos e.orig (e.zLast x) := by
      rw [← hlexp_z]; exact endPos_lexp hz_orig
    rcases infix_iff_exists_occursAt.mp hza_orig with ⟨j, hj⟩
    have hj' := occursAt_append_singleton_iff.mp hj
    have hke : j + (e.zLast x).length ∈ endPos e.orig (e.zLast x) :=
      mem_endPos.mpr ⟨Nat.le_add_left _ _, by simpa [Nat.add_sub_cancel] using hj'.1⟩
    have hky := mem_endPos.mp (hend.symm ▸ hke)
    refine infix_iff_exists_occursAt.mpr ⟨j + (e.zLast x).length - y.length, ?_⟩
    rw [occursAt_append_singleton_iff]
    have hidx : j + (e.zLast x).length - y.length + y.length = j + (e.zLast x).length :=
      Nat.sub_add_cancel hky.1
    refine ⟨hky.2, by rw [hidx]; exact hj'.2.1, by simp only [hidx]; exact hj'.2.2⟩

/-- **Lemma 14 (`lem:size_N2`)**: `|N₂| + |Vz₁| + 2|Vz₂| ≤ |M(T)|`.
Proved uniformly via `ψ(x, a) = rexp_T(lexp_T(leftPart(minBegPos_{T'}(x ++ [a]))))` on
`(N₂-pairs) ∪ (Vz-pairs)`, handling both `U*(z_l) <:+ P_q` and `U*(z_l) = y`. -/
theorem lem_size_N2 [DecidableEq α] (e : SingleEdit α) :
    e.N2.card + e.Vz1.card + 2 * e.Vz2.card ≤ (maximalSet e.orig).card := by
  let S : Finset (List α) := e.N2 ∪ e.Vz
  have hdisj_NV : Disjoint e.N2 e.Vz := by
    rw [Finset.disjoint_left]
    intro x hx2 hxv
    have hx1 : x ∈ e.N1 := e.Vz_subset_N1 hxv
    have hrm : RightMax e.orig x := (Finset.mem_filter.mp hx1).2
    have hlm : LeftMax e.orig x := (Finset.mem_filter.mp hx2).2
    have hnot : x ∉ maximalSet e.orig := (Finset.mem_sdiff.mp (e.N2_subset_N hx2)).2
    exact hnot (mem_maximalSet.mpr ⟨hlm, hrm⟩)
  let pairs : Finset (List α × α) :=
    S.biUnion fun x => (e.newRightExts x).image fun a => (x, a)
  let ψ : List α × α → List α := fun pr =>
    rexp e.orig (lexp e.orig (e.leftPart (minBegPos e.edited (pr.1 ++ [pr.2]))))
  have hlift : ∀ pr ∈ pairs,
      ∃ (j' : ℕ) (v : List α),
        j' ≤ e.p ∧
        lexp e.orig (e.leftPart (minBegPos e.edited (pr.1 ++ [pr.2]))) = e.leftPart j' ∧
        v <:+: e.orig ∧
        OccursAt e.edited (v ++ [pr.2]) j' ∧
        ¬ (v ++ [pr.2]) <:+: e.orig ∧
        (pr.1 ∈ e.N2 → v = pr.1) ∧
        (pr.1 ∈ e.Vz → RightMax e.orig v ∧ lexp e.orig v = lexp e.orig pr.1) := by
    intro pr hpr
    rcases Finset.mem_biUnion.mp hpr with ⟨x, hxS, hpr_im⟩
    rcases Finset.mem_image.mp hpr_im with ⟨a, ha, rfl⟩
    have ha_re := (Finset.mem_filter.mp ha).1
    have hnot := (Finset.mem_filter.mp ha).2
    have hocc := minBegPos_spec (mem_rightExts.mp ha_re)
    have hb := e.new_rightExt_bounds hocc hnot
    set j := minBegPos e.edited (x ++ [a])
    set lp := e.leftPart j
    have hlp_orig : lp <:+: e.orig := e.leftPart_infix_orig j
    have hlp_pre : lp <+: x :=
      e.leftPart_prefix_of_occursAt (occursAt_append_singleton_iff.mp hocc).1 hb.1 hb.2.1
    have hlp_le_x : lp.length ≤ x.length := hlp_pre.length_le
    have hlp_len : lp.length = e.p - j := by
      change (e.leftPart j).length = e.p - j
      rw [e.leftPart_eq_drop_left, List.length_drop, e.p_eq_length]
    have hlp_occ_orig : OccursAt e.orig lp j := by
      have hleft_pre := e.left_prefix_orig
      have hleft_le : e.left.length ≤ e.orig.length := hleft_pre.length_le
      rcases hleft_pre with ⟨s, hs⟩
      refine ⟨by simp only [e.p_eq_length] at *; omega, ?_⟩
      rw [← hs, List.drop_append_of_le_length (by simp only [e.p_eq_length] at *; omega),
        List.take_append_of_le_length
          (by simp only [List.length_drop, e.p_eq_length] at *; omega),
        show lp = e.left.drop j from e.leftPart_eq_drop_left j]
      exact List.take_of_length_le (by simp only [List.length_drop, e.p_eq_length] at *; omega)
    have hp_end_lp : e.p ∈ endPos e.orig lp :=
      mem_endPos.mpr ⟨by omega, by
        have hsub : e.p - lp.length = j := by omega
        rwa [hsub]⟩
    set w := lexp e.orig lp
    have hp_end_w : e.p ∈ endPos e.orig w := (endPos_lexp hlp_orig).symm ▸ hp_end_lp
    have hkw := mem_endPos.mp hp_end_w
    set j' := e.p - w.length
    have hw_suf_lp : lp <:+ w := lexp_suffix hlp_orig
    have hj'_le_j : j' ≤ j := by have := hw_suf_lp.length_le; omega
    have hj'_le_p : j' ≤ e.p := by omega
    have hw_le_p : w.length ≤ e.p := hkw.1
    have hw_eq_lp' : w = e.leftPart j' := by
      rcases e.left_prefix_orig with ⟨s, hs⟩
      rw [e.leftPart_eq_drop_left, ← hkw.2.2, ← hs,
        List.drop_append_of_le_length (by change e.p - w.length ≤ e.p; omega),
        List.take_append_of_le_length (by
          rw [List.length_drop]; change w.length ≤ e.p - (e.p - w.length); omega)]
      exact List.take_of_length_le (by
        rw [List.length_drop]; change e.p - (e.p - w.length) ≤ w.length; omega)
    set u₀ := w.take (j - j')
    have hu₀_len : u₀.length = j - j' := List.length_take_of_le (by omega)
    have hw_split : w = u₀ ++ lp := by
      rcases hw_suf_lp with ⟨q, hq⟩
      have hqlen : q.length = j - j' := by
        have := congrArg List.length hq; simp only [List.length_append] at this; omega
      have hu₀_eq : u₀ = q := by
        change w.take (j - j') = q
        rw [← hqlen, ← hq, List.take_left]
      rw [hu₀_eq, hq]
    set v := u₀ ++ x
    have hv_occ_ed : OccursAt e.edited (v ++ [a]) j' := by
      have hu₀_ed : (e.edited.drop j').take u₀.length = u₀ := by
        rcases e.left_prefix_edited with ⟨s, hs⟩
        have h1 : (e.edited.drop j').take w.length = w := by
          rw [← hs, List.drop_append_of_le_length (by change j' ≤ e.p; omega),
            List.take_append_of_le_length (by
              rw [List.length_drop]; change w.length ≤ e.p - j'; omega),
            hw_eq_lp', e.leftPart_eq_drop_left]
          exact List.take_of_length_le (le_refl _)
        calc
          (e.edited.drop j').take u₀.length
            = ((e.edited.drop j').take w.length).take u₀.length := by
                rw [List.take_take, Nat.min_eq_left (by omega)]
          _ = w.take u₀.length := by rw [h1]
          _ = u₀ := by rw [hu₀_len]
      have hle_ed : j' + (v ++ [a]).length ≤ e.edited.length := by
        have := hocc.1; simp only [v, List.length_append, List.length_singleton] at *; omega
      refine ⟨hle_ed, ?_⟩
      have hlen_split : (v ++ [a]).length = u₀.length + (x ++ [a]).length := by
        simp [v]
      rw [hlen_split, List.take_add, List.drop_drop, hu₀_ed, show j' + u₀.length = j by omega,
        hocc.2]
      exact (List.append_assoc u₀ x [a]).symm
    have hv_not_orig : ¬ (v ++ [a]) <:+: e.orig := by
      intro h
      have hsuf : (x ++ [a]) <:+ (v ++ [a]) := ⟨u₀, by simp [v]⟩
      exact hnot (hsuf.isInfix.trans h)
    have hx_orig : x <:+: e.orig := by
      rcases Finset.mem_union.mp hxS with hx2 | hxv
      · exact (Finset.mem_filter.mp hx2).2.1
      · exact (Finset.mem_filter.mp (e.Vz_subset_N1 hxv)).2.1
    have hv_end : endPos e.orig v = endPos e.orig x := by
      apply Finset.Subset.antisymm (endPos_subset_of_suffix ⟨u₀, rfl⟩)
      intro k hk
      have hkx := mem_endPos.mp hk
      have hi_occ_lp : OccursAt e.orig lp (k - x.length) := by
        rcases hlp_pre with ⟨r, hr⟩
        refine ⟨by have := hkx.2.1; omega, ?_⟩
        calc
          (e.orig.drop (k - x.length)).take lp.length
            = ((e.orig.drop (k - x.length)).take x.length).take lp.length := by
                rw [List.take_take, Nat.min_eq_left hlp_le_x]
          _ = x.take lp.length := by rw [hkx.2.2]
          _ = lp := by rw [← hr, List.take_left]
      have hlp_k : k - x.length + lp.length ∈ endPos e.orig lp :=
        mem_endPos.mpr ⟨Nat.le_add_left _ _, by simpa [Nat.add_sub_cancel] using hi_occ_lp⟩
      have hw_k := mem_endPos.mp ((endPos_lexp hlp_orig).symm ▸ hlp_k)
      have hw_k1 : w.length ≤ k - x.length + lp.length := hw_k.1
      have hw_len_sum : w.length = u₀.length + lp.length := by
        rw [hw_split, List.length_append]
      have hv_len_eq : v.length = u₀.length + x.length := List.length_append
      have hk_ge_v : v.length ≤ k := by
        have h2 := hkx.1; omega
      have hk_le_orig : k - v.length + v.length ≤ e.orig.length := by
        rw [Nat.sub_add_cancel hk_ge_v]
        have h1 := hkx.2.1; have h2 := hkx.1; omega
      refine mem_endPos.mpr ⟨hk_ge_v, ⟨hk_le_orig, ?_⟩⟩
      rw [hv_len_eq, List.take_add, List.drop_drop]
      have hidx1 : k - (u₀.length + x.length) + u₀.length = k - x.length := by
        have h1 := hkx.1; omega
      have hu₀_at : (e.orig.drop (k - (u₀.length + x.length))).take u₀.length = u₀ := by
        have hidx0 : k - x.length + lp.length - w.length = k - (u₀.length + x.length) := by
          have h1 := hkx.1; omega
        calc
          (e.orig.drop (k - (u₀.length + x.length))).take u₀.length
            = ((e.orig.drop (k - x.length + lp.length - w.length)).take w.length).take
                u₀.length := by
                rw [hidx0, List.take_take, Nat.min_eq_left (by omega)]
          _ = w.take u₀.length := by rw [hw_k.2.2]
          _ = u₀ := by rw [hw_split, List.take_left]
      rw [hu₀_at, hidx1, hkx.2.2]
    have hv_orig : v <:+: e.orig :=
      endPos_nonempty_iff.mp (hv_end.symm ▸ endPos_nonempty_iff.mpr hx_orig)
    refine ⟨j', v, hj'_le_p, hw_eq_lp', hv_orig, hv_occ_ed, hv_not_orig, ?_, ?_⟩
    · intro hx2
      have hlm_x : LeftMax e.orig x := (Finset.mem_filter.mp hx2).2
      have hlm_lp : LeftMax e.orig lp := leftMax_prefix hlp_pre hlm_x
      have hw_eq_lp : w = lp := lexp_eq_self hlm_lp
      have hu₀_nil : u₀ = [] := List.eq_nil_of_length_eq_zero (by
        have := congrArg List.length hw_eq_lp; omega)
      simp [v, hu₀_nil]
    · intro hxv
      have hx1 : x ∈ e.N1 := e.Vz_subset_N1 hxv
      have hrm_x : RightMax e.orig x := (Finset.mem_filter.mp hx1).2
      have hlexp_v : lexp e.orig v = lexp e.orig x := lexp_eq_of_endPos_eq hv_orig hx_orig hv_end
      have hv_suf_lexp : v <:+ lexp e.orig x := hlexp_v ▸ lexp_suffix hv_orig
      have hrm_v : RightMax e.orig v :=
        rightMax_suffix hv_suf_lexp (lexp_maximal hrm_x).2
      exact ⟨hrm_v, hlexp_v⟩
  have hmaps : ∀ pr ∈ pairs, ψ pr ∈ maximalSet e.orig := by
    intro pr hpr
    rcases Finset.mem_biUnion.mp hpr with ⟨x, _, hpr_im⟩
    rcases Finset.mem_image.mp hpr_im with ⟨a, _, rfl⟩
    exact mem_maximalSet.mpr (rexp_maximal (lexp_leftMax (e.leftPart_infix_orig _)))
  have hinj : Set.InjOn ψ (pairs : Set (List α × α)) := by
    rintro ⟨x₁, a₁⟩ h1 ⟨x₂, a₂⟩ h2 heq
    obtain ⟨j₁', v₁, hj₁p, hw₁, hv₁_orig, hv₁_occ, hv₁_not, hN₂₁, hV₁⟩ := hlift (x₁, a₁) h1
    obtain ⟨j₂', v₂, hj₂p, hw₂, hv₂_orig, hv₂_occ, hv₂_not, hN₂₂, hV₂⟩ := hlift (x₂, a₂) h2
    dsimp only at hN₂₁ hV₁ hN₂₂ hV₂
    have hrexp_eq : rexp e.orig (e.leftPart j₁') = rexp e.orig (e.leftPart j₂') := by
      simpa only [ψ, hw₁, hw₂] using heq
    have hj_eq : j₁' = j₂' := by
      by_contra hne
      have hlen₁ : (e.leftPart j₁').length = e.p - j₁' := by
        rw [e.leftPart_eq_drop_left, List.length_drop, e.p_eq_length]
      have hlen₂ : (e.leftPart j₂').length = e.p - j₂' := by
        rw [e.leftPart_eq_drop_left, List.length_drop, e.p_eq_length]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsuf : e.leftPart j₂' <:+ e.leftPart j₁' := by
          rw [e.leftPart_eq_drop_left, e.leftPart_eq_drop_left,
            show e.left.drop j₂' = (e.left.drop j₁').drop (j₂' - j₁') by
              rw [List.drop_drop, Nat.add_sub_cancel' (le_of_lt hlt)]]
          exact List.drop_suffix _ _
        exact rexp_ne_of_strict_suffix hsuf
          (fun h => by have := congrArg List.length h; omega)
          (e.leftPart_infix_orig j₁') hrexp_eq.symm
      · have hsuf : e.leftPart j₁' <:+ e.leftPart j₂' := by
          rw [e.leftPart_eq_drop_left, e.leftPart_eq_drop_left,
            show e.left.drop j₁' = (e.left.drop j₂').drop (j₁' - j₂') by
              rw [List.drop_drop, Nat.add_sub_cancel' (le_of_lt hgt)]]
          exact List.drop_suffix _ _
        exact rexp_ne_of_strict_suffix hsuf
          (fun h => by have := congrArg List.length h; omega)
          (e.leftPart_infix_orig j₂') hrexp_eq
    subst hj_eq
    have hstep : ∀ {u₁ u₂ : List α} {c₁ c₂ : α},
        u₂ <:+: e.orig → ¬ (u₁ ++ [c₁]) <:+: e.orig →
        OccursAt e.edited (u₁ ++ [c₁]) j₁' → OccursAt e.edited (u₂ ++ [c₂]) j₁' →
        u₁.length < u₂.length → False := by
      intro u₁ u₂ c₁ c₂ hu₂ hnot₁ ho₁ ho₂ hlt
      have ho₂' := (occursAt_append_singleton_iff.mp ho₂).1
      have hpre : (u₁ ++ [c₁]) <+: u₂ := by
        refine ⟨u₂.drop (u₁.length + 1), ?_⟩
        have h1' : u₁ ++ [c₁] = u₂.take (u₁.length + 1) := by
          rw [← ho₂'.2, List.take_take, Nat.min_eq_left (by omega)]
          simpa using ho₁.2.symm
        rw [h1', List.take_append_drop]
      exact hnot₁ (hpre.isInfix.trans hu₂)
    have hlen_v : v₁.length = v₂.length := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hstep hv₂_orig hv₁_not hv₁_occ hv₂_occ hlt
      · exact hstep hv₁_orig hv₂_not hv₂_occ hv₁_occ hgt
    have happ_eq : v₁ ++ [a₁] = v₂ ++ [a₂] := by
      have h1' := hv₁_occ.2
      have h2' := hv₂_occ.2
      have hl : (v₁ ++ [a₁]).length = (v₂ ++ [a₂]).length := by simp [hlen_v]
      rw [hl] at h1'
      exact h1'.symm.trans h2'
    have hv_eq : v₁ = v₂ := List.append_inj_left happ_eq hlen_v
    have ha_eq : a₁ = a₂ := List.singleton_inj.mp (List.append_inj_right happ_eq hlen_v)
    have hx₁S : x₁ ∈ S := by
      rcases Finset.mem_biUnion.mp h1 with ⟨x, hx, him⟩
      rcases Finset.mem_image.mp him with ⟨_, _, heqp⟩
      exact (Prod.mk.inj heqp).1 ▸ hx
    have hx₂S : x₂ ∈ S := by
      rcases Finset.mem_biUnion.mp h2 with ⟨x, hx, him⟩
      rcases Finset.mem_image.mp him with ⟨_, _, heqp⟩
      exact (Prod.mk.inj heqp).1 ▸ hx
    have hx_eq : x₁ = x₂ := by
      rcases Finset.mem_union.mp hx₁S with h1N | h1V <;>
        rcases Finset.mem_union.mp hx₂S with h2N | h2V
      · rw [← hN₂₁ h1N, ← hN₂₂ h2N, hv_eq]
      · exfalso
        have hrm₁ : RightMax e.orig x₁ := by
          rw [← hN₂₁ h1N, hv_eq]; exact (hV₂ h2V).1
        exact (Finset.mem_sdiff.mp (e.N2_subset_N h1N)).2
          (mem_maximalSet.mpr ⟨(Finset.mem_filter.mp h1N).2, hrm₁⟩)
      · exfalso
        have hrm₂ : RightMax e.orig x₂ := by
          rw [← hN₂₂ h2N, ← hv_eq]; exact (hV₁ h1V).1
        exact (Finset.mem_sdiff.mp (e.N2_subset_N h2N)).2
          (mem_maximalSet.mpr ⟨(Finset.mem_filter.mp h2N).2, hrm₂⟩)
      · have hlexp_eq : lexp e.orig x₁ = lexp e.orig x₂ := by
          rw [← (hV₁ h1V).2, ← (hV₂ h2V).2, hv_eq]
        rcases Finset.mem_image.mp h1V with ⟨y₁, hy₁, rfl⟩
        rcases Finset.mem_image.mp h2V with ⟨y₂, hy₂, rfl⟩
        obtain ⟨x₁', hx₁', hp₁', hz₁'⟩ := e.zlOfY_props hy₁
        obtain ⟨x₂', hx₂', hp₂', hz₂'⟩ := e.zlOfY_props hy₂
        rw [hz₁', hz₂'] at hlexp_eq
        have hy_eq : y₁ = y₂ := by
          rw [← hp₁', ← hp₂', ← (e.zLast_V2c_II_props hx₁').2.2.2.2.2,
            ← (e.zLast_V2c_II_props hx₂').2.2.2.2.2, hlexp_eq]
        rw [hy_eq]
    exact Prod.ext hx_eq ha_eq
  have hpairs_le : pairs.card ≤ (maximalSet e.orig).card :=
    Finset.card_le_card_of_injOn ψ hmaps hinj
  have hpairs_eq : pairs.card = ∑ x ∈ S, (e.newRightExts x).card := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun x _ =>
        Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
    · intro x₁ _ x₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
  rw [hpairs_eq, Finset.sum_union hdisj_NV] at hpairs_le
  have hN2_le : e.N2.card ≤ ∑ x ∈ e.N2, (e.newRightExts x).card := by
    calc
      e.N2.card = ∑ _x ∈ e.N2, 1 := by simp
      _ ≤ ∑ x ∈ e.N2, (e.newRightExts x).card :=
          Finset.sum_le_sum fun x hx => Finset.card_pos.mpr (e.newRightExts_nonempty_of_mem_N2 hx)
  have hVz_le : e.Vz1.card + 2 * e.Vz2.card ≤ ∑ z ∈ e.Vz, (e.newRightExts z).card := by
    have hd12 : Disjoint e.Vz1 e.Vz2 := by
      rw [Finset.disjoint_left]
      intro z h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hsub12 : e.Vz1 ∪ e.Vz2 ⊆ e.Vz :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hnew_ge : ∀ z ∈ e.Vz, outDeg e.edited z - outDeg e.orig (e.U_star z) ≤
        (e.newRightExts z).card := by
      intro z hz
      have hsplit := e.outDeg_eq_old_add_new z
      have hold : (e.oldRightExts z).card ≤ outDeg e.orig (e.U_star z) :=
        Finset.card_le_card (e.oldRightExts_subset_U_star_of_mem_Vz hz)
      omega
    calc
      e.Vz1.card + 2 * e.Vz2.card
        = (∑ _z ∈ e.Vz1, 1) + (∑ _z ∈ e.Vz2, 2) := by simp [Nat.mul_comm]
      _ ≤ (∑ z ∈ e.Vz1, (e.newRightExts z).card) + (∑ z ∈ e.Vz2, (e.newRightExts z).card) := by
          refine Nat.add_le_add ?_ ?_
          · refine Finset.sum_le_sum fun z hz => ?_
            have h1 := (Finset.mem_filter.mp hz).2
            have hge := hnew_ge z (Finset.mem_filter.mp hz).1
            omega
          · refine Finset.sum_le_sum fun z hz => ?_
            have h2 := (Finset.mem_filter.mp hz).2
            have hge := hnew_ge z (Finset.mem_filter.mp hz).1
            omega
      _ = ∑ z ∈ e.Vz1 ∪ e.Vz2, (e.newRightExts z).card := (Finset.sum_union hd12).symm
      _ ≤ ∑ z ∈ e.Vz, (e.newRightExts z).card := Finset.sum_le_sum_of_subset hsub12
  omega

/-- `X_y ≤ S_y`: the in-edges entering `V₂c(II)` from `Vy` are a subset of the out-edges of `Vy`. -/
theorem Xy_le_Sy [DecidableEq α] (e : SingleEdit α) : e.Xy ≤ e.Sy := by
  rw [Xy, Sy]
  have hmaps : ∀ x ∈ e.V2c_II, parentOf e.orig x ∈ e.Vy := fun x hx =>
    Finset.mem_image.mpr ⟨x, hx, rfl⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_le_sum fun y _ => ?_
  let F := e.V2c_II.filter fun x => parentOf e.orig x = y
  have hchoose : ∀ x ∈ F, ∃ a ∈ rightExts e.orig y, edgeTarget e.orig y a = x := by
    intro x hx
    rw [Finset.mem_filter, V2c_II, Finset.mem_filter, mem_V2c, mem_V2] at hx
    have hx_mr := inDegOneSet_subset_maximalRepeatSet e.orig_hasUniqueEndMarker hx.1.1.1.1
    have hx_1 := (Finset.mem_filter.mp hx.1.1.1.1).2
    obtain ⟨a, hmem, _⟩ := unique_inEdge_spec (mem_maximalRepeatSet.mp hx_mr).1 hx_1
    rw [hx.2] at hmem
    exact ⟨a, (mem_inEdges.mp hmem).2.1, (mem_inEdges.mp hmem).2.2⟩
  let charOf : List α → α := fun x =>
    if h : x ∈ F then Classical.choose (hchoose x h) else e.endMarker
  refine Finset.card_le_card_of_injOn charOf ?_ ?_
  · intro x hx
    have hx' : x ∈ F := Finset.mem_coe.mp hx
    have hc : charOf x = Classical.choose (hchoose x hx') := by simp [charOf, hx']
    change charOf x ∈ rightExts e.orig y
    rw [hc]
    exact (Classical.choose_spec (hchoose x hx')).1
  · intro x₁ hx₁ x₂ hx₂ heq
    have hx₁' : x₁ ∈ F := Finset.mem_coe.mp hx₁
    have hx₂' : x₂ ∈ F := Finset.mem_coe.mp hx₂
    have hc1 : charOf x₁ = Classical.choose (hchoose x₁ hx₁') := by simp [charOf, hx₁']
    have hc2 : charOf x₂ = Classical.choose (hchoose x₂ hx₂') := by simp [charOf, hx₂']
    rw [hc1, hc2] at heq
    have ht1 := (Classical.choose_spec (hchoose x₁ hx₁')).2
    have ht2 := (Classical.choose_spec (hchoose x₂ hx₂')).2
    rw [← ht1, ← ht2, heq]

/-- **Lemma 15 (`lem:arb_vone`)**:
1. `v₁(T) ≤ v₁(T') + |V₁| + |V₂a| + |V₂b| + X_y`,
2. `|V₁| + |V₂a| + |V₂b| ≤ ∑_{u ∈ MR(T) \ Q} D_T(u)` (cancelled by deleted out-edges). -/
theorem lem_arb_vone [DecidableEq α] (e : SingleEdit α) :
    inDegOneCount e.orig ≤
      inDegOneCount e.edited + e.V1.card + e.V2a.card + e.V2b.card + e.Xy ∧
    e.V1.card + e.V2a.card + e.V2b.card ≤
      ∑ u ∈ maximalRepeatSet e.orig \ e.Q, outDeg e.orig u := by
  refine ⟨?_, e.card_V1_V2a_V2b_le_sum_deleted_outDeg⟩
  set S_keep := inDegOneSet e.orig ∩ inDegOneSet e.edited
  set S_new := e.V2c_I.image e.zLast
  have hsub_keep : S_keep ⊆ inDegOneSet e.edited := Finset.inter_subset_right
  have hsub_new : S_new ⊆ inDegOneSet e.edited := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    exact (Finset.mem_sdiff.mp (e.lexp_rexp_zLast_eq_of_mem_V2c_I hx).1).1
  have hdisj : Disjoint S_keep S_new := by
    rw [Finset.disjoint_left]
    intro z hzk hzn
    rcases Finset.mem_image.mp hzn with ⟨x, hx, rfl⟩
    have hnot : e.zLast x ∉ maximalRepeatSet e.orig :=
      (Finset.mem_sdiff.mp (e.lexp_rexp_zLast_eq_of_mem_V2c_I hx).1).2
    exact hnot (inDegOneSet_subset_maximalRepeatSet e.orig_hasUniqueEndMarker
      (Finset.mem_inter.mp hzk).1)
  have hle_ed : S_keep.card + S_new.card ≤ inDegOneCount e.edited := by
    rw [← Finset.card_union_of_disjoint hdisj, inDegOneCount_eq_card]
    exact Finset.card_le_card (Finset.union_subset hsub_keep hsub_new)
  have hnew_eq : S_new.card = e.V2c_I.card :=
    Finset.card_image_of_injOn e.lem_zl_injective
  have horig : inDegOneCount e.orig = S_keep.card + e.V1.card + e.V2.card :=
    e.inDegOneSet_orig_card_eq
  have hV2 := e.card_V2_eq_sum
  have hV2c := e.card_V2c_eq_sum
  rw [Xy]
  omega

end SingleEdit

/-! ## Public Counterexamples for Section 3.1 Source Discrepancies (#3 and #4) -/

/-- Helper to certify `inEdges T v = S` via `exists_unique_inEdge_covering` without kernel
enumeration of `maximalRepeatSet`. -/
private theorem inEdges_eq_of_covers [DecidableEq α] {T v : List α} {S : Finset (List α × α)}
    (hv : Maximal T v) (hvne : v ≠ [])
    (hsub : S ⊆ inEdges T v)
    (hcov : ∀ i < (nodeVal T v).length,
      ∃ e ∈ S, ∃ t < edgeSpan T e, edgeOffset T v e + t = i) :
    inEdges T v = S := by
  apply Finset.Subset.antisymm _ hsub
  intro ed hed
  have h1 := ((exists_unique_inEdge_covering hv hvne).1 ed hed).1
  have hpos := edgeSpan_pos T ed
  have hi_lt : edgeOffset T v ed < (nodeVal T v).length := by omega
  obtain ⟨e0, he0S, t0, ht0, hsum0⟩ := hcov (edgeOffset T v ed) hi_lt
  obtain ⟨p, _, huniq⟩ := (exists_unique_inEdge_covering hv hvne).2 (edgeOffset T v ed) hi_lt
  have hp1 : (ed, 0) = p := huniq (ed, 0) ⟨hed, hpos, by dsimp only; omega⟩
  have hp2 : (e0, t0) = p := huniq (e0, t0) ⟨hsub he0S, ht0, hsum0⟩
  have heq : ed = e0 := congrArg Prod.fst (hp1.trans hp2.symm)
  exact heq ▸ he0S

/-- Helper to prove `¬ LeftMax T w` when every occurrence of `w` in `T` is preceded by `c₀`. -/
private theorem not_leftMax_of_unique_leftChar [DecidableEq α] {T w : List α} {c₀ : α}
    (hpre : ¬ w <+: T)
    (huniq : ∀ c : α, (c :: w) <:+: T → c = c₀) :
    ¬ LeftMax T w := by
  rintro ⟨_, h2 | hp⟩
  · rcases two_le_card_leftExts_iff.mp h2 with ⟨a, b, hab, ha, hb⟩
    exact hab ((huniq a ha).trans (huniq b hb).symm)
  · exact hpre hp

/-- Helper to prove `rexp T w = r` when `w <+: r`, `RightMax T r`, and every occurrence of `w` in
`T` is also an occurrence of `r`. -/
private theorem rexp_eq_of_forced_right [DecidableEq α] {T w r : List α}
    (hpre : w <+: r) (hrm : RightMax T r)
    (hsub : begPos T w ⊆ begPos T r) :
    rexp T w = r := by
  have hw : w <:+: T := hpre.isInfix.trans hrm.1
  have h1 : rexp T w <+: r := rexp_prefix_of_prefix_rightMax hpre hrm
  have h2 : r.length ≤ (rexp T w).length := by
    have hbeg : begPos T r = begPos T w :=
      Finset.Subset.antisymm (begPos_subset_of_prefix hpre) hsub
    have hrexp_rm := rexp_rightMax hw
    by_contra hlt
    have hlt' : (rexp T w).length < r.length := by omega
    have h_all_same : ∀ c : α, (rexp T w ++ [c]) <:+: T → c = r[(rexp T w).length]'hlt' := by
      intro c hc
      rcases infix_iff_exists_occursAt.mp hc with ⟨j, hj⟩
      have hj' := occursAt_append_singleton_iff.mp hj
      have hjw : j ∈ begPos T w := (begPos_rexp hw) ▸ mem_begPos.mpr hj'.1
      have hjr := mem_begPos.mp (hbeg.symm ▸ hjw)
      have hget : ((T.drop j).take r.length)[(rexp T w).length]'(by
          rw [List.length_take_of_le (by rw [List.length_drop]; have := hjr.1; omega)]
          exact hlt') = r[(rexp T w).length]'hlt' := by simp [hjr.2]
      rw [List.getElem_take, List.getElem_drop] at hget
      exact hj'.2.2.symm.trans hget
    rcases hrexp_rm.2 with h2c | hsuf
    · rcases two_le_card_rightExts_iff.mp h2c with ⟨a, b, hab, ha, hb⟩
      exact hab ((h_all_same a ha).trans (h_all_same b hb).symm)
    · set rw' := rexp T w
      rcases hsuf with ⟨p, hp⟩
      have hlen2 : T.length = p.length + rw'.length := by
        have := congrArg List.length hp; simpa using this.symm
      have hlast_mem : p.length ∈ begPos T rw' := by
        refine mem_begPos.mpr ⟨by omega, ?_⟩
        rw [← hp, List.drop_left, List.take_of_length_le (le_refl _)]
      have hlast_r := mem_begPos.mp (hbeg.symm ▸ (begPos_rexp hw ▸ hlast_mem))
      have := hlast_r.1
      omega
  exact h1.eq_of_length (le_antisymm h1.length_le h2)

/-- **Discrepancy #3 witness (`main.tex` line 867, `lem:position_of_z`)**: for insertion of `b = 1`
at `p = 5` into `T = ababab$` (`[0, 1, 0, 1, 0, 1, 9]`), yielding `T' = abababb$`
(`[0, 1, 0, 1, 0, 1, 1, 9]`), the node `x = abab` (`[0, 1, 0, 1]`) lies in `V₂c` with unique
parent `y = ab` (`[0, 1]`) and suffix link `q = ab` (`[0, 1]`). Their overlap is empty
(`|x| - |q| = 2 = |y|`), so the literal strict inequality `i_q < j_y` (`|x| - |q| < |y|`) fails,
while the repaired bound `a₀ < |x| - |q| ∧ |y| ≤ b₀` holds for `z₀ = b` (`[1]`) at `[1, 2)`. -/
theorem literal_lem_position_of_z_counterexample :
    ∃ (e : SingleEdit ℕ) (x : List ℕ),
      e.orig = [0, 1, 0, 1, 0, 1, 9] ∧
      e.edited = [0, 1, 0, 1, 0, 1, 1, 9] ∧
      x = [0, 1, 0, 1] ∧
      x ∈ e.V2c ∧
      parentOf e.orig x = [0, 1] ∧
      slink e.orig x = [0, 1] ∧
      ¬ (x.length - (slink e.orig x).length < (parentOf e.orig x).length) := by
  let e₀ : SingleEdit ℕ :=
    ⟨[0, 1, 0, 1, 0], [1, 9], .ins 1, 9, by decide, by decide, by decide, by decide, by decide⟩
  refine ⟨e₀, [0, 1, 0, 1], rfl, rfl, rfl, ?_⟩
  suffices h : ∀ (e : SingleEdit ℕ) (x : List ℕ),
      e.orig = [0, 1, 0, 1, 0, 1, 9] →
      e.edited = [0, 1, 0, 1, 0, 1, 1, 9] →
      x = [0, 1, 0, 1] →
      x ∈ e.V2c ∧ parentOf e.orig x = [0, 1] ∧ slink e.orig x = [0, 1] ∧
        ¬ (x.length - (slink e.orig x).length < (parentOf e.orig x).length) from
    h e₀ [0, 1, 0, 1] rfl rfl rfl
  intro e x hT hT' hx_eq
  -- Certify `Maximal` for `x = [0,1,0,1]` and `y = [0,1]` in `T` and `T'`, and `[1]` in `T'`.
  have hx_max_T : Maximal e.orig x := by
    rw [hT, hx_eq]
    refine ⟨⟨⟨[], [0, 1, 9], rfl⟩, Or.inr ⟨[0, 1, 9], rfl⟩⟩,
      ⟨⟨[], [0, 1, 9], rfl⟩, Or.inl (two_le_card_rightExts_iff.mpr
        ⟨0, 9, by decide, ⟨[], [1, 9], rfl⟩, ⟨[0, 1], [], rfl⟩⟩)⟩⟩
  have hx_mr_T : x ∈ maximalRepeatSet e.orig :=
    mem_maximalRepeatSet.mpr ⟨hx_max_T, by rw [hT, hx_eq]; decide⟩
  have hy_max_T : Maximal e.orig [0, 1] := by
    rw [hT]
    refine ⟨⟨⟨[], [0, 1, 0, 1, 9], rfl⟩, Or.inr ⟨[0, 1, 0, 1, 9], rfl⟩⟩,
      ⟨⟨[], [0, 1, 0, 1, 9], rfl⟩, Or.inl (two_le_card_rightExts_iff.mpr
        ⟨0, 9, by decide, ⟨[], [1, 0, 1, 9], rfl⟩, ⟨[0, 1, 0, 1], [], rfl⟩⟩)⟩⟩
  have hy_mr_T : [0, 1] ∈ maximalRepeatSet e.orig :=
    mem_maximalRepeatSet.mpr ⟨hy_max_T, by rw [hT]; decide⟩
  have hx_max_T' : Maximal e.edited x := by
    rw [hT', hx_eq]
    refine ⟨⟨⟨[], [0, 1, 1, 9], rfl⟩, Or.inr ⟨[0, 1, 1, 9], rfl⟩⟩,
      ⟨⟨[], [0, 1, 1, 9], rfl⟩, Or.inl (two_le_card_rightExts_iff.mpr
        ⟨0, 1, by decide, ⟨[], [1, 1, 9], rfl⟩, ⟨[0, 1], [9], rfl⟩⟩)⟩⟩
  have hx_mr_T' : x ∈ maximalRepeatSet e.edited :=
    mem_maximalRepeatSet.mpr ⟨hx_max_T', by rw [hT', hx_eq]; decide⟩
  have hy_max_T' : Maximal e.edited [0, 1] := by
    rw [hT']
    refine ⟨⟨⟨[], [0, 1, 0, 1, 1, 9], rfl⟩, Or.inr ⟨[0, 1, 0, 1, 1, 9], rfl⟩⟩,
      ⟨⟨[], [0, 1, 0, 1, 1, 9], rfl⟩, Or.inl (two_le_card_rightExts_iff.mpr
        ⟨0, 1, by decide, ⟨[], [1, 0, 1, 1, 9], rfl⟩, ⟨[0, 1, 0, 1], [9], rfl⟩⟩)⟩⟩
  have hy_mr_T' : [0, 1] ∈ maximalRepeatSet e.edited :=
    mem_maximalRepeatSet.mpr ⟨hy_max_T', by rw [hT']; decide⟩
  have hb_mr_T' : [1] ∈ maximalRepeatSet e.edited := by
    rw [hT']
    refine mem_maximalRepeatSet.mpr ⟨⟨⟨⟨[0], [0, 1, 0, 1, 1, 9], rfl⟩,
      Or.inl (two_le_card_leftExts_iff.mpr
        ⟨0, 1, by decide, ⟨[], [0, 1, 0, 1, 1, 9], rfl⟩, ⟨[0, 1, 0, 1, 0], [9], rfl⟩⟩)⟩,
      ⟨⟨[0], [0, 1, 0, 1, 1, 9], rfl⟩, Or.inl (two_le_card_rightExts_iff.mpr
        ⟨0, 9, by decide, ⟨[0], [1, 0, 1, 1, 9], rfl⟩, ⟨[0, 1, 0, 1, 0, 1], [], rfl⟩⟩)⟩⟩,
      by decide⟩
  have h1_not_lm_T : ¬ LeftMax e.orig [1] := by
    apply not_leftMax_of_unique_leftChar (c₀ := 0) (by rw [hT]; decide)
    intro c hc; rcases infix_iff_exists_occursAt.mp hc with ⟨k, hk⟩
    have : k ≤ 5 := by have := hk.1; simp [hT] at this; omega
    interval_cases k <;> simp [occursAt_iff, hT] at hk <;> omega
  have h101_not_lm_T : ¬ LeftMax e.orig [1, 0, 1] := by
    apply not_leftMax_of_unique_leftChar (c₀ := 0) (by rw [hT]; decide)
    intro c hc; rcases infix_iff_exists_occursAt.mp hc with ⟨k, hk⟩
    have : k ≤ 3 := by have := hk.1; simp [hT] at this; omega
    interval_cases k <;> simp [occursAt_iff, hT] at hk <;> omega
  have hxne : x ≠ [] := by rw [hx_eq]; decide
  have hxlen : x.length = 4 := by rw [hx_eq]; rfl
  have hsl_x : slinkLen e.orig x = 2 := by
    apply le_antisymm
    · by_contra hgt
      have hmem := mem_maximalSet.mp (drop_slinkLen_mem_maximalSet (T := e.orig) hxne)
      have hlt := slinkLen_lt_length (T := e.orig) hxne
      have h3 : slinkLen e.orig x = 3 := by omega
      rw [h3, hx_eq] at hmem
      exact h101_not_lm_T hmem.1
    · exact le_slinkLen_of_proper_suffix (mem_maximalSet.mpr hy_max_T)
        (by rw [hx_eq]; exact ⟨[0, 1], rfl⟩) (by rw [hx_eq]; decide)
  have hsl_y : slinkLen e.orig [0, 1] = 0 := by
    by_contra hne
    have hmem := mem_maximalSet.mp
      (drop_slinkLen_mem_maximalSet (T := e.orig) (v := [0, 1]) (by decide))
    have hlt := slinkLen_lt_length (T := e.orig) (v := [0, 1]) (by decide)
    have h1 : slinkLen e.orig [0, 1] = 1 := by
      simp only [List.length_cons, List.length_nil] at hlt; omega
    rw [h1] at hmem
    exact h1_not_lm_T hmem.1
  have hrexp_T : rexp e.orig ([0, 1] ++ [0]) = x := by
    apply rexp_eq_of_forced_right (by rw [hx_eq]; exact ⟨[1], rfl⟩) hx_max_T.2
    intro k hk; rw [mem_begPos] at hk ⊢
    have : k ≤ 4 := by have := hk.1; simp [hT] at this; omega
    interval_cases k <;> simp [occursAt_iff, hT, hx_eq] at hk ⊢
  have hrexp_T'_y : rexp e.edited ([0, 1] ++ [0]) = x := by
    apply rexp_eq_of_forced_right (by rw [hx_eq]; exact ⟨[1], rfl⟩) hx_max_T'.2
    intro k hk; rw [mem_begPos] at hk ⊢
    have : k ≤ 5 := by have := hk.1; simp [hT'] at this; omega
    interval_cases k <;> simp [occursAt_iff, hT', hx_eq] at hk ⊢
  have hrexp_T'_b : rexp e.edited ([1] ++ [0]) = [1, 0, 1] := by
    apply rexp_eq_of_forced_right ⟨[1], rfl⟩
      (rightMax_suffix (by rw [hx_eq]; exact ⟨[0], rfl⟩) hx_max_T'.2)
    intro k hk; rw [mem_begPos] at hk ⊢
    have : k ≤ 6 := by have := hk.1; simp [hT'] at this; omega
    interval_cases k <;> simp [occursAt_iff, hT'] at hk ⊢
  have hedge_T : (([0, 1], 0) : List ℕ × ℕ) ∈ inEdges e.orig x := by
    rw [mem_inEdges]
    refine ⟨hy_mr_T, mem_rightExts.mpr (by rw [hT]; exact ⟨[], [1, 0, 1, 9], rfl⟩), ?_⟩
    rw [edgeTarget_eq, hrexp_T, lexp_eq_self hx_max_T.1]
  have hin_T : inEdges e.orig x = {([0, 1], 0)} := by
    apply inEdges_eq_of_covers hx_max_T hxne (by simp [hedge_T])
    intro i hi
    rw [nodeVal_length hxne, hsl_x] at hi
    refine ⟨([0, 1], 0), by simp, i, ?_, ?_⟩
    · rw [edgeSpan_of_ne_nil e.orig (by decide), hsl_y]; simp; omega
    · have hsum := edgeOffset_add_length_rexp hedge_T
      dsimp only at hsum
      rw [hrexp_T] at hsum; omega
  have hx_1 : inDeg e.orig x = 1 := by rw [inDeg_eq_card, hin_T, Finset.card_singleton]
  have hpar : parentOf e.orig x = [0, 1] := parentOf_eq_of_mem_inEdges hx_1 hedge_T
  have hsl_eq : slink e.orig x = [0, 1] := by rw [slink_eq_drop, hsl_x, hx_eq]; rfl
  have hedge_T'_y : (([0, 1], 0) : List ℕ × ℕ) ∈ inEdges e.edited x := by
    rw [mem_inEdges]
    refine ⟨hy_mr_T', mem_rightExts.mpr (by rw [hT']; exact ⟨[], [1, 0, 1, 1, 9], rfl⟩), ?_⟩
    rw [edgeTarget_eq, hrexp_T'_y, lexp_eq_self hx_max_T'.1]
  have hedge_T'_b : (([1], 0) : List ℕ × ℕ) ∈ inEdges e.edited x := by
    rw [mem_inEdges]
    refine ⟨hb_mr_T', mem_rightExts.mpr (by rw [hT']; exact ⟨[0], [1, 0, 1, 1, 9], rfl⟩), ?_⟩
    rw [edgeTarget_eq, hrexp_T'_b]
    have h101_not_lm_T' : ¬ LeftMax e.edited [1, 0, 1] := by
      apply not_leftMax_of_unique_leftChar (c₀ := 0) (by rw [hT']; decide)
      intro c hc; rcases infix_iff_exists_occursAt.mp hc with ⟨k, hk⟩
      have : k ≤ 4 := by have := hk.1; simp [hT'] at this; omega
      interval_cases k <;> simp [occursAt_iff, hT'] at hk <;> omega
    have h101_ed : [1, 0, 1] <:+: e.edited := by rw [hT']; exact ⟨[0], [0, 1, 1, 9], rfl⟩
    have hlexp_suf : lexp e.edited [1, 0, 1] <:+ x :=
      lexp_suffix_of_suffix_leftMax (by rw [hx_eq]; exact ⟨[0], rfl⟩) hx_max_T'.1
    have hlexp_ge : 3 ≤ (lexp e.edited [1, 0, 1]).length := (lexp_suffix h101_ed).length_le
    have hne3 : (lexp e.edited [1, 0, 1]).length ≠ 3 := by
      intro h3
      have heq3 : lexp e.edited [1, 0, 1] = [1, 0, 1] :=
        (lexp_suffix h101_ed).eq_of_length h3.symm |>.symm
      exact h101_not_lm_T' (heq3 ▸ lexp_leftMax h101_ed)
    exact hlexp_suf.eq_of_length (by have := hlexp_suf.length_le; omega)
  have hdeg2 : 2 ≤ inDeg e.edited x := by
    have hsub : ({([0, 1], 0), ([1], 0)} : Finset (List ℕ × ℕ)) ⊆ inEdges e.edited x := by
      intro ed hed
      simp only [Finset.mem_insert, Finset.mem_singleton] at hed
      rcases hed with rfl | rfl <;> assumption
    calc
      2 = ({([0, 1], 0), ([1], 0)} : Finset (List ℕ × ℕ)).card := by decide
      _ ≤ inDeg e.edited x := Finset.card_le_card hsub
  refine ⟨?_, hpar, hsl_eq, by rw [hpar, hsl_eq, hxlen]; decide⟩
  rw [SingleEdit.mem_V2c, SingleEdit.mem_V2, hpar, hsl_eq]
  refine ⟨⟨Finset.mem_filter.mpr ⟨mem_maximalSet.mpr hx_max_T, hx_1⟩, hx_mr_T', hdeg2⟩,
    hy_mr_T', hy_mr_T'⟩

/-- **Discrepancy #4 witness (`main.tex` line 936, `lem:P_q`)**: for deletion of `b = 1` at
`p = 11` from `T = bababababbabab$` (`[1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 9]`), yielding
`T' = bababababbaab$` (`[1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 9]`), the node `x = babab`
(`[1, 0, 1, 0, 1]`) lies in `V₂c(II)` with parent `y = bab` (`[1, 0, 1]`), overlap
`P_q = slink_T(y) = b` (`[1]`), and `z_l = ab` (`[0, 1]`). Here `P_q = b` has NO crossing
occurrence in `T'`, `U*(z_l) = bab = y` is NOT a suffix of `P_q = b`, and
`D_{T'}(U*(z_l)) = 2 < 3 = D_{T'}(z_l)`, while the repaired disjunction
`U*(z_l) <:+ P_q ∨ U*(z_l) = y` holds. -/
theorem literal_lem_P_q_counterexample :
    ∃ (e : SingleEdit ℕ) (x : List ℕ),
      e.orig = [1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 9] ∧
      e.edited = [1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 9] ∧
      x = [1, 0, 1, 0, 1] ∧
      x ∈ e.V2c_II ∧
      parentOf e.orig x = [1, 0, 1] ∧
      slink e.orig (parentOf e.orig x) = [1] ∧
      e.zLast x = [0, 1] ∧
      e.U_star (e.zLast x) = [1, 0, 1] ∧
      e.crossingBegPos (slink e.orig (parentOf e.orig x)) = ∅ ∧
      ¬ (e.U_star (e.zLast x) <:+ slink e.orig (parentOf e.orig x)) ∧
      outDeg e.edited (e.U_star (e.zLast x)) < outDeg e.edited (e.zLast x) := by
  let e₀ : SingleEdit ℕ :=
    ⟨[1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0], [0, 1, 9], .del 1, 9,
      by decide, by decide, by decide, by decide, by decide⟩
  refine ⟨e₀, [1, 0, 1, 0, 1], rfl, rfl, rfl, ?_⟩
  suffices h : ∀ (e : SingleEdit ℕ) (x : List ℕ),
      e.orig = [1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 9] →
      e.edited = [1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 9] →
      e.p = 11 → e.qp = 11 → x = [1, 0, 1, 0, 1] →
      x ∈ e.V2c_II ∧ parentOf e.orig x = [1, 0, 1] ∧
        slink e.orig (parentOf e.orig x) = [1] ∧ e.zLast x = [0, 1] ∧
        e.U_star (e.zLast x) = [1, 0, 1] ∧
        e.crossingBegPos (slink e.orig (parentOf e.orig x)) = ∅ ∧
        ¬ (e.U_star (e.zLast x) <:+ slink e.orig (parentOf e.orig x)) ∧
        outDeg e.edited (e.U_star (e.zLast x)) < outDeg e.edited (e.zLast x) from
    h e₀ [1, 0, 1, 0, 1] rfl rfl rfl rfl rfl
  intro e x hT hT' hep heqp hx_eq
  have hx_max_T : Maximal e.orig x := by
    rw [hT, hx_eq]
    refine ⟨⟨⟨[], [0, 1, 0, 1, 1, 0, 1, 0, 1, 9], rfl⟩,
      Or.inr ⟨[0, 1, 0, 1, 1, 0, 1, 0, 1, 9], rfl⟩⟩,
      ⟨⟨[], [0, 1, 0, 1, 1, 0, 1, 0, 1, 9], rfl⟩, Or.inl (two_le_card_rightExts_iff.mpr
        ⟨0, 1, by decide, ⟨[], [1, 0, 1, 1, 0, 1, 0, 1, 9], rfl⟩,
         ⟨[1, 0, 1, 0], [0, 1, 0, 1, 9], rfl⟩⟩)⟩⟩
  have hy_max_T : Maximal e.orig [1, 0, 1] := by
    rw [hT]
    refine ⟨⟨⟨[], [0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 9], rfl⟩,
      Or.inr ⟨[0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 9], rfl⟩⟩,
      ⟨⟨[], [0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 9], rfl⟩, Or.inl (two_le_card_rightExts_iff.mpr
        ⟨0, 9, by decide, ⟨[], [1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 9], rfl⟩,
         ⟨[1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0], [], rfl⟩⟩)⟩⟩
  have hy_mr_T : [1, 0, 1] ∈ maximalRepeatSet e.orig :=
    mem_maximalRepeatSet.mpr ⟨hy_max_T, by rw [hT]; decide⟩
  have hb_max_T : Maximal e.orig [1] := by
    rw [hT]
    refine ⟨⟨⟨[], [0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 9], rfl⟩,
      Or.inr ⟨[0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 9], rfl⟩⟩,
      ⟨⟨[], [0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 9], rfl⟩, Or.inl (two_le_card_rightExts_iff.mpr
        ⟨0, 1, by decide, ⟨[], [1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 9], rfl⟩,
         ⟨[1, 0, 1, 0, 1, 0, 1, 0], [0, 1, 0, 1, 9], rfl⟩⟩)⟩⟩
  have hx_max_T' : Maximal e.edited x := by
    rw [hT', hx_eq]
    refine ⟨⟨⟨[], [0, 1, 0, 1, 1, 0, 0, 1, 9], rfl⟩,
      Or.inr ⟨[0, 1, 0, 1, 1, 0, 0, 1, 9], rfl⟩⟩,
      ⟨⟨[], [0, 1, 0, 1, 1, 0, 0, 1, 9], rfl⟩, Or.inl (two_le_card_rightExts_iff.mpr
        ⟨0, 1, by decide, ⟨[], [1, 0, 1, 1, 0, 0, 1, 9], rfl⟩,
         ⟨[1, 0, 1, 0], [0, 0, 1, 9], rfl⟩⟩)⟩⟩
  have hx_mr_T' : x ∈ maximalRepeatSet e.edited :=
    mem_maximalRepeatSet.mpr ⟨hx_max_T', by rw [hT', hx_eq]; decide⟩
  have hy_max_T' : Maximal e.edited [1, 0, 1] := by
    rw [hT']
    refine ⟨⟨⟨[], [0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 9], rfl⟩,
      Or.inr ⟨[0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 9], rfl⟩⟩,
      ⟨⟨[], [0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 9], rfl⟩, Or.inl (two_le_card_rightExts_iff.mpr
        ⟨0, 1, by decide, ⟨[], [1, 0, 1, 0, 1, 1, 0, 0, 1, 9], rfl⟩,
         ⟨[1, 0, 1, 0, 1, 0], [0, 0, 1, 9], rfl⟩⟩)⟩⟩
  have hy_mr_T' : [1, 0, 1] ∈ maximalRepeatSet e.edited :=
    mem_maximalRepeatSet.mpr ⟨hy_max_T', by rw [hT']; decide⟩
  have h01_max_T' : Maximal e.edited [0, 1] := by
    rw [hT']
    refine ⟨⟨⟨[1], [0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 9], rfl⟩,
      Or.inl (two_le_card_leftExts_iff.mpr
        ⟨1, 0, by decide, ⟨[], [0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 9], rfl⟩,
         ⟨[1, 0, 1, 0, 1, 0, 1, 0, 1, 1], [9], rfl⟩⟩)⟩,
      ⟨⟨[1], [0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 9], rfl⟩, Or.inl (two_le_card_rightExts_iff.mpr
        ⟨0, 9, by decide, ⟨[1], [1, 0, 1, 0, 1, 1, 0, 0, 1, 9], rfl⟩,
         ⟨[1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0], [], rfl⟩⟩)⟩⟩
  have h01_mr_T' : [0, 1] ∈ maximalRepeatSet e.edited :=
    mem_maximalRepeatSet.mpr ⟨h01_max_T', by rw [hT']; decide⟩
  have hb_max_T' : Maximal e.edited [1] := by
    rw [hT']
    refine ⟨⟨⟨[], [0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 9], rfl⟩,
      Or.inr ⟨[0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 9], rfl⟩⟩,
      ⟨⟨[], [0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 9], rfl⟩, Or.inl (two_le_card_rightExts_iff.mpr
        ⟨0, 1, by decide, ⟨[], [1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 9], rfl⟩,
         ⟨[1, 0, 1, 0, 1, 0, 1, 0], [0, 0, 1, 9], rfl⟩⟩)⟩⟩
  have h0101_not_lm_T : ¬ LeftMax e.orig [0, 1, 0, 1] := by
    apply not_leftMax_of_unique_leftChar (c₀ := 1) (by rw [hT]; decide)
    intro c hc; rcases infix_iff_exists_occursAt.mp hc with ⟨k, hk⟩
    have : k ≤ 10 := by have := hk.1; simp [hT] at this; omega
    interval_cases k <;> simp [occursAt_iff, hT] at hk <;> omega
  have h01_not_lm_T : ¬ LeftMax e.orig [0, 1] := by
    apply not_leftMax_of_unique_leftChar (c₀ := 1) (by rw [hT]; decide)
    intro c hc; rcases infix_iff_exists_occursAt.mp hc with ⟨k, hk⟩
    have : k ≤ 12 := by have := hk.1; simp [hT] at this; omega
    interval_cases k <;> simp [occursAt_iff, hT] at hk <;> omega
  have h0101_not_lm_T' : ¬ LeftMax e.edited [0, 1, 0, 1] := by
    apply not_leftMax_of_unique_leftChar (c₀ := 1) (by rw [hT']; decide)
    intro c hc; rcases infix_iff_exists_occursAt.mp hc with ⟨k, hk⟩
    have : k ≤ 9 := by have := hk.1; simp [hT'] at this; omega
    interval_cases k <;> simp [occursAt_iff, hT'] at hk <;> omega
  have hxne : x ≠ [] := by rw [hx_eq]; decide
  have hxlen : x.length = 5 := by rw [hx_eq]; rfl
  have hsl_x_T : slinkLen e.orig x = 3 := by
    apply le_antisymm
    · by_contra hgt
      have hmem := mem_maximalSet.mp (drop_slinkLen_mem_maximalSet (T := e.orig) hxne)
      have hlt := slinkLen_lt_length (T := e.orig) hxne
      have h4 : slinkLen e.orig x = 4 := by omega
      rw [h4, hx_eq] at hmem; exact h0101_not_lm_T hmem.1
    · exact le_slinkLen_of_proper_suffix (mem_maximalSet.mpr hy_max_T)
        (by rw [hx_eq]; exact ⟨[1, 0], rfl⟩) (by rw [hx_eq]; decide)
  have hsl_y_T : slinkLen e.orig [1, 0, 1] = 1 := by
    apply le_antisymm
    · by_contra hgt
      have hmem := mem_maximalSet.mp
        (drop_slinkLen_mem_maximalSet (T := e.orig) (v := [1, 0, 1]) (by decide))
      have hlt := slinkLen_lt_length (T := e.orig) (v := [1, 0, 1]) (by decide)
      have h2 : slinkLen e.orig [1, 0, 1] = 2 := by
        simp only [List.length_cons, List.length_nil] at hlt; omega
      rw [h2] at hmem; exact h01_not_lm_T hmem.1
    · exact le_slinkLen_of_proper_suffix (mem_maximalSet.mpr hb_max_T) ⟨[1, 0], rfl⟩ (by decide)
  have hsl_x_T' : slinkLen e.edited x = 3 := by
    apply le_antisymm
    · by_contra hgt
      have hmem := mem_maximalSet.mp (drop_slinkLen_mem_maximalSet (T := e.edited) hxne)
      have hlt := slinkLen_lt_length (T := e.edited) hxne
      have h4 : slinkLen e.edited x = 4 := by omega
      rw [h4, hx_eq] at hmem; exact h0101_not_lm_T' hmem.1
    · exact le_slinkLen_of_proper_suffix (mem_maximalSet.mpr hy_max_T')
        (by rw [hx_eq]; exact ⟨[1, 0], rfl⟩) (by rw [hx_eq]; decide)
  have hsl_y_T' : slinkLen e.edited [1, 0, 1] = 2 := by
    have hlt := slinkLen_lt_length (T := e.edited) (v := [1, 0, 1]) (by decide)
    have hge := le_slinkLen_of_proper_suffix (T := e.edited) (v := [1, 0, 1])
      (mem_maximalSet.mpr h01_max_T') ⟨[1], rfl⟩ (by decide)
    simp only [List.length_cons, List.length_nil] at hlt hge; omega
  have hsl_01_T' : slinkLen e.edited [0, 1] = 1 := by
    have hlt := slinkLen_lt_length (T := e.edited) (v := [0, 1]) (by decide)
    have hge := le_slinkLen_of_proper_suffix (T := e.edited) (v := [0, 1])
      (mem_maximalSet.mpr hb_max_T') ⟨[0], rfl⟩ (by decide)
    simp only [List.length_cons, List.length_nil] at hlt hge; omega
  have hrexp_T : rexp e.orig ([1, 0, 1] ++ [0]) = x := by
    apply rexp_eq_of_forced_right (by rw [hx_eq]; exact ⟨[1], rfl⟩) hx_max_T.2
    intro k hk; rw [mem_begPos] at hk ⊢
    have : k ≤ 11 := by have := hk.1; simp [hT] at this; omega
    interval_cases k <;> simp [occursAt_iff, hT, hx_eq] at hk ⊢
  have hrexp_T'_y : rexp e.edited ([1, 0, 1] ++ [0]) = x := by
    apply rexp_eq_of_forced_right (by rw [hx_eq]; exact ⟨[1], rfl⟩) hx_max_T'.2
    intro k hk; rw [mem_begPos] at hk ⊢
    have : k ≤ 10 := by have := hk.1; simp [hT'] at this; omega
    interval_cases k <;> simp [occursAt_iff, hT', hx_eq] at hk ⊢
  have hrexp_T'_01 : rexp e.edited ([0, 1] ++ [0]) = [0, 1, 0, 1] := by
    apply rexp_eq_of_forced_right ⟨[1], rfl⟩
      (rightMax_suffix (by rw [hx_eq]; exact ⟨[1], rfl⟩) hx_max_T'.2)
    intro k hk; rw [mem_begPos] at hk ⊢
    have : k ≤ 11 := by have := hk.1; simp [hT'] at this; omega
    interval_cases k <;> simp [occursAt_iff, hT'] at hk ⊢
  have hedge_T : (([1, 0, 1], 0) : List ℕ × ℕ) ∈ inEdges e.orig x := by
    rw [mem_inEdges]
    refine ⟨hy_mr_T, mem_rightExts.mpr
      (by rw [hT]; exact ⟨[], [1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 9], rfl⟩), ?_⟩
    rw [edgeTarget_eq, hrexp_T, lexp_eq_self hx_max_T.1]
  have hin_T : inEdges e.orig x = {([1, 0, 1], 0)} := by
    apply inEdges_eq_of_covers hx_max_T hxne (by simp [hedge_T])
    intro i hi
    rw [nodeVal_length hxne, hsl_x_T] at hi
    refine ⟨([1, 0, 1], 0), by simp, i, ?_, ?_⟩
    · rw [edgeSpan_of_ne_nil e.orig (by decide), hsl_y_T]; simp; omega
    · have hsum := edgeOffset_add_length_rexp hedge_T
      dsimp only at hsum
      rw [hrexp_T] at hsum; omega
  have hx_1 : inDeg e.orig x = 1 := by rw [inDeg_eq_card, hin_T, Finset.card_singleton]
  have hpar : parentOf e.orig x = [1, 0, 1] := parentOf_eq_of_mem_inEdges hx_1 hedge_T
  have hsl_x_eq : slink e.orig x = [1, 0, 1] := by rw [slink_eq_drop, hsl_x_T, hx_eq]; rfl
  have hpq : slink e.orig [1, 0, 1] = [1] := by simp [slink_eq_drop, hsl_y_T]
  have hedge_T'_y : (([1, 0, 1], 0) : List ℕ × ℕ) ∈ inEdges e.edited x := by
    rw [mem_inEdges]
    refine ⟨hy_mr_T', mem_rightExts.mpr
      (by rw [hT']; exact ⟨[], [1, 0, 1, 0, 1, 1, 0, 0, 1, 9], rfl⟩), ?_⟩
    rw [edgeTarget_eq, hrexp_T'_y, lexp_eq_self hx_max_T'.1]
  have hedge_T'_01 : (([0, 1], 0) : List ℕ × ℕ) ∈ inEdges e.edited x := by
    rw [mem_inEdges]
    refine ⟨h01_mr_T', mem_rightExts.mpr
      (by rw [hT']; exact ⟨[1], [1, 0, 1, 0, 1, 1, 0, 0, 1, 9], rfl⟩), ?_⟩
    rw [edgeTarget_eq, hrexp_T'_01]
    have h0101_ed : [0, 1, 0, 1] <:+: e.edited := by
      rw [hT']; exact ⟨[1], [0, 1, 0, 1, 1, 0, 0, 1, 9], rfl⟩
    have hlexp_suf : lexp e.edited [0, 1, 0, 1] <:+ x :=
      lexp_suffix_of_suffix_leftMax (by rw [hx_eq]; exact ⟨[1], rfl⟩) hx_max_T'.1
    have hge4 : 4 ≤ (lexp e.edited [0, 1, 0, 1]).length := (lexp_suffix h0101_ed).length_le
    have hne4 : (lexp e.edited [0, 1, 0, 1]).length ≠ 4 := by
      intro h4
      have heq4 : lexp e.edited [0, 1, 0, 1] = [0, 1, 0, 1] :=
        (lexp_suffix h0101_ed).eq_of_length h4.symm |>.symm
      exact h0101_not_lm_T' (heq4 ▸ lexp_leftMax h0101_ed)
    exact hlexp_suf.eq_of_length (by have := hlexp_suf.length_le; omega)
  have hx_in_ed : inEdges e.edited x = {([1, 0, 1], 0), ([0, 1], 0)} := by
    apply inEdges_eq_of_covers hx_max_T' hxne
    · intro ed hed
      simp only [Finset.mem_insert, Finset.mem_singleton] at hed
      rcases hed with rfl | rfl <;> assumption
    · intro i hi
      rw [nodeVal_length hxne, hsl_x_T'] at hi
      have hi2 : i < 2 := by omega
      interval_cases i
      · refine ⟨([1, 0, 1], 0), by simp, 0, ?_, ?_⟩
        · rw [edgeSpan_of_ne_nil e.edited (by decide), hsl_y_T']; decide
        · have hsum := edgeOffset_add_length_rexp hedge_T'_y
          dsimp only at hsum
          rw [hrexp_T'_y] at hsum; omega
      · refine ⟨([0, 1], 0), by simp, 0, ?_, ?_⟩
        · rw [edgeSpan_of_ne_nil e.edited (by decide), hsl_01_T']; decide
        · have hsum := edgeOffset_add_length_rexp hedge_T'_01
          dsimp only at hsum
          rw [hrexp_T'_01] at hsum; simp only [hxlen, List.length_cons, List.length_nil] at hsum
          omega
  have hne_ed : (inEdges e.edited x).Nonempty := ⟨([0, 1], 0), hedge_T'_01⟩
  have hbest : bestInEdge e.edited x hne_ed = ([0, 1], 0) := by
    apply bestInEdge_eq_of_beats hne_ed hedge_T'_01
    intro e' he' hne'
    rw [hx_in_ed, Finset.mem_insert, Finset.mem_singleton] at he'
    rcases he' with rfl | rfl
    · right
      have h1 := edgeOffset_add_length_rexp hedge_T'_y
      have h2 := edgeOffset_add_length_rexp hedge_T'_01
      dsimp only at h1 h2
      rw [hrexp_T'_y] at h1
      rw [hrexp_T'_01] at h2
      simp only [hxlen, List.length_cons, List.length_nil] at h1 h2 ⊢
      exact ⟨by omega, by omega⟩
    · exact absurd rfl hne'
  have hzlast : e.zLast x = [0, 1] := by
    have hstop : (bestInEdge e.edited x hne_ed).1 <:+ parentOf e.orig x ∨
        inDeg e.edited (bestInEdge e.edited x hne_ed).1 ≤ 1 := by
      left; rw [hbest, hpar]; exact ⟨[1], rfl⟩
    rw [e.zLast_eq_of_stop hne_ed hstop, hbest]
  have hUstar : e.U_star [0, 1] = [1, 0, 1] := by
    have hln_s : (begPos e.edited [0, 1]).filter (e.IsLeftNew [0, 1]) = {11} := by
      ext k
      simp only [Finset.mem_filter, mem_begPos, Finset.mem_singleton]
      constructor
      · rintro ⟨hk, hln⟩
        have hkle : k ≤ 12 := by have := hk.1; simp [hT'] at this; omega
        rcases hln.2 with ⟨rfl, _⟩ | ⟨hkpos, hklt, hnot⟩
        · simp [occursAt_iff, hT'] at hk
        · interval_cases k
          · exfalso; apply hnot
            rw [show e.edited[1 - 1]'hklt = 1 by simp [hT'], hT]; decide
          · simp [occursAt_iff, hT'] at hk
          · exfalso; apply hnot
            rw [show e.edited[3 - 1]'hklt = 1 by simp [hT'], hT]; decide
          · simp [occursAt_iff, hT'] at hk
          · exfalso; apply hnot
            rw [show e.edited[5 - 1]'hklt = 1 by simp [hT'], hT]; decide
          · simp [occursAt_iff, hT'] at hk
          · exfalso; apply hnot
            rw [show e.edited[7 - 1]'hklt = 1 by simp [hT'], hT]; decide
          · simp [occursAt_iff, hT'] at hk
          · simp [occursAt_iff, hT'] at hk
          · simp [occursAt_iff, hT'] at hk
          · rfl
          · simp [occursAt_iff, hT'] at hk
      · rintro rfl
        have hocc11 : OccursAt e.edited [0, 1] 11 := by simp [occursAt_iff, hT']
        have hlt10 : 11 - 1 < e.edited.length := by simp [hT']
        refine ⟨hocc11, hocc11, Or.inr ⟨by omega, hlt10, ?_⟩⟩
        rw [show e.edited[11 - 1]'hlt10 = 0 by simp [hT'], hT]; decide
    have hln : e.leftNewPos [0, 1] = 11 := e.leftNewPos_eq_of_singleton hln_s
    have hrp : e.rightPartStar [0, 1] = [0, 1] := by
      rw [SingleEdit.rightPartStar_eq, hln, SingleEdit.rightPart_eq, heqp, hT']; decide
    rw [SingleEdit.U_star_eq, hrp]
    have h01_orig : [0, 1] <:+: e.orig := by
      rw [hT]; exact ⟨[1], [0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 9], rfl⟩
    have hlexp_suf : lexp e.orig [0, 1] <:+ [1, 0, 1] :=
      lexp_suffix_of_suffix_leftMax ⟨[1], rfl⟩ hy_max_T.1
    have hge2 : 2 ≤ (lexp e.orig [0, 1]).length := (lexp_suffix h01_orig).length_le
    have hne2 : (lexp e.orig [0, 1]).length ≠ 2 := by
      intro h2
      have heq2 : lexp e.orig [0, 1] = [0, 1] := (lexp_suffix h01_orig).eq_of_length h2.symm |>.symm
      exact h01_not_lm_T (heq2 ▸ lexp_leftMax h01_orig)
    exact hlexp_suf.eq_of_length (by have := hlexp_suf.length_le; simp at this ⊢; omega)
  have hdeg2_ed : 2 ≤ inDeg e.edited x := by rw [inDeg_eq_card, hx_in_ed]; decide
  have hcr_pq : e.crossingBegPos [1] = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro k hk
    simp only [SingleEdit.mem_crossingBegPos, mem_begPos, SingleEdit.isCrossing_iff,
      hep, heqp] at hk
    have hle1 : k ≤ 11 := hk.2.1
    have hge1 : 10 ≤ k := by have := hk.2.2; simp at this; omega
    interval_cases k <;> simp [occursAt_iff, hT'] at hk
  have hout_lt : outDeg e.edited [1, 0, 1] < outDeg e.edited [0, 1] := by
    rw [outDeg_eq_card, outDeg_eq_card, hT']; decide
  refine ⟨?_, hpar, by rw [hpar]; exact hpq, hzlast, by rw [hzlast]; exact hUstar,
    by rw [hpar, hpq]; exact hcr_pq, by rw [hzlast, hUstar, hpar, hpq]; decide,
    by rw [hzlast, hUstar]; exact hout_lt⟩
  rw [SingleEdit.V2c_II, Finset.mem_filter, SingleEdit.mem_V2c, SingleEdit.mem_V2, hpar, hsl_x_eq,
    hzlast]
  exact ⟨⟨⟨Finset.mem_filter.mpr ⟨mem_maximalSet.mpr hx_max_T, hx_1⟩, hx_mr_T', hdeg2_ed⟩,
    hy_mr_T', hy_mr_T'⟩, ⟨[1], rfl⟩⟩

end

end Papers.arxiv_2503_02415
