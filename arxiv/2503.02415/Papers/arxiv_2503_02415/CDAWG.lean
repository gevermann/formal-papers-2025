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

public import Papers.arxiv_2503_02415.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# CDAWG Structural Facts and Incoming-Edge Interval Decomposition

This module formalizes the CDAWG structural facts in Section 1.2 of Fujimaru and Inenaga
(*On the sensitivity of CDAWG-grammars*, `arXiv:2503.02415`), together with the incoming-edge
interval partition needed to construct the CDAWG-grammar.

## Main definitions
* `slinkLen`: length of the longest proper suffix of `v` in `M(T)`.
* `nodeVal`: the substring `v.take (|v| - slinkLen T v)` represented by node `v` in the
  CDAWG-grammar.
* `edgeOffset`, `edgeSpan`, `edgeChunk`: offset, length, and substring contribution of each
  incoming edge `(u, a) ∈ inEdges T v` inside `nodeVal T v`.

## Main results
* `fact_outdegree` (Fact 1): every maximal repeat `x ∈ MR(T)` has `outDeg T x ≥ 2`.
* `two_mul_card_maximalRepeat_le_cdawgSize`: `2 * |MR(T)| ≤ e(T)`.
* `two_le_inDeg_self`: the sink `T` has in-degree at least `2`.
* `exists_unique_inEdge_covering`: incoming edges of every non-source node `v ∈ M(T) \ {[]}`
  bijectively partition the positions of `nodeVal T v`.
-/

namespace Papers.arxiv_2503_02415

public section

universe u
variable {α : Type u}

/-! ## Unique End-Marker Properties and Fact 1 -/

namespace HasUniqueEndMarker

theorem length_ge_two {T : List α} {d : α} (hT : HasUniqueEndMarker T d) :
    2 ≤ T.length := by
  rcases hT with ⟨w, hwne, _, rfl⟩
  have h1 : 1 ≤ w.length := List.length_pos_of_ne_nil hwne
  simp only [List.length_append, List.length_singleton]
  omega

theorem ne_nil {T : List α} {d : α} (hT : HasUniqueEndMarker T d) : T ≠ [] := by
  have := hT.length_ge_two
  intro h; simp [h] at this

theorem getElem_eq_endMarker_iff {T : List α} {d : α} (hT : HasUniqueEndMarker T d)
    {i : ℕ} (hi : i < T.length) :
    T[i] = d ↔ i = T.length - 1 := by
  rcases hT with ⟨w, _, hdw, rfl⟩
  simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel] at hi ⊢
  by_cases hlt : i < w.length
  · rw [List.getElem_append_left hlt]
    constructor
    · intro h
      exact absurd (h ▸ List.getElem_mem hlt) hdw
    · intro h; omega
  · have heq : i = w.length := by omega
    subst heq
    rw [List.getElem_append_right (le_refl _)]
    simp

theorem endMarker_mem_of_suffix_ne_nil {T x : List α} {d : α} (hT : HasUniqueEndMarker T d)
    (hxne : x ≠ []) (hsuf : x <:+ T) : d ∈ x := by
  rcases hT with ⟨w, _, _, rfl⟩
  rcases hsuf with ⟨p, hp⟩
  have hlast : (p ++ x).getLast? = (w ++ [d]).getLast? := congrArg List.getLast? hp
  rw [List.getLast?_append_of_ne_nil _ hxne,
    List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
    List.getLast?_singleton, List.getLast?_eq_some_getLast hxne] at hlast
  have hgd : x.getLast hxne = d := Option.some.inj hlast
  exact hgd ▸ List.getLast_mem hxne

theorem suffix_of_endMarker_mem {T x : List α} {d : α} (hT : HasUniqueEndMarker T d)
    (hx : x <:+: T) (hd : d ∈ x) : x <:+ T := by
  rcases infix_iff_exists_occursAt.mp hx with ⟨j, hle, htake⟩
  rcases List.mem_iff_getElem.mp hd with ⟨t, ht, hxt⟩
  have hjt : j + t < T.length := by omega
  have hTjt : T[j + t] = d := by
    have h1 : ((T.drop j).take x.length)[t]'(by simp [ht]; omega) = x[t] := by
      simp [htake]
    rw [List.getElem_take, List.getElem_drop] at h1
    exact h1.trans hxt
  have hpos : j + t = T.length - 1 := (hT.getElem_eq_endMarker_iff hjt).mp hTjt
  have hjeq : j + x.length = T.length := by omega
  refine ⟨T.take j, ?_⟩
  calc
    T.take j ++ x = T.take j ++ (T.drop j).take x.length := by rw [htake]
    _ = T.take j ++ T.drop j := by
      rw [List.take_of_length_le (l := T.drop j) (by simp only [List.length_drop]; omega)]
    _ = T := List.take_append_drop j T

theorem occursAt_eq_of_endMarker_mem {T x : List α} {d : α} (hT : HasUniqueEndMarker T d)
    (hd : d ∈ x) {j : ℕ} (hj : OccursAt T x j) :
    j = T.length - x.length := by
  rcases List.mem_iff_getElem.mp hd with ⟨t, ht, hxt⟩
  have hjt : j + t < T.length := by have := hj.1; omega
  have hTjt : T[j + t] = d := by
    have h1 : ((T.drop j).take x.length)[t]'(by simp [ht]; have := hj.1; omega) = x[t] := by
      simp [hj.2]
    rw [List.getElem_take, List.getElem_drop] at h1
    exact h1.trans hxt
  have hpos : j + t = T.length - 1 := (hT.getElem_eq_endMarker_iff hjt).mp hTjt
  have hle := hj.1
  omega

theorem not_mem_maximalRepeat [DecidableEq α] {T x : List α} {d : α}
    (hT : HasUniqueEndMarker T d) (hx : x ∈ maximalRepeatSet T) : d ∉ x := by
  rw [mem_maximalRepeatSet] at hx
  rcases hx with ⟨⟨hlm, _⟩, hne⟩
  intro hd
  rcases hlm.2 with h2 | hpre
  · rw [two_le_card_leftExts_iff] at h2
    rcases h2 with ⟨a, b, hab, ha, hb⟩
    rcases infix_iff_exists_occursAt.mp ha with ⟨ja, hja⟩
    rcases infix_iff_exists_occursAt.mp hb with ⟨jb, hjb⟩
    have ha' := occursAt_cons_iff.mp hja
    have hb' := occursAt_cons_iff.mp hjb
    have hja_eq : ja + 1 = T.length - x.length := hT.occursAt_eq_of_endMarker_mem hd ha'.1
    have hjb_eq : jb + 1 = T.length - x.length := hT.occursAt_eq_of_endMarker_mem hd hb'.1
    have hjeq : ja = jb := by omega
    subst hjeq
    exact hab (ha'.2.2.symm.trans hb'.2.2)
  · have hlen : x.length = T.length := by
      have h0 : OccursAt T x 0 := occursAt_iff_exists.mpr ⟨[], T.drop x.length, by
        rcases hpre with ⟨s, hs⟩
        have hdrop : T.drop x.length = s := by rw [← hs, List.drop_left]
        simpa [hdrop] using hs.symm, rfl⟩
      have h0eq := hT.occursAt_eq_of_endMarker_mem hd h0
      have hle := h0.1
      omega
    exact hne (hpre.eq_of_length hlen)

end HasUniqueEndMarker

/-- **Fact 1** (`fact:outdegree`): If `T` terminates with a unique end-marker `$`, every maximal
repeat `x ∈ MR(T)` has out-degree `D_T(x) ≥ 2` in `CDAWG(T)`. -/
theorem fact_outdegree [DecidableEq α] {T : List α} {d : α}
    (hT : HasUniqueEndMarker T d) {x : List α} (hx : x ∈ maximalRepeatSet T) :
    2 ≤ outDeg T x := by
  have hx' := mem_maximalRepeatSet.mp hx
  have hnd : d ∉ x := hT.not_mem_maximalRepeat hx
  by_cases hx0 : x = []
  · subst hx0
    rcases hT with ⟨w, hwne, hdw, rfl⟩
    cases w with
    | nil => exact absurd rfl hwne
    | cons c cs =>
      rw [outDeg_eq_card, two_le_card_rightExts_iff]
      refine ⟨c, d, fun heq => hdw (heq ▸ List.mem_cons_self), ?_, ?_⟩
      · exact ⟨[], cs ++ [d], by simp⟩
      · exact ⟨c :: cs, [], by simp⟩
  · rcases hx'.1.2.2 with h2 | hsuf
    · exact h2
    · exact absurd (hT.endMarker_mem_of_suffix_ne_nil hx0 hsuf) hnd

theorem outDeg_self_eq_zero [DecidableEq α] (T : List α) : outDeg T T = 0 := by
  rw [outDeg_eq_card, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  rw [mem_rightExts] at ha
  have hle := ha.length_le
  simp only [List.length_append, List.length_singleton] at hle
  omega

theorem mem_cdawgEdges [DecidableEq α] {T : List α} {e : List α × α} :
    e ∈ cdawgEdges T ↔ e.1 ∈ maximalRepeatSet T ∧ e.2 ∈ rightExts T e.1 := by
  rw [cdawgEdges_eq_filter, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product,
    mem_rightExts]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩
    exact ⟨h1, h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, List.mem_toFinset.mpr (h2.subset (by simp))⟩, h2⟩

theorem cdawgSize_eq_sum_outDeg [DecidableEq α] (T : List α) :
    cdawgSize T = ∑ x ∈ maximalRepeatSet T, outDeg T x := by
  rw [cdawgSize_eq_card]
  have hmaps : ∀ e ∈ cdawgEdges T, e.1 ∈ maximalRepeatSet T := fun e he => (mem_cdawgEdges.mp he).1
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [outDeg_eq_card]
  refine Finset.card_bij (fun e _ => e.2)
    (fun e he => ?_) (fun e₁ he₁ e₂ he₂ h => ?_) (fun a ha => ?_)
  · simp only [Finset.mem_filter, mem_cdawgEdges] at he
    rw [← he.2]
    exact he.1.2
  · simp only [Finset.mem_filter] at he₁ he₂
    exact Prod.ext (he₁.2.trans he₂.2.symm) h
  · exact ⟨(x, a), Finset.mem_filter.mpr ⟨mem_cdawgEdges.mpr ⟨hx, ha⟩, rfl⟩, rfl⟩

theorem two_mul_card_maximalRepeat_le_cdawgSize [DecidableEq α] {T : List α} {d : α}
    (hT : HasUniqueEndMarker T d) :
    2 * (maximalRepeatSet T).card ≤ cdawgSize T := by
  rw [cdawgSize_eq_sum_outDeg]
  calc
    2 * (maximalRepeatSet T).card = ∑ _x ∈ maximalRepeatSet T, 2 := by
      simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ maximalRepeatSet T, outDeg T x :=
      Finset.sum_le_sum fun x hx => fact_outdegree hT hx

theorem length_lt_edgeTarget [DecidableEq α] {T u : List α} {a : α}
    (hua : (u ++ [a]) <:+: T) : u.length < (edgeTarget T u a).length := by
  have h1 : (u ++ [a]).length ≤ (rexp T (u ++ [a])).length := (rexp_prefix hua).length_le
  have h2 : (rexp T (u ++ [a])).length ≤ (edgeTarget T u a).length :=
    (lexp_suffix (rexp_rightMax hua).1).length_le
  simp only [List.length_append, List.length_singleton] at h1
  omega

theorem mem_inEdges [DecidableEq α] {T v : List α} {e : List α × α} :
    e ∈ inEdges T v ↔
      e.1 ∈ maximalRepeatSet T ∧ e.2 ∈ rightExts T e.1 ∧ edgeTarget T e.1 e.2 = v := by
  simp only [inEdges_eq_filter, Finset.mem_filter, mem_cdawgEdges, and_assoc]

theorem inDeg_nil_eq_zero [DecidableEq α] (T : List α) : inDeg T [] = 0 := by
  rw [inDeg_eq_card, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he
  rw [mem_inEdges] at he
  have hlt := length_lt_edgeTarget (mem_rightExts.mp he.2.1)
  rw [he.2.2] at hlt
  simp at hlt

theorem cdawgSize_eq_sum_inDeg [DecidableEq α] (T : List α) :
    cdawgSize T = ∑ v ∈ maximalSet T, inDeg T v := by
  rw [cdawgSize_eq_card]
  have hmaps : ∀ e ∈ cdawgEdges T, edgeTarget T e.1 e.2 ∈ maximalSet T := by
    intro e he
    rw [mem_cdawgEdges] at he
    exact mem_maximalSet.mpr (edgeTarget_maximal (mem_rightExts.mp he.2))
  have hpart := Finset.card_eq_sum_card_fiberwise hmaps
  rw [hpart]
  refine Finset.sum_congr rfl fun _ _ => rfl

theorem two_le_inDeg_self [DecidableEq α] {T : List α} {d : α}
    (hT : HasUniqueEndMarker T d) : 2 ≤ inDeg T T := by
  have hnil_mr : [] ∈ maximalRepeatSet T :=
    mem_maximalRepeatSet.mpr (maximalRepeat_nil hT.ne_nil)
  have hd_sub : [d] <:+: T := by
    rcases hT with ⟨w, _, _, rfl⟩
    exact ⟨w, [], by simp⟩
  have hedge1 : ([], d) ∈ inEdges T T := by
    rw [mem_inEdges]
    refine ⟨hnil_mr, mem_rightExts.mpr hd_sub, ?_⟩
    have hr_sub : (rexp T [d]) <:+: T := (rexp_rightMax hd_sub).1
    have hd_r : d ∈ rexp T [d] := (rexp_prefix hd_sub).subset (by simp)
    have hlt_max : Maximal T (edgeTarget T [] d) := edgeTarget_maximal hd_sub
    have hd_t : d ∈ edgeTarget T [] d := (lexp_suffix hr_sub).subset hd_r
    by_contra hne
    exact hT.not_mem_maximalRepeat (mem_maximalRepeatSet.mpr ⟨hlt_max, hne⟩) hd_t
  let prefs := (maximalRepeatSet T).filter (· <+: T)
  have hprefs_ne : prefs.Nonempty := ⟨[], Finset.mem_filter.mpr ⟨hnil_mr, List.nil_prefix⟩⟩
  obtain ⟨u, hu_mem, hu_max⟩ := Finset.exists_max_image prefs List.length hprefs_ne
  have hu_mr : u ∈ maximalRepeatSet T := (Finset.mem_filter.mp hu_mem).1
  have hu_pre : u <+: T := (Finset.mem_filter.mp hu_mem).2
  have hu_ne_T : u ≠ T := (mem_maximalRepeatSet.mp hu_mr).2
  have hu_lt : u.length < T.length := by
    have hle := hu_pre.length_le
    by_contra hge
    exact hu_ne_T (hu_pre.eq_of_length (by omega))
  let a : α := T[u.length]'hu_lt
  have hua_pre : (u ++ [a]) <+: T := by
    have h1 : T.take (u.length + 1) = T.take u.length ++ [T[u.length]'hu_lt] :=
      List.take_succ_eq_append_getElem hu_lt
    have h2 : T.take u.length = u := by
      rcases hu_pre with ⟨s, rfl⟩
      simp
    rw [h2] at h1
    rw [← h1]
    exact List.take_prefix _ T
  have hr_pre : rexp T (u ++ [a]) <+: T :=
    rexp_prefix_of_prefix_rightMax hua_pre (maximal_self T).2
  have hr_max : Maximal T (rexp T (u ++ [a])) :=
    ⟨⟨hr_pre.isInfix, Or.inr hr_pre⟩, rexp_rightMax hua_pre.isInfix⟩
  have hr_eq_T : rexp T (u ++ [a]) = T := by
    by_contra hne
    have hmem : rexp T (u ++ [a]) ∈ prefs :=
      Finset.mem_filter.mpr ⟨mem_maximalRepeatSet.mpr ⟨hr_max, hne⟩, hr_pre⟩
    have hle := hu_max _ hmem
    have hlt : u.length < (rexp T (u ++ [a])).length := by
      have h1 := (rexp_prefix hua_pre.isInfix).length_le
      simp only [List.length_append, List.length_singleton] at h1
      omega
    omega
  have hedge2 : (u, a) ∈ inEdges T T := by
    rw [mem_inEdges]
    refine ⟨hu_mr, mem_rightExts.mpr hua_pre.isInfix, ?_⟩
    rw [edgeTarget_eq, hr_eq_T, lexp_eq_self (maximal_self T).1]
  have hne_edges : (u, a) ≠ ([], d) := by
    intro h
    have hu0 : u = [] := (Prod.mk.inj h).1
    have had : a = d := (Prod.mk.inj h).2
    have hpos : u.length = T.length - 1 := (hT.getElem_eq_endMarker_iff hu_lt).mp had
    have hge2 := hT.length_ge_two
    simp only [hu0, List.length_nil] at hpos
    omega
  have hsub : ({(u, a), ([], d)} : Finset _) ⊆ inEdges T T := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact hedge2
    · exact hedge1
  calc
    2 = ({(u, a), ([], d)} : Finset _).card := (Finset.card_pair hne_edges).symm
    _ ≤ inDeg T T := Finset.card_le_card hsub

/-! ## Suffix-Link Length, Node Values, and Incoming-Edge Interval Partition -/

/-- Length of the longest proper suffix of `v` that belongs to `M(T)` (the CDAWG suffix-link
length of `v`). -/
def slinkLen [DecidableEq α] (T v : List α) : ℕ :=
  ((maximalSet T).filter fun w => w <:+ v ∧ w ≠ v).sup List.length

/-- The string represented by nonterminal `v ∈ M(T) \ {[]}` in the CDAWG-grammar:
the prefix of `v` of length `|v| - slinkLen T v`. -/
def nodeVal [DecidableEq α] (T v : List α) : List α :=
  v.take (v.length - slinkLen T v)

theorem slinkLen_lt_length [DecidableEq α] {T v : List α} (hvne : v ≠ []) :
    slinkLen T v < v.length := by
  have hpos : 0 < v.length := List.length_pos_of_ne_nil hvne
  rw [slinkLen, Finset.sup_lt_iff hpos]
  intro w hw
  simp only [Finset.mem_filter] at hw
  have hle := hw.2.1.length_le
  by_contra hge
  exact hw.2.2 (hw.2.1.eq_of_length (by omega))

theorem le_slinkLen_of_proper_suffix [DecidableEq α] {T v w : List α}
    (hw : w ∈ maximalSet T) (hsuf : w <:+ v) (hne : w ≠ v) :
    w.length ≤ slinkLen T v :=
  Finset.le_sup (f := List.length) (Finset.mem_filter.mpr ⟨hw, hsuf, hne⟩)

theorem slinkLen_self_eq_zero [DecidableEq α] {T : List α} {d : α}
    (hT : HasUniqueEndMarker T d) : slinkLen T T = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [slinkLen, Finset.sup_le_iff]
  intro w hw
  simp only [Finset.mem_filter] at hw
  by_contra hpos
  have hwne : w ≠ [] := by intro h; simp [h] at hpos
  have hdw : d ∈ w := hT.endMarker_mem_of_suffix_ne_nil hwne hw.2.1
  have hmr : w ∈ maximalRepeatSet T := mem_maximalRepeatSet.mpr ⟨mem_maximalSet.mp hw.1, hw.2.2⟩
  exact hT.not_mem_maximalRepeat hmr hdw

theorem nodeVal_self [DecidableEq α] {T : List α} {d : α}
    (hT : HasUniqueEndMarker T d) : nodeVal T T = T := by
  simp [nodeVal, slinkLen_self_eq_zero hT]

theorem nodeVal_length [DecidableEq α] {T v : List α} (hvne : v ≠ []) :
    (nodeVal T v).length = v.length - slinkLen T v := by
  have hlt := slinkLen_lt_length (T := T) hvne
  rw [nodeVal, List.length_take_of_le (by omega)]

theorem nodeVal_ne_nil [DecidableEq α] {T v : List α} (hvne : v ≠ []) :
    nodeVal T v ≠ [] := by
  have hlt := slinkLen_lt_length (T := T) hvne
  have hlen := nodeVal_length (T := T) hvne
  intro h
  rw [h, List.length_nil] at hlen
  omega

/-- Substrings with identical ending-position sets have identical left-representatives. -/
theorem lexp_eq_of_endPos_eq [DecidableEq α] {T x y : List α}
    (hx : x <:+: T) (hy : y <:+: T) (heq : endPos T x = endPos T y) :
    lexp T x = lexp T y := by
  have hsub_of_le : ∀ {a b : List α}, a <:+: T → b <:+: T →
      endPos T a = endPos T b → LeftMax T a → a.length ≤ b.length →
      a = b := by
    intro a b ha hb hab hlm hlen
    obtain ⟨k0, hk0⟩ := endPos_nonempty_iff.mpr ha
    have hka := mem_endPos.mp hk0
    have hkb := mem_endPos.mp (hab ▸ hk0)
    have hsuf : a <:+ b := by
      set m := b.length - a.length
      refine ⟨b.take m, ?_⟩
      have hdrop : b.drop m = a := by
        calc
          b.drop m = ((T.drop (k0 - b.length)).take b.length).drop m := by rw [hkb.2.2]
          _ = ((T.drop (k0 - b.length)).drop m).take (b.length - m) := List.drop_take
          _ = (T.drop (k0 - a.length)).take a.length := by
            rw [List.drop_drop]
            have h1 : k0 - b.length + m = k0 - a.length := by have := hkb.1; omega
            have h2 : b.length - m = a.length := by omega
            rw [h1, h2]
          _ = a := hka.2.2
      rw [← hdrop, List.take_append_drop]
    by_cases he : a.length = b.length
    · exact hsuf.eq_of_length he
    · exfalso
      rcases hsuf with ⟨p, hp⟩
      have hpne : p ≠ [] := by
        intro h0
        have := congrArg List.length hp
        simp [h0] at this
        omega
      let c := p.getLast hpne
      have hc_suf : (c :: a) <:+ b := by
        refine ⟨p.dropLast, ?_⟩
        calc
          p.dropLast ++ c :: a = (p.dropLast ++ [c]) ++ a := by
            rw [List.append_assoc, List.singleton_append]
          _ = p ++ a := by rw [List.dropLast_append_getLast hpne]
          _ = b := hp
      have hca_end : endPos T (c :: a) = endPos T a := by
        apply Finset.Subset.antisymm (endPos_subset_of_suffix (List.suffix_cons c a))
        rw [hab]
        exact endPos_subset_of_suffix hc_suf
      rcases hlm.2 with h2 | hpre
      · rw [two_le_card_leftExts_iff] at h2
        rcases h2 with ⟨c1, c2, h12, h1, h2⟩
        have hpick : ∃ c', c' ≠ c ∧ (c' :: a) <:+: T :=
          if h : c1 = c then ⟨c2, h ▸ h12.symm, h2⟩ else ⟨c1, h, h1⟩
        rcases hpick with ⟨c', hc'c, hc'a⟩
        rcases infix_iff_exists_occursAt.mp hc'a with ⟨j, hj⟩
        have hj' := occursAt_cons_iff.mp hj
        have hke : j + 1 + a.length ∈ endPos T a := by
          refine mem_endPos.mpr ⟨Nat.le_add_left _ _, ?_⟩
          simpa [Nat.add_sub_cancel] using hj'.1
        have hkc := mem_endPos.mp (hca_end.symm ▸ hke)
        have hj0 : j + 1 + a.length - (c :: a).length = j := by simp; omega
        rw [hj0] at hkc
        exact hc'c (hj'.2.2.symm.trans (occursAt_cons_iff.mp hkc.2).2.2)
      · have h0 : a.length ∈ endPos T a := by
          refine mem_endPos.mpr ⟨le_refl _, ?_⟩
          rw [Nat.sub_self]
          exact occursAt_iff_exists.mpr ⟨[], T.drop a.length, by
            rcases hpre with ⟨s, hs⟩
            have hdrop : T.drop a.length = s := by rw [← hs, List.drop_left]
            simpa [hdrop] using hs.symm, rfl⟩
        have h0c := (mem_endPos.mp (hca_end.symm ▸ h0)).1
        simp only [List.length_cons] at h0c
        omega
  have hend : endPos T (lexp T x) = endPos T (lexp T y) := by
    rw [endPos_lexp hx, endPos_lexp hy, heq]
  by_cases hle : (lexp T x).length ≤ (lexp T y).length
  · exact hsub_of_le (lexp_leftMax hx).1 (lexp_leftMax hy).1 hend (lexp_leftMax hx) hle
  · exact (hsub_of_le (lexp_leftMax hy).1 (lexp_leftMax hx).1 hend.symm (lexp_leftMax hy)
      (by omega)).symm

theorem lexp_drop_eq_self_iff [DecidableEq α] {T v : List α}
    (hv : Maximal T v) {i : ℕ} (hi : i < v.length) :
    lexp T (v.drop i) = v ↔ i < v.length - slinkLen T v := by
  have hsuf : v.drop i <:+ v := List.drop_suffix i v
  have hrm : RightMax T (v.drop i) := rightMax_suffix hsuf hv.2
  have hl_suf : lexp T (v.drop i) <:+ v := lexp_suffix_of_suffix_leftMax hsuf hv.1
  have hl_max : Maximal T (lexp T (v.drop i)) := lexp_maximal hrm
  constructor
  · intro heq
    by_contra hge
    have hvne : v ≠ [] := by intro h; simp [h] at hi
    have hne_s : ((maximalSet T).filter fun w => w <:+ v ∧ w ≠ v).Nonempty :=
      ⟨[], Finset.mem_filter.mpr ⟨mem_maximalSet.mpr (maximal_nil T), List.nil_suffix, hvne.symm⟩⟩
    obtain ⟨w, hw_mem, hw_eq⟩ := Finset.exists_mem_eq_sup _ hne_s List.length
    have hw_m : Maximal T w := mem_maximalSet.mp (Finset.mem_filter.mp hw_mem).1
    have hw_suf : w <:+ v := (Finset.mem_filter.mp hw_mem).2.1
    have hw_len : w.length = slinkLen T v := hw_eq.symm
    have hdw_suf : v.drop i <:+ w := by
      rcases hw_suf with ⟨p, hp⟩
      have hp_len : p.length = v.length - w.length := by
        have := congrArg List.length hp
        simp only [List.length_append] at this; omega
      have hw_drop : v.drop p.length = w := by rw [← hp, List.drop_left]
      rw [← hw_drop]
      have hpi : p.length ≤ i := by omega
      have hdrop_add : v.drop i = (v.drop p.length).drop (i - p.length) := by
        rw [List.drop_drop, Nat.add_sub_cancel' hpi]
      rw [hdrop_add]
      exact List.drop_suffix _ _
    have hl_w : lexp T (v.drop i) <:+ w := lexp_suffix_of_suffix_leftMax hdw_suf hw_m.1
    rw [heq] at hl_w
    have hlen1 := hl_w.length_le
    have hlen2 := slinkLen_lt_length (T := T) hvne
    omega
  · intro hlt
    by_contra hne
    have hle := le_slinkLen_of_proper_suffix (mem_maximalSet.mpr hl_max) hl_suf hne
    have h1 : (v.drop i).length ≤ (lexp T (v.drop i)).length :=
      (lexp_suffix hrm.1).length_le
    simp only [List.length_drop] at h1
    omega

/-- Invariance of `rexp` and `endPos` under left-extensions with identical `endPos`. -/
theorem rexp_of_same_endPos [DecidableEq α] {T u_s u : List α} {a : α}
    (hsuf : u_s <:+ u) (hend : endPos T u = endPos T u_s) (hua : (u_s ++ [a]) <:+: T) :
    let p := u.take (u.length - u_s.length)
    (u ++ [a]) <:+: T ∧
      rexp T (u ++ [a]) = p ++ rexp T (u_s ++ [a]) ∧
      endPos T (rexp T (u ++ [a])) = endPos T (rexp T (u_s ++ [a])) := by
  intro p
  have hu_len : u_s.length ≤ u.length := hsuf.length_le
  have hp_len : p.length = u.length - u_s.length := List.length_take_of_le (Nat.sub_le _ _)
  have hu_eq : p ++ u_s = u := by
    rcases hsuf with ⟨q, rfl⟩
    simp [p]
  have hoccurs_iff : ∀ (β : List α) (j : ℕ),
      OccursAt T (u ++ β) j ↔ OccursAt T (u_s ++ β) (j + p.length) := by
    intro β j
    constructor
    · intro hj
      rcases occursAt_iff_exists.mp hj with ⟨l, r, hT, hl⟩
      refine occursAt_iff_exists.mpr ⟨l ++ p, r, ?_, by simp [hl]⟩
      rw [hT, ← hu_eq]
      simp [List.append_assoc]
    · intro hj
      have hj_us : OccursAt T u_s (j + p.length) :=
        occursAt_prefix (List.prefix_append u_s β) hj
      have hk_us : j + p.length + u_s.length ∈ endPos T u_s := by
        refine mem_endPos.mpr ⟨Nat.le_add_left _ _, ?_⟩
        simpa [Nat.add_sub_cancel] using hj_us
      have hk_u := mem_endPos.mp (hend.symm ▸ hk_us)
      have hstart : j + p.length + u_s.length - u.length = j := by omega
      rw [hstart] at hk_u
      have hj_u : OccursAt T u j := hk_u.2
      have hle_tot : j + (u ++ β).length ≤ T.length := by
        have := hj.1; simp only [List.length_append] at this ⊢; omega
      refine ⟨hle_tot, ?_⟩
      have hsplit : (T.drop j).take (u.length + β.length) =
          (T.drop j).take u.length ++ ((T.drop j).drop u.length).take β.length := List.take_add
      simp only [List.length_append]
      rw [hsplit, hj_u.2, List.drop_drop]
      have hβ : (T.drop (j + u.length)).take β.length = β := by
        have h1 := hj.2
        have h2 : (T.drop (j + p.length)).take (u_s.length + β.length) =
            (T.drop (j + p.length)).take u_s.length ++
              ((T.drop (j + p.length)).drop u_s.length).take β.length := List.take_add
        simp only [List.length_append] at h1
        rw [h2, hj_us.2, List.drop_drop] at h1
        have h3 : j + p.length + u_s.length = j + u.length := by omega
        rw [h3] at h1
        exact List.append_cancel_left h1
      rw [hβ]
  have hshift_back : ∀ (β : List α) (j : ℕ),
      OccursAt T (u_s ++ β) j → p.length ≤ j ∧ OccursAt T (u ++ β) (j - p.length) := by
    intro β j hj
    have hj_us : OccursAt T u_s j := occursAt_prefix (List.prefix_append u_s β) hj
    have hk_us : j + u_s.length ∈ endPos T u_s := by
      refine mem_endPos.mpr ⟨Nat.le_add_left _ _, ?_⟩
      simpa [Nat.add_sub_cancel] using hj_us
    have hk_u := mem_endPos.mp (hend.symm ▸ hk_us)
    have hple : p.length ≤ j := by omega
    refine ⟨hple, (hoccurs_iff β (j - p.length)).mpr ?_⟩
    rwa [Nat.sub_add_cancel hple]
  have hinfix_iff : ∀ (β : List α), (u ++ β) <:+: T ↔ (u_s ++ β) <:+: T := by
    intro β
    rw [infix_iff_exists_occursAt, infix_iff_exists_occursAt]
    constructor
    · rintro ⟨j, hj⟩; exact ⟨j + p.length, (hoccurs_iff β j).mp hj⟩
    · rintro ⟨j, hj⟩; exact ⟨j - p.length, (hshift_back β j hj).2⟩
  have hrm_iff : ∀ (β : List α), RightMax T (u ++ β) ↔ RightMax T (u_s ++ β) := by
    intro β
    have hrext : rightExts T (u ++ β) = rightExts T (u_s ++ β) := by
      ext c
      simp only [mem_rightExts, List.append_assoc]
      exact hinfix_iff (β ++ [c])
    have hsuf_iff : (u ++ β) <:+ T ↔ (u_s ++ β) <:+ T := by
      constructor
      · intro h
        rw [← hu_eq, List.append_assoc] at h
        exact (List.suffix_append p (u_s ++ β)).trans h
      · rintro ⟨q, hq⟩
        have hj : OccursAt T (u_s ++ β) q.length :=
          occursAt_iff_exists.mpr ⟨q, [], by simpa using hq.symm, rfl⟩
        have ⟨hple, hj'⟩ := hshift_back β q.length hj
        rcases occursAt_iff_exists.mp hj' with ⟨l, r, hT, hl⟩
        have hr0 : r = [] := by
          have h1 := congrArg List.length hq
          have h2 := congrArg List.length hT
          simp only [List.length_append] at h1 h2
          exact List.eq_nil_of_length_eq_zero (by omega)
        exact ⟨l, by simpa [hr0] using hT.symm⟩
    simp only [rightMax_iff, hinfix_iff, hrext, hsuf_iff]
  have hua' : (u ++ [a]) <:+: T := (hinfix_iff [a]).mpr hua
  have hrexp_eq : rexp T (u ++ [a]) = p ++ rexp T (u_s ++ [a]) := by
    rcases rexp_prefix hua with ⟨γ, hγ⟩
    have hpr_rm : RightMax T (p ++ rexp T (u_s ++ [a])) := by
      rw [← hγ, ← List.append_assoc, ← List.append_assoc, hu_eq, List.append_assoc]
      rw [hrm_iff ([a] ++ γ), ← List.append_assoc, hγ]
      exact rexp_rightMax hua
    have hpre1 : rexp T (u ++ [a]) <+: p ++ rexp T (u_s ++ [a]) := by
      apply rexp_prefix_of_prefix_rightMax _ hpr_rm
      refine ⟨γ, ?_⟩
      rw [← hγ, ← hu_eq]
      simp only [List.append_assoc]
    rcases rexp_prefix hua' with ⟨δ, hδ⟩
    have huδ_rm : RightMax T (u_s ++ ([a] ++ δ)) := by
      rw [← hrm_iff ([a] ++ δ), ← List.append_assoc, hδ]
      exact rexp_rightMax hua'
    have hpre2_s : rexp T (u_s ++ [a]) <+: u_s ++ ([a] ++ δ) :=
      rexp_prefix_of_prefix_rightMax ⟨δ, by simp [List.append_assoc]⟩ huδ_rm
    have hpre2 : p ++ rexp T (u_s ++ [a]) <+: rexp T (u ++ [a]) := by
      rcases hpre2_s with ⟨η, hη⟩
      refine ⟨η, ?_⟩
      rw [← hδ, ← hu_eq, List.append_assoc, List.append_assoc, List.append_assoc, ← hη]
    exact hpre1.eq_of_length (le_antisymm hpre1.length_le hpre2.length_le)
  refine ⟨hua', hrexp_eq, ?_⟩
  rcases rexp_prefix hua with ⟨γ, hγ⟩
  have hrewrite : p ++ rexp T (u_s ++ [a]) = u ++ ([a] ++ γ) := by
    rw [← hγ, ← List.append_assoc, ← List.append_assoc, hu_eq, List.append_assoc]
  have hrewrite_s : rexp T (u_s ++ [a]) = u_s ++ ([a] ++ γ) := by
    rw [← hγ, List.append_assoc]
  have hlen1 : (u ++ ([a] ++ γ)).length = p.length + (u_s ++ ([a] ++ γ)).length := by
    simp only [List.length_append, hp_len]; omega
  ext k
  rw [hrexp_eq, hrewrite, hrewrite_s, mem_endPos, mem_endPos]
  constructor
  · rintro ⟨hle, hoc⟩
    refine ⟨by omega, ?_⟩
    have hoc' := (hoccurs_iff ([a] ++ γ) _).mp hoc
    have hidx : k - (u ++ ([a] ++ γ)).length + p.length =
        k - (u_s ++ ([a] ++ γ)).length := by omega
    rwa [hidx] at hoc'
  · rintro ⟨hle, hoc⟩
    have ⟨hple, hoc'⟩ := hshift_back ([a] ++ γ) _ hoc
    refine ⟨by omega, ?_⟩
    have hidx : k - (u_s ++ ([a] ++ γ)).length - p.length =
        k - (u ++ ([a] ++ γ)).length := by omega
    rwa [hidx] at hoc'

/-- Starting offset of an incoming edge `e = (u, a) ∈ inEdges T v` inside `nodeVal T v`. -/
def edgeOffset [DecidableEq α] (T v : List α) (e : List α × α) : ℕ :=
  v.length - (rexp T (e.1 ++ [e.2])).length

/-- Width (number of characters of `nodeVal T v`) covered by an incoming edge `e = (u, a)`. -/
def edgeSpan [DecidableEq α] (T : List α) (e : List α × α) : ℕ :=
  if e.1 = [] then 1 else e.1.length - slinkLen T e.1

/-- String contributed to `nodeVal T v` by an incoming edge `e = (u, a)`. -/
def edgeChunk [DecidableEq α] (T : List α) (e : List α × α) : List α :=
  if e.1 = [] then [e.2] else nodeVal T e.1

theorem edgeChunk_length [DecidableEq α] (T : List α) (e : List α × α) :
    (edgeChunk T e).length = edgeSpan T e := by
  by_cases h0 : e.1 = []
  · simp [edgeChunk, edgeSpan, h0]
  · simp [edgeChunk, edgeSpan, h0, nodeVal_length h0]

theorem edgeChunk_nil [DecidableEq α] (T : List α) (a : α) :
    edgeChunk T ([], a) = [a] := by
  simp [edgeChunk]

theorem edgeChunk_of_ne_nil [DecidableEq α] (T : List α) {u : List α} (hu : u ≠ []) (a : α) :
    edgeChunk T (u, a) = nodeVal T u := by
  simp [edgeChunk, hu]

theorem edgeSpan_pos [DecidableEq α] (T : List α) (e : List α × α) :
    0 < edgeSpan T e := by
  by_cases h0 : e.1 = []
  · simp [edgeSpan, h0]
  · have := slinkLen_lt_length (T := T) h0
    simp only [edgeSpan, h0, ↓reduceIte]
    omega

/-- Incoming edges of every non-source node `v ∈ M(T) \ {[]}` bijectively partition the positions
of `nodeVal T v`, with each edge `e` matching `edgeChunk T e` at `edgeOffset T v e`. -/
theorem exists_unique_inEdge_covering [DecidableEq α] {T v : List α}
    (hv : Maximal T v) (hvne : v ≠ []) :
    (∀ e ∈ inEdges T v,
      edgeOffset T v e + edgeSpan T e ≤ (nodeVal T v).length ∧
      ((nodeVal T v).drop (edgeOffset T v e)).take (edgeSpan T e) = edgeChunk T e) ∧
    (∀ i < (nodeVal T v).length,
      ∃! p : (List α × α) × ℕ,
        p.1 ∈ inEdges T v ∧ p.2 < edgeSpan T p.1 ∧ edgeOffset T v p.1 + p.2 = i) := by
  have hstep_from_i : ∀ i < (nodeVal T v).length,
      ∃ e ∈ inEdges T v, ∃ t < edgeSpan T e, edgeOffset T v e + t = i := by
    intro i hi
    rw [nodeVal_length hvne] at hi
    have hiv : i < v.length := by have := slinkLen_lt_length (T := T) hvne; omega
    let s := v.drop i
    have hs_ne : s ≠ [] := by simp [s]; omega
    have hs_suf : s <:+ v := List.drop_suffix i v
    have hs_rm : RightMax T s := rightMax_suffix hs_suf hv.2
    have hs_lexp : lexp T s = v := (lexp_drop_eq_self_iff hv hiv).mpr hi
    let preLens := (Finset.range s.length).filter fun l => RightMax T (s.take l)
    have hpre_ne : preLens.Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (List.length_pos_of_ne_nil hs_ne),
        by simpa using rightMax_nil T⟩⟩
    let l := preLens.max' hpre_ne
    have hl_mem : l ∈ preLens := Finset.max'_mem preLens hpre_ne
    have hl_lt : l < s.length := Finset.mem_range.mp (Finset.mem_filter.mp hl_mem).1
    have hus_rm : RightMax T (s.take l) := (Finset.mem_filter.mp hl_mem).2
    let u_s := s.take l
    let a := s[l]'hl_lt
    have hus_len : u_s.length = l := List.length_take_of_le (le_of_lt hl_lt)
    have husa_pre : (u_s ++ [a]) <+: s := by
      have h1 : s.take (l + 1) = u_s ++ [a] := List.take_succ_eq_append_getElem hl_lt
      rw [← h1]
      exact List.take_prefix _ s
    have hrexp_s : rexp T (u_s ++ [a]) = s := by
      have hpre := rexp_prefix_of_prefix_rightMax husa_pre hs_rm
      by_contra hne
      have hlt_len : (rexp T (u_s ++ [a])).length < s.length := by
        have hle := hpre.length_le
        by_contra hge
        exact hne (hpre.eq_of_length (by omega))
      have htake_eq : s.take (rexp T (u_s ++ [a])).length = rexp T (u_s ++ [a]) := by
        rcases hpre with ⟨q, hq⟩; rw [← hq]; simp
      have hmem : (rexp T (u_s ++ [a])).length ∈ preLens :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_len,
          htake_eq.symm ▸ rexp_rightMax (husa_pre.isInfix.trans hs_rm.1)⟩
      have hle_max := Finset.le_max' preLens _ hmem
      have hge1 : l + 1 ≤ (rexp T (u_s ++ [a])).length := by
        have := (rexp_prefix (husa_pre.isInfix.trans hs_rm.1)).length_le
        simp only [List.length_append, List.length_singleton, hus_len] at this
        exact this
      omega
    let u := lexp T u_s
    have hu_max : Maximal T u := lexp_maximal hus_rm
    have hu_suf : u_s <:+ u := lexp_suffix hus_rm.1
    have hu_end : endPos T u = endPos T u_s := endPos_lexp hus_rm.1
    have hspec := rexp_of_same_endPos hu_suf hu_end (husa_pre.isInfix.trans hs_rm.1)
    have hua_sub : (u ++ [a]) <:+: T := hspec.1
    have hr_eq : rexp T (u ++ [a]) = u.take (u.length - u_s.length) ++ s := by
      simpa [hrexp_s] using hspec.2.1
    have hr_end : endPos T (rexp T (u ++ [a])) = endPos T s := by
      simpa [hrexp_s] using hspec.2.2
    have htarget : edgeTarget T u a = v := by
      rw [edgeTarget_eq, lexp_eq_of_endPos_eq (rexp_rightMax hua_sub).1 hs_rm.1 hr_end, hs_lexp]
    have hu_ne_T : u ≠ T := by
      intro hT
      have hlt := length_lt_edgeTarget hua_sub
      have hle := (edgeTarget_maximal hua_sub).1.1.length_le
      rw [hT] at hlt hle
      omega
    have he_mem : (u, a) ∈ inEdges T v :=
      mem_inEdges.mpr ⟨mem_maximalRepeatSet.mpr ⟨hu_max, hu_ne_T⟩,
        mem_rightExts.mpr hua_sub, htarget⟩
    let t := u.length - u_s.length
    have ht_lt : t < edgeSpan T (u, a) := by
      by_cases hu0 : u = []
      · simp only [edgeSpan, hu0, ↓reduceIte]
        have : u.length = 0 := by simp [hu0]
        omega
      · simp only [edgeSpan, hu0, ↓reduceIte]
        have hus_ne : u_s ≠ [] := by
          intro h0
          apply hu0
          simp only [u, h0]
          exact lexp_eq_self (leftMax_nil T)
        have hdrop : u.drop t = u_s := by
          rcases hu_suf with ⟨q, hq⟩
          have hqlen : q.length = t := by
            have := congrArg List.length hq
            simp only [List.length_append] at this; omega
          rw [← hq, ← hqlen, List.drop_left]
        have hlt_u : t < u.length := by
          have hpos : 0 < u_s.length := List.length_pos_of_ne_nil hus_ne
          have hle := hu_suf.length_le
          omega
        have hlexp_drop : lexp T (u.drop t) = u := by rw [hdrop]
        exact (lexp_drop_eq_self_iff hu_max hlt_u).mp hlexp_drop
    have hoff_eq : edgeOffset T v (u, a) + t = i := by
      have hlen_r : (rexp T (u ++ [a])).length = t + s.length := by
        rw [hr_eq, List.length_append, List.length_take_of_le (Nat.sub_le _ _)]
      have hs_len : s.length = v.length - i := List.length_drop
      have hr_le : (rexp T (u ++ [a])).length ≤ v.length := by
        have := (lexp_suffix (rexp_rightMax hua_sub).1).length_le
        rwa [← edgeTarget_eq, htarget] at this
      simp only [edgeOffset]
      omega
    exact ⟨(u, a), he_mem, t, ht_lt, hoff_eq⟩
  have hforward : ∀ e ∈ inEdges T v,
      edgeOffset T v e + edgeSpan T e ≤ (nodeVal T v).length ∧
      ((nodeVal T v).drop (edgeOffset T v e)).take (edgeSpan T e) = edgeChunk T e ∧
      ∀ t < edgeSpan T e,
        let s := v.drop (edgeOffset T v e + t)
        let u_s := e.1.drop t
        u_s = s.take u_s.length ∧
        RightMax T u_s ∧
        (∀ l, u_s.length < l → l < s.length → ¬ RightMax T (s.take l)) ∧
        (∃ hl : u_s.length < s.length, s[u_s.length]'hl = e.2) ∧
        lexp T u_s = e.1 := by
    intro e he
    rcases e with ⟨u, a⟩
    rw [mem_inEdges] at he
    rcases he with ⟨hu_mr, ha_ext, htarget⟩
    have hu_max : Maximal T u := (mem_maximalRepeatSet.mp hu_mr).1
    have hua : (u ++ [a]) <:+: T := mem_rightExts.mp ha_ext
    set r := rexp T (u ++ [a])
    have hr_rm : RightMax T r := rexp_rightMax hua
    have hr_suf : r <:+ v := htarget ▸ lexp_suffix hr_rm.1
    have hr_le : r.length ≤ v.length := hr_suf.length_le
    have hoff_val : edgeOffset T v (u, a) = v.length - r.length := rfl
    have ho_eq : v.drop (edgeOffset T v (u, a)) = r := by
      rcases hr_suf with ⟨q, hq⟩
      have hqlen : q.length = edgeOffset T v (u, a) := by
        have := congrArg List.length hq
        simp only [List.length_append] at this
        omega
      rw [← hqlen]
      conv_lhs => arg 2; rw [← hq]
      exact List.drop_left
    have hpre_r : (u ++ [a]) <+: r := rexp_prefix hua
    have hspan_le_u : ∀ t < edgeSpan T (u, a), t ≤ u.length := by
      intro t ht
      by_cases hu0 : u = []
      · simp only [edgeSpan, hu0, ↓reduceIte] at ht; simp [hu0]; omega
      · simp only [edgeSpan, hu0, ↓reduceIte] at ht; omega
    have hr_ge_ua : u.length + 1 ≤ r.length := by
      have := hpre_r.length_le
      simp only [List.length_append, List.length_singleton] at this; exact this
    have hpoint : ∀ t < edgeSpan T (u, a),
        edgeOffset T v (u, a) + t < (nodeVal T v).length ∧
        let s := v.drop (edgeOffset T v (u, a) + t)
        let u_s := u.drop t
        u_s = s.take u_s.length ∧
        RightMax T u_s ∧
        (∀ l, u_s.length < l → l < s.length → ¬ RightMax T (s.take l)) ∧
        (∃ hl : u_s.length < s.length, s[u_s.length]'hl = a) ∧
        lexp T u_s = u := by
      intro t ht
      have htu : t ≤ u.length := hspan_le_u t ht
      have hs_eq : v.drop (edgeOffset T v (u, a) + t) = r.drop t := by
        rw [← ho_eq, List.drop_drop]
      have hus_lexp : lexp T (u.drop t) = u := by
        by_cases hu0 : u = []
        · simp only [hu0, List.drop_nil]
          exact lexp_eq_self (leftMax_nil T)
        · have ht_lt : t < u.length - slinkLen T u := by simpa [edgeSpan, hu0] using ht
          have htu' : t < u.length := by omega
          exact (lexp_drop_eq_self_iff hu_max htu').mpr ht_lt
      have hus_rm : RightMax T (u.drop t) := rightMax_suffix (List.drop_suffix t u) hu_max.2
      have hus_end : endPos T u = endPos T (u.drop t) := by
        conv_lhs => rw [← hus_lexp]
        exact endPos_lexp hus_rm.1
      have hr_split : u.take t ++ r.drop t = r := by
        have hpre_u : u <+: r := (List.prefix_append u [a]).trans hpre_r
        have htr : r.take t = u.take t := by
          rcases hpre_u with ⟨q, hq⟩
          rw [← hq, List.take_append_of_le_length htu]
        rw [← htr, List.take_append_drop]
      have husa_pre : (u.drop t ++ [a]) <+: r.drop t := by
        rcases hpre_r with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        have h1 : (u ++ [a] ++ q).drop t = u.drop t ++ [a] ++ q := by
          rw [List.append_assoc, List.drop_append_of_le_length htu, List.append_assoc]
        rw [← hq, h1]
      have hspec := rexp_of_same_endPos (List.drop_suffix t u) hus_end
        (husa_pre.isInfix.trans (List.drop_suffix t r).isInfix |>.trans hr_rm.1)
      have hrexp_rt : rexp T (u.drop t ++ [a]) = r.drop t := by
        have hp_eq : u.take (u.length - (u.drop t).length) = u.take t := by
          congr 1; simp only [List.length_drop]; omega
        have h1 : u.take t ++ rexp T (u.drop t ++ [a]) = u.take t ++ r.drop t := by
          have h2 : r = u.take t ++ rexp T (u.drop t ++ [a]) := by
            simpa only [hp_eq] using hspec.2.1
          rw [← h2, hr_split]
        exact List.append_cancel_left h1
      have hrt_end : endPos T r = endPos T (r.drop t) := by
        simpa [r, hrexp_rt] using hspec.2.2
      have hrt_lexp : lexp T (v.drop (edgeOffset T v (u, a) + t)) = v := by
        rw [hs_eq]
        rw [← lexp_eq_of_endPos_eq hr_rm.1
          ((List.drop_suffix t r).isInfix.trans hr_rm.1) hrt_end]
        exact htarget
      have hoff_lt_v : edgeOffset T v (u, a) + t < v.length := by omega
      have hoff_lt_val : edgeOffset T v (u, a) + t < (nodeVal T v).length := by
        rw [nodeVal_length hvne]
        exact (lexp_drop_eq_self_iff hv hoff_lt_v).mp hrt_lexp
      refine ⟨hoff_lt_val, ?_, hus_rm, ?_, ?_, hus_lexp⟩
      · rw [hs_eq]
        rcases husa_pre with ⟨q, hq⟩
        rw [← hq, List.append_assoc, List.take_left]
      · intro l hl1 hl2 hrm_l
        rw [hs_eq] at hl2 hrm_l
        have hpre_l : (u.drop t ++ [a]) <+: (r.drop t).take l := by
          rcases husa_pre with ⟨q, hq⟩
          have hle1 : (u.drop t ++ [a]).length ≤ l := by
            simp only [List.length_append, List.length_singleton]; omega
          have h1 : (r.drop t).take (u.drop t ++ [a]).length = u.drop t ++ [a] := by
            rw [← hq, List.take_left]
          rw [← h1]
          exact List.take_prefix_take_left hle1
        have hrexp_le := (rexp_prefix_of_prefix_rightMax hpre_l hrm_l).length_le
        rw [hrexp_rt, List.length_take_of_le (le_of_lt hl2)] at hrexp_le
        omega
      · rw [hs_eq]
        rcases husa_pre with ⟨q, hq⟩
        have hl : (u.drop t).length < (r.drop t).length := by
          rw [← hq]; simp
        refine ⟨hl, ?_⟩
        have h1 : (u.drop t ++ [a] ++ q)[(u.drop t).length]'(by simp) = a := by
          rw [List.getElem_append_left (by simp), List.getElem_append_right (le_refl _)]
          simp
        simpa [hq] using h1
    have hbound : edgeOffset T v (u, a) + edgeSpan T (u, a) ≤ (nodeVal T v).length := by
      have hpos := edgeSpan_pos T (u, a)
      have hlast := (hpoint (edgeSpan T (u, a) - 1) (by omega)).1
      omega
    refine ⟨hbound, ?_, fun t ht => (hpoint t ht).2⟩
    have htake_val : ((nodeVal T v).drop (edgeOffset T v (u, a))).take (edgeSpan T (u, a)) =
        r.take (edgeSpan T (u, a)) := by
      rw [nodeVal, List.drop_take, List.take_take,
        Nat.min_eq_left (by rw [nodeVal_length hvne] at hbound; omega), ho_eq]
    rw [htake_val]
    by_cases hu0 : u = []
    · simp only [edgeSpan, edgeChunk, hu0, ↓reduceIte]
      rcases hpre_r with ⟨q, hq⟩
      rw [← hq, hu0, List.nil_append]
      simp
    · simp only [edgeSpan, edgeChunk, hu0, ↓reduceIte]
      have hpre_u : u <+: r := (List.prefix_append u [a]).trans hpre_r
      rcases hpre_u with ⟨q, hq⟩
      rw [← hq, List.take_append_of_le_length (Nat.sub_le _ _), nodeVal]
  refine ⟨fun e he => ⟨(hforward e he).1, (hforward e he).2.1⟩, ?_⟩
  intro i hi
  obtain ⟨e, he, t, ht, hit⟩ := hstep_from_i i hi
  refine ⟨(e, t), ⟨he, ht, hit⟩, ?_⟩
  rintro ⟨e', t'⟩ ⟨he', ht', hit'⟩
  dsimp only at he' ht' hit'
  have hf1 := (hforward e he).2.2 t ht
  have hf2 := (hforward e' he').2.2 t' ht'
  rw [hit] at hf1
  rw [hit'] at hf2
  have hlen_eq : (e.1.drop t).length = (e'.1.drop t').length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hf1.2.2.1 _ hlt hf2.2.2.2.1.1 (hf2.1 ▸ hf2.2.1)
    · exact hf2.2.2.1 _ hgt hf1.2.2.2.1.1 (hf1.1 ▸ hf1.2.1)
  have hus_eq : e.1.drop t = e'.1.drop t' := by
    rw [hf1.1, hf2.1, hlen_eq]
  have hu_eq : e.1 = e'.1 := by
    rw [← hf1.2.2.2.2, ← hf2.2.2.2.2, hus_eq]
  have ha_eq : e.2 = e'.2 := by
    rcases hf1.2.2.2.1 with ⟨hl1, h1⟩
    rcases hf2.2.2.2.1 with ⟨hl2, h2⟩
    have h3 : (v.drop i)[(e.1.drop t).length]'hl1 = (v.drop i)[(e'.1.drop t').length]'hl2 := by
      congr 1
    exact h1.symm.trans (h3.trans h2)
  have he_eq : e' = e := (Prod.ext hu_eq ha_eq).symm
  have ht_eq : t' = t := by
    rw [he_eq] at hit'
    omega
  exact Prod.ext he_eq ht_eq

theorem drop_slinkLen_mem_maximalSet [DecidableEq α] {T v : List α} (hvne : v ≠ []) :
    v.drop (v.length - slinkLen T v) ∈ maximalSet T := by
  let S := (maximalSet T).filter fun w => w <:+ v ∧ w ≠ v
  have hne : S.Nonempty := ⟨[], Finset.mem_filter.mpr
    ⟨mem_maximalSet.mpr (maximal_nil T), List.nil_suffix, hvne.symm⟩⟩
  obtain ⟨w, hw, hwmax⟩ := Finset.exists_mem_eq_sup S hne List.length
  have hwf := Finset.mem_filter.mp hw
  have hlen : w.length = slinkLen T v := hwmax.symm
  have hdrop : v.drop (v.length - slinkLen T v) = w := by
    rcases hwf.2.1 with ⟨p, hp⟩
    have hplen : p.length = v.length - slinkLen T v := by
      have := congrArg List.length hp
      simp only [List.length_append] at this
      omega
    rw [← hplen, ← hp, List.drop_left]
  rw [hdrop]
  exact hwf.1

theorem edgeOffset_add_length_rexp [DecidableEq α] {T v : List α} {e : List α × α}
    (he : e ∈ inEdges T v) :
    edgeOffset T v e + (rexp T (e.1 ++ [e.2])).length = v.length := by
  rw [mem_inEdges] at he
  have hua := mem_rightExts.mp he.2.1
  have hr_suf : rexp T (e.1 ++ [e.2]) <:+ v := by
    have h := lexp_suffix (rexp_rightMax hua).1
    change rexp T (e.1 ++ [e.2]) <:+ edgeTarget T e.1 e.2 at h
    rwa [he.2.2] at h
  have hr_le : (rexp T (e.1 ++ [e.2])).length ≤ v.length := hr_suf.length_le
  rw [edgeOffset]
  omega

theorem drop_edgeOffset_eq_rexp [DecidableEq α] {T v : List α} {e : List α × α}
    (he : e ∈ inEdges T v) :
    v.drop (edgeOffset T v e) = rexp T (e.1 ++ [e.2]) := by
  rw [mem_inEdges] at he
  have hua := mem_rightExts.mp he.2.1
  have hr_suf : rexp T (e.1 ++ [e.2]) <:+ v := by
    have h := lexp_suffix (rexp_rightMax hua).1
    change rexp T (e.1 ++ [e.2]) <:+ edgeTarget T e.1 e.2 at h
    rwa [he.2.2] at h
  rcases hr_suf with ⟨p, hp⟩
  have hplen : p.length = edgeOffset T v e := by
    have := congrArg List.length hp
    simp only [List.length_append] at this
    rw [edgeOffset]
    omega
  rw [← hplen, ← hp, List.drop_left]

theorem edgeSpan_nil [DecidableEq α] (T : List α) (a : α) :
    edgeSpan T ([], a) = 1 := by
  simp [edgeSpan]

theorem edgeSpan_of_ne_nil [DecidableEq α] (T : List α) {u : List α} (hu : u ≠ []) (a : α) :
    edgeSpan T (u, a) = u.length - slinkLen T u := by
  simp [edgeSpan, hu]

end

end Papers.arxiv_2503_02415
