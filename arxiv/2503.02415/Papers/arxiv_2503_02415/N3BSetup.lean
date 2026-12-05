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
import Mathlib.Data.Nat.GCD.Basic

/-!
# Section 2.3 Setup: Crossing Geometry of `N₃B`, `N_p`, and `N_pos`

This module sets up the crossing-occurrence geometry on `N₃B` used to prove Lemma 7 (`lem:dt3`)
of Fujimaru and Inenaga (*On the sensitivity of CDAWG-grammars*, arXiv:2503.02415):

* Leftmost/rightmost crossing positions `j0`, `jR`, endpoints `k0`, `kR`, shift `shift`,
  and canonical right-node maps `aVal`, `s0Val`, `bVal`.
* The disjoint partition `N₃B = Np ⊔ Npos`, Lemma 1 (`j0_gt_sub_shift_of_kR_lt`), injectivity of
  `bVal` on `Np`, domination of `Npos` by `Np`, and membership of `b(Np)`, `a(Npos)`, `s0(Npos)`
  in `e.rightNodes`.
-/

namespace Papers.arxiv_2503_02415

public section

variable {α : Type*}

namespace SingleEdit

/-! ## General Slice and Occurrence Helpers -/

theorem occursAt_getElem {T x : List α} {j : ℕ} (h : OccursAt T x j) (i : ℕ) (hi : i < x.length) :
    T[j + i]'(by have := h.1; omega) = x[i]'hi := by
  have hlen : i < ((T.drop j).take x.length).length := by
    rw [List.length_take, List.length_drop]; have := h.1; omega
  have h1 := congrArg (fun l => l[i]?) h.2
  rw [List.getElem?_eq_getElem hlen, List.getElem?_eq_getElem hi,
    List.getElem_take, List.getElem_drop] at h1
  exact Option.some.inj h1

theorem infix_of_occursAt_sub {T w v : List α} {jw jv : ℕ}
    (hw : OccursAt T w jw) (hv : OccursAt T v jv) (hlo : jv ≤ jw)
    (hhi : jw + w.length ≤ jv + v.length) : w <:+: v := by
  refine infix_iff_exists_occursAt.mpr ⟨jw - jv, by omega, ?_⟩
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    rw [List.getElem_take, List.getElem_drop]
    have h1 := occursAt_getElem hv (jw - jv + i) (by omega)
    have h2 := occursAt_getElem hw i hi2
    have hA : T[jv + (jw - jv + i)]'(by have := hv.1; omega) =
        T[jw + i]'(by have := hw.1; omega) := by congr 1; omega
    exact h1.symm.trans (hA.trans h2)

theorem suffix_of_occursAt_same_end {T w v : List α} {jw jv : ℕ}
    (hw : OccursAt T w jw) (hv : OccursAt T v jv) (hlo : jv ≤ jw)
    (hend : jw + w.length = jv + v.length) : w <:+ v := by
  have hdrop : v.drop (v.length - w.length) = w := by
    apply List.ext_getElem (by simp; omega)
    intro i hi1 hi2
    rw [List.getElem_drop]
    have h1 := occursAt_getElem hv (v.length - w.length + i) (by omega)
    have h2 := occursAt_getElem hw i hi2
    have hA : T[jv + (v.length - w.length + i)]'(by have := hv.1; omega) =
        T[jw + i]'(by have := hw.1; omega) := by congr 1; omega
    exact h1.symm.trans (hA.trans h2)
  exact ⟨v.take (v.length - w.length), by
    calc v.take (v.length - w.length) ++ w
        = v.take (v.length - w.length) ++ v.drop (v.length - w.length) := by rw [hdrop]
      _ = v := List.take_append_drop _ _⟩

theorem q_add_right_eq_orig (e : SingleEdit α) : e.q + e.right.length = e.orig.length := by
  cases hk : e.kind with
  | ins c => rw [e.orig_ins hk, e.q_ins hk]; simp
  | del a => rw [e.orig_del hk, e.q_del hk]; simp; omega
  | sub a c => rw [e.orig_sub hk, e.q_sub hk]; simp; omega

theorem orig_getElem_eq_edited_lt_p (e : SingleEdit α) {i : ℕ} (hi : i < e.p) :
    e.orig[i]'(by have := e.p_le_q; have := e.q_add_right_eq_orig; omega) =
      e.edited[i]'(by have := e.p_le_qp; have := e.qp_add_right_eq_edited; omega) := by
  have hi' : i < e.left.length := by rwa [e.p_eq_length] at hi
  have h1 : (e.orig.take e.p)[i]'(by rw [e.orig_take_p]; exact hi') = e.left[i]'hi' := by
    simp [e.orig_take_p]
  have h2 : (e.edited.take e.p)[i]'(by rw [e.edited_take_p]; exact hi') = e.left[i]'hi' := by
    simp [e.edited_take_p]
  rw [List.getElem_take] at h1 h2
  exact h1.trans h2.symm

theorem occursAt_orig_of_left {e : SingleEdit α} {w : List α} {j : ℕ}
    (hj : OccursAt e.edited w j) (hend : j + w.length ≤ e.p) : OccursAt e.orig w j := by
  have hp_orig : e.p ≤ e.orig.length := by
    have := e.p_le_q; have := e.q_add_right_eq_orig; omega
  refine ⟨by omega, ?_⟩
  apply List.ext_getElem
  · simp; omega
  · intro t ht1 ht2
    rw [List.getElem_take, List.getElem_drop]
    have h1 := e.orig_getElem_eq_edited_lt_p (i := j + t) (by omega)
    exact h1.trans (occursAt_getElem hj t ht2)

theorem edited_getElem_eq_right {e : SingleEdit α} {t : ℕ} (ht : t < e.right.length) :
    e.edited[e.qp + t]'(by have := e.qp_add_right_eq_edited; omega) = e.right[t]'ht := by
  have := congrArg (fun l => l[t]?) e.edited_drop_qp
  rw [List.getElem?_drop, List.getElem?_eq_getElem (by have := e.qp_add_right_eq_edited; omega),
    List.getElem?_eq_getElem ht] at this
  exact Option.some.inj this

theorem orig_getElem_eq_right {e : SingleEdit α} {t : ℕ} (ht : t < e.right.length) :
    e.orig[e.q + t]'(by have := e.q_add_right_eq_orig; omega) = e.right[t]'ht := by
  have := congrArg (fun l => l[t]?) e.orig_drop_q
  rw [List.getElem?_drop, List.getElem?_eq_getElem (by have := e.q_add_right_eq_orig; omega),
    List.getElem?_eq_getElem ht] at this
  exact Option.some.inj this

theorem occursAt_orig_of_right {e : SingleEdit α} {w : List α} {j : ℕ}
    (hj : OccursAt e.edited w j) (hlo : e.qp ≤ j) : OccursAt e.orig w (e.q + (j - e.qp)) := by
  have hlen_ed := e.qp_add_right_eq_edited
  have hq_len := e.q_add_right_eq_orig
  have hj1 := hj.1
  refine ⟨by omega, ?_⟩
  apply List.ext_getElem
  · simp; omega
  · intro t ht1 ht2
    rw [List.getElem_take, List.getElem_drop]
    have htR : j - e.qp + t < e.right.length := by omega
    have hA := orig_getElem_eq_right (e := e) htR
    have hB := edited_getElem_eq_right (e := e) htR
    have hC := occursAt_getElem hj t ht2
    have h1 : e.orig[e.q + (j - e.qp) + t]'(by omega) =
        e.orig[e.q + (j - e.qp + t)]'(by omega) := by
      congr 1; omega
    have h2 : e.edited[e.qp + (j - e.qp + t)]'(by omega) = e.edited[j + t]'(by omega) := by
      congr 1; omega
    rw [h1, hA, ← hB, h2, hC]

theorem replicate_succ_not_infix_orig_of_not_rightMax [DecidableEq α] {e : SingleEdit α}
    {u : List α} {c : α} (hu_pos : 0 < u.length) (hnot_rm : ¬ RightMax e.orig u)
    (hu_rep : u = List.replicate u.length c) :
    ¬ List.replicate (u.length + 1) c <:+: e.orig := by
  intro hinf
  rcases infix_iff_exists_occursAt.mp hinf with ⟨j, hj⟩
  rcases e.orig_hasUniqueEndMarker with ⟨uT, _, hnd, hT⟩
  have hlenT : e.orig.length = uT.length + 1 := by rw [hT]; simp
  have hj_le : j + (u.length + 1) ≤ e.orig.length := by simpa using hj.1
  have hc_ne_end : c ≠ e.endMarker := by
    intro hce
    have hidx0 : e.orig[j]'(by omega) = c := by
      have := occursAt_getElem hj 0 (by simp); simpa using this
    have hj_lt : j < uT.length := by omega
    have hget : e.orig[j]'(by omega) = uT[j]'hj_lt := by
      simp [hT, List.getElem_append_left hj_lt]
    exact hnd (by rw [← hce, ← hidx0, hget]; exact List.getElem_mem hj_lt)
  have hex : ∃ r, j + u.length + 1 ≤ r ∧ ∃ hr : r < e.orig.length, e.orig[r]'hr ≠ c := by
    refine ⟨uT.length, ?_, by omega, ?_⟩
    · by_contra hgt
      have heq_end : j + u.length = uT.length := by omega
      have hch := occursAt_getElem hj u.length (by simp)
      rw [List.getElem_replicate] at hch
      have hget : e.orig[j + u.length]'(by omega) = e.endMarker := by simp [heq_end, hT]
      exact hc_ne_end (hch.symm.trans hget)
    · have : e.orig[uT.length]'(by omega) = e.endMarker := by simp [hT]
      rw [this]; exact hc_ne_end.symm
  classical
  let r := Nat.find hex
  have hr := Nat.find_spec hex
  have hr_ge : j + u.length + 1 ≤ r := hr.1
  rcases hr.2 with ⟨hr_lt, hr_ne⟩
  have hr_lt' : r < e.orig.length := hr_lt
  have hall_run : ∀ i, j ≤ i → (hi2 : i < r) → e.orig[i]'(by omega) = c := by
    intro i hi1 hi2
    by_cases hlt : i < j + u.length + 1
    · have := occursAt_getElem hj (i - j) (by simp; omega)
      simpa [Nat.add_sub_cancel' hi1, List.getElem_replicate] using this
    · by_contra hne
      exact Nat.find_min hex (m := i) hi2 ⟨by omega, by omega, hne⟩
  have hu_c : (u ++ [c]) <:+: e.orig := by rw [hu_rep, ← List.replicate_succ']; exact hinf
  have hu_d : (u ++ [e.orig[r]'hr_lt]) <:+: e.orig := by
    refine infix_iff_exists_occursAt.mpr ⟨r - u.length, occursAt_append_singleton_iff.mpr ⟨?_, ?_⟩⟩
    · refine ⟨by omega, ?_⟩
      apply List.ext_getElem (by simp; omega)
      intro i hi1 hi2
      rw [List.getElem_take, List.getElem_drop]
      have h3 : u[i]'hi2 = c := by
        have h := congrArg (fun l => l[i]?) hu_rep
        rw [List.getElem?_eq_getElem hi2,
          List.getElem?_eq_getElem (by simp only [List.length_replicate]; exact hi2),
          List.getElem_replicate] at h
        exact Option.some.inj h
      rw [h3]
      exact hall_run (r - u.length + i) (by omega) (by omega)
    · rw [Nat.sub_add_cancel (by omega)]; exact ⟨hr_lt, rfl⟩
  exact hnot_rm ⟨(List.prefix_append u _).isInfix.trans hu_c,
    Or.inl (two_le_card_rightExts_iff.mpr ⟨c, e.orig[r]'hr_lt, hr_ne.symm, hu_c, hu_d⟩)⟩

/-! ## Basic Crossing Geometry of `N₃B` -/

theorem mem_N3B_props [DecidableEq α] {e : SingleEdit α} {x : List α} (hx : x ∈ e.N3B) :
    MaximalRepeat e.edited x ∧ ¬ LeftMax e.orig x ∧ ¬ RightMax e.orig x ∧
      rightExts e.edited x ⊆ e.crossingRightExts x := by
  rw [mem_N3B, mem_N3, Finset.mem_union, mem_N1, mem_N2] at hx
  rcases hx with ⟨⟨hxN, hnot12⟩, hsub⟩
  have hmr : MaximalRepeat e.edited x := mem_maximalRepeatSet.mp (Finset.mem_sdiff.mp hxN).1
  exact ⟨hmr, fun hlm => hnot12 (Or.inr ⟨hxN, hlm⟩), fun hrm => hnot12 (Or.inl ⟨hxN, hrm⟩), hsub⟩

theorem length_pos_of_mem_N3B [DecidableEq α] {e : SingleEdit α} {x : List α}
    (hx : x ∈ e.N3B) : 0 < x.length := by
  have h := mem_N3B_props hx
  by_contra h0
  have hnil : x = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hnil
  exact h.2.1 ⟨List.nil_infix, Or.inr List.nil_prefix⟩

theorem crossingBegPos_nonempty_of_mem_N3B [DecidableEq α] {e : SingleEdit α}
    {x : List α} (hx : x ∈ e.N3B) : (e.crossingBegPos x).Nonempty := by
  have h := mem_N3B_props hx
  have h2 : 2 ≤ (rightExts e.edited x).card :=
    fact_outdegree e.edited_hasUniqueEndMarker (mem_maximalRepeatSet.mpr h.1)
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (rightExts e.edited x).card)
  have hac := h.2.2.2 ha
  rw [mem_crossingRightExts] at hac
  rcases hac.2 with ⟨j, hj, _⟩
  exact ⟨j, hj⟩

/-- Leftmost crossing starting position `j₀(x)` of `x ∈ N₃B` in `T'`. -/
def j0 [DecidableEq α] (e : SingleEdit α) (x : List α) : ℕ :=
  if h : (e.crossingBegPos x).Nonempty then (e.crossingBegPos x).min' h else 0

/-- Rightmost crossing starting position `j_R(x)` of `x ∈ N₃B` in `T'`. -/
def jR [DecidableEq α] (e : SingleEdit α) (x : List α) : ℕ :=
  if h : (e.crossingBegPos x).Nonempty then (e.crossingBegPos x).max' h else 0

/-- Leftmost crossing end position `k₀(x) = j₀(x) + |x|`. -/
@[expose] def k0 [DecidableEq α] (e : SingleEdit α) (x : List α) : ℕ := e.j0 x + x.length

/-- Rightmost crossing end position `k_R(x) = j_R(x) + |x|`. -/
@[expose] def kR [DecidableEq α] (e : SingleEdit α) (x : List α) : ℕ := e.jR x + x.length

/-- Crossing span `s(x) = j_R(x) - j₀(x)`. -/
@[expose] def shift [DecidableEq α] (e : SingleEdit α) (x : List α) : ℕ := e.jR x - e.j0 x

/-- Shifted right-node length `a(u) = s(u) - (qp - p)` on `N_pos`. -/
@[expose] def aVal [DecidableEq α] (e : SingleEdit α) (x : List α) : ℕ := e.shift x - (e.qp - e.p)

theorem aVal_eq [DecidableEq α] (e : SingleEdit α) (x : List α) :
    e.aVal x = e.shift x - (e.qp - e.p) := rfl

/-- Right-suffix length `s₀(u) = k₀(u) - qp` on `N_pos`. -/
@[expose] def s0Val [DecidableEq α] (e : SingleEdit α) (x : List α) : ℕ := e.k0 x - e.qp

/-- Right-extension length `b(z) = |rexp_T(rightPart(k_R(z)))|` on `N_p`. -/
def bVal [DecidableEq α] (e : SingleEdit α) (x : List α) : ℕ :=
  (rexp e.orig (e.rightPart (e.kR x))).length

theorem k0_eq [DecidableEq α] (e : SingleEdit α) (x : List α) :
    e.k0 x = e.j0 x + x.length := by rfl

theorem kR_eq [DecidableEq α] (e : SingleEdit α) (x : List α) :
    e.kR x = e.jR x + x.length := by rfl

theorem shift_eq [DecidableEq α] (e : SingleEdit α) (x : List α) :
    e.shift x = e.jR x - e.j0 x := by rfl

theorem j0_mem_crossing [DecidableEq α] {e : SingleEdit α} {x : List α} (hx : x ∈ e.N3B) :
    e.j0 x ∈ e.crossingBegPos x := by
  have hne := crossingBegPos_nonempty_of_mem_N3B hx
  simp only [j0, hne, ↓reduceDIte]
  exact Finset.min'_mem _ hne

theorem jR_mem_crossing [DecidableEq α] {e : SingleEdit α} {x : List α} (hx : x ∈ e.N3B) :
    e.jR x ∈ e.crossingBegPos x := by
  have hne := crossingBegPos_nonempty_of_mem_N3B hx
  simp only [jR, hne, ↓reduceDIte]
  exact Finset.max'_mem _ hne

theorem j0_le_of_mem_crossing [DecidableEq α] {e : SingleEdit α} {x : List α} {j : ℕ}
    (hj : j ∈ e.crossingBegPos x) : e.j0 x ≤ j := by
  have hne : (e.crossingBegPos x).Nonempty := ⟨j, hj⟩
  simp only [j0, hne, ↓reduceDIte]
  exact Finset.min'_le _ j hj

theorem le_jR_of_mem_crossing [DecidableEq α] {e : SingleEdit α} {x : List α} {j : ℕ}
    (hj : j ∈ e.crossingBegPos x) : j ≤ e.jR x := by
  have hne : (e.crossingBegPos x).Nonempty := ⟨j, hj⟩
  simp only [jR, hne, ↓reduceDIte]
  exact Finset.le_max' _ j hj

theorem occursAt_j0 [DecidableEq α] {e : SingleEdit α} {x : List α} (hx : x ∈ e.N3B) :
    OccursAt e.edited x (e.j0 x) :=
  mem_begPos.mp (Finset.mem_filter.mp (j0_mem_crossing hx)).1

theorem occursAt_jR [DecidableEq α] {e : SingleEdit α} {x : List α} (hx : x ∈ e.N3B) :
    OccursAt e.edited x (e.jR x) :=
  mem_begPos.mp (Finset.mem_filter.mp (jR_mem_crossing hx)).1

theorem crossing_j0 [DecidableEq α] {e : SingleEdit α} {x : List α} (hx : x ∈ e.N3B) :
    e.IsCrossing (e.j0 x) (e.k0 x) :=
  (Finset.mem_filter.mp (j0_mem_crossing hx)).2

theorem crossing_jR [DecidableEq α] {e : SingleEdit α} {x : List α} (hx : x ∈ e.N3B) :
    e.IsCrossing (e.jR x) (e.kR x) :=
  (Finset.mem_filter.mp (jR_mem_crossing hx)).2

private theorem occ_end_lt_edited_len [DecidableEq α] {e : SingleEdit α} {x : List α} {j : ℕ}
    (hx : x ∈ e.N3B) (ho : OccursAt e.edited x j) : j + x.length < e.edited.length := by
  have h := mem_N3B_props hx
  by_contra hge
  have heq : j + x.length = e.edited.length := by have := ho.1; omega
  have hxpos := length_pos_of_mem_N3B hx
  rcases e.edited_hasUniqueEndMarker with ⟨u, _, hnd, hT⟩
  have hlenT : e.edited.length = u.length + 1 := by rw [hT]; simp
  have hd_mem : e.endMarker ∈ x := by
    have hlast := occursAt_getElem ho (x.length - 1) (by omega)
    have hidx : j + (x.length - 1) = u.length := by omega
    have hget : e.edited[u.length]'(by omega) = e.endMarker := by simp [hT]
    have hxlast : x[x.length - 1]'(by omega) = e.endMarker := by
      rw [← hlast]; simpa [hidx] using hget
    rw [← hxlast]
    exact List.getElem_mem (by omega)
  have h2 : 2 ≤ (rightExts e.edited x).card :=
    fact_outdegree e.edited_hasUniqueEndMarker (mem_maximalRepeatSet.mpr h.1)
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (rightExts e.edited x).card)
  rcases infix_iff_exists_occursAt.mp (mem_rightExts.mp ha) with ⟨j', hj'⟩
  have hlt : j' + x.length < e.edited.length := by have := hj'.1; simp at this; omega
  have hocc_x := (occursAt_append_singleton_iff.mp hj').1
  have hx_in_u : x <:+: u := by
    have hu_occ : OccursAt e.edited u 0 := ⟨by omega, by simp [hT]⟩
    exact infix_of_occursAt_sub hocc_x hu_occ (Nat.zero_le _) (by omega)
  exact hnd (hx_in_u.subset hd_mem)

theorem k0_lt_edited_len [DecidableEq α] {e : SingleEdit α} {x : List α} (hx : x ∈ e.N3B) :
    e.k0 x < e.edited.length :=
  occ_end_lt_edited_len hx (occursAt_j0 hx)

theorem kR_lt_edited_len [DecidableEq α] {e : SingleEdit α} {x : List α} (hx : x ∈ e.N3B) :
    e.kR x < e.edited.length :=
  occ_end_lt_edited_len hx (occursAt_jR hx)

theorem c0_ne_cR [DecidableEq α] {e : SingleEdit α} {x : List α} (hx : x ∈ e.N3B) :
    e.edited[e.k0 x]'(k0_lt_edited_len hx) ≠ e.edited[e.kR x]'(kR_lt_edited_len hx) := by
  have h := mem_N3B_props hx
  have h2 : 2 ≤ (rightExts e.edited x).card :=
    fact_outdegree e.edited_hasUniqueEndMarker (mem_maximalRepeatSet.mpr h.1)
  rcases two_le_card_rightExts_iff.mp h2 with ⟨a, b, hab, ha, hb⟩
  have hcr : ∀ c, (x ++ [c]) <:+: e.edited →
      c = e.edited[e.k0 x]'(k0_lt_edited_len hx) ∨
        c = e.edited[e.kR x]'(kR_lt_edited_len hx) := by
    intro c hc
    have hcm := h.2.2.2 (mem_rightExts.mpr hc)
    rw [mem_crossingRightExts] at hcm
    rcases hcm.2 with ⟨j, hj, hocc⟩
    have hj_lo : e.j0 x ≤ j := j0_le_of_mem_crossing hj
    have hj_hi : j ≤ e.jR x := le_jR_of_mem_crossing hj
    rcases (occursAt_append_singleton_iff.mp hocc).2 with ⟨hlen_j, hch_j⟩
    by_cases h1 : j = e.j0 x
    · left; subst h1; exact hch_j.symm
    · by_cases h2' : j = e.jR x
      · right; subst h2'; exact hch_j.symm
      · left
        have h3 := e.three_crossing_rightChar_eq (occursAt_j0 hx)
          (occursAt_append_singleton_iff.mp hocc).1 (occursAt_jR hx) (by omega) (by omega)
          (crossing_j0 hx).2 (crossing_jR hx).1 (k0_lt_edited_len hx) hlen_j
        exact hch_j.symm.trans h3.symm
  intro heq
  rcases hcr a ha with ha0 | haR <;> rcases hcr b hb with hb0 | hbR
  · exact hab (ha0.trans hb0.symm)
  · exact hab (ha0.trans (heq.trans hbR.symm))
  · exact hab (haR.trans (heq.symm.trans hb0.symm))
  · exact hab (haR.trans hbR.symm)

theorem j0_lt_jR [DecidableEq α] {e : SingleEdit α} {x : List α} (hx : x ∈ e.N3B) :
    e.j0 x < e.jR x := by
  have hle : e.j0 x ≤ e.jR x := j0_le_of_mem_crossing (jR_mem_crossing hx)
  have hne : e.j0 x ≠ e.jR x := by
    intro heq
    have hk : e.k0 x = e.kR x := by simp [k0, kR, heq]
    exact c0_ne_cR hx (by congr 1)
  omega

theorem shift_pos [DecidableEq α] {e : SingleEdit α} {x : List α} (hx : x ∈ e.N3B) :
    0 < e.shift x := by
  have := j0_lt_jR hx; simp [shift]; omega

theorem k0_add_shift [DecidableEq α] {e : SingleEdit α} {x : List α} (hx : x ∈ e.N3B) :
    e.k0 x + e.shift x = e.kR x := by
  have := j0_lt_jR hx; simp [k0, kR, shift]; omega

theorem edited_getElem_add_shift [DecidableEq α] {e : SingleEdit α} {x : List α}
    (hx : x ∈ e.N3B) {i : ℕ} (hlo : e.j0 x ≤ i) (hhi : i < e.k0 x)
    (hi1 : i < e.edited.length) (hi2 : i + e.shift x < e.edited.length) :
    e.edited[i]'hi1 = e.edited[i + e.shift x]'hi2 := by
  have ho0 := occursAt_j0 hx
  have hoR := occursAt_jR hx
  have h1 := occursAt_getElem ho0 (i - e.j0 x) (by simp [k0] at hhi; omega)
  have h2 := occursAt_getElem hoR (i - e.j0 x) (by simp [k0] at hhi; omega)
  have hs := j0_lt_jR hx
  have heq2 : e.jR x + (i - e.j0 x) = i + e.shift x := by simp [shift]; omega
  calc
    e.edited[i]'hi1 = e.edited[e.j0 x + (i - e.j0 x)]'(by omega) := by congr 1; omega
    _ = x[i - e.j0 x]'(by simp [k0] at hhi; omega) := h1
    _ = e.edited[e.jR x + (i - e.j0 x)]'(by omega) := h2.symm
    _ = e.edited[i + e.shift x]'hi2 := by congr 1

theorem occursAt_shift_of_mem_N3B [DecidableEq α] {e : SingleEdit α} {x w : List α}
    (hx : x ∈ e.N3B) {a : ℕ} (ha : OccursAt e.edited w a) (hlo : e.j0 x ≤ a)
    (hhi : a + w.length ≤ e.k0 x) : OccursAt e.edited w (a + e.shift x) := by
  have hkR := kR_lt_edited_len hx
  have hks := k0_add_shift hx
  refine ⟨by omega, ?_⟩
  apply List.ext_getElem
  · simp; omega
  · intro t ht1 ht2
    rw [List.getElem_take, List.getElem_drop]
    have h1 := edited_getElem_add_shift hx (i := a + t) (by omega) (by omega)
      (by omega) (by omega)
    have h2 := occursAt_getElem ha t ht2
    rw [← h2]
    have : a + e.shift x + t = a + t + e.shift x := by omega
    simpa [this] using h1.symm

theorem occursAt_sub_shift_of_mem_N3B [DecidableEq α] {e : SingleEdit α} {x w : List α}
    (hx : x ∈ e.N3B) {a : ℕ} (ha : OccursAt e.edited w a) (hlo : e.jR x ≤ a)
    (hhi : a + w.length ≤ e.kR x) : OccursAt e.edited w (a - e.shift x) := by
  have hkR := kR_lt_edited_len hx
  have hks := k0_add_shift hx
  have hlt := j0_lt_jR hx
  refine ⟨by simp [shift] at *; omega, ?_⟩
  apply List.ext_getElem
  · simp [shift] at *; omega
  · intro t ht1 ht2
    rw [List.getElem_take, List.getElem_drop]
    have h1 := edited_getElem_add_shift hx (i := a - e.shift x + t) (by simp [shift] at *; omega)
      (by simp [k0, kR, shift] at *; omega) (by simp [shift] at *; omega)
      (by simp [shift] at *; omega)
    have h2 := occursAt_getElem ha t ht2
    rw [← h2]
    have : a - e.shift x + t + e.shift x = a + t := by simp [shift] at *; omega
    simpa [this] using h1

theorem hasPeriod_slice_of_mem_N3B [DecidableEq α] {e : SingleEdit α} {x : List α}
    (hx : x ∈ e.N3B) {L R : ℕ} (hL : e.j0 x ≤ L) (hR : R ≤ e.kR x) :
    HasPeriod ((e.edited.drop L).take (R - L)) (e.shift x) := by
  intro i hi
  have hkR := kR_lt_edited_len hx
  have hks := k0_add_shift hx
  have hlen : ((e.edited.drop L).take (R - L)).length = R - L := by
    rw [List.length_take, List.length_drop]; omega
  rw [hlen] at hi
  simp only [List.getElem_take, List.getElem_drop]
  have h := edited_getElem_add_shift hx (i := L + i) (by omega) (by omega) (by omega) (by omega)
  have heq : L + (i + e.shift x) = L + i + e.shift x := by omega
  simpa [heq] using h

theorem exists_noncrossing_left_of_same_crossing_left [DecidableEq α]
    {e : SingleEdit α} {x : List α} (hx : x ∈ e.N3B) (hj0 : 0 < e.j0 x)
    (hsame : e.edited[e.j0 x - 1]'(by
        have := (occursAt_j0 hx).1; have := length_pos_of_mem_N3B hx; omega) =
      e.edited[e.jR x - 1]'(by
        have := (occursAt_jR hx).1; have := length_pos_of_mem_N3B hx; omega)) :
    x <+: e.orig ∨ ∃ b : α,
      b ≠ e.edited[e.j0 x - 1]'(by
        have := (occursAt_j0 hx).1; have := length_pos_of_mem_N3B hx; omega) ∧
        (b :: x) <:+: e.orig := by
  have hlen0 : e.j0 x - 1 < e.edited.length := by
    have := (occursAt_j0 hx).1; have := length_pos_of_mem_N3B hx; omega
  set cL := e.edited[e.j0 x - 1]'hlen0
  have hall_cr : ∀ j ∈ e.crossingBegPos x,
      0 < j ∧ ∃ h : j - 1 < e.edited.length, e.edited[j - 1]'h = cL := by
    intro j hj
    have hlo : e.j0 x ≤ j := j0_le_of_mem_crossing hj
    have hhi : j ≤ e.jR x := le_jR_of_mem_crossing hj
    have hocc : OccursAt e.edited x j := mem_begPos.mp (Finset.mem_filter.mp hj).1
    have hlenj : j - 1 < e.edited.length := by
      have := hocc.1; have := length_pos_of_mem_N3B hx; omega
    refine ⟨by omega, hlenj, ?_⟩
    by_cases h1 : j = e.j0 x
    · subst h1; rfl
    · by_cases h2 : j = e.jR x
      · subst h2; exact hsame.symm
      · have h3 := e.three_crossing_leftChar_eq (occursAt_j0 hx) hocc (occursAt_jR hx)
          (by omega) (by omega) (crossing_j0 hx).2 (crossing_jR hx).1 hlenj
          (by have := (occursAt_jR hx).1; have := length_pos_of_mem_N3B hx; omega)
        exact h3.trans hsame.symm
  have hlm := (mem_N3B_props hx).1.1.1
  rcases hlm.2 with h2 | hpre
  · rcases two_le_card_leftExts_iff.mp h2 with ⟨a, b, hab, ha, hb⟩
    have hpick : ∃ d, d ≠ cL ∧ (d :: x) <:+: e.edited :=
      if had : a = cL then ⟨b, had ▸ hab.symm, hb⟩ else ⟨a, had, ha⟩
    rcases hpick with ⟨d, hdc, hdx⟩
    rcases infix_iff_exists_occursAt.mp hdx with ⟨j, hj⟩
    have hocc_x := (occursAt_cons_iff.mp hj).1
    rcases (occursAt_cons_iff.mp hj).2 with ⟨hlen_j, hch_j⟩
    have hnot_cr : ¬ e.IsCrossing (j + 1) (j + 1 + x.length) := by
      intro hcr
      have hmem : j + 1 ∈ e.crossingBegPos x :=
        Finset.mem_filter.mpr ⟨mem_begPos.mpr hocc_x, hcr⟩
      rcases (hall_cr (j + 1) hmem).2 with ⟨_, hch'⟩
      exact hdc (hch_j.symm.trans (by simpa using hch'))
    rw [isCrossing_iff] at hnot_cr
    push Not at hnot_cr
    right
    refine ⟨d, hdc, ?_⟩
    by_cases hlt : j + 1 ≤ e.qp
    · exact infix_iff_exists_occursAt.mpr
        ⟨j, occursAt_orig_of_left hj (by have := hnot_cr hlt; simp; omega)⟩
    · exact infix_iff_exists_occursAt.mpr
        ⟨e.q + (j - e.qp), occursAt_orig_of_right hj (by omega)⟩
  · have h0 : OccursAt e.edited x 0 := by
      rcases hpre with ⟨v, hv⟩
      exact occursAt_iff_exists.mpr ⟨[], v, by simpa using hv.symm, rfl⟩
    have hnot_cr : ¬ e.IsCrossing 0 (0 + x.length) := by
      intro hcr
      have hmem : 0 ∈ e.crossingBegPos x := Finset.mem_filter.mpr ⟨mem_begPos.mpr h0, hcr⟩
      have := j0_le_of_mem_crossing hmem
      omega
    rw [isCrossing_iff] at hnot_cr
    have hend : x.length < e.p := by
      have : ¬ (0 ≤ e.qp ∧ e.p ≤ 0 + x.length) := hnot_cr
      omega
    left
    rcases occursAt_iff_exists.mp (occursAt_orig_of_left h0 (by omega)) with ⟨u, v, hT, hu⟩
    have hu0 : u = [] := List.eq_nil_of_length_eq_zero hu
    subst hu0
    exact ⟨v, by simpa using hT.symm⟩

/-! ## Partition `N₃B = N_p ⊔ N_pos`, Lemma 1, and `N_p` Domination -/

/-- Elements of `N₃B` whose leftmost crossing occurrence ends exactly at `p`. -/
@[expose] def Np [DecidableEq α] (e : SingleEdit α) : Finset (List α) :=
  e.N3B.filter fun x => e.k0 x = e.p

/-- Elements of `N₃B` whose leftmost crossing occurrence ends strictly past `p`. -/
@[expose] def Npos [DecidableEq α] (e : SingleEdit α) : Finset (List α) :=
  e.N3B.filter fun x => e.p < e.k0 x

theorem mem_Npos [DecidableEq α] {e : SingleEdit α} {x : List α} :
    x ∈ e.Npos ↔ x ∈ e.N3B ∧ e.p < e.k0 x := Finset.mem_filter

/-- `M := a(N_pos)` and `S₀ := s₀(N_pos)`. -/
@[expose] def Mset [DecidableEq α] (e : SingleEdit α) : Finset ℕ := e.Npos.image e.aVal

theorem mem_Mset [DecidableEq α] {e : SingleEdit α} {m : ℕ} :
    m ∈ e.Mset ↔ ∃ u ∈ e.Npos, e.aVal u = m := Finset.mem_image

/-- Image of `N_pos` under `s₀`. -/
@[expose] def S0set [DecidableEq α] (e : SingleEdit α) : Finset ℕ := e.Npos.image e.s0Val

theorem N3B_eq_Np_union_Npos [DecidableEq α] (e : SingleEdit α) :
    e.N3B = e.Np ∪ e.Npos ∧ Disjoint e.Np e.Npos := by
  constructor
  · ext x
    simp only [Np, Npos, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx
      have hp : e.p ≤ e.k0 x := (crossing_j0 hx).2
      rcases eq_or_lt_of_le hp with h | h
      · exact Or.inl ⟨hx, h.symm⟩
      · exact Or.inr ⟨hx, h⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  · rw [Finset.disjoint_left]
    intro x h1 h2
    rw [Np, Finset.mem_filter] at h1
    rw [Npos, Finset.mem_filter] at h2
    omega

theorem mem_Npos_props [DecidableEq α] {e : SingleEdit α} {u : List α} (hu : u ∈ e.Npos) :
    u ∈ e.N3B ∧ e.qp ≤ e.k0 u ∧ e.shift u ≤ u.length := by
  rw [Npos, Finset.mem_filter] at hu
  have hqp1 := e.qp_le_p_add_one
  have hjR := (crossing_jR hu.1).1
  have hj0 := j0_lt_jR hu.1
  refine ⟨hu.1, by omega, ?_⟩
  simp only [shift, k0] at *; omega

theorem k0_sub_p_eq [DecidableEq α] {e : SingleEdit α} {u : List α} (hu : u ∈ e.Npos) :
    e.k0 u = e.qp + e.s0Val u := by
  have h := (mem_Npos_props hu).2.1
  simp [s0Val]; omega

theorem shift_eq_aVal_add [DecidableEq α] {e : SingleEdit α} {u : List α} (hu : u ∈ e.Npos) :
    e.shift u = e.aVal u + (e.qp - e.p) := by
  have hs := shift_pos (mem_Npos_props hu).1
  have hqp1 := e.qp_le_p_add_one
  simp [aVal]; omega

/-- **Lemma 1 (`j0_gt_sub_shift_of_kR_lt`)**: for `u, v ∈ N_pos` with `k_R(u) < k_R(v)`,
`k₀(u) - s(v) < j₀(u)`, hence `j₀(v) < j₀(u)` and `k_R(u) < qp + s(v)`. -/
theorem j0_gt_sub_shift_of_kR_lt [DecidableEq α] {e : SingleEdit α} {u v : List α}
    (hu : u ∈ e.Npos) (hv : v ∈ e.Npos) (hk : e.kR u < e.kR v) :
    e.k0 u < e.j0 u + e.shift v ∧ e.j0 v < e.j0 u ∧ e.kR u < e.qp + e.shift v := by
  have huP := mem_Npos_props hu
  have hvP := mem_Npos_props hv
  have hjRv : e.jR v ≤ e.qp := (crossing_jR hvP.1).1
  have hku := k0_add_shift huP.1
  have hkv := k0_add_shift hvP.1
  have hsu := shift_pos huP.1
  have hsv := shift_pos hvP.1
  have hlt_v := j0_lt_jR hvP.1
  have h1 : e.k0 u < e.j0 u + e.shift v := by
    by_contra hge
    push Not at hge
    have hlen_u := kR_lt_edited_len huP.1
    have hlen_v := kR_lt_edited_len hvP.1
    have hA : e.edited[e.k0 u - e.shift v]'(by omega) =
        e.edited[e.k0 u]'(k0_lt_edited_len huP.1) := by
      have := edited_getElem_add_shift hvP.1 (i := e.k0 u - e.shift v)
        (by simp [shift] at *; omega) (by omega) (by omega) (by omega)
      simpa [Nat.sub_add_cancel (by simp [shift] at *; omega : e.shift v ≤ e.k0 u)] using this
    have hB : e.edited[e.k0 u - e.shift v]'(by omega) =
        e.edited[e.kR u - e.shift v]'(by omega) := by
      have := edited_getElem_add_shift huP.1 (i := e.k0 u - e.shift v)
        (by omega) (by omega) (by omega) (by omega)
      have hsv_le : e.shift v ≤ e.k0 u := by omega
      have heq : e.k0 u - e.shift v + e.shift u = e.kR u - e.shift v := by omega
      simpa [heq] using this
    have hC : e.edited[e.kR u - e.shift v]'(by omega) =
        e.edited[e.kR u]'(kR_lt_edited_len huP.1) := by
      have := edited_getElem_add_shift hvP.1 (i := e.kR u - e.shift v)
        (by simp [shift] at *; omega) (by omega) (by omega) (by omega)
      simpa [Nat.sub_add_cancel (by simp [shift] at *; omega : e.shift v ≤ e.kR u)] using this
    exact c0_ne_cR huP.1 (hA.symm.trans (hB.trans hC))
  have h2 : e.j0 v < e.j0 u := by
    have : e.j0 v + e.shift v = e.jR v := by simp [shift]; omega
    omega
  have h3 : e.kR u < e.qp + e.shift v := by
    have hjRu : e.jR u ≤ e.qp := (crossing_jR huP.1).1
    have : e.j0 u + e.shift u = e.jR u := by have := j0_lt_jR huP.1; simp [shift]; omega
    omega
  exact ⟨h1, h2, h3⟩

theorem zero_mem_rightNodes [DecidableEq α] (e : SingleEdit α) : 0 ∈ e.rightNodes := by
  rw [mem_rightNodes]
  refine ⟨List.length_pos_of_ne_nil e.right_nonempty, ?_⟩
  rcases e.orig_hasUniqueEndMarker with ⟨u, hune, hnd, hT⟩
  rcases List.exists_cons_of_ne_nil hune with ⟨c, cs, rfl⟩
  refine ⟨List.nil_infix, Or.inl (two_le_card_rightExts_iff.mpr ⟨c, e.endMarker, ?_, ?_, ?_⟩)⟩
  · intro heq; exact hnd (heq ▸ List.mem_cons_self)
  · rw [hT]; exact ⟨[], cs ++ [e.endMarker], by simp⟩
  · rw [hT]; exact ⟨c :: cs, [], by simp⟩

theorem rexp_right_take_eq [DecidableEq α] {e : SingleEdit α} {m : ℕ} (hm : m ≤ e.right.length) :
    rexp e.orig (e.right.take m) = e.right.take (rexp e.orig (e.right.take m)).length := by
  have hq_len := e.q_add_right_eq_orig
  have hocc : OccursAt e.orig (e.right.take m) e.q := by
    refine ⟨by simp [List.length_take_of_le hm]; omega, ?_⟩
    rw [e.orig_drop_q, List.length_take_of_le hm]
  have hinf : e.right.take m <:+: e.orig := infix_iff_exists_occursAt.mpr ⟨e.q, hocc⟩
  have hocc_r : OccursAt e.orig (rexp e.orig (e.right.take m)) e.q :=
    mem_begPos.mp ((begPos_rexp hinf).symm ▸ mem_begPos.mpr hocc)
  have h2 := hocc_r.2
  rw [e.orig_drop_q] at h2
  exact h2.symm

theorem bVal_ge_sub_qp [DecidableEq α] {e : SingleEdit α} {z : List α} (hz : z ∈ e.Np) :
    e.kR z - e.qp ≤ e.bVal z := by
  have hrm_eq : e.rightPart (e.kR z) = e.right.take (e.kR z - e.qp) :=
    e.rightPart_eq_take_right _
  have hm_lt : e.kR z - e.qp < e.right.length := by
    have := kR_lt_edited_len (Finset.mem_filter.mp hz).1
    have := e.qp_add_right_eq_edited
    have := List.length_pos_of_ne_nil e.right_nonempty; omega
  have hinf : e.right.take (e.kR z - e.qp) <:+: e.orig :=
    (List.take_prefix _ e.right).isInfix.trans e.right_infix_orig
  have hpre := (rexp_prefix hinf).length_le
  rw [List.length_take_of_le (le_of_lt hm_lt)] at hpre
  simpa only [bVal, hrm_eq] using hpre

theorem bVal_mem_rightNodes [DecidableEq α] {e : SingleEdit α} {z : List α} (hz : z ∈ e.Np) :
    e.bVal z ∈ e.rightNodes := by
  rw [Np, Finset.mem_filter] at hz
  have hkR := kR_lt_edited_len hz.1
  have hlen_ed := e.qp_add_right_eq_edited
  have hq_len := e.q_add_right_eq_orig
  set m := e.kR z - e.qp
  have hm_lt : m < e.right.length := by
    have := List.length_pos_of_ne_nil e.right_nonempty; omega
  have hrm_eq : e.rightPart (e.kR z) = e.right.take m := e.rightPart_eq_take_right _
  have hinf : e.right.take m <:+: e.orig :=
    (List.take_prefix m e.right).isInfix.trans e.right_infix_orig
  have hrexp_eq := rexp_right_take_eq (e := e) (le_of_lt hm_lt)
  have hrm := rexp_rightMax hinf
  rw [hrexp_eq] at hrm
  rw [mem_rightNodes]
  refine ⟨?_, by simpa only [bVal, hrm_eq] using hrm⟩
  simp only [bVal, hrm_eq]
  have hocc_q : OccursAt e.orig (e.right.take m) e.q :=
    ⟨by simp [List.length_take_of_le (le_of_lt hm_lt)]; omega,
     by rw [e.orig_drop_q, List.length_take_of_le (le_of_lt hm_lt)]⟩
  have hle : (rexp e.orig (e.right.take m)).length ≤ e.right.length := by
    have hocc_r : OccursAt e.orig (rexp e.orig (e.right.take m)) e.q :=
      mem_begPos.mp ((begPos_rexp hinf).symm ▸ mem_begPos.mpr hocc_q)
    have := hocc_r.1; omega
  by_cases hm0 : m = 0
  · have h0 : rexp e.orig (e.right.take 0) = [] := by
      simpa using rexp_eq_self ((mem_rightNodes.mp (zero_mem_rightNodes e)).2)
    rw [hm0, h0]; simp [List.length_pos_of_ne_nil e.right_nonempty]
  · have hjRz := (crossing_jR hz.1).1
    have hks := k0_add_shift hz.1
    have hm_le_p : m ≤ e.p := by
      have := hz.2; have := k0_eq e z; have := kR_eq e z; omega
    have hocc_r_ed : OccursAt e.edited (e.right.take m) e.qp :=
      ⟨by simp [List.length_take_of_le (le_of_lt hm_lt)]; omega,
       by rw [e.edited_drop_qp, List.length_take_of_le (le_of_lt hm_lt)]⟩
    have hocc_l_ed : OccursAt e.edited (e.right.take m) (e.p - m) := by
      have h1 := occursAt_sub_shift_of_mem_N3B hz.1 hocc_r_ed hjRz
        (by rw [List.length_take_of_le (le_of_lt hm_lt)]; omega)
      have heq : e.qp - e.shift z = e.p - m := by omega
      rwa [heq] at h1
    have hocc_l_or : OccursAt e.orig (e.right.take m) (e.p - m) :=
      occursAt_orig_of_left hocc_l_ed (by rw [List.length_take_of_le (le_of_lt hm_lt)]; omega)
    have hocc_rexp_l : OccursAt e.orig (rexp e.orig (e.right.take m)) (e.p - m) :=
      mem_begPos.mp ((begPos_rexp hinf).symm ▸ mem_begPos.mpr hocc_l_or)
    by_contra hge
    have heq_len : (rexp e.orig (e.right.take m)).length = e.right.length := by omega
    have hrexp_r : rexp e.orig (e.right.take m) = e.right := by
      rw [hrexp_eq, heq_len, List.take_length]
    rw [hrexp_r] at hocc_rexp_l
    rcases e.orig_hasUniqueEndMarker with ⟨u, _, hnd, hT⟩
    have hlenT : e.orig.length = u.length + 1 := by rw [hT]; simp
    have hpos := List.length_pos_of_ne_nil e.right_nonempty
    have hlt_q : e.p - m < e.q := by have := e.p_le_q; omega
    have hlast_idx : e.p - m + (e.right.length - 1) < u.length := by omega
    have hd_eq : e.orig[e.p - m + (e.right.length - 1)]'(by omega) = e.endMarker := by
      have h1 := occursAt_getElem hocc_rexp_l (e.right.length - 1) (by omega)
      have h2 : e.right[e.right.length - 1]'(by omega) = e.endMarker := by
        rw [← List.getLast_eq_getElem e.right_nonempty]; exact e.endMarker_at_end
      exact h1.trans h2
    have h1 : e.orig[e.p - m + (e.right.length - 1)]'(by omega) =
        u[e.p - m + (e.right.length - 1)]'hlast_idx := by
      simp [hT, List.getElem_append_left hlast_idx]
    exact hnd (by rw [← hd_eq, h1]; exact List.getElem_mem hlast_idx)

private theorem fine_wilf_kill_Np [DecidableEq α] {e : SingleEdit α} {z : List α}
    (hz : z ∈ e.Np) {L s : ℕ} (hs : 0 < s) (hLz : e.j0 z ≤ L) (hLp : L ≤ e.p)
    (hLs : L + s ≤ e.kR z) (hper_s : HasPeriod ((e.edited.drop L).take (e.kR z - L)) s)
    (hlen : e.shift z + s - 1 ≤ e.kR z - L)
    (hshift_kR : e.edited[e.kR z]'(kR_lt_edited_len (Finset.mem_filter.mp hz).1) =
      e.edited[e.kR z - s]'(by have := kR_lt_edited_len (Finset.mem_filter.mp hz).1; omega)) :
    False := by
  rw [Np, Finset.mem_filter] at hz
  have hsz := shift_pos hz.1
  have hkRz := kR_lt_edited_len hz.1
  have hks := k0_add_shift hz.1
  have hper_z : HasPeriod ((e.edited.drop L).take (e.kR z - L)) (e.shift z) :=
    hasPeriod_slice_of_mem_N3B hz.1 hLz le_rfl
  set w := (e.edited.drop L).take (e.kR z - L)
  have hw_len : w.length = e.kR z - L := by rw [List.length_take, List.length_drop]; omega
  set g := Nat.gcd (e.shift z) s
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left s hsz
  have hg_le : g ≤ e.shift z := Nat.le_of_dvd hsz (Nat.gcd_dvd_left _ _)
  have hfw : HasPeriod w g := fine_wilf (e.shift z + s) le_rfl hsz hs hper_z hper_s
    (by rw [hw_len]; change e.shift z + s - g ≤ e.kR z - L; omega)
  have hdvd_z : g ∣ e.shift z := Nat.gcd_dvd_left _ _
  have hdvd_s : g ∣ s := Nat.gcd_dvd_right _ _
  have hget : ∀ i (hi : i < e.kR z - L), w[i]'(by rw [hw_len]; exact hi) =
      e.edited[L + i]'(by omega) := by
    intro i hi; simp [w]
  have hp_eq : e.edited[e.p]'(by rw [← hz.2]; exact k0_lt_edited_len hz.1) =
      e.edited[e.kR z - s]'(by omega) := by
    by_cases hle : e.shift z ≤ s
    · rcases Nat.dvd_sub hdvd_s hdvd_z with ⟨k, hk⟩
      have hkg : k * g = s - e.shift z := by rw [Nat.mul_comm, ← hk]
      have hm := hasPeriod_mul hfw k (e.kR z - s - L) (by rw [hw_len]; omega)
      rw [hget (e.kR z - s - L) (by omega), hget (e.kR z - s - L + k * g) (by omega)] at hm
      have hA : e.edited[L + (e.kR z - s - L)]'(by omega) = e.edited[e.kR z - s]'(by omega) := by
        congr 1; omega
      have hB : e.edited[L + (e.kR z - s - L + k * g)]'(by omega) = e.edited[e.p]'(by omega) := by
        congr 1; omega
      exact hB.symm.trans (hm.symm.trans hA)
    · rcases Nat.dvd_sub hdvd_z hdvd_s with ⟨k, hk⟩
      have hkg : k * g = e.shift z - s := by rw [Nat.mul_comm, ← hk]
      have hm := hasPeriod_mul hfw k (e.p - L) (by rw [hw_len]; omega)
      rw [hget (e.p - L) (by omega), hget (e.p - L + k * g) (by omega)] at hm
      have hA : e.edited[L + (e.p - L)]'(by omega) = e.edited[e.p]'(by omega) := by
        congr 1; omega
      have hB : e.edited[L + (e.p - L + k * g)]'(by omega) = e.edited[e.kR z - s]'(by omega) := by
        congr 1; omega
      exact hA.symm.trans (hm.trans hB)
  exact c0_ne_cR hz.1 (by
    have hk0 : e.k0 z = e.p := hz.2
    calc
      e.edited[e.k0 z]'(k0_lt_edited_len hz.1) = e.edited[e.p]'(by omega) := by congr 1
      _ = e.edited[e.kR z - s]'(by omega) := hp_eq
      _ = e.edited[e.kR z]'(kR_lt_edited_len hz.1) := hshift_kR.symm)

private theorem j0_lt_of_mem_Np_shift_lt [DecidableEq α] {e : SingleEdit α} {z₁ z₂ : List α}
    (hz₁ : z₁ ∈ e.Np) (hz₂ : z₂ ∈ e.Np) (hs : e.shift z₁ < e.shift z₂) :
    e.j0 z₂ < e.j0 z₁ := by
  have hz₁' := Finset.mem_filter.mp hz₁
  have hz₂' := Finset.mem_filter.mp hz₂
  by_contra hge
  push Not at hge
  have hk1 := k0_add_shift hz₁'.1
  have hk2 := k0_add_shift hz₂'.1
  have hjR2 := (crossing_jR hz₂'.1).1
  have hqp1 := e.qp_le_p_add_one
  have hs1 := shift_pos hz₁'.1
  have hs2 := shift_pos hz₂'.1
  have hj02_le : e.j0 z₂ + e.shift z₂ ≤ e.qp := by
    have := j0_lt_jR hz₂'.1; simp [shift] at *; omega
  have hshift_kR : e.edited[e.kR z₁]'(kR_lt_edited_len hz₁'.1) =
      e.edited[e.kR z₁ - e.shift z₂]'(by have := kR_lt_edited_len hz₁'.1; omega) := by
    have h := edited_getElem_add_shift hz₂'.1 (i := e.kR z₁ - e.shift z₂)
      (by omega) (by omega) (by have := kR_lt_edited_len hz₁'.1; omega)
      (by have := kR_lt_edited_len hz₁'.1; omega)
    simpa [Nat.sub_add_cancel (by omega : e.shift z₂ ≤ e.kR z₁)] using h.symm
  exact fine_wilf_kill_Np hz₁ hs2 hge (by omega) (by omega)
    (hasPeriod_slice_of_mem_N3B hz₂'.1 le_rfl (by omega)) (by omega) hshift_kR

private theorem shift_injOn_Np [DecidableEq α] {e : SingleEdit α} {z₁ z₂ : List α}
    (hz₁ : z₁ ∈ e.Np) (hz₂ : z₂ ∈ e.Np) (hs : e.shift z₁ = e.shift z₂) : z₁ = z₂ := by
  have hz₁' := Finset.mem_filter.mp hz₁
  have hz₂' := Finset.mem_filter.mp hz₂
  have hsame_len : z₁.length = z₂.length → z₁ = z₂ := by
    intro hlen
    have hj : e.j0 z₁ = e.j0 z₂ := by simp [k0] at hz₁' hz₂'; omega
    have h1 := (occursAt_j0 hz₁'.1).2
    have h2 := (occursAt_j0 hz₂'.1).2
    rw [hj, hlen] at h1; exact h1.symm.trans h2
  by_contra hne
  have hstep : ∀ {u v : List α}, u ∈ e.Np → v ∈ e.Np → e.shift u = e.shift v →
      u.length < v.length → False := by
    intro u v hu hv hsuv hlt
    have hu' := Finset.mem_filter.mp hu
    have hv' := Finset.mem_filter.mp hv
    have hj_lt : e.j0 v < e.j0 u := by simp [k0] at hu' hv'; omega
    have hulen := length_pos_of_mem_N3B hu'.1
    have hlen0 : e.j0 u - 1 < e.edited.length := by have := (occursAt_j0 hu'.1).1; omega
    have hlenR : e.jR u - 1 < e.edited.length := by have := (occursAt_jR hu'.1).1; omega
    have hsame_ch : e.edited[e.j0 u - 1]'hlen0 = e.edited[e.jR u - 1]'hlenR := by
      have h1 := edited_getElem_add_shift hv'.1 (i := e.j0 u - 1) (by omega)
        (by have := k0_eq e u; have := k0_eq e v; have := hu'.2; have := hv'.2; omega) hlen0 (by
          have := j0_lt_jR hu'.1; simp [shift] at hsuv ⊢; omega)
      have heq : e.j0 u - 1 + e.shift v = e.jR u - 1 := by
        have := j0_lt_jR hu'.1; simp [shift] at hsuv ⊢; omega
      simpa [heq] using h1
    have hcL_in : (e.edited[e.j0 u - 1]'hlen0 :: u) <:+: e.orig := by
      have hocc_u : OccursAt e.edited u (e.j0 u - 1 + 1) := by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ e.j0 u)] using occursAt_j0 hu'.1
      have hocc_ed : OccursAt e.edited (e.edited[e.j0 u - 1]'hlen0 :: u) (e.j0 u - 1) :=
        occursAt_cons_iff.mpr ⟨hocc_u, hlen0, rfl⟩
      exact infix_iff_exists_occursAt.mpr
        ⟨e.j0 u - 1, occursAt_orig_of_left hocc_ed (by simp [k0] at hu' ⊢; omega)⟩
    have hinf_u : u <:+: e.orig := (List.suffix_cons _ u).isInfix.trans hcL_in
    rcases exists_noncrossing_left_of_same_crossing_left hu'.1 (by omega) hsame_ch with
      hpre | ⟨b, hbc, hb⟩
    · exact (mem_N3B_props hu'.1).2.1 ⟨hinf_u, Or.inr hpre⟩
    · exact (mem_N3B_props hu'.1).2.1
        ⟨hinf_u, Or.inl (two_le_card_leftExts_iff.mpr ⟨b, _, hbc, hb, hcL_in⟩)⟩
  rcases lt_or_gt_of_ne (fun h => hne (hsame_len h)) with hlt | hgt
  · exact hstep hz₁ hz₂ hs hlt
  · exact hstep hz₂ hz₁ hs.symm hgt

private theorem bVal_lt_of_mem_Np_shift_lt [DecidableEq α] {e : SingleEdit α} {z₁ z₂ : List α}
    (hz₁ : z₁ ∈ e.Np) (hz₂ : z₂ ∈ e.Np) (hs : e.shift z₁ < e.shift z₂) :
    e.bVal z₁ < e.kR z₂ - e.qp := by
  have hz₁' := Finset.mem_filter.mp hz₁
  have hz₂' := Finset.mem_filter.mp hz₂
  have hj_lt := j0_lt_of_mem_Np_shift_lt hz₁ hz₂ hs
  have hk1 := k0_add_shift hz₁'.1
  have hk2 := k0_add_shift hz₂'.1
  have hqp1 := e.qp_le_p_add_one
  have hs1 := shift_pos hz₁'.1
  have hlen_ed := e.qp_add_right_eq_edited
  set m₁ := e.kR z₁ - e.qp
  set m₂ := e.kR z₂ - e.qp
  have hm_lt : m₁ < m₂ := by omega
  have hrm1_eq : e.rightPart (e.kR z₁) = e.right.take m₁ := e.rightPart_eq_take_right _
  have hm2_lt : m₂ < e.right.length := by have := kR_lt_edited_len hz₂'.1; omega
  have hz1_at : OccursAt e.edited z₁ (e.j0 z₁ + e.shift z₂) :=
    occursAt_shift_of_mem_N3B hz₂'.1 (occursAt_j0 hz₁'.1) (le_of_lt hj_lt)
      (by have := k0_eq e z₁; have := k0_eq e z₂; have := hz₁'.2; have := hz₂'.2; omega)
  have hgt_qp : e.qp < e.j0 z₁ + e.shift z₂ := by
    by_contra hle
    have hmem : e.j0 z₁ + e.shift z₂ ∈ e.crossingBegPos z₁ :=
      Finset.mem_filter.mpr ⟨mem_begPos.mpr hz1_at, by omega, by simp [k0] at hz₁'; omega⟩
    have hleR := le_jR_of_mem_crossing hmem
    have : e.j0 z₁ + e.shift z₁ = e.jR z₁ := by have := j0_lt_jR hz₁'.1; simp [shift]; omega
    omega
  have hR1_suf_R2 : e.right.take m₁ <:+ e.right.take m₂ := by
    have hjR1 := (crossing_jR hz₁'.1).1
    have hR1_qp : OccursAt e.edited (e.right.take m₁) e.qp :=
      ⟨by simp [List.length_take_of_le (by omega : m₁ ≤ e.right.length)]; omega,
       by rw [e.edited_drop_qp, List.length_take_of_le (by omega)]⟩
    have hR1_suf_z1 : e.right.take m₁ <:+ z₁ :=
      suffix_of_occursAt_same_end hR1_qp (occursAt_jR hz₁'.1) hjR1
        (by rw [List.length_take_of_le (by omega), ← kR_eq]; omega)
    have hocc_R1 : OccursAt e.edited (e.right.take m₁) (e.qp + (m₂ - m₁)) := by
      have h := occursAt_suffix hR1_suf_z1 hz1_at
      rw [List.length_take_of_le (by omega)] at h
      have heq : e.j0 z₁ + e.shift z₂ + (z₁.length - m₁) = e.qp + (m₂ - m₁) := by
        have := k0_eq e z₁; have := kR_eq e z₁; have := hz₁'.2; have := hz₂'.2; omega
      rwa [heq] at h
    have hR2_qp : OccursAt e.edited (e.right.take m₂) e.qp :=
      ⟨by simp [List.length_take_of_le (le_of_lt hm2_lt)]; omega,
       by rw [e.edited_drop_qp, List.length_take_of_le (le_of_lt hm2_lt)]⟩
    exact suffix_of_occursAt_same_end hocc_R1 hR2_qp (Nat.le_add_right _ _)
      (by rw [List.length_take_of_le (by omega), List.length_take_of_le (le_of_lt hm2_lt)]; omega)
  by_contra hge
  push Not at hge
  set R₁ := e.right.take m₁
  set R₂ := e.right.take m₂
  set W := rexp e.orig R₁
  have hW_len : m₂ ≤ W.length := by simpa only [bVal, hrm1_eq, W, R₁] using hge
  have hW_eq : W = e.right.take W.length := rexp_right_take_eq (by omega)
  have hR2_pre_W : R₂ <+: W := by rw [hW_eq]; exact List.take_prefix_take_left hW_len
  have hR1_inf : R₁ <:+: e.orig := (List.take_prefix m₁ e.right).isInfix.trans e.right_infix_orig
  set δ := m₂ - m₁
  have hδ_pos : 0 < δ := by omega
  have hstep : ∀ j, OccursAt e.orig R₁ j → OccursAt e.orig R₁ (j + δ) := by
    intro j hj
    have hW : OccursAt e.orig W j := mem_begPos.mp ((begPos_rexp hR1_inf).symm ▸ mem_begPos.mpr hj)
    have hnext := occursAt_suffix hR1_suf_R2 (occursAt_prefix hR2_pre_W hW)
    have hlen1 : R₁.length = m₁ := List.length_take_of_le (by omega)
    have hlen2 : R₂.length = m₂ := List.length_take_of_le (le_of_lt hm2_lt)
    rwa [hlen1, hlen2] at hnext
  have hind : ∀ k : ℕ, OccursAt e.orig R₁ (e.q + k * δ) := by
    intro k
    induction k with
    | zero =>
      simp only [zero_mul, add_zero]
      have hq_len := e.q_add_right_eq_orig
      exact ⟨by simp [R₁, List.length_take_of_le (by omega : m₁ ≤ e.right.length)]; omega,
        by rw [e.orig_drop_q, List.length_take_of_le (by omega)]⟩
    | succ k ih =>
      simpa [Nat.succ_mul, Nat.add_assoc] using hstep (e.q + k * δ) ih
  have hbig := (hind (e.orig.length + 1)).1
  have : e.orig.length + 1 ≤ (e.orig.length + 1) * δ := Nat.le_mul_of_pos_right _ hδ_pos
  omega

theorem bVal_injOn_Np [DecidableEq α] (e : SingleEdit α) : Set.InjOn e.bVal e.Np := by
  intro z₁ hz₁ z₂ hz₂ hbeq
  rw [Finset.mem_coe] at hz₁ hz₂
  by_contra hne
  have hs_ne : e.shift z₁ ≠ e.shift z₂ := fun hs => hne (shift_injOn_Np hz₁ hz₂ hs)
  rcases lt_or_gt_of_ne hs_ne with hlt | hgt
  · have h1 := bVal_lt_of_mem_Np_shift_lt hz₁ hz₂ hlt
    have h2 := bVal_ge_sub_qp hz₂
    omega
  · have h1 := bVal_lt_of_mem_Np_shift_lt hz₂ hz₁ hgt
    have h2 := bVal_ge_sub_qp hz₁
    omega

theorem Np_dominates_Npos [DecidableEq α] {e : SingleEdit α} (hcan : e.IsCanonical)
    {z u : List α} (hz : z ∈ e.Np) (hu : u ∈ e.Npos) :
    e.k0 u < e.kR z ∧ e.shift u < e.shift z ∧ e.kR u ≤ e.kR z := by
  have hz' := Finset.mem_filter.mp hz
  have huP := mem_Npos_props hu
  have hsz := shift_pos hz'.1
  have hsu := shift_pos huP.1
  have hkz := k0_add_shift hz'.1
  have hku := k0_add_shift huP.1
  have hqp1 := e.qp_le_p_add_one
  have hp_le_qp := e.p_le_qp
  have hjRu := (crossing_jR huP.1).1
  have hj0u_le : e.j0 u + e.shift u ≤ e.qp := by
    have := j0_lt_jR huP.1; simp [shift] at *; omega
  have hp_lt_ed : e.p < e.edited.length := by rw [← hz'.2]; exact k0_lt_edited_len hz'.1
  have hkill_j0_le : e.j0 u ≤ e.j0 z →
      e.kR z ≤ e.k0 u ∨ e.shift z ≤ e.shift u ∨ e.kR z < e.kR u → False := by
    intro hjle hcase
    have hzc0_ed : OccursAt e.edited (z ++ [e.edited[e.p]'hp_lt_ed]) (e.j0 z) :=
      occursAt_append_singleton_iff.mpr ⟨occursAt_j0 hz'.1, by
        have : e.j0 z + z.length = e.p := hz'.2
        exact ⟨by omega, by congr 1⟩⟩
    have hzc0_sh : OccursAt e.edited (z ++ [e.edited[e.p]'hp_lt_ed]) (e.j0 z + e.shift u) :=
      occursAt_shift_of_mem_N3B huP.1 hzc0_ed hjle
        (by have := (Finset.mem_filter.mp hu).2; have := k0_eq e z; have := hz'.2; simp; omega)
    by_cases hgt : e.qp < e.j0 z + e.shift u
    · have h1 : (z ++ [e.edited[e.p]'hp_lt_ed]) <:+: e.orig :=
        infix_iff_exists_occursAt.mpr ⟨_, occursAt_orig_of_right hzc0_sh (le_of_lt hgt)⟩
      rcases orig_getElem_p_ne_edited_getElem_p hcan with ⟨h1p, h2p, hne_p⟩
      have h2 : (z ++ [e.orig[e.p]'h1p]) <:+: e.orig := by
        have hoz : OccursAt e.orig z (e.j0 z) :=
          occursAt_orig_of_left (occursAt_j0 hz'.1) (by simp [k0] at hz'; omega)
        exact infix_iff_exists_occursAt.mpr ⟨e.j0 z, occursAt_append_singleton_iff.mpr
          ⟨hoz, by have : e.j0 z + z.length = e.p := hz'.2; exact ⟨by omega, by congr 1⟩⟩⟩
      exact (mem_N3B_props hz'.1).2.2.1
        ⟨(List.prefix_append z _).isInfix.trans h1,
          Or.inl (two_le_card_rightExts_iff.mpr ⟨_, _, hne_p.symm, h1, h2⟩)⟩
    · have hmem : e.j0 z + e.shift u ∈ e.crossingBegPos z :=
        Finset.mem_filter.mpr ⟨mem_begPos.mpr (occursAt_append_singleton_iff.mp hzc0_sh).1,
          by omega, by simp [k0] at hz'; omega⟩
      have hleR := le_jR_of_mem_crossing hmem
      have hsu_le_sz : e.shift u ≤ e.shift z := by
        have := j0_lt_jR hz'.1; simp [shift] at *; omega
      by_cases heq : e.shift u = e.shift z
      · have hjR_eq : e.j0 z + e.shift u = e.jR z := by
          have := j0_lt_jR hz'.1; simp [shift] at *; omega
        rcases (occursAt_append_singleton_iff.mp (hjR_eq ▸ hzc0_sh)).2 with ⟨_, hch⟩
        exact c0_ne_cR hz'.1 (by
          have hk0 : e.k0 z = e.p := hz'.2
          calc
            e.edited[e.k0 z]'(k0_lt_edited_len hz'.1) = e.edited[e.p]'hp_lt_ed := by congr 1
            _ = e.edited[e.kR z]'(kR_lt_edited_len hz'.1) := hch.symm)
      · have hlt_s : e.shift u < e.shift z := by omega
        have hkR_lt : e.kR z < e.kR u := by omega
        have hjRu_lt : e.jR u < e.jR z := by
          have := j0_lt_jR huP.1; have := j0_lt_jR hz'.1; simp [shift] at *; omega
        have hzcR_ed : OccursAt e.edited
            (z ++ [e.edited[e.kR z]'(kR_lt_edited_len hz'.1)]) (e.jR z) :=
          occursAt_append_singleton_iff.mpr ⟨occursAt_jR hz'.1, kR_lt_edited_len hz'.1, rfl⟩
        have hzcR_mid : OccursAt e.edited
            (z ++ [e.edited[e.kR z]'(kR_lt_edited_len hz'.1)]) (e.jR z - e.shift u) :=
          occursAt_sub_shift_of_mem_N3B huP.1 hzcR_ed (le_of_lt hjRu_lt)
            (by have := kR_eq e z; simp; omega)
        have hmid_gt : e.j0 z < e.jR z - e.shift u := by
          have := j0_lt_jR hz'.1; simp [shift] at *; omega
        rcases (occursAt_append_singleton_iff.mp hzcR_mid).2 with ⟨hlen_m, hch_m⟩
        have h3 := e.three_crossing_rightChar_eq (occursAt_j0 hz'.1)
          (occursAt_append_singleton_iff.mp hzcR_mid).1 (occursAt_jR hz'.1) hmid_gt (by omega)
          (crossing_j0 hz'.1).2 (crossing_jR hz'.1).1 (k0_lt_edited_len hz'.1) hlen_m
        exact c0_ne_cR hz'.1 (h3.trans hch_m)
  have hkill_j0_gt : e.j0 z < e.j0 u → e.kR z < e.kR u → False := by
    intro hjlt hklt
    have hshift_kR : e.edited[e.kR z]'(kR_lt_edited_len hz'.1) =
        e.edited[e.kR z - e.shift u]'(by have := kR_lt_edited_len hz'.1; omega) := by
      have h := edited_getElem_add_shift huP.1 (i := e.kR z - e.shift u)
        (by omega) (by omega) (by have := kR_lt_edited_len hz'.1; omega)
        (by have := kR_lt_edited_len hz'.1; omega)
      simpa [Nat.sub_add_cancel (by omega : e.shift u ≤ e.kR z)] using h.symm
    exact fine_wilf_kill_Np hz hsu (le_of_lt hjlt) (by omega) (by omega)
      (hasPeriod_slice_of_mem_N3B huP.1 le_rfl (le_of_lt hklt)) (by omega) hshift_kR
  have h1 : e.k0 u < e.kR z := by
    by_contra hge; push Not at hge
    rcases le_or_gt (e.j0 u) (e.j0 z) with hle | hgt
    · exact hkill_j0_le hle (Or.inl hge)
    · exact hkill_j0_gt hgt (by omega)
  have h2 : e.shift u < e.shift z := by
    by_contra hge; push Not at hge
    rcases le_or_gt (e.j0 u) (e.j0 z) with hle | hgt
    · exact hkill_j0_le hle (Or.inr (Or.inl hge))
    · exact hkill_j0_gt hgt (by have := (Finset.mem_filter.mp hu).2; omega)
  have h3 : e.kR u ≤ e.kR z := by
    by_contra hgt; push Not at hgt
    rcases le_or_gt (e.j0 u) (e.j0 z) with hle | hgt'
    · exact hkill_j0_le hle (Or.inr (Or.inr hgt))
    · exact hkill_j0_gt hgt' hgt
  exact ⟨h1, h2, h3⟩

theorem aVal_mem_rightNodes [DecidableEq α] {e : SingleEdit α} (hcan : e.IsCanonical)
    {u : List α} (hu : u ∈ e.Npos) : e.aVal u ∈ e.rightNodes := by
  have huP := mem_Npos_props hu
  have hqp_p := e.p_le_qp
  have hqp1 := e.qp_le_p_add_one
  have hsh := shift_eq_aVal_add hu
  have hjRu := (crossing_jR huP.1).1
  have hlen_ed := e.qp_add_right_eq_edited
  have hq_len := e.q_add_right_eq_orig
  have hkRu := kR_lt_edited_len huP.1
  have hku := k0_add_shift huP.1
  have hp_lt_k0 : e.p < e.k0 u := (Finset.mem_filter.mp hu).2
  set m := e.aVal u
  have hm_lt : m < e.right.length := by omega
  have hm_le_p : m ≤ e.p := by
    have := j0_lt_jR huP.1; simp [shift] at *; omega
  rw [mem_rightNodes]
  refine ⟨hm_lt, ?_⟩
  have hRm_qp : OccursAt e.edited (e.right.take m) e.qp :=
    ⟨by simp [List.length_take_of_le (le_of_lt hm_lt)]; omega,
     by rw [e.edited_drop_qp, List.length_take_of_le (le_of_lt hm_lt)]⟩
  have hRm_pm_ed : OccursAt e.edited (e.right.take m) (e.p - m) := by
    have h := occursAt_sub_shift_of_mem_N3B huP.1 hRm_qp hjRu
      (by rw [List.length_take_of_le (le_of_lt hm_lt)]; omega)
    have heq : e.qp - e.shift u = e.p - m := by omega
    rwa [heq] at h
  have hRm_pm_or : OccursAt e.orig (e.right.take m) (e.p - m) :=
    occursAt_orig_of_left hRm_pm_ed (by rw [List.length_take_of_le (le_of_lt hm_lt)]; omega)
  rcases orig_getElem_p_ne_edited_getElem_p hcan with ⟨h1p, h2p, hne_p⟩
  have h_ext1 : (e.right.take m ++ [e.orig[e.p]'h1p]) <:+: e.orig :=
    infix_iff_exists_occursAt.mpr ⟨e.p - m, occursAt_append_singleton_iff.mpr
      ⟨hRm_pm_or, (by
        rw [List.length_take_of_le (le_of_lt hm_lt), Nat.sub_add_cancel hm_le_p]
        exact ⟨h1p, rfl⟩)⟩⟩
  have hRm_q_or : OccursAt e.orig (e.right.take m) e.q :=
    ⟨by simp [List.length_take_of_le (le_of_lt hm_lt)]; omega,
     by rw [e.orig_drop_q, List.length_take_of_le (le_of_lt hm_lt)]⟩
  have hch_q : e.orig[e.q + m]'(by omega) = e.edited[e.p]'h2p := by
    rw [orig_getElem_eq_right hm_lt, ← edited_getElem_eq_right hm_lt]
    have hj0_le_p : e.j0 u ≤ e.p := by
      have := j0_lt_jR huP.1; simp [shift] at *; omega
    have h := edited_getElem_add_shift huP.1 (i := e.p) hj0_le_p hp_lt_k0 h2p (by omega)
    have heq : e.p + e.shift u = e.qp + m := by omega
    simpa [heq] using h.symm
  have h_ext2 : (e.right.take m ++ [e.edited[e.p]'h2p]) <:+: e.orig :=
    infix_iff_exists_occursAt.mpr ⟨e.q, occursAt_append_singleton_iff.mpr
      ⟨hRm_q_or, by rw [List.length_take_of_le (le_of_lt hm_lt)]; exact ⟨by omega, hch_q⟩⟩⟩
  exact ⟨(List.take_prefix m e.right).isInfix.trans e.right_infix_orig,
    Or.inl (two_le_card_rightExts_iff.mpr ⟨_, _, hne_p, h_ext1, h_ext2⟩)⟩

theorem s0Val_mem_rightNodes [DecidableEq α] {e : SingleEdit α} {u : List α}
    (hu : u ∈ e.Npos) : e.s0Val u ∈ e.rightNodes := by
  have huP := mem_Npos_props hu
  have hk0 := k0_sub_p_eq hu
  have hku := k0_add_shift huP.1
  have hkRu := kR_lt_edited_len huP.1
  have hlen_ed := e.qp_add_right_eq_edited
  set m := e.s0Val u
  have hm_lt : m < e.right.length := by omega
  rw [mem_rightNodes]
  refine ⟨hm_lt, ?_⟩
  have hRm_qp : OccursAt e.edited (e.right.take m) e.qp :=
    ⟨by simp [List.length_take_of_le (le_of_lt hm_lt)]; omega,
     by rw [e.edited_drop_qp, List.length_take_of_le (le_of_lt hm_lt)]⟩
  have h1 : (e.right.take m ++ [e.edited[e.k0 u]'(k0_lt_edited_len huP.1)]) <:+: e.orig := by
    have h_ed : OccursAt e.edited (e.right.take m ++ [e.edited[e.k0 u]'(k0_lt_edited_len huP.1)])
        e.qp :=
      occursAt_append_singleton_iff.mpr ⟨hRm_qp, by
        rw [List.length_take_of_le (le_of_lt hm_lt), ← hk0]; exact ⟨k0_lt_edited_len huP.1, rfl⟩⟩
    exact infix_iff_exists_occursAt.mpr ⟨_, occursAt_orig_of_right h_ed le_rfl⟩
  have h2 : (e.right.take m ++ [e.edited[e.kR u]'(kR_lt_edited_len huP.1)]) <:+: e.orig := by
    have hsh := occursAt_shift_of_mem_N3B huP.1 hRm_qp (crossing_j0 huP.1).1
      (by rw [List.length_take_of_le (le_of_lt hm_lt)]; omega)
    have h_ed : OccursAt e.edited (e.right.take m ++ [e.edited[e.kR u]'(kR_lt_edited_len huP.1)])
        (e.qp + e.shift u) :=
      occursAt_append_singleton_iff.mpr ⟨hsh, by
        rw [List.length_take_of_le (le_of_lt hm_lt)]
        have : e.qp + e.shift u + m = e.kR u := by omega
        exact ⟨by omega, by congr 1⟩⟩
    exact infix_iff_exists_occursAt.mpr ⟨_, occursAt_orig_of_right h_ed (Nat.le_add_right _ _)⟩
  exact ⟨(List.take_prefix m e.right).isInfix.trans e.right_infix_orig,
    Or.inl (two_le_card_rightExts_iff.mpr ⟨_, _, c0_ne_cR huP.1, h1, h2⟩)⟩

end SingleEdit

end

end Papers.arxiv_2503_02415
