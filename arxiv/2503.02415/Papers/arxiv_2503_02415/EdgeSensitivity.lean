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

public import Papers.arxiv_2503_02415.Periodicity
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases

/-!
# Edge Sensitivity Bounds for Sections 2.1 and 2.2

This module formalizes Sections 2.1 and 2.2 of Fujimaru and Inenaga (*On the sensitivity of
CDAWG-grammars*, arXiv:2503.02415):

* The exact partition `MR(T') = (N₁ ∪ N₃A) ⊔ (N₂ ∪ Q) ⊔ N₃B` and corresponding out-degree sum
  decomposition of `cdawgSize e.edited`.
* Section 2.1: the left-new map `U_star : N₁ ∪ N₃A ↪ M(T)`, Lemma `lem_N1edge` (injectivity and
  out-degree bound `outDeg T' x ≤ outDeg T (U_star x) + 2`), the subsets `Nmax`, `Nmid`, `Nless`,
  Lemma `lem_dt1`, the repaired no-double-shadow lemma (`lem_no_double_shadow_repaired`), and a
  public disproof theorem showing that the literal `S_{x_L} = T'[i..k']` formula in `main.tex`
  lines 536–540 can produce strings outside `Substr(T)`.
* Section 2.2: decomposition into `oldRightExts` / `newRightExts`, `uc` and `wc`, Lemma 4
  (`lem_uc_le` and refined deletion-edge bound `lem_uc_refined`), Lemma 5 (`lem_size_L`,
  injectivity from new right-extensions of `N₂ ∪ Q` into `M(T)`), `|N₂| + |Q₁| ≤ |M(T)|`, and
  Lemma `lem_dt2` (standard and refined).
-/

namespace Papers.arxiv_2503_02415

public section

variable {α : Type*}

/-! ## Dual Crossing 3-Occurrence Periodicity (Left Characters) -/

namespace SingleEdit

/-- Dual of `three_crossing_rightChar_eq`: if `x` has three crossing occurrences `j₁ < j₂ < j₃`
in `T'`, then the characters immediately preceding `x` at `j₂` and `j₃` coincide. -/
theorem three_crossing_leftChar_eq (e : SingleEdit α) {x : List α} {j₁ j₂ j₃ : ℕ}
    (h1 : OccursAt e.edited x j₁) (h2 : OccursAt e.edited x j₂) (h3 : OccursAt e.edited x j₃)
    (h12 : j₁ < j₂) (h23 : j₂ < j₃)
    (hc1 : e.p ≤ j₁ + x.length) (hc3 : j₃ ≤ e.qp)
    (hl2 : j₂ - 1 < e.edited.length) (hl3 : j₃ - 1 < e.edited.length) :
    e.edited[j₂ - 1]'hl2 = e.edited[j₃ - 1]'hl3 := by
  have hqp1 := e.qp_le_p_add_one
  let d₁ := j₂ - j₁
  let d₂ := j₃ - j₂
  have hd1_pos : 0 < d₁ := by omega
  have hd2_pos : 0 < d₂ := by omega
  have hd1_le : d₁ ≤ x.length := by omega
  have hd2_le : d₂ ≤ x.length := by omega
  have hp1 : HasPeriod x d₁ := hasPeriod_of_two_occursAt h1 h2 h12
  have hp2 : HasPeriod x d₂ := hasPeriod_of_two_occursAt h2 h3 h23
  have hg_pos : 0 < Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left d₂ hd1_pos
  have hfw : HasPeriod x (Nat.gcd d₁ d₂) :=
    fine_wilf (d₁ + d₂) le_rfl hd1_pos hd2_pos hp1 hp2 (by omega)
  have hchar2 : e.edited[j₂ - 1]'hl2 = x[d₁ - 1]'(by omega) := by
    have hidx : d₁ - 1 < x.length := by omega
    have hlen1 : d₁ - 1 < ((e.edited.drop j₁).take x.length).length := by
      simp only [List.length_take, List.length_drop]; have := h1.1; omega
    have h := congrArg (fun l => l[d₁ - 1]?) h1.2
    rw [List.getElem?_eq_getElem hidx, List.getElem?_eq_getElem hlen1,
      List.getElem_take, List.getElem_drop] at h
    rw [← Option.some.inj h]
    congr 1
    omega
  have hchar3 : e.edited[j₃ - 1]'hl3 = x[d₂ - 1]'(by omega) := by
    have hidx : d₂ - 1 < x.length := by omega
    have hlen2 : d₂ - 1 < ((e.edited.drop j₂).take x.length).length := by
      simp only [List.length_take, List.length_drop]; have := h2.1; omega
    have h := congrArg (fun l => l[d₂ - 1]?) h2.2
    rw [List.getElem?_eq_getElem hidx, List.getElem?_eq_getElem hlen2,
      List.getElem_take, List.getElem_drop] at h
    rw [← Option.some.inj h]
    congr 1
    omega
  rw [hchar2, hchar3]
  set g := Nat.gcd d₁ d₂
  have hdvd1 : g ∣ d₁ := Nat.gcd_dvd_left d₁ d₂
  have hdvd2 : g ∣ d₂ := Nat.gcd_dvd_right d₁ d₂
  by_cases hle : d₁ ≤ d₂
  · rcases Nat.dvd_sub hdvd2 hdvd1 with ⟨k, hk⟩
    have hkg : k * g = d₂ - d₁ := by rw [Nat.mul_comm, ← hk]
    have hmul := hasPeriod_mul hfw k (d₁ - 1) (by omega)
    exact hmul.trans (by congr 1; omega)
  · rcases Nat.dvd_sub hdvd1 hdvd2 with ⟨k, hk⟩
    have hkg : k * g = d₁ - d₂ := by rw [Nat.mul_comm, ← hk]
    have hmul := hasPeriod_mul hfw k (d₂ - 1) (by omega)
    exact (hmul.trans (by congr 1; omega)).symm

/-! ## Exact Partition of `MR(T')` -/

theorem orig_not_mem_maximalRepeatSet_edited [DecidableEq α] (e : SingleEdit α) :
    e.orig ∉ maximalRepeatSet e.edited := by
  intro hmem
  rw [mem_maximalRepeatSet] at hmem
  have hT := e.orig_hasUniqueEndMarker
  have hT' := e.edited_hasUniqueEndMarker
  have hd_mem : e.endMarker ∈ e.orig := by
    rcases hT with ⟨w, _, _, hw⟩
    rw [hw]; simp
  -- Any maximal repeat of `T'` cannot contain the unique end-marker `e.endMarker`.
  exact hT'.not_mem_maximalRepeat (mem_maximalRepeatSet.mpr hmem) hd_mem

theorem disjoint_N_Q [DecidableEq α] (e : SingleEdit α) :
    Disjoint e.N e.Q := by
  rw [Finset.disjoint_left]
  intro x hxN hxQ
  rw [mem_N] at hxN
  rw [mem_Q, mem_maximalRepeatSet, mem_maximalRepeatSet] at hxQ
  exact hxN.2 (mem_maximalSet.mpr hxQ.2.1)

theorem union_N_Q [DecidableEq α] (e : SingleEdit α) :
    e.N ∪ e.Q = maximalRepeatSet e.edited := by
  ext x
  simp only [Finset.mem_union, mem_N, mem_Q,
    mem_maximalSet, mem_maximalRepeatSet, maximalRepeat_iff]
  constructor
  · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
  · intro hx
    by_cases hM : Maximal e.orig x
    · right
      refine ⟨hx, hM, ?_⟩
      intro heq
      subst heq
      exact e.orig_not_mem_maximalRepeatSet_edited (mem_maximalRepeatSet.mpr hx)
    · exact Or.inl ⟨hx, hM⟩

theorem disjoint_N1_N2 [DecidableEq α] (e : SingleEdit α) :
    Disjoint e.N1 e.N2 := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rw [mem_N1] at hx1
  rw [mem_N2] at hx2
  rw [mem_N] at hx1
  exact hx1.1.2 (mem_maximalSet.mpr ⟨hx2.2, hx1.2⟩)

theorem N3_subset_N [DecidableEq α] (e : SingleEdit α) : e.N3 ⊆ e.N :=
  Finset.sdiff_subset

theorem N3A_subset_N3 [DecidableEq α] (e : SingleEdit α) : e.N3A ⊆ e.N3 :=
  Finset.sdiff_subset

theorem N3B_subset_N3 [DecidableEq α] (e : SingleEdit α) : e.N3B ⊆ e.N3 :=
  Finset.filter_subset _ _

theorem N1_subset_N [DecidableEq α] (e : SingleEdit α) : e.N1 ⊆ e.N :=
  Finset.filter_subset _ _

theorem N2_subset_N [DecidableEq α] (e : SingleEdit α) : e.N2 ⊆ e.N :=
  Finset.filter_subset _ _

theorem union_N3A_N3B [DecidableEq α] (e : SingleEdit α) : e.N3A ∪ e.N3B = e.N3 := by
  rw [N3A_eq_sdiff, Finset.sdiff_union_of_subset e.N3B_subset_N3]

theorem disjoint_N3A_N3B [DecidableEq α] (e : SingleEdit α) : Disjoint e.N3A e.N3B :=
  Finset.sdiff_disjoint

theorem union_N1_N2_N3 [DecidableEq α] (e : SingleEdit α) :
    e.N1 ∪ e.N2 ∪ e.N3 = e.N := by
  rw [N3_eq_sdiff, Finset.union_sdiff_of_subset (Finset.union_subset e.N1_subset_N e.N2_subset_N)]

theorem disjoint_N1_N3A [DecidableEq α] (e : SingleEdit α) : Disjoint e.N1 e.N3A := by
  rw [Finset.disjoint_left]
  intro x hx1 hx3a
  have hx3 := e.N3A_subset_N3 hx3a
  rw [mem_N3] at hx3
  exact hx3.2 (Finset.mem_union_left _ hx1)

theorem disjoint_N2_Q [DecidableEq α] (e : SingleEdit α) : Disjoint e.N2 e.Q :=
  e.disjoint_N_Q.mono_left e.N2_subset_N

theorem disjoint_N13A_N2Q [DecidableEq α] (e : SingleEdit α) :
    Disjoint (e.N1 ∪ e.N3A) (e.N2 ∪ e.Q) := by
  rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
  refine ⟨⟨e.disjoint_N1_N2, e.disjoint_N_Q.mono_left e.N1_subset_N⟩, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx3a hx2
    have hx3 := e.N3A_subset_N3 hx3a
    rw [mem_N3] at hx3
    exact hx3.2 (Finset.mem_union_right _ hx2)
  · exact e.disjoint_N_Q.mono_left (e.N3A_subset_N3.trans e.N3_subset_N)

theorem disjoint_N13A_N2Q_N3B [DecidableEq α] (e : SingleEdit α) :
    Disjoint ((e.N1 ∪ e.N3A) ∪ (e.N2 ∪ e.Q)) e.N3B := by
  rw [Finset.disjoint_union_left, Finset.disjoint_union_left, Finset.disjoint_union_left]
  refine ⟨⟨?_, e.disjoint_N3A_N3B⟩, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx1 hx3b
    have hx3 := e.N3B_subset_N3 hx3b
    rw [mem_N3] at hx3
    exact hx3.2 (Finset.mem_union_left _ hx1)
  · rw [Finset.disjoint_left]
    intro x hx2 hx3b
    have hx3 := e.N3B_subset_N3 hx3b
    rw [mem_N3] at hx3
    exact hx3.2 (Finset.mem_union_right _ hx2)
  · exact e.disjoint_N_Q.symm.mono_right (e.N3B_subset_N3.trans e.N3_subset_N)

theorem union_N13A_N2Q_N3B [DecidableEq α] (e : SingleEdit α) :
    ((e.N1 ∪ e.N3A) ∪ (e.N2 ∪ e.Q)) ∪ e.N3B = maximalRepeatSet e.edited := by
  rw [← e.union_N_Q, ← e.union_N1_N2_N3, ← e.union_N3A_N3B]
  ext x
  simp only [Finset.mem_union]
  tauto

/-- Exact three-way decomposition of `e(T')` across `N₁ ∪ N₃A`, `N₂ ∪ Q`, and `N₃B`. -/
theorem cdawgSize_edited_eq_sum_parts [DecidableEq α] (e : SingleEdit α) :
    cdawgSize e.edited =
      (∑ x ∈ e.N1 ∪ e.N3A, outDeg e.edited x) +
      (∑ x ∈ e.N2 ∪ e.Q, outDeg e.edited x) +
      (∑ x ∈ e.N3B, outDeg e.edited x) := by
  rw [cdawgSize_eq_sum_outDeg, ← e.union_N13A_N2Q_N3B,
    Finset.sum_union e.disjoint_N13A_N2Q_N3B,
    Finset.sum_union e.disjoint_N13A_N2Q]

/-! ## Section 2.1: Left-New Injection `U_star : N₁ ∪ N₃A ↪ M(T)` and `lem:dt1` -/

/-- Leftmost left-new starting position `j_*(x)` of `x` in `T'` (returns `0` if none exists). -/
@[expose] def leftNewPos [DecidableEq α] (e : SingleEdit α) (x : List α) : ℕ :=
  let s := (begPos e.edited x).filter (e.IsLeftNew x)
  if h : s.Nonempty then s.min' h else 0

theorem leftNewPos_eq_of_singleton [DecidableEq α] {e : SingleEdit α} {x : List α} {j : ℕ}
    (hs : (begPos e.edited x).filter (e.IsLeftNew x) = {j}) :
    e.leftNewPos x = j := by
  simp [leftNewPos, hs]

/-- Right-side suffix `s_*(x) = e.rightPart (j_*(x) + |x|)` strictly to the right of the edit. -/
@[expose] def rightPartStar [DecidableEq α] (e : SingleEdit α) (x : List α) : List α :=
  e.rightPart (e.leftNewPos x + x.length)

theorem rightPartStar_eq [DecidableEq α] (e : SingleEdit α) (x : List α) :
    e.rightPartStar x = e.rightPart (e.leftNewPos x + x.length) := rfl

/-- Canonical `M(T)` node `U_*(x) = lexp_T(s_*(x))` associated to `x ∈ N₁ ∪ N₃A`. -/
@[expose] def U_star [DecidableEq α] (e : SingleEdit α) (x : List α) : List α :=
  lexp e.orig (e.rightPartStar x)

theorem U_star_eq [DecidableEq α] (e : SingleEdit α) (x : List α) :
    e.U_star x = lexp e.orig (e.rightPartStar x) := rfl

theorem not_leftMax_orig_of_mem_N1_union_N3A [DecidableEq α] {e : SingleEdit α} {x : List α}
    (hx : x ∈ e.N1 ∪ e.N3A) : ¬ LeftMax e.orig x := by
  rw [Finset.mem_union] at hx
  rcases hx with hx1 | hx3a
  · rw [mem_N1, mem_N] at hx1
    intro hlm
    exact hx1.1.2 (mem_maximalSet.mpr ⟨hlm, hx1.2⟩)
  · have hx3 := e.N3A_subset_N3 hx3a
    rw [mem_N3] at hx3
    intro hlm
    exact hx3.2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx3.1, hlm⟩))

theorem maximalRepeat_edited_of_mem_N1_union_N3A [DecidableEq α] {e : SingleEdit α} {x : List α}
    (hx : x ∈ e.N1 ∪ e.N3A) : MaximalRepeat e.edited x := by
  have hxN : x ∈ e.N := by
    rw [Finset.mem_union] at hx
    rcases hx with hx1 | hx3a
    · exact e.N1_subset_N hx1
    · exact e.N3_subset_N (e.N3A_subset_N3 hx3a)
  exact mem_maximalRepeatSet.mp (Finset.mem_sdiff.mp hxN).1

theorem leftNewPos_spec [DecidableEq α] {e : SingleEdit α} {x : List α}
    (hx : x ∈ e.N1 ∪ e.N3A) : e.IsLeftNew x (e.leftNewPos x) := by
  have hmr := e.maximalRepeat_edited_of_mem_N1_union_N3A hx
  have hnlm := e.not_leftMax_orig_of_mem_N1_union_N3A hx
  obtain ⟨j, hj⟩ := e.exists_leftNew_of_leftMax_not_leftMax hmr.1.1 hnlm
  have hne : ((begPos e.edited x).filter (e.IsLeftNew x)).Nonempty :=
    ⟨j, Finset.mem_filter.mpr ⟨mem_begPos.mpr hj.1, hj⟩⟩
  have hmem := Finset.min'_mem ((begPos e.edited x).filter (e.IsLeftNew x)) hne
  have hspec := (Finset.mem_filter.mp hmem).2
  simpa [leftNewPos, hne] using hspec

theorem infix_orig_of_mem_N1_union_N3A [DecidableEq α] {e : SingleEdit α} {x : List α}
    (hx : x ∈ e.N1 ∪ e.N3A) : x <:+: e.orig := by
  rw [Finset.mem_union] at hx
  rcases hx with hx1 | hx3a
  · rw [mem_N1] at hx1
    exact hx1.2.1
  · rw [mem_N3A, mem_N3B] at hx3a
    have hnot : ¬ rightExts e.edited x ⊆ e.crossingRightExts x :=
      fun hsub => hx3a.2 ⟨hx3a.1, hsub⟩
    rw [Finset.not_subset] at hnot
    rcases hnot with ⟨a, ha_re, ha_nc⟩
    rcases infix_iff_exists_occursAt.mp (mem_rightExts.mp ha_re) with ⟨j, hj⟩
    have hocc_x := (occursAt_append_singleton_iff.mp hj).1
    have hnc : ¬ e.IsCrossing j (j + x.length) := by
      intro hcr
      apply ha_nc
      rw [mem_crossingRightExts]
      exact ⟨ha_re, j, Finset.mem_filter.mpr ⟨mem_begPos.mpr hocc_x, hcr⟩, hj⟩
    exact e.infix_orig_of_not_isCrossing hocc_x hnc

theorem rightPart_suffix_of_occursAt (e : SingleEdit α) {x : List α} {j : ℕ}
    (hocc : OccursAt e.edited x j) (hj : j ≤ e.qp) (hk : e.qp ≤ j + x.length) :
    e.rightPart (j + x.length) <:+ x := by
  have hlen : (e.rightPart (j + x.length)).length = j + x.length - e.qp := by
    rw [e.rightPart_eq, List.length_take, List.length_drop]
    have := hocc.1
    omega
  refine ⟨x.take (e.qp - j), ?_⟩
  have hx := hocc.2
  have hsplit : (e.edited.drop j).take x.length =
      (e.edited.drop j).take (e.qp - j) ++
        ((e.edited.drop j).drop (e.qp - j)).take (j + x.length - e.qp) := by
    have h1 : x.length = (e.qp - j) + (j + x.length - e.qp) := by omega
    conv_lhs => rw [h1, List.take_add]
  have hpre : x.take (e.qp - j) = (e.edited.drop j).take (e.qp - j) := by
    rw [← hx, List.take_take, Nat.min_eq_left (by omega)]
  have hsuf : e.rightPart (j + x.length) =
      ((e.edited.drop j).drop (e.qp - j)).take (j + x.length - e.qp) := by
    rw [e.rightPart_eq, List.drop_drop, Nat.add_sub_cancel' hj]
  rw [hpre, hsuf, ← hsplit, hx]

theorem rightPartStar_suffix [DecidableEq α] {e : SingleEdit α} {x : List α}
    (hx : x ∈ e.N1 ∪ e.N3A) : e.rightPartStar x <:+ x := by
  have hln := e.leftNewPos_spec hx
  have hb := e.isLeftNew_bounds hln
  exact e.rightPart_suffix_of_occursAt hln.1 hb.1 hb.2.2

theorem rightPartStar_rightMax [DecidableEq α] {e : SingleEdit α} {x : List α}
    (hx : x ∈ e.N1 ∪ e.N3A) : RightMax e.orig (e.rightPartStar x) := by
  have hln := e.leftNewPos_spec hx
  have hb := e.isLeftNew_bounds hln
  have hsuf := e.rightPartStar_suffix hx
  have hinf := e.rightPart_infix_orig (e.leftNewPos x + x.length)
  rw [Finset.mem_union] at hx
  rcases hx with hx1 | hx3a
  · rw [mem_N1] at hx1
    exact rightMax_suffix hsuf hx1.2
  · rw [mem_N3A, mem_N3B] at hx3a
    have hnot : ¬ rightExts e.edited x ⊆ e.crossingRightExts x :=
      fun hsub => hx3a.2 ⟨hx3a.1, hsub⟩
    rw [Finset.not_subset] at hnot
    rcases hnot with ⟨c_nc, hc_re, hc_not_cr⟩
    -- Extract a non-crossing occurrence of `x ++ [c_nc]`, giving `s_* ++ [c_nc] <:+: e.orig`.
    rcases infix_iff_exists_occursAt.mp (mem_rightExts.mp hc_re) with ⟨j_nc, hj_nc⟩
    have hocc_nc_x := (occursAt_append_singleton_iff.mp hj_nc).1
    have hnc_cr : ¬ e.IsCrossing j_nc (j_nc + x.length) := by
      intro hcr
      apply hc_not_cr
      rw [mem_crossingRightExts]
      exact ⟨hc_re, j_nc, Finset.mem_filter.mpr ⟨mem_begPos.mpr hocc_nc_x, hcr⟩, hj_nc⟩
    have hx_cnc_orig : (x ++ [c_nc]) <:+: e.orig := by
      simp only [e.isCrossing_iff, not_and_or, not_le] at hnc_cr
      rcases hnc_cr with hgt | hlt
      · exact infix_iff_exists_occursAt.mpr
          ⟨j_nc - e.qp + e.q, (e.occursAt_edited_right_iff (le_of_lt hgt)).mp hj_nc⟩
      · have hle : j_nc + (x ++ [c_nc]).length ≤ e.p := by simp; omega
        exact infix_iff_exists_occursAt.mpr ⟨j_nc, (e.occursAt_edited_left_iff hle).mp hj_nc⟩
    have hs_cnc_orig : (e.rightPartStar x ++ [c_nc]) <:+: e.orig := by
      rcases hsuf with ⟨u, hu⟩
      have h1 : (e.rightPartStar x ++ [c_nc]) <:+ (x ++ [c_nc]) :=
        ⟨u, by rw [← List.append_assoc, hu]⟩
      exact h1.isInfix.trans hx_cnc_orig
    -- Meanwhile at the crossing occurrence `j_* = e.leftNewPos x`, `x` cannot reach the end of
    -- `e.edited` because `x ∈ MR(T')` does not contain `e.endMarker`.
    have hmr_mem : x ∈ maximalRepeatSet e.edited :=
      (Finset.mem_sdiff.mp (e.N3_subset_N hx3a.1)).1
    have hk_lt : e.leftNewPos x + x.length < e.edited.length := by
      have hle := hln.1.1
      by_contra hge
      have heq : e.leftNewPos x + x.length = e.edited.length := by omega
      have hsuf_ed : x <:+ e.edited := by
        rcases occursAt_iff_exists.mp hln.1 with ⟨u, v, hT, hu⟩
        have hv : v = [] := by
          have := congrArg List.length hT
          simp only [List.length_append] at this
          exact List.eq_nil_of_length_eq_zero (by omega)
        subst hv
        exact ⟨u, by simpa using hT.symm⟩
      have hx_ne : x ≠ [] := by
        intro h0; subst h0
        have hnil_mr : ([] : List α) ∈ maximalRepeatSet e.orig :=
          mem_maximalRepeatSet.mpr (maximalRepeat_nil e.orig_hasUniqueEndMarker.ne_nil)
        have hxN := e.N3_subset_N hx3a.1
        rw [mem_N] at hxN
        exact hxN.2 (mem_maximalSet.mpr (mem_maximalRepeatSet.mp hnil_mr).1)
      have hd_in : e.endMarker ∈ x := by
        rcases e.edited_hasUniqueEndMarker with ⟨w, _, _, hw⟩
        rcases hsuf_ed with ⟨u, hu⟩
        have hlast : x.getLast hx_ne = e.endMarker := by
          have h1 := congrArg List.getLast? (hu.trans hw)
          rw [List.getLast?_append_of_ne_nil _ hx_ne,
            List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at h1
          simp only [List.getLast?_singleton, List.getLast?_eq_some_getLast hx_ne] at h1
          exact Option.some.inj h1
        rw [← hlast]
        exact List.getLast_mem hx_ne
      exact e.edited_hasUniqueEndMarker.not_mem_maximalRepeat hmr_mem hd_in
    set c_cr := e.edited[e.leftNewPos x + x.length]'hk_lt
    have hc_ne : c_cr ≠ c_nc := by
      intro heq
      apply hc_not_cr
      rw [mem_crossingRightExts]
      refine ⟨hc_re, e.leftNewPos x, Finset.mem_filter.mpr
        ⟨mem_begPos.mpr hln.1, ⟨hb.1, by omega⟩⟩, ?_⟩
      exact occursAt_append_singleton_iff.mpr ⟨hln.1, hk_lt, heq⟩
    have hs_ccr_orig : (e.rightPartStar x ++ [c_cr]) <:+: e.orig := by
      have hlen_ed := e.qp_add_right_eq_edited
      have hlen_rp : (e.rightPartStar x).length = e.leftNewPos x + x.length - e.qp := by
        rw [rightPartStar, e.rightPart_eq, List.length_take, List.length_drop,
          Nat.min_eq_left (by omega)]
      have hocc_ed : OccursAt e.edited (e.rightPartStar x ++ [c_cr]) e.qp := by
        refine occursAt_append_singleton_iff.mpr ⟨?_, by omega, ?_⟩
        · refine ⟨by omega, ?_⟩
          rw [hlen_rp, rightPartStar, e.rightPart_eq]
        · dsimp only [c_cr]
          congr 1
          omega
      exact infix_iff_exists_occursAt.mpr
        ⟨e.qp - e.qp + e.q, (e.occursAt_edited_right_iff le_rfl).mp hocc_ed⟩
    refine ⟨hinf, Or.inl ?_⟩
    exact two_le_card_rightExts_iff.mpr ⟨c_cr, c_nc, hc_ne, hs_ccr_orig, hs_cnc_orig⟩

/-- **Lemma 2 (`lem:N1edge`, part 1)**: `U_*(x) ∈ M(T)` for all `x ∈ N₁ ∪ N₃A`. -/
theorem U_star_mem_maximalSet [DecidableEq α] {e : SingleEdit α} {x : List α}
    (hx : x ∈ e.N1 ∪ e.N3A) : e.U_star x ∈ maximalSet e.orig :=
  mem_maximalSet.mpr (lexp_maximal (e.rightPartStar_rightMax hx))

/-- **Lemma 2 (`lem:N1edge`, part 2)**: `U_*` is injective on `N₁ ∪ N₃A`. -/
theorem U_star_injOn [DecidableEq α] (e : SingleEdit α) :
    Set.InjOn e.U_star (e.N1 ∪ e.N3A : Finset (List α)) := by
  intro x₁ hx₁ x₂ hx₂ heq
  rw [Finset.mem_coe] at hx₁ hx₂
  have hln₁ := e.leftNewPos_spec hx₁
  have hln₂ := e.leftNewPos_spec hx₂
  have hb₁ := e.isLeftNew_bounds hln₁
  have hb₂ := e.isLeftNew_bounds hln₂
  have hrm₁ := e.rightPartStar_rightMax hx₁
  have hrm₂ := e.rightPartStar_rightMax hx₂
  set k₁ := e.leftNewPos x₁ + x₁.length
  set k₂ := e.leftNewPos x₂ + x₂.length
  have hlen₁ : (e.rightPartStar x₁).length = k₁ - e.qp := by
    rw [rightPartStar, e.rightPart_eq, List.length_take, List.length_drop]
    have := hln₁.1.1; omega
  have hlen₂ : (e.rightPartStar x₂).length = k₂ - e.qp := by
    rw [rightPartStar, e.rightPart_eq, List.length_take, List.length_drop]
    have := hln₂.1.1; omega
  -- First show `k₁ = k₂` via `lexp_ne_of_strict_prefix`.
  have hk_eq : k₁ = k₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpre : e.rightPartStar x₁ <+: e.rightPartStar x₂ := by
        rw [rightPartStar, rightPartStar, e.rightPart_eq_take_right, e.rightPart_eq_take_right]
        exact List.take_prefix_take_left (by omega)
      have hne_s : e.rightPartStar x₁ ≠ e.rightPartStar x₂ := fun h => by
        have := congrArg List.length h; omega
      exact lexp_ne_of_strict_prefix hpre hne_s hrm₂.1 heq
    · have hpre : e.rightPartStar x₂ <+: e.rightPartStar x₁ := by
        rw [rightPartStar, rightPartStar, e.rightPart_eq_take_right, e.rightPart_eq_take_right]
        exact List.take_prefix_take_left (by omega)
      have hne_s : e.rightPartStar x₂ ≠ e.rightPartStar x₁ := fun h => by
        have := congrArg List.length h; omega
      exact lexp_ne_of_strict_prefix hpre hne_s hrm₁.1 heq.symm
  -- With `k₁ = k₂`, if `|x₁| ≠ |x₂|`, the shorter string's left-new occurrence sits strictly inside
  -- the longer string, contradicting `IsLeftNew` since the longer string occurs in `e.orig`.
  have hstep : ∀ {a b : List α}, a ∈ e.N1 ∪ e.N3A → b ∈ e.N1 ∪ e.N3A →
      e.leftNewPos a + a.length = e.leftNewPos b + b.length → a.length < b.length → False := by
    intro a b ha hb hkeq hlt
    have hlna := e.leftNewPos_spec ha
    have hlnb := e.leftNewPos_spec hb
    have hba := e.isLeftNew_bounds hlna
    have hinfb := e.infix_orig_of_mem_N1_union_N3A hb
    have hj_pos : 0 < e.leftNewPos a := by omega
    rcases hlna.2 with ⟨hj0, _⟩ | ⟨_, hlt_a, hnot_ax⟩
    · omega
    · have hocc_ax : OccursAt e.edited (e.edited[e.leftNewPos a - 1]'hlt_a :: a)
          (e.leftNewPos a - 1) :=
        occursAt_cons_iff.mpr ⟨by rw [Nat.sub_add_cancel hj_pos]; exact hlna.1, hlt_a, rfl⟩
      -- `a`'s left-extended occurrence `[j_a - 1, k_a)` sits inside `b`'s occurrence `[j_b, k_b)`.
      have hsuf_ax : (e.edited[e.leftNewPos a - 1]'hlt_a :: a) <:+ b := by
        have hlen_ax : (e.edited[e.leftNewPos a - 1]'hlt_a :: a).length ≤ b.length := by
          simp; omega
        refine ⟨b.take (b.length - (a.length + 1)), ?_⟩
        have hb2 := hlnb.1.2
        have ha2 := hocc_ax.2
        have hsplit : (e.edited.drop (e.leftNewPos b)).take b.length =
            (e.edited.drop (e.leftNewPos b)).take (b.length - (a.length + 1)) ++
              ((e.edited.drop (e.leftNewPos b)).drop (b.length - (a.length + 1))).take
                (a.length + 1) := by
          have hsum : b.length = (b.length - (a.length + 1)) + (a.length + 1) := by omega
          conv_lhs => rw [hsum, List.take_add]
        have hpre : b.take (b.length - (a.length + 1)) =
            (e.edited.drop (e.leftNewPos b)).take (b.length - (a.length + 1)) := by
          calc
            b.take (b.length - (a.length + 1))
              = ((e.edited.drop (e.leftNewPos b)).take b.length).take
                  (b.length - (a.length + 1)) := by rw [hb2]
            _ = (e.edited.drop (e.leftNewPos b)).take (b.length - (a.length + 1)) := by
                rw [List.take_take, Nat.min_eq_left (by omega)]
        have hsuf : e.edited[e.leftNewPos a - 1]'hlt_a :: a =
            ((e.edited.drop (e.leftNewPos b)).drop (b.length - (a.length + 1))).take
              (a.length + 1) := by
          rw [List.drop_drop]
          have hidx : e.leftNewPos b + (b.length - (a.length + 1)) = e.leftNewPos a - 1 := by omega
          rw [hidx]
          simpa using ha2.symm
        rw [hpre, hsuf, ← hsplit, hb2]
      exact hnot_ax (hsuf_ax.isInfix.trans hinfb)
  by_contra hne_x
  have hlen_eq : x₁.length = x₂.length := by
    by_contra hne_l
    rcases lt_or_gt_of_ne hne_l with hlt | hgt
    · exact hstep hx₁ hx₂ hk_eq hlt
    · exact hstep hx₂ hx₁ hk_eq.symm hgt
  have hj_eq : e.leftNewPos x₁ = e.leftNewPos x₂ := by omega
  have h1 := hln₁.1.2
  have h2 := hln₂.1.2
  rw [hj_eq, hlen_eq] at h1
  exact hne_x (h1.symm.trans h2)

/-- **Lemma 2 (`lem:N1edge`, part 3)**: `D_{T'}(x) ≤ D_T(U_*(x)) + 2` for all `x ∈ N₁ ∪ N₃A`. -/
theorem outDeg_le_outDeg_U_star_add_two [DecidableEq α] {e : SingleEdit α} {x : List α}
    (hx : x ∈ e.N1 ∪ e.N3A) :
    outDeg e.edited x ≤ outDeg e.orig (e.U_star x) + 2 :=
  e.outDeg_le_outDeg_lexp_add_two (e.rightPartStar_suffix hx) (e.rightPart_infix_orig _)

/-- `Nmax = { x ∈ N₁ ∪ N₃A | D_{T'}(x) = D_T(U_*(x)) + 2 }`. -/
@[expose] def Nmax [DecidableEq α] (e : SingleEdit α) : Finset (List α) :=
  (e.N1 ∪ e.N3A).filter fun x => outDeg e.edited x = outDeg e.orig (e.U_star x) + 2

/-- `Nmid = { x ∈ N₁ ∪ N₃A | D_{T'}(x) = D_T(U_*(x)) + 1 }`. -/
@[expose] def Nmid [DecidableEq α] (e : SingleEdit α) : Finset (List α) :=
  (e.N1 ∪ e.N3A).filter fun x => outDeg e.edited x = outDeg e.orig (e.U_star x) + 1

/-- `Nless = { x ∈ N₁ ∪ N₃A | D_{T'}(x) ≤ D_T(U_*(x)) }`. -/
@[expose] def Nless [DecidableEq α] (e : SingleEdit α) : Finset (List α) :=
  (e.N1 ∪ e.N3A).filter fun x => outDeg e.edited x ≤ outDeg e.orig (e.U_star x)

theorem sum_outDeg_U_star_le_cdawgSize [DecidableEq α] (e : SingleEdit α) :
    ∑ x ∈ e.N1 ∪ e.N3A, outDeg e.orig (e.U_star x) ≤ cdawgSize e.orig := by
  have himg : ∑ x ∈ e.N1 ∪ e.N3A, outDeg e.orig (e.U_star x) =
      ∑ u ∈ (e.N1 ∪ e.N3A).image e.U_star, outDeg e.orig u :=
    (Finset.sum_image (f := outDeg e.orig) (g := e.U_star) e.U_star_injOn).symm
  rw [himg]
  have hsub : (e.N1 ∪ e.N3A).image e.U_star ⊆ maximalSet e.orig := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    exact e.U_star_mem_maximalSet hx
  calc
    ∑ u ∈ (e.N1 ∪ e.N3A).image e.U_star, outDeg e.orig u
      ≤ ∑ u ∈ maximalSet e.orig, outDeg e.orig u :=
        Finset.sum_le_sum_of_subset hsub
    _ = cdawgSize e.orig := by
        have horig_mem : e.orig ∈ maximalSet e.orig :=
          mem_maximalSet.mpr (maximal_self e.orig)
        rw [cdawgSize_eq_sum_outDeg, ← Finset.sum_erase_add _ _ horig_mem,
          outDeg_self_eq_zero, Nat.add_zero]
        rfl

theorem card_N1_union_N3A_le_card_maximalSet [DecidableEq α] (e : SingleEdit α) :
    (e.N1 ∪ e.N3A).card ≤ (maximalSet e.orig).card :=
  Finset.card_le_card_of_injOn e.U_star (fun _ hx => e.U_star_mem_maximalSet hx) e.U_star_injOn

/-- **Lemma 3 (`lem:dt1`)**:
`∑_{x ∈ N₁ ∪ N₃A} D_{T'}(x) + |Nmid| + 2|Nless| ≤ e(T) + 2|M(T)|`. -/
theorem lem_dt1 [DecidableEq α] (e : SingleEdit α) :
    (∑ x ∈ e.N1 ∪ e.N3A, outDeg e.edited x) + e.Nmid.card + 2 * e.Nless.card ≤
      cdawgSize e.orig + 2 * (maximalSet e.orig).card := by
  have hpoint : ∀ x ∈ e.N1 ∪ e.N3A,
      outDeg e.edited x + (if x ∈ e.Nmid then 1 else 0) + (if x ∈ e.Nless then 2 else 0) ≤
        outDeg e.orig (e.U_star x) + 2 := by
    intro x hx
    have hle := e.outDeg_le_outDeg_U_star_add_two hx
    simp only [Nmid, Nless, Finset.mem_filter, hx, true_and]
    split_ifs <;> omega
  have hsum := Finset.sum_le_sum hpoint
  have hmid : ∑ x ∈ e.N1 ∪ e.N3A, (if x ∈ e.Nmid then (1 : ℕ) else 0) = e.Nmid.card := by
    rw [← Finset.sum_filter, Finset.sum_const_nat (fun _ _ => rfl), mul_one]
    congr 1
    ext x
    simp [Nmid]
  have hless : ∑ x ∈ e.N1 ∪ e.N3A, (if x ∈ e.Nless then (2 : ℕ) else 0) = 2 * e.Nless.card := by
    rw [← Finset.sum_filter, Finset.sum_const_nat (fun _ _ => rfl), mul_comm]
    congr 2
    ext x
    simp [Nless]
  have htwo : ∑ _x ∈ e.N1 ∪ e.N3A, (2 : ℕ) = (e.N1 ∪ e.N3A).card * 2 :=
    Finset.sum_const_nat (fun _ _ => rfl)
  simp only [Finset.sum_add_distrib, hmid, hless, htwo] at hsum
  have hU := e.sum_outDeg_U_star_le_cdawgSize
  have hcard := e.card_N1_union_N3A_le_card_maximalSet
  omega

/-- **Repaired Lemma 1 (no double shadowing of both `x_L` and `x_R` endpoints)**:
for any `x ∈ N₁ ∪ N₃A`, it is impossible for longer strings `y, z ∈ N₁ ∪ N₃A` to share both
the leftmost crossing ending position `k_L(x)` and the rightmost crossing ending position
`k_R(x)`. -/
theorem lem_no_double_shadow_repaired [DecidableEq α] (e : SingleEdit α) {x y z : List α}
    (hx : x ∈ e.N1 ∪ e.N3A) (hy : y ∈ e.N1 ∪ e.N3A) (hz : z ∈ e.N1 ∪ e.N3A)
    (hxy : x.length < y.length) (hxz : x.length < z.length)
    {jL jR jy jz : ℕ}
    (hL_mem : jL ∈ e.crossingBegPos x) (hR_mem : jR ∈ e.crossingBegPos x)
    (hL_min : ∀ j ∈ e.crossingBegPos x, jL ≤ j)
    (hR_max : ∀ j ∈ e.crossingBegPos x, j ≤ jR)
    (hy_occ : OccursAt e.edited y jy) (hz_occ : OccursAt e.edited z jz)
    (hky : jL + x.length = jy + y.length)
    (hkz : jR + x.length = jz + z.length) : False := by
  have hln := e.leftNewPos_spec hx
  have hb := e.isLeftNew_bounds hln
  set j₀ := e.leftNewPos x
  have hj0_cr : j₀ ∈ e.crossingBegPos x :=
    Finset.mem_filter.mpr ⟨mem_begPos.mpr hln.1, ⟨hb.1, by omega⟩⟩
  have hL_le : jL ≤ j₀ := hL_min j₀ hj0_cr
  have hR_ge : j₀ ≤ jR := hR_max j₀ hj0_cr
  -- Show that either `jL` or `jR` is itself left-new!
  have hLR_ln : e.IsLeftNew x jL ∨ e.IsLeftNew x jR := by
    by_cases h1 : j₀ = jL
    · exact Or.inl (h1 ▸ hln)
    · right
      by_cases h2 : j₀ = jR
      · exact h2 ▸ hln
      · have hL_lt : jL < j₀ := by omega
        have hR_gt : j₀ < jR := by omega
        have hL_occ := mem_begPos.mp (Finset.mem_filter.mp hL_mem).1
        have hL_cr := (Finset.mem_filter.mp hL_mem).2
        have hR_occ := mem_begPos.mp (Finset.mem_filter.mp hR_mem).1
        have hR_cr := (Finset.mem_filter.mp hR_mem).2
        rcases hln.2 with ⟨hj0_zero, _⟩ | ⟨_, hlt0, hnot0⟩
        · omega
        · have hltR : jR - 1 < e.edited.length := by have := hR_occ.1; omega
          have hch := e.three_crossing_leftChar_eq hL_occ hln.1 hR_occ hL_lt hR_gt
            hL_cr.2 hR_cr.1 hlt0 hltR
          refine ⟨hR_occ, Or.inr ⟨by omega, hltR, ?_⟩⟩
          rwa [← hch]
  -- A left-new occurrence of `x` cannot share its right endpoint with any longer `w ∈ N₁ ∪ N₃A`.
  have hkill : ∀ {j jw : ℕ} {w : List α}, e.IsLeftNew x j → w ∈ e.N1 ∪ e.N3A →
      OccursAt e.edited w jw → x.length < w.length → j + x.length = jw + w.length → False := by
    intro j jw w hlnj hw hoccw hlt hkeq
    have hinfw := e.infix_orig_of_mem_N1_union_N3A hw
    have hj_pos : 0 < j := by omega
    rcases hlnj.2 with ⟨hj0, _⟩ | ⟨_, hltj, hnotj⟩
    · omega
    · have hocc_ax : OccursAt e.edited (e.edited[j - 1]'hltj :: x) (j - 1) :=
        occursAt_cons_iff.mpr ⟨by rw [Nat.sub_add_cancel hj_pos]; exact hlnj.1, hltj, rfl⟩
      have hsuf : (e.edited[j - 1]'hltj :: x) <:+ w := by
        refine ⟨w.take (w.length - (x.length + 1)), ?_⟩
        have hw2 := hoccw.2
        have ha2 := hocc_ax.2
        have hsplit : (e.edited.drop jw).take w.length =
            (e.edited.drop jw).take (w.length - (x.length + 1)) ++
              ((e.edited.drop jw).drop (w.length - (x.length + 1))).take (x.length + 1) := by
          have hsum : w.length = (w.length - (x.length + 1)) + (x.length + 1) := by omega
          conv_lhs => rw [hsum, List.take_add]
        have hpre : w.take (w.length - (x.length + 1)) =
            (e.edited.drop jw).take (w.length - (x.length + 1)) := by
          calc
            w.take (w.length - (x.length + 1))
              = ((e.edited.drop jw).take w.length).take (w.length - (x.length + 1)) := by rw [hw2]
            _ = (e.edited.drop jw).take (w.length - (x.length + 1)) := by
                rw [List.take_take, Nat.min_eq_left (by omega)]
        have hsuf' : e.edited[j - 1]'hltj :: x =
            ((e.edited.drop jw).drop (w.length - (x.length + 1))).take (x.length + 1) := by
          rw [List.drop_drop]
          have hidx : jw + (w.length - (x.length + 1)) = j - 1 := by omega
          rw [hidx]
          simpa using ha2.symm
        rw [hpre, hsuf', ← hsplit, hw2]
      exact hnotj (hsuf.isInfix.trans hinfw)
  rcases hLR_ln with hL_ln | hR_ln
  · exact hkill hL_ln hy hy_occ hxy hky
  · exact hkill hR_ln hz hz_occ hxz hkz

/-! ## Section 2.2: `uc(T)`, `wc(T)`, Lemma 4, Lemma 5 (`lem:size_L`), and `lem:dt2` -/

/-- Old (non-new) right-extensions of `x` in `T'`: characters `a` with `x ++ [a] ∈ Substr(T)`. -/
@[expose] def oldRightExts [DecidableEq α] (e : SingleEdit α) (x : List α) : Finset α :=
  (rightExts e.edited x).filter fun a => (x ++ [a]) <:+: e.orig

/-- New right-extensions of `x` in `T'`: characters `a` with `x ++ [a] ∉ Substr(T)`. -/
@[expose] def newRightExts [DecidableEq α] (e : SingleEdit α) (x : List α) : Finset α :=
  (rightExts e.edited x).filter fun a => ¬ (x ++ [a]) <:+: e.orig

/-- Total count `uc(T)` of old right-extensions summed over `N₂ ∪ Q`. -/
@[expose] def uc [DecidableEq α] (e : SingleEdit α) : ℕ :=
  ∑ x ∈ e.N2 ∪ e.Q, (e.oldRightExts x).card

/-- Total count `wc(T)` of new right-extensions summed over `N₂ ∪ Q`. -/
@[expose] def wc [DecidableEq α] (e : SingleEdit α) : ℕ :=
  ∑ x ∈ e.N2 ∪ e.Q, (e.newRightExts x).card

theorem outDeg_eq_old_add_new [DecidableEq α] (e : SingleEdit α) (x : List α) :
    outDeg e.edited x = (e.oldRightExts x).card + (e.newRightExts x).card := by
  rw [outDeg_eq_card, oldRightExts, newRightExts, Finset.card_filter_add_card_filter_not]

theorem sum_outDeg_N2_union_Q_eq_uc_add_wc [DecidableEq α] (e : SingleEdit α) :
    ∑ x ∈ e.N2 ∪ e.Q, outDeg e.edited x = e.uc + e.wc := by
  rw [uc, wc, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => e.outDeg_eq_old_add_new x

theorem card_oldRightExts_le_one_of_mem_N2 [DecidableEq α] {e : SingleEdit α} {x : List α}
    (hx : x ∈ e.N2) : (e.oldRightExts x).card ≤ 1 := by
  rw [mem_N2, mem_N] at hx
  have hnot_rm : ¬ RightMax e.orig x := fun hrm =>
    hx.1.2 (mem_maximalSet.mpr ⟨hx.2, hrm⟩)
  by_contra hgt
  have h2 : 2 ≤ (e.oldRightExts x).card := by omega
  have hsub : e.oldRightExts x ⊆ rightExts e.orig x := fun a ha =>
    mem_rightExts.mpr (Finset.mem_filter.mp ha).2
  exact hnot_rm ⟨hx.2.1, Or.inl (h2.trans (Finset.card_le_card hsub))⟩

theorem card_oldRightExts_le_outDeg_orig [DecidableEq α] (e : SingleEdit α) (x : List α) :
    (e.oldRightExts x).card ≤ outDeg e.orig x :=
  Finset.card_le_card fun _ ha => mem_rightExts.mpr (Finset.mem_filter.mp ha).2

/-- **Refined Lemma 4**: keeps the exact sum of out-degrees of deleted `MR(T) \ Q` nodes, which
cancels `|V₁| + |V₂a| + |V₂b|` in Section 3. -/
theorem lem_uc_refined [DecidableEq α] (e : SingleEdit α) :
    e.uc + ∑ u ∈ maximalRepeatSet e.orig \ e.Q, outDeg e.orig u ≤
      e.N2.card + cdawgSize e.orig := by
  rw [uc, Finset.sum_union e.disjoint_N2_Q]
  have hN2 : ∑ x ∈ e.N2, (e.oldRightExts x).card ≤ e.N2.card := by
    calc
      ∑ x ∈ e.N2, (e.oldRightExts x).card ≤ ∑ _x ∈ e.N2, 1 :=
        Finset.sum_le_sum fun x hx => e.card_oldRightExts_le_one_of_mem_N2 hx
      _ = e.N2.card := by simp
  have hQ : ∑ x ∈ e.Q, (e.oldRightExts x).card ≤ ∑ x ∈ e.Q, outDeg e.orig x :=
    Finset.sum_le_sum fun x _ => e.card_oldRightExts_le_outDeg_orig x
  have hQ_sub : e.Q ⊆ maximalRepeatSet e.orig := Finset.inter_subset_right
  have hsplit : (∑ x ∈ e.Q, outDeg e.orig x) +
      (∑ u ∈ maximalRepeatSet e.orig \ e.Q, outDeg e.orig u) = cdawgSize e.orig := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hQ_sub,
      cdawgSize_eq_sum_outDeg]
  omega

/-- **Lemma 4 (`uc(T) ≤ |N₂| + e(T)`)**. -/
theorem lem_uc_le [DecidableEq α] (e : SingleEdit α) :
    e.uc ≤ e.N2.card + cdawgSize e.orig := by
  have := e.lem_uc_refined
  omega

/-- All pairs `(x, a)` where `x ∈ N₂ ∪ Q` and `a` is a new right-extension of `x` in `T'`. -/
@[expose] def newRightExtPairs [DecidableEq α] (e : SingleEdit α) : Finset (List α × α) :=
  (e.N2 ∪ e.Q).biUnion fun x => (e.newRightExts x).image fun a => (x, a)

theorem mem_newRightExtPairs [DecidableEq α] {e : SingleEdit α} {x : List α} {a : α} :
    (x, a) ∈ e.newRightExtPairs ↔ x ∈ e.N2 ∪ e.Q ∧ a ∈ e.newRightExts x := by
  simp only [newRightExtPairs, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨x', hx', a', ha', rfl, rfl⟩
    exact ⟨hx', ha'⟩
  · rintro ⟨hx, ha⟩
    exact ⟨x, hx, a, ha, rfl, rfl⟩

theorem card_newRightExtPairs_eq_wc [DecidableEq α] (e : SingleEdit α) :
    e.newRightExtPairs.card = e.wc := by
  rw [newRightExtPairs, wc, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun x _ => ?_
    exact Finset.card_image_of_injective _ fun a b h => (Prod.mk.inj h).2
  · intro x₁ _ x₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨a₁, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨a₂, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm

/-- Leftmost occurrence position of `w` in `T'` (returns `0` if `w` does not occur). -/
@[expose] def minBegPos [DecidableEq α] (T w : List α) : ℕ :=
  if h : (begPos T w).Nonempty then (begPos T w).min' h else 0

theorem minBegPos_spec [DecidableEq α] {T w : List α} (hw : w <:+: T) :
    OccursAt T w (minBegPos T w) := by
  have hne : (begPos T w).Nonempty := begPos_nonempty_iff.mpr hw
  have hmem := Finset.min'_mem (begPos T w) hne
  simpa [minBegPos, hne] using mem_begPos.mp hmem

/-- Canonical `M(T)` node `rexp_T(P_{(xa)_L})` assigned to each new right-extension `(x, a)`. -/
@[expose] def newPairMap [DecidableEq α] (e : SingleEdit α) (p : List α × α) : List α :=
  rexp e.orig (e.leftPart (minBegPos e.edited (p.1 ++ [p.2])))

theorem leftMax_orig_of_mem_N2_union_Q [DecidableEq α] {e : SingleEdit α} {x : List α}
    (hx : x ∈ e.N2 ∪ e.Q) : LeftMax e.orig x := by
  rw [Finset.mem_union] at hx
  rcases hx with hx2 | hxQ
  · exact (Finset.mem_filter.mp hx2).2
  · exact (mem_maximalRepeatSet.mp (Finset.mem_inter.mp hxQ).2).1.1

theorem leftPart_prefix_of_occursAt (e : SingleEdit α) {w : List α} {j : ℕ}
    (hocc : OccursAt e.edited w j) (hj : j ≤ e.p) (hk : e.p ≤ j + w.length) :
    e.leftPart j <+: w := by
  refine ⟨w.drop (e.p - j), ?_⟩
  have hpre : e.leftPart j = w.take (e.p - j) := by
    rw [e.leftPart_eq, ← hocc.2, List.take_take, Nat.min_eq_left (by omega)]
  rw [hpre, List.take_append_drop]

theorem newPairMap_leftPart_leftMax [DecidableEq α] {e : SingleEdit α} {x : List α} {a : α}
    (hmem : (x, a) ∈ e.newRightExtPairs) :
    LeftMax e.orig (e.leftPart (minBegPos e.edited (x ++ [a]))) := by
  rw [mem_newRightExtPairs] at hmem
  have hlm_x := e.leftMax_orig_of_mem_N2_union_Q hmem.1
  have ha_re := (Finset.mem_filter.mp hmem.2).1
  have hnot := (Finset.mem_filter.mp hmem.2).2
  have hocc := minBegPos_spec (mem_rightExts.mp ha_re)
  have hb := e.new_rightExt_bounds hocc hnot
  have hpre := e.leftPart_prefix_of_occursAt (occursAt_append_singleton_iff.mp hocc).1 hb.1 hb.2.1
  exact leftMax_prefix hpre hlm_x

/-- **Lemma 5 (`lem:size_L`, part 1)**: `newPairMap` lands in `M(T)`. -/
theorem newPairMap_mem_maximalSet [DecidableEq α] {e : SingleEdit α} {p : List α × α}
    (hp : p ∈ e.newRightExtPairs) : e.newPairMap p ∈ maximalSet e.orig :=
  mem_maximalSet.mpr (rexp_maximal (e.newPairMap_leftPart_leftMax hp))

/-- **Lemma 5 (`lem:size_L`, part 2)**: `newPairMap` is injective on all new right-extensions of
`N₂ ∪ Q`. -/
theorem newPairMap_injOn [DecidableEq α] (e : SingleEdit α) :
    Set.InjOn e.newPairMap (e.newRightExtPairs : Set (List α × α)) := by
  rintro ⟨x₁, a₁⟩ hp₁ ⟨x₂, a₂⟩ hp₂ heq
  rw [Finset.mem_coe, mem_newRightExtPairs] at hp₁ hp₂
  have hnot₁ := (Finset.mem_filter.mp hp₁.2).2
  have hnot₂ := (Finset.mem_filter.mp hp₂.2).2
  have hocc₁ := minBegPos_spec (mem_rightExts.mp (Finset.mem_filter.mp hp₁.2).1)
  have hocc₂ := minBegPos_spec (mem_rightExts.mp (Finset.mem_filter.mp hp₂.2).1)
  have hb₁ := e.new_rightExt_bounds hocc₁ hnot₁
  have hb₂ := e.new_rightExt_bounds hocc₂ hnot₂
  set j₁ := minBegPos e.edited (x₁ ++ [a₁])
  set j₂ := minBegPos e.edited (x₂ ++ [a₂])
  have hinf₁ : e.leftPart j₁ <:+: e.orig := e.leftPart_infix_orig j₁
  have hinf₂ : e.leftPart j₂ <:+: e.orig := e.leftPart_infix_orig j₂
  have hlen₁ : (e.leftPart j₁).length = e.p - j₁ := by
    rw [e.leftPart_eq_drop_left, List.length_drop, e.p_eq_length]
  have hlen₂ : (e.leftPart j₂).length = e.p - j₂ := by
    rw [e.leftPart_eq_drop_left, List.length_drop, e.p_eq_length]
  -- First show `j₁ = j₂` via `rexp_ne_of_strict_suffix`.
  have hj_eq : j₁ = j₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsuf : e.leftPart j₂ <:+ e.leftPart j₁ := by
        rw [e.leftPart_eq_drop_left, e.leftPart_eq_drop_left]
        have hdrop : e.left.drop j₂ = (e.left.drop j₁).drop (j₂ - j₁) := by
          rw [List.drop_drop, Nat.add_sub_cancel' (le_of_lt hlt)]
        rw [hdrop]
        exact List.drop_suffix _ _
      have hne_l : e.leftPart j₂ ≠ e.leftPart j₁ := fun h => by
        have := congrArg List.length h; omega
      exact rexp_ne_of_strict_suffix hsuf hne_l hinf₁ heq.symm
    · have hsuf : e.leftPart j₁ <:+ e.leftPart j₂ := by
        rw [e.leftPart_eq_drop_left, e.leftPart_eq_drop_left]
        have hdrop : e.left.drop j₁ = (e.left.drop j₂).drop (j₁ - j₂) := by
          rw [List.drop_drop, Nat.add_sub_cancel' (le_of_lt hgt)]
        rw [hdrop]
        exact List.drop_suffix _ _
      have hne_l : e.leftPart j₁ ≠ e.leftPart j₂ := fun h => by
        have := congrArg List.length h; omega
      exact rexp_ne_of_strict_suffix hsuf hne_l hinf₂ heq
  -- Now `x₁ ++ [a₁]` and `x₂ ++ [a₂]` start at the same position `j₁ = j₂` in `T'`.
  -- If `|x₁| < |x₂|`, then `x₁ ++ [a₁] <+: x₂ <:+: e.orig`, contradicting `hnot₁`!
  have hstep : ∀ {u v : List α} {c d : α},
      u ∈ e.N2 ∪ e.Q → v ∈ e.N2 ∪ e.Q →
      ¬ (u ++ [c]) <:+: e.orig →
      OccursAt e.edited (u ++ [c]) j₁ → OccursAt e.edited (v ++ [d]) j₁ →
      u.length < v.length → False := by
    intro u v c d _ hv hnotu hou hov hlt
    have hv_orig : v <:+: e.orig := (e.leftMax_orig_of_mem_N2_union_Q hv).1
    have hpre : (u ++ [c]) <+: v := by
      have hlen_uc : (u ++ [c]).length ≤ v.length := by simp; omega
      have hov_v : OccursAt e.edited v j₁ := (occursAt_append_singleton_iff.mp hov).1
      refine ⟨v.drop (u.length + 1), ?_⟩
      have h1 : (u ++ [c]) = v.take (u.length + 1) := by
        rw [← hov_v.2, List.take_take, Nat.min_eq_left (by omega)]
        simpa using hou.2.symm
      rw [h1, List.take_append_drop]
    exact hnotu (hpre.isInfix.trans hv_orig)
  have hocc₂' : OccursAt e.edited (x₂ ++ [a₂]) j₁ := hj_eq ▸ hocc₂
  have hlen_eq : x₁.length = x₂.length := by
    by_contra hne_l
    rcases lt_or_gt_of_ne hne_l with hlt | hgt
    · exact hstep hp₁.1 hp₂.1 hnot₁ hocc₁ hocc₂' hlt
    · exact hstep hp₂.1 hp₁.1 hnot₂ hocc₂' hocc₁ hgt
  have hlist_eq : x₁ ++ [a₁] = x₂ ++ [a₂] := by
    have h1 := hocc₁.2
    have h2 := hocc₂'.2
    have hlen_app : (x₁ ++ [a₁]).length = (x₂ ++ [a₂]).length := by simp [hlen_eq]
    rw [hlen_app] at h1
    exact h1.symm.trans h2
  have hx_eq : x₁ = x₂ := List.append_inj_left hlist_eq hlen_eq
  have ha_eq : a₁ = a₂ := List.singleton_inj.mp (List.append_inj_right hlist_eq hlen_eq)
  exact Prod.ext hx_eq ha_eq

/-- **Lemma 5 (`lem:size_L`, part 3)**: `wc(T) ≤ |M(T)|`. -/
theorem lem_size_L [DecidableEq α] (e : SingleEdit α) :
    e.wc ≤ (maximalSet e.orig).card := by
  rw [← e.card_newRightExtPairs_eq_wc]
  exact Finset.card_le_card_of_injOn e.newPairMap
    (fun _ hp => e.newPairMap_mem_maximalSet hp) e.newPairMap_injOn

theorem newRightExts_nonempty_of_mem_N2 [DecidableEq α] {e : SingleEdit α} {x : List α}
    (hx : x ∈ e.N2) : (e.newRightExts x).Nonempty := by
  have hmr : x ∈ maximalRepeatSet e.edited :=
    (Finset.mem_sdiff.mp (e.N2_subset_N hx)).1
  have hge2 : 2 ≤ outDeg e.edited x := fact_outdegree e.edited_hasUniqueEndMarker hmr
  have hold : (e.oldRightExts x).card ≤ 1 := e.card_oldRightExts_le_one_of_mem_N2 hx
  have hsplit := e.outDeg_eq_old_add_new x
  exact Finset.card_pos.mp (by omega)

theorem newRightExts_nonempty_of_mem_Q1 [DecidableEq α] {e : SingleEdit α} {x : List α}
    (hx : x ∈ e.Q1) : (e.newRightExts x).Nonempty := by
  rw [mem_Q1] at hx
  rcases hx.2 with ⟨a, ha, hnot⟩
  exact ⟨a, Finset.mem_filter.mpr ⟨ha, hnot⟩⟩

theorem card_N2_add_card_Q1_le [DecidableEq α] (e : SingleEdit α) :
    e.N2.card + e.Q1.card ≤ (maximalSet e.orig).card := by
  have hQ1_sub : e.Q1 ⊆ e.Q := Finset.filter_subset _ _
  have hdisj : Disjoint e.N2 e.Q1 := e.disjoint_N2_Q.mono_right hQ1_sub
  have hsub : e.N2 ∪ e.Q1 ⊆ e.N2 ∪ e.Q := Finset.union_subset_union_right hQ1_sub
  have hle : e.N2.card + e.Q1.card ≤ e.wc := by
    rw [← Finset.card_union_of_disjoint hdisj, wc]
    calc
      (e.N2 ∪ e.Q1).card = ∑ _x ∈ e.N2 ∪ e.Q1, 1 := by simp
      _ ≤ ∑ x ∈ e.N2 ∪ e.Q1, (e.newRightExts x).card := by
          refine Finset.sum_le_sum fun x hx => ?_
          rw [Finset.mem_union] at hx
          rcases hx with hx2 | hx1
          · exact Finset.card_pos.mpr (e.newRightExts_nonempty_of_mem_N2 hx2)
          · exact Finset.card_pos.mpr (e.newRightExts_nonempty_of_mem_Q1 hx1)
      _ ≤ ∑ x ∈ e.N2 ∪ e.Q, (e.newRightExts x).card := Finset.sum_le_sum_of_subset hsub
  exact hle.trans e.lem_size_L

/-- **Refined Lemma 6 (`lem:dt2`)** retaining the deleted-node out-degree sum for Section 3. -/
theorem lem_dt2_refined [DecidableEq α] (e : SingleEdit α) :
    (∑ x ∈ e.N2 ∪ e.Q, outDeg e.edited x) +
      (∑ u ∈ maximalRepeatSet e.orig \ e.Q, outDeg e.orig u) ≤
      cdawgSize e.orig + (maximalSet e.orig).card + e.N2.card := by
  rw [e.sum_outDeg_N2_union_Q_eq_uc_add_wc]
  have huc := e.lem_uc_refined
  have hwc := e.lem_size_L
  omega

/-- **Lemma 6 (`lem:dt2`)**:
`∑_{x ∈ N₂ ∪ Q} D_{T'}(x) ≤ e(T) + |M(T)| + |N₂|`. -/
theorem lem_dt2 [DecidableEq α] (e : SingleEdit α) :
    ∑ x ∈ e.N2 ∪ e.Q, outDeg e.edited x ≤
      cdawgSize e.orig + (maximalSet e.orig).card + e.N2.card := by
  have := e.lem_dt2_refined
  omega

end SingleEdit

/-! ## Public Counterexample for Discrepancy #1 (Literal `S_{x_L} = T'[i..k']`) -/

/-- **Discrepancy #1 witness (`main.tex` lines 536–540)**: for insertion of `c = 2` at `p = 1`
into `T = abab$` (`[0, 1, 0, 1, 9]`), yielding `T' = acbab$` (`[0, 2, 1, 0, 1, 9]`), the string
`x = [1]` (`"b"`) lies in `N₁ ∪ N₃A`, its unique crossing occurrence `[2, 3)` touches the edited
position from the right, and the literal formula `S_{x_L} = T'[p..k') = [2, 1]` (`"cb"`) does not
occur in `T` at all (so `lexp_T(S_{x_L})` is not well-defined in `M(T)`). Using the strictly-right
suffix `e.rightPart 3 = T'[qp..3) = [1]` (`"b"`) repairs the definition. -/
theorem literal_S_xL_counterexample :
    ∃ (e : SingleEdit ℕ) (x : List ℕ) (j : ℕ),
      e.orig = [0, 1, 0, 1, 9] ∧
      e.edited = [0, 2, 1, 0, 1, 9] ∧
      x ∈ e.N1 ∪ e.N3A ∧
      e.crossingBegPos x = {j} ∧
      ¬ ((e.edited.drop e.p).take (j + x.length - e.p) <:+: e.orig) ∧
      e.rightPart (j + x.length) <:+: e.orig := by
  let e : SingleEdit ℕ :=
    ⟨[0], [1, 0, 1, 9], .ins 2, 9, by decide, by decide, by decide, by decide, by decide⟩
  refine ⟨e, [1], 2, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · -- `[1] ∈ e.N1 ∪ e.N3A` (specifically `[1] ∈ e.N1`)
    apply Finset.mem_union_left
    rw [SingleEdit.mem_N1, SingleEdit.mem_N,
      mem_maximalRepeatSet, mem_maximalSet]
    have hinf_ed : [1] <:+: e.edited := ⟨[0, 2], [0, 1, 9], rfl⟩
    have hinf_orig : [1] <:+: e.orig := ⟨[0], [0, 1, 9], rfl⟩
    have hlm_ed : LeftMax e.edited [1] := by
      refine ⟨hinf_ed, Or.inl (two_le_card_leftExts_iff.mpr ⟨2, 0, by decide, ?_, ?_⟩)⟩
      · exact ⟨[0], [0, 1, 9], rfl⟩
      · exact ⟨[0, 2, 1], [9], rfl⟩
    have hrm_ed : RightMax e.edited [1] := by
      refine ⟨hinf_ed, Or.inl (two_le_card_rightExts_iff.mpr ⟨0, 9, by decide, ?_, ?_⟩)⟩
      · exact ⟨[0, 2], [1, 9], rfl⟩
      · exact ⟨[0, 2, 1, 0], [], rfl⟩
    have hrm_orig : RightMax e.orig [1] := by
      refine ⟨hinf_orig, Or.inl (two_le_card_rightExts_iff.mpr ⟨0, 9, by decide, ?_, ?_⟩)⟩
      · exact ⟨[0], [1, 9], rfl⟩
      · exact ⟨[0, 1, 0], [], rfl⟩
    have hnlm_orig : ¬ LeftMax e.orig [1] := by
      rintro ⟨_, h2 | hpre⟩
      · rcases two_le_card_leftExts_iff.mp h2 with ⟨a, b, hab, ha, hb⟩
        have hall : ∀ c : ℕ, (c :: [1]) <:+: [0, 1, 0, 1, 9] → c = 0 := by
          intro c hc
          rcases infix_iff_exists_occursAt.mp hc with ⟨k, hk⟩
          have hkle : k ≤ 3 := by have := hk.1; simp at this; omega
          interval_cases k <;> simp [occursAt_iff] at hk <;> omega
        exact hab ((hall a ha).trans (hall b hb).symm)
      · rw [e.orig_ins rfl] at hpre
        simp [e] at hpre
    exact ⟨⟨⟨⟨hlm_ed, hrm_ed⟩, by decide⟩, fun hM => hnlm_orig hM.1⟩, hrm_orig⟩
  · -- `e.crossingBegPos [1] = {2}`
    decide
  · -- Literal `S_{x_L} = [2, 1]` does not occur in `e.orig = [0, 1, 0, 1, 9]`.
    decide
  · -- Repaired `e.rightPart 3 = [1]` occurs in `e.orig`.
    exact ⟨[0], [0, 1, 9], rfl⟩

end

end Papers.arxiv_2503_02415
