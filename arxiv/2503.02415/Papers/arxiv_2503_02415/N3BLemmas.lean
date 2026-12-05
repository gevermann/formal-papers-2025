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

public import Papers.arxiv_2503_02415.N3BSetup
import Mathlib.Data.Nat.GCD.Basic

/-!
# Section 2.3 Core Lemmas and Claim I (`|N_pos| ≤ |M ∪ S₀| + 1`)

This module establishes the shift-class decomposition `N_pos = A_long ⊔ A_short`, strong
monotonicity on `A_short`, Lemmas 2–5 (including Corollaries 5a and 5b), and the injection
`φ : (A_short \ {x_t}) ↪ (S₀ \ M)` yielding `|N_pos| ≤ |M ∪ S₀| + 1`.
-/

namespace Papers.arxiv_2503_02415

public section

variable {α : Type*}

namespace SingleEdit

/-! ## Shift-Class Structure (`A_long` and `A_short`) -/

/-- Longest element in each `aVal`-shift class of `N_pos`. -/
@[expose] def Along [DecidableEq α] (e : SingleEdit α) : Finset (List α) :=
  e.Npos.filter fun y => ∀ u ∈ e.Npos, e.aVal u = e.aVal y → u.length ≤ y.length

/-- Shorter partners in `N_pos \ A_long`. -/
@[expose] def Ashort [DecidableEq α] (e : SingleEdit α) : Finset (List α) :=
  e.Npos \ e.Along

theorem Ashort_eq_sdiff [DecidableEq α] (e : SingleEdit α) :
    e.Ashort = e.Npos \ e.Along := rfl

theorem k0_eq_of_aVal_eq [DecidableEq α] {e : SingleEdit α} {u v : List α}
    (hu : u ∈ e.Npos) (hv : v ∈ e.Npos) (ha : e.aVal u = e.aVal v) :
    e.k0 u = e.k0 v ∧ e.kR u = e.kR v := by
  have hs : e.shift u = e.shift v := by
    have h1 := shift_eq_aVal_add hu; have h2 := shift_eq_aVal_add hv; omega
  have hku := k0_add_shift (mem_Npos_props hu).1
  have hkv := k0_add_shift (mem_Npos_props hv).1
  have hno : ∀ {x y : List α}, x ∈ e.Npos → y ∈ e.Npos → e.shift x = e.shift y →
      e.k0 x < e.k0 y → False := by
    intro x y hx hy hsy hlt
    have h1 := (j0_gt_sub_shift_of_kR_lt hx hy (by
      have := k0_add_shift (mem_Npos_props hx).1
      have := k0_add_shift (mem_Npos_props hy).1; omega)).1
    have h2 := (mem_Npos_props hx).2.2
    have := k0_eq e x; omega
  have hk0 : e.k0 u = e.k0 v := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hno hu hv hs hlt
    · exact hno hv hu hs.symm hgt
  exact ⟨hk0, by omega⟩

theorem shiftClass_pair_props [DecidableEq α] {e : SingleEdit α} {x y : List α}
    (hx : x ∈ e.Npos) (hy : y ∈ e.Npos) (ha : e.aVal x = e.aVal y) (hlen : x.length < y.length) :
    e.j0 y < e.j0 x ∧ e.k0 y = e.k0 x ∧ e.kR y = e.kR x ∧ x <:+: e.orig ∧
      ¬ (e.edited[e.j0 x - 1]'(by
          have := (occursAt_j0 (mem_Npos_props hx).1).1
          have := length_pos_of_mem_N3B (mem_Npos_props hx).1; omega) :: x) <:+: e.orig ∧
      ¬ y <:+: e.orig ∧
      (e.j0 y = 0 ∨
        e.edited[e.j0 y - 1]'(by
          have := (occursAt_j0 (mem_Npos_props hy).1).1
          have := length_pos_of_mem_N3B (mem_Npos_props hy).1; omega) ≠
        e.edited[e.jR y - 1]'(by
          have := (occursAt_jR (mem_Npos_props hy).1).1
          have := length_pos_of_mem_N3B (mem_Npos_props hy).1; omega)) := by
  have hxP := mem_Npos_props hx
  have hyP := mem_Npos_props hy
  rcases k0_eq_of_aVal_eq hx hy ha with ⟨hk0, hkR⟩
  have hsh : e.shift x = e.shift y := by
    have := shift_eq_aVal_add hx; have := shift_eq_aVal_add hy; omega
  have hj_lt : e.j0 y < e.j0 x := by have := k0_eq e x; have := k0_eq e y; omega
  have hj0x_pos : 0 < e.j0 x := by omega
  have hxlen := length_pos_of_mem_N3B hxP.1
  have hylen := length_pos_of_mem_N3B hyP.1
  have hlen0x : e.j0 x - 1 < e.edited.length := by have := (occursAt_j0 hxP.1).1; omega
  have hlenRx : e.jR x - 1 < e.edited.length := by have := (occursAt_jR hxP.1).1; omega
  have hsame_x : e.edited[e.j0 x - 1]'hlen0x = e.edited[e.jR x - 1]'hlenRx := by
    have hjlt_x := j0_lt_jR hxP.1
    have hshift_x := shift_eq e x
    have h1 := edited_getElem_add_shift hyP.1 (i := e.j0 x - 1) (by omega)
      (by have := k0_eq e x; omega) hlen0x (by omega)
    have heq : e.j0 x - 1 + e.shift y = e.jR x - 1 := by omega
    simpa [heq] using h1
  have hnc_x := exists_noncrossing_left_of_same_crossing_left hxP.1 hj0x_pos hsame_x
  have hx_orig : x <:+: e.orig := by
    rcases hnc_x with hpre | ⟨b, _, hb⟩
    · exact hpre.isInfix
    · exact (List.suffix_cons b x).isInfix.trans hb
  have hnot_cLx : ¬ (e.edited[e.j0 x - 1]'hlen0x :: x) <:+: e.orig := by
    intro hmem
    rcases hnc_x with hpre | ⟨b, hbc, hb⟩
    · exact (mem_N3B_props hxP.1).2.1 ⟨hx_orig, Or.inr hpre⟩
    · exact (mem_N3B_props hxP.1).2.1
        ⟨hx_orig, Or.inl (two_le_card_leftExts_iff.mpr ⟨b, _, hbc, hb, hmem⟩)⟩
  have hocc_cLx : OccursAt e.edited (e.edited[e.j0 x - 1]'hlen0x :: x) (e.j0 x - 1) := by
    have ho : OccursAt e.edited x (e.j0 x - 1 + 1) := by
      simpa [Nat.sub_add_cancel hj0x_pos] using occursAt_j0 hxP.1
    exact occursAt_cons_iff.mpr ⟨ho, hlen0x, rfl⟩
  have hcLx_suf_y : (e.edited[e.j0 x - 1]'hlen0x :: x) <:+ y :=
    suffix_of_occursAt_same_end hocc_cLx (occursAt_j0 hyP.1) (by omega)
      (by have := k0_eq e x; have := k0_eq e y; simp; omega)
  have hy_not_orig : ¬ y <:+: e.orig := fun hyo => hnot_cLx (hcLx_suf_y.isInfix.trans hyo)
  have hy_left : e.j0 y = 0 ∨
      e.edited[e.j0 y - 1]'(by have := (occursAt_j0 hyP.1).1; omega) ≠
        e.edited[e.jR y - 1]'(by have := (occursAt_jR hyP.1).1; omega) := by
    by_cases h0 : e.j0 y = 0
    · exact Or.inl h0
    · right
      intro hsame_y
      rcases exists_noncrossing_left_of_same_crossing_left hyP.1 (by omega) hsame_y with
        hpre | ⟨b, _, hb⟩
      · exact hy_not_orig hpre.isInfix
      · exact hy_not_orig ((List.suffix_cons b y).isInfix.trans hb)
  exact ⟨hj_lt, hk0.symm, hkR.symm, hx_orig, hnot_cLx, hy_not_orig, hy_left⟩

theorem eq_of_aVal_eq_of_length_eq [DecidableEq α] {e : SingleEdit α} {u v : List α}
    (hu : u ∈ e.Npos) (hv : v ∈ e.Npos) (ha : e.aVal u = e.aVal v) (hlen : u.length = v.length) :
    u = v := by
  have hk0 := (k0_eq_of_aVal_eq hu hv ha).1
  have hj : e.j0 u = e.j0 v := by have := k0_eq e u; have := k0_eq e v; omega
  have h1 := (occursAt_j0 (mem_Npos_props hu).1).2
  have h2 := (occursAt_j0 (mem_Npos_props hv).1).2
  rw [hj, hlen] at h1
  exact h1.symm.trans h2

theorem Along_aVal_injOn [DecidableEq α] (e : SingleEdit α) : Set.InjOn e.aVal e.Along := by
  intro u hu v hv ha
  rw [Finset.mem_coe, Along, Finset.mem_filter] at hu hv
  exact eq_of_aVal_eq_of_length_eq hu.1 hv.1 ha
    (le_antisymm (hv.2 u hu.1 ha) (hu.2 v hv.1 ha.symm))

theorem exists_Along_of_mem_Mset [DecidableEq α] {e : SingleEdit α} {m : ℕ} (hm : m ∈ e.Mset) :
    ∃ y ∈ e.Along, e.aVal y = m := by
  rw [mem_Mset] at hm
  rcases hm with ⟨u0, hu0, rfl⟩
  set C := e.Npos.filter fun u => e.aVal u = e.aVal u0
  have hC : C.Nonempty := ⟨u0, Finset.mem_filter.mpr ⟨hu0, rfl⟩⟩
  obtain ⟨y, hyC, hymax⟩ := Finset.exists_max_image C List.length hC
  rw [Finset.mem_filter] at hyC
  refine ⟨y, Finset.mem_filter.mpr ⟨hyC.1, fun u hu ha => ?_⟩, hyC.2⟩
  exact hymax u (Finset.mem_filter.mpr ⟨hu, ha.trans hyC.2⟩)

theorem card_Along_eq_card_Mset [DecidableEq α] (e : SingleEdit α) :
    e.Along.card = e.Mset.card := by
  have himg : e.Along.image e.aVal = e.Mset := by
    ext m
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hy).1
    · exact exists_Along_of_mem_Mset
  rw [← himg, Finset.card_image_of_injOn (Along_aVal_injOn e)]

theorem Ashort_partner [DecidableEq α] {e : SingleEdit α} {x : List α} (hx : x ∈ e.Ashort) :
    ∃ y ∈ e.Along, e.aVal x = e.aVal y ∧ x.length < y.length := by
  rw [Ashort, Finset.mem_sdiff] at hx
  obtain ⟨y, hy, ha⟩ := exists_Along_of_mem_Mset (Finset.mem_image_of_mem e.aVal hx.1)
  have hle := (Finset.mem_filter.mp hy).2 x hx.1 ha.symm
  have hne : x.length ≠ y.length := fun hlen =>
    hx.2 (eq_of_aVal_eq_of_length_eq hx.1 (Finset.mem_filter.mp hy).1 ha.symm hlen ▸ hy)
  exact ⟨y, hy, ha.symm, by omega⟩

theorem Ashort_aVal_injOn [DecidableEq α] (e : SingleEdit α) : Set.InjOn e.aVal e.Ashort := by
  intro x₁ hx₁ x₂ hx₂ ha
  rw [Finset.mem_coe] at hx₁ hx₂
  have hx₁N : x₁ ∈ e.Npos := (Finset.mem_sdiff.mp hx₁).1
  have hx₂N : x₂ ∈ e.Npos := (Finset.mem_sdiff.mp hx₂).1
  obtain ⟨y, hy, ha1, hlen1⟩ := Ashort_partner hx₁
  have hyN : y ∈ e.Npos := (Finset.mem_filter.mp hy).1
  have hlen2 : x₂.length < y.length := by
    have hle := (Finset.mem_filter.mp hy).2 x₂ hx₂N (ha.symm.trans ha1)
    have hne : x₂.length ≠ y.length := fun h =>
      (Finset.mem_sdiff.mp hx₂).2 (eq_of_aVal_eq_of_length_eq hx₂N hyN (ha.symm.trans ha1) h ▸ hy)
    omega
  by_contra hne
  have hstep : ∀ {u v : List α}, u ∈ e.Npos → v ∈ e.Npos → e.aVal u = e.aVal v →
      e.aVal u = e.aVal y → u.length < v.length → v.length < y.length → False := by
    intro u v hu hv huv huy huv_lt hvy_lt
    have huP := shiftClass_pair_props hu hyN huy (huv_lt.trans hvy_lt)
    have hvP := shiftClass_pair_props hv hyN (huv.symm.trans huy) hvy_lt
    have hk0 : e.k0 u = e.k0 v := (k0_eq_of_aVal_eq hu hv huv).1
    have hj_lt : e.j0 v < e.j0 u := by have := k0_eq e u; have := k0_eq e v; omega
    have hulen := length_pos_of_mem_N3B (mem_Npos_props hu).1
    have hlen0 : e.j0 u - 1 < e.edited.length := by
      have := (occursAt_j0 (mem_Npos_props hu).1).1; omega
    have ho_u : OccursAt e.edited u (e.j0 u - 1 + 1) := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ e.j0 u)] using occursAt_j0 (mem_Npos_props hu).1
    have hocc_cLu : OccursAt e.edited (e.edited[e.j0 u - 1]'hlen0 :: u) (e.j0 u - 1) :=
      occursAt_cons_iff.mpr ⟨ho_u, hlen0, rfl⟩
    have hsuf := suffix_of_occursAt_same_end hocc_cLu (occursAt_j0 (mem_Npos_props hv).1)
      (by omega) (by have := k0_eq e u; have := k0_eq e v; simp; omega)
    exact huP.2.2.2.2.1 (hsuf.isInfix.trans hvP.2.2.2.1)
  have hlen_ne : x₁.length ≠ x₂.length := fun h => hne (eq_of_aVal_eq_of_length_eq hx₁N hx₂N ha h)
  rcases lt_or_gt_of_ne hlen_ne with hlt | hgt
  · exact hstep hx₁N hx₂N ha ha1 hlt hlen2
  · exact hstep hx₂N hx₁N ha.symm (ha.symm.trans ha1) hgt hlen1

private theorem kill_equal_kR_of_Ashort_pair [DecidableEq α] {e : SingleEdit α}
    {u v yu : List α} (hu : u ∈ e.Npos) (hv : v ∈ e.Npos) (hyu : yu ∈ e.Npos)
    (hau : e.aVal u = e.aVal yu) (hlu : u.length < yu.length) (hv_orig : v <:+: e.orig)
    (hkRuv : e.kR u = e.kR v) (huv_lt : u.length < v.length) : False := by
  have hPu := shiftClass_pair_props hu hyu hau hlu
  have huP := mem_Npos_props hu
  have hulen := length_pos_of_mem_N3B huP.1
  have hjR_lt : e.jR v < e.jR u := by have := kR_eq e u; have := kR_eq e v; omega
  have hsh_uy : e.shift u = e.shift yu := by
    have := shift_eq_aVal_add hu; have := shift_eq_aVal_add hyu; omega
  have hlen0 : e.j0 u - 1 < e.edited.length := by have := (occursAt_j0 huP.1).1; omega
  have hlenR : e.jR u - 1 < e.edited.length := by have := (occursAt_jR huP.1).1; omega
  have hsame_u : e.edited[e.j0 u - 1]'hlen0 = e.edited[e.jR u - 1]'hlenR := by
    have h1 := edited_getElem_add_shift (mem_Npos_props hyu).1 (i := e.j0 u - 1)
      (by omega) (by have := k0_eq e u; omega) hlen0
      (by have := j0_lt_jR huP.1; have := shift_eq e u; omega)
    have heq' : e.j0 u - 1 + e.shift yu = e.jR u - 1 := by
      have := j0_lt_jR huP.1; have := shift_eq e u; omega
    simpa [heq'] using h1
  have ho_R : OccursAt e.edited u (e.jR u - 1 + 1) := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ e.jR u)] using occursAt_jR huP.1
  have hocc_cR : OccursAt e.edited (e.edited[e.jR u - 1]'hlenR :: u) (e.jR u - 1) :=
    occursAt_cons_iff.mpr ⟨ho_R, hlenR, rfl⟩
  have hsuf := suffix_of_occursAt_same_end hocc_cR (occursAt_jR (mem_Npos_props hv).1)
    (by omega) (by have := kR_eq e u; have := kR_eq e v; simp; omega)
  exact hPu.2.2.2.2.1 (hsame_u ▸ hsuf.isInfix.trans hv_orig)

/-- Strong monotonicity on `A_short`. -/
theorem Ashort_mono [DecidableEq α] {e : SingleEdit α} {x₂ x₁ : List α}
    (hx₂ : x₂ ∈ e.Ashort) (hx₁ : x₁ ∈ e.Ashort) (hj : e.j0 x₂ < e.j0 x₁) :
    e.k0 x₂ < e.k0 x₁ ∧ e.kR x₁ < e.kR x₂ ∧ e.shift x₁ < e.shift x₂ ∧
      e.s0Val x₂ < e.s0Val x₁ := by
  have hx₂N := (Finset.mem_sdiff.mp hx₂).1
  have hx₁N := (Finset.mem_sdiff.mp hx₁).1
  obtain ⟨y₂, hy₂, ha₂, hlen₂⟩ := Ashort_partner hx₂
  obtain ⟨y₁, hy₁, ha₁, hlen₁⟩ := Ashort_partner hx₁
  have hP₂ := shiftClass_pair_props hx₂N (Finset.mem_filter.mp hy₂).1 ha₂ hlen₂
  have hP₁ := shiftClass_pair_props hx₁N (Finset.mem_filter.mp hy₁).1 ha₁ hlen₁
  have hk0 : e.k0 x₂ < e.k0 x₁ := by
    by_contra hge; push Not at hge
    have hlen1 := length_pos_of_mem_N3B (mem_Npos_props hx₁N).1
    have hlen0 : e.j0 x₁ - 1 < e.edited.length := by
      have := (occursAt_j0 (mem_Npos_props hx₁N).1).1; omega
    have ho1 : OccursAt e.edited x₁ (e.j0 x₁ - 1 + 1) := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ e.j0 x₁)] using occursAt_j0 (mem_Npos_props hx₁N).1
    have hocc_cL : OccursAt e.edited (e.edited[e.j0 x₁ - 1]'hlen0 :: x₁) (e.j0 x₁ - 1) :=
      occursAt_cons_iff.mpr ⟨ho1, hlen0, rfl⟩
    have hsub := infix_of_occursAt_sub hocc_cL (occursAt_j0 (mem_Npos_props hx₂N).1)
      (by omega) (by have := k0_eq e x₁; have := k0_eq e x₂; simp; omega)
    exact hP₁.2.2.2.2.1 (hsub.trans hP₂.2.2.2.1)
  have hkR : e.kR x₁ < e.kR x₂ := by
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · have hne_len : x₁.length ≠ x₂.length := by
        intro hl
        have hjR_eq : e.jR x₁ = e.jR x₂ := by have := kR_eq e x₁; have := kR_eq e x₂; omega
        have h1 := (occursAt_jR (mem_Npos_props hx₁N).1).2
        have h2 := (occursAt_jR (mem_Npos_props hx₂N).1).2
        rw [hjR_eq, hl] at h1
        have : x₁ = x₂ := h1.symm.trans h2
        subst this; exact Nat.lt_irrefl _ hj
      rcases lt_or_gt_of_ne hne_len with hlt' | hgt'
      · exact kill_equal_kR_of_Ashort_pair hx₁N hx₂N (Finset.mem_filter.mp hy₁).1 ha₁ hlen₁
          hP₂.2.2.2.1 heq.symm hlt'
      · exact kill_equal_kR_of_Ashort_pair hx₂N hx₁N (Finset.mem_filter.mp hy₂).1 ha₂ hlen₂
          hP₁.2.2.2.1 heq hgt'
    · have := (j0_gt_sub_shift_of_kR_lt hx₂N hx₁N hlt).2.1; omega
  have hsh : e.shift x₁ < e.shift x₂ := by
    have := k0_add_shift (mem_Npos_props hx₁N).1
    have := k0_add_shift (mem_Npos_props hx₂N).1; omega
  have hs0 : e.s0Val x₂ < e.s0Val x₁ := by
    have := k0_sub_p_eq hx₁N; have := k0_sub_p_eq hx₂N; omega
  exact ⟨hk0, hkR, hsh, hs0⟩

theorem j0_injOn_Ashort [DecidableEq α] (e : SingleEdit α) : Set.InjOn e.j0 e.Ashort := by
  intro x₁ hx₁ x₂ hx₂ hj
  rw [Finset.mem_coe] at hx₁ hx₂
  by_contra hne
  have hx₁N := (Finset.mem_sdiff.mp hx₁).1
  have hx₂N := (Finset.mem_sdiff.mp hx₂).1
  have hlen_ne : x₁.length ≠ x₂.length := by
    intro hl
    have h1 := (occursAt_j0 (mem_Npos_props hx₁N).1).2
    have h2 := (occursAt_j0 (mem_Npos_props hx₂N).1).2
    rw [hj, hl] at h1; exact hne (h1.symm.trans h2)
  have hkill : ∀ {u v : List α}, u ∈ e.Ashort → v ∈ e.Ashort → e.j0 u = e.j0 v →
      u.length < v.length → False := by
    intro u v hu hv hj_eq hlt
    have huN := (Finset.mem_sdiff.mp hu).1
    have hvN := (Finset.mem_sdiff.mp hv).1
    obtain ⟨yv, hyv, hav, hlv⟩ := Ashort_partner hv
    obtain ⟨yu, hyu, hau, hlu⟩ := Ashort_partner hu
    have hPv := shiftClass_pair_props hvN (Finset.mem_filter.mp hyv).1 hav hlv
    have hkR_eq : e.kR u = e.kR v := by
      by_contra hneR
      rcases lt_or_gt_of_ne hneR with h1 | h2
      · have := (j0_gt_sub_shift_of_kR_lt huN hvN h1).2.1; omega
      · have := (j0_gt_sub_shift_of_kR_lt hvN huN h2).2.1; omega
    exact kill_equal_kR_of_Ashort_pair huN hvN (Finset.mem_filter.mp hyu).1 hau hlu
      hPv.2.2.2.1 hkR_eq hlt
  rcases lt_or_gt_of_ne hlen_ne with hlt | hgt
  · exact hkill hx₁ hx₂ hj hlt
  · exact hkill hx₂ hx₁ hj.symm hgt

/-! ## Lemmas 2–5 and Corollaries 5a, 5b -/

theorem kR_le_kR_xt_of_aVal_eq_s0Val [DecidableEq α] {e : SingleEdit α}
    {x xt w : List α} (hx : x ∈ e.Ashort) (hxt : xt ∈ e.Ashort) (hj : e.j0 x < e.j0 xt)
    (hw : w ∈ e.Npos) (ha : e.aVal w = e.s0Val x) : e.kR w ≤ e.kR xt := by
  by_contra hgt; push Not at hgt
  have hxN := (Finset.mem_sdiff.mp hx).1
  have hxtN := (Finset.mem_sdiff.mp hxt).1
  have h3 := (j0_gt_sub_shift_of_kR_lt hxtN hw hgt).2.2
  have hmono := Ashort_mono hx hxt hj
  have hsh := shift_eq_aVal_add hw
  have hk0x := k0_sub_p_eq hxN
  have hqp1 := e.qp_le_p_add_one
  have hkRxt := k0_add_shift (mem_Npos_props hxtN).1
  have hst := shift_pos (mem_Npos_props hxtN).1
  omega

theorem kR_le_of_aVal_eq_s0Val [DecidableEq α] {e : SingleEdit α} {u w : List α}
    (hu : u ∈ e.Npos) (hw : w ∈ e.Npos) (ha : e.aVal w = e.s0Val u) : e.kR w ≤ e.kR u := by
  by_contra hgt; push Not at hgt
  have h3 := (j0_gt_sub_shift_of_kR_lt hu hw hgt).2.2
  have hsh := shift_eq_aVal_add hw
  have hk0u := k0_sub_p_eq hu
  have hqp1 := e.qp_le_p_add_one
  have hkRu := k0_add_shift (mem_Npos_props hu).1
  have hsu := shift_pos (mem_Npos_props hu).1
  omega

/-- Helper: any `w ∈ N_pos` with `k_R(w) < k₀(x_t)` for some `x_t ∈ A_short` yields `False`. -/
theorem kill_of_kR_lt_k0_Ashort [DecidableEq α] {e : SingleEdit α} {w xt : List α}
    (hw : w ∈ e.Npos) (hxt : xt ∈ e.Ashort) (hk : e.kR w < e.k0 xt) : False := by
  have hxtN := (Finset.mem_sdiff.mp hxt).1
  obtain ⟨yt, hyt, hat, hlt_t⟩ := Ashort_partner hxt
  have hPt := shiftClass_pair_props hxtN (Finset.mem_filter.mp hyt).1 hat hlt_t
  have hkt := k0_add_shift (mem_Npos_props hxtN).1
  have hst := shift_pos (mem_Npos_props hxtN).1
  have hL := j0_gt_sub_shift_of_kR_lt hw hxtN (by omega)
  have hkw := k0_add_shift (mem_Npos_props hw).1
  have hsw := shift_pos (mem_Npos_props hw).1
  have hocc1 : OccursAt e.edited
      (w ++ [e.edited[e.k0 w]'(k0_lt_edited_len (mem_Npos_props hw).1)]) (e.j0 w) :=
    occursAt_append_singleton_iff.mpr
      ⟨occursAt_j0 (mem_Npos_props hw).1, k0_lt_edited_len (mem_Npos_props hw).1, rfl⟩
  have hocc2 : OccursAt e.edited
      (w ++ [e.edited[e.kR w]'(kR_lt_edited_len (mem_Npos_props hw).1)]) (e.jR w) :=
    occursAt_append_singleton_iff.mpr
      ⟨occursAt_jR (mem_Npos_props hw).1, kR_lt_edited_len (mem_Npos_props hw).1, rfl⟩
  have he1 : (w ++ [e.edited[e.k0 w]'(k0_lt_edited_len (mem_Npos_props hw).1)]) <:+: e.orig :=
    (infix_of_occursAt_sub hocc1 (occursAt_j0 (mem_Npos_props hxtN).1) (le_of_lt hL.2.1)
      (by have := k0_eq e w; have := k0_eq e xt; simp; omega)).trans hPt.2.2.2.1
  have he2 : (w ++ [e.edited[e.kR w]'(kR_lt_edited_len (mem_Npos_props hw).1)]) <:+: e.orig :=
    (infix_of_occursAt_sub hocc2 (occursAt_j0 (mem_Npos_props hxtN).1)
      (by have := j0_lt_jR (mem_Npos_props hw).1; omega)
      (by have := kR_eq e w; have := k0_eq e xt; simp; omega)).trans hPt.2.2.2.1
  exact (mem_N3B_props (mem_Npos_props hw).1).2.2.1
    ⟨(List.prefix_append w _).isInfix.trans he1,
      Or.inl (two_le_card_rightExts_iff.mpr ⟨_, _, c0_ne_cR (mem_Npos_props hw).1, he1, he2⟩)⟩

/-- **Lemma 2 (`no_two_Alongs_same_k0_below_k0xt`)**. -/
theorem lem2_no_two_Alongs_same_k0 [DecidableEq α] {e : SingleEdit α}
    {w₁ w₂ xt : List α} (hw₁ : w₁ ∈ e.Npos) (hw₂ : w₂ ∈ e.Npos) (hxt : xt ∈ e.Ashort)
    (hk0 : e.k0 w₁ = e.k0 w₂) (hs : e.shift w₁ < e.shift w₂)
    (hbound : e.qp + e.shift w₂ ≤ e.k0 xt) : False := by
  have hk1 := k0_add_shift (mem_Npos_props hw₁).1
  have hk2 := k0_add_shift (mem_Npos_props hw₂).1
  have hL1 := j0_gt_sub_shift_of_kR_lt hw₁ hw₂ (by omega)
  exact kill_of_kR_lt_k0_Ashort hw₁ hxt (by omega)

/-- **Lemma 3 (`no_k0_eq_Ashort_of_kR_lt_kRxt`)**. -/
theorem lem3_no_k0_eq_Ashort_of_kR_lt [DecidableEq α] {e : SingleEdit α}
    {x xt w : List α} (hx : x ∈ e.Ashort) (hxt : xt ∈ e.Ashort) (hj : e.j0 x < e.j0 xt)
    (hw : w ∈ e.Npos) (hk0 : e.k0 w = e.k0 x) (hkR : e.kR w < e.kR xt) : False := by
  have hxN := (Finset.mem_sdiff.mp hx).1
  have hxtN := (Finset.mem_sdiff.mp hxt).1
  obtain ⟨yt, hyt, hat, hlt⟩ := Ashort_partner hxt
  have hPt := shiftClass_pair_props hxtN (Finset.mem_filter.mp hyt).1 hat hlt
  have hmono := Ashort_mono hx hxt hj
  have hL_xt := j0_gt_sub_shift_of_kR_lt hw hxtN hkR
  have hL_x := j0_gt_sub_shift_of_kR_lt hw hxN (hkR.trans hmono.2.1)
  have hocc1 : OccursAt e.edited
      (w ++ [e.edited[e.k0 w]'(k0_lt_edited_len (mem_Npos_props hw).1)]) (e.j0 w) :=
    occursAt_append_singleton_iff.mpr
      ⟨occursAt_j0 (mem_Npos_props hw).1, k0_lt_edited_len (mem_Npos_props hw).1, rfl⟩
  have he1 : (w ++ [e.edited[e.k0 w]'(k0_lt_edited_len (mem_Npos_props hw).1)]) <:+: e.orig :=
    (infix_of_occursAt_sub hocc1 (occursAt_j0 (mem_Npos_props hxtN).1) (le_of_lt hL_xt.2.1)
      (by have := k0_eq e w; have := k0_eq e xt; simp; omega)).trans hPt.2.2.2.1
  have hw_sh : OccursAt e.edited w (e.j0 w + e.shift x) :=
    occursAt_shift_of_mem_N3B (mem_Npos_props hxN).1 (occursAt_j0 (mem_Npos_props hw).1)
      (le_of_lt hL_x.2.1) (by have := k0_eq e w; omega)
  have hge_qp : e.qp ≤ e.j0 w + e.shift x := by
    have := (mem_Npos_props hw).2.1; have := hL_x.1; omega
  have he2 : (w ++ [e.edited[e.kR x]'(kR_lt_edited_len (mem_Npos_props hxN).1)]) <:+: e.orig := by
    have hkx := k0_add_shift (mem_Npos_props hxN).1
    have hocc : OccursAt e.edited
        (w ++ [e.edited[e.kR x]'(kR_lt_edited_len (mem_Npos_props hxN).1)]) (e.j0 w + e.shift x) :=
      occursAt_append_singleton_iff.mpr ⟨hw_sh, by
        have heq : e.j0 w + e.shift x + w.length = e.kR x := by have := k0_eq e w; omega
        exact ⟨by have := kR_lt_edited_len (mem_Npos_props hxN).1; omega, by congr 1⟩⟩
    exact infix_iff_exists_occursAt.mpr ⟨_, occursAt_orig_of_right hocc hge_qp⟩
  have hne : e.edited[e.k0 w]'(k0_lt_edited_len (mem_Npos_props hw).1) ≠
      e.edited[e.kR x]'(kR_lt_edited_len (mem_Npos_props hxN).1) := by
    have h1 : e.edited[e.k0 w]'(k0_lt_edited_len (mem_Npos_props hw).1) =
        e.edited[e.k0 x]'(k0_lt_edited_len (mem_Npos_props hxN).1) := by congr 1
    rw [h1]; exact c0_ne_cR (mem_Npos_props hxN).1
  exact (mem_N3B_props (mem_Npos_props hw).1).2.2.1
    ⟨(List.prefix_append w _).isInfix.trans he1,
      Or.inl (two_le_card_rightExts_iff.mpr ⟨_, _, hne, he1, he2⟩)⟩

/-- **Lemma 4 (`no_k0_eq_Ashort_of_kR_eq_kRxt`)**. -/
theorem lem4_no_k0_eq_Ashort_of_kR_eq [DecidableEq α] {e : SingleEdit α}
    {x xt w : List α} (hx : x ∈ e.Ashort) (hxt : xt ∈ e.Ashort) (hj : e.j0 x < e.j0 xt)
    (hw : w ∈ e.Npos) (hk0 : e.k0 w = e.k0 x) (hkR : e.kR w = e.kR xt) : False := by
  have hxN := (Finset.mem_sdiff.mp hx).1
  have hxtN := (Finset.mem_sdiff.mp hxt).1
  obtain ⟨yt, hyt, hat, hlt⟩ := Ashort_partner hxt
  have hytN := (Finset.mem_filter.mp hyt).1
  have hPt := shiftClass_pair_props hxtN hytN hat hlt
  have hmono := Ashort_mono hx hxt hj
  have hkw := k0_add_shift (mem_Npos_props hw).1
  have hkt := k0_add_shift (mem_Npos_props hxtN).1
  have hkyt := k0_add_shift (mem_Npos_props hytN).1
  have hsw := shift_pos (mem_Npos_props hw).1
  have hst := shift_pos (mem_Npos_props hxtN).1
  have hs_yt : e.shift yt = e.shift xt := by
    have := shift_eq_aVal_add hxtN; have := shift_eq_aVal_add hytN; omega
  have hst_lt_sw : e.shift xt < e.shift w := by omega
  have hsw_le_xt : e.shift w ≤ xt.length := by
    have := (mem_Npos_props hw).2.1; have := (crossing_jR (mem_Npos_props hxtN).1).1
    have := kR_eq e xt; omega
  set g := Nat.gcd (e.shift w) (e.shift xt)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hsw
  have hdvd_diff : g ∣ e.shift w - e.shift xt :=
    Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hg_le_diff : g ≤ e.shift w - e.shift xt := Nat.le_of_dvd (by omega) hdvd_diff
  have hkRxt_lt := kR_lt_edited_len (mem_Npos_props hxtN).1
  have hjyt_le_jw : e.j0 yt ≤ e.j0 w := by
    by_contra hgt; push Not at hgt
    have hjyt_pos : 0 < e.j0 yt := by omega
    set S := (e.edited.drop (e.j0 yt)).take (e.kR xt - e.j0 yt)
    have hS_len : S.length = e.kR xt - e.j0 yt := by rw [List.length_take, List.length_drop]; omega
    have hper_yt : HasPeriod S (e.shift xt) := by
      rw [← hs_yt]
      exact hasPeriod_slice_of_mem_N3B (mem_Npos_props hytN).1 le_rfl (le_of_eq hPt.2.2.1.symm)
    have hfw : HasPeriod S g := fine_wilf (e.shift w + e.shift xt) le_rfl hsw hst
      (hasPeriod_slice_of_mem_N3B (mem_Npos_props hw).1 (le_of_lt hgt) (le_of_eq hkR.symm))
      hper_yt (by rw [hS_len]; have := k0_eq e yt; omega)
    have hj0xt_le := (crossing_j0 (mem_Npos_props hxtN).1).1
    have hk0w_ge := (mem_Npos_props hw).2.1
    have hlen_yt0 : e.j0 yt - 1 < e.edited.length := by
      have := (occursAt_j0 (mem_Npos_props hytN).1).1
      have := length_pos_of_mem_N3B (mem_Npos_props hytN).1; omega
    have h1 : e.edited[e.j0 yt - 1]'hlen_yt0 =
        e.edited[e.j0 yt - 1 + e.shift w]'(by omega) :=
      edited_getElem_add_shift (mem_Npos_props hw).1 (i := e.j0 yt - 1) (by omega) (by omega)
        hlen_yt0 (by omega)
    rcases hdvd_diff with ⟨k, hk⟩
    have hkg : k * g = e.shift w - e.shift xt := by rw [Nat.mul_comm, ← hk]
    have hmul := hasPeriod_mul hfw k (e.shift xt - 1) (by rw [hS_len]; omega)
    simp only [S, List.getElem_take, List.getElem_drop] at hmul
    have hlen_ytR : e.jR yt - 1 < e.edited.length := by
      have := (occursAt_jR (mem_Npos_props hytN).1).1
      have := length_pos_of_mem_N3B (mem_Npos_props hytN).1; omega
    have hA : e.edited[e.j0 yt + (e.shift xt - 1)]'(by omega) =
        e.edited[e.jR yt - 1]'hlen_ytR := by
      congr 1; have := j0_lt_jR (mem_Npos_props hytN).1; have := shift_eq e yt; omega
    have hB : e.edited[e.j0 yt + (e.shift xt - 1 + k * g)]'(by omega) =
        e.edited[e.j0 yt - 1 + e.shift w]'(by omega) := by congr 1; omega
    rcases hPt.2.2.2.2.2.2 with h0 | hne
    · omega
    · exact hne (h1.trans (hB.symm.trans (hmul.symm.trans hA)))
  have hjw_gt : e.j0 xt < e.j0 w + g := by
    by_contra hle; push Not at hle
    set S := (e.edited.drop (e.j0 w)).take (e.kR xt - e.j0 w)
    have hS_len : S.length = e.kR xt - e.j0 w := by rw [List.length_take, List.length_drop]; omega
    have hw_ge_sw : e.shift w ≤ w.length := (mem_Npos_props hw).2.2
    have hper_yt : HasPeriod S (e.shift xt) := by
      rw [← hs_yt]
      exact hasPeriod_slice_of_mem_N3B (mem_Npos_props hytN).1 hjyt_le_jw
        (le_of_eq hPt.2.2.1.symm)
    have hfw : HasPeriod S g := fine_wilf (e.shift w + e.shift xt) le_rfl hsw hst
      (hasPeriod_slice_of_mem_N3B (mem_Npos_props hw).1 le_rfl (le_of_eq hkR.symm))
      hper_yt (by rw [hS_len]; have := k0_eq e w; omega)
    have hocc_t : OccursAt e.edited xt (e.j0 xt - g) := by
      refine ⟨by have := k0_eq e xt; omega, ?_⟩
      apply List.ext_getElem (by simp; have := k0_eq e xt; omega)
      intro i hi1 hi2
      rw [List.getElem_take, List.getElem_drop]
      have hper := hfw (e.j0 xt - g - e.j0 w + i) (by rw [hS_len]; have := k0_eq e xt; omega)
      simp only [S, List.getElem_take, List.getElem_drop] at hper
      have h1 : e.edited[e.j0 xt - g + i]'(by have := k0_eq e xt; omega) =
          e.edited[e.j0 w + (e.j0 xt - g - e.j0 w + i)]'(by have := k0_eq e xt; omega) := by
        congr 1; omega
      have h2 : e.edited[e.j0 w + (e.j0 xt - g - e.j0 w + i + g)]'(by have := k0_eq e xt; omega) =
          e.edited[e.j0 xt + i]'(by have := k0_eq e xt; omega) := by
        congr 1; omega
      exact h1.trans (hper.trans (h2.trans
        (occursAt_getElem (occursAt_j0 (mem_Npos_props hxtN).1) i hi2)))
    have hmem_cr : e.j0 xt - g ∈ e.crossingBegPos xt := by
      refine Finset.mem_filter.mpr ⟨mem_begPos.mpr hocc_t, ?_, ?_⟩
      · have := (crossing_j0 (mem_Npos_props hxtN).1).1; omega
      · have := (Finset.mem_filter.mp hxN).2; have := k0_eq e xt; omega
    have := j0_le_of_mem_crossing hmem_cr; omega
  have hL_x := j0_gt_sub_shift_of_kR_lt hw hxN (hkR.symm ▸ hmono.2.1)
  have hwlen := length_pos_of_mem_N3B (mem_Npos_props hw).1
  have hj0w_pos : 0 < e.j0 w := by omega
  have hjRw_pos : 0 < e.jR w := by have := j0_lt_jR (mem_Npos_props hw).1; omega
  have hlen0w : e.j0 w - 1 < e.edited.length := by
    have := (occursAt_j0 (mem_Npos_props hw).1).1; omega
  have hlenRw : e.jR w - 1 < e.edited.length := by
    have := (occursAt_jR (mem_Npos_props hw).1).1; omega
  have h_cRw_in : (e.edited[e.jR w - 1]'hlenRw :: w) <:+: e.orig := by
    have hoR : OccursAt e.edited w (e.jR w - 1 + 1) := by
      simpa [Nat.sub_add_cancel hjRw_pos] using occursAt_jR (mem_Npos_props hw).1
    have hocc_ed : OccursAt e.edited (e.edited[e.jR w - 1]'hlenRw :: w) (e.jR w - 1) :=
      occursAt_cons_iff.mpr ⟨hoR, hlenRw, rfl⟩
    have hjR_ge : e.jR xt ≤ e.jR w - 1 := by
      have := j0_lt_jR (mem_Npos_props hw).1; have := j0_lt_jR (mem_Npos_props hxtN).1
      have := shift_eq e w; have := shift_eq e xt; omega
    have hsh := occursAt_sub_shift_of_mem_N3B (mem_Npos_props hxtN).1 hocc_ed hjR_ge
      (by have := kR_eq e w; simp; omega)
    exact (infix_of_occursAt_sub hsh (occursAt_j0 (mem_Npos_props hxtN).1)
      (by have := j0_lt_jR (mem_Npos_props hw).1; have := shift_eq e w; omega)
      (by
        have := kR_eq e w; have := k0_eq e xt
        have := j0_lt_jR (mem_Npos_props hxtN).1; have := shift_eq e xt
        simp; omega)).trans hPt.2.2.2.1
  have h_c0w_in : (e.edited[e.j0 w - 1]'hlen0w :: w) <:+: e.orig := by
    have ho0 : OccursAt e.edited w (e.j0 w - 1 + 1) := by
      simpa [Nat.sub_add_cancel hj0w_pos] using occursAt_j0 (mem_Npos_props hw).1
    have hocc_ed : OccursAt e.edited (e.edited[e.j0 w - 1]'hlen0w :: w) (e.j0 w - 1) :=
      occursAt_cons_iff.mpr ⟨ho0, hlen0w, rfl⟩
    have hsh := occursAt_shift_of_mem_N3B (mem_Npos_props hxN).1 hocc_ed (by omega)
      (by have := k0_eq e w; simp; omega)
    have hge_qp : e.qp ≤ e.j0 w - 1 + e.shift x := by
      have := (mem_Npos_props hw).2.1; have := hL_x.1; omega
    exact infix_iff_exists_occursAt.mpr ⟨_, occursAt_orig_of_right hsh hge_qp⟩
  have hw_orig : w <:+: e.orig := (List.suffix_cons _ w).isInfix.trans h_c0w_in
  by_cases hsame : e.edited[e.j0 w - 1]'hlen0w = e.edited[e.jR w - 1]'hlenRw
  · rcases exists_noncrossing_left_of_same_crossing_left (mem_Npos_props hw).1 hj0w_pos hsame with
      hpre | ⟨b, hbc, hb⟩
    · exact (mem_N3B_props (mem_Npos_props hw).1).2.1 ⟨hw_orig, Or.inr hpre⟩
    · exact (mem_N3B_props (mem_Npos_props hw).1).2.1
        ⟨hw_orig, Or.inl (two_le_card_leftExts_iff.mpr ⟨b, _, hbc, hb, h_c0w_in⟩)⟩
  · exact (mem_N3B_props (mem_Npos_props hw).1).2.1
      ⟨hw_orig, Or.inl (two_le_card_leftExts_iff.mpr ⟨_, _, hsame, h_c0w_in, h_cRw_in⟩)⟩

/-- **Lemma 5 (`no_coprime_shifts_of_zero_not_mem_M`)**. -/
theorem lem5_no_coprime_shifts [DecidableEq α] {e : SingleEdit α}
    (hqp : e.qp = e.p + 1) (h0M : 0 ∉ e.Mset) {u v : List α}
    (hu : u ∈ e.Npos) (hv : v ∈ e.Npos) (hcop : Nat.Coprime (e.shift u) (e.shift v))
    (hov : e.shift u + e.shift v - 1 ≤ min (e.kR u) (e.kR v) - max (e.j0 u) (e.j0 v)) : False := by
  have huP := mem_Npos_props hu
  have hvP := mem_Npos_props hv
  have hsu := shift_pos huP.1
  have hsv := shift_pos hvP.1
  have hku := k0_add_shift huP.1
  have hkRu := kR_lt_edited_len huP.1
  set L := max (e.j0 u) (e.j0 v)
  set R := min (e.kR u) (e.kR v)
  have hR_lt : R < e.edited.length := lt_of_le_of_lt (min_le_left _ _) hkRu
  set W := (e.edited.drop L).take (R - L)
  have hW_len : W.length = R - L := by rw [List.length_take, List.length_drop]; omega
  have hfw : HasPeriod W 1 := by
    have h := fine_wilf (e.shift u + e.shift v) le_rfl hsu hsv
      (hasPeriod_slice_of_mem_N3B huP.1 (le_max_left _ _) (min_le_left _ _))
      (hasPeriod_slice_of_mem_N3B hvP.1 (le_max_right _ _) (min_le_right _ _))
      (by rw [hW_len, hcop.gcd_eq_one]; exact hov)
    rwa [hcop.gcd_eq_one] at h
  have hW_const : ∀ a b, L ≤ a → (ha2 : a < R) → L ≤ b → (hb2 : b < R) →
      e.edited[a]'(by omega) = e.edited[b]'(by omega) := by
    have h0 : ∀ t (ht : t < R - L), e.edited[L + t]'(by omega) = e.edited[L]'(by omega) := by
      intro t ht
      have hm := hasPeriod_mul hfw t 0 (by rw [hW_len]; omega)
      simp only [W, List.getElem_take, List.getElem_drop, zero_add, mul_one, add_zero] at hm
      exact hm.symm
    intro a b ha1 ha2 hb1 hb2
    have hA := h0 (a - L) (by omega)
    have hB := h0 (b - L) (by omega)
    have heqA : e.edited[L + (a - L)]'(by omega) = e.edited[a]'(by omega) := by congr 1; omega
    have heqB : e.edited[L + (b - L)]'(by omega) = e.edited[b]'(by omega) := by congr 1; omega
    exact heqA.symm.trans (hA.trans (hB.symm.trans heqB))
  have hper_u := hasPeriod_slice_of_mem_N3B huP.1 le_rfl le_rfl
  have hconst_u : ∀ i, e.j0 u ≤ i → (hhi : i < e.kR u) →
      e.edited[i]'(by omega) = e.edited[L]'(by omega) := by
    have hmod_step : ∀ a b, e.j0 u ≤ a → (hab : a ≤ b) → (hb : b < e.kR u) →
        a % e.shift u = b % e.shift u → e.edited[a]'(by omega) = e.edited[b]'(by omega) := by
      intro a b ha hab hb hmod
      have hdvd : e.shift u ∣ b - a := by
        have h1 := Nat.div_add_mod a (e.shift u)
        have h2 := Nat.div_add_mod b (e.shift u)
        refine ⟨b / e.shift u - a / e.shift u, ?_⟩
        rw [Nat.mul_sub_left_distrib]; omega
      rcases hdvd with ⟨k, hk⟩
      have hks : k * e.shift u = b - a := by rw [Nat.mul_comm, ← hk]
      have hm := hasPeriod_mul hper_u k (a - e.j0 u)
        (by rw [List.length_take, List.length_drop]; omega)
      simp only [List.getElem_take, List.getElem_drop] at hm
      have hA : e.edited[e.j0 u + (a - e.j0 u)]'(by omega) = e.edited[a]'(by omega) := by
        congr 1; omega
      have hB : e.edited[e.j0 u + (a - e.j0 u + k * e.shift u)]'(by omega) =
          e.edited[b]'(by omega) := by congr 1; omega
      exact hA.symm.trans (hm.trans hB)
    intro i hlo hhi
    set r := (i + e.shift u - L % e.shift u) % e.shift u
    have hr_lt : r < e.shift u := Nat.mod_lt _ hsu
    set j := L + r
    have hj_mod : j % e.shift u = i % e.shift u := by
      have h2 : L % e.shift u < e.shift u := Nat.mod_lt _ hsu
      have h3 : (L % e.shift u + (i + e.shift u - L % e.shift u)) % e.shift u = i % e.shift u := by
        have heq : L % e.shift u + (i + e.shift u - L % e.shift u) = i + e.shift u := by omega
        rw [heq, Nat.add_mod_right]
      calc
        (L + r) % e.shift u = (L % e.shift u + r % e.shift u) % e.shift u := Nat.add_mod _ _ _
        _ = ((L % e.shift u) % e.shift u + (i + e.shift u - L % e.shift u) % e.shift u) %
            e.shift u := by rw [Nat.mod_mod, Nat.mod_mod]
        _ = (L % e.shift u + (i + e.shift u - L % e.shift u)) % e.shift u :=
            (Nat.add_mod _ _ _).symm
        _ = i % e.shift u := h3
    have hj_lo : e.j0 u ≤ j := by have : e.j0 u ≤ L := le_max_left _ _; omega
    have hj_hi : j < e.kR u := by have : R ≤ e.kR u := min_le_left _ _; omega
    have hA : e.edited[i]'(by omega) = e.edited[j]'(by omega) := by
      rcases le_total i j with hle | hge
      · exact hmod_step i j hlo hle hj_hi hj_mod.symm
      · exact (hmod_step j i hj_lo hge hhi hj_mod).symm
    exact hA.trans (hW_const j L (Nat.le_add_right _ _) (by omega) le_rfl (by omega))
  have hp_in : e.j0 u ≤ e.p ∧ e.p < e.kR u := by
    have := (crossing_jR huP.1).1; have := j0_lt_jR huP.1
    have := (Finset.mem_filter.mp hu).2; omega
  set c := e.edited[e.p]'(by omega)
  have hc_eq : e.edited[L]'(by omega) = c := (hconst_u e.p hp_in.1 hp_in.2).symm
  have hu_rep : u = List.replicate u.length c := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    rw [List.getElem_replicate, ← occursAt_getElem (occursAt_j0 huP.1) i hi1]
    exact (hconst_u (e.j0 u + i) (Nat.le_add_right _ _) (by have := k0_eq e u; omega)).trans hc_eq
  have hno_rep : ¬ List.replicate (u.length + 1) c <:+: e.orig :=
    replicate_succ_not_infix_orig_of_not_rightMax (length_pos_of_mem_N3B huP.1)
      (mem_N3B_props huP.1).2.2.1 hu_rep
  -- Maximal `c`-run `[l_run, r_run)` around `[j₀(u), k_R(u))` in `e.edited`.
  have hex_r : ∃ r, e.kR u ≤ r ∧ ∃ hr : r < e.edited.length, e.edited[r]'hr ≠ c := by
    refine ⟨e.kR u, le_rfl, hkRu, ?_⟩
    have hc0 : e.edited[e.k0 u]'(k0_lt_edited_len huP.1) = c :=
      (hconst_u (e.k0 u) (by have := k0_eq e u; omega) (by omega)).trans hc_eq
    rw [← hc0]; exact (c0_ne_cR huP.1).symm
  classical
  let r_run := Nat.find hex_r
  have hr_spec := Nat.find_spec hex_r
  have hr_ge : e.kR u ≤ r_run := hr_spec.1
  rcases hr_spec.2 with ⟨hr_lt, hr_ne⟩
  have hex_l : ∃ l, l ≤ e.j0 u ∧ ∀ i, l ≤ i → (hi2 : i < r_run) → e.edited[i]'(by omega) = c := by
    refine ⟨e.j0 u, le_rfl, fun i hi1 hi2 => ?_⟩
    by_cases hlt : i < e.kR u
    · exact (hconst_u i hi1 hlt).trans hc_eq
    · by_contra hne; exact Nat.find_min hex_r (m := i) hi2 ⟨by omega, by omega, hne⟩
  let l_run := Nat.find hex_l
  have hl_spec := Nat.find_spec hex_l
  have hl_bound : l_run = 0 ∨ (0 < l_run ∧ e.edited[l_run - 1]'(by omega) ≠ c) := by
    by_cases h0 : l_run = 0
    · exact Or.inl h0
    · refine Or.inr ⟨by omega, fun heq => ?_⟩
      exact Nat.find_min hex_l (m := l_run - 1) (by omega) ⟨by omega, fun i hi1 hi2 => by
        by_cases h1 : i = l_run - 1
        · subst h1; exact heq
        · exact hl_spec.2 i (by omega) hi2⟩
  set len0 := r_run - l_run - 1
  have hsu_ge2 : 2 ≤ e.shift u := by
    by_contra hlt
    have hs1 : e.shift u = 1 := by omega
    have ha0 : e.aVal u = 0 := by rw [aVal_eq, hs1, hqp]; omega
    exact h0M (ha0 ▸ Finset.mem_image_of_mem e.aVal hu)
  have hu_lt_len0 : u.length + 1 ≤ len0 := by have := k0_eq e u; omega
  set w₀ := List.replicate len0 c
  have hocc_l : OccursAt e.edited w₀ l_run := by
    refine ⟨by simp [w₀, len0]; omega, ?_⟩
    apply List.ext_getElem (by simp [w₀, len0]; omega)
    intro i hi1 hi2
    rw [List.getElem_take, List.getElem_drop, List.getElem_replicate]
    exact hl_spec.2 (l_run + i) (Nat.le_add_right _ _) (by simp [w₀, len0] at hi2; omega)
  have hocc_l1 : OccursAt e.edited w₀ (l_run + 1) := by
    refine ⟨by simp [w₀, len0]; omega, ?_⟩
    apply List.ext_getElem (by simp [w₀, len0]; omega)
    intro i hi1 hi2
    rw [List.getElem_take, List.getElem_drop, List.getElem_replicate]
    exact hl_spec.2 (l_run + 1 + i) (by omega) (by simp [w₀, len0] at hi2; omega)
  have hw0_not_orig : ¬ w₀ <:+: e.orig := fun h => by
    have hpre : List.replicate (u.length + 1) c <+: w₀ :=
      ⟨List.replicate (len0 - (u.length + 1)) c, by
        rw [← List.replicate_add, Nat.add_sub_cancel' hu_lt_len0]⟩
    exact hno_rep (hpre.isInfix.trans h)
  have hlm_w0 : LeftMax e.edited w₀ := by
    refine ⟨infix_iff_exists_occursAt.mpr ⟨l_run, hocc_l⟩, ?_⟩
    rcases hl_bound with h0 | ⟨hl_pos, hne⟩
    · right
      rcases occursAt_iff_exists.mp (h0 ▸ hocc_l) with ⟨a, b, hT, ha⟩
      have ha0 : a = [] := List.eq_nil_of_length_eq_zero ha
      subst ha0; exact ⟨b, by simpa using hT.symm⟩
    · left
      refine two_le_card_leftExts_iff.mpr ⟨e.edited[l_run - 1]'(by omega), c, hne, ?_, ?_⟩
      · have ho : OccursAt e.edited w₀ (l_run - 1 + 1) := by
          rwa [Nat.sub_add_cancel hl_pos]
        exact infix_iff_exists_occursAt.mpr ⟨l_run - 1, occursAt_cons_iff.mpr ⟨ho, by omega, rfl⟩⟩
      · exact infix_iff_exists_occursAt.mpr ⟨l_run, occursAt_cons_iff.mpr
          ⟨hocc_l1, by omega, hl_spec.2 l_run le_rfl (by omega)⟩⟩
  have hrm_w0 : RightMax e.edited w₀ := by
    refine ⟨infix_iff_exists_occursAt.mpr ⟨l_run, hocc_l⟩, Or.inl (two_le_card_rightExts_iff.mpr
      ⟨c, e.edited[r_run]'hr_lt, hr_ne.symm, ?_, ?_⟩)⟩
    · exact infix_iff_exists_occursAt.mpr ⟨l_run, occursAt_append_singleton_iff.mpr
        ⟨hocc_l, by
          simp only [w₀, List.length_replicate]
          exact ⟨by omega, hl_spec.2 (l_run + len0) (by omega) (by omega)⟩⟩⟩
    · exact infix_iff_exists_occursAt.mpr ⟨l_run + 1, occursAt_append_singleton_iff.mpr
        ⟨hocc_l1, by simp only [w₀, List.length_replicate]; exact ⟨by omega, by congr 1; omega⟩⟩⟩
  have hw0_ne : w₀ ≠ e.edited := by
    intro h; have := congrArg List.length h; simp [w₀, len0] at this; omega
  have hw0_N3B : w₀ ∈ e.N3B := by
    rw [mem_N3B, mem_N3, Finset.mem_union, mem_N1, mem_N2, mem_N,
      mem_maximalRepeatSet, mem_maximalSet]
    refine ⟨⟨⟨⟨⟨hlm_w0, hrm_w0⟩, hw0_ne⟩, fun hM => hw0_not_orig hM.1.1⟩, ?_⟩, ?_⟩
    · rintro (⟨_, hrm⟩ | ⟨_, hlm⟩)
      · exact hw0_not_orig hrm.1
      · exact hw0_not_orig hlm.1
    · intro a ha
      rw [mem_crossingRightExts]
      refine ⟨ha, ?_⟩
      rcases infix_iff_exists_occursAt.mp (mem_rightExts.mp ha) with ⟨j, hj⟩
      have hcr : e.IsCrossing j (j + w₀.length) := by
        by_contra hnc
        rw [isCrossing_iff] at hnc; push Not at hnc
        have hocc_w := (occursAt_append_singleton_iff.mp hj).1
        by_cases h1 : j ≤ e.qp
        · exact hw0_not_orig (infix_iff_exists_occursAt.mpr
            ⟨j, occursAt_orig_of_left hocc_w (le_of_lt (hnc h1))⟩)
        · exact hw0_not_orig (infix_iff_exists_occursAt.mpr
            ⟨_, occursAt_orig_of_right hocc_w (by omega)⟩)
      exact ⟨j, Finset.mem_filter.mpr
        ⟨mem_begPos.mpr (occursAt_append_singleton_iff.mp hj).1, hcr⟩, hj⟩
  have hcr_w0 : ∀ j ∈ e.crossingBegPos w₀, j = l_run ∨ j = l_run + 1 := by
    intro j hj
    have hocc := mem_begPos.mp (Finset.mem_filter.mp hj).1
    have hcr := (Finset.mem_filter.mp hj).2
    have hcr1 : j ≤ e.qp := hcr.1
    have hcr2 : e.p ≤ j + w₀.length := hcr.2
    have hjl : l_run ≤ j := by
      by_contra hlt
      have hch := occursAt_getElem hocc (l_run - 1 - j) (by simp [w₀, len0] at hcr2 ⊢; omega)
      rw [List.getElem_replicate] at hch
      have hget : e.edited[j + (l_run - 1 - j)]'(by
          have := hocc.1; simp [w₀, len0] at this hcr2 ⊢; omega) =
          e.edited[l_run - 1]'(by omega) := by congr 1; omega
      rcases hl_bound with h0 | ⟨_, hne⟩
      · omega
      · exact hne (hget.symm.trans hch)
    have hjr : j ≤ l_run + 1 := by
      by_contra hgt
      have hch := occursAt_getElem hocc (r_run - j)
        (by have := (crossing_j0 huP.1).1; simp [w₀, len0]; omega)
      rw [List.getElem_replicate] at hch
      have hget : e.edited[j + (r_run - j)]'(by
          have := hocc.1; simp [w₀, len0] at this ⊢; omega) =
          e.edited[r_run]'hr_lt := by congr 1; have := huP.2.1; omega
      exact hr_ne (hget.symm.trans hch)
    omega
  have hl_mem : l_run ∈ e.crossingBegPos w₀ :=
    Finset.mem_filter.mpr ⟨mem_begPos.mpr hocc_l, by omega, by simp [w₀, len0]; omega⟩
  have hl1_mem : l_run + 1 ∈ e.crossingBegPos w₀ :=
    Finset.mem_filter.mpr ⟨mem_begPos.mpr hocc_l1, by omega, by simp [w₀, len0]; omega⟩
  have hj0_eq : e.j0 w₀ = l_run := by
    have h1 := j0_le_of_mem_crossing hl_mem
    rcases hcr_w0 (e.j0 w₀) (j0_mem_crossing hw0_N3B) with h | h <;> omega
  have hjR_eq : e.jR w₀ = l_run + 1 := by
    have h1 := le_jR_of_mem_crossing hl1_mem
    rcases hcr_w0 (e.jR w₀) (jR_mem_crossing hw0_N3B) with h | h <;> omega
  have hw0_pos : w₀ ∈ e.Npos := by
    rw [mem_Npos]
    refine ⟨hw0_N3B, ?_⟩
    have := k0_eq e w₀; have := (Finset.mem_filter.mp hu).2; simp [w₀, len0] at *; omega
  have ha0 : e.aVal w₀ = 0 := by rw [aVal_eq, shift_eq, hj0_eq, hjR_eq, hqp]; omega
  exact h0M (ha0 ▸ Finset.mem_image_of_mem e.aVal hw0_pos)

theorem cor5a_no_consec_M [DecidableEq α] {e : SingleEdit α} (hqp : e.qp = e.p + 1)
    (h0M : 0 ∉ e.Mset) {m : ℕ} (hm : m ∈ e.Mset) : m + 1 ∉ e.Mset := by
  intro hm1
  obtain ⟨u, huA, hau⟩ := exists_Along_of_mem_Mset hm
  obtain ⟨v, hvA, hav⟩ := exists_Along_of_mem_Mset hm1
  have hu := (Finset.mem_filter.mp huA).1
  have hv := (Finset.mem_filter.mp hvA).1
  have hsu : e.shift u = m + 1 := by have := shift_eq_aVal_add hu; omega
  have hsv : e.shift v = m + 2 := by have := shift_eq_aVal_add hv; omega
  have hcop : Nat.Coprime (e.shift u) (e.shift v) := by
    rw [hsu, hsv]; exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hj0u : e.j0 u + e.shift u ≤ e.qp := by
    have := (crossing_jR (mem_Npos_props hu).1).1; have := j0_lt_jR (mem_Npos_props hu).1
    have := shift_eq e u; omega
  have hj0v : e.j0 v + e.shift v ≤ e.qp := by
    have := (crossing_jR (mem_Npos_props hv).1).1; have := j0_lt_jR (mem_Npos_props hv).1
    have := shift_eq e v; omega
  have hkRu : e.qp + e.shift u ≤ e.kR u := by
    have := k0_add_shift (mem_Npos_props hu).1; have := (mem_Npos_props hu).2.1; omega
  have hkRv : e.qp + e.shift v ≤ e.kR v := by
    have := k0_add_shift (mem_Npos_props hv).1; have := (mem_Npos_props hv).2.1; omega
  exact lem5_no_coprime_shifts hqp h0M hu hv hcop (by omega)

theorem cor5b_no_mul_M [DecidableEq α] {e : SingleEdit α} (hqp : e.qp = e.p + 1)
    (h0M : 0 ∉ e.Mset) {w₁ : List α} (hw₁ : w₁ ∈ e.Npos) {k : ℕ} (hk : 1 ≤ k)
    (hbound : k * e.shift w₁ ≤ e.s0Val w₁ + e.shift w₁ - 1) :
    k * e.shift w₁ ∉ e.Mset := by
  intro hm
  obtain ⟨u, huA, hau⟩ := exists_Along_of_mem_Mset hm
  have hu := (Finset.mem_filter.mp huA).1
  set d := e.shift w₁
  have hd : 1 ≤ d := shift_pos (mem_Npos_props hw₁).1
  have hsu : e.shift u = k * d + 1 := by have := shift_eq_aVal_add hu; omega
  have hcop : Nat.Coprime d (e.shift u) := by
    rw [hsu, Nat.coprime_iff_gcd_eq_one]
    exact Nat.dvd_one.mp
      ((Nat.dvd_add_right (dvd_mul_of_dvd_right (Nat.gcd_dvd_left d (k * d + 1)) k)).mp
        (Nat.gcd_dvd_right d (k * d + 1)))
  have hj0u : e.j0 u + e.shift u ≤ e.qp := by
    have := (crossing_jR (mem_Npos_props hu).1).1; have := j0_lt_jR (mem_Npos_props hu).1
    have := shift_eq e u; omega
  have hj0w : e.j0 w₁ + d ≤ e.qp := by
    have := (crossing_jR (mem_Npos_props hw₁).1).1; have := j0_lt_jR (mem_Npos_props hw₁).1
    have := shift_eq e w₁; omega
  have hkRu : e.qp + e.shift u ≤ e.kR u := by
    have := k0_add_shift (mem_Npos_props hu).1; have := (mem_Npos_props hu).2.1; omega
  have hkRw : e.kR w₁ = e.qp + e.s0Val w₁ + d := by
    have := k0_add_shift (mem_Npos_props hw₁).1; have := k0_sub_p_eq hw₁; omega
  have hkd_ge : d ≤ k * d := Nat.le_mul_of_pos_left d (by omega)
  exact lem5_no_coprime_shifts hqp h0M hw₁ hu hcop (by omega)

/-! ## Claim I: `|N_pos| ≤ |M ∪ S₀| + 1` -/

/-- Canonical `A_long` representative for `m ∈ M`. -/
noncomputable def longRep [DecidableEq α] (e : SingleEdit α) (m : ℕ) : List α :=
  if h : m ∈ e.Mset then (exists_Along_of_mem_Mset h).choose else []

theorem longRep_spec [DecidableEq α] {e : SingleEdit α} {m : ℕ} (hm : m ∈ e.Mset) :
    e.longRep m ∈ e.Along ∧ e.aVal (e.longRep m) = m := by
  simp only [longRep, hm, ↓reduceDIte]
  exact (exists_Along_of_mem_Mset hm).choose_spec

/-- The injection `φ : (A_short \ {x_t}) → (S₀ \ M)`. -/
@[expose] noncomputable def phi [DecidableEq α] (e : SingleEdit α) (x : List α) : ℕ :=
  if e.s0Val x ∈ e.Mset then e.s0Val (e.longRep (e.s0Val x)) else e.s0Val x

theorem phi_eq_of_mem_Mset [DecidableEq α] {e : SingleEdit α} {x : List α}
    (hm : e.s0Val x ∈ e.Mset) :
    e.phi x = e.s0Val (e.longRep (e.s0Val x)) := by
  simp only [phi, hm, ↓reduceIte]

theorem phi_eq_of_not_mem_Mset [DecidableEq α] {e : SingleEdit α} {x : List α}
    (hnm : e.s0Val x ∉ e.Mset) :
    e.phi x = e.s0Val x := by
  simp only [phi, hnm, ↓reduceIte]

theorem phi_maps_and_injOn [DecidableEq α] {e : SingleEdit α} {xt : List α}
    (hxt : xt ∈ e.Ashort) (hmax : ∀ x ∈ e.Ashort, e.j0 x ≤ e.j0 xt) :
    (∀ x ∈ e.Ashort.erase xt, e.phi x ∈ e.S0set \ e.Mset) ∧
      Set.InjOn e.phi (e.Ashort.erase xt) := by
  have hj_lt : ∀ x ∈ e.Ashort.erase xt, e.j0 x < e.j0 xt := by
    intro x hx
    rcases Finset.mem_erase.mp hx with ⟨hne, hxA⟩
    have hle := hmax x hxA
    have hne_j : e.j0 x ≠ e.j0 xt := fun heq => hne (j0_injOn_Ashort e hxA hxt heq)
    omega
  have hno_s0_Ashort : ∀ {x w : List α}, x ∈ e.Ashort.erase xt → w ∈ e.Npos →
      e.kR w ≤ e.kR xt → e.s0Val w = e.s0Val x → False := by
    intro x w hx hw hkRw hs0
    have hxA := (Finset.mem_erase.mp hx).2
    have hxN := (Finset.mem_sdiff.mp hxA).1
    have hk0 : e.k0 w = e.k0 x := by have := k0_sub_p_eq hw; have := k0_sub_p_eq hxN; omega
    rcases lt_or_eq_of_le hkRw with hlt | heq
    · exact lem3_no_k0_eq_Ashort_of_kR_lt hxA hxt (hj_lt x hx) hw hk0 hlt
    · exact lem4_no_k0_eq_Ashort_of_kR_eq hxA hxt (hj_lt x hx) hw hk0 heq
  have hmaps : ∀ x ∈ e.Ashort.erase xt, e.phi x ∈ e.S0set \ e.Mset := by
    intro x hx
    have hxA := (Finset.mem_erase.mp hx).2
    have hxN := (Finset.mem_sdiff.mp hxA).1
    rw [phi]
    by_cases hm : e.s0Val x ∈ e.Mset
    · simp only [hm, ↓reduceIte]
      rcases longRep_spec hm with ⟨hwA, haw⟩
      have hwN := (Finset.mem_filter.mp hwA).1
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_image_of_mem e.s0Val hwN, fun hm' => ?_⟩
      rcases exists_Along_of_mem_Mset hm' with ⟨w', hw'A, haw'⟩
      have hw'N := (Finset.mem_filter.mp hw'A).1
      have hkRw := kR_le_kR_xt_of_aVal_eq_s0Val hxA hxt (hj_lt x hx) hwN haw
      have hkRw' := kR_le_of_aVal_eq_s0Val hwN hw'N haw'
      rcases lt_or_eq_of_le hkRw' with hlt | heq
      · have hL1 := j0_gt_sub_shift_of_kR_lt hw'N hwN hlt
        have hmono := Ashort_mono hxA hxt (hj_lt x hx)
        have hsh_w := shift_eq_aVal_add hwN
        have hk0x := k0_sub_p_eq hxN
        have hqp1 := e.qp_le_p_add_one
        exact kill_of_kR_lt_k0_Ashort hw'N hxt (by omega)
      · have hkw := k0_add_shift (mem_Npos_props hwN).1
        have hkw' := k0_add_shift (mem_Npos_props hw'N).1
        have hsh_w := shift_eq_aVal_add hwN
        have hsh_w' := shift_eq_aVal_add hw'N
        have hk0w := k0_sub_p_eq hwN
        have hk0w' := k0_sub_p_eq hw'N
        exact hno_s0_Ashort hx hw'N (heq.trans_le hkRw) (by omega)
    · simp only [hm, ↓reduceIte]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem e.s0Val hxN, hm⟩
  have hinj : Set.InjOn e.phi (e.Ashort.erase xt) := by
    intro x₁ hx₁ x₂ hx₂ hphi
    rw [Finset.mem_coe] at hx₁ hx₂
    have hx₁A := (Finset.mem_erase.mp hx₁).2
    have hx₂A := (Finset.mem_erase.mp hx₂).2
    have hx₁N := (Finset.mem_sdiff.mp hx₁A).1
    have hx₂N := (Finset.mem_sdiff.mp hx₂A).1
    by_contra hne
    have hne_s0 : e.s0Val x₁ ≠ e.s0Val x₂ := by
      have hne_j : e.j0 x₁ ≠ e.j0 x₂ := fun h => hne (j0_injOn_Ashort e hx₁A hx₂A h)
      rcases lt_or_gt_of_ne hne_j with h | h
      · exact ne_of_lt (Ashort_mono hx₁A hx₂A h).2.2.2
      · exact ne_of_gt (Ashort_mono hx₂A hx₁A h).2.2.2
    rw [phi, phi] at hphi
    by_cases h1 : e.s0Val x₁ ∈ e.Mset <;> by_cases h2 : e.s0Val x₂ ∈ e.Mset
    · simp only [h1, h2, ↓reduceIte] at hphi
      rcases longRep_spec h1 with ⟨hw₁A, haw₁⟩
      rcases longRep_spec h2 with ⟨hw₂A, haw₂⟩
      have hw₁ := (Finset.mem_filter.mp hw₁A).1
      have hw₂ := (Finset.mem_filter.mp hw₂A).1
      have hk0_eq : e.k0 (e.longRep (e.s0Val x₁)) = e.k0 (e.longRep (e.s0Val x₂)) := by
        have := k0_sub_p_eq hw₁; have := k0_sub_p_eq hw₂; omega
      have hsh1 := shift_eq_aVal_add hw₁
      have hsh2 := shift_eq_aVal_add hw₂
      have hqp1 := e.qp_le_p_add_one
      rcases lt_or_gt_of_ne hne_s0 with hlt | hgt
      · have hmono := Ashort_mono hx₂A hxt (hj_lt x₂ hx₂)
        have hk0x2 := k0_sub_p_eq hx₂N
        exact lem2_no_two_Alongs_same_k0 hw₁ hw₂ hxt hk0_eq (by omega) (by omega)
      · have hmono := Ashort_mono hx₁A hxt (hj_lt x₁ hx₁)
        have hk0x1 := k0_sub_p_eq hx₁N
        exact lem2_no_two_Alongs_same_k0 hw₂ hw₁ hxt hk0_eq.symm (by omega) (by omega)
    · simp only [h1, h2, ↓reduceIte] at hphi
      rcases longRep_spec h1 with ⟨hw₁A, haw₁⟩
      have hw₁ := (Finset.mem_filter.mp hw₁A).1
      exact hno_s0_Ashort hx₂ hw₁
        (kR_le_kR_xt_of_aVal_eq_s0Val hx₁A hxt (hj_lt x₁ hx₁) hw₁ haw₁) hphi
    · simp only [h1, h2, ↓reduceIte] at hphi
      rcases longRep_spec h2 with ⟨hw₂A, haw₂⟩
      have hw₂ := (Finset.mem_filter.mp hw₂A).1
      exact hno_s0_Ashort hx₁ hw₂
        (kR_le_kR_xt_of_aVal_eq_s0Val hx₂A hxt (hj_lt x₂ hx₂) hw₂ haw₂) hphi.symm
    · simp only [h1, h2, ↓reduceIte] at hphi
      exact hne_s0 hphi
  exact ⟨hmaps, hinj⟩

/-- **Claim I**: `|N_pos| ≤ |M ∪ S₀| + 1`. -/
theorem card_Npos_le_card_M_union_S0_add_one [DecidableEq α] (e : SingleEdit α) :
    e.Npos.card ≤ (e.Mset ∪ e.S0set).card + 1 := by
  have hpart : e.Npos.card = e.Along.card + e.Ashort.card := by
    have hsub : e.Along ⊆ e.Npos := Finset.filter_subset _ e.Npos
    have := Finset.card_sdiff_add_card_eq_card hsub
    rw [Ashort]; omega
  have hunion : (e.Mset ∪ e.S0set).card = e.Mset.card + (e.S0set \ e.Mset).card := by
    rw [← Finset.union_sdiff_self_eq_union,
      Finset.card_union_of_disjoint Finset.disjoint_sdiff]
  rw [hpart, card_Along_eq_card_Mset, hunion]
  by_cases hne : e.Ashort.Nonempty
  · obtain ⟨xt, hxt, hmax⟩ := Finset.exists_max_image e.Ashort e.j0 hne
    rcases phi_maps_and_injOn hxt hmax with ⟨hmaps, hinj⟩
    have hle : (e.Ashort.erase xt).card ≤ (e.S0set \ e.Mset).card :=
      Finset.card_le_card_of_injOn e.phi hmaps hinj
    rw [Finset.card_erase_of_mem hxt] at hle
    have hpos : 1 ≤ e.Ashort.card := Finset.card_pos.mpr hne
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp; omega

end SingleEdit

end

end Papers.arxiv_2503_02415
