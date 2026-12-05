module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Kiefer, T. Devini de Mel, "A
   Classification of Long-Refinement Graphs for Colour Refinement", arXiv:2510.20802,
   https://arxiv.org/abs/2510.20802. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20802.MaxDegreeFourChainEnd

/-!
# Section 5 Case `d = ℓ`, Part 1: Lemmas 5.6, 5.7, and 5.8 Layouts 1–2 (`MaxDegreeFourDL1`)

This module formalizes the first half of the `d = ℓ` analysis (`main.tex:1025-1233`) of Sandra
Kiefer and T. Devini de Mel, *A Classification of Long-Refinement Graphs for Colour Refinement*
(`arXiv:2510.20802`), under standard Lean axioms:

* `ValidLRTemplate.sp_false_of_three_pairs_balanced`: under `max deg ≤ 4`, any set containing three
  distinct pairs `P_{i₁}, P_{i₂}, P_{i₃}` that is balanced wrt `T.singSet s` has `0` edges to `s`.
* **Lemma 5.6** (`StandardEndData.lem_d_eq_l_AB`, `lem:d=l-A,B`, `main.tex:1031-1038`): when
  `E.d = T.ell`, `IsSplitPair (E.q - T.ell) (T.c4 0) B₀` holds for either `B₀ ∈ E.singAtQ` or
  `B₀ = E.chainClass 0 = T.pSet 0 ∪ T.c4 1`, with `deg_{B₀}(c4 1) = deg_{B₀}(pSet 0) + 1`.
* **Lemma 5.7** (`StandardEndData.lem_d_eq_l_singleton`, `lem:dldegnot23`, `main.tex:1044-1084`):
  when `E.d = T.ell` and `B₀ ∈ E.singAtQ`, `T.toGraph` is isomorphic to `sporadicDeg34 0`,
  `sporadicDeg24 0`, or `sporadicDeg24 1`.
* Exact `4`-layout edge classification for `B₀ = T.pSet 0 ∪ T.c4 1` (**Lemma 5.8**, Figure 7,
  `main.tex:1199-1223`), together with **Layout 1** (`T.a = 2` → `sporadicDeg34 1`,
  `sporadicDeg24 2`, `sporadicDeg34 2`, `sporadicDeg24 12`) and **Layout 2** (`False`).
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

section SplitPairHelpers

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]

theorem IsSplitPair.mem_left {i : ℕ} {A B : Finset V} (h : IsSplitPair G i A B) :
    A ∈ colorPartition G i :=
  (mem_sdiff.1 (h.2.2 ▸ mem_insert_self A {B})).1

theorem IsSplitPair.mem_right {i : ℕ} {A B : Finset V} (h : IsSplitPair G i A B) :
    B ∈ colorPartition G i :=
  (mem_sdiff.1 (h.2.2 ▸ mem_insert_of_mem (mem_singleton_self B))).1

theorem IsSplitPair.unique {i : ℕ} {A B C D : Finset V}
    (h1 : IsSplitPair G i A B) (h2 : IsSplitPair G i C D) :
    (A = C ∧ B = D) ∨ (A = D ∧ B = C) := by
  have heq : ({A, B} : Finset (Finset V)) = {C, D} := h1.2.2.symm.trans h2.2.2
  have hA : A ∈ ({C, D} : Finset (Finset V)) := heq ▸ mem_insert_self A {B}
  have hB : B ∈ ({C, D} : Finset (Finset V)) := heq ▸ mem_insert_of_mem (mem_singleton_self B)
  simp only [mem_insert, mem_singleton] at hA hB
  have hne1 := h1.2.1
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
  · exact absurd rfl hne1
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl hne1

theorem exists_splitPair_partner (hG : IsLongRefinement G) {r : ℕ} (hr0 : 0 < r)
    (hr : r + 1 < Fintype.card V) {A : Finset V} (hA : A ∈ colorPartition G r)
    (huA : IsUnbalancedWrt G (splitClass hG r hr) A) :
    ∃ B, B ∈ colorPartition G r ∧ B ≠ A ∧ IsUnbalancedWrt G (splitClass hG r hr) B ∧
      IsSplitPair G r A B ∧
      (∀ C ∈ colorPartition G r, IsUnbalancedWrt G (splitClass hG r hr) C ↔ C = A ∨ C = B) ∧
      IsBalancedWrt G (splitClass hG r hr) (splitClass hG (r - 1) (by omega)) := by
  obtain ⟨_, _, X, Y, hsp, hXm, hYm, hdisj, _, _, _⟩ := splitClass_spec hG (i := r - 1) (by omega)
  have hr_add : (r - 1) + 1 = r := by omega
  rw [hr_add] at hsp hXm hYm
  have hcard : 1 < Fintype.card V := by omega
  obtain ⟨hunb, hbal, _⟩ := (lem_work_backwards hG hcard hr).2 hr0 hsp
  have hAin : A = X ∨ A = Y := (hunb A hA).1 huA
  rcases hAin with rfl | rfl
  · refine ⟨Y, hYm, hsp.2.1.symm, (hunb Y hYm).2 (Or.inr rfl), hsp, hunb, hbal⟩
  · refine ⟨X, hXm, hsp.2.1, (hunb X hXm).2 (Or.inl rfl), hsp.symm, fun C hC ↦ ?_, hbal⟩
    rw [hunb C hC, or_comm]

end SplitPairHelpers

section SixClassSingletonHelper

variable {T : LRTemplate} (hT : ValidLRTemplate T) (hmax : ∀ v, T.toGraph.degree v ≤ 4)

include hT hmax in
/-- Under `max deg ≤ 4`, if a vertex set `X` containing three distinct pairs
`P_{i₁}, P_{i₂}, P_{i₃}` (`i₁, i₂, i₃ < T.nP`) is balanced wrt `T.singSet s`, then `s` has `0`
edges to all three pairs. -/
theorem ValidLRTemplate.sp_false_of_three_pairs_balanced {X : Finset (LRVertex T)}
    {i₁ i₂ i₃ : ℕ} (hi₁ : i₁ < T.nP) (hi₂ : i₂ < T.nP) (hi₃ : i₃ < T.nP)
    (hne12 : i₁ ≠ i₂) (hne13 : i₁ ≠ i₃) (hne23 : i₂ ≠ i₃)
    (hsub1 : T.pSet i₁ ⊆ X) (hsub2 : T.pSet i₂ ⊆ X) (hsub3 : T.pSet i₃ ⊆ X)
    {s : Fin T.nS} (hbal : IsBalancedWrt T.toGraph X (T.singSet s)) :
    T.sp s i₁ = false ∧ T.sp s i₂ = false ∧ T.sp s i₃ = false := by
  have g1 := (T.classDeg_pSet_singSet hT.ha2 hT.hab hi₁ s).1
  have g2 := (T.classDeg_pSet_singSet hT.ha2 hT.hab hi₂ s).1
  have g3 := (T.classDeg_pSet_singSet hT.ha2 hT.hab hi₃ s).1
  have e12 := eq_of_isBalancedWrt_of_subsets hbal hsub1 hsub2 g1 g2
  have e13 := eq_of_isBalancedWrt_of_subsets hbal hsub1 hsub3 g1 g3
  have h1f : T.sp s i₁ = false := by
    cases b1 : T.sp s i₁
    · rfl
    · exfalso
      have b2 : T.sp s i₂ = true := by cases c : T.sp s i₂ <;> simp [b1, c] at e12 ⊢
      have b3 : T.sp s i₃ = true := by cases c : T.sp s i₃ <;> simp [b1, c] at e13 ⊢
      have ho := (hT.sing_full_of_two_pairs hmax hne12 b1 b2).2.1 i₃ hne13.symm hne23.symm
      rw [b3] at ho; cases ho
  have h2f : T.sp s i₂ = false := by cases c : T.sp s i₂ <;> simp [h1f, c] at e12 ⊢
  have h3f : T.sp s i₃ = false := by cases c : T.sp s i₃ <;> simp [h1f, c] at e13 ⊢
  exact ⟨h1f, h2f, h3f⟩

include hT in
/-- Under `max deg ≤ 4`, no vertex set `U ∪ {s₀}` (where every `u ∈ U` has
`degInto (U ∪ {s₀}) u = 4` and `degree u = 4`, every singleton `s' ∉ S_in` is a singleton class in
`colorPartition r` with `s' ≠ s₀` when `(.inr s') ∉ U`, and `s₀` has `singPairCount s₀ = 1` inside
`U`) can have `2 ≤ r` and `splitClass r = U ∪ {s₀}` splitting into `U` and `{s₀}` (otherwise
`degree s₀ = 4` forces two singleton neighbors `s₁ ≠ s₂`, making `U ∪ {s₀}` unbalanced wrt 3
classes at `r`). -/
theorem ValidLRTemplate.not_split_of_deg4_closed_union_sing {r : ℕ} (hr1 : 1 ≤ r)
    (hr_lt : r + 1 < Fintype.card (LRVertex T)) {U : Finset (LRVertex T)} {s₀ : Fin T.nS}
    (hsp : IsSplitPair T.toGraph (r + 1) U (T.singSet s₀))
    (hU_deg4 : ∀ u ∈ U, T.toGraph.degree u = 4 ∧ degInto T.toGraph (U ∪ T.singSet s₀) u = 4)
    (hs₀_deg4 : T.toGraph.degree (.inr s₀) = 4)
    (hs₀_spc1 : T.singPairCount s₀ = 1)
    (hno_sing_U : ∀ s' : Fin T.nS, (.inr s' : LRVertex T) ∈ U → T.singEdge s₀ s' = false)
    (hsing_mem : ∀ s' : Fin T.nS, (.inr s' : LRVertex T) ∉ U ∪ T.singSet s₀ →
      T.singSet s' ∈ colorPartition T.toGraph r) :
    False := by
  have ha2 := hT.ha2; have hab := hT.hab
  obtain ⟨hUm, _, hdisj_Us, hCr, _⟩ := splitClass_eq_union_of_isSplitPair hT.isLR hr_lt hsp
  have hCr_mem : U ∪ T.singSet s₀ ∈ colorPartition T.toGraph r :=
    hCr ▸ (splitClass_spec hT.isLR hr_lt).1
  obtain ⟨u₀, hu₀⟩ := nonempty_of_mem_colorPartition hUm
  have hss2 : T.singSingCount s₀ = 2 := by
    have := T.degree_sing_eq ha2 hab s₀; omega
  obtain ⟨s₁, s₂, hs₁, hs₂, hs12_ne⟩ := one_lt_card_iff.1 (by
    simp only [LRTemplate.singSingCount_eq_card] at hss2; omega :
    1 < (univ.filter (fun s' : Fin T.nS ↦ T.singEdge s₀ s')).card)
  have hse1 : T.singEdge s₀ s₁ = true := (mem_filter.1 hs₁).2
  have hse2 : T.singEdge s₀ s₂ = true := (mem_filter.1 hs₂).2
  have hs_out : ∀ s' : Fin T.nS, T.singEdge s₀ s' = true →
      (.inr s' : LRVertex T) ∉ U ∪ T.singSet s₀ := fun s' hse hm ↦ by
    rcases mem_union.1 hm with hmU | hms
    · rw [hno_sing_U s' hmU] at hse; cases hse
    · rw [Sum.inr.inj (mem_singleton.1 hms), T.singEdge_irrefl] at hse; cases hse
  have hm1 := hsing_mem s₁ (hs_out s₁ hse1)
  have hm2 := hsing_mem s₂ (hs_out s₂ hse2)
  have hne_Cr1 : U ∪ T.singSet s₀ ≠ T.singSet s₁ :=
    fun e ↦ hs_out s₁ hse1 (e ▸ mem_singleton_self _)
  have hne_Cr2 : U ∪ T.singSet s₀ ≠ T.singSet s₂ :=
    fun e ↦ hs_out s₂ hse2 (e ▸ mem_singleton_self _)
  have hne_12 : T.singSet s₁ ≠ T.singSet s₂ := fun e ↦ hs12_ne (T.singSet_inj e)
  have hu0_z : ∀ s' : Fin T.nS, (.inr s' : LRVertex T) ∉ U ∪ T.singSet s₀ →
      degInto T.toGraph (T.singSet s') u₀ = 0 := fun s' hout ↦
    (adj_mem_and_degInto_zero_of_degInto_eq_degree
      ((hU_deg4 u₀ hu₀).2.trans (hU_deg4 u₀ hu₀).1.symm)).2 (T.singSet s')
      (disjoint_singleton_right.2 hout)
  have hs0_1 : degInto T.toGraph (T.singSet s₁) (.inr s₀) = 1 := by
    rw [LRTemplate.singSet_eq_singleton, degInto_singleton]
    simp [T.toGraph_adj_iff ha2 hab, LRTemplate.adjBool_eq_match, hse1]
  have hs0_2 : degInto T.toGraph (T.singSet s₂) (.inr s₀) = 1 := by
    rw [LRTemplate.singSet_eq_singleton, degInto_singleton]
    simp [T.toGraph_adj_iff ha2 hab, LRTemplate.adjBool_eq_match, hse2]
  have hs0_Cr_le2 : degInto T.toGraph (U ∪ T.singSet s₀) (.inr s₀) ≤ 2 := by
    have hd1 : Disjoint (U ∪ T.singSet s₀) (T.singSet s₁ ∪ T.singSet s₂) :=
      disjoint_union_right.2 ⟨disjoint_singleton_right.2 (hs_out s₁ hse1),
        disjoint_singleton_right.2 (hs_out s₂ hse2)⟩
    have hd2 : Disjoint (T.singSet s₁) (T.singSet s₂) := T.singSet_disjoint hs12_ne
    have hle := (degInto_le_degree ((U ∪ T.singSet s₀) ∪ (T.singSet s₁ ∪ T.singSet s₂))
      (.inr s₀)).trans hs₀_deg4.le
    rw [degInto_union hd1, degInto_union hd2, hs0_1, hs0_2] at hle
    omega
  have hu_self : IsUnbalancedWrt T.toGraph (U ∪ T.singSet s₀) (U ∪ T.singSet s₀) :=
    isUnbalancedWrt_iff.2 ⟨u₀, mem_union_left _ hu₀,
      .inr s₀, mem_union_right _ (mem_singleton_self _), by
        have := (hU_deg4 u₀ hu₀).2; omega⟩
  have hu_1 : IsUnbalancedWrt T.toGraph (U ∪ T.singSet s₀) (T.singSet s₁) :=
    isUnbalancedWrt_iff.2 ⟨u₀, mem_union_left _ hu₀,
      .inr s₀, mem_union_right _ (mem_singleton_self _), by
        rw [hu0_z s₁ (hs_out s₁ hse1), hs0_1]; decide⟩
  have hu_2 : IsUnbalancedWrt T.toGraph (U ∪ T.singSet s₀) (T.singSet s₂) :=
    isUnbalancedWrt_iff.2 ⟨u₀, mem_union_left _ hu₀,
      .inr s₀, mem_union_right _ (mem_singleton_self _), by
        rw [hu0_z s₂ (hs_out s₂ hse2), hs0_2]; decide⟩
  exact not_three_unbalanced hT.isLR hr1 hr_lt hCr_mem hm1 hm2 hne_Cr1 hne_Cr2 hne_12
    (hCr ▸ hu_self) (hCr ▸ hu_1) (hCr ▸ hu_2)

end SixClassSingletonHelper

/-! ### Section 5.1: `E.d = T.ell` setup, Lemma 5.6, Lemma 5.7, and Lemma 5.8 Layouts 1–2 -/

section DEqLPart1

variable {T : LRTemplate} {hT : ValidLRTemplate T} (E : StandardEndData T hT)
  (hmax : ∀ v, T.toGraph.degree v ≤ 4)

/-- Index and partition equations at `j₀ = E.q - T.ell` when `E.d = T.ell`. -/
theorem StandardEndData.d_eq_ell_setup (hd : E.d = T.ell) :
    1 ≤ T.ell ∧
    E.lp = T.ell - 1 ∧
    E.c = T.ell + E.t ∧
    T.a = 2 * T.ell + E.t ∧
    E.q - E.lp - 1 = E.q - T.ell ∧
    1 ≤ E.q - T.ell ∧
    E.q - T.ell + 1 < Fintype.card (LRVertex T) ∧
    E.chainClass 0 = T.pSet 0 ∪ T.c4 1 ∧
    IsSplitPair T.toGraph (E.q - T.ell + 1) (T.pSet 0) (T.c4 1) ∧
    colorPartition T.toGraph (E.q - T.ell) =
      E.singAtQ ∪ {T.c4 0} ∪ ((Iic E.lp).image E.chainClass) ∪
        (if T.b = T.a + 2 then {T.pSet (T.a + 1)} else ∅) ∪ E.mt := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt; have hbd := hT.hb_dist
  have hell_pos : 1 ≤ T.ell := hd ▸ E.hd_pos
  have hlp_eq : E.lp = T.ell - 1 := by simp only [StandardEndData.lp_eq_min]; omega
  have hdc : E.d + E.t = E.c := by have := E.hd_eq; have := E.hd_pos; have := E.ht; omega
  have hc_eq : E.c = T.ell + E.t := by omega
  have ha_eq : T.a = 2 * T.ell + E.t := by
    have := E.hc_eq; have := hT.first_symmetry_end.1; omega
  have hj0_eq : E.q - E.lp - 1 = E.q - T.ell := by
    have := E.hq_ge2; have := (E.second_symmetry.1 E.lp le_rfl).1; omega
  obtain ⟨hj0_ge1, hsp_raw, ⟨hlt_raw, _⟩, hπ_raw⟩ := E.second_symmetry.1 E.lp le_rfl
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  have hchain0 : E.chainClass 0 = T.pSet 0 ∪ T.c4 1 := by
    simp only [StandardEndData.chainClass_eq_ite, Nat.zero_le, ↓reduceIte, Nat.sub_zero,
      LRTemplate.c6_eq_union,
      LRTemplate.c4_eq_union]
    rw [show E.d - 1 - E.lp = 0 by omega, show E.c + E.lp = T.a - 1 by omega,
      show T.nP - 1 - E.lp = T.b + 1 by omega]
  have hsp_j0 : IsSplitPair T.toGraph (E.q - T.ell + 1) (T.pSet 0) (T.c4 1) := by
    convert hsp_raw using 2 <;> omega
  refine ⟨hell_pos, hlp_eq, hc_eq, ha_eq, hj0_eq, hj0_eq ▸ hj0_ge1, by omega, hchain0, hsp_j0, ?_⟩
  rw [← hj0_eq, hπ_raw]
  congr 1; congr 1
  · congr 1
    · congr 1
      have hIoc : Ioc E.lp T.ell = {T.ell} := by
        ext i; simp only [mem_Ioc, mem_singleton]; omega
      rw [hIoc, image_singleton, Nat.sub_self]
    · ext X; simp only [mem_image, mem_Iic]
      refine ⟨fun ⟨i, hi, hX⟩ ↦ ⟨E.lp - i, by omega, ?_⟩,
        fun ⟨k, hk, hX⟩ ↦ ⟨E.lp - k, by omega, ?_⟩⟩
      · simpa [StandardEndData.chainClass_eq_ite, show E.lp - i ≤ E.lp by omega,
          show E.lp - (E.lp - i) = i by omega] using hX
      · simpa [StandardEndData.chainClass_eq_ite, hk] using hX
  · by_cases hb2 : T.b = T.a + 2
    · simp only [hb2, ↓reduceIte]
      have hflt : (range T.nP).filter (fun i ↦ i + E.lp + 1 < E.d ∨ (T.a < i ∧ i < T.a + 2)) =
          {T.a + 1} := by
        ext i; simp only [mem_filter, mem_range, mem_singleton]; omega
      rw [hflt, image_singleton]
    · simp only [hb2, ↓reduceIte]
      have hb1 : T.b = T.a + 1 := by omega
      rw [eq_empty_iff_forall_notMem]
      simp only [mem_image, mem_filter, mem_range, not_exists, not_and]
      intro i hi hcond; omega

include hmax in
/-- **Lemma 5.6** (`lem:d=l-A,B`, `main.tex:1031-1038`): When `E.d = T.ell`, at round
`j₀ = E.q - T.ell` there exists `B₀` such that `IsSplitPair T.toGraph (E.q - T.ell) (T.c4 0) B₀`,
`∃ d₀, classDeg (T.pSet 0) B₀ = some d₀ ∧ classDeg (T.c4 1) B₀ = some (d₀ + 1)`, and either
`B₀ ∈ E.singAtQ` or `B₀ = E.chainClass 0` (`= T.pSet 0 ∪ T.c4 1`). -/
theorem StandardEndData.lem_d_eq_l_AB (hd : E.d = T.ell) :
    ∃ B₀, IsSplitPair T.toGraph (E.q - T.ell) (T.c4 0) B₀ ∧
      (∃ d₀, classDeg T.toGraph (T.pSet 0) B₀ = some d₀ ∧
        classDeg T.toGraph (T.c4 1) B₀ = some (d₀ + 1)) ∧
      (B₀ ∈ E.singAtQ ∨ B₀ = E.chainClass 0) := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hell_pos, hlp_eq, hc_eq, ha_eq, hj0_eq, hj0_ge1, hj0_lt, hchain0, hsp_j0, hπ_j0⟩ :=
    E.d_eq_ell_setup hd
  let j₀ := E.q - T.ell
  obtain ⟨hp0_m, hc41_m, _, hCr_j0, _⟩ := splitClass_eq_union_of_isSplitPair hT.isLR hj0_lt hsp_j0
  have hCr_j0' : splitClass hT.isLR j₀ hj0_lt = T.pSet 0 ∪ T.c4 1 := by
    convert hCr_j0 using 2; omega
  have hCr_eq : splitClass hT.isLR j₀ hj0_lt = E.chainClass 0 := hCr_j0'.trans hchain0.symm
  have hsub0 : T.pSet 0 ⊆ splitClass hT.isLR j₀ hj0_lt ∧
      T.c4 1 ⊆ splitClass hT.isLR j₀ hj0_lt := by
    rw [hCr_j0']; exact ⟨subset_union_left, subset_union_right⟩
  have gp0_c40 := (T.classDeg_P0_c4_zero ha2 hab hb).1
  have gc41_c40 := (E.c4_all_consec_false hmax hell_pos).2.2.2
  have hu_c40 := isUnbalancedWrt_of_subsets hsub0.1 hsub0.2 gp0_c40 gc41_c40 (by decide)
  have hc40_mem : T.c4 0 ∈ colorPartition T.toGraph j₀ := by
    rw [hπ_j0]
    exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
      mem_singleton_self _
  obtain ⟨_, _, A₀, B₀', hsp_AB, hA₀_m, hB₀'_m, hdisj_AB, _, _, _⟩ :=
    splitClass_spec hT.isLR (i := j₀ - 1) (by omega)
  have hj0_sub_add : (j₀ - 1) + 1 = j₀ := by dsimp [j₀]; omega
  rw [hj0_sub_add] at hsp_AB hA₀_m hB₀'_m
  have hunb_j0 := ((lem_work_backwards hT.isLR hT.hcard_gt1 hj0_lt).2 (by omega : 0 < j₀) hsp_AB).1
  have hc40_in : T.c4 0 = A₀ ∨ T.c4 0 = B₀' := (hunb_j0 _ hc40_mem).1 hu_c40
  obtain ⟨B₀, hB₀_mem, hsp_B₀⟩ :
      ∃ B₀, B₀ ∈ colorPartition T.toGraph j₀ ∧ IsSplitPair T.toGraph j₀ (T.c4 0) B₀ := by
    rcases hc40_in with rfl | rfl
    · exact ⟨B₀', hB₀'_m, hsp_AB⟩
    · exact ⟨A₀, hA₀_m, hsp_AB.symm⟩
  have hB₀_ne : B₀ ≠ T.c4 0 := hsp_B₀.2.1.symm
  have hbal_p0 := isBalancedWrt_of_mem_succ hp0_m hB₀_mem
  have hbal_c41 := isBalancedWrt_of_mem_succ hc41_m hB₀_mem
  obtain ⟨_, d₀, fd₀⟩ := isBalancedWrt_iff.1 hbal_p0
  obtain ⟨_, d₁, fd₁⟩ := isBalancedWrt_iff.1 hbal_c41
  have gp0_B : classDeg T.toGraph (T.pSet 0) B₀ = some d₀ :=
    classDeg_eq_some_iff.2 ⟨nonempty_of_mem_colorPartition hp0_m, fd₀⟩
  have gc41_B : classDeg T.toGraph (T.c4 1) B₀ = some d₁ :=
    classDeg_eq_some_iff.2 ⟨nonempty_of_mem_colorPartition hc41_m, fd₁⟩
  have hd_diff := (equal_opposite_deg_diff hT.isLR (by omega : 0 < j₀) hj0_lt
    hsp_B₀ hsp_j0 gp0_c40 gp0_B gc41_c40 gc41_B).1
  have hd1_eq : d₁ = d₀ + 1 := by omega
  refine ⟨B₀, hsp_B₀, ⟨d₀, gp0_B, hd1_eq ▸ gc41_B⟩, ?_⟩
  have hchain_mem_all : ∀ k ≤ E.lp + E.t, E.chainClass k ∈ colorPartition T.toGraph j₀ := by
    intro k hk
    rw [hπ_j0]
    by_cases hkl : k ≤ E.lp
    · exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
        mem_image.2 ⟨k, mem_Iic.2 hkl, rfl⟩
    · have ht1 : E.t = 1 := by have := E.ht; omega
      obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
      have hk_eq : k = E.lp + 1 := by omega
      subst hk_eq
      exact mem_union_right _ (by
        simp [StandardEndData.chainClass_eq_ite, StandardEndData.mt_eq_cases, show ¬ (E.lp + 1 ≤
          E.lp) by omega,
          hsq])
  have hB₀' := hB₀_mem; rw [hπ_j0] at hB₀'
  simp only [mem_union, mem_singleton, mem_image, mem_Iic] at hB₀'
  rcases hB₀' with (((hSing | rfl) | ⟨k, hk, rfl⟩) | hMid) | hMt
  · exact Or.inl hSing
  · exact absurd rfl hB₀_ne
  · by_cases hk0 : k = 0
    · exact Or.inr (hk0 ▸ rfl)
    · exfalso
      by_cases hk1 : k = 1
      · subst hk1
        have g_bal := (E.chainClass_consec hmax (m := 0) (by omega)).1
        rw [hchain0] at g_bal
        have he := eq_of_isBalancedWrt_of_subsets (isBalancedWrt_of_classDeg_some g_bal)
          subset_union_left subset_union_right gp0_B gc41_B
        omega
      · have g0 := (E.chainClass_other_zero hmax (hj0_eq.symm.le) hchain_mem_all
          (by omega : 1 ≤ k) hk (hchain_mem_all 0 (by omega))
          (fun e ↦ by have := E.chainClass_inj (by omega) (by omega) e; omega)
          (fun e ↦ by have := E.chainClass_inj (by omega) (by omega) e; omega)
          (fun _ e ↦ by have := E.chainClass_inj (by omega) (by omega) e; omega)).2
        rw [hchain0] at g0
        have he := eq_of_isBalancedWrt_of_subsets (isBalancedWrt_of_classDeg_some g0)
          subset_union_left subset_union_right gp0_B gc41_B
        omega
  · exfalso
    by_cases hb2 : T.b = T.a + 2
    · simp only [hb2, ↓reduceIte, mem_singleton] at hMid
      subst hMid
      have gp0_a1 : classDeg T.toGraph (T.pSet 0) (T.pSet (T.a + 1)) = some 0 := by
        simpa [(hT.k22_zero_at_zero hmax (T.a + 1)).1] using
          T.classDeg_pSet_k22 ha2 hab (i := 0) (j := T.a + 1)
            (by omega) (by omega) (by omega) (by omega) (by omega)
      have ga1_m : classDeg T.toGraph (T.pSet (T.a - 1)) (T.pSet (T.a + 1)) =
          some (2 * (T.k22 (T.a - 1) (T.a + 1)).toNat) :=
        T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) (by omega) (by omega)
      have hd0_0 : d₀ = 0 := Option.some.inj (gp0_B.symm.trans gp0_a1)
      have hd1_2k : d₁ = 2 * (T.k22 (T.a - 1) (T.a + 1)).toNat := by
        obtain ⟨x, hx⟩ := T.pSet_nonempty (m := T.a - 1) (by omega)
        exact ((classDeg_eq_some_iff.1 gc41_B).2 x (mem_union_left _ hx)).symm.trans
          ((classDeg_eq_some_iff.1 ga1_m).2 x hx)
      omega
    · simp [hb2] at hMid
  · exfalso
    simp only [StandardEndData.mt_eq_cases] at hMt
    cases hsq : E.singQ with
    | none => simp [hsq] at hMt
    | some sq =>
      simp only [hsq, mem_singleton] at hMt; subst hMt
      have ht1 : E.t = 1 := (E.ht1_spec sq hsq).1
      by_cases hlp0 : E.lp = 0
      · have hc6_eq : T.c6 E.d E.c 0 = T.pSet 0 ∪ T.c4 1 := by
          rw [← hchain0]; simp [StandardEndData.chainClass_eq_ite, hlp0]
        have g_bal := (E.ht1_spec sq hsq).2.2.2.2.2.2.2.2.1
        rw [hc6_eq] at g_bal
        have he := eq_of_isBalancedWrt_of_subsets (isBalancedWrt_of_classDeg_some g_bal)
          subset_union_left subset_union_right gp0_B gc41_B
        omega
      · have hq_le : j₀ ≤ E.q - 1 := by dsimp [j₀]; omega
        have g0 := (E.chainClass_end_non_singleton_zero hmax hq_le ht1 hchain_mem_all
          (hchain_mem_all 0 (by omega))
          (fun y hy ↦ by
            have hy' : y ∈ T.pSet 0 ∪ T.c4 1 := hchain0 ▸ hy
            have hp0_q1 : T.pSet 0 ∈ colorPartition T.toGraph (E.q - 1) := by
              rw [E.partition_q_pred]
              exact mem_union_left _ <| mem_union_right _ <|
                mem_image.2 ⟨0, mem_filter.2 ⟨mem_range.2 (by omega), Or.inl (by omega)⟩, rfl⟩
            have hc41_q1 : T.c4 1 ∈ colorPartition T.toGraph (E.q - 1) := by
              rw [E.partition_q_pred]
              exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
                mem_union_right _ <| mem_image.2 ⟨1, mem_range.2 (by omega), rfl⟩
            rcases mem_union.1 hy' with hy0 | hy1
            · rw [eq_colorClass_of_mem hp0_q1 hy0, T.card_pSet (by omega)]
            · rw [eq_colorClass_of_mem hc41_q1 hy1]
              simp only [LRTemplate.c4_eq_union]
              rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
                T.card_pSet (by omega),
                T.card_pSet (by simp only [LRTemplate.ell_eq_sub] at hell_pos; omega)]; decide)
          (fun e ↦ by have := E.chainClass_inj (by omega) (by omega) e; omega)
          (fun e ↦ by have := E.chainClass_inj (by omega) (by omega) e; omega)).2
        have hend_eq : E.chainClass (E.lp + 1) = T.pSet (E.c - 1) ∪ T.singSet sq := by
          simp [StandardEndData.chainClass_eq_ite, show ¬ (E.lp + 1 ≤ E.lp) by omega, hsq]
        rw [hchain0, hend_eq] at g0
        have he := eq_of_isBalancedWrt_of_subsets (isBalancedWrt_of_classDeg_some g0)
          subset_union_left subset_union_right gp0_B gc41_B
        omega

/-! ### Exact 4-layout decomposition for `B₀ = E.chainClass 0` (Figure 7) and Layouts 1–2 -/

include hmax in
/-- Exact `4`-layout edge classification for `B₀ = E.chainClass 0 = T.pSet 0 ∪ T.c4 1` in
**Lemma 5.8** (`main.tex:1199-1223`, Figure 7):
1. **Layout 1**: `T.ell = 1 ∧ E.t = 0` (`T.a = 2`), `k22 1 (nP - 1) = true`, `intr 0 = true`,
   `intr 1 = false`, `intr (nP - 1) = true`, `sp s 0 = sp s 1 = sp s (nP - 1) = false`,
   `deg(B₀) = 4`.
2. **Layout 2**: `T.ell = 1 ∧ E.t = 1` (`T.a = 3`), `k22 2 (nP - 1) = false`, `intr 0 = false`,
   `intr 2 = true`, `intr (nP - 1) = true`, `∃ sq, E.singQ = some sq ∧ T.sp sq 2 = true`,
   `deg(B₀) = 4`, `deg(M_1) = 4`.
3. **Layout 3**: `0 < E.lp + E.t` (`3 ≤ T.a`), `k22 (a - 1) (b + 1) = true`, `intr 0 = true`,
   `intr (a - 1) = false`, `intr (b + 1) = false`, `spCount 0 = spCount (a-1) = spCount (b+1) = 0`,
   `deg(B₀) = 4`.
4. **Layout 4**: `0 < E.lp + E.t` (`3 ≤ T.a`), `k22 (a - 1) (b + 1) = false`, `intr 0 = false`,
   `intr (a - 1) = true`, `intr (b + 1) = true`, `spCount 0 = spCount (a-1) = spCount (b+1) = 0`,
   `deg(B₀) = 3`. -/
theorem StandardEndData.d_eq_l_triple_layouts (hd : E.d = T.ell)
    (_hsp_B₀ : IsSplitPair T.toGraph (E.q - T.ell) (T.c4 0) (E.chainClass 0))
    (hdiff : ∃ d₀, classDeg T.toGraph (T.pSet 0) (E.chainClass 0) = some d₀ ∧
      classDeg T.toGraph (T.c4 1) (E.chainClass 0) = some (d₀ + 1)) :
    (T.ell = 1 ∧ E.t = 0 ∧ T.a = 2 ∧
      T.k22 1 (T.nP - 1) = true ∧ T.intr 0 = true ∧ T.intr 1 = false ∧
      T.intr (T.nP - 1) = true ∧
      T.spCount 0 = 0 ∧ T.spCount 1 = 0 ∧ T.spCount (T.nP - 1) = 0 ∧
      (∀ x ∈ E.chainClass 0, T.toGraph.degree x = 4)) ∨
    (T.ell = 1 ∧ E.t = 1 ∧ T.a = 3 ∧
      T.k22 2 (T.nP - 1) = false ∧ T.intr 0 = false ∧ T.intr 2 = true ∧
      T.intr (T.nP - 1) = true ∧
      (∃ sq, E.singQ = some sq ∧ T.sp sq 2 = true) ∧
      (∀ x ∈ E.chainClass 0, T.toGraph.degree x = 4)) ∨
    (0 < E.lp + E.t ∧ 3 ≤ T.a ∧
      T.k22 (T.a - 1) (T.b + 1) = true ∧
      T.intr 0 = true ∧ T.intr (T.a - 1) = false ∧ T.intr (T.b + 1) = false ∧
      T.spCount 0 = 0 ∧ T.spCount (T.a - 1) = 0 ∧
      (∀ s : Fin T.nS, E.singQ ≠ some s → T.sp s (T.b + 1) = false) ∧
      (T.ell = 1 → E.t = 1 → ∀ sq, E.singQ = some sq → T.sp sq 2 = false) ∧
      (∀ x ∈ E.chainClass 0, T.toGraph.degree x = 4)) ∨
    (0 < E.lp + E.t ∧ 3 ≤ T.a ∧
      T.k22 (T.a - 1) (T.b + 1) = false ∧
      T.intr 0 = false ∧ T.intr (T.a - 1) = true ∧ T.intr (T.b + 1) = true ∧
      T.spCount 0 = 0 ∧ T.spCount (T.a - 1) = 0 ∧
      (∀ s : Fin T.nS, E.singQ ≠ some s → T.sp s (T.b + 1) = false) ∧
      (T.ell = 1 → E.t = 1 → ∀ sq, E.singQ = some sq → T.sp sq 2 = false) ∧
      (∀ x ∈ E.chainClass 0, T.toGraph.degree x = 3)) := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hell_pos, hlp_eq, hc_eq, ha_eq, hj0_eq, hj0_ge1, hj0_lt, hchain0, hsp_j0, hπ_j0⟩ :=
    E.d_eq_ell_setup hd
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  obtain ⟨d₀, gp0_B, gc41_B⟩ := hdiff
  have d_p0_c41 : Disjoint (T.pSet 0) (T.c4 1) :=
    disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
  have d_a1_b1 : Disjoint (T.pSet (T.a - 1)) (T.pSet (T.b + 1)) := T.pSet_disjoint (by omega)
  have gp0_a1 : classDeg T.toGraph (T.pSet 0) (T.pSet (T.a - 1)) =
      some (if T.a = 2 then 1 else 0) ∧
      classDeg T.toGraph (T.pSet (T.a - 1)) (T.pSet 0) =
      some (if T.a = 2 then 1 else 0) := by
    by_cases ha_2 : T.a = 2
    · simp only [ha_2, ↓reduceIte]
      exact ⟨T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl rfl),
        T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inr rfl)⟩
    · simp only [ha_2, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · simpa [(hT.k22_zero_at_zero hmax (T.a - 1)).1] using
          T.classDeg_pSet_k22 ha2 hab (i := 0) (j := T.a - 1)
            (by omega) (by omega) (by omega) (by omega) (by omega)
      · simpa [(hT.k22_zero_at_zero hmax (T.a - 1)).2] using
          T.classDeg_pSet_k22 ha2 hab (i := T.a - 1) (j := 0)
            (by omega) (by omega) (by omega) (by omega) (by omega)
  have gp0_b1 : classDeg T.toGraph (T.pSet 0) (T.pSet (T.b + 1)) = some 0 ∧
      classDeg T.toGraph (T.pSet (T.b + 1)) (T.pSet 0) = some 0 := by
    refine ⟨?_, ?_⟩
    · simpa [(hT.k22_zero_at_zero hmax (T.b + 1)).1] using
        T.classDeg_pSet_k22 ha2 hab (i := 0) (j := T.b + 1)
          (by omega) (by omega) (by omega) (by omega) (by omega)
    · simpa [(hT.k22_zero_at_zero hmax (T.b + 1)).2] using
        T.classDeg_pSet_k22 ha2 hab (i := T.b + 1) (j := 0)
          (by omega) (by omega) (by omega) (by omega) (by omega)
  have gp0_calc : classDeg T.toGraph (T.pSet 0) (E.chainClass 0) =
      some ((T.intr 0).toNat + (if T.a = 2 then 1 else 0)) := by
    rw [hchain0]; simp only [LRTemplate.c4_eq_union]
    have h := classDeg_union_right d_p0_c41
      (T.classDeg_pSet_self ha2 hab (i := 0) (by omega))
      (classDeg_union_right d_a1_b1 gp0_a1.1 gp0_b1.1)
    rwa [Nat.add_zero] at h
  have ga1_calc : classDeg T.toGraph (T.pSet (T.a - 1)) (E.chainClass 0) =
      some ((if T.a = 2 then 1 else 0) + (T.intr (T.a - 1)).toNat +
        2 * (T.k22 (T.a - 1) (T.b + 1)).toNat) := by
    rw [hchain0]; simp only [LRTemplate.c4_eq_union]
    have h := classDeg_union_right d_p0_c41 gp0_a1.2
      (classDeg_union_right d_a1_b1
        (T.classDeg_pSet_self ha2 hab (i := T.a - 1) (by omega))
        (T.classDeg_pSet_k22 ha2 hab (i := T.a - 1) (j := T.b + 1)
          (by omega) (by omega) (by omega) (by omega) (by omega)))
    rwa [← Nat.add_assoc] at h
  have gb1_calc : classDeg T.toGraph (T.pSet (T.b + 1)) (E.chainClass 0) =
      some ((T.intr (T.b + 1)).toNat + 2 * (T.k22 (T.a - 1) (T.b + 1)).toNat) := by
    rw [hchain0]; simp only [LRTemplate.c4_eq_union]
    have gk := T.classDeg_pSet_k22 ha2 hab (i := T.b + 1) (j := T.a - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [T.k22_symm] at gk
    have h := classDeg_union_right d_p0_c41 gp0_b1.2
      (classDeg_union_right d_a1_b1 gk (T.classDeg_pSet_self ha2 hab (i := T.b + 1) (by omega)))
    rw [Nat.zero_add, Nat.add_comm (2 * _)] at h; exact h
  have hd0_val : d₀ = (T.intr 0).toNat + (if T.a = 2 then 1 else 0) :=
    Option.some.inj (gp0_B.symm.trans gp0_calc)
  have hd1_a1 : d₀ + 1 = (if T.a = 2 then 1 else 0) + (T.intr (T.a - 1)).toNat +
      2 * (T.k22 (T.a - 1) (T.b + 1)).toNat := by
    obtain ⟨x, hx⟩ := T.pSet_nonempty (m := T.a - 1) (by omega)
    exact ((classDeg_eq_some_iff.1 gc41_B).2 x (mem_union_left _ hx)).symm.trans
      ((classDeg_eq_some_iff.1 ga1_calc).2 x hx)
  have hd1_b1 : d₀ + 1 = (T.intr (T.b + 1)).toNat +
      2 * (T.k22 (T.a - 1) (T.b + 1)).toNat := by
    obtain ⟨x, hx⟩ := T.pSet_nonempty (m := T.b + 1) (by omega)
    exact ((classDeg_eq_some_iff.1 gc41_B).2 x (mem_union_right _ hx)).symm.trans
      ((classDeg_eq_some_iff.1 gb1_calc).2 x hx)
  have heq_main : (T.intr (T.a - 1)).toNat + 2 * (T.k22 (T.a - 1) (T.b + 1)).toNat =
      (T.intr 0).toNat + 1 := by omega
  have heq_ab : (if T.a = 2 then 1 else 0) + (T.intr (T.a - 1)).toNat =
      (T.intr (T.b + 1)).toNat := by omega
  -- Every `s` in `E.singAtQ` has `0` edges to `E.chainClass 0`!
  have hsp_singAtQ_f : ∀ s : Fin T.nS, E.singQ ≠ some s →
      T.sp s 0 = false ∧ T.sp s (T.a - 1) = false ∧ T.sp s (T.b + 1) = false := by
    intro s hsq_ne
    obtain ⟨_, _, _, hCr_j0, _⟩ := splitClass_eq_union_of_isSplitPair hT.isLR hj0_lt hsp_j0
    have hCr_eq : splitClass hT.isLR (E.q - T.ell) hj0_lt = E.chainClass 0 :=
      hCr_j0.trans hchain0.symm
    have hs_mem : T.singSet s ∈ colorPartition T.toGraph (E.q - T.ell) := by
      rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
        mem_union_left _ <| mem_image.2 ⟨s, mem_filter.2 ⟨mem_univ s, hsq_ne⟩, rfl⟩
    have hne_c4 : T.singSet s ≠ T.c4 0 := fun e ↦ by
      have hc := congrArg Finset.card e; rw [T.card_singSet] at hc
      simp only [LRTemplate.c4_eq_union] at hc
      rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
        T.card_pSet (by omega), T.card_pSet (by omega)] at hc; omega
    have hne_ch0 : T.singSet s ≠ E.chainClass 0 := fun e ↦ by
      have hc := congrArg Finset.card e
      rw [T.card_singSet, E.chainClass_card (Nat.zero_le _)] at hc; simp at hc
    -- Since `{T.c4 0, E.chainClass 0}` is the split pair at `j₀`, `splitClass j₀` is balanced wrt
    -- every other class in `colorPartition j₀`!
    have hbal : IsBalancedWrt T.toGraph (E.chainClass 0) (T.singSet s) := by
      by_contra hnbal
      have hu : IsUnbalancedWrt T.toGraph (E.chainClass 0) (T.singSet s) :=
        (isBalancedWrt_or_isUnbalancedWrt
          (E.chainClass_nonempty (Nat.zero_le _)) _).resolve_left hnbal
      have hu1 : IsUnbalancedWrt T.toGraph (E.chainClass 0) (T.c4 0) :=
        isUnbalancedWrt_of_subsets (hchain0 ▸ subset_union_left)
          (hchain0 ▸ subset_union_right) (T.classDeg_P0_c4_zero ha2 hab hb).1
          (E.c4_all_consec_false hmax hell_pos).2.2.2 (by decide)
      have hu2 : IsUnbalancedWrt T.toGraph (E.chainClass 0) (E.chainClass 0) :=
        isUnbalancedWrt_of_subsets (hchain0 ▸ subset_union_left)
          (hchain0 ▸ subset_union_right) gp0_B gc41_B (by omega)
      have hch0_m : E.chainClass 0 ∈ colorPartition T.toGraph (E.q - T.ell) := by
        rw [hπ_j0]
        exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
          mem_image.2 ⟨0, mem_Iic.2 (Nat.zero_le _), rfl⟩
      exact not_three_unbalanced hT.isLR hj0_ge1 hj0_lt
        _hsp_B₀.mem_left hch0_m hs_mem _hsp_B₀.2.1 hne_c4.symm hne_ch0.symm
        (hCr_eq.symm ▸ hu1) (hCr_eq.symm ▸ hu2) (hCr_eq.symm ▸ hu)
    exact hT.sp_false_of_three_pairs_balanced hmax (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
      (hchain0 ▸ subset_union_left)
      (hchain0 ▸ subset_union_left.trans subset_union_right)
      (hchain0 ▸ subset_union_right.trans subset_union_right) hbal
  have hch0_mem : E.chainClass 0 ∈ colorPartition T.toGraph (E.q - T.ell) := by
    rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
      mem_image.2 ⟨0, mem_Iic.2 (Nat.zero_le _), rfl⟩
  cases hk_b : T.k22 (T.a - 1) (T.b + 1)
  · -- Solution II: `k22 (a - 1) (b + 1) = false`!
    have hi_a1 : T.intr (T.a - 1) = true := by
      cases b1 : T.intr (T.a - 1) <;> cases b0 : T.intr 0 <;>
        simp [hk_b, b1, b0] at heq_main ⊢
    have hi_0 : T.intr 0 = false := by
      cases b0 : T.intr 0 <;> simp [hk_b, hi_a1, b0] at heq_main ⊢
    have ha3 : 3 ≤ T.a := by
      by_contra hlt3
      have ha_2 : T.a = 2 := by omega
      rw [hi_a1] at heq_ab
      cases bb : T.intr (T.b + 1) <;> simp [ha_2, bb] at heq_ab
    have hi_b1 : T.intr (T.b + 1) = true := by
      cases bb : T.intr (T.b + 1) <;> simp [show T.a ≠ 2 by omega, hi_a1, bb] at heq_ab ⊢
    have hK_pos : 0 < E.lp + E.t := by omega
    by_cases hl1_t1 : T.ell = 1 ∧ E.t = 1 ∧ ∃ sq, E.singQ = some sq ∧ T.sp sq 2 = true
    · -- Layout 2:
      obtain ⟨hl1, ht1, sq, hsq, hsp_sq2⟩ := hl1_t1
      right; left
      have ha_3 : T.a = 3 := by omega
      have hc2 : E.c = 2 := by omega
      have hlp0 : E.lp = 0 := by omega
      have hc6_eq : T.c6 E.d E.c 0 = E.chainClass 0 := by
        simp [StandardEndData.chainClass_eq_ite, hlp0]
      obtain ⟨x₀, hx₀⟩ := T.pSet_nonempty (m := 0) (by omega)
      have hx₀_ch : x₀ ∈ E.chainClass 0 := hchain0 ▸ mem_union_left _ hx₀
      have hsp_sq_0 : T.sp sq 0 = true := by
        have h1 := (E.ht1_spec sq hsq).2.2.2.2.2.2.1
        rw [show E.d - 1 = 0 by omega, hc2] at h1
        exact h1.trans hsp_sq2
      have hspc0_1 : T.spCount 0 = 1 := by
        have f0 : univ.filter (fun s : Fin T.nS ↦ T.sp s 0) = {sq} :=
          eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, hsp_sq_0⟩, fun s hs ↦ by
            by_contra hne
            have := (hsp_singAtQ_f s (fun e ↦ hne (Option.some.inj (hsq.symm.trans e)).symm)).1
            rw [(mem_filter.1 hs).2] at this; cases this⟩
        simp only [LRTemplate.spCount_eq_card]; rw [f0, card_singleton]
      have hdeg_x0_4 : T.toGraph.degree x₀ = 4 := by
        rw [T.degree_of_mem_pSet ha2 hab hb (by omega) hx₀]
        simp only [LRTemplate.pairDegVal_eq_sum]
        simp [show 0 + 1 < T.nP by omega, hi_0,
          (T.k22Count_eq_zero_iff 0).2 (fun j ↦ (hT.k22_zero_at_zero hmax j).1), hspc0_1]
      exact ⟨hl1, ht1, ha_3, by rw [show T.nP - 1 = T.b + 1 by omega]; simpa [ha_3] using hk_b,
        hi_0, by simpa [ha_3] using hi_a1, by rw [show T.nP - 1 = T.b + 1 by omega]; exact hi_b1,
        ⟨sq, hsq, hsp_sq2⟩, fun x hx ↦
          (degree_eq_of_mem_colorPartition hj0_ge1 hch0_mem hx hx₀_ch).trans hdeg_x0_4⟩
    · -- Layout 4 (`deg(B₀) = 3`):
      right; right; right
      have hsp_sq2_f : T.ell = 1 → E.t = 1 → ∀ sq, E.singQ = some sq → T.sp sq 2 = false := by
        intro hl1 ht1 sq hsq
        cases b : T.sp sq 2
        · rfl
        · exact absurd ⟨hl1, ht1, sq, hsq, b⟩ hl1_t1
      have hsp_0_a1_zero : ∀ s : Fin T.nS, T.sp s 0 = false ∧ T.sp s (T.a - 1) = false := by
        intro s
        by_cases hsq_s : E.singQ = some s
        · have ht1 : E.t = 1 := (E.ht1_spec s hsq_s).1
          by_cases hl1 : T.ell = 1
          · have hsp2_f := hsp_sq2_f hl1 ht1 s hsq_s
            have ha_3 : T.a = 3 := by omega
            have hc2 : E.c = 2 := by omega
            have hsp0_f : T.sp s 0 = false := by
              simpa [show E.d - 1 =
                0 by omega, hc2, hsp2_f] using (E.ht1_spec s hsq_s).2.2.2.2.2.2.1
            exact ⟨hsp0_f, by simpa [ha_3] using hsp2_f⟩
          · have hchain_all : ∀ m ≤ E.lp + E.t,
                E.chainClass m ∈ colorPartition T.toGraph (E.q - T.ell) := by
              intro m hm; rw [hπ_j0]
              by_cases hml : m ≤ E.lp
              · exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
                  mem_image.2 ⟨m, mem_Iic.2 hml, rfl⟩
              · have hm_eq : m = E.lp + 1 := by omega
                subst hm_eq
                exact mem_union_right _ (by
                  simp [StandardEndData.chainClass_eq_ite, StandardEndData.mt_eq_cases,
                    show ¬ (E.lp + 1 ≤ E.lp) by omega, hsq_s])
            have g0 := (E.chainClass_end_non_singleton_zero hmax (by omega) ht1 hchain_all
              (hchain_all 0 (by omega))
              (fun y hy ↦ by
                have hy' : y ∈ T.pSet 0 ∪ T.c4 1 := hchain0 ▸ hy
                have hp0_q1 : T.pSet 0 ∈ colorPartition T.toGraph (E.q - 1) := by
                  rw [E.partition_q_pred]
                  exact mem_union_left _ <| mem_union_right _ <|
                    mem_image.2 ⟨0, mem_filter.2 ⟨mem_range.2 (by omega), Or.inl (by omega)⟩, rfl⟩
                have hc41_q1 : T.c4 1 ∈ colorPartition T.toGraph (E.q - 1) := by
                  rw [E.partition_q_pred]
                  exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
                    mem_union_right _ <| mem_image.2 ⟨1, mem_range.2 (by omega), rfl⟩
                rcases mem_union.1 hy' with hy0 | hy1
                · rw [eq_colorClass_of_mem hp0_q1 hy0, T.card_pSet (by omega)]
                · rw [eq_colorClass_of_mem hc41_q1 hy1]; simp only [LRTemplate.c4_eq_union]
                  rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
                    T.card_pSet (by omega), T.card_pSet (by omega)]; decide)
              (fun e ↦ by have := E.chainClass_inj (by omega) (by omega) e; omega)
              (fun e ↦ by have := E.chainClass_inj (by omega) (by omega) e; omega)).2
            have hend_eq : E.chainClass (E.lp + 1) = T.pSet (E.c - 1) ∪ T.singSet s := by
              simp [StandardEndData.chainClass_eq_ite, show ¬ (E.lp + 1 ≤ E.lp) by omega, hsq_s]
            rw [hend_eq] at g0
            have f_zero : ∀ u, u < T.nP → T.pSet u ⊆ E.chainClass 0 → T.sp s u = false := by
              intro u hu hsub
              obtain ⟨xu, hxu⟩ := T.pSet_nonempty hu
              have z := (classDeg_eq_some_iff.1 g0).2 xu (hsub hxu)
              rw [degInto_union (T.pSet_disjoint_singSet _ _),
                (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab hu s).1).2 xu hxu] at z
              cases b : T.sp s u <;> simp [b] at z ⊢
            exact ⟨f_zero 0 (by omega) (hchain0 ▸ subset_union_left),
              f_zero (T.a - 1) (by omega) (hchain0 ▸ subset_union_left.trans subset_union_right)⟩
        · exact ⟨(hsp_singAtQ_f s hsq_s).1, (hsp_singAtQ_f s hsq_s).2.1⟩
      exact ⟨hK_pos, ha3, rfl, hi_0, hi_a1, hi_b1,
        (T.spCount_eq_zero_iff 0).2 (fun s ↦ (hsp_0_a1_zero s).1),
        (T.spCount_eq_zero_iff (T.a - 1)).2 (fun s ↦ (hsp_0_a1_zero s).2),
        fun s hs ↦ (hsp_singAtQ_f s hs).2.2, hsp_sq2_f,
        fun x hx ↦ by
          obtain ⟨x₀, hx₀⟩ := T.pSet_nonempty (m := 0) (by omega)
          have hx₀_ch : x₀ ∈ E.chainClass 0 := hchain0 ▸ mem_union_left _ hx₀
          refine (degree_eq_of_mem_colorPartition hj0_ge1 hch0_mem hx hx₀_ch).trans ?_
          rw [T.degree_of_mem_pSet ha2 hab hb (by omega) hx₀]
          simp only [LRTemplate.pairDegVal_eq_sum]
          simp [show 0 + 1 < T.nP by omega, hi_0,
            (T.k22Count_eq_zero_iff 0).2 (fun j ↦ (hT.k22_zero_at_zero hmax j).1),
            (T.spCount_eq_zero_iff 0).2 (fun s ↦ (hsp_0_a1_zero s).1)]⟩
  · -- Solution I: `k22 (a - 1) (b + 1) = true`!
    have hi_a1 : T.intr (T.a - 1) = false := by
      cases b1 : T.intr (T.a - 1) <;> cases b0 : T.intr 0 <;>
        simp [hk_b, b1, b0] at heq_main ⊢
    have hi_0 : T.intr 0 = true := by
      cases b0 : T.intr 0 <;> simp [hk_b, hi_a1, b0] at heq_main ⊢
    obtain ⟨_, hsp_a1_f, _, _, hdeg_a1_4⟩ :=
      hT.interior_of_k22_eq_true hmax (by omega) (by omega) hk_b
    obtain ⟨x_a1, hx_a1⟩ := T.pSet_nonempty (m := T.a - 1) (by omega)
    have hdeg_ch4 : ∀ x ∈ E.chainClass 0, T.toGraph.degree x = 4 := fun x hx ↦
      (degree_eq_of_mem_colorPartition hj0_ge1 hch0_mem hx
        (hchain0 ▸ mem_union_right _ (mem_union_left _ hx_a1))).trans
        ((T.degree_of_mem_pSet ha2 hab hb (by omega) hx_a1).trans hdeg_a1_4)
    obtain ⟨x₀, hx₀⟩ := T.pSet_nonempty (m := 0) (by omega)
    have hspc0_0 : T.spCount 0 = 0 := by
      have hd0 := (hdeg_ch4 x₀ (hchain0 ▸ mem_union_left _ hx₀)).symm.trans
        (T.degree_of_mem_pSet ha2 hab hb (by omega) hx₀)
      simp only [LRTemplate.pairDegVal_eq_sum] at hd0
      simp [show 0 + 1 < T.nP by omega, hi_0,
        (T.k22Count_eq_zero_iff 0).2 (fun j ↦ (hT.k22_zero_at_zero hmax j).1)] at hd0
      omega
    by_cases ha_2 : T.a = 2
    · -- Layout 1 (`T.a = 2`):
      left
      have hl1 : T.ell = 1 := by omega
      have ht0 : E.t = 0 := by omega
      have hb1_eq : T.b + 1 = T.nP - 1 := by omega
      have hi_b1 : T.intr (T.nP - 1) = true := by
        rw [hi_a1] at heq_ab
        cases bb : T.intr (T.b + 1) <;> simp [ha_2, bb] at heq_ab
        exact hb1_eq ▸ bb
      have hspc_b1_0 : T.spCount (T.nP - 1) = 0 := by
        obtain ⟨xb, hxb⟩ := T.pSet_nonempty (m := T.nP - 1) (by omega)
        have hdb := (hdeg_ch4 xb (hchain0 ▸ mem_union_right _
          (mem_union_right _ (hb1_eq.symm ▸ hxb)))).symm.trans
          (T.degree_of_mem_pSet ha2 hab hb (by omega) hxb)
        have hkc_b1 : T.k22Count (T.nP - 1) = 1 := by
          have hk_rev : T.k22 (T.nP - 1) (T.a - 1) = true :=
            (T.k22_symm _ _).trans (hb1_eq ▸ hk_b)
          have := (T.one_le_k22Count_of_k22 hk_rev).1
          have := hT.k22Count_le_one hmax (T.nP - 1); omega
        simp only [LRTemplate.pairDegVal_eq_sum] at hdb
        simp [show 0 < T.nP - 1 by omega, show ¬ (T.nP - 1 + 1 < T.nP) by omega,
          show T.nP - 1 ≠ 0 by omega, show T.nP - 1 ≠ T.a by omega, show T.nP - 1 ≠ T.b by omega,
          hi_b1, hkc_b1] at hdb
        omega
      exact ⟨hl1, ht0, ha_2, by simpa [ha_2, hb1_eq] using hk_b, hi_0,
        by simpa [ha_2] using hi_a1, hi_b1, hspc0_0,
        by simpa [ha_2] using (T.spCount_eq_zero_iff _).2 hsp_a1_f, hspc_b1_0, hdeg_ch4⟩
    · -- Layout 3 (`3 ≤ T.a`):
      right; right; left
      have ha3 : 3 ≤ T.a := by omega
      have hK_pos : 0 < E.lp + E.t := by omega
      have hi_b1 : T.intr (T.b + 1) = false := by
        cases bb : T.intr (T.b + 1) <;> simp [ha_2, hi_a1, bb] at heq_ab ⊢
      have hsp_sq2_f : T.ell = 1 → E.t = 1 → ∀ sq, E.singQ = some sq → T.sp sq 2 = false := by
        intro hl1 ht1 sq _
        have ha_3 : T.a = 3 := by omega
        have := hsp_a1_f sq
        simpa [ha_3] using this
      exact ⟨hK_pos, ha3, rfl, hi_0, hi_a1, hi_b1, hspc0_0,
        (T.spCount_eq_zero_iff _).2 hsp_a1_f,
        fun s hs ↦ (hsp_singAtQ_f s hs).2.2, hsp_sq2_f, hdeg_ch4⟩


include hmax in
/-- **Lemma 5.8, Layout 2** (`main.tex:1232`, Figure 7b): `T.ell = 1`, `E.t = 1` (`T.a = 3`),
`sp sq 2 = true` is impossible (`U₁ ∪ M_1` is `4`-regular closed). -/
theorem StandardEndData.lem_d_eq_l_layout2 (hd : E.d = T.ell)
    (hsp_B₀ : IsSplitPair T.toGraph (E.q - T.ell) (T.c4 0) (E.chainClass 0))
    (hl1 : T.ell = 1) (ht1 : E.t = 1) (ha_3 : T.a = 3)
    (hk2n : T.k22 2 (T.nP - 1) = false) (hi0 : T.intr 0 = false) (hi2 : T.intr 2 = true)
    (hin : T.intr (T.nP - 1) = true) {sq : Fin T.nS} (hsq : E.singQ = some sq)
    (hsp_sq2 : T.sp sq 2 = true) (hdeg_B0 : ∀ x ∈ E.chainClass 0, T.toGraph.degree x = 4) :
    False := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt; have hbd := hT.hb_dist
  obtain ⟨hell_pos, hlp_eq, hc_eq, ha_eq, hj0_eq, hj0_ge1, hj0_lt, hchain0, _, hπ_j0⟩ :=
    E.d_eq_ell_setup hd
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  have hlp0 : E.lp = 0 := by omega
  have hspec := E.ht1_spec sq hsq
  let j₀ := E.q - T.ell
  let U₁ := T.c4 0 ∪ E.chainClass 0
  let M1 := T.pSet 1 ∪ T.singSet sq
  have hc60_eq : T.c6 E.d E.c 0 = E.chainClass 0 := by
    simp [StandardEndData.chainClass_eq_ite, hlp0]
  have gB0_M1 : classDeg T.toGraph (E.chainClass 0) M1 = some 2 := by
    have g := hspec.2.2.2.2.2.2.2.2.1
    rw [hc60_eq] at g
    simpa [show E.c - 1 = 1 by omega, show E.c = 2 by omega, hsp_sq2, M1] using g
  have gM1_B0 : classDeg T.toGraph M1 (E.chainClass 0) = some 4 := by
    have r := hspec.2.2.2.2.2.2.2.2.2.1
    rw [hc60_eq] at r
    simpa [show E.c - 1 = 1 by omega, show E.c = 2 by omega, hsp_sq2, M1] using r
  have hdeg_M1_4 : ∀ y ∈ M1, T.toGraph.degree y = 4 := fun y hy ↦ by
    have hd4 := (classDeg_eq_some_iff.1 gM1_B0).2 y hy
    have hle := degInto_le_degree (G := T.toGraph) (E.chainClass 0) y
    have h4 := hmax y; omega
  have hM1_j0 : M1 ∈ colorPartition T.toGraph j₀ := by
    rw [hπ_j0]; exact mem_union_right _ (by
      simp [StandardEndData.mt_eq_cases, hsq, show E.c - 1 = 1 by omega, M1])
  have hM1_ne_c4 : M1 ≠ T.c4 0 := fun e ↦ by
    have hc := congrArg Finset.card e
    rw [card_union_of_disjoint (T.pSet_disjoint_singSet _ _), T.card_pSet (by omega),
      T.card_singSet] at hc
    simp only [LRTemplate.c4_eq_union] at hc
    rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
      T.card_pSet (by omega), T.card_pSet (by omega)] at hc; omega
  have hM1_ne_B0 : M1 ≠ E.chainClass 0 := fun e ↦ by
    have hc := congrArg Finset.card e
    rw [card_union_of_disjoint (T.pSet_disjoint_singSet _ _), T.card_pSet (by omega),
      T.card_singSet, E.chainClass_card (Nat.zero_le _)] at hc; simp at hc
  have hc4_j0 : T.c4 0 ∈ colorPartition T.toGraph j₀ :=
    (mem_sdiff.1 (hsp_B₀.2.2 ▸ mem_insert_self _ _)).1
  have hj0_ge2_and_deg : 2 ≤ j₀ ∧ ∀ x ∈ U₁, T.toGraph.degree x = 4 := by
    rcases isSplitPair_dichotomy hT.isLR hj0_ge1 (by omega) hsp_B₀ with
      ⟨_, huniv, _⟩ | ⟨hge2, _, hsame⟩
    · exfalso
      have hm : (.inr sq : LRVertex T) ∈ U₁ := by rw [show U₁ = univ from huniv]; exact mem_univ _
      have hd1 : Disjoint M1 (T.c4 0) :=
        disjoint_of_mem_colorPartition hM1_j0 hc4_j0 hM1_ne_c4
      have hd2 : Disjoint M1 (E.chainClass 0) :=
        disjoint_of_mem_colorPartition hM1_j0 (by
          rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
            mem_image.2 ⟨0, mem_Iic.2 (Nat.zero_le _), rfl⟩) hM1_ne_B0
      exact Finset.disjoint_left.1 (disjoint_union_right.2 ⟨hd1, hd2⟩)
        (mem_union_right _ (mem_singleton_self _)) hm
    · obtain ⟨x₀, hx₀⟩ := T.pSet_nonempty (m := 0) (by omega)
      exact ⟨hge2, fun x hx ↦
        (hsame x hx x₀ (mem_union_right _ (hchain0 ▸ mem_union_left _ hx₀))).trans
          (hdeg_B0 x₀ (hchain0 ▸ mem_union_left _ hx₀))⟩
  obtain ⟨hj0_ge2, hdeg_U1⟩ := hj0_ge2_and_deg
  have hj1_lt : (j₀ - 1) + 1 < Fintype.card (LRVertex T) := by omega
  have hj1_add : (j₀ - 1) + 1 = j₀ := by omega
  obtain ⟨_, _, hdisj_c4B, hCr_j1, hπ_j1⟩ :=
    splitClass_eq_union_of_isSplitPair hT.isLR hj1_lt (by simpa [hj1_add] using hsp_B₀)
  rw [hj1_add] at hπ_j1
  have hU1_mem : U₁ ∈ colorPartition T.toGraph (j₀ - 1) := by
    rw [hπ_j1]; exact mem_insert_self _ _
  have hM1_mem_j1 : M1 ∈ colorPartition T.toGraph (j₀ - 1) := by
    rw [hπ_j1]; exact mem_insert_of_mem (mem_erase.2 ⟨hM1_ne_B0, mem_erase.2 ⟨hM1_ne_c4, hM1_j0⟩⟩)
  have hM1_ne_U1 : M1 ≠ U₁ := fun e ↦ by
    have hc := congrArg Finset.card e
    rw [card_union_of_disjoint (T.pSet_disjoint_singSet _ _), T.card_pSet (by omega),
      T.card_singSet, card_union_of_disjoint hdisj_c4B, E.chainClass_card (Nat.zero_le _)] at hc
    simp at hc
  have gc4_M1 : classDeg T.toGraph (T.c4 0) M1 = some 0 :=
    classDeg_symm_zero (nonempty_of_mem_colorPartition hc4_j0)
      (classDeg_eq_some_iff.2 ⟨(singleton_nonempty _).mono subset_union_right, fun y hy ↦
        (adj_mem_and_degInto_zero_of_degInto_eq_degree
          (((classDeg_eq_some_iff.1 gM1_B0).2 y hy).trans (hdeg_M1_4 y hy).symm)).2
          (T.c4 0) hdisj_c4B.symm⟩)
  have gB0_U1 : classDeg T.toGraph (E.chainClass 0) U₁ = some 2 := by
    have d1 : Disjoint (T.pSet 0) (T.pSet 2 ∪ T.pSet (T.nP - 1)) :=
      disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
    have d2 : Disjoint (T.pSet 2) (T.pSet (T.nP - 1)) := T.pSet_disjoint (by omega)
    have hB0_eq : E.chainClass 0 = T.pSet 0 ∪ (T.pSet 2 ∪ T.pSet (T.nP - 1)) := by
      rw [hchain0]; simp [LRTemplate.c4_eq_union, ha_3, show T.b + 1 = T.nP - 1 by omega]
    have g0 : classDeg T.toGraph (T.pSet 0) (E.chainClass 0) = some 0 := by
      rw [hB0_eq]
      have p02 := T.classDeg_pSet_k22 ha2 hab (i := 0) (j := 2)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have p0n := T.classDeg_pSet_k22 ha2 hab (i := 0) (j := T.nP - 1)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [(hT.k22_zero_at_zero hmax 2).1] at p02
      rw [(hT.k22_zero_at_zero hmax (T.nP - 1)).1] at p0n
      simpa [hi0] using classDeg_union_right d1 (T.classDeg_pSet_self ha2 hab (by omega))
        (classDeg_union_right d2 p02 p0n)
    have g2 : classDeg T.toGraph (T.pSet 2) (E.chainClass 0) = some 1 := by
      rw [hB0_eq]
      have p20 := T.classDeg_pSet_k22 ha2 hab (i := 2) (j := 0)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have p2n := T.classDeg_pSet_k22 ha2 hab (i := 2) (j := T.nP - 1)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [(hT.k22_zero_at_zero hmax 2).2] at p20; rw [hk2n] at p2n
      simpa [hi2] using classDeg_union_right d1 p20
        (classDeg_union_right d2 (T.classDeg_pSet_self ha2 hab (by omega)) p2n)
    have gn : classDeg T.toGraph (T.pSet (T.nP - 1)) (E.chainClass 0) = some 1 := by
      rw [hB0_eq]
      have pn0 := T.classDeg_pSet_k22 ha2 hab (i := T.nP - 1) (j := 0)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have pn2 := T.classDeg_pSet_k22 ha2 hab (i := T.nP - 1) (j := 2)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [(hT.k22_zero_at_zero hmax (T.nP - 1)).2] at pn0; rw [T.k22_symm, hk2n] at pn2
      simpa [hin] using classDeg_union_right d1 pn0
        (classDeg_union_right d2 pn2 (T.classDeg_pSet_self ha2 hab (by omega)))
    have g_p0_U1 : classDeg T.toGraph (T.pSet 0) U₁ = some 2 := by
      simpa using classDeg_union_right hdisj_c4B (T.classDeg_P0_c4_zero ha2 hab hb).1 g0
    have g_c41_U1 : classDeg T.toGraph (T.c4 1) U₁ = some 2 := by
      have g_c41_B0 : classDeg T.toGraph (T.c4 1) (E.chainClass 0) = some 1 := by
        simpa [LRTemplate.c4_eq_union, ha_3, show T.b + 1 =
          T.nP - 1 by omega] using classDeg_union_left g2 gn
      simpa using classDeg_union_right hdisj_c4B
        (E.c4_all_consec_false hmax hell_pos).2.2.2 g_c41_B0
    rw [hchain0]; exact classDeg_union_left g_p0_U1 g_c41_U1
  have hCr_j1' : splitClass hT.isLR (j₀ - 1) hj1_lt = T.c4 0 ∪ E.chainClass 0 := by
    convert hCr_j1 using 2; omega
  have hsub_j1 : T.c4 0 ⊆ splitClass hT.isLR (j₀ - 1) hj1_lt ∧
      E.chainClass 0 ⊆ splitClass hT.isLR (j₀ - 1) hj1_lt := by
    rw [hCr_j1']; exact ⟨subset_union_left, subset_union_right⟩
  have hu_M1 := isUnbalancedWrt_of_subsets hsub_j1.1 hsub_j1.2 gc4_M1 gB0_M1 (by decide)
  obtain ⟨B₁, hB₁_mem, hB₁_ne, _, hsp_j1, _, _⟩ :=
    exists_splitPair_partner hT.isLR (by omega : 0 < j₀ - 1) hj1_lt hM1_mem_j1 hu_M1
  obtain ⟨_, d_c4, fd_c4⟩ := isBalancedWrt_iff.1
    (isBalancedWrt_of_mem_succ (by simpa [hj1_add] using hsp_B₀.mem_left) hB₁_mem)
  obtain ⟨_, d_B0, fd_B0⟩ := isBalancedWrt_iff.1
    (isBalancedWrt_of_mem_succ (hj1_add.symm ▸ (by
      rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
        mem_image.2 ⟨0, mem_Iic.2 (Nat.zero_le _), rfl⟩ :
      E.chainClass 0 ∈ colorPartition T.toGraph j₀)) hB₁_mem)
  have heod := (equal_opposite_deg_diff hT.isLR (by omega : 0 < j₀ - 1) hj1_lt
    hsp_j1 (by simpa [hj1_add] using hsp_B₀) gc4_M1
    (classDeg_eq_some_iff.2 ⟨nonempty_of_mem_colorPartition hsp_B₀.mem_left, fd_c4⟩)
    gB0_M1 (classDeg_eq_some_iff.2 ⟨E.chainClass_nonempty (Nat.zero_le _), fd_B0⟩)).1
  -- `d_c4 = d_B0 + 2 ≥ 2`! Check every class in `colorPartition (j₀ - 1)`:
  have hB₁_eq_U1 : B₁ = U₁ := by
    have hB1' := hB₁_mem; rw [hπ_j1, mem_insert] at hB1'
    rcases hB1' with rfl | hBe
    · rfl
    · exfalso
      have hB0' := (mem_erase.1 (mem_erase.1 hBe).2).2
      rw [hπ_j0, hlp0, Iic_zero, image_singleton] at hB0'
      simp only [StandardEndData.mt_eq_cases, hsq, show E.c - 1 =
        1 by omega, mem_union, mem_singleton]
        at hB0'
      rcases hB0' with (((hSing | rfl) | rfl) | hMid) | rfl
      · obtain ⟨s, _, rfl⟩ := mem_image.1 hSing
        obtain ⟨xa, hxa⟩ := T.pSet_nonempty (m := 3) (by omega)
        have hle1 : degInto T.toGraph (T.singSet s) xa ≤ 1 := by
          have := (classDeg_eq_some_iff.1
            (T.classDeg_pSet_singSet ha2 hab (i := 3) (by omega) s).1).2 xa hxa
          cases b : T.sp s 3 <;> simp [b] at this <;> omega
        have hxa_c4 : xa ∈ T.c4 0 := mem_union_left _ (by rwa [ha_3])
        have := fd_c4 xa hxa_c4; omega
      · exact absurd rfl (mem_erase.1 (mem_erase.1 hBe).2).1
      · exact absurd rfl (mem_erase.1 hBe).1
      · by_cases hb2 : T.b = T.a + 2
        · simp only [hb2, ↓reduceIte, mem_singleton] at hMid; subst hMid
          obtain ⟨xa, hxa⟩ := T.pSet_nonempty (m := T.a) (by omega)
          have g1 := (classDeg_eq_some_iff.1
            (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl rfl))).2 xa hxa
          have := fd_c4 xa (mem_union_left _ hxa); omega
        · simp [hb2] at hMid
      · exact absurd rfl hB₁_ne
  subst hB₁_eq_U1
  have hd_B0_2 : d_B0 = 2 := by
    obtain ⟨x₀, hx₀⟩ := E.chainClass_nonempty (m := 0) (Nat.zero_le _)
    exact (fd_B0 x₀ hx₀).symm.trans ((classDeg_eq_some_iff.1 gB0_U1).2 x₀ hx₀)
  have hd_c4_4 : d_c4 = 4 := by omega
  have hdisj_U1M1 : Disjoint U₁ M1 :=
    disjoint_of_mem_colorPartition hU1_mem hM1_mem_j1 hM1_ne_U1.symm
  refine not_degInto_eq_const_of_isLongRefinement hT.isLR hT.hcard_gt1
    ⟨.inr sq, mem_union_right _ (mem_union_right _ (mem_singleton_self _))⟩ (S := U₁ ∪ M1) (d := 4)
    fun v hv ↦ ?_
  rcases mem_union.1 hv with hvu | hvm
  · rcases mem_union.1 hvu with hvc | hvb
    · refine ⟨?_, hdeg_U1 v (mem_union_left _ hvc)⟩
      rw [degInto_union hdisj_U1M1, fd_c4 v hvc, hd_c4_4,
        (classDeg_eq_some_iff.1 gc4_M1).2 v hvc]
    · refine ⟨?_, hdeg_B0 v hvb⟩
      rw [degInto_union hdisj_U1M1, (classDeg_eq_some_iff.1 gB0_U1).2 v hvb,
        (classDeg_eq_some_iff.1 gB0_M1).2 v hvb]
  · refine ⟨?_, hdeg_M1_4 v hvm⟩
    have h4 := (classDeg_eq_some_iff.1 gM1_B0).2 v hvm
    have hge : 4 ≤ degInto T.toGraph (U₁ ∪ M1) v := by
      have := degInto_mono (G := T.toGraph)
        (subset_union_right.trans subset_union_left : E.chainClass 0 ⊆ U₁ ∪ M1) v
      omega
    have hle := (degInto_le_degree (U₁ ∪ M1) v).trans (hdeg_M1_4 v hvm).le
    omega

end DEqLPart1

end Papers.arxiv_2510_20802
