module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chih-Cheng Rex Yuan, Bow-Yaw Wang,
   "SAT-Solving the Poset Cover Problem", arXiv:2505.04013, https://arxiv.org/abs/2505.04013.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_04013/README.md.
-/

public import Papers.arxiv_2505_04013.SwapGraph

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Quotient

/-!
# Swap-Graph Connectivity, Poset Language Characterizations, and Component Decomposition

This module formalizes Appendix Theorem 2 (`theorem:connected`, `main.tex:512-515`), Appendix
Corollaries 1 and 2 (`corollary:final`, `main.tex:517-524`), the Section 4 single-poset special
case (`main.tex:426-430`), the moat-isolation property powering Proposition 1 (`main.tex:392-397`),
and the Section 3.3.4 divide-and-conquer decomposition (`main.tex:423-424`) of Chih-Cheng Rex Yuan
and Bow-Yaw Wang, *"SAT-Solving the Poset Cover Problem"* (`arXiv:2505.04013`).

## Main results

- `Papers.arxiv_2505_04013.swapGraph_lang_connected`: `G(L(P))` is connected
  (`theorem:connected`).
- `Papers.arxiv_2505_04013.swapGraph_lang_connected_by_minSwapSeq`: Appendix Theorem 2
  (`theorem:connected`, `main.tex:512-515`): `G(L(P))` is connected and its shortest walks between
  any `L, L' ∈ L(P)` are precisely all minimal swapping sequences from `L` to `L'`.
- `Papers.arxiv_2505_04013.lang_interPoset_eq_iff`: Appendix Corollary 2 (`corollary:final`,
  `main.tex:521-524`).
- `Papers.arxiv_2505_04013.exists_poset_lang_eq_iff_minSwapSeq_closed`: Appendix Corollary 1
  (`main.tex:517-519`).
- `Papers.arxiv_2505_04013.isMinPosetCover_singleton_interPoset`: Section 4 single-poset
  special case (`main.tex:426-430`).
- `Papers.arxiv_2505_04013.lang_subset_of_moat_disjoint_of_inter_nonempty`: moat-isolation
  lemma used in Proposition 1.
- `Papers.arxiv_2505_04013.minCoverCard_eq_sum_components`: Section 3.3.4 divide-and-conquer
  additivity across connected components of `G(Υ)`.
-/

public section

universe u

namespace Papers.arxiv_2505_04013

/-! ### Appendix Theorem 2 (`theorem:connected`) -/

section ConnectedTheorem

variable {Ω : Type u}

/-- `G(L(P))` is connected for every poset `P` on a finite universe `Ω`
(Appendix Theorem 2, `theorem:connected`, `main.tex:512-515`). -/
theorem swapGraph_lang_connected [Finite Ω] (P : Poset Ω) :
    (swapGraph (lang P)).Connected := by
  have : Fintype Ω := Fintype.ofFinite Ω
  have hne : Nonempty (lang P) := let ⟨L₀, hL₀⟩ := lang_nonempty P; ⟨⟨L₀, hL₀⟩⟩
  refine SimpleGraph.Connected.mk fun ⟨L, hL⟩ ⟨L', hL'⟩ ↦ ?_
  obtain ⟨w, _⟩ := exists_walk_swapGraph_lang_length_eq_invCount hL hL'
  exact ⟨w⟩

/-- Lift a swapping sequence lying entirely in `lang P` to a walk in `swapGraph (lang P)`. -/
theorem exists_walk_swapGraph_lang_of_isSwapSeq {P : Poset Ω} {L L' : LinearPoset Ω}
    (hL : L ∈ lang P) (hL' : L' ∈ lang P) {π : List (LinearPoset Ω)}
    (hseq : IsSwapSeq L L' π) (hmem : ∀ L'' ∈ π, L'' ∈ lang P) :
    ∃ w : (swapGraph (lang P)).Walk ⟨L, hL⟩ ⟨L', hL'⟩,
      w.support.map Subtype.val = π ∧ w.length + 1 = π.length := by
  rw [isSwapSeq_iff] at hseq
  rcases hseq with ⟨hhead, hlast, hchain⟩
  induction π generalizing L with
  | nil => simp at hhead
  | cons a t ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      exact ⟨SimpleGraph.Walk.nil, rfl, rfl⟩
    | cons b t' =>
      have hb : b ∈ lang P := hmem b (List.mem_cons_of_mem a List.mem_cons_self)
      have hadj : (swapGraph (lang P)).Adj ⟨a, hL⟩ ⟨b, hb⟩ :=
        (swapGraph_adj ⟨a, hL⟩ ⟨b, hb⟩).mpr (List.IsChain.rel hchain)
      have htail : List.IsChain SwapAdj (b :: t') := List.IsChain.tail hchain
      have hlast' : (b :: t').getLast? = some L' := by
        simpa only [List.getLast?_cons_cons] using hlast
      have hmem' : ∀ L'' ∈ b :: t', L'' ∈ lang P := fun L'' h ↦ hmem L'' (List.mem_cons_of_mem a h)
      obtain ⟨w', hw'sup, hw'len⟩ := ih hb hmem' rfl hlast' htail
      refine ⟨SimpleGraph.Walk.cons hadj w', ?_, ?_⟩
      · rw [SimpleGraph.Walk.support_cons, List.map_cons, hw'sup]
      · simp only [SimpleGraph.Walk.length_cons, List.length_cons] at hw'len ⊢
        omega

/-- **Appendix Theorem 2** (`theorem:connected`, `main.tex:512-515`):
For a poset `P` on a finite universe `Ω`, `G(L(P))` is connected, and for any `L, L' ∈ L(P)`,
a list `π` of linear posets is the vertex sequence of a shortest walk from `L` to `L'` in
`G(L(P))` if and only if `π` is a minimal swapping sequence from `L` to `L'`. -/
theorem swapGraph_lang_connected_by_minSwapSeq [Fintype Ω] (P : Poset Ω) :
    (swapGraph (lang P)).Connected ∧
    ∀ {L L' : LinearPoset Ω} (hL : L ∈ lang P) (hL' : L' ∈ lang P) (π : List (LinearPoset Ω)),
      (∃ w : (swapGraph (lang P)).Walk ⟨L, hL⟩ ⟨L', hL'⟩,
        w.length = (swapGraph (lang P)).dist ⟨L, hL⟩ ⟨L', hL'⟩ ∧
        w.support.map Subtype.val = π) ↔
      IsMinSwapSeq L L' π := by
  refine ⟨swapGraph_lang_connected P, ?_⟩
  intro L L' hL hL' π
  constructor
  · rintro ⟨w, hwdist, rfl⟩
    let f : swapGraph (lang P) →g fullSwapGraph Ω :=
      ⟨Subtype.val, fun h ↦ (fullSwapGraph_adj _ _).mpr ((swapGraph_adj _ _).mp h)⟩
    have hmap : w.support.map Subtype.val = (w.map f).support :=
      (SimpleGraph.Walk.support_map f w).symm
    rw [hmap, isMinSwapSeq_iff]
    refine ⟨isSwapSeq_support (w.map f), ?_⟩
    rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_map, hwdist,
      swapGraph_lang_dist_eq_invCount hL hL']
  · intro hmin
    have hPL : LinearExt P L := (mem_lang_iff P L).mp hL
    have hPL' : LinearExt P L' := (mem_lang_iff P L').mp hL'
    have hmem : ∀ L'' ∈ π, L'' ∈ lang P := fun L'' h ↦
      (mem_lang_iff P L'').mpr (linearExt_of_mem_minSwapSeq hPL hPL' hmin L'' h)
    have hmin' := (isMinSwapSeq_iff L L' π).mp hmin
    obtain ⟨w, hwsup, hwlen⟩ := exists_walk_swapGraph_lang_of_isSwapSeq hL hL' hmin'.1 hmem
    refine ⟨w, ?_, hwsup⟩
    rw [swapGraph_lang_dist_eq_invCount hL hL']
    have hπlen : π.length = invCount L L' + 1 := hmin'.2
    omega

end ConnectedTheorem

/-! ### Appendix Corollaries 1 & 2 (`corollary:final`) and Section 4 Special Case -/

section Corollaries

variable {Ω : Type u}

/-- **Appendix Corollary 2** (`corollary:final`, `main.tex:521-524`):
For a nonempty set `Υ` of linear posets on a finite universe `Ω`, let `P = interPoset Υ hΥ`
(`≤_P = ⋂_{L ∈ Υ} ≤_L`). Then `L(P) = Υ` if and only if for every `L ∈ Υ` and `x, y ∈ Ω` with
`x ≺_L y` and `x ∥_P y`, we have `L[x, y] ∈ Υ`. -/
theorem lang_interPoset_eq_iff [Finite Ω] {Υ : Set (LinearPoset Ω)} (hΥ : Υ.Nonempty) :
    lang (interPoset Υ hΥ) = Υ ↔
      ∀ L ∈ Υ, ∀ x y : Ω, L.covered x y → (interPoset Υ hΥ).incomp x y → swapFn L x y ∈ Υ := by
  let P := interPoset Υ hΥ
  constructor
  · intro heq L hL x y hcov hinc
    rw [← heq] at hL ⊢
    exact (mem_lang_iff P _).mpr (linearExt_swapFn ((mem_lang_iff P L).mp hL) hinc hcov)
  · intro hclosed
    apply Set.Subset.antisymm _ (subset_lang_interPoset hΥ)
    intro L hL
    have hsub : Υ ⊆ lang P := subset_lang_interPoset hΥ
    obtain ⟨L₀, hL₀⟩ := hΥ
    have hL₀P : L₀ ∈ lang P := hsub hL₀
    have hconn : (swapGraph (lang P)).Connected := swapGraph_lang_connected P
    obtain ⟨w⟩ := hconn ⟨L₀, hL₀P⟩ ⟨L, hL⟩
    suffices hwalk : ∀ {u v : lang P} (p : (swapGraph (lang P)).Walk u v), u.1 ∈ Υ → v.1 ∈ Υ by
      exact hwalk w hL₀
    intro u v p hu
    induction p with
    | nil => exact hu
    | @cons a b c hadj q ih =>
      apply ih
      have hadj' : SwapAdj a.1 b.1 := (swapGraph_adj a b).mp hadj
      obtain ⟨x, y, hswap, hcov, _⟩ := hadj'.exists_covered
      have hinc : P.incomp x y := by
        have haP : LinearExt P a.1 := (mem_lang_iff P a.1).mp a.2
        have hbP : LinearExt P b.1 := (mem_lang_iff P b.1).mp b.2
        refine Poset.incomp.mk (fun hP ↦ ?_) (fun hP ↦ ?_)
        · exact hswap.not_le_and_le ⟨haP.le hP, hbP.le hP⟩
        · exact (a.1.lt_iff_le_not_ge.mp hcov.lt).2 (haP.le hP)
      have hbeq : b.1 = swapFn a.1 x y := eq_swapFn_of_swapAt hswap
      rw [hbeq]
      exact hclosed a.1 hu x y hcov hinc

/-- **Appendix Corollary 1** (`main.tex:517-519`):
For a nonempty set `Υ` of linear posets on a finite universe `Ω`, there exists a poset `P` with
`L(P) = Υ` if and only if for all `L, L' ∈ Υ` and every minimal swapping sequence `π` from `L` to
`L'`, every `L'' ∈ π` belongs to `Υ`. -/
theorem exists_poset_lang_eq_iff_minSwapSeq_closed [Fintype Ω] {Υ : Set (LinearPoset Ω)}
    (hΥ : Υ.Nonempty) :
    (∃ P : Poset Ω, lang P = Υ) ↔
      ∀ L ∈ Υ, ∀ L' ∈ Υ, ∀ π : List (LinearPoset Ω), IsMinSwapSeq L L' π → ∀ L'' ∈ π, L'' ∈ Υ := by
  constructor
  · rintro ⟨P, rfl⟩ L hL L' hL' π hmin L'' hmem
    exact (mem_lang_iff P L'').mpr
      (linearExt_of_mem_minSwapSeq ((mem_lang_iff P L).mp hL) ((mem_lang_iff P L').mp hL')
        hmin L'' hmem)
  · intro hclosed
    refine ⟨interPoset Υ hΥ, (lang_interPoset_eq_iff hΥ).mpr fun L hL x y hcov hinc ↦ ?_⟩
    have hnotP : ¬ (interPoset Υ hΥ).le x y := hinc.not_le
    rw [interPoset_le_iff] at hnotP
    push Not at hnotP
    obtain ⟨L', hL', hnotle'⟩ := hnotP
    have hyx' : L'.lt y x := L'.not_le_iff_lt.mp hnotle'
    let L₁ : LinearPoset Ω := swapFn L x y
    have hswap : SwapAt x y L L₁ := swapAt_swapFn hcov
    have hdec : invCount L₁ L' + 1 = invCount L L' := invCount_swap_dec hswap hcov.lt hyx'
    obtain ⟨π₁, hmin₁⟩ := exists_isMinSwapSeq L₁ L'
    rw [isMinSwapSeq_iff, isSwapSeq_iff] at hmin₁
    rcases hmin₁ with ⟨⟨hhead₁, hlast₁, hchain₁⟩, hlen₁⟩
    have hseq : IsSwapSeq L L' (L :: π₁) := by
      rw [isSwapSeq_iff]
      refine ⟨rfl, ?_, ?_⟩
      · cases hπ₁ : π₁ with
        | nil =>
          rw [hπ₁] at hhead₁
          simp at hhead₁
        | cons b t =>
          rw [hπ₁] at hlast₁
          simpa only [List.getLast?_cons_cons] using hlast₁
      · cases hπ₁ : π₁ with
        | nil =>
          rw [hπ₁] at hhead₁
          simp at hhead₁
        | cons b t =>
          rw [hπ₁] at hhead₁ hchain₁
          simp only [List.head?_cons, Option.some.injEq] at hhead₁
          subst hhead₁
          exact List.IsChain.cons_cons (swapAdj_swapFn hcov) hchain₁
    have hmin : IsMinSwapSeq L L' (L :: π₁) := by
      rw [isMinSwapSeq_iff]
      refine ⟨hseq, ?_⟩
      simp only [List.length_cons, hlen₁]
      omega
    have hL₁_mem : L₁ ∈ L :: π₁ := by
      cases hπ₁ : π₁ with
      | nil =>
        rw [hπ₁] at hhead₁
        simp at hhead₁
      | cons b t =>
        rw [hπ₁] at hhead₁
        simp only [List.head?_cons, Option.some.injEq] at hhead₁
        subst hhead₁
        exact List.mem_cons_of_mem L List.mem_cons_self
    exact hclosed L hL L' hL' (L :: π₁) hmin L₁ hL₁_mem

/-- **Section 4 Special Case** (`main.tex:426-430`):
If a nonempty set `Υ` of linear posets satisfies the single-poset swap-closure criterion of
Corollary 2, then `{interPoset Υ hΥ}` is a minimum poset cover of `Υ` (and `minCoverCard Υ = 1`). -/
theorem isMinPosetCover_singleton_interPoset [Finite Ω] {Υ : Set (LinearPoset Ω)}
    (hΥ : Υ.Nonempty)
    (hclosed : ∀ L ∈ Υ, ∀ x y : Ω, L.covered x y → (interPoset Υ hΥ).incomp x y →
      swapFn L x y ∈ Υ) :
    IsMinPosetCover Υ ({interPoset Υ hΥ} : Finset (Poset Ω)) ∧ minCoverCard Υ = 1 := by
  have hlang : lang (interPoset Υ hΥ) = Υ := (lang_interPoset_eq_iff hΥ).mpr hclosed
  have hcov : IsPosetCover Υ (({interPoset Υ hΥ} : Finset (Poset Ω)) : Set (Poset Ω)) := by
    rw [isPosetCover_iff]
    ext L
    simp only [Finset.coe_singleton, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop,
      exists_eq_left, hlang]
  have hmin : IsMinPosetCover Υ ({interPoset Υ hΥ} : Finset (Poset Ω)) := by
    rw [isMinPosetCover_iff]
    refine ⟨hcov, fun C' hcov' ↦ ?_⟩
    have hle := minCoverCard_le_card hcov'
    have hpos0 := minCoverCard_pos_of_nonempty hΥ
    simp only [Finset.card_singleton]
    omega
  exact ⟨hmin, hmin.card_eq.symm.trans (Finset.card_singleton _)⟩

end Corollaries

/-! ### Moat Isolation and Section 3.3.4 Divide-and-Conquer Decomposition -/

section MoatAndComponents

variable {Ω : Type u}

/-- **Moat isolation lemma** (core step of Proposition 1, `main.tex:392-397`):
If `P` has at least one linear extension in `Υ` and no linear extension in `moat Υ`, then
every linear extension of `P` belongs to `Υ` (`L(P) ⊆ Υ`). -/
theorem lang_subset_of_moat_disjoint_of_inter_nonempty [Finite Ω] {Υ : Set (LinearPoset Ω)}
    {P : Poset Ω} (hinter : (lang P ∩ Υ).Nonempty)
    (hmoat : ∀ L ∈ moat Υ, ¬ LinearExt P L) :
    lang P ⊆ Υ := by
  obtain ⟨L₀, hL₀P, hL₀Υ⟩ := hinter
  intro L hLP
  obtain ⟨w⟩ := swapGraph_lang_connected P ⟨L₀, hL₀P⟩ ⟨L, hLP⟩
  suffices hwalk : ∀ {u v : lang P} (p : (swapGraph (lang P)).Walk u v), u.1 ∈ Υ → v.1 ∈ Υ by
    exact hwalk w hL₀Υ
  intro u v p hu
  induction p with
  | nil => exact hu
  | @cons a b c hadj q ih =>
    apply ih
    by_contra hbnot
    have hadj' : SwapAdj a.1 b.1 := (swapGraph_adj a b).mp hadj
    have hbmoat : b.1 ∈ moat Υ := (mem_moat_iff Υ b.1).mpr ⟨hbnot, a.1, hu, hadj'⟩
    exact hmoat b.1 hbmoat ((mem_lang_iff P b.1).mp b.2)

/-- The set of linear posets belonging to a connected component `c` of `G(Υ)`. -/
def compSet (Υ : Set (LinearPoset Ω)) (c : (swapGraph Υ).ConnectedComponent) :
    Set (LinearPoset Ω) :=
  Subtype.val '' c.supp

/-- Membership characterization for `compSet Υ c`. -/
theorem mem_compSet_iff {Υ : Set (LinearPoset Ω)} (c : (swapGraph Υ).ConnectedComponent)
    (L : LinearPoset Ω) :
    L ∈ compSet Υ c ↔ ∃ hL : L ∈ Υ, (swapGraph Υ).connectedComponentMk ⟨L, hL⟩ = c := by
  simp only [compSet, Set.mem_image, SimpleGraph.ConnectedComponent.mem_supp_iff, Subtype.exists,
    exists_and_right]
  constructor
  · rintro ⟨x, ⟨hx, hmk⟩, rfl⟩
    exact ⟨hx, hmk⟩
  · rintro ⟨hL, hmk⟩
    exact ⟨L, ⟨hL, hmk⟩, rfl⟩

/-- Every `compSet Υ c` is a subset of `Υ`. -/
theorem compSet_subset {Υ : Set (LinearPoset Ω)} (c : (swapGraph Υ).ConnectedComponent) :
    compSet Υ c ⊆ Υ := by
  intro L hL
  exact ((mem_compSet_iff c L).mp hL).1

/-- Distinct connected components have disjoint `compSet`s. -/
theorem disjoint_compSet {Υ : Set (LinearPoset Ω)}
    {c₁ c₂ : (swapGraph Υ).ConnectedComponent} (hne : c₁ ≠ c₂) :
    Disjoint (compSet Υ c₁) (compSet Υ c₂) := by
  rw [Set.disjoint_left]
  intro L h1 h2
  obtain ⟨_, hc1⟩ := (mem_compSet_iff c₁ L).mp h1
  obtain ⟨_, hc2⟩ := (mem_compSet_iff c₂ L).mp h2
  exact hne (hc1.symm.trans hc2)

/-- The union of `compSet Υ c` over all connected components `c` of `G(Υ)` equals `Υ`. -/
theorem iUnion_compSet (Υ : Set (LinearPoset Ω)) :
    (⋃ c : (swapGraph Υ).ConnectedComponent, compSet Υ c) = Υ := by
  ext L
  simp only [Set.mem_iUnion, mem_compSet_iff]
  exact ⟨fun ⟨_, hL, _⟩ ↦ hL, fun hL ↦ ⟨(swapGraph Υ).connectedComponentMk ⟨L, hL⟩, hL, rfl⟩⟩

/-- Every `compSet Υ c` is nonempty. -/
theorem compSet_nonempty {Υ : Set (LinearPoset Ω)} (c : (swapGraph Υ).ConnectedComponent) :
    (compSet Υ c).Nonempty := by
  obtain ⟨u, hu⟩ := c.nonempty_supp
  exact ⟨u.1, u, hu, rfl⟩

/-- The type of connected components of `swapGraph Υ` is finite when `Ω` is finite. -/
theorem finite_connectedComponent_swapGraph [Finite Ω] (Υ : Set (LinearPoset Ω)) :
    Finite (swapGraph Υ).ConnectedComponent :=
  Finite.of_surjective (swapGraph Υ).connectedComponentMk fun c ↦
    let ⟨u, hu⟩ := c.nonempty_supp
    ⟨u, hu⟩

/-- Because `G(L(P))` is connected, any poset `P` with `L(P) ⊆ Υ` has its entire language
contained in a unique connected component of `G(Υ)` (Section 3.3.4, `main.tex:423-424`). -/
theorem existsUnique_compSet_of_lang_subset [Finite Ω] {Υ : Set (LinearPoset Ω)} {P : Poset Ω}
    (hsub : lang P ⊆ Υ) :
    ∃! c : (swapGraph Υ).ConnectedComponent, lang P ⊆ compSet Υ c := by
  obtain ⟨L₀, hL₀P⟩ := lang_nonempty P
  let c₀ : (swapGraph Υ).ConnectedComponent := (swapGraph Υ).connectedComponentMk ⟨L₀, hsub hL₀P⟩
  refine ⟨c₀, ?_, ?_⟩
  · intro L hLP
    rw [mem_compSet_iff]
    refine ⟨hsub hLP, ?_⟩
    obtain ⟨w⟩ := swapGraph_lang_connected P ⟨L₀, hL₀P⟩ ⟨L, hLP⟩
    let f : swapGraph (lang P) →g swapGraph Υ :=
      ⟨fun u ↦ ⟨u.1, hsub u.2⟩, fun {a b} h ↦
        (swapGraph_adj ⟨a.1, hsub a.2⟩ ⟨b.1, hsub b.2⟩).mpr ((swapGraph_adj a b).mp h)⟩
    have hreach : (swapGraph Υ).Reachable ⟨L₀, hsub hL₀P⟩ ⟨L, hsub hLP⟩ := ⟨w.map f⟩
    exact SimpleGraph.ConnectedComponent.eq.mpr hreach.symm
  · intro c hc
    have hmem : L₀ ∈ compSet Υ c := hc hL₀P
    obtain ⟨_, hmk⟩ := (mem_compSet_iff c L₀).mp hmem
    exact hmk.symm

/-- **Section 3.3.4 Divide-and-Conquer Decomposition** (`main.tex:423-424`):
The minimum poset cover cardinality of `Υ` equals the sum of the minimum poset cover cardinalities
of the connected components of its swap graph `G(Υ)`. -/
theorem minCoverCard_eq_sum_components [Finite Ω] (Υ : Set (LinearPoset Ω))
    [Fintype (swapGraph Υ).ConnectedComponent] :
    minCoverCard Υ =
      ∑ c : (swapGraph Υ).ConnectedComponent, minCoverCard (compSet Υ c) := by
  classical
  have hge : ∑ c : (swapGraph Υ).ConnectedComponent, minCoverCard (compSet Υ c) ≤
      minCoverCard Υ := by
    obtain ⟨C, hcard, hcov⟩ := exists_posetCover_card_eq_minCoverCard Υ
    rw [isPosetCover_iff] at hcov
    let piece (c : (swapGraph Υ).ConnectedComponent) : Finset (Poset Ω) :=
      C.filter (fun P ↦ lang P ⊆ compSet Υ c)
    have hpiece_cov : ∀ c : (swapGraph Υ).ConnectedComponent,
        IsPosetCover (compSet Υ c) (piece c : Set (Poset Ω)) := by
      intro c
      rw [isPosetCover_iff]
      ext L
      simp only [piece, Set.mem_iUnion, Finset.mem_coe, Finset.mem_filter, exists_prop]
      constructor
      · rintro ⟨P, ⟨_, hsub⟩, hLP⟩
        exact hsub hLP
      · intro hLc
        have hLΥ : L ∈ Υ := compSet_subset c hLc
        have hmem : L ∈ ⋃ P ∈ (C : Set (Poset Ω)), lang P := hcov.symm ▸ hLΥ
        simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop] at hmem
        obtain ⟨P, hPC, hLP⟩ := hmem
        have hPsub : lang P ⊆ Υ := by
          intro L' hL'
          rw [← hcov]
          exact Set.mem_biUnion hPC hL'
        obtain ⟨c', hc', _⟩ := existsUnique_compSet_of_lang_subset hPsub
        have hceq : c' = c := by
          by_contra hne
          exact Set.disjoint_left.mp (disjoint_compSet hne) (hc' hLP) hLc
        subst hceq
        exact ⟨P, ⟨hPC, hc'⟩, hLP⟩
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (swapGraph Υ).ConnectedComponent)
        piece := by
      intro c₁ _ c₂ _ hne
      change Disjoint (piece c₁) (piece c₂)
      rw [Finset.disjoint_left]
      intro P hP1 hP2
      simp only [piece, Finset.mem_filter] at hP1 hP2
      obtain ⟨L₀, hL₀⟩ := lang_nonempty P
      exact Set.disjoint_left.mp (disjoint_compSet hne) (hP1.2 hL₀) (hP2.2 hL₀)
    have hsub_union : Finset.biUnion Finset.univ piece ⊆ C := by
      intro P hP
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, piece, Finset.mem_filter] at hP
      exact hP.choose_spec.1
    calc
      ∑ c : (swapGraph Υ).ConnectedComponent, minCoverCard (compSet Υ c)
          ≤ ∑ c : (swapGraph Υ).ConnectedComponent, (piece c).card :=
            Finset.sum_le_sum fun c _ ↦ minCoverCard_le_card (hpiece_cov c)
      _ = (Finset.biUnion Finset.univ piece).card :=
            (Finset.card_biUnion hdisj).symm
      _ ≤ C.card := Finset.card_le_card hsub_union
      _ = minCoverCard Υ := hcard
  have hle : minCoverCard Υ ≤
      ∑ c : (swapGraph Υ).ConnectedComponent, minCoverCard (compSet Υ c) := by
    let opt (c : (swapGraph Υ).ConnectedComponent) : Finset (Poset Ω) :=
      (exists_posetCover_card_eq_minCoverCard (compSet Υ c)).choose
    have hopt_card : ∀ c, (opt c).card = minCoverCard (compSet Υ c) := fun c ↦
      (exists_posetCover_card_eq_minCoverCard (compSet Υ c)).choose_spec.1
    have hopt_cov : ∀ c, IsPosetCover (compSet Υ c) (opt c : Set (Poset Ω)) := fun c ↦
      (exists_posetCover_card_eq_minCoverCard (compSet Υ c)).choose_spec.2
    let C : Finset (Poset Ω) := Finset.univ.biUnion opt
    have hCcov : IsPosetCover Υ (C : Set (Poset Ω)) := by
      rw [isPosetCover_iff]
      ext L
      simp only [C, Set.mem_iUnion, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ,
        true_and, exists_prop]
      constructor
      · rintro ⟨P, ⟨c, hPc⟩, hLP⟩
        have hLc : L ∈ compSet Υ c := by
          rw [← (isPosetCover_iff _ _).mp (hopt_cov c)]
          exact Set.mem_biUnion hPc hLP
        exact compSet_subset c hLc
      · intro hLΥ
        let c := (swapGraph Υ).connectedComponentMk ⟨L, hLΥ⟩
        have hLc : L ∈ compSet Υ c := (mem_compSet_iff c L).mpr ⟨hLΥ, rfl⟩
        have hmem : L ∈ ⋃ P ∈ (opt c : Set (Poset Ω)), lang P :=
          ((isPosetCover_iff _ _).mp (hopt_cov c)).symm ▸ hLc
        simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop] at hmem
        obtain ⟨P, hPc, hLP⟩ := hmem
        exact ⟨P, ⟨c, hPc⟩, hLP⟩
    calc
      minCoverCard Υ ≤ C.card := minCoverCard_le_card hCcov
      _ ≤ ∑ c : (swapGraph Υ).ConnectedComponent, (opt c).card := Finset.card_biUnion_le
      _ = ∑ c : (swapGraph Υ).ConnectedComponent, minCoverCard (compSet Υ c) := by
            simp only [hopt_card]
  exact le_antisymm hle hge

end MoatAndComponents

end Papers.arxiv_2505_04013
