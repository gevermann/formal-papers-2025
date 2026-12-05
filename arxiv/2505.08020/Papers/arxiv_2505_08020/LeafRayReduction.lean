module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Wouter Cames van Batenburg,
   Daniel W. Cranston, Jan van den Heuvel, Ross J. Kang, "Reconfiguration of List Colourings",
   arXiv:2505.08020, https://arxiv.org/abs/2505.08020. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Kempe.RubinBlock
public import Papers.arxiv_2505_08020.LeafRayBase

import Mathlib.Data.Finset.Card

/-!
# All-`K_2`-Endblocks Reduction (`LeafRayReduction`)

Formalizes the remaining cases (Subcases A2 and B2) and the main inductive step
`all_endblocks_K2_step` for graphs whose endblocks are all `K_2` (lines 1356-1402 of
`arXiv-version.tex`), establishing reconfiguration of unfrozen
`+1`-list colourings in at most `10 * |V|^2` steps under standard Lean axioms only.

## Main declarations

- `all_endblocks_K2_step`: inductive reduction step when `G` is connected, has maximum degree
  `≥ 3`, has a cut-vertex, and every endblock of `G` is `K_2`, yielding a recolouring sequence of
  length at most `10 * Fintype.card V ^ 2`.

## Source correspondence

Corresponds to `arXiv:2505.08020` (`arXiv-version.tex`,
Section `\label{general-sec}`, lines 1356-1402).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_08020

open SimpleGraph Finset

variable {V α : Type*}

section Helpers

private lemma append_length_sub_one {β : Type*} {s₁ s₂ : List β}
    (h₁ : s₁ ≠ []) (h₂ : s₂ ≠ []) :
    (s₁ ++ s₂.tail).length - 1 = (s₁.length - 1) + (s₂.length - 1) := by
  cases s₁ with
  | nil => exact absurd rfl h₁
  | cons _ t₁ =>
    cases s₂ with
    | nil => exact absurd rfl h₂
    | cons _ t₂ => simp

private lemma arith_keyLemma {n : ℕ} (hn : 4 ≤ n) :
    (3 * n ^ 2 + 5 * n) / 2 ≤ 10 * n ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hdiv : 2 * ((3 * (4 + k) ^ 2 + 5 * (4 + k)) / 2) ≤ 3 * (4 + k) ^ 2 + 5 * (4 + k) :=
    Nat.mul_div_le _ 2
  have hid : 3 * (4 + k) ^ 2 + 5 * (4 + k) + (17 * k ^ 2 + 131 * k + 252) =
      2 * (10 * (4 + k) ^ 2) := by ring
  omega

private lemma arith_step_compl {n : ℕ} (hn : 5 ≤ n) :
    2 * (n - 1) + 46 + 10 * (n - 1) ^ 2 ≤ 10 * n ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : 5 + k - 1 = k + 4 := by omega
  rw [h1]
  have hid : 2 * (k + 4) + 46 + 10 * (k + 4) ^ 2 + (18 * k + 36) =
      10 * (5 + k) ^ 2 := by ring
  omega

private lemma arith_B2_1 {n : ℕ} (hn : 5 ≤ n) :
    2 * (n - 1) + 40 + 1 + (3 * (n - 1) ^ 2 + 5 * (n - 1)) / 2 + 1 ≤ 10 * n ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : 5 + k - 1 = k + 4 := by omega
  rw [h1]
  have hdiv : 2 * ((3 * (k + 4) ^ 2 + 5 * (k + 4)) / 2) ≤ 3 * (k + 4) ^ 2 + 5 * (k + 4) :=
    Nat.mul_div_le _ 2
  have hid : 2 * (2 * (k + 4) + 42) + (3 * (k + 4) ^ 2 + 5 * (k + 4)) +
      (17 * k ^ 2 + 167 * k + 332) = 2 * (10 * (5 + k) ^ 2) := by ring
  omega

private lemma arith_B2_2 {r n : ℕ} (hr : 1 ≤ r) (hn : r + 4 ≤ n) :
    2 * (n - 1) + 44 + r * (3 * n - 4) + 10 * (n - r) ^ 2 ≤ 10 * n ^ 2 := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : 1 + r' + 4 + k - 1 = r' + k + 4 := by omega
  have h2 : 3 * (1 + r' + 4 + k) - 4 = 3 * r' + 3 * k + 11 := by omega
  have h3 : 1 + r' + 4 + k - (1 + r') = k + 4 := by omega
  rw [h1, h2, h3]
  have hid : 2 * (r' + k + 4) + 44 + (1 + r') * (3 * r' + 3 * k + 11) + 10 * (k + 4) ^ 2 +
      (7 * r' ^ 2 + 17 * r' * k + 84 * r' + 15 * k + 27) =
      10 * (1 + r' + 4 + k) ^ 2 := by ring
  omega

/-- At a frozen `+1`-list vertex `v`, the list has exact size `deg(v) + 1` and the neighbour
colourings biject onto `L(v) \ {c(v)}`. -/
private lemma frozen_vertex_bijection [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} {v : V} (hv1 : IsPlusListAt G L 1 v) {c : G.Coloring α}
    (hcL : c.RespectsList L) (hfr : ¬ IsVertexUnfrozen G L c v) :
    (L v).card = G.degree v + 1 ∧
    (∀ col ∈ L v, col ≠ c v → ∃ u : V, G.Adj v u ∧ c u = col) ∧
    (∀ u₁ u₂ : V, G.Adj v u₁ → G.Adj v u₂ → c u₁ = c u₂ → u₁ = u₂) ∧
    (∀ u : V, G.Adj v u → c u ∈ L v) := by
  classical
  have hsurj : ∀ col ∈ L v, col ≠ c v → ∃ u : V, G.Adj v u ∧ c u = col := by
    intro col hcol hne
    by_contra hno
    push Not at hno
    exact hfr ⟨col, hcol, hne, hno⟩
  have hinj : ∀ u₁ u₂ : V, G.Adj v u₁ → G.Adj v u₂ → c u₁ = c u₂ → u₁ = u₂ := by
    intro u₁ u₂ h1 h2 heq
    by_contra hne
    exact hfr (isVertexUnfrozen_of_exists_ne_adj_eq hv1 c hne h1 h2 heq)
  have hsub : (L v).erase (c v) ⊆ (G.neighborFinset v).image c := by
    intro col hcol
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hcol
    obtain ⟨u, hvu, hcu⟩ := hsurj col hmem hne
    exact Finset.mem_image.mpr ⟨u, (G.mem_neighborFinset v u).mpr hvu, hcu⟩
  have hcard_er : ((L v).erase (c v)).card = (L v).card - 1 := Finset.card_erase_of_mem (hcL v)
  have hcard_im : ((G.neighborFinset v).image c).card ≤ G.degree v :=
    Finset.card_image_le.trans_eq (G.card_neighborFinset_eq_degree v)
  have hle := Finset.card_le_card hsub
  have hv_le : G.degree v + 1 ≤ (L v).card := hv1
  have hcard_eq : (L v).card = G.degree v + 1 := by omega
  have heq_set : (L v).erase (c v) = (G.neighborFinset v).image c :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨hcard_eq, hsurj, hinj, fun u hvu ↦ ?_⟩
  have hmem : c u ∈ (G.neighborFinset v).image c :=
    Finset.mem_image.mpr ⟨u, (G.mem_neighborFinset v u).mpr hvu, rfl⟩
  rw [← heq_set] at hmem
  exact (Finset.mem_erase.mp hmem).2

/-- Recolouring a 4-vertex induced claw or paw `J = {v, w, x, y}` (with `deg_G(y) = 1`, `v` adj to
`w, x, y`, and `w` unfrozen in `a₁`) to a colouring `a₂` matching `b₁` at `y` with `a₂ v ∉ L y`,
in at most `40` steps. -/
private lemma four_vertex_recolor_to_match_y [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (hplus : IsPlusList G L 1) (hno2 : ∀ u : V, ¬ IsPlusListAt G L 2 u)
    {v w x y : V} (hy_deg : G.degree y = 1) (hvy : G.Adj v y) (hvw : G.Adj v w)
    (hvx : G.Adj v x) (hwx : w ≠ x) (hwy : w ≠ y) (hxy : x ≠ y)
    {a₁ b₁ : G.Coloring α} (ha₁ : a₁.RespectsList L) (hb₁ : b₁.RespectsList L)
    (hwa₁ : IsVertexUnfrozen G L a₁ w) :
    ∃ (a₂ : G.Coloring α) (seq : List (G.Coloring α)),
      IsListRecoloringSeqFrom L a₁ a₂ seq ∧ seq.length - 1 ≤ 40 ∧
      a₂ y = b₁ y ∧ a₂ v ∉ L y ∧
      ∀ u : V, u ≠ v → u ≠ w → u ≠ x → u ≠ y → a₂ u = a₁ u := by
  classical
  let Jset : Set V := {v, w, x, y}
  have hvJ : v ∈ Jset := by simp [Jset]
  have hwJ : w ∈ Jset := by simp [Jset]
  have hxJ : x ∈ Jset := by simp [Jset]
  have hyJ : y ∈ Jset := by simp [Jset]
  have hvw_ne : v ≠ w := hvw.ne
  have hvx_ne : v ≠ x := hvx.ne
  have hvy_ne : v ≠ y := hvy.ne
  have hnowy : ¬ G.Adj w y := fun h ↦ hvw.ne' (leafRay_adj_eq_of_deg_one hy_deg hvy.symm h.symm)
  have hnoxy : ¬ G.Adj x y := fun h ↦ hvx.ne' (leafRay_adj_eq_of_deg_one hy_deg hvy.symm h.symm)
  have hcov : ∀ u : Jset, u = ⟨v, hvJ⟩ ∨ u = ⟨w, hwJ⟩ ∨ u = ⟨x, hxJ⟩ ∨ u = ⟨y, hyJ⟩ := by
    rintro ⟨u, hu⟩
    simp only [Jset, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hcardJ : Fintype.card Jset = 4 := by
    let Jfin : Finset V := {v, w, x, y}
    have hJf : Jfin.card = 4 := by
      simp [Jfin, hvw_ne, hvx_ne, hvy_ne, hwx, hwy, hxy]
    rw [← hJf, ← Fintype.card_coe]
    let fJ : Jset → {u // u ∈ Jfin} := fun u ↦ ⟨u.1, by
      rcases hcov u with rfl | rfl | rfl | rfl <;> simp [Jfin]⟩
    exact Fintype.card_of_bijective (f := fJ)
      ⟨fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h), fun ⟨u, hu⟩ ↦ by
        simp only [Jfin, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with h | h | h | h
        · exact ⟨⟨v, hvJ⟩, Subtype.ext h.symm⟩
        · exact ⟨⟨w, hwJ⟩, Subtype.ext h.symm⟩
        · exact ⟨⟨x, hxJ⟩, Subtype.ext h.symm⟩
        · exact ⟨⟨y, hyJ⟩, Subtype.ext h.symm⟩⟩
  have hdeg_v : (G.induce Jset).degree ⟨v, hvJ⟩ = 3 := by
    rw [← (G.induce Jset).card_neighborFinset_eq_degree]
    have hn : (G.induce Jset).neighborFinset ⟨v, hvJ⟩ = {⟨w, hwJ⟩, ⟨x, hxJ⟩, ⟨y, hyJ⟩} := by
      ext u; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hvu ↦ ?_, fun h ↦ by rcases h with rfl | rfl | rfl <;> assumption⟩
      rcases hcov u with rfl | rfl | rfl | rfl
      · exact absurd rfl hvu.ne
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    rw [hn, Finset.card_insert_of_notMem, Finset.card_pair]
    · intro h; exact hxy (congrArg Subtype.val h)
    · simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, not_or]
      exact ⟨hwx, hwy⟩
  have hdeg_y : (G.induce Jset).degree ⟨y, hyJ⟩ = 1 := by
    rw [← (G.induce Jset).card_neighborFinset_eq_degree]
    have hn : (G.induce Jset).neighborFinset ⟨y, hyJ⟩ = {⟨v, hvJ⟩} := by
      ext u; simp only [mem_neighborFinset, Finset.mem_singleton]
      exact ⟨fun hyu ↦ Subtype.ext (leafRay_adj_eq_of_deg_one hy_deg hvy.symm hyu),
        fun h ↦ h ▸ hvy.symm⟩
    rw [hn, Finset.card_singleton]
  have hconnJ : (G.induce Jset).Connected := by
    have hv_reach : ∀ u : Jset, (G.induce Jset).Reachable ⟨v, hvJ⟩ u := fun u ↦ by
      rcases hcov u with rfl | rfl | rfl | rfl
      · exact Reachable.refl _
      · exact Adj.reachable hvw
      · exact Adj.reachable hvx
      · exact Adj.reachable hvy
    exact Connected.mk fun s t ↦ (hv_reach s).symm.trans (hv_reach t)
  let LJ := listRestrict G L a₁ Jset
  have hplusJ : IsPlusList (G.induce Jset) LJ 1 := leafRay_isPlusList_listRestrict hplus a₁ Jset
  have hLy_eq : LJ ⟨y, hyJ⟩ = L y := by
    ext c; simp only [LJ, mem_listRestrict_iff, and_iff_left_iff_imp]
    intro _ t hyt htJ
    exact absurd ((leafRay_adj_eq_of_deg_one hy_deg hvy.symm hyt) ▸ hvJ) htJ
  have hLy_card : (L y).card = 2 := by
    have h1 := leafRay_card_list_eq_deg_add_one hplus hno2 y; omega
  have hLJ_v_card : 4 ≤ (LJ ⟨v, hvJ⟩).card := by
    have h := hplusJ ⟨v, hvJ⟩; rw [isPlusListAt_iff, hdeg_v] at h; omega
  obtain ⟨cv, hcvLJ, hcv_notLy⟩ :=
    leafRay_exists_mem_notMem_finset (S := LJ ⟨v, hvJ⟩) (T := L y) (by omega)
  have hLJ_w_card : (G.induce Jset).degree ⟨w, hwJ⟩ + 1 ≤ (LJ ⟨w, hwJ⟩).card := hplusJ ⟨w, hwJ⟩
  have hLJ_x_card : (G.induce Jset).degree ⟨x, hxJ⟩ + 1 ≤ (LJ ⟨x, hxJ⟩).card := hplusJ ⟨x, hxJ⟩
  have hdeg_w_ge : 1 ≤ (G.induce Jset).degree ⟨w, hwJ⟩ := by
    rw [← (G.induce Jset).card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨⟨v, hvJ⟩, (mem_neighborFinset _ _ _).mpr hvw.symm⟩
  obtain ⟨cw, hcwLJ, hcw_ne⟩ :=
    leafRay_exists_mem_notMem_finset (S := LJ ⟨w, hwJ⟩) (T := {cv}) (by simp; omega)
  have hcw_v : cw ≠ cv := fun h ↦ hcw_ne (by simp [h])
  have hex_cx : ∃ cx ∈ LJ ⟨x, hxJ⟩, cx ≠ cv ∧ (G.Adj w x → cx ≠ cw) := by
    by_cases hadjwx : G.Adj w x
    · have hdeg_x_ge : 2 ≤ (G.induce Jset).degree ⟨x, hxJ⟩ := by
        rw [← (G.induce Jset).card_neighborFinset_eq_degree]
        have hsub : ({⟨v, hvJ⟩, ⟨w, hwJ⟩} : Finset Jset) ⊆
            (G.induce Jset).neighborFinset ⟨x, hxJ⟩ := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact (mem_neighborFinset _ _ _).mpr hvx.symm
          · exact (mem_neighborFinset _ _ _).mpr hadjwx.symm
        have hc := Finset.card_le_card hsub
        rwa [Finset.card_pair (fun h ↦ hvw_ne (congrArg Subtype.val h))] at hc
      have hcard_pair : ({cv, cw} : Finset α).card ≤ 2 := Finset.card_le_two
      obtain ⟨cx, hcxLJ, hcx_not⟩ :=
        leafRay_exists_mem_notMem_finset (S := LJ ⟨x, hxJ⟩) (T := {cv, cw}) (by omega)
      exact ⟨cx, hcxLJ, fun h ↦ hcx_not (by simp [h]), fun _ h ↦ hcx_not (by simp [h])⟩
    · have hdeg_x_ge : 1 ≤ (G.induce Jset).degree ⟨x, hxJ⟩ := by
        rw [← (G.induce Jset).card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨⟨v, hvJ⟩, (mem_neighborFinset _ _ _).mpr hvx.symm⟩
      obtain ⟨cx, hcxLJ, hcx_not⟩ :=
        leafRay_exists_mem_notMem_finset (S := LJ ⟨x, hxJ⟩) (T := {cv}) (by simp; omega)
      exact ⟨cx, hcxLJ, fun h ↦ hcx_not (by simp [h]), fun h ↦ absurd h hadjwx⟩
  obtain ⟨cx, hcxLJ, hcx_v, hcx_w⟩ := hex_cx
  let fcol : Jset → α := fun u ↦
    if u.1 = v then cv else if u.1 = w then cw else if u.1 = x then cx else b₁ y
  have hfcol_v : fcol ⟨v, hvJ⟩ = cv := by simp [fcol]
  have hfcol_w : fcol ⟨w, hwJ⟩ = cw := by simp [fcol, hvw_ne.symm]
  have hfcol_x : fcol ⟨x, hxJ⟩ = cx := by simp [fcol, hvx_ne.symm, hwx.symm]
  have hfcol_y : fcol ⟨y, hyJ⟩ = b₁ y := by simp [fcol, hvy_ne.symm, hwy.symm, hxy.symm]
  have hfcol_valid : ∀ {s t : Jset}, (G.induce Jset).Adj s t → fcol s ≠ fcol t := by
    intro s t hst
    have hstG : G.Adj s.1 t.1 := hst
    rcases hcov s with rfl | rfl | rfl | rfl <;> rcases hcov t with rfl | rfl | rfl | rfl
    · exact absurd rfl hstG.ne
    · rw [hfcol_v, hfcol_w]; exact hcw_v.symm
    · rw [hfcol_v, hfcol_x]; exact hcx_v.symm
    · rw [hfcol_v, hfcol_y]; exact fun h ↦ hcv_notLy (h ▸ hb₁ y)
    · rw [hfcol_w, hfcol_v]; exact hcw_v
    · exact absurd rfl hstG.ne
    · rw [hfcol_w, hfcol_x]; exact (hcx_w hstG).symm
    · exact absurd hstG hnowy
    · rw [hfcol_x, hfcol_v]; exact hcx_v
    · rw [hfcol_x, hfcol_w]; exact hcx_w hstG.symm
    · exact absurd rfl hstG.ne
    · exact absurd hstG hnoxy
    · rw [hfcol_y, hfcol_v]; exact fun h ↦ hcv_notLy (h.symm ▸ hb₁ y)
    · exact absurd hstG.symm hnowy
    · exact absurd hstG.symm hnoxy
    · exact absurd rfl hstG.ne
  let a'' : (G.induce Jset).Coloring α := Coloring.mk fcol hfcol_valid
  have ha''_v : a'' ⟨v, hvJ⟩ = cv := hfcol_v
  have ha''_w : a'' ⟨w, hwJ⟩ = cw := hfcol_w
  have ha''_x : a'' ⟨x, hxJ⟩ = cx := hfcol_x
  have ha''_y : a'' ⟨y, hyJ⟩ = b₁ y := hfcol_y
  have ha''L : a''.RespectsList LJ := fun u ↦ by
    rcases hcov u with rfl | rfl | rfl | rfl
    · rw [ha''_v]; exact hcvLJ
    · rw [ha''_w]; exact hcwLJ
    · rw [ha''_x]; exact hcxLJ
    · rw [ha''_y, hLy_eq]; exact hb₁ y
  have hy_unf : IsVertexUnfrozen (G.induce Jset) LJ a'' ⟨y, hyJ⟩ := by
    obtain ⟨c', hc'Ly, hc'ne⟩ :=
      leafRay_exists_mem_notMem_finset (S := L y) (T := {b₁ y}) (by simp; omega)
    refine ⟨c', hLy_eq.symm ▸ hc'Ly, by rw [ha''_y]; exact fun h ↦ hc'ne (by simp [h]),
      fun u hyu ↦ ?_⟩
    have huv : u = ⟨v, hvJ⟩ := Subtype.ext (leafRay_adj_eq_of_deg_one hy_deg hvy.symm hyu)
    subst huv
    rw [ha''_v]
    exact fun h ↦ hcv_notLy (h ▸ hc'Ly)
  have ha₁J : (a₁.induce Jset).RespectsList LJ := induce_respectsList_listRestrict ha₁ Jset
  have hw_unfJ : IsVertexUnfrozen (G.induce Jset) LJ (a₁.induce Jset) ⟨w, hwJ⟩ :=
    isVertexUnfrozen_induce_of_isVertexUnfrozen hwJ hwa₁
  obtain ⟨cA, sA, hsA, hvA, hlA⟩ :=
    exists_unfrozen_at_of_isColoringUnfrozen hconnJ hplusJ ha₁J ⟨⟨w, hwJ⟩, hw_unfJ⟩ ⟨v, hvJ⟩
  obtain ⟨cB, sB, hsB, hvB, hlB⟩ :=
    exists_unfrozen_at_of_isColoringUnfrozen hconnJ hplusJ ha''L ⟨⟨y, hyJ⟩, hy_unf⟩ ⟨v, hvJ⟩
  have hcAL : cA.RespectsList LJ := hsA.2 cA (List.mem_of_getLast? hsA.1.2.2)
  have hcBL : cB.RespectsList LJ := hsB.2 cB (List.mem_of_getLast? hsB.1.2.2)
  have hex_mid : ∃ sM : List ((G.induce Jset).Coloring α),
      IsListRecoloringSeqFrom LJ cA cB sM ∧ sM.length - 1 ≤ 34 := by
    by_cases hadjwx : G.Adj w x
    · have hdeg_w2 : (G.induce Jset).degree ⟨w, hwJ⟩ = 2 := by
        rw [← (G.induce Jset).card_neighborFinset_eq_degree]
        have hn : (G.induce Jset).neighborFinset ⟨w, hwJ⟩ = {⟨v, hvJ⟩, ⟨x, hxJ⟩} := by
          ext u; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
          refine ⟨fun hwu ↦ ?_,
            fun h ↦ by rcases h with rfl | rfl <;> [exact hvw.symm; exact hadjwx]⟩
          rcases hcov u with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd rfl hwu.ne
          · exact Or.inr rfl
          · exact absurd hwu hnowy
        rw [hn, Finset.card_pair (fun h ↦ hvx_ne (congrArg Subtype.val h))]
      have hdeg_x2 : (G.induce Jset).degree ⟨x, hxJ⟩ = 2 := by
        rw [← (G.induce Jset).card_neighborFinset_eq_degree]
        have hn : (G.induce Jset).neighborFinset ⟨x, hxJ⟩ = {⟨v, hvJ⟩, ⟨w, hwJ⟩} := by
          ext u; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
          refine ⟨fun hxu ↦ ?_,
            fun h ↦ by rcases h with rfl | rfl <;> [exact hvx.symm; exact hadjwx.symm]⟩
          rcases hcov u with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd rfl hxu.ne
          · exact absurd hxu hnoxy
        rw [hn, Finset.card_pair (fun h ↦ hvw_ne (congrArg Subtype.val h))]
      exact paw_k13e_exists_seq hdeg_v hdeg_w2 hdeg_x2 hdeg_y hvw hvx hadjwx hvy
        (fun h ↦ hwy (congrArg Subtype.val h)) (fun h ↦ hxy (congrArg Subtype.val h))
        hcov hplusJ hcAL hcBL hvA hvB
    · have hdeg_w1 : (G.induce Jset).degree ⟨w, hwJ⟩ = 1 := by
        rw [← (G.induce Jset).card_neighborFinset_eq_degree]
        have hn : (G.induce Jset).neighborFinset ⟨w, hwJ⟩ = {⟨v, hvJ⟩} := by
          ext u; simp only [mem_neighborFinset, Finset.mem_singleton]
          refine ⟨fun hwu ↦ ?_, fun h ↦ h ▸ hvw.symm⟩
          rcases hcov u with rfl | rfl | rfl | rfl
          · rfl
          · exact absurd rfl hwu.ne
          · exact absurd hwu hadjwx
          · exact absurd hwu hnowy
        rw [hn, Finset.card_singleton]
      have hdeg_x1 : (G.induce Jset).degree ⟨x, hxJ⟩ = 1 := by
        rw [← (G.induce Jset).card_neighborFinset_eq_degree]
        have hn : (G.induce Jset).neighborFinset ⟨x, hxJ⟩ = {⟨v, hvJ⟩} := by
          ext u; simp only [mem_neighborFinset, Finset.mem_singleton]
          refine ⟨fun hxu ↦ ?_, fun h ↦ h ▸ hvx.symm⟩
          rcases hcov u with rfl | rfl | rfl | rfl
          · rfl
          · exact absurd hxu.symm hadjwx
          · exact absurd rfl hxu.ne
          · exact absurd hxu hnoxy
        rw [hn, Finset.card_singleton]
      exact claw_k13_exists_seq hdeg_v hdeg_w1 hdeg_x1 hdeg_y hvw hvx hvy
        (fun h ↦ hwx (congrArg Subtype.val h)) (fun h ↦ hwy (congrArg Subtype.val h))
        (fun h ↦ hxy (congrArg Subtype.val h)) hcov hplusJ hcAL hcBL hvA hvB
  obtain ⟨sM, hsM, hlM⟩ := hex_mid
  let sAM := sA ++ sM.tail
  let sJ := sAM ++ sB.reverse.tail
  have hsAM := hsA.append hsM
  have hsJ := hsAM.append hsB.reverse
  obtain ⟨hc', seq, hseq, hlen, _⟩ := lift_listRecoloringSeq_of_induce ha₁ hsJ
  refine ⟨overrideColoring a₁ Jset a'' hc', seq, hseq, ?_, ?_, ?_, fun u hv hw hx hy ↦ ?_⟩
  · rw [hlen, append_length_sub_one hsAM.1.ne_nil hsB.reverse.1.ne_nil,
      append_length_sub_one hsA.1.ne_nil hsM.1.ne_nil, List.length_reverse, hcardJ] at *
    omega
  · rw [overrideColoring_apply_mem a₁ a'' hc' hyJ]; exact ha''_y
  · rw [overrideColoring_apply_mem a₁ a'' hc' hvJ, ha''_v]; exact hcv_notLy
  · rw [overrideColoring_apply_notMem a₁ a'' hc' (by simp [Jset, hv, hw, hx, hy])]

end Helpers

section SubcaseA2

/-- Subcase A2 of the all-`K_2`-endblocks reduction: `P` has length `1` (`deg_G(y) = 1`,
`v` adj to `w, x, y` with `¬ G.Adj w x`) and `5 ≤ |V|`. -/
private lemma subcase_A2 [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (hconn : G.Connected) (hplus : IsPlusList G L 1)
    (hno2 : ∀ u : V, ¬ IsPlusListAt G L 2 u)
    (hallK2 : ∀ B : Set V, G.IsBlock B → (∃! c : V, c ∈ B ∧ G.IsCutVertex c) →
      ∃ u v : V, u ≠ v ∧ B = {u, v})
    {v w x y : V} (hv_deg : 3 ≤ G.degree v) (hy_deg : G.degree y = 1)
    (hvy : G.Adj v y) (hvw : G.Adj v w) (hvx : G.Adj v x)
    (hwx : w ≠ x) (hnowx : ¬ G.Adj w x) (hwy : w ≠ y) (hxy : x ≠ y)
    (hcardV : 5 ≤ Fintype.card V)
    {a b : G.Coloring α} (ha : a.RespectsList L) (hb : b.RespectsList L)
    (hua : IsColoringUnfrozen G L a) (hub : IsColoringUnfrozen G L b)
    (hIH : ∀ (S : Set V) [Fintype S] [DecidableRel (G.induce S).Adj],
      Fintype.card S < Fintype.card V → (G.induce S).Connected →
      (∃ u : S, 3 ≤ (G.induce S).degree u) →
      ∀ (L' : S → Finset α), IsPlusList (G.induce S) L' 1 →
      ∀ (a' b' : (G.induce S).Coloring α),
        a'.RespectsList L' → b'.RespectsList L' →
        IsColoringUnfrozen (G.induce S) L' a' → IsColoringUnfrozen (G.induce S) L' b' →
        ∃ seq : List ((G.induce S).Coloring α),
          IsListRecoloringSeqFrom L' a' b' seq ∧ seq.length - 1 ≤ 10 * Fintype.card S ^ 2) :
    ∃ seq : List (G.Coloring α),
      IsListRecoloringSeqFrom L a b seq ∧ seq.length - 1 ≤ 10 * Fintype.card V ^ 2 := by
  classical
  let S : Set V := ({y}ᶜ : Set V)
  have hvS : v ∈ S := hvy.ne
  have hwS : w ∈ S := hwy
  have hxS : x ∈ S := hxy
  have hconnS : (G.induce S).Connected :=
    leafRay_connected_induce_compl_of_unique_boundary hconn hvS fun u hu t _ hut ↦
      leafRay_adj_eq_of_deg_one hy_deg hvy.symm (hu ▸ hut)
  have hcardS : Fintype.card S = Fintype.card V - 1 := by
    have h := Fintype.card_subtype_compl (· ∈ ({y} : Set V))
    have hs : Fintype.card {u : V // u ∈ ({y} : Set V)} = 1 := by
      have hf : Finset.univ.filter (fun u : V ↦ u ∈ ({y} : Set V)) = {y} := by ext u; simp
      rw [Fintype.card_subtype, hf, Finset.card_singleton]
    change Fintype.card {u // u ∉ ({y} : Set V)} = Fintype.card V - 1
    omega
  by_cases hdegS : ∀ u : S, (G.induce S).degree u ≤ 2
  · obtain ⟨z', P', w', x', hP', hP'len, hdv, hz', hvw', hvx', hw'x', _, hw'P, hx'P, hP'int⟩ :=
      leafRay_exists_long_leaf_ray_of_compl_deg_le_two hconn hallK2 hy_deg hvy hvw hvx hwx
        hwy hxy hcardV hdegS
    exact leafRay_reduce_subdiv_univ_or_long hconn hplus (by omega) P' hP' (by omega) hz'
      hP'int hvw' hvx' hw'x' hw'P hx'P (Or.inr hP'len) ha hb hua hub hIH
  · push Not at hdegS
    obtain ⟨u₃, hu₃⟩ := hdegS
    have hu₃_ge : 3 ≤ (G.induce S).degree u₃ := by omega
    obtain ⟨a₁, sA, hsA, hwa₁, hlA⟩ :=
      exists_unfrozen_at_of_isColoringUnfrozen hconn hplus ha hua w
    obtain ⟨b₁, sB, hsB, hwb₁, hlB⟩ :=
      exists_unfrozen_at_of_isColoringUnfrozen hconn hplus hb hub w
    have ha₁L : a₁.RespectsList L := hsA.2 a₁ (List.mem_of_getLast? hsA.1.2.2)
    have hb₁L : b₁.RespectsList L := hsB.2 b₁ (List.mem_of_getLast? hsB.1.2.2)
    obtain ⟨a₂, sJ, hsJ, hlJ, ha₂y, ha₂v_notLy, _⟩ :=
      four_vertex_recolor_to_match_y hplus hno2 hy_deg hvy hvw hvx hwx hwy hxy ha₁L hb₁L hwa₁
    have ha₂L : a₂.RespectsList L := hsJ.2 a₂ (List.mem_of_getLast? hsJ.1.2.2)
    have hfinish : ∀ (a₃ : G.Coloring α) (s23 : List (G.Coloring α)),
        IsListRecoloringSeqFrom L a₂ a₃ s23 → s23.length - 1 ≤ 6 → a₃ y = b₁ y →
        IsColoringUnfrozen (G.induce S) (listRestrict G L a₃ S) (a₃.induce S) →
        ∃ seq : List (G.Coloring α),
          IsListRecoloringSeqFrom L a b seq ∧ seq.length - 1 ≤ 10 * Fintype.card V ^ 2 := by
      intro a₃ s23 hs23 hl23 ha₃y hua₃S
      have ha₃L : a₃.RespectsList L := hs23.2 a₃ (List.mem_of_getLast? hs23.1.2.2)
      have hlr_eq : listRestrict G L a₃ S = listRestrict G L b₁ S :=
        leafRay_listRestrict_eq_of_eq_compl fun t ht ↦ by
          have hty : t = y := not_not.mp ht
          exact hty ▸ ha₃y
      obtain ⟨sS, hsS, hlS⟩ := hIH S (by omega) hconnS ⟨u₃, hu₃_ge⟩
        (listRestrict G L a₃ S) (leafRay_isPlusList_listRestrict hplus a₃ S)
        (a₃.induce S) (b₁.induce S) (induce_respectsList_listRestrict ha₃L S)
        (hlr_eq ▸ induce_respectsList_listRestrict hb₁L S) hua₃S
        ⟨⟨w, hwS⟩, hlr_eq ▸ isVertexUnfrozen_induce_of_isVertexUnfrozen hwS hwb₁⟩
      obtain ⟨hbS', s₃, hs₃, hl₃, _⟩ := lift_listRecoloringSeq_of_induce ha₃L hsS
      rw [leafRay_overrideColoring_induce_eq hbS' fun t ht ↦ by
        have hty : t = y := not_not.mp ht; exact hty ▸ ha₃y] at hs₃
      let s12 := sA ++ sJ.tail
      let s123 := s12 ++ s23.tail
      let s1234 := s123 ++ s₃.tail
      let seq := s1234 ++ sB.reverse.tail
      have hs12 := hsA.append hsJ
      have hs123 := hs12.append hs23
      have hs1234 := hs123.append hs₃
      refine ⟨seq, hs1234.append hsB.reverse, ?_⟩
      rw [append_length_sub_one hs1234.1.ne_nil hsB.reverse.1.ne_nil,
        append_length_sub_one hs123.1.ne_nil hs₃.1.ne_nil,
        append_length_sub_one hs12.1.ne_nil hs23.1.ne_nil,
        append_length_sub_one hsA.1.ne_nil hsJ.1.ne_nil, List.length_reverse, hl₃]
      rw [hcardS] at hlS
      have hkey := arith_step_compl hcardV
      omega
    by_cases hunfS : IsColoringUnfrozen (G.induce S) (listRestrict G L a₂ S) (a₂.induce S)
    · exact hfinish a₂ [a₂] (IsListRecoloringSeqFrom.refl ha₂L) (by simp) ha₂y hunfS
    · have hfrS : ∀ u : S, ¬ IsVertexUnfrozen (G.induce S) (listRestrict G L a₂ S)
          (a₂.induce S) u := fun u hu ↦ hunfS ⟨u, hu⟩
      have hplusS := leafRay_isPlusList_listRestrict hplus a₂ S
      have ha₂S := induce_respectsList_listRestrict ha₂L S
      obtain ⟨hv_card, _, hv_inj, hv_mem⟩ :=
        frozen_vertex_bijection (hplusS ⟨v, hvS⟩) ha₂S (hfrS ⟨v, hvS⟩)
      obtain ⟨_, _, hw_inj, hw_mem⟩ :=
        frozen_vertex_bijection (hplusS ⟨w, hwS⟩) ha₂S (hfrS ⟨w, hwS⟩)
      obtain ⟨_, _, hx_inj, hx_mem⟩ :=
        frozen_vertex_bijection (hplusS ⟨x, hxS⟩) ha₂S (hfrS ⟨x, hxS⟩)
      set c₁ := a₂ v
      set c₂ := a₂ y
      set c₃ := a₂ w
      set c₄ := a₂ x
      have hc₁₂ : c₁ ≠ c₂ := a₂.valid hvy
      have hc₁₃ : c₁ ≠ c₃ := a₂.valid hvw
      have hc₁₄ : c₁ ≠ c₄ := a₂.valid hvx
      have hc₃₄ : c₃ ≠ c₄ := fun h ↦ hwx (congrArg Subtype.val
        (hv_inj ⟨w, hwS⟩ ⟨x, hxS⟩ hvw hvx h))
      have hc₂_notS : c₂ ∉ listRestrict G L a₂ S ⟨v, hvS⟩ := fun h ↦
        (mem_listRestrict_iff.mp h).2 y hvy (by simp [S]) rfl
      have hc₃_inS : c₃ ∈ listRestrict G L a₂ S ⟨v, hvS⟩ := hv_mem ⟨w, hwS⟩ hvw
      have hc₄_inS : c₄ ∈ listRestrict G L a₂ S ⟨v, hvS⟩ := hv_mem ⟨x, hxS⟩ hvx
      have hc₂₃ : c₂ ≠ c₃ := fun h ↦ hc₂_notS (h ▸ hc₃_inS)
      have hc₂₄ : c₂ ≠ c₄ := fun h ↦ hc₂_notS (h ▸ hc₄_inS)
      have hc₂_Lv : c₂ ∈ L v := by
        by_contra hnot
        have hv2 := leafRay_isPlusListAt_listRestrict_plusTwo_of_notMem a₂ S (v := ⟨v, hvS⟩)
          (hplus v) (u := y) hvy (by simp [S]) (show a₂ y ∉ L v from hnot)
        rw [isPlusListAt_iff] at hv2; omega
      have hc₃_Lv : c₃ ∈ L v := (mem_listRestrict_iff.mp hc₃_inS).1
      have hc₄_Lv : c₄ ∈ L v := (mem_listRestrict_iff.mp hc₄_inS).1
      have hc₁_Lw : c₁ ∈ L w := (mem_listRestrict_iff.mp (hw_mem ⟨v, hvS⟩ hvw.symm)).1
      have hc₁_Lx : c₁ ∈ L x := (mem_listRestrict_iff.mp (hx_mem ⟨v, hvS⟩ hvx.symm)).1
      have hLy_card : (L y).card = 2 := by
        have h := leafRay_card_list_eq_deg_add_one hplus hno2 y; omega
      obtain ⟨cy, hcy_Ly, hcy_ne2⟩ :=
        leafRay_exists_mem_notMem_finset (S := L y) (T := {c₂}) (by simp; omega)
      have hcy2 : cy ≠ c₂ := fun h ↦ hcy_ne2 (by simp [h])
      have hcy1 : cy ≠ c₁ := fun h ↦ ha₂v_notLy (h ▸ hcy_Ly)
      let cs4 : α := if cy = c₄ then c₃ else c₄
      have hcs4_mem : cs4 = c₃ ∨ cs4 = c₄ := by
        by_cases h : cy = c₄ <;> simp [cs4, h]
      have hcs4_Lv : cs4 ∈ L v := hcs4_mem.elim (· ▸ hc₃_Lv) (· ▸ hc₄_Lv)
      have hcs4_ne_cy : cs4 ≠ cy := by
        by_cases h : cy = c₄
        · simp [cs4, h, hc₃₄]
        · simp [cs4, h, Ne.symm h]
      have hcs4_ne1 : cs4 ≠ c₁ := hcs4_mem.elim (· ▸ hc₁₃.symm) (· ▸ hc₁₄.symm)
      have hcs4_ne2 : cs4 ≠ c₂ := hcs4_mem.elim (· ▸ hc₂₃.symm) (· ▸ hc₂₄.symm)
      have hv_other : ∀ u : V, G.Adj v u → u ≠ w → u ≠ x → u ≠ y →
          a₂ u ≠ c₂ ∧ a₂ u ≠ c₃ ∧ a₂ u ≠ c₄ := fun u hvu huw hux huy ↦ by
        have huS : u ∈ S := huy
        refine ⟨fun h ↦ hc₂_notS (h ▸ hv_mem ⟨u, huS⟩ hvu),
          fun h ↦ huw (congrArg Subtype.val (hv_inj ⟨u, huS⟩ ⟨w, hwS⟩ hvu hvw h)),
          fun h ↦ hux (congrArg Subtype.val (hv_inj ⟨u, huS⟩ ⟨x, hxS⟩ hvu hvx h))⟩
      have hw_other : ∀ u : V, G.Adj w u → u ≠ v → a₂ u ≠ c₁ := fun u hwu huv ↦ by
        have huy : u ≠ y := fun h ↦ hvw.ne'
          (leafRay_adj_eq_of_deg_one hy_deg hvy.symm (h ▸ hwu).symm)
        exact fun h ↦ huv (congrArg Subtype.val (hw_inj ⟨u, huy⟩ ⟨v, hvS⟩ hwu hvw.symm h))
      have hx_other : ∀ u : V, G.Adj x u → u ≠ v → a₂ u ≠ c₁ := fun u hxu huv ↦ by
        have huy : u ≠ y := fun h ↦ hvx.ne'
          (leafRay_adj_eq_of_deg_one hy_deg hvy.symm (h ▸ hxu).symm)
        exact fun h ↦ huv (congrArg Subtype.val (hx_inj ⟨u, huy⟩ ⟨v, hvS⟩ hxu hvx.symm h))
      -- Step 1: y → cy
      have h1_ok : ∀ u : V, G.Adj y u → a₂ u ≠ cy := fun u hyu ↦ by
        rw [leafRay_adj_eq_of_deg_one hy_deg hvy.symm hyu]; exact hcy1.symm
      let d₁ := a₂.recolorVertex y cy h1_ok
      have hs1 := IsListRecoloringSeqFrom.of_recolorVertex ha₂L y cy h1_ok hcy_Ly
      have hd₁L : d₁.RespectsList L := hs1.2 d₁ (by simp [d₁])
      -- Step 2: v → c₂
      have h2_ok : ∀ u : V, G.Adj v u → d₁ u ≠ c₂ := fun u hvu ↦ by
        by_cases huy : u = y
        · subst huy; simp [d₁, hcy2]
        · rw [a₂.recolorVertex_of_ne y cy h1_ok huy]
          by_cases huw : u = w
          · subst huw; exact hc₂₃.symm
          · by_cases hux : u = x
            · subst hux; exact hc₂₄.symm
            · exact (hv_other u hvu huw hux huy).1
      let d₂ := d₁.recolorVertex v c₂ h2_ok
      have hs2 := IsListRecoloringSeqFrom.of_recolorVertex hd₁L v c₂ h2_ok hc₂_Lv
      have hd₂L : d₂.RespectsList L := hs2.2 d₂ (by simp [d₂])
      -- Step 3: w → c₁
      have h3_ok : ∀ u : V, G.Adj w u → d₂ u ≠ c₁ := fun u hwu ↦ by
        by_cases huv : u = v
        · subst huv; simp [d₂, hc₁₂.symm]
        · rw [d₁.recolorVertex_of_ne v c₂ h2_ok huv]
          have huy : u ≠ y := fun h ↦ hvw.ne'
            (leafRay_adj_eq_of_deg_one hy_deg hvy.symm (h ▸ hwu).symm)
          rw [a₂.recolorVertex_of_ne y cy h1_ok huy]
          exact hw_other u hwu huv
      let d₃ := d₂.recolorVertex w c₁ h3_ok
      have hs3 := IsListRecoloringSeqFrom.of_recolorVertex hd₂L w c₁ h3_ok hc₁_Lw
      have hd₃L : d₃.RespectsList L := hs3.2 d₃ (by simp [d₃])
      -- Step 4: x → c₁
      have h4_ok : ∀ u : V, G.Adj x u → d₃ u ≠ c₁ := fun u hxu ↦ by
        have huw : u ≠ w := fun h ↦ hnowx (h ▸ hxu).symm
        rw [d₂.recolorVertex_of_ne w c₁ h3_ok huw]
        by_cases huv : u = v
        · subst huv; simp [d₂, hc₁₂.symm]
        · rw [d₁.recolorVertex_of_ne v c₂ h2_ok huv]
          have huy : u ≠ y := fun h ↦ hvx.ne'
            (leafRay_adj_eq_of_deg_one hy_deg hvy.symm (h ▸ hxu).symm)
          rw [a₂.recolorVertex_of_ne y cy h1_ok huy]
          exact hx_other u hxu huv
      let d₄ := d₃.recolorVertex x c₁ h4_ok
      have hs4 := IsListRecoloringSeqFrom.of_recolorVertex hd₃L x c₁ h4_ok hc₁_Lx
      have hd₄L : d₄.RespectsList L := hs4.2 d₄ (by simp [d₄])
      -- Step 5: v → cs4
      have h5_ok : ∀ u : V, G.Adj v u → d₄ u ≠ cs4 := fun u hvu ↦ by
        by_cases hux : u = x
        · subst hux; simp [d₄, hcs4_ne1.symm]
        · rw [d₃.recolorVertex_of_ne x c₁ h4_ok hux]
          by_cases huw : u = w
          · subst huw; simp [d₃, hcs4_ne1.symm]
          · rw [d₂.recolorVertex_of_ne w c₁ h3_ok huw,
              d₁.recolorVertex_of_ne v c₂ h2_ok hvu.ne']
            by_cases huy : u = y
            · subst huy; simp [d₁, hcs4_ne_cy.symm]
            · rw [a₂.recolorVertex_of_ne y cy h1_ok huy]
              exact hcs4_mem.elim (fun h ↦ h ▸ (hv_other u hvu huw hux huy).2.1)
                (fun h ↦ h ▸ (hv_other u hvu huw hux huy).2.2)
      let d₅ := d₄.recolorVertex v cs4 h5_ok
      have hs5 := IsListRecoloringSeqFrom.of_recolorVertex hd₄L v cs4 h5_ok hcs4_Lv
      have hd₅L : d₅.RespectsList L := hs5.2 d₅ (by simp [d₅])
      -- Step 6: y → c₂
      have h6_ok : ∀ u : V, G.Adj y u → d₅ u ≠ c₂ := fun u hyu ↦ by
        rw [leafRay_adj_eq_of_deg_one hy_deg hvy.symm hyu]; simp [d₅, hcs4_ne2]
      let d₆ := d₅.recolorVertex y c₂ h6_ok
      have hs6 := IsListRecoloringSeqFrom.of_recolorVertex hd₅L y c₂ h6_ok (ha₂L y)
      let s12 := [a₂, d₁] ++ [d₁, d₂].tail
      let s13 := s12 ++ [d₂, d₃].tail
      let s14 := s13 ++ [d₃, d₄].tail
      let s15 := s14 ++ [d₄, d₅].tail
      let s16 := s15 ++ [d₅, d₆].tail
      have hs16 := ((((hs1.append hs2).append hs3).append hs4).append hs5).append hs6
      have hd₆y : d₆ y = b₁ y := by simp [d₆, c₂, ha₂y]
      have hd₆w : d₆ w = c₁ := by
        rw [d₅.recolorVertex_of_ne y c₂ h6_ok hwy, d₄.recolorVertex_of_ne v cs4 h5_ok hvw.ne',
          d₃.recolorVertex_of_ne x c₁ h4_ok hwx]
        simp [d₃]
      have hd₆x : d₆ x = c₁ := by
        rw [d₅.recolorVertex_of_ne y c₂ h6_ok hxy, d₄.recolorVertex_of_ne v cs4 h5_ok hvx.ne']
        simp [d₄]
      have hv_unf6 : IsVertexUnfrozen (G.induce S) (listRestrict G L d₆ S) (d₆.induce S)
          ⟨v, hvS⟩ :=
        isVertexUnfrozen_of_exists_ne_adj_eq
          (leafRay_isPlusList_listRestrict hplus d₆ S ⟨v, hvS⟩) (d₆.induce S)
          (fun (h : (⟨w, hwS⟩ : S) = ⟨x, hxS⟩) ↦ hwx (congrArg Subtype.val h))
          hvw hvx (by change d₆ w = d₆ x; rw [hd₆w, hd₆x])
      exact hfinish d₆ s16 hs16 (by simp [s16, s15, s14, s13, s12]) hd₆y ⟨⟨v, hvS⟩, hv_unf6⟩

end SubcaseA2

section SubcaseB2

/-- Four-step paw swap on `G` when `a₂|_S` is frozen on `S = {y}ᶜ` and `c_y = a₂ p₁`: recolours
`y → a₂ p₁, v → a₂ y, p₁ → a₂ v, p₂ → a₂ p₁` so that `a₃ p₂ = a₃ y = a₂ p₁`. -/
private lemma paw_four_step_swap [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (hplus : IsPlusList G L 1)
    {v p₁ p₂ y : V} (hy_deg : G.degree y = 1) (hvy : G.Adj v y)
    (hvp₁ : G.Adj v p₁) (hvp₂ : G.Adj v p₂) (hp₁₂ : G.Adj p₁ p₂)
    (hp₁y : p₁ ≠ y) (hp₂y : p₂ ≠ y)
    {a₂ : G.Coloring α} (ha₂L : a₂.RespectsList L) (ha₂v_notLy : a₂ v ∉ L y)
    (hfrS : ∀ u : ({y}ᶜ : Set V),
      ¬ IsVertexUnfrozen (G.induce ({y}ᶜ : Set V)) (listRestrict G L a₂ ({y}ᶜ : Set V))
        (a₂.induce ({y}ᶜ : Set V)) u)
    (hcy_Ly : a₂ p₁ ∈ L y) :
    ∃ (a₃ : G.Coloring α) (seq : List (G.Coloring α)),
      IsListRecoloringSeqFrom L a₂ a₃ seq ∧ seq.length - 1 ≤ 4 ∧
      a₃ p₂ = a₂ p₁ ∧ a₃ y = a₂ p₁ := by
  classical
  let S : Set V := ({y}ᶜ : Set V)
  have hvS : v ∈ S := hvy.ne
  have hp₁S : p₁ ∈ S := hp₁y
  have hp₂S : p₂ ∈ S := hp₂y
  have hplusS := leafRay_isPlusList_listRestrict hplus a₂ S
  have ha₂S := induce_respectsList_listRestrict ha₂L S
  obtain ⟨hv_card, _, hv_inj, hv_mem⟩ :=
    frozen_vertex_bijection (hplusS ⟨v, hvS⟩) ha₂S (hfrS ⟨v, hvS⟩)
  obtain ⟨_, _, hp₁_inj, hp₁_mem⟩ :=
    frozen_vertex_bijection (hplusS ⟨p₁, hp₁S⟩) ha₂S (hfrS ⟨p₁, hp₁S⟩)
  obtain ⟨_, _, hp₂_inj, hp₂_mem⟩ :=
    frozen_vertex_bijection (hplusS ⟨p₂, hp₂S⟩) ha₂S (hfrS ⟨p₂, hp₂S⟩)
  set c₁ := a₂ v
  set c₂ := a₂ y
  set c₃ := a₂ p₁
  set c₄ := a₂ p₂
  have hc₁₂ : c₁ ≠ c₂ := a₂.valid hvy
  have hc₁₃ : c₁ ≠ c₃ := a₂.valid hvp₁
  have hc₁₄ : c₁ ≠ c₄ := a₂.valid hvp₂
  have hc₃₄ : c₃ ≠ c₄ := a₂.valid hp₁₂
  have hc₂_notS : c₂ ∉ listRestrict G L a₂ S ⟨v, hvS⟩ := fun h ↦
    (mem_listRestrict_iff.mp h).2 y hvy (by simp [S]) rfl
  have hc₂₃ : c₂ ≠ c₃ := fun h ↦ hc₂_notS (h ▸ hv_mem ⟨p₁, hp₁S⟩ hvp₁)
  have hc₂₄ : c₂ ≠ c₄ := fun h ↦ hc₂_notS (h ▸ hv_mem ⟨p₂, hp₂S⟩ hvp₂)
  have hc₂_Lv : c₂ ∈ L v := by
    by_contra hnot
    have hv2 := leafRay_isPlusListAt_listRestrict_plusTwo_of_notMem a₂ S (v := ⟨v, hvS⟩) (hplus v)
      (u := y) hvy (by simp [S]) (show a₂ y ∉ L v from hnot)
    rw [isPlusListAt_iff] at hv2; omega
  have hc₁_Lp₁ : c₁ ∈ L p₁ := (mem_listRestrict_iff.mp (hp₁_mem ⟨v, hvS⟩ hvp₁.symm)).1
  have hc₃_Lp₂ : c₃ ∈ L p₂ := (mem_listRestrict_iff.mp (hp₂_mem ⟨p₁, hp₁S⟩ hp₁₂.symm)).1
  -- Step 1: y → c₃
  have h1_ok : ∀ u : V, G.Adj y u → a₂ u ≠ c₃ := fun u hyu ↦ by
    rw [leafRay_adj_eq_of_deg_one hy_deg hvy.symm hyu]; exact hc₁₃
  let d₁ := a₂.recolorVertex y c₃ h1_ok
  have hs1 := IsListRecoloringSeqFrom.of_recolorVertex ha₂L y c₃ h1_ok hcy_Ly
  have hd₁L : d₁.RespectsList L := hs1.2 d₁ (by simp [d₁])
  -- Step 2: v → c₂
  have h2_ok : ∀ u : V, G.Adj v u → d₁ u ≠ c₂ := fun u hvu ↦ by
    by_cases huy : u = y
    · subst huy; simp [d₁, hc₂₃.symm]
    · rw [a₂.recolorVertex_of_ne y c₃ h1_ok huy]
      exact fun h ↦ hc₂_notS (h ▸ hv_mem ⟨u, huy⟩ hvu)
  let d₂ := d₁.recolorVertex v c₂ h2_ok
  have hs2 := IsListRecoloringSeqFrom.of_recolorVertex hd₁L v c₂ h2_ok hc₂_Lv
  have hd₂L : d₂.RespectsList L := hs2.2 d₂ (by simp [d₂])
  -- Step 3: p₁ → c₁
  have h3_ok : ∀ u : V, G.Adj p₁ u → d₂ u ≠ c₁ := fun u hu ↦ by
    by_cases huv : u = v
    · subst huv; simp [d₂, hc₁₂.symm]
    · rw [d₁.recolorVertex_of_ne v c₂ h2_ok huv]
      have huy : u ≠ y := fun h ↦ hvp₁.ne'
        (leafRay_adj_eq_of_deg_one hy_deg hvy.symm (h ▸ hu).symm)
      rw [a₂.recolorVertex_of_ne y c₃ h1_ok huy]
      exact fun h ↦ huv (congrArg Subtype.val (hp₁_inj ⟨u, huy⟩ ⟨v, hvS⟩ hu hvp₁.symm h))
  let d₃ := d₂.recolorVertex p₁ c₁ h3_ok
  have hs3 := IsListRecoloringSeqFrom.of_recolorVertex hd₂L p₁ c₁ h3_ok hc₁_Lp₁
  have hd₃L : d₃.RespectsList L := hs3.2 d₃ (by simp [d₃])
  -- Step 4: p₂ → c₃
  have h4_ok : ∀ u : V, G.Adj p₂ u → d₃ u ≠ c₃ := fun u hu ↦ by
    by_cases hup₁ : u = p₁
    · subst hup₁; simp [d₃, hc₁₃]
    · rw [d₂.recolorVertex_of_ne p₁ c₁ h3_ok hup₁]
      by_cases huv : u = v
      · subst huv; simp [d₂, hc₂₃]
      · rw [d₁.recolorVertex_of_ne v c₂ h2_ok huv]
        have huy : u ≠ y := fun h ↦ hvp₂.ne'
          (leafRay_adj_eq_of_deg_one hy_deg hvy.symm (h ▸ hu).symm)
        rw [a₂.recolorVertex_of_ne y c₃ h1_ok huy]
        exact fun h ↦ hup₁ (congrArg Subtype.val (hp₂_inj ⟨u, huy⟩ ⟨p₁, hp₁S⟩ hu hp₁₂.symm h))
  let d₄ := d₃.recolorVertex p₂ c₃ h4_ok
  have hs4 := IsListRecoloringSeqFrom.of_recolorVertex hd₃L p₂ c₃ h4_ok hc₃_Lp₂
  let s12 := [a₂, d₁] ++ [d₁, d₂].tail
  let s13 := s12 ++ [d₂, d₃].tail
  let s14 := s13 ++ [d₃, d₄].tail
  refine ⟨d₄, s14, ((hs1.append hs2).append hs3).append hs4, by simp [s14, s13, s12], by simp [d₄],
    ?_⟩
  rw [d₃.recolorVertex_of_ne p₂ c₃ h4_ok hp₂y.symm, d₂.recolorVertex_of_ne p₁ c₁ h3_ok hp₁y.symm,
    d₁.recolorVertex_of_ne v c₂ h2_ok hvy.ne']
  simp [d₁]

/-- Peels a downward-closed subset `R ⊆ C'` (ordered by distance from `uStar` in `G[C' ∪ {uStar}]`)
using `fixLeaf` on `K_i = Kset \ (C' \ R)`, recolouring all of `R` to match `b₁` while keeping
`q, y` and `C' \ R` fixed, in at most `R.card * (3 * |V| - 4)` steps. -/
private lemma peel_component_fixLeaf [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (hplus : IsPlusList G L 1)
    {v q y uStar : V} (hvq : G.Adj v q) (hvy : G.Adj v y) (hqy : q ≠ y)
    {C' Kset : Set V}
    (hvK : v ∈ Kset) (hvC : v ∉ C') (huStarK : uStar ∈ Kset) (huStarC : uStar ∉ C')
    (hqK : q ∉ Kset) (hyK : y ∉ Kset)
    (hCK : ∀ u ∈ C', u ∈ Kset)
    (hbdryC : ∀ u ∈ C', ∀ t ∉ C', G.Adj u t → t = uStar)
    (hreach_vu : (G.induce (Kset \ C')).Reachable ⟨v, ⟨hvK, hvC⟩⟩ ⟨uStar, ⟨huStarK, huStarC⟩⟩)
    (hreach_D : ∀ (u : V) (hu : u ∈ C'),
      (G.induce (C' ∪ ({uStar} : Set V))).Reachable ⟨uStar, Or.inr rfl⟩ ⟨u, Or.inl hu⟩)
    {b₁ : G.Coloring α} (hb₁ : b₁.RespectsList L) :
    ∀ (k : ℕ) (R : Finset V), R.card = k →
      (∀ u ∈ R, u ∈ C') →
      (∀ u ∈ R, ∀ (hu : u ∈ C'), ∀ (t : V) (ht : t ∈ C'),
        (G.induce (C' ∪ ({uStar} : Set V))).dist ⟨uStar, Or.inr rfl⟩ ⟨t, Or.inl ht⟩ <
        (G.induce (C' ∪ ({uStar} : Set V))).dist ⟨uStar, Or.inr rfl⟩ ⟨u, Or.inl hu⟩ → t ∈ R) →
      ∀ (cur : G.Coloring α), cur.RespectsList L → cur q = cur y →
        (∀ t ∈ C', t ∉ R → cur t = b₁ t) →
        ∃ (fin : G.Coloring α) (seq : List (G.Coloring α)),
          IsListRecoloringSeqFrom L cur fin seq ∧
          seq.length - 1 ≤ k * (3 * Fintype.card V - 4) ∧
          fin q = cur q ∧ fin y = cur y ∧
          ∀ t ∈ C', fin t = b₁ t := by
  classical
  intro k
  induction k with
  | zero =>
    intro R hk _ _ cur hcur _ hagree
    have hR0 : R = ∅ := Finset.card_eq_zero.mp hk
    refine ⟨cur, [cur], IsListRecoloringSeqFrom.refl hcur, by simp, rfl, rfl, fun t htC ↦ ?_⟩
    exact hagree t htC (hR0 ▸ Finset.notMem_empty t)
  | succ k ih =>
    intro R hk hRC hdown cur hcur hqy_eq hagree
    let D : Set V := C' ∪ ({uStar} : Set V)
    have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
    let distU : V → ℕ := fun u ↦
      if hu : u ∈ D then (G.induce D).dist ⟨uStar, Or.inr rfl⟩ ⟨u, hu⟩ else 0
    obtain ⟨z, hzR, hz_max⟩ := Finset.exists_max_image R distU hRne
    have hzC : z ∈ C' := hRC z hzR
    let Ki : Set V := {u : V | u ∈ Kset ∧ (u ∈ C' → u ∈ R)}
    have hvKi : v ∈ Ki := ⟨hvK, fun h ↦ absurd h hvC⟩
    have huStarKi : uStar ∈ Ki := ⟨huStarK, fun h ↦ absurd h huStarC⟩
    have hzKi : z ∈ Ki := ⟨hCK z hzC, fun _ ↦ hzR⟩
    have hqKi : q ∉ Ki := fun h ↦ hqK h.1
    have hyKi : y ∉ Ki := fun h ↦ hyK h.1
    have hreach_vu_Ki : (G.induce Ki).Reachable ⟨v, hvKi⟩ ⟨uStar, huStarKi⟩ := by
      obtain ⟨wvu⟩ := hreach_vu
      let wG : G.Walk v uStar := wvu.map (Embedding.induce (Kset \ C')).toHom
      have hwG_in : ∀ u ∈ wG.support, u ∈ Ki := fun u hu ↦ by
        obtain ⟨⟨huK, huC⟩, _⟩ := leafRay_mem_support_map_induce hu
        exact ⟨huK, fun h ↦ absurd h huC⟩
      exact ⟨wG.induce Ki hwG_in⟩
    have hreach_uz_Ki : (G.induce Ki).Reachable ⟨uStar, huStarKi⟩ ⟨z, hzKi⟩ := by
      obtain ⟨Q, hQlen⟩ := (hreach_D z hzC).exists_walk_length_eq_dist
      let QG : G.Walk uStar z := Q.map (Embedding.induce D).toHom
      have hQG_in : ∀ u ∈ QG.support, u ∈ Ki := fun u hu ↦ by
        obtain ⟨huD, huQ⟩ := leafRay_mem_support_map_induce hu
        rcases huD with huC | rfl
        · by_cases huz : u = z
          · exact huz ▸ hzKi
          · have hneq : (⟨u, Or.inl huC⟩ : D) ≠ ⟨z, Or.inl hzC⟩ := fun h ↦
              huz (congrArg Subtype.val h)
            have hdrop_pos : 1 ≤ (Q.dropUntil ⟨u, Or.inl huC⟩ huQ).length :=
              Walk.not_nil_iff_lt_length.mp fun hn ↦ hneq hn.eq
            have hspec := Walk.take_spec Q huQ
            have hsum : (Q.takeUntil ⟨u, Or.inl huC⟩ huQ).length +
                (Q.dropUntil ⟨u, Or.inl huC⟩ huQ).length = Q.length := by
              rw [← Walk.length_append, hspec]
            have hlt : (G.induce D).dist ⟨uStar, Or.inr rfl⟩ ⟨u, Or.inl huC⟩ <
                (G.induce D).dist ⟨uStar, Or.inr rfl⟩ ⟨z, Or.inl hzC⟩ := by
              have hle : (G.induce D).dist ⟨uStar, Or.inr rfl⟩ ⟨u, Or.inl huC⟩ ≤
                  (Q.takeUntil ⟨u, Or.inl huC⟩ huQ).length := SimpleGraph.dist_le _
              change Q.length = (G.induce D).dist ⟨uStar, Or.inr rfl⟩ ⟨z, Or.inl hzC⟩ at hQlen
              omega
            exact ⟨hCK u huC, fun _ ↦ hdown z hzR hzC u huC hlt⟩
        · exact huStarKi
      exact ⟨QG.induce Ki hQG_in⟩
    obtain ⟨Pi, hPi⟩ := (hreach_vu_Ki.trans hreach_uz_Ki).exists_walk_length_eq_dist
    let LKi := listRestrict G L cur Ki
    have hplusKi : IsPlusList (G.induce Ki) LKi 1 := leafRay_isPlusList_listRestrict hplus cur Ki
    have hv2Ki : IsPlusListAt (G.induce Ki) LKi 2 ⟨v, hvKi⟩ :=
      leafRay_isPlusListAt_listRestrict_plusTwo_of_eq cur Ki (hplus v) hqy hvq hvy hqKi hyKi hqy_eq
    have hb₁z_LKi : b₁ z ∈ LKi ⟨z, hzKi⟩ := by
      refine mem_listRestrict_iff.mpr ⟨hb₁ z, fun t hzt htKi ↦ ?_⟩
      by_cases htC : t ∈ C'
      · have htR : t ∉ R := fun h ↦ htKi ⟨hCK t htC, fun _ ↦ h⟩
        rw [hagree t htC htR]
        exact (b₁.valid hzt).symm
      · exact absurd ((hbdryC z hzC t htC hzt) ▸ huStarKi) htKi
    let S0 : Finset Ki := {⟨z, hzKi⟩}
    let c0 : ((G.induce Ki).induce (S0 : Set Ki)).Coloring α :=
      Coloring.mk (fun _ ↦ b₁ z) fun {p₁ p₂} h ↦ by
        have h1 : p₁.1 = ⟨z, hzKi⟩ := Finset.mem_singleton.mp p₁.2
        have h2 : p₂.1 = ⟨z, hzKi⟩ := Finset.mem_singleton.mp p₂.2
        exact absurd (Subtype.ext (h1.trans h2.symm)) h.ne
    have hc0L : c0.RespectsList (fun u ↦ LKi u.1) := fun u ↦ by
      have hu : u.1 = ⟨z, hzKi⟩ := Finset.mem_singleton.mp u.2
      change b₁ z ∈ LKi u.1
      rw [hu]; exact hb₁z_LKi
    obtain ⟨bKi, hbKiL, hbKi_z⟩ := exists_respectsList_extending_all hplusKi S0 c0 hc0L
    have hbKi_z' : bKi ⟨z, hzKi⟩ = b₁ z := hbKi_z ⟨⟨z, hzKi⟩, Finset.mem_singleton_self _⟩
    obtain ⟨c1, s1, hs1, hc1_z, _, _, hl1⟩ :=
      fixLeaf hplusKi hv2Ki (induce_respectsList_listRestrict hcur Ki) hbKiL Pi hPi
    obtain ⟨hc1', s1G, hs1G, hl1G, _⟩ := lift_listRecoloringSeq_of_induce hcur hs1
    let cur₁ := overrideColoring cur Ki c1 hc1'
    have hcur₁L : cur₁.RespectsList L := hs1G.2 cur₁ (List.mem_of_getLast? hs1G.1.2.2)
    have hcur₁_q : cur₁ q = cur q := overrideColoring_apply_notMem cur c1 hc1' hqKi
    have hcur₁_y : cur₁ y = cur y := overrideColoring_apply_notMem cur c1 hc1' hyKi
    have hcur₁_z : cur₁ z = b₁ z := by
      rw [overrideColoring_apply_mem cur c1 hc1' hzKi, hc1_z, hbKi_z']
    have hcard_Ki : Fintype.card Ki + 2 ≤ Fintype.card V := by
      have hsub : (Finset.univ.filter (· ∈ Ki)) ⊆ (Finset.univ.erase q).erase y := by
        intro u hu
        have huKi : u ∈ Ki := (Finset.mem_filter.mp hu).2
        exact Finset.mem_erase.mpr ⟨fun h ↦ hyKi (h ▸ huKi),
          Finset.mem_erase.mpr ⟨fun h ↦ hqKi (h ▸ huKi), Finset.mem_univ u⟩⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hqy.symm, Finset.mem_univ y⟩),
        Finset.card_erase_of_mem (Finset.mem_univ q), Finset.card_univ,
        ← Fintype.card_subtype] at hle
      change Fintype.card Ki ≤ Fintype.card V - 1 - 1 at hle
      have hv_ne_z : v ≠ z := fun h ↦ hvC (h ▸ hzC)
      have h2 : 2 ≤ Fintype.card V := by
        have hp : ({v, z} : Finset V).card ≤ Fintype.card V :=
          (Finset.card_le_card (Finset.subset_univ _)).trans_eq Finset.card_univ
        rwa [Finset.card_pair hv_ne_z] at hp
      omega
    have hl1G_bound : s1G.length - 1 ≤ 3 * Fintype.card V - 4 := by
      have hdeg_lt : (G.induce Ki).degree ⟨z, hzKi⟩ < Fintype.card Ki :=
        (G.induce Ki).degree_lt_card_verts ⟨z, hzKi⟩
      have hPi_lt : Pi.length < Fintype.card Ki := (Pi.isPath_of_length_eq_dist hPi).length_lt
      have hKi2 : 2 ≤ Fintype.card Ki := by
        have hp : ({⟨v, hvKi⟩, ⟨z, hzKi⟩} : Finset Ki).card ≤ Fintype.card Ki :=
          (Finset.card_le_card (Finset.subset_univ _)).trans_eq Finset.card_univ
        have hvzKi : (⟨v, hvKi⟩ : Ki) ≠ ⟨z, hzKi⟩ := fun h ↦ hvC (Subtype.mk.inj h ▸ hzC)
        rw [Finset.card_pair hvzKi] at hp
        exact hp
      rw [hl1G]
      omega
    let R' := R.erase z
    have hR'card : R'.card = k := by rw [Finset.card_erase_of_mem hzR, hk]; omega
    have hR'C : ∀ u ∈ R', u ∈ C' := fun u hu ↦ hRC u (Finset.mem_of_mem_erase hu)
    have hR'down : ∀ u ∈ R', ∀ (hu : u ∈ C'), ∀ (t : V) (ht : t ∈ C'),
        (G.induce D).dist ⟨uStar, Or.inr rfl⟩ ⟨t, Or.inl ht⟩ <
        (G.induce D).dist ⟨uStar, Or.inr rfl⟩ ⟨u, Or.inl hu⟩ → t ∈ R' := by
      intro u huR' huC t htC hlt
      have huR : u ∈ R := Finset.mem_of_mem_erase huR'
      have htR : t ∈ R := hdown u huR huC t htC hlt
      have hle_max : distU u ≤ distU z := hz_max u huR
      have hdu : distU u = (G.induce D).dist ⟨uStar, Or.inr rfl⟩ ⟨u, Or.inl huC⟩ := by
        simp [distU, show u ∈ D from Or.inl huC]
      have hdz : distU z = (G.induce D).dist ⟨uStar, Or.inr rfl⟩ ⟨z, Or.inl hzC⟩ := by
        simp [distU, show z ∈ D from Or.inl hzC]
      have htz : t ≠ z := fun h ↦ by subst h; omega
      exact Finset.mem_erase.mpr ⟨htz, htR⟩
    have hagree' : ∀ t ∈ C', t ∉ R' → cur₁ t = b₁ t := by
      intro t htC htR'
      by_cases htz : t = z
      · exact htz ▸ hcur₁_z
      · have htR : t ∉ R := fun h ↦ htR' (Finset.mem_erase.mpr ⟨htz, h⟩)
        have htKi : t ∉ Ki := fun h ↦ htR (h.2 htC)
        rw [overrideColoring_apply_notMem cur c1 hc1' htKi]
        exact hagree t htC htR
    obtain ⟨fin, s2G, hs2G, hl2G, hfin_q, hfin_y, hfin_C⟩ :=
      ih R' hR'card hR'C hR'down cur₁ hcur₁L (by rw [hcur₁_q, hcur₁_y, hqy_eq]) hagree'
    refine ⟨fin, s1G ++ s2G.tail, hs1G.append hs2G, ?_, hfin_q.trans hcur₁_q,
      hfin_y.trans hcur₁_y, hfin_C⟩
    rw [append_length_sub_one hs1G.1.ne_nil hs2G.1.ne_nil]
    have hm : (k + 1) * (3 * Fintype.card V - 4) =
        (3 * Fintype.card V - 4) + k * (3 * Fintype.card V - 4) := by ring
    omega

/-- Subcase B2 of the all-`K_2`-endblocks reduction: `P` has length `1` (`deg_G(y) = 1`,
`N_G(v) \ {y}` is a clique of size `≥ 2`, `w` is a cut-vertex if any vertex of `N_G(v) \ {y}` is,
and `5 ≤ |V|`). -/
private lemma subcase_B2 [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (hconn : G.Connected) (hplus : IsPlusList G L 1)
    (hno2 : ∀ u : V, ¬ IsPlusListAt G L 2 u)
    (hallK2 : ∀ B : Set V, G.IsBlock B → (∃! c : V, c ∈ B ∧ G.IsCutVertex c) →
      ∃ u v : V, u ≠ v ∧ B = {u, v})
    {v w x y : V} (hv_deg : 3 ≤ G.degree v) (hy_deg : G.degree y = 1)
    (hvy : G.Adj v y) (hvw : G.Adj v w) (hvx : G.Adj v x)
    (hwx : w ≠ x) (hadjwx : G.Adj w x) (hwy : w ≠ y) (hxy : x ≠ y)
    (hclique : ∀ u₁ u₂ : V, G.Adj v u₁ → G.Adj v u₂ → u₁ ≠ y → u₂ ≠ y → u₁ ≠ u₂ → G.Adj u₁ u₂)
    (hw_cut_pref : (∃ u : V, G.Adj v u ∧ u ≠ y ∧ G.IsCutVertex u) → G.IsCutVertex w)
    (hcardV : 5 ≤ Fintype.card V)
    {a b : G.Coloring α} (ha : a.RespectsList L) (hb : b.RespectsList L)
    (hua : IsColoringUnfrozen G L a) (hub : IsColoringUnfrozen G L b)
    (hIH : ∀ (S : Set V) [Fintype S] [DecidableRel (G.induce S).Adj],
      Fintype.card S < Fintype.card V → (G.induce S).Connected →
      (∃ u : S, 3 ≤ (G.induce S).degree u) →
      ∀ (L' : S → Finset α), IsPlusList (G.induce S) L' 1 →
      ∀ (a' b' : (G.induce S).Coloring α),
        a'.RespectsList L' → b'.RespectsList L' →
        IsColoringUnfrozen (G.induce S) L' a' → IsColoringUnfrozen (G.induce S) L' b' →
        ∃ seq : List ((G.induce S).Coloring α),
          IsListRecoloringSeqFrom L' a' b' seq ∧ seq.length - 1 ≤ 10 * Fintype.card S ^ 2) :
    ∃ seq : List (G.Coloring α),
      IsListRecoloringSeqFrom L a b seq ∧ seq.length - 1 ≤ 10 * Fintype.card V ^ 2 := by
  classical
  -- Step 0: Construct block `B` containing `{v} ∪ (N_G(v) \ {y})` and cut-vertex `u₀ ∈ B \ {v}`.
  have htri_block : ∀ (p q r : V), G.Adj p q → G.Adj p r → G.Adj q r →
      ∃ C : Set V, G.IsBlock C ∧ p ∈ C ∧ q ∈ C ∧ r ∈ C := fun p q r hpq hpr hqr ↦ by
    let T : Set V := {p, q, r}
    have hT_adj : ∀ s t : T, s ≠ t → (G.induce T).Adj s t := by
      rintro ⟨s, hs⟩ ⟨t, ht⟩ hne
      have hne' : s ≠ t := fun h ↦ hne (Subtype.ext h)
      simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hs ht
      change G.Adj s t
      rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
        (first | exact absurd rfl hne' | exact hpq | exact hpr | exact hqr |
          exact hpq.symm | exact hpr.symm | exact hqr.symm)
    have hT_conn : (G.induce T).Connected := Connected.mk fun s t ↦ by
      by_cases hst : s = t
      · exact hst ▸ Reachable.refl _
      · exact Adj.reachable (hT_adj s t hst)
    have hT_nocut : ∀ c : T, ¬ (G.induce T).IsCutVertex c := fun c hc ↦ by
      rw [isCutVertex_iff_exists_forall_walk_mem_support] at hc
      obtain ⟨s₁, s₂, h1, h2, -, hsep⟩ := hc
      by_cases h12 : s₁ = s₂
      · subst h12; exact h1 (List.mem_singleton.mp (hsep Walk.nil)).symm
      · have hmem := hsep (Walk.cons (hT_adj s₁ s₂ h12) Walk.nil)
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hmem
        exact hmem.elim h1.symm h2.symm
    obtain ⟨C, hC, hTC⟩ := exists_isBlock_superset hT_conn hT_nocut
    exact ⟨C, hC, hTC (by simp [T]), hTC (by simp [T]), hTC (by simp [T])⟩
  obtain ⟨B, hB, hvB, hwB, hxB⟩ := htri_block v w x hvw hvx hadjwx
  have hNv_sub_B : ∀ u : V, G.Adj v u → u ≠ y → u ∈ B := fun u hvu huy ↦ by
    by_cases huw : u = w
    · exact huw ▸ hwB
    · obtain ⟨C, hC, hvC, hwC, huC⟩ :=
        htri_block v w u hvw hvu (hclique w u hvw hvu hwy huy (Ne.symm huw))
      exact (hB.eq_of_adj_mem hC hvw hvB hwB hvC hwC) ▸ huC
  have hyB : y ∉ B := fun hyB_in ↦ by
    obtain ⟨p, hp⟩ := exists_walk_forall_mem_support_mem_and_ne hB.connected hB.not_isCutVertex
      hyB_in hwB hvy.ne' hvw.ne'
    have hne : ¬ p.Nil := fun hn ↦ hwy hn.eq.symm
    have hvsnd : p.snd = v := leafRay_adj_eq_of_deg_one hy_deg hvy.symm (p.adj_snd hne)
    exact (hp p.snd (Walk.getVert_mem_support p 1)).2 hvsnd
  have hv_cut : G.IsCutVertex v := by
    rw [isCutVertex_iff_exists_forall_walk_mem_support]
    refine ⟨y, w, hvy.ne', hvw.ne', hconn y w, fun p ↦ ?_⟩
    have hne : ¬ p.Nil := fun hn ↦ hwy hn.eq.symm
    have hvsnd : p.snd = v := leafRay_adj_eq_of_deg_one hy_deg hvy.symm (p.adj_snd hne)
    exact hvsnd ▸ Walk.getVert_mem_support p 1
  have hex_u₀ : ∃ u₀ ∈ B, u₀ ≠ v ∧ G.IsCutVertex u₀ := by
    by_contra hno; push Not at hno
    have huniq : ∃! c : V, c ∈ B ∧ G.IsCutVertex c :=
      ⟨v, ⟨hvB, hv_cut⟩, fun c ⟨hcB, hc⟩ ↦ by_contra fun hcv ↦ hno c hcB hcv hc⟩
    obtain ⟨p₁, p₂, -, hBeq⟩ := hallK2 B hB huniq
    have hv' : v = p₁ ∨ v = p₂ := by simpa [hBeq] using hvB
    have hw' : w = p₁ ∨ w = p₂ := by simpa [hBeq] using hwB
    have hx' : x = p₁ ∨ x = p₂ := by simpa [hBeq] using hxB
    rcases hv' with h0 | h0 <;> rcases hw' with h1 | h1 <;> rcases hx' with h2 | h2 <;>
      (first | exact hvw.ne (h0.trans h1.symm) | exact hvx.ne (h0.trans h2.symm) |
        exact hwx (h1.trans h2.symm))
  obtain ⟨u₀, hu₀B, hu₀v, hu₀_cut⟩ := hex_u₀
  let S : Set V := ({y}ᶜ : Set V)
  have hvS : v ∈ S := hvy.ne
  have hwS : w ∈ S := hwy
  have hxS : x ∈ S := hxy
  have hu₀S : u₀ ∈ S := fun h ↦ hyB (h ▸ hu₀B)
  have hconnS : (G.induce S).Connected :=
    leafRay_connected_induce_compl_of_unique_boundary hconn hvS fun u hu t _ hut ↦
      leafRay_adj_eq_of_deg_one hy_deg hvy.symm (hu ▸ hut)
  have hcardS : Fintype.card S = Fintype.card V - 1 := by
    have h := Fintype.card_subtype_compl (· ∈ ({y} : Set V))
    have hs : Fintype.card {u : V // u ∈ ({y} : Set V)} = 1 := by
      have hf : Finset.univ.filter (fun u : V ↦ u ∈ ({y} : Set V)) = {y} := by ext u; simp
      rw [Fintype.card_subtype, hf, Finset.card_singleton]
    change Fintype.card {u // u ∉ ({y} : Set V)} = Fintype.card V - 1
    omega
  -- Show `(G.induce S).degree ⟨u₀, hu₀S⟩ ≥ 3` (2 neighbours in `B`, 1 outside `B`, none `y`).
  have hdeg_u₀S : 3 ≤ (G.induce S).degree ⟨u₀, hu₀S⟩ := by
    obtain ⟨B₁, B₂, hB₁, hB₂, hB₁₂, hu₀B₁, hu₀B₂⟩ := hu₀_cut.exists_isBlock_ne
    have hex_Bout : ∃ C : Set V, G.IsBlock C ∧ C ≠ B ∧ u₀ ∈ C := by
      by_cases h1 : B₁ = B
      · exact ⟨B₂, hB₂, fun h ↦ hB₁₂ (h1.trans h.symm), hu₀B₂⟩
      · exact ⟨B₁, hB₁, h1, hu₀B₁⟩
    obtain ⟨C, hC, hCB, hu₀C⟩ := hex_Bout
    obtain ⟨t₃, ht₃C, hu₀t₃⟩ := hC.exists_adj_of_ne hB hCB hu₀C hu₀B
    have ht₃B : t₃ ∉ B := fun ht₃_in ↦ hCB (hC.eq_of_adj_mem hB hu₀t₃ hu₀C ht₃C hu₀B ht₃_in)
    obtain ⟨t₁, ht₁B, hu₀t₁⟩ := hB.exists_adj_of_ne hC hCB.symm hu₀B hu₀C
    have hex_b : ∃ b₀ ∈ B, b₀ ≠ u₀ ∧ b₀ ≠ t₁ := by
      by_cases hv1 : v ≠ t₁
      · exact ⟨v, hvB, hu₀v.symm, hv1⟩
      · push Not at hv1; subst hv1
        by_cases hw1 : w ≠ u₀
        · exact ⟨w, hwB, hw1, hvw.ne'⟩
        · exact ⟨x, hxB, fun h ↦ hwx ((not_not.mp hw1).trans h.symm), hvx.ne'⟩
    obtain ⟨b₀, hb₀B, hb₀u₀, hb₀t₁⟩ := hex_b
    obtain ⟨q, hq⟩ := exists_walk_forall_mem_support_mem_and_ne hB.connected hB.not_isCutVertex
      hu₀B hb₀B hu₀t₁.ne hb₀t₁
    have hq_ne : ¬ q.Nil := fun hn ↦ hb₀u₀ hn.eq.symm
    let t₂ := q.snd
    have hu₀t₂ : G.Adj u₀ t₂ := q.adj_snd hq_ne
    have ht₂B : t₂ ∈ B := (hq t₂ (Walk.getVert_mem_support q 1)).1
    have ht₂_ne1 : t₂ ≠ t₁ := (hq t₂ (Walk.getVert_mem_support q 1)).2
    have ht₁_ne3 : t₁ ≠ t₃ := fun h ↦ ht₃B (h ▸ ht₁B)
    have ht₂_ne3 : t₂ ≠ t₃ := fun h ↦ ht₃B (h ▸ ht₂B)
    have hnoy : ∀ t : V, G.Adj u₀ t → t ∈ S := fun t hu₀t hty ↦
      hu₀v (leafRay_adj_eq_of_deg_one hy_deg hvy.symm (hty ▸ hu₀t).symm)
    let f3 : Finset S := {⟨t₁, hnoy t₁ hu₀t₁⟩, ⟨t₂, hnoy t₂ hu₀t₂⟩, ⟨t₃, hnoy t₃ hu₀t₃⟩}
    have hsub : f3 ⊆ (G.induce S).neighborFinset ⟨u₀, hu₀S⟩ := by
      intro s hs; simp only [f3, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · exact (mem_neighborFinset _ _ _).mpr hu₀t₁
      · exact (mem_neighborFinset _ _ _).mpr hu₀t₂
      · exact (mem_neighborFinset _ _ _).mpr hu₀t₃
    have hcard3 : f3.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair]
      · exact fun h ↦ ht₂_ne3 (congrArg Subtype.val h)
      · simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, not_or]
        exact ⟨ht₂_ne1.symm, ht₁_ne3⟩
    have hc := Finset.card_le_card hsub
    rw [hcard3, (G.induce S).card_neighborFinset_eq_degree] at hc
    exact hc
  -- Steps 1-3: Move unfrozenness to `w` in `a` (`a₁`) and to `v` in `b` (`b₁`), then recolour `J`.
  obtain ⟨a₁, sA, hsA, hwa₁, hlA⟩ :=
    exists_unfrozen_at_of_isColoringUnfrozen hconn hplus ha hua w
  obtain ⟨b₁, sB, hsB, hvb₁, hlB⟩ :=
    exists_unfrozen_at_of_isColoringUnfrozen hconn hplus hb hub v
  have ha₁L : a₁.RespectsList L := hsA.2 a₁ (List.mem_of_getLast? hsA.1.2.2)
  have hb₁L : b₁.RespectsList L := hsB.2 b₁ (List.mem_of_getLast? hsB.1.2.2)
  obtain ⟨a₂, sJ, hsJ, hlJ, ha₂y, ha₂v_notLy, _⟩ :=
    four_vertex_recolor_to_match_y hplus hno2 hy_deg hvy hvw hvx hwx hwy hxy ha₁L hb₁L hwa₁
  have ha₂L : a₂.RespectsList L := hsJ.2 a₂ (List.mem_of_getLast? hsJ.1.2.2)
  -- Step 4: If `a₂|_S` is unfrozen, apply `hIH` on `S = {y}ᶜ`.
  by_cases hunfS : IsColoringUnfrozen (G.induce S) (listRestrict G L a₂ S) (a₂.induce S)
  · have hlr_eq : listRestrict G L a₂ S = listRestrict G L b₁ S :=
      leafRay_listRestrict_eq_of_eq_compl fun t ht ↦ by
        have hty : t = y := not_not.mp ht; exact hty ▸ ha₂y
    obtain ⟨sS, hsS, hlS⟩ := hIH S (by omega) hconnS ⟨⟨u₀, hu₀S⟩, hdeg_u₀S⟩
      (listRestrict G L a₂ S) (leafRay_isPlusList_listRestrict hplus a₂ S)
      (a₂.induce S) (b₁.induce S) (induce_respectsList_listRestrict ha₂L S)
      (hlr_eq ▸ induce_respectsList_listRestrict hb₁L S) hunfS
      ⟨⟨v, hvS⟩, hlr_eq ▸ isVertexUnfrozen_induce_of_isVertexUnfrozen hvS hvb₁⟩
    obtain ⟨hbS', s₃, hs₃, hl₃, _⟩ := lift_listRecoloringSeq_of_induce ha₂L hsS
    rw [leafRay_overrideColoring_induce_eq hbS' fun t ht ↦ by
      have hty : t = y := not_not.mp ht; exact hty ▸ ha₂y] at hs₃
    let s12 := sA ++ sJ.tail; let s123 := s12 ++ s₃.tail; let seq := s123 ++ sB.reverse.tail
    have hs12 := hsA.append hsJ; have hs123 := hs12.append hs₃
    refine ⟨seq, hs123.append hsB.reverse, ?_⟩
    rw [append_length_sub_one hs123.1.ne_nil hsB.reverse.1.ne_nil,
      append_length_sub_one hs12.1.ne_nil hs₃.1.ne_nil,
      append_length_sub_one hsA.1.ne_nil hsJ.1.ne_nil, List.length_reverse, hl₃]
    rw [hcardS] at hlS; have hkey := arith_step_compl hcardV; omega
  -- Step 5: `a₂|_S` is frozen on `S = {y}ᶜ`.
  · have hfrS : ∀ u : S, ¬ IsVertexUnfrozen (G.induce S) (listRestrict G L a₂ S)
        (a₂.induce S) u := fun u hu ↦ hunfS ⟨u, hu⟩
    have hplusS := leafRay_isPlusList_listRestrict hplus a₂ S
    have ha₂S := induce_respectsList_listRestrict ha₂L S
    obtain ⟨hv_card, hv_surj, hv_inj, hv_mem⟩ :=
      frozen_vertex_bijection (hplusS ⟨v, hvS⟩) ha₂S (hfrS ⟨v, hvS⟩)
    set c₁ := a₂ v; set c₂ := a₂ y; set c₃ := a₂ w; set c₄ := a₂ x
    have hLy_card : (L y).card = 2 := by
      have h := leafRay_card_list_eq_deg_add_one hplus hno2 y; omega
    obtain ⟨cy, hcy_Ly, hcy_ne2⟩ :=
      leafRay_exists_mem_notMem_finset (S := L y) (T := {c₂}) (by simp; omega)
    have hcy2 : cy ≠ c₂ := fun h ↦ hcy_ne2 (by simp [h])
    have hcy1 : cy ≠ c₁ := fun h ↦ ha₂v_notLy (h ▸ hcy_Ly)
    -- Subcase B2.1: `cy ∉ L v` → recolour `y → cy`, `keyLemma` on `S`, recolour `y → b₁ y`.
    by_cases hcy_Lv : cy ∈ L v
    swap
    · have h1_ok : ∀ u : V, G.Adj y u → a₂ u ≠ cy := fun u hyu ↦ by
        rw [leafRay_adj_eq_of_deg_one hy_deg hvy.symm hyu]; exact hcy1.symm
      let a₃ := a₂.recolorVertex y cy h1_ok
      have hs23 := IsListRecoloringSeqFrom.of_recolorVertex ha₂L y cy h1_ok hcy_Ly
      have ha₃L : a₃.RespectsList L := hs23.2 a₃ (by simp [a₃])
      have ha₃y : a₃ y = cy := by simp [a₃]
      have hv2S : IsPlusListAt (G.induce S) (listRestrict G L a₃ S) 2 ⟨v, hvS⟩ :=
        leafRay_isPlusListAt_listRestrict_plusTwo_of_notMem a₃ S (v := ⟨v, hvS⟩) (hplus v)
          (u := y) hvy (by simp [S]) (ha₃y.symm ▸ hcy_Lv)
      have hb₁_res : (b₁.induce S).RespectsList (listRestrict G L a₃ S) := fun u ↦ by
        refine mem_listRestrict_iff.mpr ⟨hb₁L u.1, fun t hut htS ↦ ?_⟩
        have hty : t = y := not_not.mp htS; subst hty
        have huv : u.1 = v := leafRay_adj_eq_of_deg_one hy_deg hvy.symm hut.symm
        change a₃ t ≠ b₁ u.1; rw [ha₃y, huv]; exact fun h ↦ hcy_Lv (h ▸ hb₁L v)
      obtain ⟨sK, hsK, hlK⟩ := keyLemma_exists_seq hconnS
        (leafRay_isPlusList_listRestrict hplus a₃ S) ⟨⟨v, hvS⟩, hv2S⟩
        (induce_respectsList_listRestrict ha₃L S) hb₁_res
      obtain ⟨hbK', s₃, hs₃, hl₃, _⟩ := lift_listRecoloringSeq_of_induce ha₃L hsK
      let a₄ := overrideColoring a₃ S (b₁.induce S) hbK'
      have ha₄L : a₄.RespectsList L := hs₃.2 a₄ (List.mem_of_getLast? hs₃.1.2.2)
      have hfin_ok : ∀ u : V, G.Adj y u → a₄ u ≠ b₁ y := fun u hyu ↦ by
        have huv : u = v := leafRay_adj_eq_of_deg_one hy_deg hvy.symm hyu; subst huv
        rw [overrideColoring_apply_mem a₃ (b₁.induce S) hbK' hvS]; exact b₁.valid hvy
      have hs4 := IsListRecoloringSeqFrom.of_recolorVertex ha₄L y (b₁ y) hfin_ok (hb₁L y)
      have ha₅_eq : a₄.recolorVertex y (b₁ y) hfin_ok = b₁ := by
        ext u; by_cases huy : u = y
        · subst huy; simp
        · rw [a₄.recolorVertex_of_ne y (b₁ y) hfin_ok huy,
            overrideColoring_apply_mem a₃ (b₁.induce S) hbK' huy]; rfl
      rw [ha₅_eq] at hs4
      let s12 := sA ++ sJ.tail; let s123 := s12 ++ [a₂, a₃].tail
      let s1234 := s123 ++ s₃.tail; let s12345 := s1234 ++ [a₄, b₁].tail
      let seq := s12345 ++ sB.reverse.tail
      have hs12 := hsA.append hsJ; have hs123 := hs12.append hs23
      have hs1234 := hs123.append hs₃; have hs12345 := hs1234.append hs4
      refine ⟨seq, hs12345.append hsB.reverse, ?_⟩
      rw [append_length_sub_one hs12345.1.ne_nil hsB.reverse.1.ne_nil,
        append_length_sub_one hs1234.1.ne_nil hs4.1.ne_nil,
        append_length_sub_one hs123.1.ne_nil hs₃.1.ne_nil,
        append_length_sub_one hs12.1.ne_nil hs23.1.ne_nil,
        append_length_sub_one hsA.1.ne_nil hsJ.1.ne_nil, List.length_reverse, hl₃]
      rw [hcardS] at hlK; have hkey := arith_B2_1 hcardV
      simp only [List.length_cons, List.length_nil] at *; omega
    -- Subcase B2.2: `cy ∈ L v`. Find `q, uStar ∈ B \ {v}` with `q ≠ uStar` and `a₃ q = a₃ y = cy`.
    · have hex_qu : ∃ (q uStar : V) (a₃ : G.Coloring α) (s23 : List (G.Coloring α)),
          q ∈ B ∧ q ≠ v ∧ q ≠ y ∧ G.Adj v q ∧
          uStar ∈ B ∧ uStar ≠ v ∧ uStar ≠ q ∧ G.IsCutVertex uStar ∧
          IsListRecoloringSeqFrom L a₂ a₃ s23 ∧ s23.length - 1 ≤ 4 ∧
          a₃ q = cy ∧ a₃ y = cy := by
        have hstep1 : ∀ (q : V) (hqy : q ≠ y), a₂ q = cy →
            ∃ (a₃ : G.Coloring α) (s23 : List (G.Coloring α)),
              IsListRecoloringSeqFrom L a₂ a₃ s23 ∧ s23.length - 1 ≤ 4 ∧
              a₃ q = cy ∧ a₃ y = cy := fun q hqy hqeq ↦ by
          have h1_ok : ∀ u : V, G.Adj y u → a₂ u ≠ cy := fun u hyu ↦ by
            rw [leafRay_adj_eq_of_deg_one hy_deg hvy.symm hyu]; exact hcy1.symm
          refine ⟨a₂.recolorVertex y cy h1_ok, [a₂, a₂.recolorVertex y cy h1_ok],
            IsListRecoloringSeqFrom.of_recolorVertex ha₂L y cy h1_ok hcy_Ly, by simp, ?_, by simp⟩
          rw [a₂.recolorVertex_of_ne y cy h1_ok hqy]; exact hqeq
        by_cases hcy3 : cy = c₃
        · by_cases huw : u₀ = w
          · obtain ⟨a₃, s23, hs23, hl23, hqx, hqy'⟩ := paw_four_step_swap hplus hy_deg hvy hvw hvx
              hadjwx hwy hxy ha₂L ha₂v_notLy hfrS (by change c₃ ∈ L y; rwa [← hcy3])
            exact ⟨x, w, a₃, s23, hxB, hvx.ne', hxy, hvx, hwB, hvw.ne', hwx, huw ▸ hu₀_cut,
              hs23, hl23, hqx.trans hcy3.symm, hqy'.trans hcy3.symm⟩
          · obtain ⟨a₃, s23, hs23, hl23, hqw, hqy'⟩ := hstep1 w hwy hcy3.symm
            exact ⟨w, u₀, a₃, s23, hwB, hvw.ne', hwy, hvw, hu₀B, hu₀v, huw, hu₀_cut,
              hs23, hl23, hqw, hqy'⟩
        · by_cases hcy4 : cy = c₄
          · by_cases hux : u₀ = x
            · obtain ⟨a₃, s23, hs23, hl23, hqw, hqy'⟩ := paw_four_step_swap hplus hy_deg hvy hvx hvw
                hadjwx.symm hxy hwy ha₂L ha₂v_notLy hfrS (by change c₄ ∈ L y; rwa [← hcy4])
              exact ⟨w, x, a₃, s23, hwB, hvw.ne', hwy, hvw, hxB, hvx.ne', hwx.symm, hux ▸ hu₀_cut,
                hs23, hl23, hqw.trans hcy4.symm, hqy'.trans hcy4.symm⟩
            · obtain ⟨a₃, s23, hs23, hl23, hqx, hqy'⟩ := hstep1 x hxy hcy4.symm
              exact ⟨x, u₀, a₃, s23, hxB, hvx.ne', hxy, hvx, hu₀B, hu₀v, hux, hu₀_cut,
                hs23, hl23, hqx, hqy'⟩
          · have hcy_inS : cy ∈ listRestrict G L a₂ S ⟨v, hvS⟩ :=
              mem_listRestrict_iff.mpr ⟨hcy_Lv, fun t _ htS ↦ by
                have hty : t = y := not_not.mp htS; rw [hty]; exact hcy2.symm⟩
            obtain ⟨⟨z', hz'S⟩, hvz', hz'eq⟩ := hv_surj cy hcy_inS hcy1
            have hvz'G : G.Adj v z' := hvz'
            have hz'w : z' ≠ w := fun h ↦ hcy3 (by change cy = a₂ w; rw [← h]; exact hz'eq.symm)
            have hz'B : z' ∈ B := hNv_sub_B z' hvz'G hz'S
            obtain ⟨a₃, s23, hs23, hl23, hqz', hqy'⟩ := hstep1 z' hz'S hz'eq
            by_cases hz'cut : G.IsCutVertex z'
            · exact ⟨z', w, a₃, s23, hz'B, hvz'G.ne', hz'S, hvz'G, hwB, hvw.ne', hz'w.symm,
                hw_cut_pref ⟨z', hvz'G, hz'S, hz'cut⟩, hs23, hl23, hqz', hqy'⟩
            · exact ⟨z', u₀, a₃, s23, hz'B, hvz'G.ne', hz'S, hvz'G, hu₀B, hu₀v,
                fun h ↦ hz'cut (h ▸ hu₀_cut), hu₀_cut, hs23, hl23, hqz', hqy'⟩
      obtain ⟨q, uStar, a₃, s23, hqB, hqv, hqy, hvq, huStarB, huStarv, huStarq, huStar_cut,
        hs23, hl23, ha₃q, ha₃y⟩ := hex_qu
      have ha₃L : a₃.RespectsList L := hs23.2 a₃ (List.mem_of_getLast? hs23.1.2.2)
      -- Construct block `B' ≠ B` at `uStar` and component `C'` of `G - uStar` on `B'`'s side.
      obtain ⟨B₁, B₂, hB₁, hB₂, hB₁₂, huB₁, huB₂⟩ := huStar_cut.exists_isBlock_ne
      have hex_B' : ∃ B' : Set V, G.IsBlock B' ∧ B' ≠ B ∧ uStar ∈ B' := by
        by_cases h1 : B₁ = B
        · exact ⟨B₂, hB₂, fun h ↦ hB₁₂ (h1.trans h.symm), huB₂⟩
        · exact ⟨B₁, hB₁, h1, huB₁⟩
      obtain ⟨B', hB', hB'ne, huStarB'⟩ := hex_B'
      obtain ⟨s₀, hs₀B', huStars₀⟩ := hB'.exists_adj_of_ne hB hB'ne huStarB' huStarB
      let C' : Set V := {u : V | ∃ hu : u ≠ uStar,
        (G.induce ({uStar}ᶜ : Set V)).Reachable ⟨s₀, huStars₀.ne'⟩ ⟨u, hu⟩}
      have hs₀C' : s₀ ∈ C' := ⟨huStars₀.ne', Reachable.refl _⟩
      have huStarC' : uStar ∉ C' := fun ⟨h, _⟩ ↦ h rfl
      have hbdryC' : ∀ u ∈ C', ∀ t ∉ C', G.Adj u t → t = uStar := fun u ⟨hu, hr⟩ t ht hut ↦
        by_contra fun htu ↦ ht ⟨htu, hr.trans (Adj.reachable
          (show (G.induce ({uStar}ᶜ : Set V)).Adj ⟨u, hu⟩ ⟨t, htu⟩ from hut))⟩
      have hBC'_disj : ∀ u ∈ B, u ∉ C' := fun u huB ⟨hu, ⟨p⟩⟩ ↦ by
        have hmem := hB'.mem_support_of_ne hB hB'ne huStarB' huStarB hs₀B' huB
          (p.map (Embedding.induce ({uStar}ᶜ : Set V)).toHom)
        exact (leafRay_mem_support_map_induce hmem).1 rfl
      have hvC' : v ∉ C' := hBC'_disj v hvB; have hwC' : w ∉ C' := hBC'_disj w hwB
      have hxC' : x ∉ C' := hBC'_disj x hxB; have hqC' : q ∉ C' := hBC'_disj q hqB
      have hyC' : y ∉ C' := fun hyC ↦ huStarv.symm (hbdryC' y hyC v hvC' hvy.symm)
      -- Construct `Kset`: component of `G - {q, y}` containing `v`.
      let QY : Set V := ({q, y} : Set V)ᶜ
      have hvQY : v ∈ QY := by simp [QY, hvq.ne, hvy.ne]
      let Kset : Set V := {u : V | ∃ hu : u ∈ QY, (G.induce QY).Reachable ⟨v, hvQY⟩ ⟨u, hu⟩}
      have hvK : v ∈ Kset := ⟨hvQY, Reachable.refl _⟩
      have hqK : q ∉ Kset := fun ⟨h, _⟩ ↦ h (by simp)
      have hyK : y ∉ Kset := fun ⟨h, _⟩ ↦ h (by simp)
      obtain ⟨pvu, hpvu⟩ :=
        exists_walk_forall_mem_support_mem_and_ne hB.connected hB.not_isCutVertex
          hvB huStarB hqv.symm huStarq
      have hpvu_QY : ∀ u ∈ pvu.support, u ∈ QY := fun u hu ↦ by
        obtain ⟨huB, huq⟩ := hpvu u hu
        have huy : u ≠ y := fun h ↦ hyB (h ▸ huB)
        simp [QY, huq, huy]
      have huStarK : uStar ∈ Kset :=
        ⟨hpvu_QY uStar (Walk.end_mem_support pvu), ⟨pvu.induce QY hpvu_QY⟩⟩
      have hreach_vu : (G.induce (Kset \ C')).Reachable
          ⟨v, ⟨hvK, hvC'⟩⟩ ⟨uStar, ⟨huStarK, huStarC'⟩⟩ := by
        have hpvu_KC : ∀ u ∈ pvu.support, u ∈ Kset \ C' := fun u hu ↦ by
          obtain ⟨huB, _⟩ := hpvu u hu
          refine ⟨⟨hpvu_QY u hu, ⟨(pvu.takeUntil u hu).induce QY fun t ht ↦
            hpvu_QY t (Walk.support_takeUntil_subset_support pvu hu ht)⟩⟩, hBC'_disj u huB⟩
        exact ⟨pvu.induce (Kset \ C') hpvu_KC⟩
      have hCK : ∀ u ∈ C', u ∈ Kset := fun u ⟨hu, ⟨pu⟩⟩ ↦ by
        let puG : G.Walk s₀ u := pu.map (Embedding.induce ({uStar}ᶜ : Set V)).toHom
        have hpuG_inC : ∀ t ∈ puG.support, t ∈ C' := fun t ht ↦ by
          obtain ⟨htne, htmem⟩ := leafRay_mem_support_map_induce ht
          exact ⟨htne, ⟨pu.takeUntil ⟨t, htne⟩ htmem⟩⟩
        have hpuG_QY : ∀ t ∈ puG.support, t ∈ QY := fun t ht ↦ by
          have htC := hpuG_inC t ht
          have htq : t ≠ q := fun h ↦ hqC' (h ▸ htC)
          have hty : t ≠ y := fun h ↦ hyC' (h ▸ htC)
          simp [QY, htq, hty]
        have hs₀QY : s₀ ∈ QY := hpuG_QY s₀ (Walk.start_mem_support puG)
        have hreach_us : (G.induce QY).Reachable ⟨uStar, huStarK.1⟩ ⟨s₀, hs₀QY⟩ :=
          Adj.reachable huStars₀
        exact ⟨hpuG_QY u (Walk.end_mem_support puG),
          huStarK.2.trans (hreach_us.trans ⟨puG.induce QY hpuG_QY⟩)⟩
      have hreach_D : ∀ (u : V) (hu : u ∈ C'),
          (G.induce (C' ∪ ({uStar} : Set V))).Reachable ⟨uStar, Or.inr rfl⟩ ⟨u, Or.inl hu⟩ := by
        intro u ⟨hu, ⟨pu⟩⟩
        let puG : G.Walk s₀ u := pu.map (Embedding.induce ({uStar}ᶜ : Set V)).toHom
        have hpuG_D : ∀ t ∈ puG.support, t ∈ C' ∪ ({uStar} : Set V) := fun t ht ↦ by
          obtain ⟨htne, htmem⟩ := leafRay_mem_support_map_induce ht
          exact Or.inl ⟨htne, ⟨pu.takeUntil ⟨t, htne⟩ htmem⟩⟩
        have hstep : (G.induce (C' ∪ ({uStar} : Set V))).Reachable
            ⟨uStar, Or.inr rfl⟩ ⟨s₀, Or.inl hs₀C'⟩ := Adj.reachable huStars₀
        exact hstep.trans ⟨puG.induce (C' ∪ ({uStar} : Set V)) hpuG_D⟩
      -- Peel all of `C'` via `peel_component_fixLeaf`.
      let R0 : Finset V := Finset.univ.filter (· ∈ C')
      have hR0_card : R0.card = Fintype.card C' := by rw [Fintype.card_subtype]
      have hr_ge : 1 ≤ Fintype.card C' := Fintype.card_pos_iff.mpr ⟨⟨s₀, hs₀C'⟩⟩
      have hr_le : Fintype.card C' + 4 ≤ Fintype.card V := by
        let four : Finset V := {v, w, x, y}
        have h4card : four.card = 4 := by
          simp [four, hvw.ne, hvx.ne, hvy.ne, hwx, hwy, hxy]
        have hdisj : Disjoint R0 four := Finset.disjoint_left.mpr fun t htR ht4 ↦ by
          have htC : t ∈ C' := (Finset.mem_filter.mp htR).2
          simp only [four, Finset.mem_insert, Finset.mem_singleton] at ht4
          rcases ht4 with rfl | rfl | rfl | rfl
          exacts [hvC' htC, hwC' htC, hxC' htC, hyC' htC]
        have hle := Finset.card_le_card (Finset.subset_univ (R0 ∪ four))
        rw [Finset.card_union_of_disjoint hdisj, hR0_card, h4card, Finset.card_univ] at hle
        exact hle
      obtain ⟨a₄, s34, hs34, hl34, ha₄q, ha₄y, ha₄C'⟩ := peel_component_fixLeaf hplus hvq hvy hqy
        hvK hvC' huStarK huStarC' hqK hyK hCK hbdryC' hreach_vu hreach_D hb₁L
        R0.card R0 rfl (fun u hu ↦ (Finset.mem_filter.mp hu).2)
        (fun _ _ _ t ht _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩)
        a₃ ha₃L (ha₃q.trans ha₃y.symm)
        (fun t htC htR ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ t, htC⟩) htR)
      have ha₄L : a₄.RespectsList L := hs34.2 a₄ (List.mem_of_getLast? hs34.1.2.2)
      -- Apply `hIH` on `S' := C'ᶜ`.
      let S' : Set V := C'ᶜ
      have hvS' : v ∈ S' := hvC'; have hqS' : q ∈ S' := hqC'
      have hyS' : y ∈ S' := hyC'; have huStarS' : uStar ∈ S' := huStarC'
      have hconnS' : (G.induce S').Connected :=
        leafRay_connected_induce_compl_of_unique_boundary hconn huStarS' hbdryC'
      have hcardS' : Fintype.card S' = Fintype.card V - Fintype.card C' := by
        have h := Fintype.card_subtype_compl (· ∈ C')
        have hle := Fintype.card_subtype_le (· ∈ C')
        change Fintype.card {u // u ∉ C'} = Fintype.card V - Fintype.card C'; omega
      have hdeg_vS' : 3 ≤ (G.induce S').degree ⟨v, hvS'⟩ := by
        have hd := leafRay_degree_eq_induce_add_outside (G := G) S' ⟨v, hvS'⟩
        have hout : (G.neighborFinset v).filter (· ∉ S') = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro t ht htS'
          have htC' : t ∈ C' := not_not.mp htS'
          exact huStarv.symm (hbdryC' t htC' v hvC' ((G.mem_neighborFinset v t).mp ht).symm)
        rw [hout, Finset.card_empty, Nat.add_zero] at hd; rw [← hd]; exact hv_deg
      have hlr_eq' : listRestrict G L a₄ S' = listRestrict G L b₁ S' :=
        leafRay_listRestrict_eq_of_eq_compl fun t ht ↦ ha₄C' t (not_not.mp ht)
      have hv_unf4 : IsVertexUnfrozen (G.induce S') (listRestrict G L a₄ S') (a₄.induce S')
          ⟨v, hvS'⟩ :=
        isVertexUnfrozen_of_exists_ne_adj_eq
          (leafRay_isPlusList_listRestrict hplus a₄ S' ⟨v, hvS'⟩) (a₄.induce S')
          (fun (h : (⟨q, hqS'⟩ : S') = ⟨y, hyS'⟩) ↦ hqy (congrArg Subtype.val h)) hvq hvy
          (by change a₄ q = a₄ y; rw [ha₄q, ha₄y, ha₃q, ha₃y])
      obtain ⟨sS', hsS', hlS'⟩ := hIH S' (by omega) hconnS' ⟨⟨v, hvS'⟩, hdeg_vS'⟩
        (listRestrict G L a₄ S') (leafRay_isPlusList_listRestrict hplus a₄ S')
        (a₄.induce S') (b₁.induce S') (induce_respectsList_listRestrict ha₄L S')
        (hlr_eq' ▸ induce_respectsList_listRestrict hb₁L S') ⟨⟨v, hvS'⟩, hv_unf4⟩
        ⟨⟨v, hvS'⟩, hlr_eq' ▸ isVertexUnfrozen_induce_of_isVertexUnfrozen hvS' hvb₁⟩
      obtain ⟨hbS'', s₄, hs₄, hl₄, _⟩ := lift_listRecoloringSeq_of_induce ha₄L hsS'
      rw [leafRay_overrideColoring_induce_eq hbS'' fun t ht ↦ ha₄C' t (not_not.mp ht)] at hs₄
      let s12 := sA ++ sJ.tail
      let s123 := s12 ++ s23.tail
      let s1234 := s123 ++ s34.tail
      let s12345 := s1234 ++ s₄.tail
      let seq := s12345 ++ sB.reverse.tail
      have hs12 := hsA.append hsJ
      have hs123 := hs12.append hs23
      have hs1234 := hs123.append hs34
      have hs12345 := hs1234.append hs₄
      refine ⟨seq, hs12345.append hsB.reverse, ?_⟩
      rw [append_length_sub_one hs12345.1.ne_nil hsB.reverse.1.ne_nil,
        append_length_sub_one hs1234.1.ne_nil hs₄.1.ne_nil,
        append_length_sub_one hs123.1.ne_nil hs34.1.ne_nil,
        append_length_sub_one hs12.1.ne_nil hs23.1.ne_nil,
        append_length_sub_one hsA.1.ne_nil hsJ.1.ne_nil, List.length_reverse, hl₄]
      rw [hR0_card] at hl34
      rw [hcardS'] at hlS'
      have hkey := arith_B2_2 hr_ge hr_le
      omega

end SubcaseB2

section MainStep

/-- Inductive reduction step for graphs whose endblocks are all `K_2`: if `G` is connected, has a
vertex of degree `≥ 3`, has a cut-vertex, every endblock of `G` is `K_2`, `L` is a `+1`-list
assignment, and `a, b` are unfrozen proper `L`-colourings, then given the inductive bound
`10 * |S|^2` on proper connected induced subgraphs `S` of maximum degree `≥ 3`, there is an
`L`-recolouring sequence from `a` to `b` of length at most `10 * |V|^2`. -/
theorem all_endblocks_K2_step [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α}
    (hconn : G.Connected)
    (hplus : IsPlusList G L 1)
    (hΔ : ∃ v₀ : V, 3 ≤ G.degree v₀)
    (hcut : ∃ c : V, G.IsCutVertex c)
    (hallK2 : ∀ B : Set V, G.IsBlock B → (∃! c : V, c ∈ B ∧ G.IsCutVertex c) →
      ∃ u v : V, u ≠ v ∧ B = {u, v})
    {a b : G.Coloring α}
    (ha : a.RespectsList L) (hb : b.RespectsList L)
    (hua : IsColoringUnfrozen G L a) (hub : IsColoringUnfrozen G L b)
    (hIH : ∀ (S : Set V) [Fintype S] [DecidableRel (G.induce S).Adj],
      Fintype.card S < Fintype.card V →
      (G.induce S).Connected →
      (∃ w : S, 3 ≤ (G.induce S).degree w) →
      ∀ (L' : S → Finset α), IsPlusList (G.induce S) L' 1 →
      ∀ (a' b' : (G.induce S).Coloring α),
        a'.RespectsList L' → b'.RespectsList L' →
        IsColoringUnfrozen (G.induce S) L' a' →
        IsColoringUnfrozen (G.induce S) L' b' →
        ∃ seq : List ((G.induce S).Coloring α),
          IsListRecoloringSeqFrom L' a' b' seq ∧ seq.length - 1 ≤ 10 * Fintype.card S ^ 2) :
    ∃ seq : List (G.Coloring α),
      IsListRecoloringSeqFrom L a b seq ∧ seq.length - 1 ≤ 10 * Fintype.card V ^ 2 := by
  classical
  obtain ⟨v₀, hv₀⟩ := hΔ
  have hcardV4 : 4 ≤ Fintype.card V := by
    have hc := Finset.card_le_card (Finset.subset_univ (insert v₀ (G.neighborFinset v₀)))
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v₀),
      G.card_neighborFinset_eq_degree, Finset.card_univ] at hc
    omega
  by_cases h2 : ∃ u : V, IsPlusListAt G L 2 u
  · obtain ⟨seq, hseq, hlen⟩ := keyLemma_exists_seq hconn hplus h2 ha hb
    exact ⟨seq, hseq, hlen.trans (arith_keyLemma hcardV4)⟩
  · push Not at h2
    obtain ⟨z, hz⟩ := leafRay_exists_deg_one_of_all_endblocks_K2 hconn hcut hallK2
    obtain ⟨v, P, hP, hPlen, hv_deg, hPint⟩ := leafRay_exists_leaf_ray_from_deg_one hconn hz hv₀
    cases P with
    | nil => simp at hPlen
    | @cons _ y _ hvy Q =>
      have hP_vy := (leafRay_adj_mem_support hP hPlen hz hPint).2
      let Nout : Finset V := (G.neighborFinset v).erase y
      have hNout_card : 2 ≤ Nout.card := by
        rw [Finset.card_erase_of_mem ((G.mem_neighborFinset v y).mpr hvy),
          G.card_neighborFinset_eq_degree]
        omega
      have hnotP : ∀ u ∈ Nout, u ∉ (Walk.cons hvy Q).support := fun u hu huP ↦ by
        obtain ⟨huy, hvu⟩ := Finset.mem_erase.mp hu
        exact huy (by simpa [Walk.snd] using hP_vy u huP ((G.mem_neighborFinset v u).mp hvu))
      have hcard5_of_ne_univ : ∀ {w x : V}, G.Adj v w → G.Adj v x → w ≠ x →
          w ≠ y → x ≠ y → (({w, x} : Set V) ∪ {u | u ∈ (Walk.cons hvy Walk.nil).support}) ≠
          Set.univ → 5 ≤ Fintype.card V := fun {w x} hvw hvx hwx hwy hxy hne ↦ by
        have hex : ∃ u : V, u ≠ v ∧ u ≠ w ∧ u ≠ x ∧ u ≠ y := by
          by_contra hall; push Not at hall
          apply hne; ext u; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
            Set.mem_ofPred_eq, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false, Set.mem_univ, iff_true]
          by_cases h1 : u = v; · exact Or.inr (Or.inl h1)
          by_cases h2 : u = w; · exact Or.inl (Or.inl h2)
          by_cases h3 : u = x; · exact Or.inl (Or.inr h3)
          exact Or.inr (Or.inr (hall u h1 h2 h3))
        obtain ⟨u, huv, huw, hux, huy⟩ := hex
        let five : Finset V := {u, v, w, x, y}
        have h5 : five.card = 5 := by
          simp [five, huv, huw, hux, huy, hvw.ne, hvx.ne, hvy.ne, hwx, hwy, hxy]
        have hle := Finset.card_le_card (Finset.subset_univ five)
        rw [h5, Finset.card_univ] at hle; exact hle
      by_cases hnonadj : ∃ w ∈ Nout, ∃ x ∈ Nout, w ≠ x ∧ ¬ G.Adj w x
      · obtain ⟨w, hwN, x, hxN, hwx, hnowx⟩ := hnonadj
        have hwy : w ≠ y := (Finset.mem_erase.mp hwN).1
        have hxy : x ≠ y := (Finset.mem_erase.mp hxN).1
        have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp (Finset.mem_erase.mp hwN).2
        have hvx : G.Adj v x := (G.mem_neighborFinset v x).mp (Finset.mem_erase.mp hxN).2
        have hwP : w ∉ (Walk.cons hvy Q).support := hnotP w hwN
        have hxP : x ∉ (Walk.cons hvy Q).support := hnotP x hxN
        by_cases hcase :
            (({w, x} : Set V) ∪ {u | u ∈ (Walk.cons hvy Q).support}) = Set.univ ∨
            2 ≤ (Walk.cons hvy Q).length
        · exact leafRay_reduce_subdiv_univ_or_long hconn hplus hv_deg (Walk.cons hvy Q) hP hPlen hz
            hPint hvw hvx hwx hwP hxP hcase ha hb hua hub hIH
        · push Not at hcase
          cases Q with
          | cons _ _ => simp at hcase
          | nil =>
            exact subcase_A2 hconn hplus h2 hallK2 hv_deg hz hvy hvw hvx hwx hnowx hwy hxy
              (hcard5_of_ne_univ hvw hvx hwx hwy hxy hcase.1) ha hb hua hub hIH
      · push Not at hnonadj
        have hclique : ∀ u₁ u₂ : V, G.Adj v u₁ → G.Adj v u₂ → u₁ ≠ y → u₂ ≠ y → u₁ ≠ u₂ →
            G.Adj u₁ u₂ := fun u₁ u₂ h1 h2 hy1 hy2 hne ↦
          hnonadj u₁ (Finset.mem_erase.mpr ⟨hy1, (G.mem_neighborFinset v u₁).mpr h1⟩)
            u₂ (Finset.mem_erase.mpr ⟨hy2, (G.mem_neighborFinset v u₂).mpr h2⟩) hne
        have hex_w : ∃ w ∈ Nout, (∃ u : V, G.Adj v u ∧ u ≠ y ∧ G.IsCutVertex u) →
            G.IsCutVertex w := by
          by_cases h : ∃ u : V, G.Adj v u ∧ u ≠ y ∧ G.IsCutVertex u
          · obtain ⟨u, hvu, huy, hucut⟩ := h
            exact ⟨u, Finset.mem_erase.mpr ⟨huy, (G.mem_neighborFinset v u).mpr hvu⟩, fun _ ↦ hucut⟩
          · obtain ⟨w, hwN⟩ := Finset.card_pos.mp (by omega : 0 < Nout.card)
            exact ⟨w, hwN, fun hex ↦ absurd hex h⟩
        obtain ⟨w, hwN, hw_cut_pref⟩ := hex_w
        have hcard_er : 1 ≤ (Nout.erase w).card := by
          rw [Finset.card_erase_of_mem hwN]; omega
        obtain ⟨x, hxEr⟩ := Finset.card_pos.mp (by omega : 0 < (Nout.erase w).card)
        have hwx : w ≠ x := (Finset.mem_erase.mp hxEr).1.symm
        have hxN : x ∈ Nout := (Finset.mem_erase.mp hxEr).2
        have hwy : w ≠ y := (Finset.mem_erase.mp hwN).1
        have hxy : x ≠ y := (Finset.mem_erase.mp hxN).1
        have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp (Finset.mem_erase.mp hwN).2
        have hvx : G.Adj v x := (G.mem_neighborFinset v x).mp (Finset.mem_erase.mp hxN).2
        have hadjwx : G.Adj w x := hclique w x hvw hvx hwy hxy hwx
        have hwP : w ∉ (Walk.cons hvy Q).support := hnotP w hwN
        have hxP : x ∉ (Walk.cons hvy Q).support := hnotP x hxN
        by_cases hcase :
            (({w, x} : Set V) ∪ {u | u ∈ (Walk.cons hvy Q).support}) = Set.univ ∨
            2 ≤ (Walk.cons hvy Q).length
        · exact leafRay_reduce_subdiv_univ_or_long hconn hplus hv_deg (Walk.cons hvy Q) hP hPlen hz
            hPint hvw hvx hwx hwP hxP hcase ha hb hua hub hIH
        · push Not at hcase
          cases Q with
          | cons _ _ => simp at hcase
          | nil =>
            exact subcase_B2 hconn hplus h2 hallK2 hv_deg hz hvy hvw hvx hwx hadjwx hwy hxy
              hclique hw_cut_pref (hcard5_of_ne_univ hvw hvx hwx hwy hxy hcase.1)
              ha hb hua hub hIH

end MainStep

end Papers.arxiv_2505_08020

end

