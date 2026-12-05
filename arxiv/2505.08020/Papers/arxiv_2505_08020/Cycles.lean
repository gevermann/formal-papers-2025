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

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2505_08020.KeyLemma

import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Cycle List Colouring Reconfiguration (`cycle-lem`)

Formalizes Lemma `cycle-lem` from Section 4.1 of `arXiv:2505.08020`:
- `cycleGraph_exists_seq`: for `n ≥ 3`, if `L` is a `+1`-list assignment for `cycleGraph n`
  with not all lists identical, any two unfrozen `L`-colourings are connected by an
  `L`-recolouring sequence of length at most `3 * n ^ 2 + 6 * n`.
- `cycleGraph_equiv`: `ListRecoloringEquiv (cycleGraph n) L a b` under the same hypotheses.

## Source correspondence

Corresponds to `arXiv:2505.08020` (`arXiv-version.tex`):
- Lemma `\label{cycle-lem}` (lines 980-1002): `cycleGraph_exists_seq`, `cycleGraph_equiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_08020

open SimpleGraph Finset

section CycleLemma

variable {V α : Type*}

private lemma append_length_sub_one {X : Type*} {s₁ s₂ : List X}
    (h₁ : s₁ ≠ []) (h₂ : s₂ ≠ []) :
    (s₁ ++ s₂.tail).length - 1 = (s₁.length - 1) + (s₂.length - 1) := by
  have hp₁ : 0 < s₁.length := List.length_pos_of_ne_nil h₁
  have hp₂ : 0 < s₂.length := List.length_pos_of_ne_nil h₂
  simp only [List.length_append, List.length_tail]
  omega

private lemma recolor_step_from_unfrozen {G : SimpleGraph V}
    {L : V → Finset α} {a : G.Coloring α} (ha : a.RespectsList L) (u : V)
    (hu : IsVertexUnfrozen G L a u) :
    ∃ (c : G.Coloring α) (seq : List (G.Coloring α)),
      IsListRecoloringSeqFrom L a c seq ∧
      c u ≠ a u ∧
      (∀ z : V, z ≠ u → c z = a z) ∧
      seq.length = 2 := by
  obtain ⟨col, hcolL, hcolne, hcolnbr⟩ := hu
  let c := a.recolorVertex u col hcolnbr
  exact ⟨c, [a, c], IsListRecoloringSeqFrom.of_recolorVertex ha u col hcolnbr hcolL,
    by simpa [c] using hcolne, fun z hz ↦ a.recolorVertex_of_ne u col hcolnbr hz, rfl⟩

private lemma recolor_step_to_target {G : SimpleGraph V}
    {L : V → Finset α} {a : G.Coloring α} (ha : a.RespectsList L) (u : V) (col : α)
    (hcolL : col ∈ L u) (hnbr : ∀ z : V, G.Adj u z → a z ≠ col) :
    ∃ (c : G.Coloring α) (seq : List (G.Coloring α)),
      IsListRecoloringSeqFrom L a c seq ∧
      c u = col ∧
      (∀ z : V, z ≠ u → c z = a z) ∧
      seq.length - 1 ≤ 1 := by
  classical
  by_cases hau : a u = col
  · exact ⟨a, [a], IsListRecoloringSeqFrom.refl ha, hau, fun _ _ ↦ rfl, by simp⟩
  · let c := a.recolorVertex u col hnbr
    exact ⟨c, [a, c], IsListRecoloringSeqFrom.of_recolorVertex ha u col hnbr hcolL,
      by simp [c], fun z hz ↦ a.recolorVertex_of_ne u col hnbr hz, by simp⟩

private lemma card_compl_singleton {n : ℕ} (i : Fin n) :
    Fintype.card ({i}ᶜ : Set (Fin n)) = n - 1 := by
  let e : ({i}ᶜ : Set (Fin n)) ≃ ((Finset.univ : Finset (Fin n)).erase i) :=
    { toFun := fun x ↦ ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩
      invFun := fun x ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_fin]

private def cycleComplVal (m : ℕ) (i : Fin (m + 3)) (k : Fin (m + 2)) : Fin (m + 3) :=
  i + 1 + ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩

private def cycleComplHom (m : ℕ) (i : Fin (m + 3)) :
    pathGraph (m + 2) →g (cycleGraph (m + 3)).induce ({i}ᶜ : Set (Fin (m + 3))) where
  toFun k := ⟨cycleComplVal m i k, by
    intro heq
    have h1 : cycleComplVal m i k = i := heq
    have h2 : (1 + ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ : Fin (m + 3)) = 0 := by
      calc (1 + ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ : Fin (m + 3))
          = cycleComplVal m i k - i := by simp only [cycleComplVal]; abel
        _ = i - i := by rw [h1]
        _ = 0 := sub_self i
    have hk := k.isLt
    have hval : (1 + k.val) % (m + 3) = 0 := by
      have h' := congrArg Fin.val h2
      simpa [Fin.val_add] using h'
    rw [Nat.mod_eq_of_lt (by omega)] at hval
    omega⟩
  map_rel' {a b} hab := by
    rw [pathGraph_adj] at hab
    change (cycleGraph (m + 3)).Adj (cycleComplVal m i a) (cycleComplVal m i b)
    rw [cycleGraph_adj]
    have ha := a.isLt
    have hb := b.isLt
    rcases hab with h | h
    · right
      have hsub : cycleComplVal m i b - cycleComplVal m i a =
          ⟨b.val, Nat.lt_succ_of_lt hb⟩ - ⟨a.val, Nat.lt_succ_of_lt ha⟩ := by
        simp only [cycleComplVal]; abel
      rw [hsub]
      have hle : (⟨a.val, Nat.lt_succ_of_lt ha⟩ : Fin (m + 3)) ≤
          ⟨b.val, Nat.lt_succ_of_lt hb⟩ := by
        change a.val ≤ b.val; omega
      ext
      rw [Fin.sub_val_of_le hle, Fin.val_one]
      dsimp
      omega
    · left
      have hsub : cycleComplVal m i a - cycleComplVal m i b =
          ⟨a.val, Nat.lt_succ_of_lt ha⟩ - ⟨b.val, Nat.lt_succ_of_lt hb⟩ := by
        simp only [cycleComplVal]; abel
      rw [hsub]
      have hle : (⟨b.val, Nat.lt_succ_of_lt hb⟩ : Fin (m + 3)) ≤
          ⟨a.val, Nat.lt_succ_of_lt ha⟩ := by
        change b.val ≤ a.val; omega
      ext
      rw [Fin.sub_val_of_le hle, Fin.val_one]
      dsimp
      omega

private lemma cycleComplHom_surj (m : ℕ) (i : Fin (m + 3)) :
    Function.Surjective (cycleComplHom m i) := by
  rintro ⟨u, hu⟩
  have hne : u - (i + 1) ≠ ⟨m + 2, by omega⟩ := by
    intro h
    apply hu
    change u = i
    have hval := congrArg Fin.val h
    change (u - (i + 1)).val = m + 2 at hval
    have hu_eq : u = (i + 1) + (u - (i + 1)) := (add_sub_cancel (i + 1) u).symm
    rw [hu_eq]
    ext
    rw [Fin.val_add, Fin.val_add, Fin.val_one, hval]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show i.val + 1 + (m + 2) = i.val + (m + 3) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have hlt : (u - (i + 1)).val < m + 2 := by
    have hlt3 := (u - (i + 1)).isLt
    have hne_val : (u - (i + 1)).val ≠ m + 2 := fun h ↦ hne (Fin.ext h)
    omega
  refine ⟨⟨(u - (i + 1)).val, hlt⟩, Subtype.ext ?_⟩
  change cycleComplVal m i ⟨(u - (i + 1)).val, hlt⟩ = u
  have hcast : (⟨(u - (i + 1)).val, Nat.lt_succ_of_lt hlt⟩ : Fin (m + 3)) =
      u - (i + 1) := by
    ext; rfl
  simp only [cycleComplVal, hcast, add_sub_cancel]

private lemma connected_cycleGraph_compl (m : ℕ) (i : Fin (m + 3)) :
    ((cycleGraph (m + 3)).induce ({i}ᶜ : Set (Fin (m + 3)))).Connected where
  preconnected u v := by
    obtain ⟨ku, rfl⟩ := cycleComplHom_surj m i u
    obtain ⟨kv, rfl⟩ := cycleComplHom_surj m i v
    obtain ⟨w⟩ := (connected_pathGraph_add_one (m + 1)).preconnected ku kv
    exact ⟨w.map (cycleComplHom m i)⟩
  nonempty := ⟨cycleComplHom m i ⟨0, by omega⟩⟩

private lemma cycleGraph_prepare_target {m : ℕ} {L : Fin (m + 3) → Finset α}
    (hplus : IsPlusList (cycleGraph (m + 3)) L 1) {a b : (cycleGraph (m + 3)).Coloring α}
    (ha : a.RespectsList L) (hb : b.RespectsList L)
    (hua : IsColoringUnfrozen (cycleGraph (m + 3)) L a)
    {i : Fin (m + 3)} (hi : b i ∉ L (i + 1)) :
    ∃ (c : (cycleGraph (m + 3)).Coloring α) (seq : List ((cycleGraph (m + 3)).Coloring α)),
      IsListRecoloringSeqFrom L a c seq ∧ c i = b i ∧ seq.length - 1 ≤ m + 3 := by
  classical
  have hnbr : ∀ c : (cycleGraph (m + 3)).Coloring α, c.RespectsList L →
      c (i - 1) ≠ b i → ∀ z : Fin (m + 3), (cycleGraph (m + 3)).Adj i z → c z ≠ b i := by
    intro c hc hprev z hiz heq
    have hz := (mem_neighborFinset _ i z).mpr hiz
    rw [cycleGraph_neighborFinset, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hprev heq
    · exact hi (heq ▸ hc (i + 1))
  by_cases ha_eq : a i = b i
  · exact ⟨a, [a], IsListRecoloringSeqFrom.refl ha, ha_eq, by simp⟩
  · by_cases hap : a (i - 1) ≠ b i
    · obtain ⟨c, seq, hseq, hci, _, hlen⟩ :=
        recolor_step_to_target ha i (b i) (hb i) (hnbr a ha hap)
      exact ⟨c, seq, hseq, hci, hlen.trans (by omega)⟩
    · push Not at hap
      obtain ⟨j, hj⟩ := hua
      have hadj_prev : (cycleGraph (m + 3)).Adj i (i - 1) := by
        rw [cycleGraph_adj]; left; rw [sub_sub_cancel]
      by_cases hji : j = i
      · subst hji
        by_cases hprev_unf : IsVertexUnfrozen (cycleGraph (m + 3)) L a (j - 1)
        · obtain ⟨c₁, seq₁, hseq₁, hc₁ne, hc₁other, hlen₁⟩ :=
            recolor_step_from_unfrozen ha (j - 1) hprev_unf
          have hc₁L : c₁.RespectsList L := hseq₁.2 c₁ (List.mem_of_getLast? hseq₁.1.2.2)
          obtain ⟨c₂, seq₂, hseq₂, hc₂j, _, hlen₂⟩ :=
            recolor_step_to_target hc₁L j (b j) (hb j)
              (hnbr c₁ hc₁L (hap ▸ hc₁ne))
          refine ⟨c₂, seq₁ ++ seq₂.tail, hseq₁.append hseq₂, hc₂j, ?_⟩
          rw [append_length_sub_one hseq₁.1.ne_nil hseq₂.1.ne_nil]
          omega
        · obtain ⟨c₁, seq₁, hseq₁, hc₁ne, hc₁other, hlen₁⟩ :=
            recolor_step_from_unfrozen ha j hj
          have hc₁L : c₁.RespectsList L := hseq₁.2 c₁ (List.mem_of_getLast? hseq₁.1.2.2)
          have hprev_unf₁ : IsVertexUnfrozen (cycleGraph (m + 3)) L c₁ (j - 1) :=
            isVertexUnfrozen_of_recolor_neighbor (hplus (j - 1)) hadj_prev hprev_unf
              hc₁ne hc₁other
          obtain ⟨c₂, seq₂, hseq₂, hc₂ne, _, hlen₂⟩ :=
            recolor_step_from_unfrozen hc₁L (j - 1) hprev_unf₁
          have hc₂L : c₂.RespectsList L := hseq₂.2 c₂ (List.mem_of_getLast? hseq₂.1.2.2)
          have hj_ne : j - 1 ≠ j := hadj_prev.ne.symm
          have hc₂_prev : c₂ (j - 1) ≠ b j := by
            have := hc₁other (j - 1) hj_ne
            rw [← hap, ← this]
            exact hc₂ne
          obtain ⟨c₃, seq₃, hseq₃, hc₃j, _, hlen₃⟩ :=
            recolor_step_to_target hc₂L j (b j) (hb j) (hnbr c₂ hc₂L hc₂_prev)
          refine ⟨c₃, (seq₁ ++ seq₂.tail) ++ seq₃.tail,
            (hseq₁.append hseq₂).append hseq₃, hc₃j, ?_⟩
          rw [append_length_sub_one (hseq₁.append hseq₂).1.ne_nil hseq₃.1.ne_nil,
            append_length_sub_one hseq₁.1.ne_nil hseq₂.1.ne_nil]
          omega
      · let W : Set (Fin (m + 3)) := ({i}ᶜ : Set (Fin (m + 3)))
        have hconnW := connected_cycleGraph_compl m i
        have hplusW : IsPlusList ((cycleGraph (m + 3)).induce W)
            (listRestrict (cycleGraph (m + 3)) L a W) 1 :=
          fun u ↦ isPlusListAt_listRestrict a W (hplus u.1)
        have haW := induce_respectsList_listRestrict ha W
        have hjW : j ∈ W := hji
        have hprevW : i - 1 ∈ W := hadj_prev.ne.symm
        obtain ⟨P, hP⟩ := hconnW.exists_walk_length_eq_dist ⟨j, hjW⟩ ⟨i - 1, hprevW⟩
        have hj_unfW := isVertexUnfrozen_induce_of_isVertexUnfrozen hjW hj
        obtain ⟨cW, seqW, hseqW, hprev_unfW, _, hlenW⟩ :=
          unfreeze_along_path hplusW haW P hP hj_unfW
        have hP_len : P.length ≤ m + 1 := by
          have hsupp := (P.isPath_of_length_eq_dist hP).support_nodup.length_le_card
          rw [Walk.length_support] at hsupp
          change P.length + 1 ≤ Fintype.card W at hsupp
          have hcardW : Fintype.card W = m + 2 := by
            dsimp only [W]
            rw [card_compl_singleton]
            omega
          omega
        rw [← hP] at hlenW
        obtain ⟨hcW_L, seq₁, hseq₁, hlen₁, _⟩ := lift_listRecoloringSeq_of_induce ha hseqW
        let c₁ := overrideColoring a W cW hcW_L
        have hc₁L : c₁.RespectsList L := overrideColoring_respectsList ha cW hcW_L
        have hprev_unf₁ : IsVertexUnfrozen (cycleGraph (m + 3)) L c₁ (i - 1) :=
          isVertexUnfrozen_overrideColoring_of_isVertexUnfrozen a hcW_L hprevW hprev_unfW
        by_cases hc₁p : c₁ (i - 1) = b i
        · obtain ⟨c₂, seq₂, hseq₂, hc₂ne, _, hlen₂⟩ :=
            recolor_step_from_unfrozen hc₁L (i - 1) hprev_unf₁
          have hc₂L : c₂.RespectsList L := hseq₂.2 c₂ (List.mem_of_getLast? hseq₂.1.2.2)
          obtain ⟨c₃, seq₃, hseq₃, hc₃i, _, hlen₃⟩ :=
            recolor_step_to_target hc₂L i (b i) (hb i) (hnbr c₂ hc₂L (hc₁p ▸ hc₂ne))
          refine ⟨c₃, (seq₁ ++ seq₂.tail) ++ seq₃.tail,
            (hseq₁.append hseq₂).append hseq₃, hc₃i, ?_⟩
          rw [append_length_sub_one (hseq₁.append hseq₂).1.ne_nil hseq₃.1.ne_nil,
            append_length_sub_one hseq₁.1.ne_nil hseq₂.1.ne_nil, hlen₁]
          omega
        · obtain ⟨c₂, seq₂, hseq₂, hc₂i, _, hlen₂⟩ :=
            recolor_step_to_target hc₁L i (b i) (hb i) (hnbr c₁ hc₁L hc₁p)
          refine ⟨c₂, seq₁ ++ seq₂.tail, hseq₁.append hseq₂, hc₂i, ?_⟩
          rw [append_length_sub_one hseq₁.1.ne_nil hseq₂.1.ne_nil, hlen₁]
          omega

private lemma cycleGraph_case1 {m : ℕ} {L : Fin (m + 3) → Finset α}
    (hplus : IsPlusList (cycleGraph (m + 3)) L 1) {a b : (cycleGraph (m + 3)).Coloring α}
    (ha : a.RespectsList L) (hb : b.RespectsList L)
    (hua : IsColoringUnfrozen (cycleGraph (m + 3)) L a)
    {i : Fin (m + 3)} (hi : b i ∉ L (i + 1)) :
    ∃ seq : List ((cycleGraph (m + 3)).Coloring α),
      IsListRecoloringSeqFrom L a b seq ∧
      seq.length - 1 ≤ (3 * (m + 3) ^ 2 + (m + 3) + 4) / 2 := by
  classical
  obtain ⟨c₁, seq₁, hseq₁, hc₁i, hlen₁⟩ :=
    cycleGraph_prepare_target hplus ha hb hua hi
  have hc₁L : c₁.RespectsList L := hseq₁.2 c₁ (List.mem_of_getLast? hseq₁.1.2.2)
  let W : Set (Fin (m + 3)) := ({i}ᶜ : Set (Fin (m + 3)))
  have hconnW := connected_cycleGraph_compl m i
  have hplusW : IsPlusList ((cycleGraph (m + 3)).induce W)
      (listRestrict (cycleGraph (m + 3)) L c₁ W) 1 :=
    fun u ↦ isPlusListAt_listRestrict c₁ W (hplus u.1)
  have hadj_next : (cycleGraph (m + 3)).Adj (i + 1) i := by
    rw [cycleGraph_adj]; left; rw [add_sub_cancel_left]
  have hnextW : i + 1 ∈ W := hadj_next.ne
  have hne_i2 : i + 1 + 1 ≠ i := by
    intro h
    have h2 : (1 : Fin (m + 3)) + 1 = 0 := by
      calc (1 : Fin (m + 3)) + 1
          = (i + 1 + 1) - i := by abel
        _ = i - i := by rw [h]
        _ = 0 := sub_self i
    have hval := congrArg Fin.val h2
    rw [Fin.val_add, Fin.val_one, Fin.val_zero,
      Nat.mod_eq_of_lt (by omega : 1 + 1 < m + 3)] at hval
    omega
  have hdeg_le : ((cycleGraph (m + 3)).induce W).degree ⟨i + 1, hnextW⟩ ≤ 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : ((cycleGraph (m + 3)).induce W).neighborFinset ⟨i + 1, hnextW⟩ ⊆
        {⟨i + 1 + 1, hne_i2⟩} := by
      rintro ⟨y, hy⟩ hy_mem
      have hy_adj : (cycleGraph (m + 3)).Adj (i + 1) y :=
        (((cycleGraph (m + 3)).induce W).mem_neighborFinset ⟨i + 1, hnextW⟩ ⟨y, hy⟩).mp hy_mem
      have hy_nb := ((cycleGraph (m + 3)).mem_neighborFinset (i + 1) y).mpr hy_adj
      rw [cycleGraph_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
        add_sub_cancel_right] at hy_nb
      rcases hy_nb with rfl | rfl
      · exact (hy rfl).elim
      · exact Finset.mem_singleton_self _
    exact (Finset.card_le_card hsub).trans (by simp)
  have hnext_plus2 : IsPlusListAt ((cycleGraph (m + 3)).induce W)
      (listRestrict (cycleGraph (m + 3)) L c₁ W) 2 ⟨i + 1, hnextW⟩ := by
    rw [isPlusListAt_iff]
    have h3 : 3 ≤ (L (i + 1)).card := by
      have := hplus (i + 1)
      rw [isPlusListAt_iff, cycleGraph_degree_three_le] at this
      exact this
    have hsub : L (i + 1) ⊆ listRestrict (cycleGraph (m + 3)) L c₁ W ⟨i + 1, hnextW⟩ := by
      intro c hcL
      rw [mem_listRestrict_iff]
      refine ⟨hcL, fun w hwu hwW ↦ ?_⟩
      have hwi : w = i := by_contra fun h ↦ hwW h
      subst hwi
      rw [hc₁i]
      exact fun heq ↦ hi (heq ▸ hcL)
    have hcard := Finset.card_le_card hsub
    omega
  have hc₁W := induce_respectsList_listRestrict hc₁L W
  have hbW : (b.induce W).RespectsList (listRestrict (cycleGraph (m + 3)) L c₁ W) := fun u ↦ by
    rw [mem_listRestrict_iff]
    refine ⟨hb u.1, fun w huw hwW ↦ ?_⟩
    have hwi : w = i := by_contra fun h ↦ hwW h
    subst hwi
    rw [hc₁i]
    exact (b.valid huw).symm
  obtain ⟨seqW, hseqW, hlenW⟩ :=
    keyLemma_exists_seq hconnW hplusW ⟨⟨i + 1, hnextW⟩, hnext_plus2⟩ hc₁W hbW
  obtain ⟨hbW', seq₂, hseq₂, hlen₂, _⟩ := lift_listRecoloringSeq_of_induce hc₁L hseqW
  have hover : overrideColoring c₁ W (b.induce W) hbW' = b := by
    ext v
    by_cases hv : v ∈ W
    · simp only [overrideColoring_apply_mem c₁ (b.induce W) hbW' hv]; rfl
    · have hvi : v = i := by_contra fun h ↦ hv h
      subst hvi
      rw [overrideColoring_apply_notMem c₁ (b.induce W) hbW' hv, hc₁i]
  rw [hover] at hseq₂
  have hcardW : Fintype.card W = m + 2 := by
    dsimp only [W]
    rw [card_compl_singleton]
    omega
  rw [hcardW] at hlenW
  refine ⟨seq₁ ++ seq₂.tail, hseq₁.append hseq₂, ?_⟩
  rw [append_length_sub_one hseq₁.1.ne_nil hseq₂.1.ne_nil, hlen₂]
  have hquad : 2 * (m + 3) + (3 * (m + 2) ^ 2 + 5 * (m + 2)) ≤
      3 * (m + 3) ^ 2 + (m + 3) + 4 := by
    ring_nf; omega
  omega

/-- Lemma `cycle-lem`: for `n ≥ 3`, if `L` is a `+1`-list assignment for `cycleGraph n` with not
all lists identical, any two unfrozen `L`-colourings are connected by an `L`-recolouring sequence
of length at most `3 * n ^ 2 + 6 * n`. -/
theorem cycleGraph_exists_seq {n : ℕ} (hn : 3 ≤ n) {L : Fin n → Finset α}
    (hplus : IsPlusList (cycleGraph n) L 1) (hnotid : ¬ ∀ u v : Fin n, L u = L v)
    {a b : (cycleGraph n).Coloring α} (ha : a.RespectsList L) (hb : b.RespectsList L)
    (hua : IsColoringUnfrozen (cycleGraph n) L a) (hub : IsColoringUnfrozen (cycleGraph n) L b) :
    ∃ seq : List ((cycleGraph n).Coloring α),
      IsListRecoloringSeqFrom L a b seq ∧ seq.length - 1 ≤ 3 * n ^ 2 + 6 * n := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  by_cases h2 : ∃ v : Fin (m + 3), IsPlusListAt (cycleGraph (m + 3)) L 2 v
  · obtain ⟨seq, hseq, hlen⟩ :=
      keyLemma_exists_seq connected_cycleGraph_add_one hplus h2 ha hb
    rw [Fintype.card_fin] at hlen
    have hdiv : (3 * (m + 3) ^ 2 + 5 * (m + 3)) / 2 ≤ 3 * (m + 3) ^ 2 + 6 * (m + 3) :=
      (Nat.div_le_self _ 2).trans (by omega)
    exact ⟨seq, hseq, hlen.trans hdiv⟩
  · push Not at h2
    have hcard3 : ∀ v : Fin (m + 3), (L v).card = 3 := fun v ↦ by
      have hge := hplus v
      have hlt := h2 v
      rw [isPlusListAt_iff, cycleGraph_degree_three_le] at hge hlt
      omega
    by_cases hcase1 : ∃ i : Fin (m + 3), b i ∉ L (i + 1)
    · obtain ⟨i, hi⟩ := hcase1
      obtain ⟨seq, hseq, hlen⟩ := cycleGraph_case1 hplus ha hb hua hi
      have hdiv : (3 * (m + 3) ^ 2 + (m + 3) + 4) / 2 ≤ 3 * (m + 3) ^ 2 + 6 * (m + 3) :=
        Nat.div_le_of_le_mul (by nlinarith)
      exact ⟨seq, hseq, hlen.trans hdiv⟩
    · have hex_diff : ∃ i : Fin (m + 3), L i ≠ L (i + 1) := by
        by_contra hall
        push Not at hall
        have hwalk : ∀ (d : ℕ) (u v : Fin (m + 3)), (v - u).val = d → L u = L v := by
          intro d
          induction d with
          | zero =>
            intro u v hd
            have huv : v - u = 0 := Fin.ext hd
            rw [sub_eq_zero.mp huv]
          | succ d ih =>
            intro u v hd
            rw [hall u]
            refine ih (u + 1) v ?_
            have hsub : v - (u + 1) = (v - u) - 1 := by abel
            have hle : (1 : Fin (m + 3)) ≤ v - u := by
              change (1 : Fin (m + 3)).val ≤ (v - u).val
              rw [Fin.val_one, hd]
              omega
            rw [hsub, Fin.sub_val_of_le hle, Fin.val_one, hd]
            omega
        apply hnotid
        intro u v
        exact hwalk (v - u).val u v rfl
      obtain ⟨i, hi_ne⟩ := hex_diff
      have hnsub : ¬ L i ⊆ L (i + 1) := fun hsub ↦
        hi_ne (Finset.eq_of_subset_of_card_le hsub (by rw [hcard3 i, hcard3 (i + 1)]))
      obtain ⟨col, hcolL, hcolNot⟩ := Finset.not_subset.mp hnsub
      let S : Finset (Fin (m + 3)) := {i}
      let c₀ : ((cycleGraph (m + 3)).induce (S : Set (Fin (m + 3)))).Coloring α :=
        Coloring.mk (fun _ ↦ col) fun {u v} huv ↦ by
          exfalso
          have hu : u.1 = i := Finset.mem_singleton.mp u.2
          have hv : v.1 = i := Finset.mem_singleton.mp v.2
          have hadj : (cycleGraph (m + 3)).Adj u.1 v.1 := huv
          rw [hu, hv] at hadj
          exact (cycleGraph (m + 3)).loopless.irrefl i hadj
      have hc₀L : c₀.RespectsList (fun v ↦ L v.1) := fun ⟨v, hv⟩ ↦ by
        have hvi : v = i := Finset.mem_singleton.mp hv
        change col ∈ L v
        rw [hvi]
        exact hcolL
      obtain ⟨c, hcL, hcext⟩ := exists_respectsList_extending S c₀ hc₀L fun v _ ↦ hplus v
      have hci : c i = col := hcext ⟨i, Finset.mem_singleton_self i⟩
      have hci_not : c i ∉ L (i + 1) := hci ▸ hcolNot
      obtain ⟨seq₁, hseq₁, hlen₁⟩ := cycleGraph_case1 hplus ha hcL hua hci_not
      obtain ⟨seq₂, hseq₂, hlen₂⟩ := cycleGraph_case1 hplus hb hcL hub hci_not
      refine ⟨seq₁ ++ seq₂.reverse.tail, hseq₁.append hseq₂.reverse, ?_⟩
      rw [append_length_sub_one hseq₁.1.ne_nil hseq₂.reverse.1.ne_nil, List.length_reverse]
      have hdiv : (3 * (m + 3) ^ 2 + (m + 3) + 4) / 2 +
          (3 * (m + 3) ^ 2 + (m + 3) + 4) / 2 ≤ 3 * (m + 3) ^ 2 + 6 * (m + 3) := by
        omega
      omega

/-- Equivalence form of Lemma `cycle-lem`: under the hypotheses of `cycleGraph_exists_seq`,
`ListRecoloringEquiv (cycleGraph n) L a b` holds. -/
theorem cycleGraph_equiv {n : ℕ} (hn : 3 ≤ n) {L : Fin n → Finset α}
    (hplus : IsPlusList (cycleGraph n) L 1) (hnotid : ¬ ∀ u v : Fin n, L u = L v)
    {a b : (cycleGraph n).Coloring α} (ha : a.RespectsList L) (hb : b.RespectsList L)
    (hua : IsColoringUnfrozen (cycleGraph n) L a) (hub : IsColoringUnfrozen (cycleGraph n) L b) :
    ListRecoloringEquiv (cycleGraph n) L a b :=
  let ⟨_, hseq, _⟩ := cycleGraph_exists_seq hn hplus hnotid ha hb hua hub
  hseq.equiv

end CycleLemma

end Papers.arxiv_2505_08020
