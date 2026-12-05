module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Huang, Ying Ying Ye, "Chordal signed
   graphs and signed bigraphs", arXiv:2512.14886, https://arxiv.org/abs/2512.14886. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_14886.Forbidden

import Papers.arxiv_2512_14886.ForbiddenBip
import Papers.arxiv_2512_14886.ForbiddenProps
import Mathlib.Tactic.FinCases

/-!
# Tadpole Extension Lemma for `ℱ`-Free Signed Bigraphs

Formalizes Lemma `s4.5` of Huang and Ye (`arXiv:2512.14886`): if `G` is an `ℱ`-free signed
bigraph containing an induced tadpole `T` with end `x`, and `x' ∉ T` is either adjacent to `x` or
shares with `x` a common neighbor `u` adjacent to no other vertex of `T`, and `x'` is adjacent to
at least one head (`w`, `y`, or `z`) of `T`, then `x'` is completely adjacent to `T` via positive
edges, except that `x' x` and `x' w` (when present) may have either sign.

## Main declarations

- `tadpole_extension_of_adj_head`: full tadpole extension lemma.
- `tadpole_extension_pos_inr`: specialization to tail vertices `.inr i` (`0 < i.val`).
- `tadpole_extension_head`: specialization to head vertices (`w`, `y`, `z`).

## Source correspondence

Section 4.2 of `ChordalSigned.tex`:
- `\label{s4.5}`: `tadpole_extension_of_adj_head`, `tadpole_extension_pos_inr`,
  `tadpole_extension_head`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_14886

open SimpleGraph SimpleGraph.SignedSimpleGraph

section Helpers

private lemma fin_two_cases (c : Fin 2) : c = 0 ∨ c = 1 := by
  fin_cases c <;> simp

private lemma mem_bipartition_of_tadpole {V : Type*} {G : SignedSimpleGraph V} {X Y : Set V}
    (hXY : G.IsSignedBigraphWith X Y) {s : TadpoleShape} {φ : TadpoleVert s → V}
    (hT : G.MatchesTemplate (tadpoleTemplate s) φ) (hend : φ (tadpoleEnd s) ∈ X) :
    ∀ v : TadpoleVert s,
      (tadpolePart s v = 0 → φ v ∈ X) ∧ (tadpolePart s v = 1 → φ v ∈ Y) := by
  have hadj : ∀ {u v : TadpoleVert s}, (tadpoleTemplate s).toSimpleGraph.Adj u v →
      G.Adj (φ u) (φ v) := fun h ↦ (hT.2.1 _ _).mp h
  have htail : ∀ (m : ℕ) (hm : m < s.len),
      (m % 2 = 0 → φ (.inr ⟨m, hm⟩) ∈ X) ∧ (m % 2 = 1 → φ (.inr ⟨m, hm⟩) ∈ Y) := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h0 : (⟨0, hm⟩ : Fin s.len) = ⟨0, s.len_pos⟩ := rfl
      refine ⟨fun _ ↦ by simpa [tadpoleEnd_def, h0] using hend, fun h ↦ by cases h⟩
    | succ m ih =>
      intro hm
      have hm0 : m < s.len := by omega
      have ih_m := ih hm0
      have hstep : G.Adj (φ (.inr ⟨m, hm0⟩)) (φ (.inr ⟨m + 1, hm⟩)) :=
        hadj (tadpole_adj_tail s (Or.inl rfl))
      constructor
      · intro hmod
        have hm_odd : m % 2 = 1 := by omega
        exact hXY.mem_of_mem_adj' (ih_m.2 hm_odd) hstep.symm
      · intro hmod
        have hm_even : m % 2 = 0 := by omega
        exact hXY.mem_of_mem_adj (ih_m.1 hm_even) hstep
  have hneck_mem :
      ((s.len - 1) % 2 = 0 → φ (tadpoleNeck s) ∈ X) ∧
      ((s.len - 1) % 2 = 1 → φ (tadpoleNeck s) ∈ Y) :=
    htail (s.len - 1) (Nat.sub_lt s.len_pos one_pos)
  have hny : G.Adj (φ (tadpoleNeck s)) (φ (tadpoleY s)) := hadj (tadpole_adj_neck_y s)
  have hnz : G.Adj (φ (tadpoleNeck s)) (φ (tadpoleZ s)) := hadj (tadpole_adj_neck_z s)
  have hwy : G.Adj (φ (tadpoleW s)) (φ (tadpoleY s)) := hadj (tadpole_adj_w_y s)
  have hp_cases := Nat.mod_two_eq_zero_or_one (s.len - 1)
  intro v
  rcases v with a | ⟨i, hi⟩
  · fin_cases a
    · change (tadpolePart s (tadpoleW s) = 0 → φ (tadpoleW s) ∈ X) ∧
        (tadpolePart s (tadpoleW s) = 1 → φ (tadpoleW s) ∈ Y)
      rw [tadpolePart_w]
      rcases hp_cases with hp | hp
      · have hyY : φ (tadpoleY s) ∈ Y := hXY.mem_of_mem_adj (hneck_mem.1 hp) hny
        refine ⟨fun _ ↦ hXY.mem_of_mem_adj' hyY hwy, fun h ↦ ?_⟩
        exfalso; have := congrArg Fin.val h; dsimp at this; omega
      · have hyX : φ (tadpoleY s) ∈ X := hXY.mem_of_mem_adj' (hneck_mem.2 hp) hny.symm
        refine ⟨fun h ↦ ?_, fun _ ↦ hXY.mem_of_mem_adj hyX hwy.symm⟩
        exfalso; have := congrArg Fin.val h; dsimp at this; omega
    · change (tadpolePart s (tadpoleY s) = 0 → φ (tadpoleY s) ∈ X) ∧
        (tadpolePart s (tadpoleY s) = 1 → φ (tadpoleY s) ∈ Y)
      rw [tadpolePart_y]
      rcases hp_cases with hp | hp
      · have hval : (1 - (⟨(s.len - 1) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) = 1 :=
          Fin.ext (by simp [hp])
        rw [hval]
        exact ⟨fun h ↦ by simp at h, fun _ ↦ hXY.mem_of_mem_adj (hneck_mem.1 hp) hny⟩
      · have hval : (1 - (⟨(s.len - 1) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) = 0 :=
          Fin.ext (by simp [hp])
        rw [hval]
        exact ⟨fun _ ↦ hXY.mem_of_mem_adj' (hneck_mem.2 hp) hny.symm, fun h ↦ by simp at h⟩
    · change (tadpolePart s (tadpoleZ s) = 0 → φ (tadpoleZ s) ∈ X) ∧
        (tadpolePart s (tadpoleZ s) = 1 → φ (tadpoleZ s) ∈ Y)
      rw [tadpolePart_z]
      rcases hp_cases with hp | hp
      · have hval : (1 - (⟨(s.len - 1) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) = 1 :=
          Fin.ext (by simp [hp])
        rw [hval]
        exact ⟨fun h ↦ by simp at h, fun _ ↦ hXY.mem_of_mem_adj (hneck_mem.1 hp) hnz⟩
      · have hval : (1 - (⟨(s.len - 1) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) = 0 :=
          Fin.ext (by simp [hp])
        rw [hval]
        exact ⟨fun _ ↦ hXY.mem_of_mem_adj' (hneck_mem.2 hp) hnz.symm, fun h ↦ by simp at h⟩
  · rw [tadpolePart_inr]
    constructor
    · intro h; exact (htail i hi).1 (congrArg Fin.val h)
    · intro h; exact (htail i hi).2 (congrArg Fin.val h)

private lemma mem_X_iff_tadpolePart {V : Type*} {G : SignedSimpleGraph V} {X Y : Set V}
    (hXY : G.IsSignedBigraphWith X Y) {s : TadpoleShape} {φ : TadpoleVert s → V}
    (hT : G.MatchesTemplate (tadpoleTemplate s) φ) (hend : φ (tadpoleEnd s) ∈ X)
    (v : TadpoleVert s) :
    (φ v ∈ X ↔ tadpolePart s v = 0) ∧ (φ v ∈ Y ↔ tadpolePart s v = 1) := by
  have hm := mem_bipartition_of_tadpole hXY hT hend v
  rcases fin_two_cases (tadpolePart s v) with h0 | h1
  · have hvX : φ v ∈ X := hm.1 h0
    refine ⟨⟨fun _ ↦ h0, fun _ ↦ hvX⟩,
      ⟨fun hvY ↦ absurd hvX (Set.disjoint_right.mp hXY.disjoint hvY), fun h ↦ by simp [h0] at h⟩⟩
  · have hvY : φ v ∈ Y := hm.2 h1
    refine ⟨⟨fun hvX ↦ absurd hvY (Set.disjoint_left.mp hXY.disjoint hvX),
      fun h ↦ by simp [h1] at h⟩, ⟨fun _ ↦ h1, fun _ ↦ hvY⟩⟩

private lemma tadpole_not_adj_tail {V : Type*} {G : SignedSimpleGraph V} {s : TadpoleShape}
    {φ : TadpoleVert s → V} (hT : G.MatchesTemplate (tadpoleTemplate s) φ)
    {i j : Fin s.len} (h1 : i.val + 1 ≠ j.val) (h2 : j.val + 1 ≠ i.val) :
    ¬ G.Adj (φ (.inr i)) (φ (.inr j)) := by
  intro hadj
  have ht := (hT.2.1 _ _).mpr hadj
  rw [tadpoleTemplate_adj, tadpoleAdjPred_inr_inr] at ht
  rcases ht with h | h <;> [exact h1 h; exact h2 h]

private lemma tadpole_not_adj_y_inr {V : Type*} {G : SignedSimpleGraph V} {s : TadpoleShape}
    {φ : TadpoleVert s → V} (hT : G.MatchesTemplate (tadpoleTemplate s) φ)
    {i : Fin s.len} (hi : i.val ≠ s.len - 1) :
    ¬ G.Adj (φ (tadpoleY s)) (φ (.inr i)) := by
  intro hadj
  have ht := (hT.2.1 _ _).mpr hadj
  rw [tadpoleY_def, tadpoleTemplate_adj, tadpoleAdjPred_inl_inr, tadpoleNegPred_inl_inr] at ht
  rcases ht with ⟨h, _⟩ | ⟨_, h, _⟩
  · exact hi h
  · cases h

private lemma tadpole_not_adj_w_inr {V : Type*} {G : SignedSimpleGraph V} {s : TadpoleShape}
    {φ : TadpoleVert s → V} (hT : G.MatchesTemplate (tadpoleTemplate s) φ)
    {i : Fin s.len} (hi : s.isType2 = false ∨ i.val + 2 ≠ s.len) :
    ¬ G.Adj (φ (tadpoleW s)) (φ (.inr i)) := by
  intro hadj
  have ht := (hT.2.1 _ _).mpr hadj
  rw [tadpoleW_def, tadpoleTemplate_adj, tadpoleAdjPred_inl_inr, tadpoleNegPred_inl_inr] at ht
  rcases ht with ⟨_, h0 | h0⟩ | ⟨ht2, _, hlen⟩
  · cases h0
  · cases h0
  · rcases hi with hfalse | hne
    · simp [hfalse] at ht2
    · exact hne hlen

private lemma tadpole_neg_w_predNeck {V : Type*} {G : SignedSimpleGraph V} {s : TadpoleShape}
    {φ : TadpoleVert s → V} (hT : G.MatchesTemplate (tadpoleTemplate s) φ)
    (ht2 : s.isType2 = true) :
    G.NegAdj (φ (tadpoleW s)) (φ (.inr ⟨s.len - 2, by have := s.type2_ge ht2; omega⟩)) :=
  hT.2.2.2 _ _ (.inr (.inr ⟨ht2, .inl ⟨rfl, rfl⟩⟩))

private def swapYZ (s : TadpoleShape) : Equiv.Perm (TadpoleVert s) where
  toFun
    | .inl 1 => .inl 2
    | .inl 2 => .inl 1
    | v => v
  invFun
    | .inl 1 => .inl 2
    | .inl 2 => .inl 1
    | v => v
  left_inv v := by
    rcases v with a | i
    · fin_cases a <;> rfl
    · rfl
  right_inv v := by
    rcases v with a | i
    · fin_cases a <;> rfl
    · rfl

private lemma swapYZ_matchesTemplate {V : Type*} {G : SignedSimpleGraph V} {s : TadpoleShape}
    {φ : TadpoleVert s → V} (hT : G.MatchesTemplate (tadpoleTemplate s) φ) :
    G.MatchesTemplate (tadpoleTemplate s) (φ ∘ swapYZ s) := by
  have neg_iff : ∀ u v : TadpoleVert s,
      tadpoleNegPred s (swapYZ s u) (swapYZ s v) ↔ tadpoleNegPred s u v := by
    intro u v
    rcases u with a | i <;> rcases v with b | j
    · simp only [swapYZ, Equiv.coe_fn_mk]
      fin_cases a <;> fin_cases b <;> simp
    · fin_cases a <;> simp [swapYZ, tadpoleNegPred_inl_inr, or_comm]
    · fin_cases b <;> simp [swapYZ, tadpoleNegPred_inr_inl, or_comm]
    · simp [swapYZ]
  have adj_iff : ∀ u v : TadpoleVert s,
      tadpoleAdjPred s (swapYZ s u) (swapYZ s v) ↔ tadpoleAdjPred s u v := by
    intro u v
    rcases u with a | i <;> rcases v with b | j
    · fin_cases a <;> fin_cases b <;> simp [swapYZ, tadpoleAdjPred_inl_inl]
    · fin_cases a
      · simp [swapYZ]
      · simpa [swapYZ] using (tadpoleAdjPred_inl_inr s 2 j).trans
          ((neg_iff (.inl 1) (.inr j)).trans (tadpoleAdjPred_inl_inr s 1 j).symm)
      · simpa [swapYZ] using (tadpoleAdjPred_inl_inr s 1 j).trans
          ((neg_iff (.inl 2) (.inr j)).trans (tadpoleAdjPred_inl_inr s 2 j).symm)
    · fin_cases b
      · simp [swapYZ]
      · simpa [swapYZ] using (tadpoleAdjPred_inr_inl s i 2).trans
          ((neg_iff (.inr i) (.inl 1)).trans (tadpoleAdjPred_inr_inl s i 1).symm)
      · simpa [swapYZ] using (tadpoleAdjPred_inr_inl s i 1).trans
          ((neg_iff (.inr i) (.inl 2)).trans (tadpoleAdjPred_inr_inl s i 2).symm)
    · simp [swapYZ, tadpoleAdjPred_inr_inr]
  refine ⟨hT.1.comp (swapYZ s).injective, fun u v ↦ ?_,
    fun _ _ h ↦ False.elim h, fun u v hn ↦ hT.2.2.2 _ _ ((neg_iff u v).mpr hn)⟩
  rw [tadpoleTemplate_adj, ← adj_iff u v, ← tadpoleTemplate_adj]
  exact hT.2.1 (swapYZ s u) (swapYZ s v)

private lemma not_mem_range_of_adj_end_only {V : Type*} {G : SignedSimpleGraph V} {s : TadpoleShape}
    {φ : TadpoleVert s → V} (hT : G.MatchesTemplate (tadpoleTemplate s) φ) {u : V}
    (hu_end : G.Adj (φ (tadpoleEnd s)) u)
    (hu_only : ∀ v : TadpoleVert s, v ≠ tadpoleEnd s → ¬ G.Adj u (φ v)) :
    u ∉ Set.range φ := by
  rintro ⟨v, rfl⟩
  obtain ⟨w, hvw, hwe⟩ := tadpole_exists_adj_ne_end s v
  exact hu_only w hwe ((hT.2.1 v w).mp hvw)

private lemma posAdj_of_adj_not_neg {V : Type*} {G : SignedSimpleGraph V} {a b : V}
    (hadj : G.Adj a b) (hnot : ¬ G.NegAdj a b) : G.PosAdj a b :=
  (G.adj_iff_posAdj_or_negAdj.mp hadj).resolve_right hnot

end Helpers

section CyclesAndGaps

private lemma containsTemplate_C2k_of_extras_tail {V : Type*} {G : SignedSimpleGraph V}
    {s : TadpoleShape} {φ : TadpoleVert s → V} (hT : G.MatchesTemplate (tadpoleTemplate s) φ)
    (E : List V) (hE_ne : 0 < E.length) {a b m : ℕ} (hab : a ≤ b) (hb : b < s.len)
    (hm : 3 ≤ m) (hlen : E.length + (b - a + 1) = 2 * m)
    (hE_nodup : ∀ i j : Fin E.length, i ≠ j → E[i] ≠ E[j])
    (hE_disj : ∀ (i : Fin E.length) (j : Fin s.len), a ≤ j.val → j.val ≤ b → E[i] ≠ φ (.inr j))
    (hE_step : ∀ i : ℕ, (hi : i + 1 < E.length) → G.Adj E[i] E[i + 1])
    (hE_nadj : ∀ i j : Fin E.length, i.val + 1 < j.val → ¬ G.Adj E[i] E[j])
    (hjoin_a : G.Adj E[E.length - 1] (φ (.inr ⟨a, by omega⟩)))
    (hjoin_b : G.Adj (φ (.inr ⟨b, hb⟩)) E[0])
    (hcross : ∀ (i : Fin E.length) (j : Fin s.len), a ≤ j.val → j.val ≤ b →
      (i.val + 1 = E.length → j.val ≠ a) → (i.val = 0 → j.val ≠ b) →
      ¬ G.Adj E[i] (φ (.inr j))) :
    G.ContainsTemplate (C2k m) := by
  let f : Fin (2 * m) → V := fun t ↦
    if ht : t.val < E.length then E[t.val]
    else φ (.inr ⟨a + (t.val - E.length), by omega⟩)
  have hf_lt : ∀ t : Fin (2 * m), (ht : t.val < E.length) → f t = E[t.val] := fun t ht ↦ by
    dsimp only [f]; split_ifs; rfl
  have hf_ge : ∀ t : Fin (2 * m), (ht : E.length ≤ t.val) →
      f t = φ (.inr ⟨a + (t.val - E.length), by omega⟩) := fun t ht ↦ by
    dsimp only [f]
    split_ifs with hlt
    · exact absurd hlt (Nat.not_lt.mpr ht)
    · rfl
  refine containsTemplate_C2k_of_nat_adj hm f ?_ ?_ ?_
  · intro i j hij
    by_cases hi : i.val < E.length <;> by_cases hj : j.val < E.length
    · rw [hf_lt i hi, hf_lt j hj] at hij
      by_contra hne
      exact hE_nodup ⟨i.val, hi⟩ ⟨j.val, hj⟩
        (fun h ↦ hne (Fin.ext (congrArg (Fin.val : Fin E.length → ℕ) h))) hij
    · have hjge : E.length ≤ j.val := Nat.not_lt.mp hj
      rw [hf_lt i hi, hf_ge j hjge] at hij
      exact absurd hij (hE_disj ⟨i.val, hi⟩ ⟨a + (j.val - E.length), by omega⟩
        (by dsimp; omega) (by dsimp; omega))
    · have hige : E.length ≤ i.val := Nat.not_lt.mp hi
      rw [hf_ge i hige, hf_lt j hj] at hij
      exact absurd hij.symm (hE_disj ⟨j.val, hj⟩ ⟨a + (i.val - E.length), by omega⟩
        (by dsimp; omega) (by dsimp; omega))
    · have hige : E.length ≤ i.val := Nat.not_lt.mp hi
      have hjge : E.length ≤ j.val := Nat.not_lt.mp hj
      rw [hf_ge i hige, hf_ge j hjge] at hij
      have heq := congrArg Fin.val (Sum.inr.inj (hT.1 hij))
      dsimp only at heq; exact Fin.ext (by omega)
  · intro i
    have hi_lt := i.isLt
    let next : Fin (2 * m) := ⟨(i.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩
    by_cases hi1 : i.val + 1 < E.length
    · have hmod : next.val = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hn : next.val < E.length := by rw [hmod]; exact hi1
      rw [hf_lt i (by omega), hf_lt next hn]
      simpa [hmod] using hE_step i.val hi1
    · by_cases hi_lastE : i.val + 1 = E.length
      · have hmod : next.val = E.length := by
          dsimp only [next]; rw [hi_lastE, Nat.mod_eq_of_lt (by omega)]
        rw [hf_lt i (by omega), hf_ge next (by omega)]
        have hi_eq : i.val = E.length - 1 := by omega
        have hja : G.Adj E[i.val] (φ (.inr ⟨a, by omega⟩)) := by
          simpa [hi_eq] using hjoin_a
        simpa [hi_lastE, hmod] using hja
      · by_cases hi_end : i.val + 1 < 2 * m
        · have hmod : next.val = i.val + 1 := Nat.mod_eq_of_lt hi_end
          rw [hf_ge i (by omega), hf_ge next (by omega)]
          refine (hT.2.1 _ _).mp (tadpole_adj_tail s (Or.inl ?_))
          dsimp only; rw [hmod]; omega
        · have hi_max : i.val + 1 = 2 * m := by omega
          have hmod : next.val = 0 := by dsimp only [next]; rw [hi_max, Nat.mod_self]
          rw [hf_ge i (by omega), hf_lt next (by rw [hmod]; exact hE_ne)]
          have hidx : (⟨a + (i.val - E.length), by omega⟩ : Fin s.len) = ⟨b, hb⟩ :=
            Fin.ext (by dsimp; omega)
          simpa [hidx, hmod] using hjoin_b
  · intro i j hij hne hclose
    have hi_lt := i.isLt; have hj_lt := j.isLt
    by_cases hi : i.val < E.length <;> by_cases hj : j.val < E.length
    · rw [hf_lt i hi, hf_lt j hj]
      exact hE_nadj ⟨i.val, hi⟩ ⟨j.val, hj⟩ (by dsimp; omega)
    · have hjge : E.length ≤ j.val := Nat.not_lt.mp hj
      rw [hf_lt i hi, hf_ge j hjge]
      refine hcross ⟨i.val, hi⟩ ⟨a + (j.val - E.length), by omega⟩
        (by dsimp; omega) (by dsimp; omega) ?_ ?_
      · intro h1 h2; dsimp only at h1 h2; omega
      · intro h1 h2; dsimp only at h1 h2; exact hclose ⟨h1, by omega⟩
    · omega
    · have hige : E.length ≤ i.val := Nat.not_lt.mp hi
      have hjge : E.length ≤ j.val := Nat.not_lt.mp hj
      rw [hf_ge i hige, hf_ge j hjge]
      exact tadpole_not_adj_tail hT (by dsimp; omega) (by dsimp; omega)

private lemma cycle_E2 {V : Type*} {G : SignedSimpleGraph V}
    (hC : ∀ k : ℕ, 3 ≤ k → ¬ G.ContainsTemplate (C2k k))
    {s : TadpoleShape} {φ : TadpoleVert s → V} (hT : G.MatchesTemplate (tadpoleTemplate s) φ)
    {e₀ e₁ : V} (a b : ℕ) (he : e₀ ≠ e₁) (hab : a ≤ b) (hb : b < s.len)
    (hm : 3 ≤ (b - a + 3) / 2) (heven : (b - a + 3) % 2 = 0)
    (hdisj₀ : ∀ j : Fin s.len, a ≤ j.val → j.val ≤ b → e₀ ≠ φ (.inr j))
    (hdisj₁ : ∀ j : Fin s.len, a ≤ j.val → j.val ≤ b → e₁ ≠ φ (.inr j))
    (h01 : G.Adj e₀ e₁) (h1a : G.Adj e₁ (φ (.inr ⟨a, by omega⟩)))
    (hb0 : G.Adj (φ (.inr ⟨b, hb⟩)) e₀)
    (hcross₀ : ∀ j : Fin s.len, a ≤ j.val → j.val ≤ b → j.val ≠ b → ¬ G.Adj e₀ (φ (.inr j)))
    (hcross₁ : ∀ j : Fin s.len, a ≤ j.val → j.val ≤ b → j.val ≠ a → ¬ G.Adj e₁ (φ (.inr j))) :
    False := by
  let m := (b - a + 3) / 2
  refine hC m hm (containsTemplate_C2k_of_extras_tail hT [e₀, e₁] (by simp) hab hb hm
    (by simp [m]; omega)
    (fun p q hpq ↦ by
      fin_cases p <;> fin_cases q <;> first | exact absurd rfl hpq | exact he | exact he.symm)
    (fun p j hj1 hj2 ↦ by fin_cases p; exacts [hdisj₀ j hj1 hj2, hdisj₁ j hj1 hj2])
    (fun idx hidx ↦ by
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at hidx
      obtain rfl : idx = 0 := by omega
      exact h01)
    (fun p q hpq ↦ by fin_cases p <;> fin_cases q <;> simp at hpq)
    h1a hb0 fun p j hj1 hj2 hna hnb ↦ by
      fin_cases p; exacts [hcross₀ j hj1 hj2 (hnb rfl), hcross₁ j hj1 hj2 (hna rfl)])

private lemma cycle_E3 {V : Type*} {G : SignedSimpleGraph V}
    (hC : ∀ k : ℕ, 3 ≤ k → ¬ G.ContainsTemplate (C2k k))
    {s : TadpoleShape} {φ : TadpoleVert s → V} (hT : G.MatchesTemplate (tadpoleTemplate s) φ)
    {e₀ e₁ e₂ : V} (a b : ℕ) (h01n : e₀ ≠ e₁) (h02n : e₀ ≠ e₂) (h12n : e₁ ≠ e₂)
    (hab : a ≤ b) (hb : b < s.len) (hm : 3 ≤ (b - a + 4) / 2)
    (heven : (b - a + 4) % 2 = 0)
    (hdisj₀ : ∀ j : Fin s.len, a ≤ j.val → j.val ≤ b → e₀ ≠ φ (.inr j))
    (hdisj₁ : ∀ j : Fin s.len, a ≤ j.val → j.val ≤ b → e₁ ≠ φ (.inr j))
    (hdisj₂ : ∀ j : Fin s.len, a ≤ j.val → j.val ≤ b → e₂ ≠ φ (.inr j))
    (h01 : G.Adj e₀ e₁) (h12 : G.Adj e₁ e₂) (hn02 : ¬ G.Adj e₀ e₂)
    (h2a : G.Adj e₂ (φ (.inr ⟨a, by omega⟩))) (hb0 : G.Adj (φ (.inr ⟨b, hb⟩)) e₀)
    (hcross₀ : ∀ j : Fin s.len, a ≤ j.val → j.val ≤ b → j.val ≠ b → ¬ G.Adj e₀ (φ (.inr j)))
    (hcross₁ : ∀ j : Fin s.len, a ≤ j.val → j.val ≤ b → ¬ G.Adj e₁ (φ (.inr j)))
    (hcross₂ : ∀ j : Fin s.len, a ≤ j.val → j.val ≤ b → j.val ≠ a → ¬ G.Adj e₂ (φ (.inr j))) :
    False := by
  let m := (b - a + 4) / 2
  refine hC m hm (containsTemplate_C2k_of_extras_tail hT [e₀, e₁, e₂] (by simp) hab hb hm
    (by simp [m]; omega)
    (fun p q hpq ↦ by
      fin_cases p <;> fin_cases q <;> first
        | exact absurd rfl hpq | exact h01n | exact h02n | exact h12n
        | exact h01n.symm | exact h02n.symm | exact h12n.symm)
    (fun p j hj1 hj2 ↦ by
      fin_cases p; exacts [hdisj₀ j hj1 hj2, hdisj₁ j hj1 hj2, hdisj₂ j hj1 hj2])
    (fun idx hidx ↦ by
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at hidx
      rcases (by omega : idx = 0 ∨ idx = 1) with rfl | rfl <;> [exact h01; exact h12])
    (fun p q hpq ↦ by
      fin_cases p <;> fin_cases q <;> first | exact hn02 | (exfalso; dsimp at hpq; omega))
    h2a hb0 fun p j hj1 hj2 hna hnb ↦ by
      fin_cases p
      exacts [hcross₀ j hj1 hj2 (hnb rfl), hcross₁ j hj1 hj2, hcross₂ j hj1 hj2 (hna rfl)])

private lemma cycle_E4 {V : Type*} {G : SignedSimpleGraph V}
    (hC : ∀ k : ℕ, 3 ≤ k → ¬ G.ContainsTemplate (C2k k))
    {s : TadpoleShape} {φ : TadpoleVert s → V} (hT : G.MatchesTemplate (tadpoleTemplate s) φ)
    {e₀ e₁ e₂ e₃ : V} (a b : ℕ) (h01n : e₀ ≠ e₁) (h02n : e₀ ≠ e₂) (h03n : e₀ ≠ e₃)
    (h12n : e₁ ≠ e₂) (h13n : e₁ ≠ e₃) (h23n : e₂ ≠ e₃)
    (hab : a ≤ b) (hb : b < s.len) (hm : 3 ≤ (b - a + 5) / 2)
    (heven : (b - a + 5) % 2 = 0)
    (hdisj₀ : ∀ j : Fin s.len, a ≤ j.val → j.val ≤ b → e₀ ≠ φ (.inr j))
    (hdisj₁ : ∀ j : Fin s.len, a ≤ j.val → j.val ≤ b → e₁ ≠ φ (.inr j))
    (hdisj₂ : ∀ j : Fin s.len, a ≤ j.val → j.val ≤ b → e₂ ≠ φ (.inr j))
    (hdisj₃ : ∀ j : Fin s.len, a ≤ j.val → j.val ≤ b → e₃ ≠ φ (.inr j))
    (h01 : G.Adj e₀ e₁) (h12 : G.Adj e₁ e₂) (h23 : G.Adj e₂ e₃)
    (hn02 : ¬ G.Adj e₀ e₂) (hn03 : ¬ G.Adj e₀ e₃) (hn13 : ¬ G.Adj e₁ e₃)
    (h3a : G.Adj e₃ (φ (.inr ⟨a, by omega⟩))) (hb0 : G.Adj (φ (.inr ⟨b, hb⟩)) e₀)
    (hcross₀ : ∀ j : Fin s.len, a ≤ j.val → j.val ≤ b → j.val ≠ b → ¬ G.Adj e₀ (φ (.inr j)))
    (hcross₁ : ∀ j : Fin s.len, a ≤ j.val → j.val ≤ b → ¬ G.Adj e₁ (φ (.inr j)))
    (hcross₂ : ∀ j : Fin s.len, a ≤ j.val → j.val ≤ b → ¬ G.Adj e₂ (φ (.inr j)))
    (hcross₃ : ∀ j : Fin s.len, a ≤ j.val → j.val ≤ b → j.val ≠ a → ¬ G.Adj e₃ (φ (.inr j))) :
    False := by
  let m := (b - a + 5) / 2
  refine hC m hm (containsTemplate_C2k_of_extras_tail hT [e₀, e₁, e₂, e₃] (by simp) hab hb hm
    (by simp [m]; omega)
    (fun p q hpq ↦ by
      fin_cases p <;> fin_cases q <;> first
        | exact absurd rfl hpq | exact h01n | exact h02n | exact h03n | exact h12n
        | exact h13n | exact h23n | exact h01n.symm | exact h02n.symm | exact h03n.symm
        | exact h12n.symm | exact h13n.symm | exact h23n.symm)
    (fun p j hj1 hj2 ↦ by
      fin_cases p
      exacts [hdisj₀ j hj1 hj2, hdisj₁ j hj1 hj2, hdisj₂ j hj1 hj2, hdisj₃ j hj1 hj2])
    (fun idx hidx ↦ by
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at hidx
      rcases (by omega : idx = 0 ∨ idx = 1 ∨ idx = 2) with rfl | rfl | rfl
      exacts [h01, h12, h23])
    (fun p q hpq ↦ by
      fin_cases p <;> fin_cases q <;>
        first | exact hn02 | exact hn03 | exact hn13 | (exfalso; dsimp at hpq; omega))
    h3a hb0 fun p j hj1 hj2 hna hnb ↦ by
      fin_cases p
      exacts [hcross₀ j hj1 hj2 (hnb rfl), hcross₁ j hj1 hj2, hcross₂ j hj1 hj2,
        hcross₃ j hj1 hj2 (hna rfl)])

private lemma tadpole_extremal_adj {V : Type*} {G : SignedSimpleGraph V} {s : TadpoleShape}
    {φ : TadpoleVert s → V} {x' : V} {par : ℕ}
    (hopp : ∀ i : Fin s.len, i.val % 2 ≠ par → ¬ G.Adj x' (φ (.inr i)))
    (hex : ∃ i : Fin s.len, i.val % 2 = par ∧ G.Adj x' (φ (.inr i))) :
    (∃ rmin : Fin s.len, rmin.val % 2 = par ∧ G.Adj x' (φ (.inr rmin)) ∧
      ∀ j : Fin s.len, j.val < rmin.val → ¬ G.Adj x' (φ (.inr j))) ∧
    (∃ rmax : Fin s.len, rmax.val % 2 = par ∧ G.Adj x' (φ (.inr rmax)) ∧
      ∀ j : Fin s.len, rmax.val < j.val → ¬ G.Adj x' (φ (.inr j))) := by
  classical
  let T := Finset.univ.filter (fun i : Fin s.len ↦ i.val % 2 = par ∧ G.Adj x' (φ (.inr i)))
  obtain ⟨i₀, hi₀p, hi₀a⟩ := hex
  have hT_ne : T.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀p, hi₀a⟩⟩
  have hmin := Finset.mem_filter.mp (Finset.min'_mem T hT_ne)
  have hmax := Finset.mem_filter.mp (Finset.max'_mem T hT_ne)
  refine ⟨⟨T.min' hT_ne, hmin.2.1, hmin.2.2, fun j hj had ↦ ?_⟩,
    ⟨T.max' hT_ne, hmax.2.1, hmax.2.2, fun j hj had ↦ ?_⟩⟩
  · by_cases hjp : j.val % 2 = par
    · exact absurd (Fin.le_def.mp (Finset.min'_le T j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjp, had⟩))) (by omega)
    · exact hopp j hjp had
  · by_cases hjp : j.val % 2 = par
    · exact absurd (Fin.le_def.mp (Finset.le_max' T j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjp, had⟩))) (by omega)
    · exact hopp j hjp had

private lemma tadpole_all_parity_adj_of_endpoints {V : Type*} {G : SignedSimpleGraph V}
    (hC : ∀ k : ℕ, 3 ≤ k → ¬ G.ContainsTemplate (C2k k))
    {s : TadpoleShape} {φ : TadpoleVert s → V} (hT : G.MatchesTemplate (tadpoleTemplate s) φ)
    {x' : V} (hx' : x' ∉ Set.range φ) {a₀ b₀ : ℕ} (ha₀ : a₀ < s.len) (hb₀ : b₀ < s.len)
    (hpar : a₀ % 2 = b₀ % 2)
    (hadj_a : G.Adj x' (φ (.inr ⟨a₀, ha₀⟩))) (hadj_b : G.Adj x' (φ (.inr ⟨b₀, hb₀⟩)))
    (hopp : ∀ i : Fin s.len, i.val % 2 ≠ a₀ % 2 → ¬ G.Adj x' (φ (.inr i))) :
    ∀ i : Fin s.len, a₀ ≤ i.val → i.val ≤ b₀ → i.val % 2 = a₀ % 2 → G.Adj x' (φ (.inr i)) := by
  classical
  intro i hi_lo hi_hi hi_par
  by_contra hni
  have ha_lt_i0 : a₀ < i.val :=
    (Nat.eq_or_lt_of_le hi_lo).resolve_left fun h ↦
      hni ((Fin.ext h : (⟨a₀, ha₀⟩ : Fin s.len) = i) ▸ hadj_a)
  let A := Finset.univ.filter (fun j : Fin s.len ↦
    j.val < i.val ∧ j.val % 2 = a₀ % 2 ∧ G.Adj x' (φ (.inr j)))
  have hA_ne : A.Nonempty :=
    ⟨⟨a₀, ha₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_lt_i0, rfl, hadj_a⟩⟩
  let aFin := A.max' hA_ne
  have haFin_mem := Finset.mem_filter.mp (Finset.max'_mem A hA_ne)
  have ha_lt_i : aFin.val < i.val := haFin_mem.2.1
  have ha_par : aFin.val % 2 = a₀ % 2 := haFin_mem.2.2.1
  have ha_adj : G.Adj x' (φ (.inr aFin)) := haFin_mem.2.2.2
  let B := Finset.univ.filter (fun j : Fin s.len ↦
    aFin.val < j.val ∧ j.val % 2 = a₀ % 2 ∧ G.Adj x' (φ (.inr j)))
  have hB_ne : B.Nonempty := ⟨⟨b₀, hb₀⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by dsimp only; omega, hpar.symm, hadj_b⟩⟩
  let bFin := B.min' hB_ne
  have hbFin_mem := Finset.mem_filter.mp (Finset.min'_mem B hB_ne)
  have ha_lt_b : aFin.val < bFin.val := hbFin_mem.2.1
  have hb_par : bFin.val % 2 = a₀ % 2 := hbFin_mem.2.2.1
  have hb_adj : G.Adj x' (φ (.inr bFin)) := hbFin_mem.2.2.2
  have hb_gt_i : i.val < bFin.val := by
    by_contra hle_ib
    rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hle_ib) with hlt | heq
    · exact absurd (Fin.le_def.mp (Finset.le_max' A bFin
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hb_par, hb_adj⟩))) (by omega)
    · exact hni (Fin.ext heq ▸ hb_adj)
  have hno_mid : ∀ j : Fin s.len, aFin.val < j.val → j.val < bFin.val →
      ¬ G.Adj x' (φ (.inr j)) := fun j hj1 hj2 hj_adj ↦ by
    by_cases hj_par : j.val % 2 = a₀ % 2
    · exact absurd (Fin.le_def.mp (Finset.min'_le B j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1, hj_par, hj_adj⟩))) (by omega)
    · exact hopp j hj_par hj_adj
  let m := (bFin.val - aFin.val + 2) / 2
  have hm3 : 3 ≤ m := by omega
  refine hC m hm3 (containsTemplate_C2k_of_extras_tail hT [x'] (by simp)
    (Nat.le_of_lt ha_lt_b) bFin.isLt hm3 (by simp [m]; omega)
    (fun p q hpq ↦ by exfalso; apply hpq; fin_cases p; fin_cases q; rfl)
    (fun p j _ _ heq ↦ by fin_cases p; exact hx' ⟨.inr j, heq.symm⟩)
    (fun idx hidx ↦ by simp at hidx)
    (fun p q hpq ↦ by fin_cases p; fin_cases q; simp at hpq)
    ha_adj hb_adj.symm fun p j hj1 hj2 hna hnb ↦ ?_)
  fin_cases p
  have hja : j.val ≠ aFin.val := fun h ↦ hna rfl h
  have hjb : j.val ≠ bFin.val := fun h ↦ hnb rfl h
  exact hno_mid j (by omega) (by omega)

end CyclesAndGaps

section SignAndCases

private lemma tadpole_inner_pos_of_adj {V : Type*} {G : SignedSimpleGraph V} {X' Y' : Set V}
    (hXY : G.IsSignedBigraphWith X' Y') (hD : ¬ G.ContainsTemplate D)
    {s : TadpoleShape} {φ : TadpoleVert s → V} (hT : G.MatchesTemplate (tadpoleTemplate s) φ)
    {x' : V} (hx' : x' ∉ Set.range φ) (hx'Y : x' ∈ Y')
    {i : Fin s.len} (hi2 : 2 ≤ i.val) (hi_top : i.val + 2 < s.len)
    (h_prev2_X : φ (.inr ⟨i.val - 2, by omega⟩) ∈ X')
    (h_i_X : φ (.inr i) ∈ X')
    (h_next2_X : φ (.inr ⟨i.val + 2, hi_top⟩) ∈ X')
    (h_prev1_Y : φ (.inr ⟨i.val - 1, by omega⟩) ∈ Y')
    (h_next1_Y : φ (.inr ⟨i.val + 1, by omega⟩) ∈ Y')
    (hadj_m2 : G.Adj x' (φ (.inr ⟨i.val - 2, by omega⟩)))
    (hadj_i : G.Adj x' (φ (.inr i)))
    (hadj_p2 : G.Adj x' (φ (.inr ⟨i.val + 2, hi_top⟩))) :
    G.PosAdj x' (φ (.inr i)) := by
  refine posAdj_of_adj_not_neg hadj_i fun hneg ↦ hD ?_
  have hne : ∀ a b : Fin s.len, a.val ≠ b.val → φ (.inr a) ≠ φ (.inr b) := fun a b hab heq ↦
    hab (congrArg Fin.val (Sum.inr.inj (hT.1 heq)))
  have hnx : ∀ a : Fin s.len, φ (.inr a) ≠ x' := fun a heq ↦ hx' ⟨.inr a, heq⟩
  exact containsTemplate_D_of hXY h_prev2_X h_i_X h_next2_X h_prev1_Y hx'Y h_next1_Y
    (hne _ _ (by dsimp; omega)) (hne _ _ (by dsimp; omega)) (hne _ _ (by dsimp; omega))
    (hnx _) (hne _ _ (by dsimp; omega)) (hnx _).symm
    (tadpole_not_adj_tail hT (by dsimp; omega) (by dsimp; omega))
    (tadpole_not_adj_tail hT (by dsimp; omega) (by dsimp; omega))
    hneg.symm
    ((hT.2.1 _ _).mp (tadpole_adj_tail s (Or.inl (by dsimp; omega))))
    hadj_m2.symm
    ((hT.2.1 _ _).mp (tadpole_adj_tail s (Or.inr (by dsimp; omega))))
    ((hT.2.1 _ _).mp (tadpole_adj_tail s (Or.inl rfl)))
    hadj_p2.symm
    ((hT.2.1 _ _).mp (tadpole_adj_tail s (Or.inr rfl)))

private lemma tadpole_one_pos_of_u {V : Type*} {G : SignedSimpleGraph V} {X Y : Set V}
    (hXY : G.IsSignedBigraphWith X Y) (hD : ¬ G.ContainsTemplate D)
    {s : TadpoleShape} {φ : TadpoleVert s → V} (hT : G.MatchesTemplate (tadpoleTemplate s) φ)
    {x' u : V} (hx' : x' ∉ Set.range φ) (hu : u ∉ Set.range φ)
    (hx'X : x' ∈ X) (huY : u ∈ Y) (h3 : 3 < s.len)
    (hv0X : φ (.inr ⟨0, s.len_pos⟩) ∈ X) (hv2X : φ (.inr ⟨2, by omega⟩) ∈ X)
    (hv1Y : φ (.inr ⟨1, by omega⟩) ∈ Y) (hv3Y : φ (.inr ⟨3, h3⟩) ∈ Y)
    (hu0 : G.Adj (φ (tadpoleEnd s)) u) (hux' : G.Adj x' u)
    (hn2u : ¬ G.Adj u (φ (.inr ⟨2, by omega⟩)))
    (hadj1 : G.Adj x' (φ (.inr ⟨1, by omega⟩)))
    (hadj3 : G.Adj x' (φ (.inr ⟨3, h3⟩))) :
    G.PosAdj x' (φ (.inr ⟨1, by omega⟩)) := by
  refine posAdj_of_adj_not_neg hadj1 fun hneg ↦ hD ?_
  have hne : ∀ a b : Fin s.len, a.val ≠ b.val → φ (.inr a) ≠ φ (.inr b) := fun a b hab heq ↦
    hab (congrArg Fin.val (Sum.inr.inj (hT.1 heq)))
  have hnx : ∀ a : Fin s.len, φ (.inr a) ≠ x' := fun a heq ↦ hx' ⟨.inr a, heq⟩
  have hnu : ∀ a : Fin s.len, φ (.inr a) ≠ u := fun a heq ↦ hu ⟨.inr a, heq⟩
  exact containsTemplate_D_of hXY hv0X hx'X hv2X huY hv1Y hv3Y
    (hnx _) (hne _ _ (by dsimp; omega)) (hnx _).symm
    (hnu _).symm (hnu _).symm (hne _ _ (by dsimp; omega))
    (tadpole_not_adj_tail hT (by dsimp; omega) (by dsimp; omega))
    (fun h ↦ hn2u h.symm) hneg
    (by simpa [tadpoleEnd_def] using hu0)
    ((hT.2.1 _ _).mp (tadpole_adj_tail s (Or.inl rfl)))
    hux' hadj3
    ((hT.2.1 _ _).mp (tadpole_adj_tail s (Or.inr rfl)))
    ((hT.2.1 _ _).mp (tadpole_adj_tail s (Or.inl rfl)))

private lemma tadpole_neck_pos_of_prev {V : Type*} {G : SignedSimpleGraph V} {A B : Set V}
    (hXY : G.IsSignedBigraphWith A B) (hF5 : ¬ G.ContainsTemplate F5)
    (hD : ¬ G.ContainsTemplate D) {s : TadpoleShape} {φ : TadpoleVert s → V}
    (hT : G.MatchesTemplate (tadpoleTemplate s) φ) (hk2 : 2 ≤ s.len)
    {x' vprev : V} (hx' : x' ∉ Set.range φ) (hvp_ne_neck : vprev ≠ φ (tadpoleNeck s))
    (hvp_ne_w : vprev ≠ φ (tadpoleW s)) (hvp_A : vprev ∈ A)
    (h_neck_A : φ (tadpoleNeck s) ∈ A) (hw_A : φ (tadpoleW s) ∈ A)
    (h_pred_B : φ (.inr ⟨s.len - 2, by omega⟩) ∈ B) (hx'B : x' ∈ B) (hyB : φ (tadpoleY s) ∈ B)
    (hn_vp_y : ¬ G.Adj vprev (φ (tadpoleY s)))
    (hadj_vp_pred : G.Adj vprev (φ (.inr ⟨s.len - 2, by omega⟩)))
    (hadj_vp_x' : G.Adj vprev x') (hadj_w_x' : G.Adj (φ (tadpoleW s)) x')
    (hadj_neck_x' : G.Adj (φ (tadpoleNeck s)) x') :
    G.PosAdj x' (φ (tadpoleNeck s)) := by
  refine posAdj_of_adj_not_neg hadj_neck_x'.symm fun hneg ↦ ?_
  have hne_nw : φ (tadpoleNeck s) ≠ φ (tadpoleW s) := hT.1.ne (tadpoleNeck_ne_w s)
  have hnx_pred : φ (.inr ⟨s.len - 2, by omega⟩) ≠ x' := fun h ↦ hx' ⟨_, h⟩
  have hnx_y : x' ≠ φ (tadpoleY s) := fun h ↦ hx' ⟨_, h.symm⟩
  have h_pred_y : φ (.inr ⟨s.len - 2, by omega⟩) ≠ φ (tadpoleY s) :=
    hT.1.ne (inr_ne_tadpoleY s _)
  have hadj_pred_neck : G.Adj (φ (.inr ⟨s.len - 2, by omega⟩)) (φ (tadpoleNeck s)) := by
    rw [tadpoleNeck_def]
    exact (hT.2.1 _ _).mp (tadpole_adj_tail s (Or.inl (by dsimp; omega)))
  have hadj_neck_y : G.Adj (φ (tadpoleNeck s)) (φ (tadpoleY s)) :=
    (hT.2.1 _ _).mp (tadpole_adj_neck_y s)
  have hadj_w_y : G.Adj (φ (tadpoleW s)) (φ (tadpoleY s)) :=
    (hT.2.1 _ _).mp (tadpole_adj_w_y s)
  cases hty : s.isType2
  · exact hD (containsTemplate_D_of hXY hvp_A h_neck_A hw_A h_pred_B hx'B hyB
      hvp_ne_neck hvp_ne_w hne_nw hnx_pred h_pred_y hnx_y
      hn_vp_y (tadpole_not_adj_w_inr hT (Or.inl hty)) hneg.symm
      hadj_vp_pred hadj_vp_x' hadj_pred_neck.symm hadj_neck_y hadj_w_x' hadj_w_y)
  · exact hF5 (containsTemplate_F5_of hXY hvp_A hw_A h_neck_A h_pred_B hx'B hyB
      hvp_ne_w hvp_ne_neck hne_nw.symm hnx_pred h_pred_y hnx_y
      hn_vp_y (tadpole_neg_w_predNeck hT hty) hneg.symm
      hadj_vp_pred hadj_vp_x' hadj_w_x' hadj_w_y hadj_pred_neck.symm hadj_neck_y)

private lemma tadpole_predNeck_pos_of_prev {V : Type*} {G : SignedSimpleGraph V} {A B : Set V}
    (hXY : G.IsSignedBigraphWith A B) (hD : ¬ G.ContainsTemplate D)
    {s : TadpoleShape} {φ : TadpoleVert s → V} (hT : G.MatchesTemplate (tadpoleTemplate s) φ)
    (hk3 : 3 ≤ s.len) {x' vprev : V} (hx' : x' ∉ Set.range φ)
    (hvp_ne_pred : vprev ≠ φ (.inr ⟨s.len - 2, by omega⟩))
    (hvp_ne_y : vprev ≠ φ (tadpoleY s))
    (hvp_A : vprev ∈ A) (hpred_A : φ (.inr ⟨s.len - 2, by omega⟩) ∈ A)
    (hyA : φ (tadpoleY s) ∈ A)
    (hm3_B : φ (.inr ⟨s.len - 3, by omega⟩) ∈ B) (hx'B : x' ∈ B)
    (hneck_B : φ (tadpoleNeck s) ∈ B)
    (hn_vp_neck : ¬ G.Adj vprev (φ (tadpoleNeck s)))
    (hadj_vp_m3 : G.Adj vprev (φ (.inr ⟨s.len - 3, by omega⟩)))
    (hadj_vp_x' : G.Adj vprev x') (hadj_y_x' : G.Adj (φ (tadpoleY s)) x')
    (hadj_pred_x' : G.Adj (φ (.inr ⟨s.len - 2, by omega⟩)) x') :
    G.PosAdj x' (φ (.inr ⟨s.len - 2, by omega⟩)) := by
  refine posAdj_of_adj_not_neg hadj_pred_x'.symm fun hneg ↦ hD ?_
  have hne_m3_neck : φ (.inr ⟨s.len - 3, by omega⟩) ≠ φ (tadpoleNeck s) := by
    rw [tadpoleNeck_def]
    exact hT.1.ne (fun h ↦ (Fin.ext_iff.not.mpr (by dsimp; omega) :
      (⟨s.len - 3, by omega⟩ : Fin s.len) ≠ ⟨s.len - 1, by omega⟩) (Sum.inr.inj h))
  have hadj_pred_neck : G.Adj (φ (.inr ⟨s.len - 2, by omega⟩)) (φ (tadpoleNeck s)) := by
    rw [tadpoleNeck_def]
    exact (hT.2.1 _ _).mp (tadpole_adj_tail s (Or.inl (by dsimp; omega)))
  exact containsTemplate_D_of hXY hvp_A hpred_A hyA hm3_B hx'B hneck_B
    hvp_ne_pred hvp_ne_y (hT.1.ne (inr_ne_tadpoleY s _))
    (fun h ↦ hx' ⟨_, h⟩) hne_m3_neck (fun h ↦ hx' ⟨_, h.symm⟩)
    hn_vp_neck (tadpole_not_adj_y_inr hT (by dsimp; omega)) hneg.symm
    hadj_vp_m3 hadj_vp_x' ((hT.2.1 _ _).mp (tadpole_adj_tail s (Or.inr (by dsimp; omega))))
    hadj_pred_neck hadj_y_x' ((hT.2.1 _ _).mp (tadpole_adj_neck_y s)).symm

private lemma tadpole_head_yz_pos_of_predNeck {V : Type*} {G : SignedSimpleGraph V}
    (hF : IsCalFFree G)
    {A B : Set V} (hXY : G.IsSignedBigraphWith A B) {s : TadpoleShape}
    {φ : TadpoleVert s → V} (hT : G.MatchesTemplate (tadpoleTemplate s) φ) (hk2 : 2 ≤ s.len)
    {x' : V} (hx' : x' ∉ Set.range φ) (hx'B : x' ∈ B)
    (hpredA : φ (.inr ⟨s.len - 2, by omega⟩) ∈ A)
    (hyA : φ (tadpoleY s) ∈ A) (hzA : φ (tadpoleZ s) ∈ A)
    (hneckB : φ (tadpoleNeck s) ∈ B) (hwB : φ (tadpoleW s) ∈ B)
    (hadj_pred : G.Adj x' (φ (.inr ⟨s.len - 2, by omega⟩)))
    (hadj_y : G.Adj x' (φ (tadpoleY s))) :
    G.Adj x' (φ (tadpoleZ s)) ∧ G.PosAdj x' (φ (tadpoleY s)) ∧ G.PosAdj x' (φ (tadpoleZ s)) := by
  have hadj_z : G.Adj x' (φ (tadpoleZ s)) := by
    by_contra hnz
    have hpred_neck : G.Adj (φ (.inr ⟨s.len - 2, by omega⟩)) (φ (tadpoleNeck s)) := by
      rw [tadpoleNeck_def]
      exact (hT.2.1 _ _).mp (tadpole_adj_tail s (Or.inl (by dsimp; omega)))
    cases hty : s.isType2
    · exact hF.2.2.2.2.2.2.2.1 (containsTemplate_D_of hXY hpredA hyA hzA hx'B hneckB hwB
        (hT.1.ne (inr_ne_tadpoleY s _)) (hT.1.ne (inr_ne_tadpoleZ s _))
        (hT.1.ne (tadpoleY_ne_z s)) (fun h ↦ hx' ⟨_, h.symm⟩) (fun h ↦ hx' ⟨_, h.symm⟩)
        (hT.1.ne (tadpoleNeck_ne_w s))
        (mt SignedSimpleGraph.Adj.symm (tadpole_not_adj_w_inr hT (Or.inl hty)))
        (mt SignedSimpleGraph.Adj.symm hnz)
        (hT.2.2.2 _ _ (tadpole_neg_neck_y s)).symm
        hadj_pred.symm hpred_neck hadj_y.symm
        ((hT.2.1 _ _).mp (tadpole_adj_w_y s)).symm
        ((hT.2.1 _ _).mp (tadpole_adj_neck_z s)).symm
        ((hT.2.1 _ _).mp (tadpole_adj_w_z s)).symm)
    · exact hF.2.2.2.2.1 (containsTemplate_F5_of hXY hzA hpredA hyA hwB hneckB hx'B
        (hT.1.ne (tadpoleZ_ne_inr s _)) (hT.1.ne (tadpoleZ_ne_y s))
        (hT.1.ne (inr_ne_tadpoleY s _)) (hT.1.ne (tadpoleW_ne_neck s))
        (fun h ↦ hx' ⟨_, h⟩) (fun h ↦ hx' ⟨_, h⟩)
        (mt SignedSimpleGraph.Adj.symm hnz)
        (tadpole_neg_w_predNeck hT hty).symm
        (hT.2.2.2 _ _ (tadpole_neg_neck_y s)).symm
        ((hT.2.1 _ _).mp (tadpole_adj_w_z s)).symm
        ((hT.2.1 _ _).mp (tadpole_adj_neck_z s)).symm
        hpred_neck hadj_pred.symm
        ((hT.2.1 _ _).mp (tadpole_adj_w_y s)).symm
        hadj_y.symm)
  have pos_y : ∀ {φ' : TadpoleVert s → V},
      G.MatchesTemplate (tadpoleTemplate s) φ' → x' ∉ Set.range φ' →
      φ' (.inr ⟨s.len - 2, by omega⟩) ∈ A → φ' (tadpoleY s) ∈ A → φ' (tadpoleZ s) ∈ A →
      φ' (tadpoleNeck s) ∈ B → φ' (tadpoleW s) ∈ B →
      G.Adj x' (φ' (.inr ⟨s.len - 2, by omega⟩)) →
      G.Adj x' (φ' (tadpoleY s)) → G.Adj x' (φ' (tadpoleZ s)) →
      G.PosAdj x' (φ' (tadpoleY s)) := by
    intro φ' hT' hx'' hpA hyA' hzA' hnB hwB' hap hay haz
    refine posAdj_of_adj_not_neg hay fun hneg ↦ ?_
    have hpred_neck : G.Adj (φ' (.inr ⟨s.len - 2, by omega⟩)) (φ' (tadpoleNeck s)) := by
      rw [tadpoleNeck_def]
      exact (hT'.2.1 _ _).mp (tadpole_adj_tail s (Or.inl (by dsimp; omega)))
    cases hty : s.isType2
    · exact hF.2.2.2.2.1 (containsTemplate_F5_of hXY hpA hyA' hzA' hx'B hnB hwB'
        (hT'.1.ne (inr_ne_tadpoleY s _)) (hT'.1.ne (inr_ne_tadpoleZ s _))
        (hT'.1.ne (tadpoleY_ne_z s)) (fun h ↦ hx'' ⟨_, h.symm⟩) (fun h ↦ hx'' ⟨_, h.symm⟩)
        (hT'.1.ne (tadpoleNeck_ne_w s))
        (mt SignedSimpleGraph.Adj.symm (tadpole_not_adj_w_inr hT' (Or.inl hty)))
        hneg.symm (hT'.2.2.2 _ _ (tadpole_neg_neck_z s)).symm
        hap.symm hpred_neck
        ((hT'.2.1 _ _).mp (tadpole_adj_neck_y s)).symm
        ((hT'.2.1 _ _).mp (tadpole_adj_w_y s)).symm
        haz.symm
        ((hT'.2.1 _ _).mp (tadpole_adj_w_z s)).symm)
    · exact hF.2.2.2.1 (containsTemplate_F4_of hXY hpA hyA' hzA' hwB' hx'B hnB
        (hT'.1.ne (inr_ne_tadpoleY s _)) (hT'.1.ne (inr_ne_tadpoleZ s _))
        (hT'.1.ne (tadpoleY_ne_z s)) (fun h ↦ hx'' ⟨_, h⟩)
        (hT'.1.ne (tadpoleW_ne_neck s)) (fun h ↦ hx'' ⟨_, h.symm⟩)
        (tadpole_neg_w_predNeck hT' hty).symm
        hneg.symm
        (hT'.2.2.2 _ _ (tadpole_neg_neck_z s)).symm
        hap.symm hpred_neck
        ((hT'.2.1 _ _).mp (tadpole_adj_w_y s)).symm
        ((hT'.2.1 _ _).mp (tadpole_adj_neck_y s)).symm
        ((hT'.2.1 _ _).mp (tadpole_adj_w_z s)).symm
        haz.symm)
  refine ⟨hadj_z, pos_y hT hx' hpredA hyA hzA hneckB hwB hadj_pred hadj_y hadj_z, ?_⟩
  exact pos_y (swapYZ_matchesTemplate hT) (fun ⟨v, hv⟩ ↦ hx' ⟨swapYZ s v, hv⟩)
    hpredA hzA hyA hneckB hwB hadj_pred hadj_z hadj_y

private lemma tadpole_max_to_neck {V : Type*} {G : SignedSimpleGraph V} (hF : IsCalFFree G)
    {A B : Set V} (hXY : G.IsSignedBigraphWith A B) {s : TadpoleShape}
    {φ : TadpoleVert s → V} (hT : G.MatchesTemplate (tadpoleTemplate s) φ)
    (hpart : ∀ v : TadpoleVert s, (φ v ∈ A ↔ tadpolePart s v = ⟨(s.len - 1) % 2,
      Nat.mod_lt _ (by decide)⟩) ∧ (φ v ∈ B ↔ tadpolePart s v = 1 - ⟨(s.len - 1) % 2,
      Nat.mod_lt _ (by decide)⟩))
    (hk3 : 3 ≤ s.len) {x' : V} (hx' : x' ∉ Set.range φ) (hx'B : x' ∈ B)
    (hwA : φ (tadpoleW s) ∈ A) (hyB : φ (tadpoleY s) ∈ B)
    (hadj_w : G.Adj x' (φ (tadpoleW s)))
    {t : Fin s.len} (ht_par : t.val % 2 = (s.len - 1) % 2) (ht_adj : G.Adj x' (φ (.inr t)))
    (hno_after : ∀ j : Fin s.len, t.val < j.val → ¬ G.Adj x' (φ (.inr j))) :
    G.Adj x' (φ (.inr ⟨s.len - 1, by omega⟩)) := by
  have ht_top : t.val = s.len - 1 := by
    by_contra hnt
    have ht_lt : t.val < s.len - 1 := by have := t.isLt; omega
    have ht_le2 : t.val + 2 ≤ s.len - 1 := by omega
    cases hty : s.isType2
    · exact cycle_E3 hF.2.2.2.2.2.2.1 hT t.val (s.len - 1)
        (hT.1.ne (tadpoleY_ne_w s)) (fun h ↦ hx' ⟨tadpoleY s, h⟩)
        (fun h ↦ hx' ⟨tadpoleW s, h⟩) (by omega) (by omega) (by omega) (by omega)
        (fun j _ _ ↦ hT.1.ne (tadpoleY_ne_inr s j))
        (fun j _ _ ↦ hT.1.ne (tadpoleW_ne_inr s j))
        (fun j _ _ heq ↦ hx' ⟨.inr j, heq.symm⟩)
        ((hT.2.1 _ _).mp (tadpole_adj_w_y s)).symm hadj_w.symm
        (fun had ↦ Set.disjoint_right.mp hXY.disjoint hx'B (hXY.mem_of_mem_adj' hyB had.symm))
        ht_adj (by simpa [tadpoleNeck_def] using (hT.2.1 _ _).mp (tadpole_adj_neck_y s))
        (fun j _ _ hjb ↦ tadpole_not_adj_y_inr hT hjb)
        (fun j _ _ ↦ tadpole_not_adj_w_inr hT (Or.inl hty))
        (fun j hj1 _ hja ↦ hno_after j (by omega))
    · by_cases htm : t.val = s.len - 3
      · have ht_eq : t = ⟨s.len - 3, by omega⟩ := Fin.ext htm
        have ht_adj' : G.Adj x' (φ (.inr ⟨s.len - 3, by omega⟩)) := ht_eq ▸ ht_adj
        have hne_end : (⟨s.len - 3, by omega⟩ : Fin s.len) ≠ ⟨s.len - 1, by omega⟩ :=
          Fin.ext_iff.not.mpr (by dsimp; omega)
        have hmem_m2 : φ (.inr ⟨s.len - 2, by omega⟩) ∈ B := (hpart _).2.mpr (by
          rw [tadpolePart_inr]; apply Fin.ext
          rcases Nat.mod_two_eq_zero_or_one (s.len - 1) with h0 | h1
          · simp [h0]; omega
          · simp [h1]; omega)
        refine hF.2.2.2.2.2.2.2.1 (containsTemplate_D_of hXY
          ((hpart _).1.mpr (by rw [tadpolePart_inr]; exact Fin.ext (by dsimp; omega)))
          hwA
          ((hpart _).1.mpr (by rw [tadpolePart_inr]))
          hx'B hmem_m2 hyB
          (hT.1.ne (inr_ne_tadpoleW s _))
          (hT.1.ne (fun h ↦ hne_end (Sum.inr.inj h)))
          (hT.1.ne (tadpoleW_ne_inr s _))
          (fun h ↦ hx' ⟨_, h.symm⟩) (fun h ↦ hx' ⟨_, h.symm⟩) (hT.1.ne (inr_ne_tadpoleY s _))
          (mt SignedSimpleGraph.Adj.symm (tadpole_not_adj_y_inr hT (by dsimp; omega)))
          (fun had ↦ hno_after ⟨s.len - 1, by omega⟩ (by dsimp; omega) had.symm)
          (tadpole_neg_w_predNeck hT hty)
          ht_adj'.symm
          ((hT.2.1 _ _).mp (tadpole_adj_tail s (Or.inl (by dsimp; omega))))
          hadj_w.symm ((hT.2.1 _ _).mp (tadpole_adj_w_y s))
          ((hT.2.1 _ _).mp (tadpole_adj_tail s (Or.inr (by dsimp; omega))))
          (by simpa [tadpoleNeck_def] using (hT.2.1 _ _).mp (tadpole_adj_neck_y s)))
      · have ht_le4 : t.val + 4 ≤ s.len - 1 := by omega
        exact cycle_E2 hF.2.2.2.2.2.2.1 hT t.val (s.len - 2)
          (fun h ↦ hx' ⟨tadpoleW s, h⟩) (by omega) (by omega) (by omega) (by omega)
          (fun j _ _ ↦ hT.1.ne (tadpoleW_ne_inr s j))
          (fun j _ _ heq ↦ hx' ⟨.inr j, heq.symm⟩)
          hadj_w.symm ht_adj (tadpole_neg_w_predNeck hT hty).adj.symm
          (fun j _ hj2 hjb ↦ tadpole_not_adj_w_inr hT (Or.inr (by omega)))
          (fun j hj1 _ hja ↦ hno_after j (by omega))
  exact (Fin.ext ht_top : t = ⟨s.len - 1, by omega⟩) ▸ ht_adj

private lemma tadpole_max_to_predNeck {V : Type*} {G : SignedSimpleGraph V}
    (hC : ∀ k : ℕ, 3 ≤ k → ¬ G.ContainsTemplate (C2k k))
    {s : TadpoleShape} {φ : TadpoleVert s → V} (hT : G.MatchesTemplate (tadpoleTemplate s) φ)
    (hk2 : 2 ≤ s.len) {x' : V} (hx' : x' ∉ Set.range φ) (hadj_y : G.Adj x' (φ (tadpoleY s)))
    {r : Fin s.len} (hr_par : r.val % 2 = (s.len - 2) % 2) (hr_adj : G.Adj x' (φ (.inr r)))
    (hno_after : ∀ j : Fin s.len, r.val < j.val → ¬ G.Adj x' (φ (.inr j))) :
    G.Adj x' (φ (.inr ⟨s.len - 2, by omega⟩)) := by
  have hr_top : r.val = s.len - 2 := by
    by_contra hnr
    have hr_le : r.val + 2 ≤ s.len - 2 := by have := r.isLt; omega
    exact cycle_E2 hC hT r.val (s.len - 1)
      (fun h ↦ hx' ⟨tadpoleY s, h⟩) (by omega) (by omega) (by omega) (by omega)
      (fun j _ _ ↦ hT.1.ne (tadpoleY_ne_inr s j))
      (fun j _ _ heq ↦ hx' ⟨.inr j, heq.symm⟩)
      hadj_y.symm hr_adj
      (by simpa [tadpoleNeck_def] using (hT.2.1 _ _).mp (tadpole_adj_neck_y s))
      (fun j _ _ hjb ↦ tadpole_not_adj_y_inr hT hjb)
      (fun j hj1 _ hja ↦ hno_after j (by omega))
  exact (Fin.ext hr_top : r = ⟨s.len - 2, by omega⟩) ▸ hr_adj

private lemma tadpole_min_to_one {V : Type*} {G : SignedSimpleGraph V}
    (hC : ∀ k : ℕ, 3 ≤ k → ¬ G.ContainsTemplate (C2k k))
    {X Y : Set V} (hXY : G.IsSignedBigraphWith X Y) {s : TadpoleShape}
    {φ : TadpoleVert s → V} (hT : G.MatchesTemplate (tadpoleTemplate s) φ)
    (hk2 : 2 ≤ s.len) {x' u : V} (hx' : x' ∉ Set.range φ) (hu : u ∉ Set.range φ)
    (hx'X : x' ∈ X) (huY : u ∈ Y) (hu0 : G.Adj (φ (tadpoleEnd s)) u) (hux' : G.Adj x' u)
    (hu_nadj : ∀ j : Fin s.len, 0 < j.val → ¬ G.Adj u (φ (.inr j)))
    {r : Fin s.len} (hr_odd : r.val % 2 = 1) (hr_adj : G.Adj x' (φ (.inr r)))
    (hno_before : ∀ j : Fin s.len, j.val < r.val → ¬ G.Adj x' (φ (.inr j))) :
    G.Adj x' (φ (.inr ⟨1, by omega⟩)) := by
  have hr1 : r.val = 1 := by
    by_contra hnr1
    have hr3 : 3 ≤ r.val := by omega
    exact cycle_E2 hC hT 0 r.val
      (fun (h : x' = u) ↦ Set.disjoint_left.mp hXY.disjoint hx'X (h ▸ huY))
      (by omega) r.isLt (by omega) (by omega)
      (fun j _ _ heq ↦ hx' ⟨.inr j, heq.symm⟩) (fun j _ _ heq ↦ hu ⟨.inr j, heq.symm⟩)
      hux' (by simpa [tadpoleEnd_def] using hu0.symm) hr_adj.symm
      (fun j _ hj2 hjb ↦ hno_before j (by omega)) (fun j _ _ hja ↦ hu_nadj j (by omega))
  exact (Fin.ext hr1 : r = ⟨1, by omega⟩) ▸ hr_adj

private lemma tadpole_ext_adj_odd {V : Type*} {G : SignedSimpleGraph V} (hF : IsCalFFree G)
    {X Y : Set V} (hXY : G.IsSignedBigraphWith X Y) {s : TadpoleShape}
    {φ : TadpoleVert s → V} (hT : G.MatchesTemplate (tadpoleTemplate s) φ)
    (hend : φ (tadpoleEnd s) ∈ X) {x' : V} (hx' : x' ∉ Set.range φ)
    (hxx' : G.Adj (φ (tadpoleEnd s)) x')
    (hhead : ∃ h ∈ ({tadpoleW s, tadpoleY s, tadpoleZ s} : Set (TadpoleVert s)), G.Adj x' (φ h))
    (hkodd : s.len % 2 = 1) :
    ∀ v : TadpoleVert s, φ v ∈ X →
      G.Adj x' (φ v) ∧ (v ≠ tadpoleEnd s → v ≠ tadpoleW s → G.PosAdj x' (φ v)) := by
  have hx'Y : x' ∈ Y := hXY.mem_of_mem_adj hend hxx'
  have hpart := mem_X_iff_tadpolePart hXY hT hend
  have hp0 : (s.len - 1) % 2 = 0 := by have := s.len_pos; omega
  have hwX : φ (tadpoleW s) ∈ X := (hpart _).1.mpr (by rw [tadpolePart_w]; exact Fin.ext hp0)
  have hyY : φ (tadpoleY s) ∈ Y :=
    (hpart _).2.mpr (by rw [tadpolePart_y]; exact Fin.ext (by simp [hp0]))
  have hzY : φ (tadpoleZ s) ∈ Y :=
    (hpart _).2.mpr (by rw [tadpolePart_z]; exact Fin.ext (by simp [hp0]))
  have hadj_w : G.Adj x' (φ (tadpoleW s)) := by
    rcases hhead with ⟨h, hh, hxh⟩
    rcases hh with rfl | rfl | rfl
    · exact hxh
    · exact absurd hxh (fun had ↦ Set.disjoint_right.mp hXY.disjoint hx'Y
        (hXY.mem_of_mem_adj' hyY had))
    · exact absurd hxh (fun had ↦ Set.disjoint_right.mp hXY.disjoint hx'Y
        (hXY.mem_of_mem_adj' hzY had))
  have hadj0 : G.Adj x' (φ (.inr ⟨0, s.len_pos⟩)) := by simpa [tadpoleEnd_def] using hxx'.symm
  have hopp : ∀ i : Fin s.len, i.val % 2 ≠ 0 → ¬ G.Adj x' (φ (.inr i)) := fun i hi had ↦
    Set.disjoint_right.mp hXY.disjoint hx'Y (hXY.mem_of_mem_adj'
      ((hpart _).2.mpr (by rw [tadpolePart_inr]; exact Fin.ext (by dsimp; omega))) had)
  by_cases hk1 : s.len = 1
  · intro v hvX
    rcases v with a | ⟨i, hi⟩
    · fin_cases a
      · exact ⟨hadj_w, fun _ hnw ↦ absurd rfl hnw⟩
      · exact absurd hvX (Set.disjoint_right.mp hXY.disjoint hyY)
      · exact absurd hvX (Set.disjoint_right.mp hXY.disjoint hzY)
    · have hve : (Sum.inr ⟨i, hi⟩ : TadpoleVert s) = tadpoleEnd s := by
        rw [tadpoleEnd_def]; exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
      exact ⟨hve ▸ hxx'.symm, fun hne _ ↦ absurd hve hne⟩
  · have hk3 : 3 ≤ s.len := by have := s.len_pos; omega
    obtain ⟨_, t, ht_even, ht_adj, hno_after⟩ :=
      tadpole_extremal_adj hopp ⟨⟨0, s.len_pos⟩, rfl, hadj0⟩
    have hpart_m : ∀ v : TadpoleVert s,
        (φ v ∈ X ↔ tadpolePart s v = ⟨(s.len - 1) % 2, Nat.mod_lt _ (by decide)⟩) ∧
        (φ v ∈ Y ↔ tadpolePart s v = 1 - ⟨(s.len - 1) % 2, Nat.mod_lt _ (by decide)⟩) := fun v ↦ by
      have h0 : (⟨(s.len - 1) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 0 := Fin.ext hp0
      rw [h0]; simpa using hpart v
    have hadj_top := tadpole_max_to_neck hF hXY hT hpart_m hk3 hx' hx'Y hwX hyY hadj_w
      (by omega) ht_adj hno_after
    have hall_even : ∀ i : Fin s.len, i.val % 2 = 0 → G.Adj x' (φ (.inr i)) := fun i hi ↦
      tadpole_all_parity_adj_of_endpoints hF.2.2.2.2.2.2.1 hT hx' s.len_pos
        (Nat.sub_lt s.len_pos one_pos) (by omega) hadj0 hadj_top hopp i
        (Nat.zero_le _) (by omega) hi
    intro v hvX
    rcases v with a | ⟨i, hi⟩
    · fin_cases a
      · exact ⟨hadj_w, fun _ hnw ↦ absurd rfl hnw⟩
      · exact absurd hvX (Set.disjoint_right.mp hXY.disjoint hyY)
      · exact absurd hvX (Set.disjoint_right.mp hXY.disjoint hzY)
    · have hv0 := (hpart (.inr ⟨i, hi⟩)).1.mp hvX
      have hi_even : i % 2 = 0 := by rw [tadpolePart_inr] at hv0; exact congrArg Fin.val hv0
      have hadj_i := hall_even ⟨i, hi⟩ hi_even
      refine ⟨hadj_i, fun hne _ ↦ ?_⟩
      have hi0 : 2 ≤ i := by
        have hne0 : i ≠ 0 := fun h0 ↦
          hne (by rw [tadpoleEnd_def]; exact congrArg Sum.inr (Fin.ext h0))
        omega
      by_cases hi_top : i = s.len - 1
      · have hne_02 : (⟨s.len - 3, by omega⟩ : Fin s.len) ≠ ⟨s.len - 1, by omega⟩ :=
          Fin.ext_iff.not.mpr (by dsimp; omega)
        have hpos_neck := tadpole_neck_pos_of_prev hXY hF.2.2.2.2.1 hF.2.2.2.2.2.2.2.1 hT
          (by omega) hx' (by rw [tadpoleNeck_def]; exact hT.1.ne (fun h ↦ hne_02 (Sum.inr.inj h)))
          (hT.1.ne (inr_ne_tadpoleW s _))
          ((hpart _).1.mpr (by rw [tadpolePart_inr]; exact Fin.ext (by dsimp; omega)))
          ((hpart _).1.mpr (by rw [tadpolePart_neck]; exact Fin.ext hp0)) hwX
          ((hpart _).2.mpr (by rw [tadpolePart_inr]; exact Fin.ext (by dsimp; omega))) hx'Y hyY
          (mt SignedSimpleGraph.Adj.symm (tadpole_not_adj_y_inr hT (by dsimp; omega)))
          ((hT.2.1 _ _).mp (tadpole_adj_tail s (Or.inl (by dsimp; omega))))
          (hall_even ⟨s.len - 3, by omega⟩ (by dsimp; omega)).symm hadj_w.symm
          (by rw [tadpoleNeck_def]; exact hadj_top.symm)
        rw [tadpoleNeck_def] at hpos_neck
        exact (Fin.ext hi_top.symm : (⟨s.len - 1, by omega⟩ : Fin s.len) = ⟨i, hi⟩) ▸ hpos_neck
      · have hi_top2 : i + 2 < s.len := by omega
        exact tadpole_inner_pos_of_adj hXY hF.2.2.2.2.2.2.2.1 hT hx' hx'Y hi0 hi_top2
          ((hpart _).1.mpr (by rw [tadpolePart_inr]; exact Fin.ext (by dsimp; omega))) hvX
          ((hpart _).1.mpr (by rw [tadpolePart_inr]; exact Fin.ext (by dsimp; omega)))
          ((hpart _).2.mpr (by rw [tadpolePart_inr]; exact Fin.ext (by dsimp; omega)))
          ((hpart _).2.mpr (by rw [tadpolePart_inr]; exact Fin.ext (by dsimp; omega)))
          (hall_even ⟨i - 2, by omega⟩ (by dsimp; omega)) hadj_i
          (hall_even ⟨i + 2, hi_top2⟩ (by dsimp; omega))

private lemma tadpole_ext_adj_even_of_y {V : Type*} {G : SignedSimpleGraph V} (hF : IsCalFFree G)
    {X Y : Set V} (hXY : G.IsSignedBigraphWith X Y) {s : TadpoleShape}
    {φ : TadpoleVert s → V} (hT : G.MatchesTemplate (tadpoleTemplate s) φ)
    (hend : φ (tadpoleEnd s) ∈ X) {x' : V} (hx' : x' ∉ Set.range φ)
    (hxx' : G.Adj (φ (tadpoleEnd s)) x') (hadj_y : G.Adj x' (φ (tadpoleY s)))
    (hkeven : s.len % 2 = 0) :
    ∀ v : TadpoleVert s, φ v ∈ X →
      G.Adj x' (φ v) ∧ (v ≠ tadpoleEnd s → v ≠ tadpoleW s → G.PosAdj x' (φ v)) := by
  have hk2 : 2 ≤ s.len := by have := s.len_pos; omega
  have hx'Y : x' ∈ Y := hXY.mem_of_mem_adj hend hxx'
  have hpart := mem_X_iff_tadpolePart hXY hT hend
  have hp1 : (s.len - 1) % 2 = 1 := by omega
  have hwY : φ (tadpoleW s) ∈ Y := (hpart _).2.mpr (by rw [tadpolePart_w]; exact Fin.ext hp1)
  have hyX : φ (tadpoleY s) ∈ X :=
    (hpart _).1.mpr (by rw [tadpolePart_y]; exact Fin.ext (by simp [hp1]))
  have hzX : φ (tadpoleZ s) ∈ X :=
    (hpart _).1.mpr (by rw [tadpolePart_z]; exact Fin.ext (by simp [hp1]))
  have hneckY : φ (tadpoleNeck s) ∈ Y :=
    (hpart _).2.mpr (by rw [tadpolePart_neck]; exact Fin.ext hp1)
  have hpredX : φ (.inr ⟨s.len - 2, by omega⟩) ∈ X :=
    (hpart _).1.mpr (by rw [tadpolePart_inr]; exact Fin.ext (by dsimp; omega))
  have hadj0 : G.Adj x' (φ (.inr ⟨0, s.len_pos⟩)) := by simpa [tadpoleEnd_def] using hxx'.symm
  have hopp : ∀ i : Fin s.len, i.val % 2 ≠ 0 → ¬ G.Adj x' (φ (.inr i)) := fun i hi had ↦
    Set.disjoint_right.mp hXY.disjoint hx'Y (hXY.mem_of_mem_adj'
      ((hpart _).2.mpr (by rw [tadpolePart_inr]; exact Fin.ext (by dsimp; omega))) had)
  obtain ⟨_, r, hr_even, hr_adj, hno_after⟩ :=
    tadpole_extremal_adj hopp ⟨⟨0, s.len_pos⟩, rfl, hadj0⟩
  have hadj_pred := tadpole_max_to_predNeck hF.2.2.2.2.2.2.1 hT hk2 hx' hadj_y
    (by omega) hr_adj hno_after
  have hyz := tadpole_head_yz_pos_of_predNeck hF hXY hT hk2 hx' hx'Y hpredX hyX hzX hneckY hwY
    hadj_pred hadj_y
  have hall_even : ∀ i : Fin s.len, i.val % 2 = 0 → G.Adj x' (φ (.inr i)) := fun i hi ↦
    tadpole_all_parity_adj_of_endpoints hF.2.2.2.2.2.2.1 hT hx' s.len_pos (by omega) (by omega)
      hadj0 hadj_pred hopp i (Nat.zero_le _) (by have := i.isLt; omega) hi
  intro v hvX
  rcases v with a | ⟨i, hi⟩
  · fin_cases a
    · exact absurd hvX (Set.disjoint_right.mp hXY.disjoint hwY)
    · exact ⟨hadj_y, fun _ _ ↦ hyz.2.1⟩
    · exact ⟨hyz.1, fun _ _ ↦ hyz.2.2⟩
  · have hv0 := (hpart (.inr ⟨i, hi⟩)).1.mp hvX
    have hi_even : i % 2 = 0 := by rw [tadpolePart_inr] at hv0; exact congrArg Fin.val hv0
    have hadj_i := hall_even ⟨i, hi⟩ hi_even
    refine ⟨hadj_i, fun hne _ ↦ ?_⟩
    have hi2 : 2 ≤ i := by
      have hne0 : i ≠ 0 := fun h0 ↦
        hne (by rw [tadpoleEnd_def]; exact congrArg Sum.inr (Fin.ext h0))
      omega
    by_cases hi_top : i = s.len - 2
    · have hne_m4_m2 : (⟨s.len - 4, by omega⟩ : Fin s.len) ≠ ⟨s.len - 2, by omega⟩ :=
        Fin.ext_iff.not.mpr (by dsimp; omega)
      have hpos := tadpole_predNeck_pos_of_prev hXY hF.2.2.2.2.2.2.2.1 hT (by omega) hx'
        (hT.1.ne (fun h ↦ hne_m4_m2 (Sum.inr.inj h))) (hT.1.ne (inr_ne_tadpoleY s _))
        ((hpart _).1.mpr (by rw [tadpolePart_inr]; exact Fin.ext (by dsimp; omega)))
        hpredX hyX ((hpart _).2.mpr (by rw [tadpolePart_inr]; exact Fin.ext (by dsimp; omega)))
        hx'Y hneckY
        (by rw [tadpoleNeck_def]; exact tadpole_not_adj_tail hT (by dsimp; omega) (by dsimp; omega))
        ((hT.2.1 _ _).mp (tadpole_adj_tail s (Or.inl (by dsimp; omega))))
        (hall_even ⟨s.len - 4, by omega⟩ (by dsimp; omega)).symm hadj_y.symm hadj_pred.symm
      exact (Fin.ext hi_top.symm : (⟨s.len - 2, by omega⟩ : Fin s.len) = ⟨i, hi⟩) ▸ hpos
    · have hi_top2 : i + 2 < s.len := by omega
      exact tadpole_inner_pos_of_adj hXY hF.2.2.2.2.2.2.2.1 hT hx' hx'Y hi2 hi_top2
        ((hpart _).1.mpr (by rw [tadpolePart_inr]; exact Fin.ext (by dsimp; omega))) hvX
        ((hpart _).1.mpr (by rw [tadpolePart_inr]; exact Fin.ext (by dsimp; omega)))
        ((hpart _).2.mpr (by rw [tadpolePart_inr]; exact Fin.ext (by dsimp; omega)))
        ((hpart _).2.mpr (by rw [tadpolePart_inr]; exact Fin.ext (by dsimp; omega)))
        (hall_even ⟨i - 2, by omega⟩ (by dsimp; omega)) hadj_i
        (hall_even ⟨i + 2, hi_top2⟩ (by dsimp; omega))

private lemma tadpole_ext_common_odd_of_y {V : Type*} {G : SignedSimpleGraph V} (hF : IsCalFFree G)
    {X Y : Set V} (hXY : G.IsSignedBigraphWith X Y) {s : TadpoleShape}
    {φ : TadpoleVert s → V} (hT : G.MatchesTemplate (tadpoleTemplate s) φ)
    (hend : φ (tadpoleEnd s) ∈ X) {x' u : V} (hx' : x' ∉ Set.range φ)
    (hu0 : G.Adj (φ (tadpoleEnd s)) u) (hux' : G.Adj x' u)
    (hu_only : ∀ v : TadpoleVert s, v ≠ tadpoleEnd s → ¬ G.Adj u (φ v))
    (hadj_y : G.Adj x' (φ (tadpoleY s))) (hkodd : s.len % 2 = 1) :
    ∀ v : TadpoleVert s, φ v ∈ Y →
      G.Adj x' (φ v) ∧ (v ≠ tadpoleEnd s → v ≠ tadpoleW s → G.PosAdj x' (φ v)) := by
  have hu : u ∉ Set.range φ := not_mem_range_of_adj_end_only hT hu0 hu_only
  have huY : u ∈ Y := hXY.mem_of_mem_adj hend hu0
  have hx'X : x' ∈ X := hXY.mem_of_mem_adj' huY hux'
  have hpart := mem_X_iff_tadpolePart hXY hT hend
  have hp0 : (s.len - 1) % 2 = 0 := by have := s.len_pos; omega
  have hwX : φ (tadpoleW s) ∈ X := (hpart _).1.mpr (by rw [tadpolePart_w]; exact Fin.ext hp0)
  have hyY : φ (tadpoleY s) ∈ Y :=
    (hpart _).2.mpr (by rw [tadpolePart_y]; exact Fin.ext (by simp [hp0]))
  have hzY : φ (tadpoleZ s) ∈ Y :=
    (hpart _).2.mpr (by rw [tadpolePart_z]; exact Fin.ext (by simp [hp0]))
  have hneckX : φ (tadpoleNeck s) ∈ X :=
    (hpart _).1.mpr (by rw [tadpolePart_neck]; exact Fin.ext hp0)
  have hopp : ∀ i : Fin s.len, i.val % 2 ≠ 1 → ¬ G.Adj x' (φ (.inr i)) := fun i hi had ↦
    Set.disjoint_left.mp hXY.disjoint hx'X (hXY.mem_of_mem_adj
      ((hpart _).1.mpr (by rw [tadpolePart_inr]; exact Fin.ext (by dsimp; omega))) had.symm)
  by_cases hk1 : s.len = 1
  · have h_end_eq_neck : tadpoleEnd s = tadpoleNeck s := by
      rw [tadpoleEnd_def, tadpoleNeck_def]; exact congrArg Sum.inr (Fin.ext (by omega))
    have hadj_z : G.Adj x' (φ (tadpoleZ s)) := by
      by_contra hnz
      exact hF.2.2.2.2.2.2.2.1 (containsTemplate_D_of hXY hx'X hend hwX huY hyY hzY
        (fun h ↦ hx' ⟨_, h.symm⟩) (fun h ↦ hx' ⟨_, h.symm⟩) (hT.1.ne (tadpoleEnd_ne_w s))
        (fun h ↦ hu ⟨_, h.symm⟩) (fun h ↦ hu ⟨_, h.symm⟩) (hT.1.ne (tadpoleY_ne_z s))
        hnz (mt SignedSimpleGraph.Adj.symm (hu_only _ (tadpoleW_ne_end s)))
        (h_end_eq_neck ▸ hT.2.2.2 _ _ (tadpole_neg_neck_y s))
        hux' hadj_y hu0 (h_end_eq_neck ▸ (hT.2.1 _ _).mp (tadpole_adj_neck_z s))
        ((hT.2.1 _ _).mp (tadpole_adj_w_y s)) ((hT.2.1 _ _).mp (tadpole_adj_w_z s)))
    have pos_yz : ∀ {φ' : TadpoleVert s → V},
        G.MatchesTemplate (tadpoleTemplate s) φ' → x' ∉ Set.range φ' → u ∉ Set.range φ' →
        φ' (tadpoleEnd s) ∈ X → φ' (tadpoleW s) ∈ X →
        φ' (tadpoleY s) ∈ Y → φ' (tadpoleZ s) ∈ Y →
        G.Adj (φ' (tadpoleEnd s)) u →
        (∀ v : TadpoleVert s, v ≠ tadpoleEnd s → ¬ G.Adj u (φ' v)) →
        G.Adj x' (φ' (tadpoleY s)) → G.Adj x' (φ' (tadpoleZ s)) →
        G.PosAdj x' (φ' (tadpoleY s)) := by
      intro φ' hT' hx'' hu' hend' hwX' hyY' hzY' hu0' hu_o' hay haz
      refine posAdj_of_adj_not_neg hay fun hneg ↦ hF.2.2.2.2.1 ?_
      exact containsTemplate_F5_of hXY hwX' hx'X hend' hyY' hzY' huY
        (fun h ↦ hx'' ⟨_, h⟩) (hT'.1.ne (tadpoleW_ne_end s)) (fun h ↦ hx'' ⟨_, h.symm⟩)
        (hT'.1.ne (tadpoleY_ne_z s)) (fun h ↦ hu' ⟨_, h⟩) (fun h ↦ hu' ⟨_, h⟩)
        (mt SignedSimpleGraph.Adj.symm (hu_o' _ (tadpoleW_ne_end s)))
        hneg (h_end_eq_neck ▸ hT'.2.2.2 _ _ (tadpole_neg_neck_z s))
        ((hT'.2.1 _ _).mp (tadpole_adj_w_y s)) ((hT'.2.1 _ _).mp (tadpole_adj_w_z s))
        haz hux' (h_end_eq_neck ▸ (hT'.2.1 _ _).mp (tadpole_adj_neck_y s)) hu0'
    have hpos_y := pos_yz hT hx' hu hend hwX hyY hzY hu0 hu_only hadj_y hadj_z
    have hpos_z := pos_yz (swapYZ_matchesTemplate hT) (fun ⟨v, hv⟩ ↦ hx' ⟨swapYZ s v, hv⟩)
      (fun ⟨v, hv⟩ ↦ hu ⟨swapYZ s v, hv⟩) hend hwX hzY hyY hu0
      (fun v hv ↦ hu_only (swapYZ s v) fun h ↦ hv ((swapYZ s).injective h)) hadj_z hadj_y
    intro v hvY
    rcases v with a | ⟨i, hi⟩
    · fin_cases a
      · exact absurd hvY (Set.disjoint_left.mp hXY.disjoint hwX)
      · exact ⟨hadj_y, fun _ _ ↦ hpos_y⟩
      · exact ⟨hadj_z, fun _ _ ↦ hpos_z⟩
    · have hi0 : (⟨i, hi⟩ : Fin s.len) = ⟨0, s.len_pos⟩ := Fin.ext (by omega)
      have hend' : φ (.inr ⟨i, hi⟩) ∈ X := by simpa [tadpoleEnd_def, hi0] using hend
      exact absurd hvY (Set.disjoint_left.mp hXY.disjoint hend')
  · have hk3 : 3 ≤ s.len := by have := s.len_pos; omega
    have hu_nadj : ∀ j : Fin s.len, 0 < j.val → ¬ G.Adj u (φ (.inr j)) := fun j hj ↦
      hu_only (.inr j) (by rw [tadpoleEnd_def]; simp [Fin.ext_iff]; omega)
    have hpredY : φ (.inr ⟨s.len - 2, by omega⟩) ∈ Y :=
      (hpart _).2.mpr (by rw [tadpolePart_inr]; exact Fin.ext (by dsimp; omega))
    have hex : ∃ i : Fin s.len, i.val % 2 = 1 ∧ G.Adj x' (φ (.inr i)) := by
      by_contra hno
      have hnone : ∀ j : Fin s.len, ¬ G.Adj x' (φ (.inr j)) := fun j had ↦
        if hj1 : j.val % 2 = 1 then hno ⟨j, hj1, had⟩ else hopp j hj1 had
      exact cycle_E3 hF.2.2.2.2.2.2.1 hT 0 (s.len - 1)
        (fun h ↦ hx' ⟨tadpoleY s, h⟩) (fun h ↦ hu ⟨tadpoleY s, h⟩)
        (fun h ↦ Set.disjoint_left.mp hXY.disjoint hx'X (h ▸ huY))
        (by omega) (by omega) (by omega) (by omega)
        (fun j _ _ ↦ hT.1.ne (tadpoleY_ne_inr s j))
        (fun j _ _ heq ↦ hx' ⟨.inr j, heq.symm⟩) (fun j _ _ heq ↦ hu ⟨.inr j, heq.symm⟩)
        hadj_y.symm hux' (mt SignedSimpleGraph.Adj.symm (hu_only _ (tadpoleY_ne_end s)))
        (by simpa [tadpoleEnd_def] using hu0.symm)
        (by simpa [tadpoleNeck_def] using (hT.2.1 _ _).mp (tadpole_adj_neck_y s))
        (fun j _ _ hjb ↦ tadpole_not_adj_y_inr hT hjb) (fun j _ _ ↦ hnone j)
        (fun j _ _ hja ↦ hu_nadj j (by omega))
    obtain ⟨⟨rmin, hrmin_odd, hrmin_adj, hno_before⟩,
      ⟨rmax, hrmax_odd, hrmax_adj, hno_after⟩⟩ := tadpole_extremal_adj hopp hex
    have hadj1 := tadpole_min_to_one hF.2.2.2.2.2.2.1 hXY hT (by omega) hx' hu hx'X huY hu0 hux'
      hu_nadj hrmin_odd hrmin_adj hno_before
    have hadj_pred := tadpole_max_to_predNeck hF.2.2.2.2.2.2.1 hT (by omega) hx' hadj_y
      (by omega) hrmax_adj hno_after
    have hyz := tadpole_head_yz_pos_of_predNeck hF hXY.symm hT (by omega) hx' hx'X
      hpredY hyY hzY hneckX hwX hadj_pred hadj_y
    have hall_odd : ∀ i : Fin s.len, i.val % 2 = 1 → G.Adj x' (φ (.inr i)) := fun i hi ↦
      tadpole_all_parity_adj_of_endpoints hF.2.2.2.2.2.2.1 hT hx' (by omega) (by omega)
        (by omega) hadj1 hadj_pred hopp i (by omega) (by have := i.isLt; omega) hi
    intro v hvY
    rcases v with a | ⟨i, hi⟩
    · fin_cases a
      · exact absurd hvY (Set.disjoint_left.mp hXY.disjoint hwX)
      · exact ⟨hadj_y, fun _ _ ↦ hyz.2.1⟩
      · exact ⟨hyz.1, fun _ _ ↦ hyz.2.2⟩
    · have hv1 := (hpart (.inr ⟨i, hi⟩)).2.mp hvY
      have hi_odd : i % 2 = 1 := by rw [tadpolePart_inr] at hv1; exact congrArg Fin.val hv1
      have hadj_i := hall_odd ⟨i, hi⟩ hi_odd
      refine ⟨hadj_i, fun _ _ ↦ ?_⟩
      by_cases hi1 : i = 1
      · by_cases hk3_eq : s.len = 3
        · have hneck_ne_end : tadpoleNeck s ≠ tadpoleEnd s := by
            rw [tadpoleNeck_def, tadpoleEnd_def]
            exact fun h ↦ (Fin.ext_iff.not.mpr (by dsimp; omega) :
              (⟨s.len - 1, by omega⟩ : Fin s.len) ≠ ⟨0, s.len_pos⟩) (Sum.inr.inj h)
          have hidx0 : (⟨s.len - 3, by omega⟩ : Fin s.len) = ⟨0, s.len_pos⟩ :=
            Fin.ext (by dsimp; omega)
          have hpos := tadpole_predNeck_pos_of_prev hXY.symm hF.2.2.2.2.2.2.2.1 hT hk3 hx'
            (fun h ↦ hu ⟨_, h.symm⟩) (fun h ↦ hu ⟨_, h.symm⟩) huY hpredY hyY
            ((hpart _).1.mpr (by rw [tadpolePart_inr]; exact Fin.ext (by dsimp; omega))) hx'X hneckX
            (hu_only _ hneck_ne_end) (by rw [hidx0]; simpa [tadpoleEnd_def] using hu0.symm)
            hux'.symm hadj_y.symm hadj_pred.symm
          exact (Fin.ext (by dsimp; omega) :
            (⟨s.len - 2, by omega⟩ : Fin s.len) = ⟨i, hi⟩) ▸ hpos
        · have hk5 : 3 < s.len := by omega
          have hpos := tadpole_one_pos_of_u hXY hF.2.2.2.2.2.2.2.1 hT hx' hu hx'X huY hk5
            (by rw [← tadpoleEnd_def]; exact hend)
            ((hpart _).1.mpr (by rw [tadpolePart_inr]; exact Fin.ext (by dsimp)))
            ((hpart _).2.mpr (by rw [tadpolePart_inr]; exact Fin.ext (by dsimp)))
            ((hpart _).2.mpr (by rw [tadpolePart_inr]; exact Fin.ext (by dsimp)))
            hu0 hux' (hu_nadj ⟨2, by omega⟩ two_pos) hadj1 (hall_odd ⟨3, hk5⟩ (by dsimp))
          exact (Fin.ext hi1.symm : (⟨1, by omega⟩ : Fin s.len) = ⟨i, hi⟩) ▸ hpos
      · have hi3 : 3 ≤ i := by omega
        by_cases hi_top : i = s.len - 2
        · have hne_m4_m2 : (⟨s.len - 4, by omega⟩ : Fin s.len) ≠ ⟨s.len - 2, by omega⟩ :=
            Fin.ext_iff.not.mpr (by dsimp; omega)
          have hpos := tadpole_predNeck_pos_of_prev hXY.symm hF.2.2.2.2.2.2.2.1 hT hk3 hx'
            (hT.1.ne (fun h ↦ hne_m4_m2 (Sum.inr.inj h))) (hT.1.ne (inr_ne_tadpoleY s _))
            ((hpart _).2.mpr (by rw [tadpolePart_inr]; exact Fin.ext (by dsimp; omega)))
            hpredY hyY ((hpart _).1.mpr (by rw [tadpolePart_inr]; exact Fin.ext (by dsimp; omega)))
            hx'X hneckX
            (by rw [tadpoleNeck_def]
                exact tadpole_not_adj_tail hT (by dsimp; omega) (by dsimp; omega))
            ((hT.2.1 _ _).mp (tadpole_adj_tail s (Or.inl (by dsimp; omega))))
            (hall_odd ⟨s.len - 4, by omega⟩ (by dsimp; omega)).symm hadj_y.symm hadj_pred.symm
          exact (Fin.ext hi_top.symm : (⟨s.len - 2, by omega⟩ : Fin s.len) = ⟨i, hi⟩) ▸ hpos
        · have hi_top2 : i + 2 < s.len := by omega
          exact tadpole_inner_pos_of_adj hXY.symm hF.2.2.2.2.2.2.2.1 hT hx' hx'X
            (show 2 ≤ (⟨i, hi⟩ : Fin s.len).val by dsimp; omega) hi_top2
            ((hpart _).2.mpr (by rw [tadpolePart_inr]; exact Fin.ext (by dsimp; omega))) hvY
            ((hpart _).2.mpr (by rw [tadpolePart_inr]; exact Fin.ext (by dsimp; omega)))
            ((hpart _).1.mpr (by rw [tadpolePart_inr]; exact Fin.ext (by dsimp; omega)))
            ((hpart _).1.mpr (by rw [tadpolePart_inr]; exact Fin.ext (by dsimp; omega)))
            (hall_odd ⟨i - 2, by omega⟩ (by dsimp; omega)) hadj_i
            (hall_odd ⟨i + 2, hi_top2⟩ (by dsimp; omega))

private lemma tadpole_ext_common_even {V : Type*} {G : SignedSimpleGraph V} (hF : IsCalFFree G)
    {X Y : Set V} (hXY : G.IsSignedBigraphWith X Y) {s : TadpoleShape}
    {φ : TadpoleVert s → V} (hT : G.MatchesTemplate (tadpoleTemplate s) φ)
    (hend : φ (tadpoleEnd s) ∈ X) {x' u : V} (hx' : x' ∉ Set.range φ)
    (hu0 : G.Adj (φ (tadpoleEnd s)) u) (hux' : G.Adj x' u)
    (hu_only : ∀ v : TadpoleVert s, v ≠ tadpoleEnd s → ¬ G.Adj u (φ v))
    (hhead : ∃ h ∈ ({tadpoleW s, tadpoleY s, tadpoleZ s} : Set (TadpoleVert s)), G.Adj x' (φ h))
    (hkeven : s.len % 2 = 0) :
    ∀ v : TadpoleVert s, φ v ∈ Y →
      G.Adj x' (φ v) ∧ (v ≠ tadpoleEnd s → v ≠ tadpoleW s → G.PosAdj x' (φ v)) := by
  have hk2 : 2 ≤ s.len := by have := s.len_pos; omega
  have hu : u ∉ Set.range φ := not_mem_range_of_adj_end_only hT hu0 hu_only
  have huY : u ∈ Y := hXY.mem_of_mem_adj hend hu0
  have hx'X : x' ∈ X := hXY.mem_of_mem_adj' huY hux'
  have hpart := mem_X_iff_tadpolePart hXY hT hend
  have hp1 : (s.len - 1) % 2 = 1 := by omega
  have hwY : φ (tadpoleW s) ∈ Y := (hpart _).2.mpr (by rw [tadpolePart_w]; exact Fin.ext hp1)
  have hyX : φ (tadpoleY s) ∈ X :=
    (hpart _).1.mpr (by rw [tadpolePart_y]; exact Fin.ext (by simp [hp1]))
  have hzX : φ (tadpoleZ s) ∈ X :=
    (hpart _).1.mpr (by rw [tadpolePart_z]; exact Fin.ext (by simp [hp1]))
  have hneckY : φ (tadpoleNeck s) ∈ Y :=
    (hpart _).2.mpr (by rw [tadpolePart_neck]; exact Fin.ext hp1)
  have hadj_w : G.Adj x' (φ (tadpoleW s)) := by
    rcases hhead with ⟨h, hh, hxh⟩
    rcases hh with rfl | rfl | rfl
    · exact hxh
    · exact absurd hxh (fun had ↦ Set.disjoint_left.mp hXY.disjoint hx'X
        (hXY.mem_of_mem_adj hyX had.symm))
    · exact absurd hxh (fun had ↦ Set.disjoint_left.mp hXY.disjoint hx'X
        (hXY.mem_of_mem_adj hzX had.symm))
  have hopp : ∀ i : Fin s.len, i.val % 2 ≠ 1 → ¬ G.Adj x' (φ (.inr i)) := fun i hi had ↦
    Set.disjoint_left.mp hXY.disjoint hx'X (hXY.mem_of_mem_adj
      ((hpart _).1.mpr (by rw [tadpolePart_inr]; exact Fin.ext (by dsimp; omega))) had.symm)
  have hu_nadj : ∀ j : Fin s.len, 0 < j.val → ¬ G.Adj u (φ (.inr j)) := fun j hj ↦
    hu_only (.inr j) (by rw [tadpoleEnd_def]; simp [Fin.ext_iff]; omega)
  by_cases hk2_eq : s.len = 2
  · have hpred_eq_end : (Sum.inr ⟨s.len - 2, by omega⟩ : TadpoleVert s) = tadpoleEnd s := by
      rw [tadpoleEnd_def]; exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
    have hadj_neck : G.Adj x' (φ (tadpoleNeck s)) := by
      by_contra hnn
      cases hty : s.isType2
      · exact cycle_E4 hF.2.2.2.2.2.2.1 hT 0 1
          (hT.1.ne (tadpoleY_ne_w s)) (fun h ↦ hx' ⟨tadpoleY s, h⟩)
          (fun h ↦ hu ⟨tadpoleY s, h⟩) (fun h ↦ hx' ⟨tadpoleW s, h⟩)
          (fun h ↦ hu ⟨tadpoleW s, h⟩)
          (fun (h : x' = u) ↦ Set.disjoint_left.mp hXY.disjoint hx'X (h ▸ huY))
          (by omega) (by omega) (by omega) (by omega)
          (fun j _ _ ↦ hT.1.ne (tadpoleY_ne_inr s j))
          (fun j _ _ ↦ hT.1.ne (tadpoleW_ne_inr s j))
          (fun j _ _ heq ↦ hx' ⟨.inr j, heq.symm⟩) (fun j _ _ heq ↦ hu ⟨.inr j, heq.symm⟩)
          ((hT.2.1 _ _).mp (tadpole_adj_w_y s)).symm hadj_w.symm hux'
          (fun had ↦ Set.disjoint_left.mp hXY.disjoint hyX (hXY.mem_of_mem_adj hx'X had.symm))
          (mt SignedSimpleGraph.Adj.symm (hu_only _ (tadpoleY_ne_end s)))
          (mt SignedSimpleGraph.Adj.symm (hu_only _ (tadpoleW_ne_end s)))
          (by simpa [tadpoleEnd_def] using hu0.symm)
          (by simpa [tadpoleNeck_def, show s.len - 1 = 1 by omega] using
            (hT.2.1 _ _).mp (tadpole_adj_neck_y s))
          (fun j _ _ hjb ↦ tadpole_not_adj_y_inr hT (by omega))
          (fun j _ _ ↦ tadpole_not_adj_w_inr hT (Or.inl hty))
          (fun j _ _ ↦ by
            by_cases hj0 : j.val = 0
            · exact hopp j (by omega)
            · have hj1 : j = ⟨s.len - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              simpa [tadpoleNeck_def, hj1] using hnn)
          (fun j _ _ hja ↦ hu_nadj j (by omega))
      · refine hF.2.2.2.2.2.2.2.1 (containsTemplate_D_of hXY hx'X hend hyX huY hwY hneckY
          (fun h ↦ hx' ⟨_, h.symm⟩) (fun h ↦ hx' ⟨_, h.symm⟩) (hT.1.ne (tadpoleEnd_ne_y s))
          (fun h ↦ hu ⟨_, h.symm⟩) (fun h ↦ hu ⟨_, h.symm⟩) (hT.1.ne (tadpoleW_ne_neck s))
          hnn (mt SignedSimpleGraph.Adj.symm (hu_only _ (tadpoleY_ne_end s)))
          (hpred_eq_end ▸ (tadpole_neg_w_predNeck hT hty).symm) hux' hadj_w hu0
          (by rw [← hpred_eq_end, tadpoleNeck_def]
              exact (hT.2.1 _ _).mp (tadpole_adj_tail s (Or.inl (by dsimp; omega))))
          ((hT.2.1 _ _).mp (tadpole_adj_w_y s)).symm ((hT.2.1 _ _).mp (tadpole_adj_neck_y s)).symm)
    have hpos_neck := tadpole_neck_pos_of_prev hXY.symm hF.2.2.2.2.1 hF.2.2.2.2.2.2.2.1 hT hk2 hx'
      (fun h ↦ hu ⟨_, h.symm⟩) (fun h ↦ hu ⟨_, h.symm⟩) huY hneckY hwY
      (by rw [hpred_eq_end]; exact hend) hx'X hyX (hu_only _ (tadpoleY_ne_end s))
      (by rw [hpred_eq_end]; exact hu0.symm) hux'.symm hadj_w.symm hadj_neck.symm
    intro v hvY
    rcases v with a | ⟨i, hi⟩
    · fin_cases a
      · exact ⟨hadj_w, fun _ hnw ↦ absurd rfl hnw⟩
      · exact absurd hvY (Set.disjoint_left.mp hXY.disjoint hyX)
      · exact absurd hvY (Set.disjoint_left.mp hXY.disjoint hzX)
    · have hv1 := (hpart (.inr ⟨i, hi⟩)).2.mp hvY
      have hi_odd : i % 2 = 1 := by rw [tadpolePart_inr] at hv1; exact congrArg Fin.val hv1
      have hi1 : (Sum.inr ⟨i, hi⟩ : TadpoleVert s) = tadpoleNeck s := by
        rw [tadpoleNeck_def]; exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
      exact ⟨hi1 ▸ hadj_neck, fun _ _ ↦ hi1 ▸ hpos_neck⟩
  · have hk4 : 4 ≤ s.len := by omega
    have hex : ∃ i : Fin s.len, i.val % 2 = 1 ∧ G.Adj x' (φ (.inr i)) := by
      by_contra hno
      have hnone : ∀ j : Fin s.len, ¬ G.Adj x' (φ (.inr j)) := fun j had ↦
        if hj1 : j.val % 2 = 1 then hno ⟨j, hj1, had⟩ else hopp j hj1 had
      cases hty : s.isType2
      · exact cycle_E4 hF.2.2.2.2.2.2.1 hT 0 (s.len - 1)
          (hT.1.ne (tadpoleY_ne_w s)) (fun h ↦ hx' ⟨tadpoleY s, h⟩)
          (fun h ↦ hu ⟨tadpoleY s, h⟩) (fun h ↦ hx' ⟨tadpoleW s, h⟩)
          (fun h ↦ hu ⟨tadpoleW s, h⟩)
          (fun (h : x' = u) ↦ Set.disjoint_left.mp hXY.disjoint hx'X (h ▸ huY))
          (by omega) (by omega) (by omega) (by omega)
          (fun j _ _ ↦ hT.1.ne (tadpoleY_ne_inr s j))
          (fun j _ _ ↦ hT.1.ne (tadpoleW_ne_inr s j))
          (fun j _ _ heq ↦ hx' ⟨.inr j, heq.symm⟩) (fun j _ _ heq ↦ hu ⟨.inr j, heq.symm⟩)
          ((hT.2.1 _ _).mp (tadpole_adj_w_y s)).symm hadj_w.symm hux'
          (fun had ↦ Set.disjoint_left.mp hXY.disjoint hyX (hXY.mem_of_mem_adj hx'X had.symm))
          (mt SignedSimpleGraph.Adj.symm (hu_only _ (tadpoleY_ne_end s)))
          (mt SignedSimpleGraph.Adj.symm (hu_only _ (tadpoleW_ne_end s)))
          (by simpa [tadpoleEnd_def] using hu0.symm)
          (by simpa [tadpoleNeck_def] using (hT.2.1 _ _).mp (tadpole_adj_neck_y s))
          (fun j _ _ hjb ↦ tadpole_not_adj_y_inr hT hjb)
          (fun j _ _ ↦ tadpole_not_adj_w_inr hT (Or.inl hty))
          (fun j _ _ ↦ hnone j) (fun j _ _ hja ↦ hu_nadj j (by omega))
      · exact cycle_E3 hF.2.2.2.2.2.2.1 hT 0 (s.len - 2)
          (fun h ↦ hx' ⟨tadpoleW s, h⟩) (fun h ↦ hu ⟨tadpoleW s, h⟩)
          (fun (h : x' = u) ↦ Set.disjoint_left.mp hXY.disjoint hx'X (h ▸ huY))
          (by omega) (by omega) (by omega) (by omega)
          (fun j _ _ ↦ hT.1.ne (tadpoleW_ne_inr s j))
          (fun j _ _ heq ↦ hx' ⟨.inr j, heq.symm⟩) (fun j _ _ heq ↦ hu ⟨.inr j, heq.symm⟩)
          hadj_w.symm hux' (mt SignedSimpleGraph.Adj.symm (hu_only _ (tadpoleW_ne_end s)))
          (by simpa [tadpoleEnd_def] using hu0.symm) (tadpole_neg_w_predNeck hT hty).adj.symm
          (fun j _ hj2 hjb ↦ tadpole_not_adj_w_inr hT (Or.inr (by omega)))
          (fun j _ _ ↦ hnone j) (fun j _ _ hja ↦ hu_nadj j (by omega))
    obtain ⟨⟨rmin, hrmin_odd, hrmin_adj, hno_before⟩,
      ⟨rmax, hrmax_odd, hrmax_adj, hno_after⟩⟩ := tadpole_extremal_adj hopp hex
    have hadj1 := tadpole_min_to_one hF.2.2.2.2.2.2.1 hXY hT hk2 hx' hu hx'X huY hu0 hux'
      hu_nadj hrmin_odd hrmin_adj hno_before
    have hpart_m : ∀ v : TadpoleVert s,
        (φ v ∈ Y ↔ tadpolePart s v = ⟨(s.len - 1) % 2, Nat.mod_lt _ (by decide)⟩) ∧
        (φ v ∈ X ↔ tadpolePart s v = 1 - ⟨(s.len - 1) % 2, Nat.mod_lt _ (by decide)⟩) := fun v ↦ by
      have h1 : (⟨(s.len - 1) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 1 := Fin.ext hp1
      rw [h1]; simpa using (hpart v).symm
    have hadj_top := tadpole_max_to_neck hF hXY.symm hT hpart_m (by omega) hx' hx'X hwY hyX hadj_w
      (by omega) hrmax_adj hno_after
    have hall_odd : ∀ i : Fin s.len, i.val % 2 = 1 → G.Adj x' (φ (.inr i)) := fun i hi ↦
      tadpole_all_parity_adj_of_endpoints hF.2.2.2.2.2.2.1 hT hx' (by omega) (by omega)
        (by omega) hadj1 hadj_top hopp i (by omega) (by omega) hi
    intro v hvY
    rcases v with a | ⟨i, hi⟩
    · fin_cases a
      · exact ⟨hadj_w, fun _ hnw ↦ absurd rfl hnw⟩
      · exact absurd hvY (Set.disjoint_left.mp hXY.disjoint hyX)
      · exact absurd hvY (Set.disjoint_left.mp hXY.disjoint hzX)
    · have hv1 := (hpart (.inr ⟨i, hi⟩)).2.mp hvY
      have hi_odd : i % 2 = 1 := by rw [tadpolePart_inr] at hv1; exact congrArg Fin.val hv1
      have hadj_i := hall_odd ⟨i, hi⟩ hi_odd
      refine ⟨hadj_i, fun _ _ ↦ ?_⟩
      by_cases hi1 : i = 1
      · have hpos := tadpole_one_pos_of_u hXY hF.2.2.2.2.2.2.2.1 hT hx' hu hx'X huY (by omega)
          (by rw [← tadpoleEnd_def]; exact hend)
          ((hpart _).1.mpr (by rw [tadpolePart_inr]; exact Fin.ext (by dsimp)))
          ((hpart _).2.mpr (by rw [tadpolePart_inr]; exact Fin.ext (by dsimp)))
          ((hpart _).2.mpr (by rw [tadpolePart_inr]; exact Fin.ext (by dsimp)))
          hu0 hux' (hu_nadj ⟨2, by omega⟩ two_pos) hadj1 (hall_odd ⟨3, by omega⟩ (by dsimp))
        exact (Fin.ext hi1.symm : (⟨1, by omega⟩ : Fin s.len) = ⟨i, hi⟩) ▸ hpos
      · by_cases hi_top : i = s.len - 1
        · have hne_02 : (⟨s.len - 3, by omega⟩ : Fin s.len) ≠ ⟨s.len - 1, by omega⟩ :=
            Fin.ext_iff.not.mpr (by dsimp; omega)
          have hpos := tadpole_neck_pos_of_prev hXY.symm hF.2.2.2.2.1 hF.2.2.2.2.2.2.2.1 hT
            (by omega) hx'
            (by rw [tadpoleNeck_def]; exact hT.1.ne (fun h ↦ hne_02 (Sum.inr.inj h)))
            (hT.1.ne (inr_ne_tadpoleW s _))
            ((hpart _).2.mpr (by rw [tadpolePart_inr]; exact Fin.ext (by dsimp; omega)))
            hneckY hwY
            ((hpart _).1.mpr (by rw [tadpolePart_inr]; exact Fin.ext (by dsimp; omega)))
            hx'X hyX (mt SignedSimpleGraph.Adj.symm (tadpole_not_adj_y_inr hT (by dsimp; omega)))
            ((hT.2.1 _ _).mp (tadpole_adj_tail s (Or.inl (by dsimp; omega))))
            (hall_odd ⟨s.len - 3, by omega⟩ (by dsimp; omega)).symm
            hadj_w.symm (by rw [tadpoleNeck_def]; exact hadj_top.symm)
          rw [tadpoleNeck_def] at hpos
          exact (Fin.ext hi_top.symm : (⟨s.len - 1, by omega⟩ : Fin s.len) = ⟨i, hi⟩) ▸ hpos
        · have hi_top2 : i + 2 < s.len := by omega
          exact tadpole_inner_pos_of_adj hXY.symm hF.2.2.2.2.2.2.2.1 hT hx' hx'X
            (show 2 ≤ (⟨i, hi⟩ : Fin s.len).val by dsimp; omega) hi_top2
            ((hpart _).2.mpr (by rw [tadpolePart_inr]; exact Fin.ext (by dsimp; omega))) hvY
            ((hpart _).2.mpr (by rw [tadpolePart_inr]; exact Fin.ext (by dsimp; omega)))
            ((hpart _).1.mpr (by rw [tadpolePart_inr]; exact Fin.ext (by dsimp; omega)))
            ((hpart _).1.mpr (by rw [tadpolePart_inr]; exact Fin.ext (by dsimp; omega)))
            (hall_odd ⟨i - 2, by omega⟩ (by dsimp; omega)) hadj_i
            (hall_odd ⟨i + 2, hi_top2⟩ (by dsimp; omega))

private lemma tadpole_extension_of_end_mem {V : Type*} {G : SignedSimpleGraph V} (hF : IsCalFFree G)
    {X Y : Set V} (hXY : G.IsSignedBigraphWith X Y) {s : TadpoleShape}
    {φ : TadpoleVert s → V} (hT : G.MatchesTemplate (tadpoleTemplate s) φ)
    (hend : φ (tadpoleEnd s) ∈ X) {x' : V} (hx' : x' ∉ Set.range φ)
    (hconn : G.Adj (φ (tadpoleEnd s)) x' ∨
      ∃ u : V, G.Adj (φ (tadpoleEnd s)) u ∧ G.Adj x' u ∧
        ∀ v : TadpoleVert s, v ≠ tadpoleEnd s → ¬ G.Adj u (φ v))
    (hhead : ∃ h ∈ ({tadpoleW s, tadpoleY s, tadpoleZ s} : Set (TadpoleVert s)), G.Adj x' (φ h))
    (v : TadpoleVert s) (hopp : (x' ∈ X ∧ φ v ∈ Y) ∨ (x' ∈ Y ∧ φ v ∈ X)) :
    G.Adj x' (φ v) ∧ (v ≠ tadpoleEnd s → v ≠ tadpoleW s → G.PosAdj x' (φ v)) := by
  have hpart := mem_X_iff_tadpolePart hXY hT hend
  rcases hconn with hxx' | ⟨u, hu0, hux', hu_only⟩
  · have hx'Y : x' ∈ Y := hXY.mem_of_mem_adj hend hxx'
    have hvX : φ v ∈ X := by
      rcases hopp with ⟨hx'X, _⟩ | ⟨_, hvX⟩
      · exact absurd hx'Y (Set.disjoint_left.mp hXY.disjoint hx'X)
      · exact hvX
    rcases Nat.mod_two_eq_zero_or_one s.len with hkeven | hkodd
    · have hwY : φ (tadpoleW s) ∈ Y := (hpart _).2.mpr
        (by rw [tadpolePart_w]; exact Fin.ext (by have := s.len_pos; dsimp; omega))
      have hyz : G.Adj x' (φ (tadpoleY s)) ∨ G.Adj x' (φ (tadpoleZ s)) := by
        rcases hhead with ⟨h, hh, hxh⟩
        rcases hh with rfl | rfl | rfl
        · exact absurd hxh (fun had ↦ Set.disjoint_right.mp hXY.disjoint hx'Y
            (hXY.mem_of_mem_adj' hwY had))
        · exact Or.inl hxh
        · exact Or.inr hxh
      rcases hyz with hy | hz
      · exact tadpole_ext_adj_even_of_y hF hXY hT hend hx' hxx' hy hkeven v hvX
      · have hres := tadpole_ext_adj_even_of_y hF hXY (swapYZ_matchesTemplate hT) hend
          (fun ⟨w, hw⟩ ↦ hx' ⟨swapYZ s w, hw⟩) hxx' hz hkeven (swapYZ s v)
          (by simpa [Function.comp_apply, (swapYZ s).apply_symm_apply,
            show swapYZ s (swapYZ s v) = v from (swapYZ s).left_inv v] using hvX)
        have hsw : (φ ∘ swapYZ s) (swapYZ s v) = φ v := congrArg φ ((swapYZ s).left_inv v)
        refine ⟨hsw ▸ hres.1, fun hne hnw ↦ hsw ▸ hres.2 ?_ ?_⟩
        · intro heq; exact hne ((swapYZ s).left_inv v ▸ (congrArg (swapYZ s) heq : _))
        · intro heq; exact hnw ((swapYZ s).left_inv v ▸ (congrArg (swapYZ s) heq : _))
    · exact tadpole_ext_adj_odd hF hXY hT hend hx' hxx' hhead hkodd v hvX
  · have huY : u ∈ Y := hXY.mem_of_mem_adj hend hu0
    have hx'X : x' ∈ X := hXY.mem_of_mem_adj' huY hux'
    have hvY : φ v ∈ Y := by
      rcases hopp with ⟨_, hvY⟩ | ⟨hx'Y, _⟩
      · exact hvY
      · exact absurd hx'Y (Set.disjoint_left.mp hXY.disjoint hx'X)
    rcases Nat.mod_two_eq_zero_or_one s.len with hkeven | hkodd
    · exact tadpole_ext_common_even hF hXY hT hend hx' hu0 hux' hu_only hhead hkeven v hvY
    · have hwX : φ (tadpoleW s) ∈ X := (hpart _).1.mpr
        (by rw [tadpolePart_w]; exact Fin.ext (by have := s.len_pos; dsimp; omega))
      have hyz : G.Adj x' (φ (tadpoleY s)) ∨ G.Adj x' (φ (tadpoleZ s)) := by
        rcases hhead with ⟨h, hh, hxh⟩
        rcases hh with rfl | rfl | rfl
        · exact absurd hxh (fun had ↦ Set.disjoint_left.mp hXY.disjoint hx'X
            (hXY.mem_of_mem_adj hwX had.symm))
        · exact Or.inl hxh
        · exact Or.inr hxh
      rcases hyz with hy | hz
      · exact tadpole_ext_common_odd_of_y hF hXY hT hend hx' hu0 hux' hu_only hy hkodd v hvY
      · have hres := tadpole_ext_common_odd_of_y hF hXY (swapYZ_matchesTemplate hT) hend
          (fun ⟨w, hw⟩ ↦ hx' ⟨swapYZ s w, hw⟩) hu0 hux'
          (fun w hw ↦ hu_only (swapYZ s w) fun h ↦ hw ((swapYZ s).injective h))
          hz hkodd (swapYZ s v)
          (by simpa [Function.comp_apply,
            show swapYZ s (swapYZ s v) = v from (swapYZ s).left_inv v] using hvY)
        have hsw : (φ ∘ swapYZ s) (swapYZ s v) = φ v := congrArg φ ((swapYZ s).left_inv v)
        refine ⟨hsw ▸ hres.1, fun hne hnw ↦ hsw ▸ hres.2 ?_ ?_⟩
        · intro heq; exact hne ((swapYZ s).left_inv v ▸ (congrArg (swapYZ s) heq : _))
        · intro heq; exact hnw ((swapYZ s).left_inv v ▸ (congrArg (swapYZ s) heq : _))

end SignAndCases

/-- In an `ℱ`-free signed bigraph `G` with bipartition `(X, Y)` covering `Set.univ`, if `φ` embeds
an induced tadpole `T` with end `x`, and `x' ∉ Set.range φ` is either adjacent to `x` or shares
with `x` a common neighbor `u` adjacent to no other vertex of `T`, and `x'` is adjacent to at least
one head (`w`, `y`, or `z`) of `T`, then `x'` is adjacent to every vertex of `T` in the opposite
partite set, and every such edge other than `x' x` and `x' w` is positive. -/
theorem tadpole_extension_of_adj_head {V : Type*} {G : SignedSimpleGraph V} (hF : IsCalFFree G)
    {X Y : Set V} (hXY : G.IsSignedBigraphWith X Y) (huniv : X ∪ Y = Set.univ)
    {s : TadpoleShape} {φ : TadpoleVert s → V} (hT : G.MatchesTemplate (tadpoleTemplate s) φ)
    {x' : V} (hx' : x' ∉ Set.range φ)
    (hconn : G.Adj (φ (tadpoleEnd s)) x' ∨
      ∃ u : V, G.Adj (φ (tadpoleEnd s)) u ∧ G.Adj x' u ∧
        ∀ v : TadpoleVert s, v ≠ tadpoleEnd s → ¬ G.Adj u (φ v))
    (hhead : ∃ h ∈ ({tadpoleW s, tadpoleY s, tadpoleZ s} : Set (TadpoleVert s)), G.Adj x' (φ h))
    {v : TadpoleVert s} (hopp : (x' ∈ X ∧ φ v ∈ Y) ∨ (x' ∈ Y ∧ φ v ∈ X)) :
    G.Adj x' (φ v) ∧ (v ≠ tadpoleEnd s → v ≠ tadpoleW s → G.PosAdj x' (φ v)) := by
  rcases Set.eq_univ_iff_forall.mp huniv (φ (tadpoleEnd s)) with hendX | hendY
  · exact tadpole_extension_of_end_mem hF hXY hT hendX hx' hconn hhead v hopp
  · exact tadpole_extension_of_end_mem hF hXY.symm hT hendY hx' hconn hhead v hopp.symm

/-- Specialization of `tadpole_extension_of_adj_head` to non-end tail vertices `.inr i` (`0 < i`)
in the opposite partite set from `x'`, yielding positive adjacency `G.PosAdj x' (φ (.inr i))`. -/
theorem tadpole_extension_pos_inr {V : Type*} {G : SignedSimpleGraph V} (hF : IsCalFFree G)
    {X Y : Set V} (hXY : G.IsSignedBigraphWith X Y) (huniv : X ∪ Y = Set.univ)
    {s : TadpoleShape} {φ : TadpoleVert s → V} (hT : G.MatchesTemplate (tadpoleTemplate s) φ)
    {x' : V} (hx' : x' ∉ Set.range φ)
    (hconn : G.Adj (φ (tadpoleEnd s)) x' ∨
      ∃ u : V, G.Adj (φ (tadpoleEnd s)) u ∧ G.Adj x' u ∧
        ∀ v : TadpoleVert s, v ≠ tadpoleEnd s → ¬ G.Adj u (φ v))
    (hhead : ∃ h ∈ ({tadpoleW s, tadpoleY s, tadpoleZ s} : Set (TadpoleVert s)), G.Adj x' (φ h))
    {i : Fin s.len} (hi : 0 < i.val)
    (hopp : (x' ∈ X ∧ φ (.inr i) ∈ Y) ∨ (x' ∈ Y ∧ φ (.inr i) ∈ X)) :
    G.PosAdj x' (φ (.inr i)) :=
  (tadpole_extension_of_adj_head hF hXY huniv hT hx' hconn hhead hopp).2
    (by rw [tadpoleEnd_def]; simp [Fin.ext_iff]; omega) (inr_ne_tadpoleW s i)

/-- Specialization of `tadpole_extension_of_adj_head` to the head vertices `w`, `y`, `z`:
whichever of `w` or `{y, z}` lies in the opposite partite set from `x'` is adjacent to `x'`, with
both `x' y` and `x' z` positive in the `{y, z}` case. -/
theorem tadpole_extension_head {V : Type*} {G : SignedSimpleGraph V} (hF : IsCalFFree G)
    {X Y : Set V} (hXY : G.IsSignedBigraphWith X Y) (huniv : X ∪ Y = Set.univ)
    {s : TadpoleShape} {φ : TadpoleVert s → V} (hT : G.MatchesTemplate (tadpoleTemplate s) φ)
    {x' : V} (hx' : x' ∉ Set.range φ)
    (hconn : G.Adj (φ (tadpoleEnd s)) x' ∨
      ∃ u : V, G.Adj (φ (tadpoleEnd s)) u ∧ G.Adj x' u ∧
        ∀ v : TadpoleVert s, v ≠ tadpoleEnd s → ¬ G.Adj u (φ v))
    (hhead : ∃ h ∈ ({tadpoleW s, tadpoleY s, tadpoleZ s} : Set (TadpoleVert s)), G.Adj x' (φ h)) :
    (((x' ∈ X ∧ φ (tadpoleW s) ∈ Y) ∨ (x' ∈ Y ∧ φ (tadpoleW s) ∈ X)) →
      G.Adj x' (φ (tadpoleW s))) ∧
    (((x' ∈ X ∧ φ (tadpoleY s) ∈ Y) ∨ (x' ∈ Y ∧ φ (tadpoleY s) ∈ X)) →
      G.PosAdj x' (φ (tadpoleY s))) ∧
    (((x' ∈ X ∧ φ (tadpoleZ s) ∈ Y) ∨ (x' ∈ Y ∧ φ (tadpoleZ s) ∈ X)) →
      G.PosAdj x' (φ (tadpoleZ s))) :=
  ⟨fun hw ↦ (tadpole_extension_of_adj_head hF hXY huniv hT hx' hconn hhead hw).1,
   fun hy ↦ (tadpole_extension_of_adj_head hF hXY huniv hT hx' hconn hhead hy).2
     (tadpoleY_ne_end s) (tadpoleY_ne_w s),
   fun hz ↦ (tadpole_extension_of_adj_head hF hXY huniv hT hx' hconn hhead hz).2
     (tadpoleZ_ne_end s) (tadpoleZ_ne_w s)⟩

end Papers.arxiv_2512_14886
