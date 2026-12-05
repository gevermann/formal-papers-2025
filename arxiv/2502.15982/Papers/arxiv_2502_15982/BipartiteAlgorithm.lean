module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Ben-Ameur, Harmender Gahlawat,
   Alessandro Maddaloni, "Hunting a rabbit: complexity, approximability and some
   characterizations", arXiv:2502.15982, https://arxiv.org/abs/2502.15982, DOI:
   https://doi.org/10.1016/j.tcs.2026.115946. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.StringGraph
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import Papers.arxiv_2502_15982.PolyHelpers
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Bipartite Recognition and 2-Coloring (`arXiv:2502.15982`)

Implements a deterministic polynomial-time BFS/2-coloring algorithm on `SimpleGraph.FinGraph`:
- `inP_isBipartite`: deciding `G.2.IsBipartite` belongs to `InP SimpleGraph.encodeFinGraph`;
- `exists_polyTime_bipartition`: polynomial-time computation of a valid bipartition `(S, T)` with
  `G.2.IsBipartiteWith S T` and `S ∪ T = Set.univ` whenever `G.2.IsBipartite`.
-/

public section

namespace Papers.arxiv_2502_15982

open Computability

section BipartiteRecognition

private noncomputable def bipExp0 (G : SimpleGraph.FinGraph) (st : List Bool) (u : ℕ) : Bool :=
  st.getD u false || (List.range G.1).any fun v ↦
    (SimpleGraph.encodeFinGraph G).getD (v * G.1 + u) false && st.getD (G.1 + v) false

private noncomputable def bipExp1 (G : SimpleGraph.FinGraph) (st : List Bool) (u : ℕ) : Bool :=
  st.getD (G.1 + u) false || (List.range G.1).any fun v ↦
    (SimpleGraph.encodeFinGraph G).getD (v * G.1 + u) false && st.getD v false

private noncomputable def bipChanged (G : SimpleGraph.FinGraph) (st : List Bool) : Bool :=
  (List.range G.1).any fun u ↦
    (bipExp0 G st u != st.getD u false) || (bipExp1 G st u != st.getD (G.1 + u) false)

private def bipSeed0 (n : ℕ) (st : List Bool) (u : ℕ) : Bool :=
  st.getD u false || (!(st.getD u false || st.getD (n + u) false) &&
    (List.range u).all fun w ↦ st.getD w false || st.getD (n + w) false)

private noncomputable def bipStep (G : SimpleGraph.FinGraph) (st : List Bool) : List Bool :=
  let ch := bipChanged G st
  (List.range (2 * G.1)).map fun i ↦
    if i < G.1 then if ch then bipExp0 G st i else bipSeed0 G.1 st i
    else if ch then bipExp1 G st (i - G.1) else st.getD i false

private noncomputable def bipState (G : SimpleGraph.FinGraph) (k : ℕ) : List Bool :=
  iterUnary (fun p ↦ bipStep p.1.1 p.2) (fun G ↦ List.replicate (2 * G.1) false) G k

private noncomputable def bipCheck (G : SimpleGraph.FinGraph) (st : List Bool) : Bool :=
  ((List.range G.1).all fun u ↦ st.getD u false || st.getD (G.1 + u) false) &&
  ((List.range G.1).all fun u ↦ !(st.getD u false && st.getD (G.1 + u) false)) &&
  ((List.range G.1).all fun u ↦ (List.range G.1).all fun v ↦
    !((SimpleGraph.encodeFinGraph G).getD (u * G.1 + v) false) ||
    ((st.getD u false && st.getD (G.1 + v) false) ||
     (st.getD (G.1 + u) false && st.getD v false)))

private noncomputable def decideBipartite (G : SimpleGraph.FinGraph) : Bool :=
  bipCheck G (bipState G (2 * G.1 + 1))

private lemma bipState_length (G : SimpleGraph.FinGraph) (k : ℕ) :
    (bipState G k).length = 2 * G.1 := by
  induction k with
  | zero => simp [bipState]
  | succ k _ => simp [bipState, bipStep]

private lemma bipState_succ (G : SimpleGraph.FinGraph) (k : ℕ) :
    bipState G (k + 1) = bipStep G (bipState G k) :=
  iterUnary_succ _ _ G k

private lemma bipStep_monotone (G : SimpleGraph.FinGraph) (st : List Bool) {i : ℕ}
    (hi : i < 2 * G.1) (h : st.getD i false = true) :
    (bipStep G st).getD i false = true := by
  dsimp only [bipStep]; rw [getD_map_range (2 * G.1) _ false hi]
  by_cases hiG : i < G.1
  · simp only [hiG, ↓reduceIte]
    cases bipChanged G st
    · simp only [↓reduceIte, Bool.false_eq_true, bipSeed0, h, Bool.true_or]
    · simp only [↓reduceIte, bipExp0, h, Bool.true_or]
  · simp only [hiG, ↓reduceIte]
    cases bipChanged G st
    · exact h
    · simp only [↓reduceIte, bipExp1, show G.1 + (i - G.1) = i by omega, h, Bool.true_or]

private def bipCount (n : ℕ) (st : List Bool) : ℕ :=
  ((Finset.range (2 * n)).filter fun i ↦ st.getD i false = true).card

private def bipFixed (G : SimpleGraph.FinGraph) (st : List Bool) : Prop :=
  bipChanged G st = false ∧
    ∀ u < G.1, st.getD u false = true ∨ st.getD (G.1 + u) false = true

private lemma bipStep_eq_self_of_fixed {G : SimpleGraph.FinGraph} {st : List Bool}
    (hlen : st.length = 2 * G.1) (hfix : bipFixed G st) : bipStep G st = st := by
  refine List.ext_getElem (by simp [bipStep, hlen]) fun i hi _ ↦ ?_
  simp only [bipStep, List.getElem_map, List.getElem_range]
  rw [hfix.1]
  have hget : st.getD i false = st[i] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < st.length)]
  by_cases hiG : i < G.1
  · rcases hfix.2 i hiG with h | h
    · simp only [hiG, ↓reduceIte, Bool.false_eq_true, bipSeed0, h, Bool.true_or]
      exact (hget ▸ h).symm
    · simp only [hiG, ↓reduceIte, Bool.false_eq_true, bipSeed0, h, Bool.or_true, Bool.not_true,
        Bool.false_and, Bool.or_false, hget]
  · simp only [hiG, ↓reduceIte, Bool.false_eq_true, hget]

private lemma bipCount_lt_of_not_fixed {G : SimpleGraph.FinGraph} {st : List Bool}
    (hnot : ¬ bipFixed G st) : bipCount G.1 st < bipCount G.1 (bipStep G st) := by
  have hsub : (Finset.range (2 * G.1)).filter (fun i ↦ st.getD i false = true) ⊆
      (Finset.range (2 * G.1)).filter (fun i ↦ (bipStep G st).getD i false = true) := by
    intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    exact ⟨hi.1, bipStep_monotone G st hi.1 hi.2⟩
  suffices hne : ∃ i < 2 * G.1, st.getD i false = false ∧ (bipStep G st).getD i false = true by
    obtain ⟨i, hi, hf, ht⟩ := hne
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩)
    have him : i ∈ (Finset.range (2 * G.1)).filter (fun j ↦ (bipStep G st).getD j false = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ht⟩
    rw [← heq, Finset.mem_filter] at him; rw [him.2] at hf; exact Bool.noConfusion hf
  by_cases hch : bipChanged G st = true
  · have hch' := hch
    simp only [bipChanged, List.any_eq_true, List.mem_range, Bool.or_eq_true,
      bne_iff_ne, ne_eq] at hch'
    obtain ⟨u, hu, hne0 | hne1⟩ := hch'
    · refine ⟨u, by omega, ?_, ?_⟩
      · cases h : st.getD u false with
        | false => rfl
        | true => exfalso; apply hne0; simp only [bipExp0, h, Bool.true_or]
      · dsimp only [bipStep]; rw [getD_map_range (2 * G.1) _ false (by omega)]
        simp only [hu, ↓reduceIte, hch]
        cases h : st.getD u false with
        | false => cases he : bipExp0 G st u <;> simp_all
        | true => exact False.elim (hne0 (by simp only [bipExp0, h, Bool.true_or]))
    · refine ⟨G.1 + u, by omega, ?_, ?_⟩
      · cases h : st.getD (G.1 + u) false with
        | false => rfl
        | true => exfalso; apply hne1; simp only [bipExp1, h, Bool.true_or]
      · dsimp only [bipStep]; rw [getD_map_range (2 * G.1) _ false (by omega)]
        simp only [show ¬ G.1 + u < G.1 by omega, ↓reduceIte, hch, Nat.add_sub_cancel_left]
        cases h : st.getD (G.1 + u) false with
        | false => cases he : bipExp1 G st u <;> simp_all
        | true => exact False.elim (hne1 (by simp only [bipExp1, h, Bool.true_or]))
  · have hchf : bipChanged G st = false := Bool.eq_false_iff.mpr hch
    have hex : ∃ u, u < G.1 ∧ st.getD u false = false ∧ st.getD (G.1 + u) false = false := by
      by_contra hnone; push Not at hnone
      apply hnot; refine ⟨hchf, fun u hu ↦ ?_⟩
      by_cases h0 : st.getD u false = true
      · exact Or.inl h0
      · exact Or.inr (by
          by_cases h1 : st.getD (G.1 + u) false = true
          · exact h1
          · exact False.elim (hnone u hu (Bool.eq_false_iff.mpr h0) (Bool.eq_false_iff.mpr h1)))
    classical
    let u₀ := Nat.find hex
    have hu₀ : u₀ < G.1 ∧ st.getD u₀ false = false ∧ st.getD (G.1 + u₀) false = false :=
      Nat.find_spec hex
    refine ⟨u₀, by omega, hu₀.2.1, ?_⟩
    dsimp only [bipStep]; rw [getD_map_range (2 * G.1) _ false (by omega)]
    simp only [hu₀.1, ↓reduceIte, Bool.false_eq_true, hchf, bipSeed0, hu₀.2.1, hu₀.2.2,
      Bool.or_self, Bool.not_false, Bool.true_and, Bool.false_or, List.all_eq_true, List.mem_range,
      Bool.or_eq_true]
    intro w hw
    by_contra hwf; push Not at hwf
    have h0 : st.getD w false = false := Bool.eq_false_iff.mpr hwf.1
    have h1 : st.getD (G.1 + w) false = false := Bool.eq_false_iff.mpr hwf.2
    exact Nat.find_min hex hw ⟨by omega, h0, h1⟩

private lemma bipState_fixed_final (G : SimpleGraph.FinGraph) :
    bipFixed G (bipState G (2 * G.1 + 1)) := by
  have hinv : ∀ k, bipFixed G (bipState G k) ∨ k ≤ bipCount G.1 (bipState G k) := fun k ↦ by
    induction k with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ k ih =>
      rcases ih with hfix | hcnt
      · left; rw [bipState_succ, bipStep_eq_self_of_fixed (bipState_length G k) hfix]; exact hfix
      · by_cases hfix : bipFixed G (bipState G k)
        · left
          rw [bipState_succ, bipStep_eq_self_of_fixed (bipState_length G k) hfix]
          exact hfix
        · right; have hlt := bipCount_lt_of_not_fixed hfix
          rw [← bipState_succ G k] at hlt
          omega
  rcases hinv (2 * G.1 + 1) with hfix | hcnt
  · exact hfix
  · exfalso
    have hle : bipCount G.1 (bipState G (2 * G.1 + 1)) ≤ 2 * G.1 := by
      simpa [bipCount] using (Finset.card_filter_le (Finset.range (2 * G.1)) _).trans
        (by rw [Finset.card_range])
    omega

private lemma bipState_bipartite_invariant (G : SimpleGraph.FinGraph) (hG : G.2.IsBipartite) :
    ∀ k, ∃ s t : Set (Fin G.1), G.2.IsBipartiteWith s t ∧
      {u : Fin G.1 | (bipState G k).getD u.1 false = true} ⊆ s ∧
      {u : Fin G.1 | (bipState G k).getD (G.1 + u.1) false = true} ⊆ t := by
  intro k; induction k with
  | zero =>
    obtain ⟨s, t, hst⟩ := hG.exists_isBipartiteWith
    refine ⟨s, t, hst, fun u hu ↦ ?_, fun u hu ↦ ?_⟩ <;>
      simp [bipState, List.getD_eq_getElem?_getD] at hu
  | succ k ih =>
    obtain ⟨s, t, hst, hs0, ht0⟩ := ih
    rw [bipState_succ]
    let st := bipState G k
    change ∃ s' t', G.2.IsBipartiteWith s' t' ∧
      {u : Fin G.1 | (bipStep G st).getD u.1 false = true} ⊆ s' ∧
      {u : Fin G.1 | (bipStep G st).getD (G.1 + u.1) false = true} ⊆ t'
    by_cases hch : bipChanged G st = true
    · refine ⟨s, t, hst, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
      · dsimp only [Set.mem_ofPred_eq] at hu
        dsimp only [bipStep] at hu; rw [getD_map_range (2 * G.1) _ false (by omega)] at hu
        simp only [u.2, ↓reduceIte, hch, bipExp0, Bool.or_eq_true, List.any_eq_true,
          List.mem_range, Bool.and_eq_true] at hu
        rcases hu with hu0 | ⟨v, hv, hadj, hv1⟩
        · exact hs0 hu0
        · rw [encodeFinGraph_getD_entry G ⟨v, hv⟩ u] at hadj
          let _ := Classical.decRel G.2.Adj
          have hadj' : G.2.Adj ⟨v, hv⟩ u := of_decide_eq_true hadj
          have hvt : ⟨v, hv⟩ ∈ t := ht0 hv1
          rcases hst.mem_of_adj hadj' with ⟨hvs, _⟩ | ⟨_, hus⟩
          · exact False.elim (Set.disjoint_left.mp hst.disjoint hvs hvt)
          · exact hus
      · dsimp only [Set.mem_ofPred_eq] at hu
        dsimp only [bipStep] at hu; rw [getD_map_range (2 * G.1) _ false (by omega)] at hu
        simp only [show ¬ G.1 + u.1 < G.1 by omega, ↓reduceIte, hch, Nat.add_sub_cancel_left,
          bipExp1, Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true] at hu
        rcases hu with hu1 | ⟨v, hv, hadj, hv0⟩
        · exact ht0 hu1
        · rw [encodeFinGraph_getD_entry G ⟨v, hv⟩ u] at hadj
          let _ := Classical.decRel G.2.Adj
          have hadj' : G.2.Adj ⟨v, hv⟩ u := of_decide_eq_true hadj
          have hvs : ⟨v, hv⟩ ∈ s := hs0 hv0
          rcases hst.mem_of_adj hadj' with ⟨_, hut⟩ | ⟨hvt, _⟩
          · exact hut
          · exact False.elim (Set.disjoint_left.mp hst.disjoint hvs hvt)
    · have hchf : bipChanged G st = false := Bool.eq_false_iff.mpr hch
      let S₀ : Set (Fin G.1) := {u | st.getD u.1 false = true}
      let S₁ : Set (Fin G.1) := {u | st.getD (G.1 + u.1) false = true}
      have hadj_closed : ∀ x y : Fin G.1, G.2.Adj x y → (x ∈ S₀ ∪ S₁ ↔ y ∈ S₀ ∪ S₁) := by
        have hdir : ∀ x y : Fin G.1, G.2.Adj x y → x ∈ S₀ ∪ S₁ → y ∈ S₀ ∪ S₁ := by
          intro x y hxy hx
          have hbit : (SimpleGraph.encodeFinGraph G).getD (x.1 * G.1 + y.1) false = true := by
            rw [encodeFinGraph_getD_entry G x y]
            let _ := Classical.decRel G.2.Adj; exact decide_eq_true hxy
          have hch_all := hchf
          simp only [bipChanged, Bool.eq_false_iff, ne_eq, List.any_eq_true, List.mem_range,
            Bool.or_eq_true, bne_iff_ne, not_exists, not_and] at hch_all
          rcases hx with hx0 | hx1
          · right
            have h1 := not_not.mp fun h ↦ hch_all y.1 y.2 (Or.inr h)
            have hex1 : bipExp1 G st y.1 = true := by
              simp only [bipExp1, Bool.or_eq_true, List.any_eq_true, List.mem_range,
                Bool.and_eq_true]
              exact Or.inr ⟨x.1, x.2, hbit, hx0⟩
            simpa [S₁, hex1] using h1.symm
          · left
            have h0 := not_not.mp fun h ↦ hch_all y.1 y.2 (Or.inl h)
            have hex0 : bipExp0 G st y.1 = true := by
              simp only [bipExp0, Bool.or_eq_true, List.any_eq_true, List.mem_range,
                Bool.and_eq_true]
              exact Or.inr ⟨x.1, x.2, hbit, hx1⟩
            simpa [S₀, hex0] using h0.symm
        exact fun x y hxy ↦ ⟨hdir x y hxy, hdir y x hxy.symm⟩
      by_cases hseed : ∃ u₀ : Fin G.1, bipSeed0 G.1 st u₀.1 = true ∧ st.getD u₀.1 false = false
      · obtain ⟨u₀, hu₀_seed, hu₀_0⟩ := hseed
        have hu₀_not : u₀ ∉ S₀ ∪ S₁ := by
          simp only [bipSeed0, hu₀_0, Bool.false_or, Bool.and_eq_true,
            Bool.not_eq_true'] at hu₀_seed
          rintro (h | h) <;> simp_all [S₀, S₁]
        have huniq : ∀ u : Fin G.1, bipSeed0 G.1 st u.1 = true → u ∈ S₀ ∨ u = u₀ := fun u hu ↦ by
          by_cases hu0 : st.getD u.1 false = true
          · exact Or.inl hu0
          · right; apply Fin.ext
            have h1 := hu; have h2 := hu₀_seed
            simp only [bipSeed0, hu0, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true',
              List.all_eq_true, List.mem_range] at h1
            simp only [bipSeed0, hu₀_0, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true',
              List.all_eq_true, List.mem_range] at h2
            rcases lt_trichotomy u.1 u₀.1 with hlt | heq | hgt
            · have := h2.2 u.1 hlt; simp_all
            · exact heq
            · have := h1.2 u₀.1 hgt; simp_all
        have hwalk : ∀ {a b : Fin G.1}, G.2.Walk a b → (a ∈ S₀ ∪ S₁ ↔ b ∈ S₀ ∪ S₁) := by
          intro a b w; induction w with
          | nil => exact Iff.rfl
          | cons hab _ ihw => exact (hadj_closed _ _ hab).trans ihw
        have hreach_not : ∀ x : Fin G.1, G.2.Reachable u₀ x → x ∉ S₀ ∪ S₁ :=
          fun x ⟨w⟩ hx ↦ hu₀_not ((hwalk w).mpr hx)
        have hstep_sub : ∀ (s' t' : Set (Fin G.1)), S₀ ⊆ s' → S₁ ⊆ t' → u₀ ∈ s' →
            {u : Fin G.1 | (bipStep G st).getD u.1 false = true} ⊆ s' ∧
            {u : Fin G.1 | (bipStep G st).getD (G.1 + u.1) false = true} ⊆ t' := by
          intro s' t' hs' ht' hu₀s'
          refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
          · dsimp only [Set.mem_ofPred_eq, bipStep] at hu
            rw [getD_map_range (2 * G.1) _ false (by omega)] at hu
            simp only [u.2, ↓reduceIte, hchf] at hu
            rcases huniq u hu with h | rfl <;> [exact hs' h; exact hu₀s']
          · dsimp only [Set.mem_ofPred_eq, bipStep] at hu
            rw [getD_map_range (2 * G.1) _ false (by omega)] at hu
            simp only [show ¬ G.1 + u.1 < G.1 by omega, ↓reduceIte, hchf] at hu
            exact ht' hu
        by_cases hu₀s : u₀ ∈ s
        · exact ⟨s, t, hst, hstep_sub s t hs0 ht0 hu₀s⟩
        · by_cases hu₀t : u₀ ∈ t
          · classical
            let s' : Set (Fin G.1) := {x | if G.2.Reachable u₀ x then x ∈ t else x ∈ s}
            let t' : Set (Fin G.1) := {x | if G.2.Reachable u₀ x then x ∈ s else x ∈ t}
            have hst' : G.2.IsBipartiteWith s' t' := by
              refine ⟨Set.disjoint_left.mpr fun x hxs hxt ↦ ?_, fun {x y} hxy ↦ ?_⟩
              · simp only [Set.mem_ofPred_eq, s', t'] at hxs hxt
                split_ifs at hxs hxt
                · exact Set.disjoint_left.mp hst.disjoint hxt hxs
                · exact Set.disjoint_left.mp hst.disjoint hxs hxt
              · have hreq : G.2.Reachable u₀ x ↔ G.2.Reachable u₀ y :=
                  ⟨fun r ↦ r.trans hxy.reachable, fun r ↦ r.trans hxy.symm.reachable⟩
                simp only [Set.mem_ofPred_eq, s', t']
                by_cases hrx : G.2.Reachable u₀ x
                · have hry : G.2.Reachable u₀ y := hreq.mp hrx
                  simp only [hrx, hry, ↓reduceIte]
                  rcases hst.mem_of_adj hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact Or.inr ⟨h1, h2⟩
                  · exact Or.inl ⟨h1, h2⟩
                · have hry : ¬ G.2.Reachable u₀ y := fun h ↦ hrx (hreq.mpr h)
                  simp only [hrx, hry, ↓reduceIte]; exact hst.mem_of_adj hxy
            refine ⟨s', t', hst', hstep_sub s' t' (fun x hx ↦ ?_) (fun x hx ↦ ?_) ?_⟩
            · simp only [Set.mem_ofPred_eq, s']
              split_ifs with hr
              · exact absurd (Or.inl hx) (hreach_not x hr)
              · exact hs0 hx
            · simp only [Set.mem_ofPred_eq, t']
              split_ifs with hr
              · exact absurd (Or.inr hx) (hreach_not x hr)
              · exact ht0 hx
            · simp only [Set.mem_ofPred_eq, s']
              split_ifs with hr
              · exact hu₀t
              · exact absurd (SimpleGraph.Reachable.refl u₀) hr
          · have hst' : G.2.IsBipartiteWith (insert u₀ s) t := by
              refine ⟨Set.disjoint_insert_left.mpr ⟨hu₀t, hst.disjoint⟩, fun {x y} hxy ↦ ?_⟩
              rcases hst.mem_of_adj hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨Set.mem_insert_of_mem u₀ h1, h2⟩
              · exact Or.inr ⟨h1, Set.mem_insert_of_mem u₀ h2⟩
            exact ⟨insert u₀ s, t, hst', hstep_sub (insert u₀ s) t
              (hs0.trans (Set.subset_insert u₀ s)) ht0 (Set.mem_insert u₀ s)⟩
      · push Not at hseed
        refine ⟨s, t, hst, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
        · dsimp only [Set.mem_ofPred_eq, bipStep] at hu
          rw [getD_map_range (2 * G.1) _ false (by omega)] at hu
          simp only [u.2, ↓reduceIte, hchf, Bool.false_eq_true] at hu
          exact hs0 (by cases h : st.getD u.1 false
                        · exact absurd h (hseed u hu)
                        · exact h)
        · dsimp only [Set.mem_ofPred_eq, bipStep] at hu
          rw [getD_map_range (2 * G.1) _ false (by omega)] at hu
          simp only [show ¬ G.1 + u.1 < G.1 by omega, ↓reduceIte, hchf] at hu
          exact ht0 hu

private lemma decideBipartite_eq_true_iff (G : SimpleGraph.FinGraph) :
    decideBipartite G = true ↔ G.2.IsBipartite := by
  let st := bipState G (2 * G.1 + 1)
  change bipCheck G st = true ↔ G.2.IsBipartite
  constructor
  · intro hchk
    simp only [bipCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.not_eq_true', Bool.eq_false_iff, ne_eq] at hchk
    rcases hchk with ⟨⟨_, hdisj⟩, hadj⟩
    refine SimpleGraph.IsBipartiteWith.isBipartite
      (s := {u : Fin G.1 | st.getD u.1 false = true})
      (t := {u : Fin G.1 | st.getD (G.1 + u.1) false = true}) ⟨?_, fun {u v} huv ↦ ?_⟩
    · refine Set.disjoint_left.mpr fun u hu0 hu1 ↦ ?_
      exact hdisj u.1 u.2 ⟨hu0, hu1⟩
    · have hbit : (SimpleGraph.encodeFinGraph G).getD (u.1 * G.1 + v.1) false = true := by
        rw [encodeFinGraph_getD_entry G u v]
        let _ := Classical.decRel G.2.Adj; exact decide_eq_true huv
      rcases hadj u.1 u.2 v.1 v.2 with h | ⟨⟨hu0, hv1⟩ | ⟨hu1, hv0⟩⟩
      · exact False.elim (h hbit)
      · exact Or.inl ⟨hu0, hv1⟩
      · exact Or.inr ⟨hu1, hv0⟩
  · intro hG
    obtain ⟨hchf, hcov⟩ := bipState_fixed_final G
    obtain ⟨s, t, hst, hs0, ht0⟩ := bipState_bipartite_invariant G hG (2 * G.1 + 1)
    simp only [bipCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
    refine ⟨⟨fun u hu ↦ hcov u hu, fun u hu ↦ ?_⟩, fun u hu v hv ↦ ?_⟩
    · rintro ⟨h0, h1⟩
      exact Set.disjoint_left.mp hst.disjoint (hs0 (a := ⟨u, hu⟩) h0) (ht0 (a := ⟨u, hu⟩) h1)
    · by_cases hbit : (SimpleGraph.encodeFinGraph G).getD (u * G.1 + v) false = true
      · right
        rw [encodeFinGraph_getD_entry G ⟨u, hu⟩ ⟨v, hv⟩] at hbit
        let _ := Classical.decRel G.2.Adj
        have huv : G.2.Adj ⟨u, hu⟩ ⟨v, hv⟩ := of_decide_eq_true hbit
        have hch_all := hchf
        simp only [bipChanged, Bool.eq_false_iff, ne_eq, List.any_eq_true, List.mem_range,
          Bool.or_eq_true, bne_iff_ne, not_exists, not_and] at hch_all
        have hbit' : (SimpleGraph.encodeFinGraph G).getD (u * G.1 + v) false = true := by
          rw [encodeFinGraph_getD_entry G ⟨u, hu⟩ ⟨v, hv⟩]; exact decide_eq_true huv
        rcases hcov u hu with hu0 | hu1
        · left; refine ⟨hu0, ?_⟩
          have h1 := not_not.mp fun h ↦ hch_all v hv (Or.inr h)
          have hex1 : bipExp1 G st v = true := by
            simp only [bipExp1, Bool.or_eq_true, List.any_eq_true, List.mem_range,
              Bool.and_eq_true]
            exact Or.inr ⟨u, hu, hbit', hu0⟩
          exact h1.symm.trans hex1
        · right; refine ⟨hu1, ?_⟩
          have h0 := not_not.mp fun h ↦ hch_all v hv (Or.inl h)
          have hex0 : bipExp0 G st v = true := by
            simp only [bipExp0, Bool.or_eq_true, List.any_eq_true, List.mem_range,
              Bool.and_eq_true]
            exact Or.inr ⟨u, hu, hbit', hu1⟩
          exact h0.symm.trans hex0
      · exact Or.inl hbit

private lemma computableInPolyTime_bipCheck :
    ComputableInPolyTime (encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool))
      encodeBool (fun p ↦ bipCheck p.1 p.2) := by
  let enc := SimpleGraph.encodeFinGraph
  let encGS := encodeProdList enc (id : List Bool → List Bool)
  let encGSu := encodeProdList encGS unaryUnit
  let encGSuv := encodeProdList encGSu unaryUnit
  have hn0 : ComputableInPolyTime encGS unaryUnit (fun p ↦ p.1.1) :=
    pfst.comp polyTime_finGraph_n
  have hst0 : ComputableInPolyTime encGS (id : List Bool → List Bool) Prod.snd := psnd
  have hnu : ComputableInPolyTime encGSu unaryUnit (fun q ↦ q.1.1.1) := pfst.comp hn0
  have hstu : ComputableInPolyTime encGSu (id : List Bool → List Bool) (fun q ↦ q.1.2) :=
    pfst.comp hst0
  have hu : ComputableInPolyTime encGSu unaryUnit Prod.snd := psnd
  have hGv : ComputableInPolyTime encGSuv (id : List Bool → List Bool) (fun q ↦ enc q.1.1.1) :=
    ((pfst.comp pfst).comp pfst).comp polyTime_finGraph_bits
  have hnv : ComputableInPolyTime encGSuv unaryUnit (fun q ↦ q.1.1.1.1) := pfst.comp hnu
  have hstv : ComputableInPolyTime encGSuv (id : List Bool → List Bool) (fun q ↦ q.1.1.2) :=
    pfst.comp hstu
  have huv : ComputableInPolyTime encGSuv unaryUnit (fun q ↦ q.1.2) := pfst.comp hu
  have hv : ComputableInPolyTime encGSuv unaryUnit Prod.snd := psnd
  have hcov := hn0.forall_lt ((pgetD hstu hu).or (pgetD hstu (padd hnu hu)))
  have hdisj := hn0.forall_lt ((pgetD hstu hu).and (pgetD hstu (padd hnu hu))).not
  have hadj := hn0.forall_lt (hnu.forall_lt
    ((pgetD hGv (padd (pmul huv hnv) hv)).not.or
      (((pgetD hstv huv).and (pgetD hstv (padd hnv hv))).or
       ((pgetD hstv (padd hnv huv)).and (pgetD hstv hv)))))
  exact ((hcov.and hdisj).and hadj).of_eq fun ⟨_, _⟩ ↦ rfl

private lemma computableInPolyTime_bipState :
    ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      (fun G ↦ bipState G (2 * G.1 + 1)) := by
  let enc := SimpleGraph.encodeFinGraph
  let encGS := encodeProdList enc (id : List Bool → List Bool)
  let encGSu := encodeProdList encGS unaryUnit
  let encGSuv := encodeProdList encGSu unaryUnit
  have hn0 : ComputableInPolyTime encGS unaryUnit (fun p ↦ p.1.1) :=
    pfst.comp polyTime_finGraph_n
  have hG0 : ComputableInPolyTime encGS (id : List Bool → List Bool) (fun p ↦ enc p.1) :=
    pfst.comp polyTime_finGraph_bits
  have hst0 : ComputableInPolyTime encGS (id : List Bool → List Bool) Prod.snd := psnd
  have hnu : ComputableInPolyTime encGSu unaryUnit (fun q ↦ q.1.1.1) := pfst.comp hn0
  have hGu : ComputableInPolyTime encGSu (id : List Bool → List Bool) (fun q ↦ enc q.1.1) :=
    pfst.comp hG0
  have hstu : ComputableInPolyTime encGSu (id : List Bool → List Bool) (fun q ↦ q.1.2) :=
    pfst.comp hst0
  have hu : ComputableInPolyTime encGSu unaryUnit Prod.snd := psnd
  have hnv : ComputableInPolyTime encGSuv unaryUnit (fun q ↦ q.1.1.1.1) := pfst.comp hnu
  have hGv : ComputableInPolyTime encGSuv (id : List Bool → List Bool) (fun q ↦ enc q.1.1.1) :=
    pfst.comp hGu
  have hstv : ComputableInPolyTime encGSuv (id : List Bool → List Bool) (fun q ↦ q.1.1.2) :=
    pfst.comp hstu
  have huv : ComputableInPolyTime encGSuv unaryUnit (fun q ↦ q.1.2) := pfst.comp hu
  have hv : ComputableInPolyTime encGSuv unaryUnit Prod.snd := psnd
  have hexp0 : ComputableInPolyTime encGSu encodeBool (fun q ↦ bipExp0 q.1.1 q.1.2 q.2) :=
    (pgetD hstu hu).or (hnu.exists_lt
      ((pgetD hGv (padd (pmul hv hnv) huv)).and (pgetD hstv (padd hnv hv))))
  have hexp1 : ComputableInPolyTime encGSu encodeBool (fun q ↦ bipExp1 q.1.1 q.1.2 q.2) :=
    (pgetD hstu (padd hnu hu)).or (hnu.exists_lt
      ((pgetD hGv (padd (pmul hv hnv) huv)).and (pgetD hstv hv)))
  have hch : ComputableInPolyTime encGS encodeBool (fun p ↦ bipChanged p.1 p.2) :=
    (hn0.exists_lt ((hexp0.beq_bool (pgetD hstu hu)).not.or
      (hexp1.beq_bool (pgetD hstu (padd hnu hu))).not)).of_eq fun ⟨_, _⟩ ↦ rfl
  have hseed0 : ComputableInPolyTime encGSu encodeBool (fun q ↦ bipSeed0 q.1.1.1 q.1.2 q.2) :=
    (pgetD hstu hu).or (((pgetD hstu hu).or (pgetD hstu (padd hnu hu))).not.and
      (hu.forall_lt ((pgetD hstv hv).or (pgetD hstv (padd hnv hv)))))
  have hstepGS : ComputableInPolyTime encGS (id : List Bool → List Bool)
      (fun p ↦ bipStep p.1 p.2) :=
    ((pmul (pconst 2) hn0).build_bool_list
      (ComputableInPolyTime.ite (plt hu hnu)
        (ComputableInPolyTime.ite (pfst.comp hch) hexp0 hseed0)
        (ComputableInPolyTime.ite (pfst.comp hch)
          ((pfst.prodMk (psub hu hnu)).comp hexp1)
          (pgetD hstu hu)))).of_eq fun ⟨_, _⟩ ↦ by
      dsimp [bipStep]; congr 1; funext i; simp only [decide_eq_true_eq]
  have hstep : ComputableInPolyTime (encodeProdList (encodeProdList enc unaryUnit) id)
      (id : List Bool → List Bool) (fun p ↦ bipStep p.1.1 p.2) :=
    ((pfst.comp pfst).prodMk psnd).comp hstepGS
  exact (padd (pmul (pconst 2) polyTime_finGraph_n) (pconst 1)).iterate_unary
    (polyTime_list_replicate (pmul (pconst 2) polyTime_finGraph_n) (pconst false))
    hstep (Polynomial.C 2 * Polynomial.X) fun G j _ ↦ by
      change (bipState G j).length ≤ _
      rw [bipState_length G j, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        SimpleGraph.length_encodeFinGraph]
      exact Nat.mul_le_mul_left 2 (Nat.le_mul_self G.1)

/-- Deciding bipartiteness of a finite simple graph is in `P`. -/
theorem inP_isBipartite :
    InP SimpleGraph.encodeFinGraph {G : SimpleGraph.FinGraph | G.2.IsBipartite} :=
  inP_iff.mpr ⟨decideBipartite, fun G ↦ (decideBipartite_eq_true_iff G).symm,
    (((computableInPolyTime_id SimpleGraph.encodeFinGraph).prodMk
      computableInPolyTime_bipState).comp computableInPolyTime_bipCheck).of_eq fun _ ↦ rfl⟩

/-- Computes a valid bipartition `(S, T)` of a bipartite finite simple graph in polynomial time. -/
theorem exists_polyTime_bipartition :
    ∃ bip : SimpleGraph.FinGraph → List Bool,
      ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool) bip ∧
      ∀ G : SimpleGraph.FinGraph, G.2.IsBipartite →
        let S : Set (Fin G.1) := {u | (bip G).getD u.1 false = true}
        let T : Set (Fin G.1) := {u | (bip G).getD (G.1 + u.1) false = true}
        G.2.IsBipartiteWith S T ∧ S ∪ T = Set.univ := by
  refine ⟨fun G ↦ bipState G (2 * G.1 + 1), computableInPolyTime_bipState, fun G hG ↦ ?_⟩
  have hchk : bipCheck G (bipState G (2 * G.1 + 1)) = true :=
    (decideBipartite_eq_true_iff G).mpr hG
  simp only [bipCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, ne_eq] at hchk
  rcases hchk with ⟨⟨hcov, hdisj⟩, hadj⟩
  refine ⟨⟨?_, fun {u v} huv ↦ ?_⟩, ?_⟩
  · refine Set.disjoint_left.mpr fun u hu0 hu1 ↦ ?_
    exact hdisj u.1 u.2 ⟨hu0, hu1⟩
  · have hbit : (SimpleGraph.encodeFinGraph G).getD (u.1 * G.1 + v.1) false = true := by
      rw [encodeFinGraph_getD_entry G u v]
      let _ := Classical.decRel G.2.Adj; exact decide_eq_true huv
    rcases hadj u.1 u.2 v.1 v.2 with h | ⟨⟨hu0, hv1⟩ | ⟨hu1, hv0⟩⟩
    · exact False.elim (h hbit)
    · exact Or.inl ⟨hu0, hv1⟩
    · exact Or.inr ⟨hu1, hv0⟩
  · ext u
    simpa only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true] using hcov u.1 u.2

end BipartiteRecognition

end Papers.arxiv_2502_15982
