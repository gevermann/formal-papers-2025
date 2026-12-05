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

public import PaperLib.Combinatorics.SimpleGraph.DPColoring
public import PaperLib.Combinatorics.SimpleGraph.Kempe.ReconfigurationConjectures
public import Papers.arxiv_2505_08020.Defs

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Correspondence Colouring Clique Counterexamples

Formalizes Subsection "Correspondence Colouring" (Section 5, lines 1507-1591) of
`arXiv:2505.08020`, covering Examples `clique-example` and `clique-example-2` (with the
Möbius-Kantor `K_4` example in `MobiusKantor.lean`), under standard Lean axioms only.

## Main declarations

- `coverAdjOfPerm`, `coverOfPerm`: permutation-matching correspondence cover construction.
- `cliqueTwistedCover`: Example `clique-example` on `K_n` with `0 ↔ 1` twisted on every edge and
  straight edges on colours `≥ 2`. For `n ≥ 3`, `cliqueTwistedCover_not_isIsolated` shows there
  are no frozen colourings, and `cliqueTwistedCover_two_components` /
  `cliqueTwistedCover_unfrozen_two_components` show the reconfiguration graph has `2` connected
  components.
- `cliquePartialTwistedCover`: Example `clique-example-2` on `K_n` with `0 ↔ 1` twisted on `K_q`
  (`2 ≤ q < n`) and straight elsewhere. Proves `cliquePartialTwistedCover_unfrozen_two_components`
  (`2` non-singleton components) and `cliquePartialTwistedCover_exists_frozen` (for `q + 1 < n`).

## Source correspondence

Corresponds to `arXiv:2505.08020` (`arXiv-version.tex`):
- Example `\label{clique-example}` (lines 1544-1556): `cliqueTwistedCover`,
  `cliqueTwistedCover_not_isIsolated`, `cliqueTwistedCover_two_components`,
  `cliqueTwistedCover_unfrozen_two_components`.
- Example `\label{clique-example-2}` (lines 1562-1591): `cliquePartialTwistedCover`,
  `cliquePartialTwistedCover_unfrozen_two_components`, `cliquePartialTwistedCover_exists_frozen`.

## Formalization Notes

None (see `MobiusKantor.lean` for the `fig:thirdexample_MobiusKantor` erratum).
-/

public section

namespace Papers.arxiv_2505_08020

open SimpleGraph Finset

/-! ### 1. General Construction for Matching-Defined Correspondence Covers -/

section MatchingCover

/-- Adjacency predicate for a correspondence cover defined by a family of fiber bijections. -/
@[expose] def coverAdjOfPerm {V : Type*} (G : SimpleGraph V) {g : V → ℕ}
    (perm : ∀ u v : V, Fin (g u) ≃ Fin (g v)) (p q : Σ v : V, Fin (g v)) : Prop :=
  G.Adj p.1 q.1 ∧ perm p.1 q.1 p.2 = q.2

/-- Logical characterization of `coverAdjOfPerm`. -/
@[simp] theorem coverAdjOfPerm_iff {V : Type*} (G : SimpleGraph V) {g : V → ℕ}
    (perm : ∀ u v : V, Fin (g u) ≃ Fin (g v)) (p q : Σ v : V, Fin (g v)) :
    coverAdjOfPerm G perm p q ↔ G.Adj p.1 q.1 ∧ perm p.1 q.1 p.2 = q.2 := Iff.rfl

/-- Correspondence cover (`SimpleGraph.DPCover`) constructed from fiber bijections satisfying
symmetry `perm v u = (perm u v).symm`. -/
def coverOfPerm {V : Type*} (G : SimpleGraph V) {g : V → ℕ}
    (perm : ∀ u v : V, Fin (g u) ≃ Fin (g v))
    (hsym : ∀ u v : V, (perm v u : Equiv (Fin (g v)) (Fin (g u))) = (perm u v).symm) :
    G.DPCover g where
  graph :=
    { Adj := coverAdjOfPerm G perm
      symm := ⟨fun p q ⟨hadj, hpq⟩ ↦ by
        refine ⟨hadj.symm, ?_⟩
        rw [hsym p.1 q.1]
        exact (perm p.1 q.1).symm_apply_eq.mpr hpq.symm⟩
      loopless := ⟨fun p ⟨hadj, _⟩ ↦ G.loopless.irrefl p.1 hadj⟩ }
  not_adj_same_fiber v _ _ h := G.loopless.irrefl v h.1
  not_adj_of_not_adj {_ _} _ _ hnot h := hnot h.1
  adj_unique_right := fun {u v} _ _ _ _ h₁ h₂ ↦ h₁.2.symm.trans h₂.2

theorem coverOfPerm_graph_adj {V : Type*} (G : SimpleGraph V) {g : V → ℕ}
    (perm : ∀ u v : V, Fin (g u) ≃ Fin (g v))
    (hsym : ∀ u v : V, (perm v u : Equiv (Fin (g v)) (Fin (g u))) = (perm u v).symm)
    {p q : Σ v : V, Fin (g v)} :
    (coverOfPerm G perm hsym).graph.Adj p q ↔ coverAdjOfPerm G perm p q := by
  rfl

private lemma dp_recolorVertex_self {V : Type*} {G : SimpleGraph V} {g : V → ℕ}
    {C : G.DPCover g} [DecidableEq V] (c : C.Coloring)
    (v : V) (a : Fin (g v)) (ha : ∀ u : V, G.Adj v u → ¬ C.graph.Adj ⟨v, a⟩ ⟨u, c u⟩) :
    (c.recolorVertex v a ha) v = a := by
  change Function.update c.toFun v a v = a
  exact Function.update_self v a c.toFun

private lemma dp_recolorVertex_of_ne {V : Type*} {G : SimpleGraph V} {g : V → ℕ}
    {C : G.DPCover g} [DecidableEq V] (c : C.Coloring)
    (v : V) (a : Fin (g v)) (ha : ∀ u : V, G.Adj v u → ¬ C.graph.Adj ⟨v, a⟩ ⟨u, c u⟩)
    {w : V} (hw : w ≠ v) :
    (c.recolorVertex v a ha) w = c w := by
  change Function.update c.toFun v a w = c.toFun w
  exact Function.update_of_ne hw a c.toFun

private theorem recolorDPCons {V : Type*} {G : SimpleGraph V} {g : V → ℕ}
    (C : G.DPCover g) [DecidableEq V] (c : C.Coloring)
    (v : V) (a : Fin (g v)) (ha : ∀ u : V, G.Adj v u → ¬ C.graph.Adj ⟨v, a⟩ ⟨u, c u⟩)
    (hne : a ≠ c v) :
    C.recoloringGraph.Adj c (c.recolorVertex v a ha) := by
  refine ⟨fun h ↦ hne ?_, v, fun w hw ↦ ?_⟩
  · have hv := congrArg (fun d : C.Coloring ↦ d v) h
    rw [dp_recolorVertex_self] at hv
    exact hv.symm
  · rw [dp_recolorVertex_of_ne c v a ha hw]

private lemma recolor_step_dp {V : Type*} {G : SimpleGraph V} {g : V → ℕ}
    {C : G.DPCover g} [DecidableEq V] (c : C.Coloring)
    (v : V) (a : Fin (g v)) (ha : ∀ u : V, G.Adj v u → ¬ C.graph.Adj ⟨v, a⟩ ⟨u, c u⟩) :
    C.recoloringGraph.Reachable c (c.recolorVertex v a ha) := by
  by_cases hne : a = c v
  · have hcc : c = c.recolorVertex v a ha := by
      ext w
      by_cases hw : w = v
      · subst hw; rw [dp_recolorVertex_self, hne]
      · rw [dp_recolorVertex_of_ne c v a ha hw]
    exact hcc ▸ Reachable.refl c
  · exact Adj.reachable (recolorDPCons C c v a ha hne)

end MatchingCover

/-! ### 2. Example `clique-example`: Fully Twisted `K_n` -/

section CliqueExample

private def twist01Perm (n : ℕ) : Equiv.Perm (Fin n) :=
  if h : 2 ≤ n then Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ else Equiv.refl _

private lemma twist01Perm_symm (n : ℕ) : (twist01Perm n).symm = twist01Perm n := by
  dsimp [twist01Perm]
  split_ifs with h
  · exact Equiv.symm_swap _ _
  · rfl

private lemma twist01Perm_apply (n : ℕ) (hn : 2 ≤ n) (k : Fin n) :
    twist01Perm n k =
      if k.1 = 0 then ⟨1, by omega⟩ else if k.1 = 1 then ⟨0, by omega⟩ else k := by
  have hd : twist01Perm n = Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ :=
    dite_eq_left hn
  rw [hd]
  by_cases h0 : k.1 = 0
  · have hk : k = ⟨0, by omega⟩ := Fin.ext h0
    rw [hk, Equiv.swap_apply_left]; simp
  · by_cases h1 : k.1 = 1
    · have hk : k = ⟨1, by omega⟩ := Fin.ext h1
      rw [hk, Equiv.swap_apply_right]; simp
    · have hk0 : k ≠ ⟨0, by omega⟩ := fun h ↦ h0 (congrArg Fin.val h)
      have hk1 : k ≠ ⟨1, by omega⟩ := fun h ↦ h1 (congrArg Fin.val h)
      rw [Equiv.swap_apply_of_ne_of_ne hk0 hk1]; simp [h0, h1]

/-- Example `clique-example` (`arXiv:2505.08020`, lines 1544-1556): `n`-fold correspondence cover
of `K_n` with `0 ↔ 1` twisted on every edge and straight identity matching on `{2, ..., n - 1}`. -/
def cliqueTwistedCover (n : ℕ) : (⊤ : SimpleGraph (Fin n)).DPCover (fun _ ↦ n) :=
  coverOfPerm (⊤ : SimpleGraph (Fin n)) (fun _ _ ↦ twist01Perm n)
    fun _ _ ↦ (twist01Perm_symm n).symm

private lemma cliqueTwistedCover_graph_adj {n : ℕ} {i j k ℓ : Fin n} :
    (cliqueTwistedCover n).graph.Adj ⟨i, k⟩ ⟨j, ℓ⟩ ↔
      coverAdjOfPerm (⊤ : SimpleGraph (Fin n)) (fun _ _ ↦ twist01Perm n) ⟨i, k⟩ ⟨j, ℓ⟩ := by
  rfl

/-- Adjacency characterization of `(cliqueTwistedCover n).graph` for `n ≥ 2`. -/
theorem cliqueTwistedCover_graph_adj_iff {n : ℕ} (hn : 2 ≤ n) {i j k ℓ : Fin n} :
    (cliqueTwistedCover n).graph.Adj ⟨i, k⟩ ⟨j, ℓ⟩ ↔
      i ≠ j ∧ ((2 ≤ k.1 ∧ k.1 = ℓ.1) ∨ (k.1 = 0 ∧ ℓ.1 = 1) ∨ (k.1 = 1 ∧ ℓ.1 = 0)) := by
  rw [cliqueTwistedCover_graph_adj]
  change (⊤ : SimpleGraph (Fin n)).Adj i j ∧ twist01Perm n k = ℓ ↔ _
  rw [top_adj, twist01Perm_apply n hn k]
  constructor
  · rintro ⟨hij, h⟩
    refine ⟨hij, ?_⟩
    split_ifs at h with h0 h1
    · right; left; exact ⟨h0, congrArg Fin.val h.symm⟩
    · right; right; exact ⟨h1, congrArg Fin.val h.symm⟩
    · left; refine ⟨by omega, congrArg Fin.val h⟩
  · rintro ⟨hij, (⟨h2, hkl⟩ | ⟨hk0, hl1⟩ | ⟨hk1, hl0⟩)⟩
    · have h0 : k.1 ≠ 0 := by omega
      have h1 : k.1 ≠ 1 := by omega
      exact ⟨hij, by simp only [h0, h1, ↓reduceIte]; exact Fin.ext hkl⟩
    · exact ⟨hij, by simp only [hk0, ↓reduceIte]; exact Fin.ext hl1.symm⟩
    · exact ⟨hij, by simp only [hk1, Nat.one_ne_zero, ↓reduceIte]; exact Fin.ext hl0.symm⟩

private lemma cliqueTwisted_not_both_zero_one {n : ℕ} (c : (cliqueTwistedCover n).Coloring)
    (hn : 2 ≤ n) {i j : Fin n} (hi : (c i).1 = 0) (hj : (c j).1 = 1) : False := by
  have hij : i ≠ j := fun h ↦ by subst h; omega
  exact c.valid hij ((cliqueTwistedCover_graph_adj_iff hn).mpr ⟨hij, Or.inr (Or.inl ⟨hi, hj⟩)⟩)

private lemma cliqueTwisted_ge_two_inj {n : ℕ} (c : (cliqueTwistedCover n).Coloring)
    (hn : 2 ≤ n) {i j : Fin n} (hij : i ≠ j) (hi : 2 ≤ (c i).1) (hj : (c i).1 = (c j).1) :
    False :=
  c.valid hij ((cliqueTwistedCover_graph_adj_iff hn).mpr ⟨hij, Or.inl ⟨hi, hj⟩⟩)

private lemma cliqueTwisted_exists_two_zero_or_one {n : ℕ} (hn : 3 ≤ n)
    (c : (cliqueTwistedCover n).Coloring) :
    ∃ i j : Fin n, i ≠ j ∧ ((c i).1 = 0 ∧ (c j).1 = 0 ∨ (c i).1 = 1 ∧ (c j).1 = 1) := by
  classical
  let hiSet : Finset (Fin n) := Finset.univ.filter fun i ↦ 2 ≤ (c i).1
  have hinj : ∀ i ∈ hiSet, ∀ j ∈ hiSet, c i = c j → i = j := fun i hi j hj hcij ↦ by
    by_contra hne
    exact cliqueTwisted_ge_two_inj c (by omega) hne (Finset.mem_filter.mp hi).2
      (congrArg Fin.val hcij)
  have himg_sub : hiSet.image (fun i ↦ (c i).1) ⊆ Finset.Ico 2 n := fun x hx ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, (c i).isLt⟩
  have hcard_hi : hiSet.card ≤ n - 2 := by
    calc hiSet.card = (hiSet.image (fun i ↦ (c i).1)).card := by
          rw [Finset.card_image_of_injOn fun i hi j hj heq ↦ hinj i hi j hj (Fin.ext heq)]
      _ ≤ (Finset.Ico 2 n).card := Finset.card_le_card himg_sub
      _ = n - 2 := Nat.card_Ico 2 n
  have hcard_lo : 2 ≤ (Finset.univ \ hiSet).card := by
    have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) hiSet
    have h1 : Finset.univ ∩ hiSet = hiSet := Finset.univ_inter hiSet
    rw [h1, Finset.card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ hiSet).card)
  have hi_lt : (c i).1 < 2 := by
    have := (Finset.mem_sdiff.mp hi).2
    simp only [hiSet, Finset.mem_filter, Finset.mem_univ, true_and] at this
    omega
  have hj_lt : (c j).1 < 2 := by
    have := (Finset.mem_sdiff.mp hj).2
    simp only [hiSet, Finset.mem_filter, Finset.mem_univ, true_and] at this
    omega
  have hi01 : (c i).1 = 0 ∨ (c i).1 = 1 := by omega
  have hj01 : (c j).1 = 0 ∨ (c j).1 = 1 := by omega
  rcases hi01 with hi0 | hi1 <;> rcases hj01 with hj0 | hj1
  · exact ⟨i, j, hij, Or.inl ⟨hi0, hj0⟩⟩
  · exact (cliqueTwisted_not_both_zero_one c (by omega) hi0 hj1).elim
  · exact (cliqueTwisted_not_both_zero_one c (by omega) hj0 hi1).elim
  · exact ⟨i, j, hij, Or.inr ⟨hi1, hj1⟩⟩

private def constColoring0 (n : ℕ) (hn : 2 ≤ n) : (cliqueTwistedCover n).Coloring where
  toFun _ := ⟨0, by omega⟩
  valid {u v} _ hadj := by
    rw [cliqueTwistedCover_graph_adj_iff hn] at hadj
    rcases hadj.2 with ⟨h2, _⟩ | ⟨_, h1⟩ | ⟨h1, _⟩ <;> (dsimp at *; omega)

private def constColoring1 (n : ℕ) (hn : 2 ≤ n) : (cliqueTwistedCover n).Coloring where
  toFun _ := ⟨1, by omega⟩
  valid {u v} _ hadj := by
    rw [cliqueTwistedCover_graph_adj_iff hn] at hadj
    rcases hadj.2 with ⟨h2, _⟩ | ⟨h0, _⟩ | ⟨_, h0⟩ <;> (dsimp at *; omega)

private lemma cliqueTwisted_recolor_ge_two {n : ℕ} (hn : 3 ≤ n)
    (c : (cliqueTwistedCover n).Coloring) (k : Fin n) (hck : 2 ≤ (c k).1) :
    ∃ a : Fin n, a ≠ c k ∧ ∀ u : Fin n, (⊤ : SimpleGraph (Fin n)).Adj k u →
      ¬ (cliqueTwistedCover n).graph.Adj ⟨k, a⟩ ⟨u, c u⟩ := by
  rcases cliqueTwisted_exists_two_zero_or_one hn c with ⟨i, j, _, ⟨hi0, _⟩ | ⟨hi1, _⟩⟩
  · refine ⟨⟨0, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, ?_⟩
    intro u _ hadj
    rw [cliqueTwistedCover_graph_adj_iff (by omega)] at hadj
    rcases hadj.2 with ⟨h2, _⟩ | ⟨_, hu1⟩ | ⟨h1, _⟩
    · dsimp at h2; omega
    · exact cliqueTwisted_not_both_zero_one c (by omega) hi0 hu1
    · dsimp at h1; omega
  · refine ⟨⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, ?_⟩
    intro u _ hadj
    rw [cliqueTwistedCover_graph_adj_iff (by omega)] at hadj
    rcases hadj.2 with ⟨h2, _⟩ | ⟨h0, _⟩ | ⟨_, hu0⟩
    · dsimp at h2; omega
    · dsimp at h0; omega
    · exact cliqueTwisted_not_both_zero_one c (by omega) hu0 hi1

/-- For `n ≥ 3`, `cliqueTwistedCover n` has no frozen colourings. -/
theorem cliqueTwistedCover_not_isIsolated {n : ℕ} (hn : 3 ≤ n)
    (c : (cliqueTwistedCover n).Coloring) :
    ¬ (cliqueTwistedCover n).recoloringGraph.IsIsolated c := by
  rw [DPCover.isIsolated_recoloringGraph_iff]
  push Not
  by_cases hex : ∃ k : Fin n, 2 ≤ (c k).1
  · obtain ⟨k, hck⟩ := hex
    obtain ⟨a, hne, hvalid⟩ := cliqueTwisted_recolor_ge_two hn c k hck
    exact ⟨k, a, hne, hvalid⟩
  · push Not at hex
    have hall_lo : ∀ u : Fin n, (c u).1 < 2 := hex
    refine ⟨⟨0, by omega⟩, ⟨2, by omega⟩, fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; have := hall_lo ⟨0, by omega⟩; omega, ?_⟩
    intro u _ hadj
    rw [cliqueTwistedCover_graph_adj_iff (by omega)] at hadj
    rcases hadj.2 with ⟨_, hkl⟩ | ⟨h0, _⟩ | ⟨h1, _⟩
    · dsimp at hkl; have := hall_lo u; omega
    · dsimp at h0; omega
    · dsimp at h1; omega

private lemma cliqueTwisted_zero_mem_or_one_mem {n : ℕ} (hn : 3 ≤ n)
    (c : (cliqueTwistedCover n).Coloring) :
    (∀ u : Fin n, (c u).1 ≠ 1) ∨ (∀ u : Fin n, (c u).1 ≠ 0) := by
  obtain ⟨i, _, _, ⟨hi0, _⟩ | ⟨hi1, _⟩⟩ := cliqueTwisted_exists_two_zero_or_one hn c
  · exact Or.inl fun u hu ↦ cliqueTwisted_not_both_zero_one c (by omega) hi0 hu
  · exact Or.inr fun u hu ↦ cliqueTwisted_not_both_zero_one c (by omega) hu hi1

private lemma cliqueTwisted_reach_const0_aux {n : ℕ} (hn : 3 ≤ n) :
    ∀ (m : ℕ) (c : (cliqueTwistedCover n).Coloring),
      (∀ u : Fin n, (c u).1 ≠ 1) →
      (Finset.univ.filter fun u : Fin n ↦ (c u).1 ≠ 0).card ≤ m →
      (cliqueTwistedCover n).recoloringGraph.Reachable c (constColoring0 n (by omega))
  | 0, c, hno1, hm => by
    have hc : c = constColoring0 n (by omega) := by
      ext u
      by_contra hne
      have hne0 : (c u).1 ≠ 0 := fun h ↦ hne (by
        have h' : (constColoring0 n (by omega) u).1 = 0 := rfl
        exact h.trans h'.symm)
      have hu : u ∈ Finset.univ.filter fun u : Fin n ↦ (c u).1 ≠ 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne0⟩
      have hpos := Finset.card_pos.mpr ⟨u, hu⟩
      omega
    rw [hc]
  | m + 1, c, hno1, hm => by
    classical
    by_cases hdone : Finset.univ.filter (fun u : Fin n ↦ (c u).1 ≠ 0) = ∅
    · have hc : c = constColoring0 n (by omega) := by
        ext u
        by_contra hne
        have hne0 : (c u).1 ≠ 0 := fun h ↦ hne (by
          have h' : (constColoring0 n (by omega) u).1 = 0 := rfl
          exact h.trans h'.symm)
        have hu : u ∈ Finset.univ.filter fun u : Fin n ↦ (c u).1 ≠ 0 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne0⟩
        rw [hdone] at hu
        exact Finset.notMem_empty u hu
      rw [hc]
    · obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr hdone
      have hvalid : ∀ u : Fin n, (⊤ : SimpleGraph (Fin n)).Adj k u →
          ¬ (cliqueTwistedCover n).graph.Adj ⟨k, ⟨0, by omega⟩⟩ ⟨u, c u⟩ := by
        intro u _ hadj
        rw [cliqueTwistedCover_graph_adj_iff (by omega)] at hadj
        rcases hadj.2 with ⟨h2, _⟩ | ⟨_, hu1⟩ | ⟨h1, _⟩
        · dsimp at h2; omega
        · exact hno1 u hu1
        · dsimp at h1; omega
      let c' := c.recolorVertex k ⟨0, by omega⟩ hvalid
      have hc'_no1 : ∀ u : Fin n, (c' u).1 ≠ 1 := fun u hu ↦ by
        by_cases huk : u = k
        · subst huk
          rw [dp_recolorVertex_self] at hu
          dsimp at hu; omega
        · rw [dp_recolorVertex_of_ne c k ⟨0, by omega⟩ hvalid huk] at hu
          exact hno1 u hu
      have hsub : (Finset.univ.filter fun u : Fin n ↦ (c' u).1 ≠ 0) ⊆
          (Finset.univ.filter fun u : Fin n ↦ (c u).1 ≠ 0).erase k := fun u hu ↦ by
        have hu' := (Finset.mem_filter.mp hu).2
        by_cases huk : u = k
        · subst huk; rw [dp_recolorVertex_self] at hu'; exact absurd rfl hu'
        · refine Finset.mem_erase.mpr ⟨huk, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          rw [dp_recolorVertex_of_ne c k ⟨0, by omega⟩ hvalid huk] at hu'
          exact hu'
      have hcard_lt : (Finset.univ.filter fun u : Fin n ↦ (c' u).1 ≠ 0).card ≤ m := by
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hk] at this
        have hpos := Finset.card_pos.mpr ⟨k, hk⟩
        omega
      exact (recolor_step_dp c k ⟨0, by omega⟩ hvalid).trans
        (cliqueTwisted_reach_const0_aux hn m c' hc'_no1 hcard_lt)

private lemma cliqueTwisted_reach_const1_aux {n : ℕ} (hn : 3 ≤ n) :
    ∀ (m : ℕ) (c : (cliqueTwistedCover n).Coloring),
      (∀ u : Fin n, (c u).1 ≠ 0) →
      (Finset.univ.filter fun u : Fin n ↦ (c u).1 ≠ 1).card ≤ m →
      (cliqueTwistedCover n).recoloringGraph.Reachable c (constColoring1 n (by omega))
  | 0, c, hno0, hm => by
    have hc : c = constColoring1 n (by omega) := by
      ext u
      by_contra hne
      have hne1 : (c u).1 ≠ 1 := fun h ↦ hne (by
        have h' : (constColoring1 n (by omega) u).1 = 1 := rfl
        exact h.trans h'.symm)
      have hu : u ∈ Finset.univ.filter fun u : Fin n ↦ (c u).1 ≠ 1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne1⟩
      have hpos := Finset.card_pos.mpr ⟨u, hu⟩
      omega
    rw [hc]
  | m + 1, c, hno0, hm => by
    classical
    by_cases hdone : Finset.univ.filter (fun u : Fin n ↦ (c u).1 ≠ 1) = ∅
    · have hc : c = constColoring1 n (by omega) := by
        ext u
        by_contra hne
        have hne1 : (c u).1 ≠ 1 := fun h ↦ hne (by
          have h' : (constColoring1 n (by omega) u).1 = 1 := rfl
          exact h.trans h'.symm)
        have hu : u ∈ Finset.univ.filter fun u : Fin n ↦ (c u).1 ≠ 1 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne1⟩
        rw [hdone] at hu
        exact Finset.notMem_empty u hu
      rw [hc]
    · obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr hdone
      have hvalid : ∀ u : Fin n, (⊤ : SimpleGraph (Fin n)).Adj k u →
          ¬ (cliqueTwistedCover n).graph.Adj ⟨k, ⟨1, by omega⟩⟩ ⟨u, c u⟩ := by
        intro u _ hadj
        rw [cliqueTwistedCover_graph_adj_iff (by omega)] at hadj
        rcases hadj.2 with ⟨h2, _⟩ | ⟨h0, _⟩ | ⟨_, hu0⟩
        · dsimp at h2; omega
        · dsimp at h0; omega
        · exact hno0 u hu0
      let c' := c.recolorVertex k ⟨1, by omega⟩ hvalid
      have hc'_no0 : ∀ u : Fin n, (c' u).1 ≠ 0 := fun u hu ↦ by
        by_cases huk : u = k
        · subst huk
          rw [dp_recolorVertex_self] at hu
          dsimp at hu; omega
        · rw [dp_recolorVertex_of_ne c k ⟨1, by omega⟩ hvalid huk] at hu
          exact hno0 u hu
      have hsub : (Finset.univ.filter fun u : Fin n ↦ (c' u).1 ≠ 1) ⊆
          (Finset.univ.filter fun u : Fin n ↦ (c u).1 ≠ 1).erase k := fun u hu ↦ by
        have hu' := (Finset.mem_filter.mp hu).2
        by_cases huk : u = k
        · subst huk; rw [dp_recolorVertex_self] at hu'; exact absurd rfl hu'
        · refine Finset.mem_erase.mpr ⟨huk, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          rw [dp_recolorVertex_of_ne c k ⟨1, by omega⟩ hvalid huk] at hu'
          exact hu'
      have hcard_lt : (Finset.univ.filter fun u : Fin n ↦ (c' u).1 ≠ 1).card ≤ m := by
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hk] at this
        have hpos := Finset.card_pos.mpr ⟨k, hk⟩
        omega
      exact (recolor_step_dp c k ⟨1, by omega⟩ hvalid).trans
        (cliqueTwisted_reach_const1_aux hn m c' hc'_no0 hcard_lt)

private lemma cliqueTwisted_not_adj_invariant {n : ℕ} (hn : 3 ≤ n)
    {c₁ c₂ : (cliqueTwistedCover n).Coloring}
    (hadj : (cliqueTwistedCover n).recoloringGraph.Adj c₁ c₂) :
    (∀ u : Fin n, (c₁ u).1 ≠ 1) ↔ (∀ u : Fin n, (c₂ u).1 ≠ 1) := by
  obtain ⟨_, v, hv⟩ := hadj
  have step : ∀ a b : (cliqueTwistedCover n).Coloring,
      (∀ w, w ≠ v → a w = b w) → (∀ u, (a u).1 ≠ 1) → (∀ u, (b u).1 ≠ 1) := by
    intro a b hab ha1 u hu1
    obtain ⟨i, j, hij, ⟨hi0, hj0⟩ | ⟨hi1, _⟩⟩ := cliqueTwisted_exists_two_zero_or_one hn a
    · have hne0 : ∃ z : Fin n, z ≠ v ∧ (a z).1 = 0 := by
        by_cases hiv : i = v
        · exact ⟨j, hiv ▸ hij.symm, hj0⟩
        · exact ⟨i, hiv, hi0⟩
      obtain ⟨z, hzv, haz0⟩ := hne0
      have hbz0 : (b z).1 = 0 := by rw [← hab z hzv, haz0]
      exact cliqueTwisted_not_both_zero_one b (by omega) hbz0 hu1
    · exact absurd hi1 (ha1 i)
  exact ⟨step c₁ c₂ hv, step c₂ c₁ (fun w hw ↦ (hv w hw).symm)⟩

private lemma cliqueTwisted_not_walk_invariant {n : ℕ} (hn : 3 ≤ n)
    {a b : (cliqueTwistedCover n).Coloring}
    (p : (cliqueTwistedCover n).recoloringGraph.Walk a b) :
    decide (∀ u : Fin n, (a u).1 ≠ 1) = decide (∀ u : Fin n, (b u).1 ≠ 1) := by
  induction p with
  | nil => rfl
  | cons h _ ih => exact (decide_eq_decide.mpr (cliqueTwisted_not_adj_invariant hn h)).trans ih

/-- For `n ≥ 3`, `(cliqueTwistedCover n).recoloringGraph` has two connected components. -/
theorem cliqueTwistedCover_two_components {n : ℕ} (hn : 3 ≤ n) :
    Nat.card (cliqueTwistedCover n).recoloringGraph.ConnectedComponent = 2 := by
  classical
  let q0 :=
    (cliqueTwistedCover n).recoloringGraph.connectedComponentMk (constColoring0 n (by omega))
  let q1 :=
    (cliqueTwistedCover n).recoloringGraph.connectedComponentMk (constColoring1 n (by omega))
  let toBool : (cliqueTwistedCover n).recoloringGraph.ConnectedComponent → Bool :=
    ConnectedComponent.lift (fun c ↦ decide (∀ u : Fin n, (c u).1 ≠ 1)) fun _ _ hab _ ↦
      cliqueTwisted_not_walk_invariant hn hab
  let e : (cliqueTwistedCover n).recoloringGraph.ConnectedComponent ≃ Bool :=
    { toFun := toBool
      invFun := fun b ↦ if b then q0 else q1
      left_inv := fun q ↦ by
        induction q using ConnectedComponent.ind with
        | h c =>
          dsimp [toBool]
          rcases cliqueTwisted_zero_mem_or_one_mem hn c with hno1 | hno0
          · simp only [decide_eq_true_eq.mpr hno1, ↓reduceIte]
            exact (ConnectedComponent.eq.mpr
              (cliqueTwisted_reach_const0_aux hn (Fintype.card (Fin n)) c hno1
                (Finset.card_le_univ _))).symm
          · have hf : ¬ ∀ u : Fin n, (c u).1 ≠ 1 := by
              push Not
              obtain ⟨i, _, _, ⟨hi0, _⟩ | ⟨hi1, _⟩⟩ := cliqueTwisted_exists_two_zero_or_one hn c
              · exact (hno0 i hi0).elim
              · exact ⟨i, hi1⟩
            simp only [decide_eq_false_iff_not.mpr hf, Bool.false_eq_true, ↓reduceIte]
            exact (ConnectedComponent.eq.mpr
              (cliqueTwisted_reach_const1_aux hn (Fintype.card (Fin n)) c hno0
                (Finset.card_le_univ _))).symm
      right_inv := fun b ↦ by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, toBool, q1, ConnectedComponent.lift_mk,
            decide_eq_false_iff_not, not_forall, not_not]
          exact ⟨⟨0, by omega⟩, by dsimp [constColoring1]⟩
        · simp only [↓reduceIte, toBool, q0, ConnectedComponent.lift_mk, decide_eq_true_eq]
          intro u h; dsimp [constColoring0] at h; omega }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

private lemma cliqueTwisted_walk_unfrozen {n : ℕ} (hn : 3 ≤ n)
    {a b : (cliqueTwistedCover n).Coloring}
    (p : (cliqueTwistedCover n).recoloringGraph.Walk a b) :
    (cliqueTwistedCover n).unfrozenRecoloringGraph.Reachable
      ⟨a, cliqueTwistedCover_not_isIsolated hn a⟩
      ⟨b, cliqueTwistedCover_not_isIsolated hn b⟩ := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons x y _ hxy _ ih =>
    exact (Adj.reachable (show (cliqueTwistedCover n).unfrozenRecoloringGraph.Adj
      ⟨x, cliqueTwistedCover_not_isIsolated hn x⟩
      ⟨y, cliqueTwistedCover_not_isIsolated hn y⟩ from hxy)).trans ih

/-- The unfrozen reconfiguration graph `(cliqueTwistedCover n).unfrozenRecoloringGraph` also has
two connected components for `n ≥ 3`. -/
theorem cliqueTwistedCover_unfrozen_two_components {n : ℕ} (hn : 3 ≤ n) :
    Nat.card (cliqueTwistedCover n).unfrozenRecoloringGraph.ConnectedComponent = 2 := by
  let toRec : (cliqueTwistedCover n).unfrozenRecoloringGraph.ConnectedComponent →
      (cliqueTwistedCover n).recoloringGraph.ConnectedComponent :=
    ConnectedComponent.lift
      (fun c ↦ (cliqueTwistedCover n).recoloringGraph.connectedComponentMk c.1)
      fun _ _ hab _ ↦ ConnectedComponent.sound ⟨hab.map ⟨Subtype.val, fun h ↦ h⟩⟩
  let toUnf : (cliqueTwistedCover n).recoloringGraph.ConnectedComponent →
      (cliqueTwistedCover n).unfrozenRecoloringGraph.ConnectedComponent :=
    ConnectedComponent.lift
      (fun c ↦ (cliqueTwistedCover n).unfrozenRecoloringGraph.connectedComponentMk
        ⟨c, cliqueTwistedCover_not_isIsolated hn c⟩)
      fun _ _ hab _ ↦ ConnectedComponent.sound (cliqueTwisted_walk_unfrozen hn hab)
  let e : (cliqueTwistedCover n).unfrozenRecoloringGraph.ConnectedComponent ≃
      (cliqueTwistedCover n).recoloringGraph.ConnectedComponent :=
    { toFun := toRec
      invFun := toUnf
      left_inv := fun q ↦ by
        induction q using ConnectedComponent.ind with
        | h c => rfl
      right_inv := fun q ↦ by
        induction q using ConnectedComponent.ind with
        | h c => rfl }
  rw [Nat.card_congr e, cliqueTwistedCover_two_components hn]

end CliqueExample

/-! ### 3. Example `clique-example-2`: Partially Twisted `K_n` -/

section CliquePartialExample

private def partialTwistPerm (n q : ℕ) (i j : Fin n) : Equiv.Perm (Fin n) :=
  if i.1 < q ∧ j.1 < q then twist01Perm n else Equiv.refl (Fin n)

private lemma partialTwistPerm_symm (n q : ℕ) (i j : Fin n) :
    (partialTwistPerm n q j i).symm = partialTwistPerm n q i j := by
  dsimp [partialTwistPerm]
  by_cases hij : i.1 < q ∧ j.1 < q
  · have hji : j.1 < q ∧ i.1 < q := ⟨hij.2, hij.1⟩
    rw [ite_eq_left hji, ite_eq_left hij, twist01Perm_symm]
  · have hji : ¬ (j.1 < q ∧ i.1 < q) := fun ⟨hj, hi⟩ ↦ hij ⟨hi, hj⟩
    rw [ite_eq_right hji, ite_eq_right hij, Equiv.refl_symm]

/-- Example `clique-example-2` (`arXiv:2505.08020`, lines 1562-1591): `n`-fold correspondence
cover of `K_n` with `0 ↔ 1` twisted inside `{0, ..., q - 1}` (`2 ≤ q < n`) and straight identity
matching elsewhere. -/
def cliquePartialTwistedCover (n q : ℕ) (_hq : q ≤ n) :
    (⊤ : SimpleGraph (Fin n)).DPCover (fun _ ↦ n) :=
  coverOfPerm (⊤ : SimpleGraph (Fin n)) (partialTwistPerm n q)
    fun u v ↦ (partialTwistPerm_symm n q v u).symm

private lemma cliquePartialTwistedCover_graph_adj {n q : ℕ} (hq : q ≤ n) {i j k ℓ : Fin n} :
    (cliquePartialTwistedCover n q hq).graph.Adj ⟨i, k⟩ ⟨j, ℓ⟩ ↔
      coverAdjOfPerm (⊤ : SimpleGraph (Fin n)) (partialTwistPerm n q) ⟨i, k⟩ ⟨j, ℓ⟩ := by
  rfl

private lemma cliquePartialTwistedCover_graph_adj_iff {n q : ℕ} (hq : q ≤ n) (hq2 : 2 ≤ q)
    {i j k ℓ : Fin n} :
    (cliquePartialTwistedCover n q hq).graph.Adj ⟨i, k⟩ ⟨j, ℓ⟩ ↔
      i ≠ j ∧
        ((2 ≤ k.1 ∧ k.1 = ℓ.1) ∨
          (i.1 < q ∧ j.1 < q ∧ ((k.1 = 0 ∧ ℓ.1 = 1) ∨ (k.1 = 1 ∧ ℓ.1 = 0))) ∨
          (¬ (i.1 < q ∧ j.1 < q) ∧ k.1 = ℓ.1)) := by
  have hn : 2 ≤ n := by omega
  rw [cliquePartialTwistedCover_graph_adj]
  change (⊤ : SimpleGraph (Fin n)).Adj i j ∧ partialTwistPerm n q i j k = ℓ ↔ _
  rw [top_adj]
  dsimp only [partialTwistPerm]
  split_ifs with hij
  · rw [twist01Perm_apply n hn k]
    constructor
    · rintro ⟨hne, h⟩
      refine ⟨hne, ?_⟩
      split_ifs at h with h0 h1
      · right; left; exact ⟨hij.1, hij.2, Or.inl ⟨h0, congrArg Fin.val h.symm⟩⟩
      · right; left; exact ⟨hij.1, hij.2, Or.inr ⟨h1, congrArg Fin.val h.symm⟩⟩
      · left; exact ⟨by omega, congrArg Fin.val h⟩
    · rintro ⟨hne, (⟨h2, hkl⟩ | ⟨_, _, ⟨hk0, hl1⟩ | ⟨hk1, hl0⟩⟩ | ⟨hnot, _⟩)⟩
      · have h0 : k.1 ≠ 0 := by omega
        have h1 : k.1 ≠ 1 := by omega
        exact ⟨hne, by simp only [h0, h1, ↓reduceIte]; exact Fin.ext hkl⟩
      · exact ⟨hne, by simp only [hk0, ↓reduceIte]; exact Fin.ext hl1.symm⟩
      · exact ⟨hne, by simp only [hk1, Nat.one_ne_zero, ↓reduceIte]; exact Fin.ext hl0.symm⟩
      · exact (hnot hij).elim
  · constructor
    · rintro ⟨hne, h⟩
      refine ⟨hne, ?_⟩
      by_cases h2 : 2 ≤ k.1
      · left; exact ⟨h2, congrArg Fin.val h⟩
      · right; right; exact ⟨hij, congrArg Fin.val h⟩
    · rintro ⟨hne, (⟨_, hkl⟩ | ⟨hi, hj, _⟩ | ⟨_, hkl⟩)⟩
      · exact ⟨hne, Fin.ext hkl⟩
      · exact (hij ⟨hi, hj⟩).elim
      · exact ⟨hne, Fin.ext hkl⟩

private lemma cliquePartial_no_outside_ge2 {n q : ℕ} {hq : q ≤ n} (hq2 : 2 ≤ q)
    (c : (cliquePartialTwistedCover n q hq).Coloring) {i j : Fin n} (hij : i ≠ j)
    (h2 : 2 ≤ (c i).1) : (c i).1 ≠ (c j).1 := fun heq ↦
  c.valid hij ((cliquePartialTwistedCover_graph_adj_iff hq hq2).mpr ⟨hij, Or.inl ⟨h2, heq⟩⟩)

private lemma cliquePartial_zero_one_disjoint_Kq {n q : ℕ} {hq : q ≤ n} (hq2 : 2 ≤ q)
    (c : (cliquePartialTwistedCover n q hq).Coloring) {i j : Fin n}
    (hiq : i.1 < q) (hjq : j.1 < q) (hi0 : (c i).1 = 0) (hj1 : (c j).1 = 1) : False := by
  have hij : i ≠ j := fun h ↦ by subst h; omega
  exact c.valid hij
    ((cliquePartialTwistedCover_graph_adj_iff hq hq2).mpr
      ⟨hij, Or.inr (Or.inl ⟨hiq, hjq, Or.inl ⟨hi0, hj1⟩⟩)⟩)

private lemma cliquePartial_all_distinct_if_ge2_Kq {n q : ℕ} {hq : q ≤ n} (hq2 : 2 ≤ q)
    (c : (cliquePartialTwistedCover n q hq).Coloring)
    (hall : ∀ j : Fin n, j.1 < q → 2 ≤ (c j).1) : Function.Injective c := by
  intro u v hcv
  by_contra huv
  by_cases h2u : 2 ≤ (c u).1
  · exact cliquePartial_no_outside_ge2 hq2 c huv h2u (congrArg Fin.val hcv)
  · have huq : ¬ u.1 < q := fun hu ↦ h2u (hall u hu)
    exact c.valid huv ((cliquePartialTwistedCover_graph_adj_iff hq hq2).mpr
      ⟨huv, Or.inr (Or.inr ⟨fun h ↦ huq h.1, congrArg Fin.val hcv⟩)⟩)

private lemma cliquePartial_zero_or_one_recolor {n q : ℕ} {hq : q ≤ n} (hq2 : 2 ≤ q) (hqn : q < n)
    (c : (cliquePartialTwistedCover n q hq).Coloring)
    {j : Fin n} (hjq : j.1 < q) (hj2 : (c j).1 < 2) :
    ¬ (cliquePartialTwistedCover n q hq).recoloringGraph.IsIsolated c := by
  classical
  rw [DPCover.isIsolated_recoloringGraph_iff]
  push Not
  obtain ⟨j', hj'q, hj'j⟩ : ∃ j' : Fin n, j'.1 < q ∧ j' ≠ j := by
    by_cases hj0 : j.1 = 0
    · exact ⟨⟨1, by omega⟩, by dsimp; omega, fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, by dsimp; omega, fun h ↦ hj0 (congrArg Fin.val h).symm⟩
  -- Define unified helper for same-val case (`b = 0` or `b = 1`)
  have same_case : ∀ b : ℕ, b < 2 → (c j).1 = b → (c j').1 = b →
      ∃ v a, a ≠ c v ∧ ∀ u : Fin n, (⊤ : SimpleGraph (Fin n)).Adj v u →
        ¬ (cliquePartialTwistedCover n q hq).graph.Adj ⟨v, a⟩ ⟨u, c u⟩ := by
    intro b hb hjb hj'b
    let usedGe2 := (Finset.univ.filter fun u : Fin n ↦ 2 ≤ (c u).1).image (fun u ↦ (c u).1)
    by_cases hfull : usedGe2.card < n - 2
    · obtain ⟨k, hkI, hknot⟩ : ∃ k ∈ Finset.Ico 2 n, k ∉ usedGe2 := by
        by_contra hn_ex
        push Not at hn_ex
        have := Finset.card_le_card (Finset.subset_iff.mpr hn_ex)
        rw [Nat.card_Ico] at this
        omega
      have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hkI).1
      have hkn : k < n := (Finset.mem_Ico.mp hkI).2
      refine ⟨j, ⟨k, hkn⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, ?_⟩
      intro u _ hadj
      rw [cliquePartialTwistedCover_graph_adj_iff hq hq2] at hadj
      rcases hadj.2 with ⟨_, hkl⟩ | ⟨_, _, ⟨h0, _⟩ | ⟨h1, _⟩⟩ | ⟨_, hkl⟩
      · exact hknot (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by dsimp at hkl; omega⟩, by dsimp at hkl; exact hkl.symm⟩)
      · dsimp at h0; omega
      · dsimp at h1; omega
      · exact hknot (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by dsimp at hkl; omega⟩, by dsimp at hkl; exact hkl.symm⟩)
    · have hge2_count : n - 2 ≤ (Finset.univ.filter fun u : Fin n ↦ 2 ≤ (c u).1).card := by
        calc n - 2 ≤ usedGe2.card := by omega
          _ ≤ _ := Finset.card_image_le
      have hdisj_j : j ∉ Finset.univ.filter fun u : Fin n ↦ 2 ≤ (c u).1 := by simp [hjb]; omega
      have hdisj_j' : j' ∉ Finset.univ.filter fun u : Fin n ↦ 2 ≤ (c u).1 := by
        simp [hj'b]; omega
      have hsub_ge2 : Finset.univ.filter (fun u : Fin n ↦ 2 ≤ (c u).1) ⊆
          (Finset.univ.erase j).erase j' := fun u hu ↦
        Finset.mem_erase.mpr ⟨fun h ↦ hdisj_j' (h ▸ hu),
          Finset.mem_erase.mpr ⟨fun h ↦ hdisj_j (h ▸ hu), Finset.mem_univ _⟩⟩
      have hcard_er : ((Finset.univ.erase j).erase j').card = n - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj'j, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
        omega
      have heq_ge2 := Finset.eq_of_subset_of_card_le hsub_ge2 (by omega)
      have hno_other : ∀ u : Fin n, (c u).1 ≠ 1 - b := fun u hu_eq ↦ by
        have hu_mem : u ∈ (Finset.univ.erase j).erase j' :=
          Finset.mem_erase.mpr ⟨fun h ↦ by rw [h, hj'b] at hu_eq; omega,
            Finset.mem_erase.mpr ⟨fun h ↦ by rw [h, hjb] at hu_eq; omega, Finset.mem_univ _⟩⟩
        have hu2 := (Finset.mem_filter.mp (heq_ge2 ▸ hu_mem)).2
        omega
      refine ⟨⟨q, hqn⟩, ⟨1 - b, by omega⟩, fun h ↦ by
          have := hno_other ⟨q, hqn⟩; exact this (congrArg Fin.val h).symm, ?_⟩
      intro u _ hadj
      rw [cliquePartialTwistedCover_graph_adj_iff hq hq2] at hadj
      rcases hadj.2 with ⟨h2, _⟩ | ⟨hq_lt, _⟩ | ⟨_, hkl⟩
      · dsimp at h2; omega
      · dsimp at hq_lt; omega
      · exact hno_other u (by dsimp at hkl; exact hkl.symm)
  rcases (by omega : (c j).1 = 0 ∨ (c j).1 = 1) with hj0 | hj1
  · by_cases hj'0 : (c j').1 = 0
    · exact same_case 0 (by omega) hj0 hj'0
    · refine ⟨j', ⟨0, by omega⟩, fun h ↦ hj'0 (congrArg Fin.val h).symm, ?_⟩
      intro u _ hadj
      rw [cliquePartialTwistedCover_graph_adj_iff hq hq2] at hadj
      rcases hadj.2 with ⟨h2, _⟩ | ⟨_, huq, ⟨_, hu1⟩ | ⟨h1, _⟩⟩ | ⟨hnot, hkl⟩
      · dsimp at h2; omega
      · exact cliquePartial_zero_one_disjoint_Kq hq2 c hjq huq hj0 hu1
      · dsimp at h1; omega
      · have hu_ge : ¬ u.1 < q := fun huq ↦ hnot ⟨hj'q, huq⟩
        have huj : u ≠ j := fun h ↦ hu_ge (h ▸ hjq)
        exact c.valid huj ((cliquePartialTwistedCover_graph_adj_iff hq hq2).mpr
          ⟨huj, Or.inr (Or.inr ⟨fun h ↦ hu_ge h.1, by dsimp at hkl; rw [hj0, hkl]⟩)⟩)
  · by_cases hj'1 : (c j').1 = 1
    · exact same_case 1 (by omega) hj1 hj'1
    · refine ⟨j', ⟨1, by omega⟩, fun h ↦ hj'1 (congrArg Fin.val h).symm, ?_⟩
      intro u _ hadj
      rw [cliquePartialTwistedCover_graph_adj_iff hq hq2] at hadj
      rcases hadj.2 with ⟨h2, _⟩ | ⟨_, huq, ⟨h0, _⟩ | ⟨_, hu0⟩⟩ | ⟨hnot, hkl⟩
      · dsimp at h2; omega
      · dsimp at h0; omega
      · exact cliquePartial_zero_one_disjoint_Kq hq2 c huq hjq hu0 hj1
      · have hu_ge : ¬ u.1 < q := fun huq ↦ hnot ⟨hj'q, huq⟩
        have huj : u ≠ j := fun h ↦ hu_ge (h ▸ hjq)
        exact c.valid huj ((cliquePartialTwistedCover_graph_adj_iff hq hq2).mpr
          ⟨huj, Or.inr (Or.inr ⟨fun h ↦ hu_ge h.1, by dsimp at hkl; rw [hj1, hkl]⟩)⟩)

private lemma cliquePartial_isIsolated_iff {n q : ℕ} {hq : q ≤ n} (hq2 : 2 ≤ q) (hqn : q < n)
    (c : (cliquePartialTwistedCover n q hq).Coloring) :
    (cliquePartialTwistedCover n q hq).recoloringGraph.IsIsolated c ↔
      ∀ j : Fin n, j.1 < q → 2 ≤ (c j).1 := by
  classical
  constructor
  · intro hiso
    by_contra hnot
    push Not at hnot
    obtain ⟨j, hjq, hj2⟩ := hnot
    exact cliquePartial_zero_or_one_recolor hq2 hqn c hjq hj2 hiso
  · intro hall
    rw [DPCover.isIsolated_recoloringGraph_iff]
    intro v a hne
    have hinj : Function.Injective c := cliquePartial_all_distinct_if_ge2_Kq hq2 c hall
    have hsurj : Function.Surjective c := Finite.injective_iff_surjective.mp hinj
    obtain ⟨u, hcu⟩ := hsurj a
    have huv : v ≠ u := fun h ↦ hne (by rw [← hcu, h])
    refine ⟨u, huv, (cliquePartialTwistedCover_graph_adj_iff hq hq2).mpr ⟨huv, ?_⟩⟩
    by_cases h2 : 2 ≤ a.1
    · exact Or.inl ⟨h2, congrArg Fin.val hcu.symm⟩
    · have huq : ¬ u.1 < q := fun hu ↦ h2 (hcu ▸ hall u hu)
      exact Or.inr (Or.inr ⟨fun h ↦ huq h.2, congrArg Fin.val hcu.symm⟩)

private lemma cliquePartial_zero_or_one_Kq {n q : ℕ} {hq : q ≤ n} (hq2 : 2 ≤ q) (hqn : q < n)
    {c : (cliquePartialTwistedCover n q hq).Coloring}
    (hunf : ¬ (cliquePartialTwistedCover n q hq).recoloringGraph.IsIsolated c) :
    ((∃ j : Fin n, j.1 < q ∧ (c j).1 = 0) ∧ ∀ j : Fin n, j.1 < q → (c j).1 ≠ 1) ∨
      ((∃ j : Fin n, j.1 < q ∧ (c j).1 = 1) ∧ ∀ j : Fin n, j.1 < q → (c j).1 ≠ 0) := by
  have hnot := (cliquePartial_isIsolated_iff hq2 hqn c).not.mp hunf
  push Not at hnot
  obtain ⟨j, hjq, hj2⟩ := hnot
  rcases (by omega : (c j).1 = 0 ∨ (c j).1 = 1) with hj0 | hj1
  · exact Or.inl ⟨⟨j, hjq, hj0⟩, fun u huq h1 ↦
      cliquePartial_zero_one_disjoint_Kq hq2 c hjq huq hj0 h1⟩
  · exact Or.inr ⟨⟨j, hjq, hj1⟩, fun u huq h0 ↦
      cliquePartial_zero_one_disjoint_Kq hq2 c huq hjq h0 hj1⟩

private def cliquePartialCanon (n q b : ℕ) (hq : q ≤ n) (hq2 : 2 ≤ q) (hb : b < 2) :
    (cliquePartialTwistedCover n q hq).Coloring where
  toFun v := if v.1 < q then ⟨b, by omega⟩ else ⟨v.1, v.isLt⟩
  valid {u v} huv hadj := by
    rw [cliquePartialTwistedCover_graph_adj_iff hq hq2] at hadj
    rcases hadj.2 with ⟨h2, hkl⟩ | ⟨_, _, ⟨h0, h1⟩ | ⟨h1, h0⟩⟩ | ⟨hnot, hkl⟩
    · by_cases hu : u.1 < q <;> by_cases hv : v.1 < q
      · simp [hu] at h2; omega
      · simp [hu] at h2; omega
      · simp [hu, hv] at hkl; omega
      · simp only [hu, hv, ↓reduceIte] at hkl; exact huv (Fin.ext hkl)
    · by_cases hu : u.1 < q <;> by_cases hv : v.1 < q <;> simp [hu, hv] at h0 h1 <;> omega
    · by_cases hu : u.1 < q <;> by_cases hv : v.1 < q <;> simp [hu, hv] at h0 h1 <;> omega
    · by_cases hu : u.1 < q <;> by_cases hv : v.1 < q
      · exact hnot ⟨hu, hv⟩
      · simp [hu, hv] at hkl; omega
      · simp [hu, hv] at hkl; omega
      · simp only [hu, hv, ↓reduceIte] at hkl; exact huv (Fin.ext hkl)

private lemma cliquePartial_b_lt_outside {n q b : ℕ} {hq : q ≤ n} (hq2 : 2 ≤ q) (_hb : b < 2)
    (c : (cliquePartialTwistedCover n q hq).Coloring)
    (hex : ∃ j : Fin n, j.1 < q ∧ (c j).1 = b)
    {u : Fin n} (hu : ¬ u.1 < q) : (c u).1 ≠ b := by
  obtain ⟨j, hjq, hjb⟩ := hex
  intro hub
  have hju : j ≠ u := fun h ↦ hu (h ▸ hjq)
  exact c.valid hju ((cliquePartialTwistedCover_graph_adj_iff hq hq2).mpr
    ⟨hju, Or.inr (Or.inr ⟨fun h ↦ hu h.2, by rw [hjb, hub]⟩)⟩)

private lemma cliquePartial_A0_adj_invariant {n q : ℕ} {hq : q ≤ n} (hq2 : 2 ≤ q) (hqn : q < n)
    {c₁ c₂ : (cliquePartialTwistedCover n q hq).Coloring}
    (hadj : (cliquePartialTwistedCover n q hq).recoloringGraph.Adj c₁ c₂) :
    (∃ j : Fin n, j.1 < q ∧ (c₁ j).1 = 0) ↔
      (∃ j : Fin n, j.1 < q ∧ (c₂ j).1 = 0) := by
  obtain ⟨hne, v, hv⟩ := hadj
  have step : ∀ a b : (cliquePartialTwistedCover n q hq).Coloring,
      a ≠ b → (∀ w, w ≠ v → a w = b w) →
      (∃ j : Fin n, j.1 < q ∧ (a j).1 = 0) →
      (∃ j : Fin n, j.1 < q ∧ (b j).1 = 0) := by
    intro a b hab heq ⟨j, hjq, hj0⟩
    by_cases hjv : j = v
    · have ha_unf : ¬ (cliquePartialTwistedCover n q hq).recoloringGraph.IsIsolated a :=
        fun hiso ↦ hiso b ⟨hab, v, heq⟩
      have ha_A0 : ∀ u : Fin n, u.1 < q → (a u).1 ≠ 1 :=
        (cliquePartial_zero_or_one_Kq hq2 hqn ha_unf).resolve_right
          (fun ⟨_, hu⟩ ↦ hu j hjq hj0) |>.2
      have hb_not_iso : ¬ (cliquePartialTwistedCover n q hq).recoloringGraph.IsIsolated b :=
        fun hiso ↦ hiso a ⟨hab.symm, v, fun w hw ↦ (heq w hw).symm⟩
      rcases cliquePartial_zero_or_one_Kq hq2 hqn hb_not_iso with ⟨hex0, _⟩ | ⟨⟨u, huq, hu1⟩, _⟩
      · exact hex0
      · exfalso
        by_cases huv : u = v
        · subst huv
          have hno1 : ∀ w : Fin n, w ≠ j → (a w).1 ≠ 1 := fun w hwj hw1 ↦ by
            by_cases hwq : w.1 < q
            · exact ha_A0 w hwq hw1
            · exact cliquePartial_b_lt_outside hq2 (by omega) b ⟨u, huq, hu1⟩ hwq
                (by rw [← heq w (hjv ▸ hwj)]; exact hw1)
          have hno01 : ∀ w : Fin n, w ≠ j → 2 ≤ (a w).1 := fun w hwj ↦ by
            by_contra hlt2
            rcases (by omega : (a w).1 = 0 ∨ (a w).1 = 1) with hw0 | hw1
            · by_cases hwq : w.1 < q
              · have hbw0 : (b w).1 = 0 := by rw [← heq w (hjv ▸ hwj)]; exact hw0
                exact cliquePartial_zero_one_disjoint_Kq hq2 b hwq huq hbw0 hu1
              · exact cliquePartial_b_lt_outside hq2 (by omega) a ⟨j, hjq, hj0⟩ hwq hw0
            · exact hno1 w hwj hw1
          have hinj : Set.InjOn (fun w : Fin n ↦ (a w).1) (Finset.univ.erase j) := by
            intro w₁ hw₁ w₂ hw₂ hweq
            by_contra hne12
            exact cliquePartial_no_outside_ge2 hq2 a hne12
              (hno01 w₁ (Finset.mem_erase.mp hw₁).1) hweq
          have himg : (Finset.univ.erase j).image (fun w : Fin n ↦ (a w).1) ⊆
              Finset.Ico 2 n := fun x hx ↦ by
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
            exact Finset.mem_Ico.mpr ⟨hno01 w (Finset.mem_erase.mp hw).1, (a w).isLt⟩
          have hle := Finset.card_le_card himg
          rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_fin, Nat.card_Ico] at hle
          omega
        · exact ha_A0 u huq (by rw [heq u huv]; exact hu1)
    · exact ⟨j, hjq, by rw [← heq j hjv, hj0]⟩
  exact ⟨step c₁ c₂ hne hv, step c₂ c₁ hne.symm (fun w hw ↦ (hv w hw).symm)⟩

private lemma cliquePartial_reach_canon {n q b : ℕ} {hq : q ≤ n} (hq2 : 2 ≤ q) (hqn : q < n)
    (hb : b < 2) (c : (cliquePartialTwistedCover n q hq).Coloring)
    (hex : ∃ j : Fin n, j.1 < q ∧ (c j).1 = b) :
    (cliquePartialTwistedCover n q hq).recoloringGraph.Reachable c
      (cliquePartialCanon n q b hq hq2 hb) := by
  classical
  have phase1 : ∀ (m : ℕ) (d : (cliquePartialTwistedCover n q hq).Coloring),
      (∃ j : Fin n, j.1 < q ∧ (d j).1 = b) →
      (Finset.univ.filter fun j : Fin n ↦ j.1 < q ∧ (d j).1 ≠ b).card ≤ m →
      ∃ d₁ : (cliquePartialTwistedCover n q hq).Coloring,
        (cliquePartialTwistedCover n q hq).recoloringGraph.Reachable d d₁ ∧
        ∀ j : Fin n, j.1 < q → (d₁ j).1 = b := by
    intro m
    induction m with
    | zero =>
      intro d hd hm
      refine ⟨d, Reachable.refl _, fun j hjq ↦ by
        by_contra hne
        have hj : j ∈ Finset.univ.filter fun x : Fin n ↦ x.1 < q ∧ (d x).1 ≠ b :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjq, hne⟩
        have hpos := Finset.card_pos.mpr ⟨j, hj⟩
        omega⟩
    | succ m ih =>
      intro d hd hm
      by_cases hdone : Finset.univ.filter (fun j : Fin n ↦ j.1 < q ∧ (d j).1 ≠ b) = ∅
      · refine ⟨d, Reachable.refl _, fun j hjq ↦ by
          by_contra hne
          exact Finset.notMem_empty j (hdone ▸ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hjq, hne⟩)⟩
      · obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr hdone
        have hkq : k.1 < q := (Finset.mem_filter.mp hk).2.1
        have hvalid : ∀ u : Fin n, (⊤ : SimpleGraph (Fin n)).Adj k u →
            ¬ (cliquePartialTwistedCover n q hq).graph.Adj ⟨k, ⟨b, by omega⟩⟩ ⟨u, d u⟩ := by
          intro u _ hadj
          rw [cliquePartialTwistedCover_graph_adj_iff hq hq2] at hadj
          rcases hadj.2 with ⟨h2, _⟩ | ⟨_, huq, ⟨h0, hu1⟩ | ⟨h1, hu0⟩⟩ | ⟨hnot, hkl⟩
          · dsimp at h2; omega
          · obtain ⟨i, hiq, hib⟩ := hd
            exact cliquePartial_zero_one_disjoint_Kq hq2 d hiq huq (by dsimp at h0; omega) hu1
          · obtain ⟨i, hiq, hib⟩ := hd
            exact cliquePartial_zero_one_disjoint_Kq hq2 d huq hiq hu0 (by dsimp at h1; omega)
          · have hu_out : ¬ u.1 < q := fun huq ↦ hnot ⟨hkq, huq⟩
            exact cliquePartial_b_lt_outside hq2 hb d hd hu_out (by
              dsimp at hkl; exact hkl.symm)
        let d' := d.recolorVertex k ⟨b, by omega⟩ hvalid
        have hsub : Finset.univ.filter (fun j : Fin n ↦ j.1 < q ∧ (d' j).1 ≠ b) ⊆
            (Finset.univ.filter fun j : Fin n ↦ j.1 < q ∧ (d j).1 ≠ b).erase k := fun u hu ↦ by
          have hu' := (Finset.mem_filter.mp hu).2
          by_cases huk : u = k
          · subst huk; rw [dp_recolorVertex_self] at hu'; exact absurd rfl hu'.2
          · refine Finset.mem_erase.mpr ⟨huk, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hu'.1, ?_⟩⟩
            rw [dp_recolorVertex_of_ne d k ⟨b, by omega⟩ hvalid huk] at hu'
            exact hu'.2
        have hcard_lt : (Finset.univ.filter fun j : Fin n ↦ j.1 < q ∧ (d' j).1 ≠ b).card ≤ m := by
          have := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hk] at this
          have hpos := Finset.card_pos.mpr ⟨k, hk⟩
          omega
        obtain ⟨d₁, hreach₁, hd₁⟩ := ih d'
          ⟨k, hkq, by rw [dp_recolorVertex_self]⟩ hcard_lt
        exact ⟨d₁, (recolor_step_dp d k ⟨b, by omega⟩ hvalid).trans hreach₁, hd₁⟩
  obtain ⟨c₁, hreach₁, hc₁_Kq⟩ := phase1 (Fintype.card (Fin n)) c hex (Finset.card_le_univ _)
  let W : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ ¬ u.1 < q
  have hW_card : W.card = n - q := by
    let e : ↥W ≃ Fin (n - q) :=
      { toFun := fun u ↦ ⟨u.1.1 - q, by have := (Finset.mem_filter.mp u.2).2; omega⟩
        invFun := fun i ↦ ⟨⟨i.1 + q, by omega⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
        left_inv := fun ⟨u, hu⟩ ↦ by
          apply Subtype.ext; apply Fin.ext
          have := (Finset.mem_filter.mp hu).2; dsimp; omega
        right_inv := fun i ↦ by apply Fin.ext; dsimp; omega }
    rw [← Fintype.card_coe W, Fintype.card_congr e, Fintype.card_fin]
  let tgt : Fin n → Fin n := fun u ↦ if u.1 < q then ⟨b, by omega⟩ else ⟨u.1, u.isLt⟩
  have hcanon_eq : ∀ u : Fin n, (cliquePartialCanon n q b hq hq2 hb) u = tgt u := fun _ ↦ rfl
  have phase2 : ∀ (m : ℕ) (d : (cliquePartialTwistedCover n q hq).Coloring),
      (∀ j : Fin n, j.1 < q → (d j).1 = b) →
      (W.filter fun u : Fin n ↦ d u ≠ tgt u).card ≤ m →
      (cliquePartialTwistedCover n q hq).recoloringGraph.Reachable d
        (cliquePartialCanon n q b hq hq2 hb) := by
    intro m
    induction m with
    | zero =>
      intro d hd hm
      have heq : d = cliquePartialCanon n q b hq hq2 hb := by
        ext u
        by_cases huq : u.1 < q
        · simp [cliquePartialCanon, huq, hd u huq]
        · by_contra hne
          have hne_t : d u ≠ tgt u := fun he ↦ hne (by
            have ht : (tgt u).1 = (cliquePartialCanon n q b hq hq2 hb u).1 :=
              congrArg Fin.val (hcanon_eq u).symm
            exact (congrArg Fin.val he).trans ht)
          have hmem : u ∈ W.filter fun x ↦ d x ≠ tgt x :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huq⟩, hne_t⟩
          have hpos := Finset.card_pos.mpr ⟨u, hmem⟩
          omega
      exact heq ▸ Reachable.refl _
    | succ m ih =>
      intro d hd hm
      by_cases hdone : W.filter (fun u : Fin n ↦ d u ≠ tgt u) = ∅
      · have heq : d = cliquePartialCanon n q b hq hq2 hb := by
          ext u
          by_cases huq : u.1 < q
          · simp [cliquePartialCanon, huq, hd u huq]
          · by_contra hne
            have hne_t : d u ≠ tgt u := fun he ↦ hne (by
              have ht : (tgt u).1 = (cliquePartialCanon n q b hq hq2 hb u).1 :=
                congrArg Fin.val (hcanon_eq u).symm
              exact (congrArg Fin.val he).trans ht)
            have hmem : u ∈ W.filter fun x ↦ d x ≠ tgt x :=
              Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huq⟩, hne_t⟩
            rw [hdone] at hmem
            exact Finset.notMem_empty u hmem
        exact heq ▸ Reachable.refl _
      · have hsink_or : (∃ u ∈ W, d u ≠ tgt u ∧ ∀ w : Fin n, ¬ w.1 < q → d w ≠ tgt u) ∨
            (∀ u ∈ W, d u ≠ tgt u → ∃ w : Fin n, ¬ w.1 < q ∧ d w = tgt u) := by
          by_cases h : ∃ u ∈ W, d u ≠ tgt u ∧ ∀ w : Fin n, ¬ w.1 < q → d w ≠ tgt u
          · exact Or.inl h
          · push Not at h
            exact Or.inr fun u hu hne ↦ by
              obtain ⟨w, hw1, hw2⟩ := h u hu hne
              exact ⟨w, by omega, hw2⟩
        have hd_out_inj : Set.InjOn d (W : Set (Fin n)) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
          by_contra hne
          have hu₁q : ¬ u₁.1 < q := (Finset.mem_filter.mp hu₁).2
          exact d.valid hne ((cliquePartialTwistedCover_graph_adj_iff hq hq2).mpr
            ⟨hne, Or.inr (Or.inr ⟨fun h ↦ hu₁q h.1, congrArg Fin.val heq⟩)⟩)
        rcases hsink_or with ⟨u, huW, hune, hfree⟩ | hnosink
        · have huq : ¬ u.1 < q := (Finset.mem_filter.mp huW).2
          have htu2 : 2 ≤ (tgt u).1 := by simp only [tgt, huq, ↓reduceIte]; omega
          have hvalid : ∀ w : Fin n, (⊤ : SimpleGraph (Fin n)).Adj u w →
              ¬ (cliquePartialTwistedCover n q hq).graph.Adj ⟨u, tgt u⟩ ⟨w, d w⟩ := by
            intro w _ hadj
            rw [cliquePartialTwistedCover_graph_adj_iff hq hq2] at hadj
            rcases hadj.2 with ⟨_, hkl⟩ | ⟨huq', _⟩ | ⟨_, hkl⟩
            · by_cases hwq : w.1 < q
              · have := hd w hwq; omega
              · exact hfree w hwq (Fin.ext hkl.symm)
            · exact huq huq'
            · by_cases hwq : w.1 < q
              · have := hd w hwq; omega
              · exact hfree w hwq (Fin.ext hkl.symm)
          let d' := d.recolorVertex u (tgt u) hvalid
          have hd' : ∀ j : Fin n, j.1 < q → (d' j).1 = b := fun j hjq ↦ by
            have hju : j ≠ u := fun h ↦ huq (h ▸ hjq)
            rw [dp_recolorVertex_of_ne d u (tgt u) hvalid hju]
            exact hd j hjq
          have hsub : W.filter (fun x : Fin n ↦ d' x ≠ tgt x) ⊆
              (W.filter fun x : Fin n ↦ d x ≠ tgt x).erase u := fun x hx ↦ by
            rw [Finset.mem_filter] at hx
            by_cases hxu : x = u
            · subst hxu; rw [dp_recolorVertex_self] at hx; exact absurd rfl hx.2
            · refine Finset.mem_erase.mpr ⟨hxu, Finset.mem_filter.mpr ⟨hx.1, ?_⟩⟩
              rw [dp_recolorVertex_of_ne d u (tgt u) hvalid hxu] at hx
              exact hx.2
          have hcard_lt : (W.filter fun x : Fin n ↦ d' x ≠ tgt x).card ≤ m := by
            have hu_mem : u ∈ W.filter fun x : Fin n ↦ d x ≠ tgt x :=
              Finset.mem_filter.mpr ⟨huW, hune⟩
            have := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hu_mem] at this
            have hpos := Finset.card_pos.mpr ⟨u, hu_mem⟩
            omega
          exact (recolor_step_dp d u (tgt u) hvalid).trans (ih d' hd' hcard_lt)
        · obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hdone
          have huW := (Finset.mem_filter.mp hu).1
          have hune := (Finset.mem_filter.mp hu).2
          have huq : ¬ u.1 < q := (Finset.mem_filter.mp huW).2
          let usedW : Finset ℕ := W.image fun w ↦ (d w).1
          have husedW_card : usedW.card = W.card :=
            Finset.card_image_of_injOn fun w₁ hw₁ w₂ hw₂ h ↦ hd_out_inj hw₁ hw₂ (Fin.ext h)
          let availFin : Finset ℕ := (Finset.range n).erase b
          have havail_card : availFin.card = n - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
          have hspare : ∃ k ∈ availFin, k ∉ usedW := by
            by_contra hn_ex
            push Not at hn_ex
            have := Finset.card_le_card (Finset.subset_iff.mpr hn_ex)
            rw [havail_card, husedW_card, hW_card] at this
            omega
          obtain ⟨k, hkI, hknot⟩ := hspare
          have hk_neb : k ≠ b := (Finset.mem_erase.mp hkI).1
          have hkn : k < n := Finset.mem_range.mp (Finset.mem_erase.mp hkI).2
          let U := W.filter fun x : Fin n ↦ d x ≠ tgt x
          have himg_eq : U.image tgt = U.image d := by
            refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_
            · obtain ⟨x, hxU, rfl⟩ := Finset.mem_image.mp hy
              obtain ⟨w, hw_notq, hw_eq⟩ := hnosink x (Finset.mem_filter.mp hxU).1
                (Finset.mem_filter.mp hxU).2
              have hwW : w ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_notq⟩
              have hwU : w ∈ U := by
                refine Finset.mem_filter.mpr ⟨hwW, fun hwt ↦ ?_⟩
                have hxw : x = w := by
                  have hx_notq : ¬ x.1 < q := (Finset.mem_filter.mp (Finset.mem_filter.mp hxU).1).2
                  have : (tgt x).1 = (tgt w).1 := congrArg Fin.val (hw_eq.symm.trans hwt)
                  simp only [tgt, hx_notq, hw_notq, ↓reduceIte] at this
                  exact Fin.ext this
                exact (Finset.mem_filter.mp hxU).2 (hxw ▸ hw_eq)
              exact Finset.mem_image.mpr ⟨w, hwU, hw_eq⟩
            · have hinj_tgt : Set.InjOn tgt (U : Set (Fin n)) := fun x₁ hx₁ x₂ hx₂ h ↦ by
                have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).1).2
                have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₂).1).2
                have hv := congrArg Fin.val h
                simp only [tgt, h1, h2, ↓reduceIte] at hv
                exact Fin.ext hv
              rw [Finset.card_image_of_injOn (hd_out_inj.mono fun x hx ↦
                  (Finset.mem_filter.mp hx).1),
                Finset.card_image_of_injOn hinj_tgt]
          have hdu_mem : d u ∈ U.image tgt := himg_eq ▸ Finset.mem_image.mpr ⟨u, hu, rfl⟩
          obtain ⟨w, hwU, hwt⟩ := Finset.mem_image.mp hdu_mem
          have hwW : w ∈ W := (Finset.mem_filter.mp hwU).1
          have hwq : ¬ w.1 < q := (Finset.mem_filter.mp hwW).2
          have hvalid1 : ∀ z : Fin n, (⊤ : SimpleGraph (Fin n)).Adj u z →
              ¬ (cliquePartialTwistedCover n q hq).graph.Adj ⟨u, ⟨k, hkn⟩⟩ ⟨z, d z⟩ := by
            intro z _ hadj
            rw [cliquePartialTwistedCover_graph_adj_iff hq hq2] at hadj
            rcases hadj.2 with ⟨_, hkl⟩ | ⟨huq', _⟩ | ⟨_, hkl⟩
            · by_cases hzq : z.1 < q
              · have hdz := hd z hzq; dsimp at hkl; omega
              · exact hknot (Finset.mem_image.mpr ⟨z,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzq⟩, by dsimp at hkl; exact hkl.symm⟩)
            · exact huq huq'
            · by_cases hzq : z.1 < q
              · have hdz := hd z hzq; dsimp at hkl; omega
              · exact hknot (Finset.mem_image.mpr ⟨z,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzq⟩, by dsimp at hkl; exact hkl.symm⟩)
          let d1 := d.recolorVertex u ⟨k, hkn⟩ hvalid1
          have hvalid2 : ∀ z : Fin n, (⊤ : SimpleGraph (Fin n)).Adj w z →
              ¬ (cliquePartialTwistedCover n q hq).graph.Adj ⟨w, tgt w⟩ ⟨z, d1 z⟩ := by
            intro z hwz hadj
            rw [cliquePartialTwistedCover_graph_adj_iff hq hq2] at hadj
            have check_z : d1 z ≠ tgt w := by
              by_cases hzu : z = u
              · subst hzu
                rw [dp_recolorVertex_self]
                intro h
                exact hknot (Finset.mem_image.mpr ⟨z, huW, by
                  have hk' : k = (tgt w).1 := congrArg Fin.val h
                  have hwt' : (tgt w).1 = (d z).1 := congrArg Fin.val hwt
                  exact hwt'.symm.trans hk'.symm⟩)
              · rw [dp_recolorVertex_of_ne d u ⟨k, hkn⟩ hvalid1 hzu]
                intro h
                by_cases hzq : z.1 < q
                · have hdz := hd z hzq
                  have htw : 2 ≤ (tgt w).1 := by simp only [tgt, hwq, ↓reduceIte]; omega
                  have := congrArg Fin.val h
                  omega
                · have hzW : z ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzq⟩
                  exact hzu (hd_out_inj hzW huW (h.trans hwt))
            rcases hadj.2 with ⟨_, hkl⟩ | ⟨hwq', _⟩ | ⟨_, hkl⟩
            · exact check_z (Fin.ext hkl.symm)
            · exact hwq hwq'
            · exact check_z (Fin.ext hkl.symm)
          let d2 := d1.recolorVertex w (tgt w) hvalid2
          have hd2 : ∀ j : Fin n, j.1 < q → (d2 j).1 = b := fun j hjq ↦ by
            have hjw : j ≠ w := fun h ↦ hwq (h ▸ hjq)
            have hju : j ≠ u := fun h ↦ huq (h ▸ hjq)
            rw [dp_recolorVertex_of_ne d1 w (tgt w) hvalid2 hjw,
              dp_recolorVertex_of_ne d u ⟨k, hkn⟩ hvalid1 hju]
            exact hd j hjq
          have hsub : W.filter (fun x : Fin n ↦ d2 x ≠ tgt x) ⊆ U.erase w := by
            intro x hx
            rw [Finset.mem_filter] at hx
            by_cases hxu : x = u
            · refine Finset.mem_erase.mpr ⟨fun hxw ↦ hune ?_, ?_⟩
              · exact (congrArg tgt (hxu.symm.trans hxw)).trans hwt |>.symm
              · rw [hxu]; exact hu
            · refine Finset.mem_erase.mpr ⟨fun hxw ↦ ?_, ?_⟩
              · subst hxw; rw [dp_recolorVertex_self] at hx; exact hx.2 rfl
              · have hxw' : x ≠ w := fun h ↦ by
                  subst h
                  rw [dp_recolorVertex_self] at hx
                  exact hx.2 rfl
                refine Finset.mem_filter.mpr ⟨hx.1, ?_⟩
                rw [dp_recolorVertex_of_ne d1 w (tgt w) hvalid2 hxw',
                  dp_recolorVertex_of_ne d u ⟨k, hkn⟩ hvalid1 hxu] at hx
                exact hx.2
          have hcard_lt : (W.filter fun x : Fin n ↦ d2 x ≠ tgt x).card ≤ m := by
            have hle1 : (W.filter fun x : Fin n ↦ d2 x ≠ tgt x).card ≤ (U.erase w).card :=
              Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hwU] at hle1
            have hpos : 0 < U.card := Finset.card_pos.mpr ⟨w, hwU⟩
            have hU_le : U.card ≤ m + 1 := hm
            omega
          exact ((recolor_step_dp d u ⟨k, hkn⟩ hvalid1).trans
            (recolor_step_dp d1 w (tgt w) hvalid2)).trans (ih d2 hd2 hcard_lt)
  exact hreach₁.trans (phase2 (Fintype.card (Fin n)) c₁ hc₁_Kq (Finset.card_le_univ _))

private lemma cliquePartial_reach_unfrozen {n q : ℕ} {hq : q ≤ n}
    {c₁ c₂ : {c : (cliquePartialTwistedCover n q hq).Coloring //
      ¬ (cliquePartialTwistedCover n q hq).recoloringGraph.IsIsolated c}}
    (hreach : (cliquePartialTwistedCover n q hq).recoloringGraph.Reachable c₁.1 c₂.1) :
    (cliquePartialTwistedCover n q hq).unfrozenRecoloringGraph.Reachable c₁ c₂ := by
  obtain ⟨w⟩ := hreach
  suffices h : ∀ (x y : (cliquePartialTwistedCover n q hq).Coloring)
      (p : (cliquePartialTwistedCover n q hq).recoloringGraph.Walk x y)
      (hx : ¬ (cliquePartialTwistedCover n q hq).recoloringGraph.IsIsolated x)
      (hy : ¬ (cliquePartialTwistedCover n q hq).recoloringGraph.IsIsolated y),
      (cliquePartialTwistedCover n q hq).unfrozenRecoloringGraph.Reachable ⟨x, hx⟩ ⟨y, hy⟩ from
    h c₁.1 c₂.1 w c₁.2 c₂.2
  intro x y p hx hy
  induction p with
  | nil => exact Reachable.refl _
  | @cons x₁ y₁ z₁ hxy hyz ih =>
    have hy₁ : ¬ (cliquePartialTwistedCover n q hq).recoloringGraph.IsIsolated y₁ :=
      fun hiso ↦ hiso x₁ hxy.symm
    exact (Adj.reachable (show (cliquePartialTwistedCover n q hq).unfrozenRecoloringGraph.Adj
      ⟨x₁, hx⟩ ⟨y₁, hy₁⟩ from hxy)).trans (ih hy₁ hy)

private lemma cliquePartial_A0_walk_invariant {n q : ℕ} {hq : q ≤ n} (hq2 : 2 ≤ q) (hqn : q < n)
    {c₁ c₂ : {c : (cliquePartialTwistedCover n q hq).Coloring //
      ¬ (cliquePartialTwistedCover n q hq).recoloringGraph.IsIsolated c}}
    (p : (cliquePartialTwistedCover n q hq).unfrozenRecoloringGraph.Walk c₁ c₂) :
    decide (∃ j : Fin n, j.1 < q ∧ (c₁.1 j).1 = 0) =
      decide (∃ j : Fin n, j.1 < q ∧ (c₂.1 j).1 = 0) := by
  induction p with
  | nil => rfl
  | cons h _ ih =>
    exact (decide_eq_decide.mpr (cliquePartial_A0_adj_invariant hq2 hqn h)).trans ih

/-- Example `clique-example-2` (unfrozen components): for `2 ≤ q < n`,
`(cliquePartialTwistedCover n q hq).unfrozenRecoloringGraph` has exactly two connected components
(neither singleton). -/
theorem cliquePartialTwistedCover_unfrozen_two_components {n q : ℕ} {hq : q ≤ n}
    (hq2 : 2 ≤ q) (hqn : q < n) :
    Nat.card (cliquePartialTwistedCover n q hq).unfrozenRecoloringGraph.ConnectedComponent = 2 := by
  classical
  have hc0_not : ¬ (cliquePartialTwistedCover n q hq).recoloringGraph.IsIsolated
      (cliquePartialCanon n q 0 hq hq2 (by omega)) := by
    rw [cliquePartial_isIsolated_iff hq2 hqn]
    push Not
    exact ⟨⟨0, by omega⟩, by dsimp; omega, by simp [cliquePartialCanon, (by omega : 0 < q)]⟩
  have hc1_not : ¬ (cliquePartialTwistedCover n q hq).recoloringGraph.IsIsolated
      (cliquePartialCanon n q 1 hq hq2 (by omega)) := by
    rw [cliquePartial_isIsolated_iff hq2 hqn]
    push Not
    exact ⟨⟨0, by omega⟩, by dsimp; omega, by simp [cliquePartialCanon, (by omega : 0 < q)]⟩
  let q0 := (cliquePartialTwistedCover n q hq).unfrozenRecoloringGraph.connectedComponentMk
    ⟨cliquePartialCanon n q 0 hq hq2 (by omega), hc0_not⟩
  let q1 := (cliquePartialTwistedCover n q hq).unfrozenRecoloringGraph.connectedComponentMk
    ⟨cliquePartialCanon n q 1 hq hq2 (by omega), hc1_not⟩
  let toBool : (cliquePartialTwistedCover n q hq).unfrozenRecoloringGraph.ConnectedComponent →
      Bool :=
    ConnectedComponent.lift (fun c ↦ decide (∃ j : Fin n, j.1 < q ∧ (c.1 j).1 = 0))
      fun _ _ hadj _ ↦ cliquePartial_A0_walk_invariant hq2 hqn hadj
  let e : (cliquePartialTwistedCover n q hq).unfrozenRecoloringGraph.ConnectedComponent ≃ Bool :=
    { toFun := toBool
      invFun := fun b ↦ if b then q0 else q1
      left_inv := fun comp ↦ by
        induction comp using ConnectedComponent.ind with
        | h c =>
          dsimp [toBool]
          rcases cliquePartial_zero_or_one_Kq hq2 hqn c.2 with ⟨hex0, _⟩ | ⟨hex1, hno0⟩
          · simp only [decide_eq_true_eq.mpr hex0, ↓reduceIte]
            exact (ConnectedComponent.eq.mpr (cliquePartial_reach_unfrozen
              (cliquePartial_reach_canon hq2 hqn (by omega) c.1 hex0))).symm
          · have hf : ¬ ∃ j : Fin n, j.1 < q ∧ (c.1 j).1 = 0 :=
              fun ⟨j, hjq, hj0⟩ ↦ hno0 j hjq hj0
            simp only [decide_eq_false_iff_not.mpr hf, Bool.false_eq_true, ↓reduceIte]
            exact (ConnectedComponent.eq.mpr (cliquePartial_reach_unfrozen
              (cliquePartial_reach_canon hq2 hqn (by omega) c.1 hex1))).symm
      right_inv := fun b ↦ by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, toBool, q1, ConnectedComponent.lift_mk,
            decide_eq_false_iff_not, not_exists, not_and]
          intro j hjq
          simp [cliquePartialCanon, hjq]
        · simp only [↓reduceIte, toBool, q0, ConnectedComponent.lift_mk, decide_eq_true_eq]
          refine ⟨⟨0, by omega⟩, by dsimp; omega, ?_⟩
          dsimp [cliquePartialCanon]
          simp [(by omega : 0 < q)] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Example `clique-example-2` (frozen colourings): whenever `2 ≤ q` and `q + 1 < n`,
`cliquePartialTwistedCover n q hq` admits a frozen colouring (hence an isolated vertex in
`recoloringGraph`). -/
theorem cliquePartialTwistedCover_exists_frozen {n q : ℕ} {hq : q ≤ n}
    (hq2 : 2 ≤ q) (hqn : q + 1 < n) :
    ∃ c : (cliquePartialTwistedCover n q hq).Coloring,
      (cliquePartialTwistedCover n q hq).recoloringGraph.IsIsolated c := by
  let f : Fin n → Fin n := fun v ↦ ⟨(v.1 + 2) % n, Nat.mod_lt _ (by omega)⟩
  have hinj : Function.Injective f := fun u v h ↦ by
    have hv := congrArg Fin.val h
    dsimp [f] at hv
    by_cases hu : u.1 + 2 < n <;> by_cases hv' : v.1 + 2 < n
    · rw [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv'] at hv; exact Fin.ext (by omega)
    · rw [Nat.mod_eq_of_lt hu, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hv'] at hv
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv
      exact Fin.ext (by omega)
  let c : (cliquePartialTwistedCover n q hq).Coloring :=
    { toFun := f
      valid := fun {u v} huv hadj ↦ by
        rw [cliquePartialTwistedCover_graph_adj_iff hq hq2] at hadj
        rcases hadj.2 with ⟨_, hkl⟩ | ⟨huq, _, ⟨h0, _⟩ | ⟨h1, _⟩⟩ | ⟨_, hkl⟩
        · exact huv (hinj (Fin.ext hkl))
        · have hge2 : 2 ≤ (f u).1 := by dsimp [f]; rw [Nat.mod_eq_of_lt (by omega)]; omega
          omega
        · have hge2 : 2 ≤ (f u).1 := by dsimp [f]; rw [Nat.mod_eq_of_lt (by omega)]; omega
          omega
        · exact huv (hinj (Fin.ext hkl)) }
  refine ⟨c, (cliquePartial_isIsolated_iff hq2 (by omega) c).mpr fun j hjq ↦ ?_⟩
  change 2 ≤ (j.1 + 2) % n
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

end CliquePartialExample

end Papers.arxiv_2505_08020
