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

public import Papers.arxiv_2502_15982.GraphOperations
public import Papers.arxiv_2502_15982.RestrictedHardness

import Papers.arxiv_2502_15982.PolyHelpers
import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Complexity and Inapproximability of the Hunting Number (`arXiv:2502.15982`, Section 4.2)

Formalizes Section 4.2 of the paper:
- Proposition 4.2 (`pro:loop`, Figure 3 / `reduc2.pdf`, `Claim*`): Karp reduction from
  `restrictedHuntingLanguage` to `digraphHuntingLanguage` via `prop42Digraph`;
- Theorem 4.3 (`th:main`): unconditional NP-hardness of `bipartiteHuntingLanguage` and
  `simpleHuntingLanguage` via `bipartiteLift`;
- Theorem 4.4 (`th:add`): NP-hardness of additively approximating `h(G)` within `O(n^(1 - ε))`
  (both one-sided upper bound and two-sided absolute error, for all or bipartite graphs);
- Theorem 4.5: NP-hardness of computing `h(G)` when `n - h(G) = O(n^ε)` or `h(G) = O(n^ε)`.
-/

public section

namespace Papers.arxiv_2502_15982

open Computability

/-! ### Section 1: Proposition 4.2 Construction (`prop42Digraph`) and `Claim*` -/

/-- Vertex type `V ⊔ A ⊔ B ⊔ C` (`|A| = n - k`, `|B| = k`, `|C| = 2k`) for Proposition 4.2. -/
abbrev Prop42Vertex (V : Type*) (k : ℕ) : Type _ :=
  V ⊕ Fin (Nat.card V - k) ⊕ Fin k ⊕ Fin (2 * k)

/-- Digraph `H` from Proposition 4.2 (`pro:loop`, Figure `reduc2.pdf`): `G` on `V`, looped cliques
`K^\circ` on `A`, `B`, `C`, `A` fully connected to `B`, `C`, and `S`, and `B` fully connected
to `V` and `A`. -/
def prop42Digraph {V : Type*} (G : SimpleGraph V) (S : Set V) (k : ℕ) :
    Digraph (Prop42Vertex V k) where
  Adj x y := match x, y with
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr (.inl _) => u ∈ S
    | .inr (.inl _), .inl v => v ∈ S
    | .inl _, .inr (.inr (.inl _)) => True
    | .inr (.inr (.inl _)), .inl _ => True
    | .inr (.inl _), .inr (.inl _) => True
    | .inr (.inl _), .inr (.inr (.inl _)) => True
    | .inr (.inr (.inl _)), .inr (.inl _) => True
    | .inr (.inl _), .inr (.inr (.inr _)) => True
    | .inr (.inr (.inr _)), .inr (.inl _) => True
    | .inr (.inr (.inl _)), .inr (.inr (.inl _)) => True
    | .inr (.inr (.inr _)), .inr (.inr (.inr _)) => True
    | _, _ => False

private def prop42InV {V : Type*} {k : ℕ} (v : V) : Prop42Vertex V k := .inl v
private def prop42VPart {V : Type*} (k : ℕ) : Set (Prop42Vertex V k) :=
  {x | ∃ v, x = .inl v}
private def prop42APart {V : Type*} (k : ℕ) : Set (Prop42Vertex V k) :=
  {x | ∃ a, x = .inr (.inl a)}
private def prop42BPart {V : Type*} (k : ℕ) : Set (Prop42Vertex V k) :=
  {x | ∃ b, x = .inr (.inr (.inl b))}
private def prop42CPart {V : Type*} (k : ℕ) : Set (Prop42Vertex V k) :=
  {x | ∃ c, x = .inr (.inr (.inr c))}

@[simp] lemma prop42Digraph_adj_inl_inl {V : Type*} (G : SimpleGraph V) (S : Set V) (k : ℕ)
    (u v : V) : (prop42Digraph G S k).Adj (.inl u) (.inl v) ↔ G.Adj u v := by rfl

@[simp] lemma prop42Digraph_adj_inl_a {V : Type*} (G : SimpleGraph V) (S : Set V) (k : ℕ)
    (u : V) (a : Fin (Nat.card V - k)) :
    (prop42Digraph G S k).Adj (.inl u) (.inr (.inl a)) ↔ u ∈ S := by rfl

@[simp] lemma prop42Digraph_adj_a_inl {V : Type*} (G : SimpleGraph V) (S : Set V) (k : ℕ)
    (a : Fin (Nat.card V - k)) (v : V) :
    (prop42Digraph G S k).Adj (.inr (.inl a)) (.inl v) ↔ v ∈ S := by rfl

@[simp] lemma prop42Digraph_adj_inl_b {V : Type*} (G : SimpleGraph V) (S : Set V) (k : ℕ)
    (u : V) (b : Fin k) : (prop42Digraph G S k).Adj (.inl u) (.inr (.inr (.inl b))) := trivial

@[simp] lemma prop42Digraph_adj_b_inl {V : Type*} (G : SimpleGraph V) (S : Set V) (k : ℕ)
    (b : Fin k) (v : V) : (prop42Digraph G S k).Adj (.inr (.inr (.inl b))) (.inl v) := trivial

@[simp] lemma prop42Digraph_adj_inl_c {V : Type*} (G : SimpleGraph V) (S : Set V) (k : ℕ)
    (u : V) (c : Fin (2 * k)) :
    ¬ (prop42Digraph G S k).Adj (.inl u) (.inr (.inr (.inr c))) := not_false

@[simp] lemma prop42Digraph_adj_c_inl {V : Type*} (G : SimpleGraph V) (S : Set V) (k : ℕ)
    (c : Fin (2 * k)) (v : V) :
    ¬ (prop42Digraph G S k).Adj (.inr (.inr (.inr c))) (.inl v) := not_false

@[simp] lemma prop42Digraph_adj_a_a {V : Type*} (G : SimpleGraph V) (S : Set V) (k : ℕ)
    (a₁ a₂ : Fin (Nat.card V - k)) :
    (prop42Digraph G S k).Adj (.inr (.inl a₁)) (.inr (.inl a₂)) := trivial

@[simp] lemma prop42Digraph_adj_a_b {V : Type*} (G : SimpleGraph V) (S : Set V) (k : ℕ)
    (a : Fin (Nat.card V - k)) (b : Fin k) :
    (prop42Digraph G S k).Adj (.inr (.inl a)) (.inr (.inr (.inl b))) := trivial

@[simp] lemma prop42Digraph_adj_b_a {V : Type*} (G : SimpleGraph V) (S : Set V) (k : ℕ)
    (b : Fin k) (a : Fin (Nat.card V - k)) :
    (prop42Digraph G S k).Adj (.inr (.inr (.inl b))) (.inr (.inl a)) := trivial

@[simp] lemma prop42Digraph_adj_a_c {V : Type*} (G : SimpleGraph V) (S : Set V) (k : ℕ)
    (a : Fin (Nat.card V - k)) (c : Fin (2 * k)) :
    (prop42Digraph G S k).Adj (.inr (.inl a)) (.inr (.inr (.inr c))) := trivial

@[simp] lemma prop42Digraph_adj_c_a {V : Type*} (G : SimpleGraph V) (S : Set V) (k : ℕ)
    (c : Fin (2 * k)) (a : Fin (Nat.card V - k)) :
    (prop42Digraph G S k).Adj (.inr (.inr (.inr c))) (.inr (.inl a)) := trivial

@[simp] lemma prop42Digraph_adj_b_b {V : Type*} (G : SimpleGraph V) (S : Set V) (k : ℕ)
    (b₁ b₂ : Fin k) :
    (prop42Digraph G S k).Adj (.inr (.inr (.inl b₁))) (.inr (.inr (.inl b₂))) := trivial

@[simp] lemma prop42Digraph_adj_b_c {V : Type*} (G : SimpleGraph V) (S : Set V) (k : ℕ)
    (b : Fin k) (c : Fin (2 * k)) :
    ¬ (prop42Digraph G S k).Adj (.inr (.inr (.inl b))) (.inr (.inr (.inr c))) := not_false

@[simp] lemma prop42Digraph_adj_c_b {V : Type*} (G : SimpleGraph V) (S : Set V) (k : ℕ)
    (c : Fin (2 * k)) (b : Fin k) :
    ¬ (prop42Digraph G S k).Adj (.inr (.inr (.inr c))) (.inr (.inr (.inl b))) := not_false

@[simp] lemma prop42Digraph_adj_c_c {V : Type*} (G : SimpleGraph V) (S : Set V) (k : ℕ)
    (c₁ c₂ : Fin (2 * k)) :
    (prop42Digraph G S k).Adj (.inr (.inr (.inr c₁))) (.inr (.inr (.inr c₂))) := trivial

/-- `prop42Digraph G S k` is symmetric for every simple graph `G`, subset `S`, and `k`. -/
lemma prop42Digraph_isSymmetric {V : Type*} (G : SimpleGraph V) (S : Set V) (k : ℕ) :
    (prop42Digraph G S k).IsSymmetric := by
  rintro (u | a | b | c) (v | a' | b' | c') h <;> simp_all [G.adj_comm]

/-- When `1 ≤ k` and `k ≤ S.ncard`, `prop42Digraph G S k` has no isolated vertices (every vertex
has a distinct neighbor). -/
lemma prop42Digraph_no_isolated {V : Type*} (G : SimpleGraph V) (S : Set V)
    {k : ℕ} (hk1 : 1 ≤ k) (hkS : k ≤ S.ncard) (x : Prop42Vertex V k) :
    ∃ y : Prop42Vertex V k, y ≠ x ∧ (prop42Digraph G S k).Adj x y := by
  have hS_ne : S.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨v₀, _⟩ := hS_ne
  let b₀ : Fin k := ⟨0, hk1⟩
  rcases x with u | a | b | c
  · exact ⟨.inr (.inr (.inl b₀)), by simp, trivial⟩
  · exact ⟨.inr (.inr (.inl b₀)), by simp, trivial⟩
  · exact ⟨.inl v₀, by simp, trivial⟩
  · let c' : Fin (2 * k) := ⟨if c.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
    have hc' : c' ≠ c := by
      intro h; have := congrArg Fin.val h; dsimp [c'] at this; split_ifs at this <;> omega
    exact ⟨.inr (.inr (.inr c')), fun h ↦ hc' (by simpa using h), trivial⟩

private lemma prop42_parts_ncard {V : Type*} [Finite V] {k : ℕ} (hkV : k ≤ Nat.card V) :
    (prop42VPart (V := V) k).ncard = Nat.card V ∧
    (prop42APart (V := V) k).ncard = Nat.card V - k ∧
    (prop42BPart (V := V) k).ncard = k ∧
    (prop42CPart (V := V) k).ncard = 2 * k ∧
    (prop42APart (V := V) k ∪ prop42BPart (V := V) k).ncard = Nat.card V ∧
    (prop42APart (V := V) k ∪ prop42CPart (V := V) k).ncard = Nat.card V + k := by
  have hV : prop42VPart (V := V) k = Set.range prop42InV := by
    ext x; rcases x with u | a | b | c <;> simp [prop42VPart, prop42InV]
  have hA : prop42APart (V := V) k =
      Set.range (fun a : Fin (Nat.card V - k) ↦ (.inr (.inl a) : Prop42Vertex V k)) := by
    ext x; rcases x with u | a | b | c <;> simp [prop42APart]
  have hB : prop42BPart (V := V) k =
      Set.range (fun b : Fin k ↦ (.inr (.inr (.inl b)) : Prop42Vertex V k)) := by
    ext x; rcases x with u | a | b | c <;> simp [prop42BPart]
  have hC : prop42CPart (V := V) k =
      Set.range (fun c : Fin (2 * k) ↦ (.inr (.inr (.inr c)) : Prop42Vertex V k)) := by
    ext x; rcases x with u | a | b | c <;> simp [prop42CPart]
  have hnV : (prop42VPart (V := V) k).ncard = Nat.card V := by
    rw [hV, Set.ncard_range_of_injective (fun _ _ h ↦ by injection h)]
  have hnA : (prop42APart (V := V) k).ncard = Nat.card V - k := by
    rw [hA, Set.ncard_range_of_injective (fun _ _ h ↦ by cases h; rfl), Nat.card_fin]
  have hnB : (prop42BPart (V := V) k).ncard = k := by
    rw [hB, Set.ncard_range_of_injective (fun _ _ h ↦ by cases h; rfl), Nat.card_fin]
  have hnC : (prop42CPart (V := V) k).ncard = 2 * k := by
    rw [hC, Set.ncard_range_of_injective (fun _ _ h ↦ by cases h; rfl), Nat.card_fin]
  have hAB : Disjoint (prop42APart (V := V) k) (prop42BPart (V := V) k) :=
    Set.disjoint_left.mpr fun x ⟨_, ha⟩ ⟨_, hb⟩ ↦ by cases ha.symm.trans hb
  have hAC : Disjoint (prop42APart (V := V) k) (prop42CPart (V := V) k) :=
    Set.disjoint_left.mpr fun x ⟨_, ha⟩ ⟨_, hc⟩ ↦ by cases ha.symm.trans hc
  refine ⟨hnV, hnA, hnB, hnC, ?_, ?_⟩
  · rw [Set.ncard_union_eq hAB (Set.toFinite _) (Set.toFinite _), hnA, hnB]; omega
  · rw [Set.ncard_union_eq hAC (Set.toFinite _) (Set.toFinite _), hnA, hnC]; omega

/-- Lower bound for Proposition 4.2: `A ∪ C` induces `K^\circ_{n+k}`, so `n + k ≤ h(H)`. -/
theorem natCard_add_le_huntingNumber_prop42Digraph {V : Type*} [Finite V]
    (G : SimpleGraph V) (S : Set V) {k : ℕ} (hkV : k ≤ Nat.card V) :
    Nat.card V + k ≤ huntingNumber (prop42Digraph G S k) := by
  have hAC_card := (prop42_parts_ncard (V := V) hkV).2.2.2.2.2
  rcases Nat.eq_zero_or_pos (Nat.card V + k) with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  · suffices (Nat.card V + k - 1) + 1 ≤ huntingNumber (prop42Digraph G S k) by omega
    refine le_huntingNumber_of_exists_escapeWalk _ fun W hW ↦ ?_
    have hW' := strategyUses_iff.mp hW
    have hex : ∀ t : ℕ, ∃ x ∈ prop42APart (V := V) k ∪ prop42CPart (V := V) k, x ∉ W t :=
      fun t ↦ by
        by_contra hnone; push Not at hnone
        have hle := (Set.ncard_le_ncard hnone (hW' t).1).trans (hW' t).2
        omega
    choose v hv_mem hvW using hex
    refine ⟨v, isEscapeWalk_iff.mpr ⟨Set.mem_univ _, hvW, fun t ↦ ?_⟩⟩
    rcases hv_mem t with ⟨a₁, h1⟩ | ⟨c₁, h1⟩ <;> rcases hv_mem (t + 1) with ⟨a₂, h2⟩ | ⟨c₂, h2⟩ <;>
      rw [h1, h2] <;> trivial

private lemma prop42_forward {V : Type*} [Finite V] {G : SimpleGraph V} {S : Set V} {k : ℕ}
    (hkV : k ≤ Nat.card V) (hle : restrictedHuntingNumber G.toDigraph S ≤ k) :
    huntingNumber (prop42Digraph G S k) ≤ Nat.card V + k := by
  obtain ⟨hnV, hnA, hnB, hnC, _, _⟩ := prop42_parts_ncard (V := V) hkV
  obtain ⟨W', hW', hwin'⟩ := (restrictedHuntingNumber_le_iff G.toDigraph S k).mp hle
  obtain ⟨p, hp⟩ := isWinningStrategy_iff.mp hwin'
  have hW'_spec := strategyUses_iff.mp hW'
  let D := prop42Digraph G S k
  let W : ℕ → Set (Prop42Vertex V k) := fun t ↦
    if t = 0 then prop42VPart k ∪ prop42BPart k
    else if t ≤ p + 1 then (prop42InV '' W' (t - 1)) ∪ prop42APart k ∪ prop42BPart k
    else if t = p + 2 then prop42APart k ∪ prop42CPart k
    else ∅
  rw [huntingNumber_le_iff]
  refine ⟨W, strategyUses_of_finite.mpr fun t ↦ ?_, isWinningStrategy_iff.mpr ⟨p + 2, ?_⟩⟩
  · have hV_disj : Disjoint (prop42VPart (V := V) k) (prop42BPart k) :=
      Set.disjoint_left.mpr fun _ ⟨_, hv⟩ ⟨_, hb⟩ ↦ by cases hv.symm.trans hb
    have hAC_disj : Disjoint (prop42APart (V := V) k) (prop42CPart k) :=
      Set.disjoint_left.mpr fun _ ⟨_, ha⟩ ⟨_, hc⟩ ↦ by cases ha.symm.trans hc
    by_cases ht0 : t = 0
    · dsimp only [W]; rw [ite_eq_left_iff.mpr (fun h ↦ (h ht0).elim)]
      rw [Set.ncard_union_eq hV_disj (Set.toFinite _) (Set.toFinite _), hnV, hnB]
    · by_cases ht1 : t ≤ p + 1
      · dsimp only [W]
        rw [ite_eq_right_iff.mpr (fun h ↦ (ht0 h).elim), ite_eq_left_iff.mpr (fun h ↦ (h ht1).elim)]
        have h1 := Set.ncard_union_le (prop42InV '' W' (t - 1) ∪ prop42APart k) (prop42BPart k)
        have h2 := Set.ncard_union_le (prop42InV '' W' (t - 1)) (prop42APart k)
        have hW't := (hW'_spec (t - 1)).2
        have hinj : Function.Injective (prop42InV (V := V) (k := k)) := fun _ _ h ↦ by
          injection h
        rw [Set.ncard_image_of_injective _ hinj] at h2
        omega
      · by_cases ht2 : t = p + 2
        · dsimp only [W]
          rw [ite_eq_right_iff.mpr (fun h ↦ (ht0 h).elim),
            ite_eq_right_iff.mpr (fun h ↦ (ht1 h).elim), ite_eq_left_iff.mpr (fun h ↦ (h ht2).elim)]
          rw [Set.ncard_union_eq hAC_disj (Set.toFinite _) (Set.toFinite _), hnA, hnC]
          omega
        · dsimp only [W]
          rw [ite_eq_right_iff.mpr (fun h ↦ (ht0 h).elim),
            ite_eq_right_iff.mpr (fun h ↦ (ht1 h).elim),
            ite_eq_right_iff.mpr (fun h ↦ (ht2 h).elim)]
          simp
  · have hR0 : rabbitTerritory D Set.univ W 0 ⊆ prop42APart k ∪ prop42CPart k := by
      rintro (u | a | b | c) hu
      · rw [rabbitTerritory_zero] at hu; exfalso; exact hu.2 (Or.inl ⟨u, rfl⟩)
      · exact Or.inl ⟨a, rfl⟩
      · rw [rabbitTerritory_zero] at hu; exfalso; exact hu.2 (Or.inr ⟨b, rfl⟩)
      · exact Or.inr ⟨c, rfl⟩
    have hR_ind : ∀ s ≤ p, rabbitTerritory D Set.univ W (s + 1) ⊆
        (prop42InV '' rabbitTerritory G.toDigraph S W' s) ∪ prop42CPart k := by
      intro s hs; induction s with
      | zero =>
        rintro (v | a | b | c) hv <;> rw [rabbitTerritory_succ] at hv
        · obtain ⟨x, hxR0, hadj⟩ := hv.1
          have hxS : v ∈ S := by
            rcases hR0 hxR0 with ⟨a, rfl⟩ | ⟨c, rfl⟩
            · exact (prop42Digraph_adj_a_inl G S k a v).mp hadj
            · exact False.elim ((prop42Digraph_adj_c_inl G S k c v) hadj)
          refine Or.inl ⟨v, ?_, rfl⟩
          rw [rabbitTerritory_zero]
          refine ⟨hxS, fun hvW ↦ hv.2 ?_⟩
          dsimp only [W]
          rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
          exact Or.inl (Or.inl ⟨v, hvW, rfl⟩)
        · exfalso; apply hv.2
          dsimp only [W]
          rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
          exact Or.inl (Or.inr ⟨a, rfl⟩)
        · exfalso; apply hv.2
          dsimp only [W]
          rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
          exact Or.inr ⟨b, rfl⟩
        · exact Or.inr ⟨c, rfl⟩
      | succ s ih =>
        rintro (v | a | b | c) hv <;> rw [rabbitTerritory_succ] at hv
        · obtain ⟨x, hxR, hadj⟩ := hv.1
          rcases ih (by omega) hxR with ⟨u, huR, rfl⟩ | ⟨c, rfl⟩
          · refine Or.inl ⟨v, ?_, rfl⟩
            rw [rabbitTerritory_succ]
            refine ⟨⟨u, huR, (prop42Digraph_adj_inl_inl G S k u v).mp hadj⟩, fun hvW ↦ hv.2 ?_⟩
            dsimp only [W]
            rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
            rw [show s + 1 + 1 - 1 = s + 1 by omega]
            exact Or.inl (Or.inl ⟨v, hvW, rfl⟩)
          · exact False.elim ((prop42Digraph_adj_c_inl G S k c v) hadj)
        · exfalso; apply hv.2
          dsimp only [W]
          rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
          exact Or.inl (Or.inr ⟨a, rfl⟩)
        · exfalso; apply hv.2
          dsimp only [W]
          rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
          exact Or.inr ⟨b, rfl⟩
        · exact Or.inr ⟨c, rfl⟩
    have hRp1 : rabbitTerritory D Set.univ W (p + 1) ⊆ prop42CPart k := by
      have h := hR_ind p le_rfl
      rwa [hp, Set.image_empty, Set.empty_union] at h
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    rw [show p + 2 = (p + 1) + 1 by omega, rabbitTerritory_succ] at hx
    obtain ⟨y, hyR, hadj⟩ := hx.1
    obtain ⟨c, rfl⟩ := hRp1 hyR
    apply hx.2
    dsimp only [W]
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      ite_eq_left_iff.mpr (by omega)]
    rcases x with v | a | b | c'
    · exact False.elim ((prop42Digraph_adj_c_inl G S k c v) hadj)
    · exact Or.inl ⟨a, rfl⟩
    · exact False.elim ((prop42Digraph_adj_c_b G S k c b) hadj)
    · exact Or.inr ⟨c', rfl⟩

private lemma prop42_ab_subset_of_empty {V : Type*} [Finite V] {G : SimpleGraph V} {S : Set V}
    {k : ℕ} (hkV : k ≤ Nat.card V) {W : ℕ → Set (Prop42Vertex V k)}
    (hW : StrategyUses W (Nat.card V + k)) {t₀ : ℕ}
    (hAB_empty : rabbitTerritory (prop42Digraph G S k) Set.univ W t₀ ∩
      (prop42APart k ∪ prop42BPart k) = ∅)
    (hAB_sub : prop42APart (V := V) k ∪ prop42BPart k ⊆ W t₀) :
    (prop42InV ⁻¹' W t₀).ncard ≤ k ∧
      (prop42CPart (V := V) k ∩ W t₀).ncard ≤ k := by
  have _ := hAB_empty
  have hW_spec := strategyUses_iff.mp hW
  have hinj : Function.Injective (prop42InV (V := V) (k := k)) := fun _ _ h ↦ by injection h
  have hAB_card := (prop42_parts_ncard (V := V) hkV).2.2.2.2.1
  have hdisjV : Disjoint (prop42InV '' (prop42InV ⁻¹' W t₀)) (prop42APart k ∪ prop42BPart k) :=
    Set.disjoint_left.mpr fun _ ⟨_, _, hv⟩ hAB ↦ by
      subst hv
      rcases hAB with ⟨_, ha⟩ | ⟨_, hb⟩
      · simp [prop42InV] at ha
      · simp [prop42InV] at hb
  have hsubV : prop42InV '' (prop42InV ⁻¹' W t₀) ∪ (prop42APart k ∪ prop42BPart k) ⊆ W t₀ :=
    Set.union_subset (fun _ ⟨v, hv, h⟩ ↦ h ▸ hv) hAB_sub
  have hcardV := (Set.ncard_le_ncard hsubV (hW_spec t₀).1).trans (hW_spec t₀).2
  rw [Set.ncard_union_eq hdisjV (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ hinj, hAB_card] at hcardV
  have hdisjC : Disjoint (prop42CPart (V := V) k ∩ W t₀) (prop42APart k ∪ prop42BPart k) :=
    Set.disjoint_left.mpr fun _ ⟨⟨_, hc⟩, _⟩ hAB ↦ by
      subst hc
      rcases hAB with ⟨_, ha⟩ | ⟨_, hb⟩
      · simp at ha
      · simp at hb
  have hsubC : (prop42CPart (V := V) k ∩ W t₀) ∪ (prop42APart k ∪ prop42BPart k) ⊆ W t₀ :=
    Set.union_subset Set.inter_subset_right hAB_sub
  have hcardC := (Set.ncard_le_ncard hsubC (hW_spec t₀).1).trans (hW_spec t₀).2
  rw [Set.ncard_union_eq hdisjC (Set.toFinite _) (Set.toFinite _), hAB_card] at hcardC
  exact ⟨by omega, by omega⟩

private lemma prop42_outImage_ab_of_mem_ab {V : Type*} {G : SimpleGraph V} {S : Set V} {k : ℕ}
    {R : Set (Prop42Vertex V k)} (hR : (R ∩ (prop42APart k ∪ prop42BPart k)).Nonempty) :
    prop42APart (V := V) k ∪ prop42BPart k ⊆ (prop42Digraph G S k).outImage R := by
  intro y hy; obtain ⟨x, hxR, hxAB⟩ := hR; refine ⟨x, hxR, ?_⟩
  rcases hxAB with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;> rcases hy with ⟨a', rfl⟩ | ⟨b', rfl⟩ <;> trivial

private lemma prop42_endless_from_S {V : Type*} [Finite V] {G : SimpleGraph V} {S : Set V}
    {k : ℕ} (hkV : k ≤ Nat.card V) (hk : k < restrictedHuntingNumber G.toDigraph S)
    {W : ℕ → Set (Prop42Vertex V k)} (hW : StrategyUses W (Nat.card V + k))
    {t₀ : ℕ} (hnoAB : ∀ t ≥ t₀, rabbitTerritory (prop42Digraph G S k) Set.univ W t ∩
      (prop42APart k ∪ prop42BPart k) = ∅)
    (hAB_init : prop42APart (V := V) k ∪ prop42BPart k ⊆ W t₀)
    (hinitV : prop42VPart k \ W t₀ ⊆ rabbitTerritory (prop42Digraph G S k) Set.univ W t₀) :
    ∀ s : ℕ, (∀ j ≤ s, (prop42InV ⁻¹' W (t₀ + j)).ncard ≤ k) ∧
      prop42InV '' rabbitTerritory G.toDigraph Set.univ (fun j ↦ prop42InV ⁻¹' W (t₀ + j)) s ⊆
        rabbitTerritory (prop42Digraph G S k) Set.univ W (t₀ + s) ∧
      (rabbitTerritory (prop42Digraph G S k) Set.univ W (t₀ + s) ∩ (prop42InV '' S)).Nonempty := by
  let D := prop42Digraph G S k
  let R := rabbitTerritory D Set.univ W
  let W' : ℕ → Set V := fun j ↦ prop42InV ⁻¹' W (t₀ + j)
  intro s; induction s with
  | zero =>
    have hcard0 := (prop42_ab_subset_of_empty hkV hW (hnoAB t₀ le_rfl) hAB_init).1
    have hsub0 : prop42InV '' rabbitTerritory G.toDigraph Set.univ W' 0 ⊆ R t₀ := by
      rintro _ ⟨v, hv, rfl⟩
      rw [rabbitTerritory_zero] at hv
      exact hinitV ⟨⟨v, rfl⟩, hv.2⟩
    let Wtrunc : ℕ → Set V := fun j ↦ if j = 0 then W' 0 else ∅
    have hWtrunc : StrategyUses Wtrunc k := strategyUses_of_finite.mpr fun j ↦ by
      by_cases hj : j = 0
      · simpa [Wtrunc, hj, W'] using hcard0
      · simp [Wtrunc, hj]
    obtain ⟨v, hvR, hvS⟩ :=
      noDecontamination_of_lt_restrictedHuntingNumber G.isSymmetric_toDigraph S hk Wtrunc hWtrunc 0
    have heq : rabbitTerritory G.toDigraph Set.univ Wtrunc 0 =
        rabbitTerritory G.toDigraph Set.univ W' 0 :=
      rabbitTerritory_eq_of_agree G.toDigraph Set.univ fun j hj ↦ by
        simp [Wtrunc, Nat.le_zero.mp hj]
    rw [heq] at hvR
    refine ⟨fun j hj ↦ ?_, hsub0, ⟨prop42InV v, hsub0 ⟨v, hvR, rfl⟩, ⟨v, hvS, rfl⟩⟩⟩
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    simpa [W'] using hcard0
  | succ s ih =>
    obtain ⟨hcard_le, hsub_s, ⟨x, hxR_s, ⟨v, hvS, rfl⟩⟩⟩ := ih
    have hAB_out : prop42APart (V := V) k ∪ prop42BPart k ⊆ D.outImage (R (t₀ + s)) := by
      intro y hy; refine ⟨prop42InV v, hxR_s, ?_⟩
      rcases hy with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact (prop42Digraph_adj_inl_a G S k v a).mpr hvS
      · exact trivial
    have hAB_sub : prop42APart (V := V) k ∪ prop42BPart k ⊆ W (t₀ + (s + 1)) := by
      intro y hy; by_contra hyW
      have hyR : y ∈ R (t₀ + (s + 1)) := by
        change y ∈ rabbitTerritory D Set.univ W ((t₀ + s) + 1)
        rw [rabbitTerritory_succ]
        exact ⟨hAB_out hy, hyW⟩
      exact (Set.eq_empty_iff_forall_notMem.mp
        (hnoAB (t₀ + (s + 1)) (by omega)) y) ⟨hyR, hy⟩
    have hcard_s1 :=
      (prop42_ab_subset_of_empty hkV hW (hnoAB (t₀ + (s + 1)) (by omega)) hAB_sub).1
    have hsub_s1 : prop42InV '' rabbitTerritory G.toDigraph Set.univ W' (s + 1) ⊆
        R (t₀ + (s + 1)) := by
      rintro _ ⟨w, hw, rfl⟩
      rw [rabbitTerritory_succ] at hw
      rcases hw with ⟨⟨u, huR, hadj⟩, hwW⟩
      change prop42InV w ∈ rabbitTerritory D Set.univ W ((t₀ + s) + 1)
      rw [rabbitTerritory_succ]
      refine ⟨⟨prop42InV u, hsub_s ⟨u, huR, rfl⟩,
        (prop42Digraph_adj_inl_inl G S k u w).mpr hadj⟩, ?_⟩
      rw [Nat.add_assoc]; exact hwW
    have hle_all : ∀ j ≤ s + 1, (W' j).ncard ≤ k := fun j hj ↦ by
      rcases Nat.lt_or_eq_of_le hj with hlt | rfl
      · exact hcard_le j (Nat.lt_succ_iff.mp hlt)
      · exact hcard_s1
    let Wtrunc : ℕ → Set V := fun j ↦ if j ≤ s + 1 then W' j else ∅
    have hWtrunc : StrategyUses Wtrunc k := strategyUses_of_finite.mpr fun j ↦ by
      by_cases hj : j ≤ s + 1
      · simp [Wtrunc, hj, hle_all j hj]
      · simp [Wtrunc, hj]
    obtain ⟨w, hwR, hwS⟩ := noDecontamination_of_lt_restrictedHuntingNumber
      G.isSymmetric_toDigraph S hk Wtrunc hWtrunc (s + 1)
    have heq : rabbitTerritory G.toDigraph Set.univ Wtrunc (s + 1) =
        rabbitTerritory G.toDigraph Set.univ W' (s + 1) :=
      rabbitTerritory_eq_of_agree G.toDigraph Set.univ fun j hj ↦ by simp [Wtrunc, hj]
    rw [heq] at hwR
    exact ⟨hle_all, hsub_s1, ⟨prop42InV w, hsub_s1 ⟨w, hwR, rfl⟩, ⟨w, hwS, rfl⟩⟩⟩

private lemma prop42_backward {V : Type*} [Finite V] {G : SimpleGraph V} {S : Set V} {k : ℕ}
    (hk1 : 1 ≤ k) (hkS : k ≤ S.ncard)
    (hle : huntingNumber (prop42Digraph G S k) ≤ Nat.card V + k) :
    restrictedHuntingNumber G.toDigraph S ≤ k := by
  classical
  have hkV : k ≤ Nat.card V := hkS.trans (by simpa using Set.ncard_le_ncard (Set.subset_univ S))
  by_contra hlt; push Not at hlt
  let D := prop42Digraph G S k
  obtain ⟨W, hW, hwin⟩ := (huntingNumber_le_iff D _).mp hle
  obtain ⟨T, hT⟩ := isWinningStrategy_iff.mp hwin
  let R := rabbitTerritory D Set.univ W
  by_cases hAB : ∃ t, (R t ∩ (prop42APart k ∪ prop42BPart k)).Nonempty
  · let A : Finset ℕ := (Finset.range (T + 1)).filter fun t ↦
      (R t ∩ (prop42APart k ∪ prop42BPart k)).Nonempty
    have hA_ne : A.Nonempty := by
      obtain ⟨t, ht⟩ := hAB
      have ht_lt : t < T := by
        by_contra hge; push Not at hge
        have hemp := rabbitTerritory_empty_of_le hge hT
        rcases ht with ⟨x, hxR, _⟩
        change x ∈ R t at hxR
        rw [show R t = ∅ from hemp] at hxR; exact hxR
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ht⟩⟩
    let δ := A.max' hA_ne
    have hδ_mem := Finset.mem_filter.mp (Finset.max'_mem A hA_ne)
    have hδ_lt : δ < T := by
      by_contra hge; push Not at hge
      have hemp := rabbitTerritory_empty_of_le hge hT
      obtain ⟨x, hxR, _⟩ := hδ_mem.2
      change x ∈ R δ at hxR
      rw [show R δ = ∅ from hemp] at hxR; exact hxR
    have hnoAB : ∀ t ≥ δ + 1, R t ∩ (prop42APart k ∪ prop42BPart k) = ∅ := by
      intro t ht; ext x; simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      have ht_lt : t < T := by
        by_contra hge; push Not at hge
        have hemp := rabbitTerritory_empty_of_le hge hT
        have h1 := hx.1
        change x ∈ R t at h1
        rw [show R t = ∅ from hemp] at h1; exact h1
      have htA : t ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨x, hx⟩⟩
      have hle_max := Finset.le_max' A t htA
      omega
    have hAB_out : prop42APart (V := V) k ∪ prop42BPart k ⊆ D.outImage (R δ) :=
      prop42_outImage_ab_of_mem_ab hδ_mem.2
    have hAB_sub : prop42APart (V := V) k ∪ prop42BPart k ⊆ W (δ + 1) := by
      intro y hy; by_contra hyW
      have hyR : y ∈ R (δ + 1) := by rw [show R (δ + 1) = D.outImage (R δ) \ W (δ + 1) from
        rabbitTerritory_succ _ _ _ _]; exact ⟨hAB_out hy, hyW⟩
      exact (Set.eq_empty_iff_forall_notMem.mp (hnoAB (δ + 1) le_rfl) y) ⟨hyR, hy⟩
    by_cases hB : (R δ ∩ prop42BPart k).Nonempty
    · obtain ⟨_, hxR, b, rfl⟩ := hB
      have hinitV : prop42VPart (V := V) k \ W (δ + 1) ⊆ R (δ + 1) := by
        rintro _ ⟨⟨v, rfl⟩, hvW⟩
        rw [show R (δ + 1) = D.outImage (R δ) \ W (δ + 1) from rabbitTerritory_succ _ _ _ _]
        exact ⟨⟨.inr (.inr (.inl b)), hxR, trivial⟩, hvW⟩
      have hres := (prop42_endless_from_S hkV hlt hW hnoAB hAB_sub hinitV (T - (δ + 1))).2.2
      rw [show δ + 1 + (T - (δ + 1)) = T by omega] at hres
      obtain ⟨x, hxR, _⟩ := hres
      change x ∈ R T at hxR
      rw [show R T = ∅ from hT] at hxR; exact hxR
    · have hA : (R δ ∩ prop42APart k).Nonempty := by
        obtain ⟨x, hxR, hxAB⟩ := hδ_mem.2
        rcases hxAB with ha | hb
        · exact ⟨x, hxR, ha⟩
        · exact False.elim (hB ⟨x, hxR, hb⟩)
      obtain ⟨_, hxR, a, rfl⟩ := hA
      have hC_card := (prop42_parts_ncard (V := V) hkV).2.2.2.1
      have hC0_ne : (R (δ + 1) ∩ prop42CPart k).Nonempty := by
        by_contra hCe; rw [Set.not_nonempty_iff_eq_empty] at hCe
        have hC_sub : prop42CPart (V := V) k ⊆ W (δ + 1) := by
          intro y hy; by_contra hyW
          obtain ⟨c, rfl⟩ := hy
          have hyR : .inr (.inr (.inr c)) ∈ R (δ + 1) := by
            rw [show R (δ + 1) = D.outImage (R δ) \ W (δ + 1) from rabbitTerritory_succ _ _ _ _]
            exact ⟨⟨.inr (.inl a), hxR, trivial⟩, hyW⟩
          exact (Set.eq_empty_iff_forall_notMem.mp hCe _) ⟨hyR, ⟨c, rfl⟩⟩
        have hC_le := (prop42_ab_subset_of_empty hkV hW (hnoAB (δ + 1) le_rfl) hAB_sub).2
        have hsub : prop42CPart (V := V) k ⊆ prop42CPart k ∩ W (δ + 1) :=
          fun y hy ↦ ⟨hy, hC_sub hy⟩
        have hle' := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hC_le
        omega
      let W' : ℕ → Set V := fun j ↦ prop42InV ⁻¹' W (δ + 1 + j)
      have hexV_empty : ∃ s, R (δ + 1 + s) ∩ prop42VPart k = ∅ := by
        refine ⟨T - (δ + 1), ?_⟩
        rw [show δ + 1 + (T - (δ + 1)) = T by omega]
        rw [show R T = ∅ from hT, Set.empty_inter]
      let p := Nat.find hexV_empty
      have hp_empty : R (δ + 1 + p) ∩ prop42VPart k = ∅ := Nat.find_spec hexV_empty
      have h_ind : ∀ s ≤ p, (s < p → (R (δ + 1 + s) ∩ prop42CPart k).Nonempty) ∧
          (∀ j ≤ s, (W' j).ncard ≤ k) ∧
          prop42InV '' rabbitTerritory G.toDigraph S W' s ⊆ R (δ + 1 + s) := by
        intro s hs; induction s with
        | zero =>
          have hcard0 := (prop42_ab_subset_of_empty hkV hW (hnoAB (δ + 1) le_rfl) hAB_sub).1
          have hsub0 : prop42InV '' rabbitTerritory G.toDigraph S W' 0 ⊆ R (δ + 1 + 0) := by
            rintro _ ⟨v, hv, rfl⟩
            rw [rabbitTerritory_zero] at hv
            rw [show δ + 1 + 0 = δ + 1 by omega,
              show R (δ + 1) = D.outImage (R δ) \ W (δ + 1) from rabbitTerritory_succ _ _ _ _]
            exact ⟨⟨.inr (.inl a), hxR, (prop42Digraph_adj_a_inl G S k a v).mpr hv.1⟩,
              by simpa [W'] using hv.2⟩
          refine ⟨fun _ ↦ hC0_ne, fun j hj ↦ ?_, hsub0⟩
          obtain rfl : j = 0 := Nat.le_zero.mp hj
          simpa [W'] using hcard0
        | succ s ih =>
          obtain ⟨ihC, ihCard, ihSub⟩ := ih (by omega)
          have hs_lt : s < p := by omega
          have hV_ne : (R (δ + 1 + s) ∩ prop42VPart k).Nonempty := by
            by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
            exact Nat.find_min hexV_empty hs_lt hemp
          have hC_ne := ihC hs_lt
          obtain ⟨_, hvR, v, rfl⟩ := hV_ne
          obtain ⟨_, hcR, c, rfl⟩ := hC_ne
          have hAB_out' : prop42APart (V := V) k ∪ prop42BPart k ⊆ D.outImage (R (δ + 1 + s)) := by
            intro y hy
            rcases hy with ⟨a', rfl⟩ | ⟨b', rfl⟩
            · exact ⟨.inr (.inr (.inr c)), hcR, trivial⟩
            · exact ⟨.inl v, hvR, trivial⟩
          have hAB_sub' : prop42APart (V := V) k ∪ prop42BPart k ⊆ W (δ + 1 + (s + 1)) := by
            intro y hy; by_contra hyW
            have hyR : y ∈ R (δ + 1 + (s + 1)) := by
              change y ∈ rabbitTerritory D Set.univ W ((δ + 1 + s) + 1)
              rw [rabbitTerritory_succ]
              exact ⟨hAB_out' hy, hyW⟩
            exact (Set.eq_empty_iff_forall_notMem.mp
              (hnoAB (δ + 1 + (s + 1)) (by omega)) y) ⟨hyR, hy⟩
          obtain ⟨hcard_s1, hC_le_s1⟩ :=
            prop42_ab_subset_of_empty hkV hW (hnoAB (δ + 1 + (s + 1)) (by omega)) hAB_sub'
          have hC_ne_s1 : (R (δ + 1 + (s + 1)) ∩ prop42CPart k).Nonempty := by
            by_contra hCe; rw [Set.not_nonempty_iff_eq_empty] at hCe
            have hC_sub : prop42CPart (V := V) k ⊆ W (δ + 1 + (s + 1)) := by
              intro y hy; by_contra hyW
              obtain ⟨c', rfl⟩ := hy
              have hyR : .inr (.inr (.inr c')) ∈ R (δ + 1 + (s + 1)) := by
                change _ ∈ rabbitTerritory D Set.univ W ((δ + 1 + s) + 1)
                rw [rabbitTerritory_succ]
                exact ⟨⟨.inr (.inr (.inr c)), hcR, trivial⟩, hyW⟩
              exact (Set.eq_empty_iff_forall_notMem.mp hCe _) ⟨hyR, ⟨c', rfl⟩⟩
            have hsub : prop42CPart (V := V) k ⊆ prop42CPart k ∩ W (δ + 1 + (s + 1)) :=
              fun y hy ↦ ⟨hy, hC_sub hy⟩
            have hle' := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hC_le_s1
            omega
          have hsub_s1 : prop42InV '' rabbitTerritory G.toDigraph S W' (s + 1) ⊆
              R (δ + 1 + (s + 1)) := by
            rintro _ ⟨w, hw, rfl⟩
            rw [rabbitTerritory_succ] at hw
            rcases hw with ⟨⟨u, huR, hadj⟩, hwW⟩
            change prop42InV w ∈ rabbitTerritory D Set.univ W ((δ + 1 + s) + 1)
            rw [rabbitTerritory_succ]
            refine ⟨⟨prop42InV u, ihSub ⟨u, huR, rfl⟩,
              (prop42Digraph_adj_inl_inl G S k u w).mpr hadj⟩, ?_⟩
            rw [Nat.add_assoc]; exact hwW
          refine ⟨fun _ ↦ hC_ne_s1, fun j hj ↦ ?_, hsub_s1⟩
          rcases Nat.lt_or_eq_of_le hj with hlt' | rfl
          · exact ihCard j (Nat.lt_succ_iff.mp hlt')
          · simpa [W'] using hcard_s1
      obtain ⟨_, hCard_p, hSub_p⟩ := h_ind p le_rfl
      let Wtrunc : ℕ → Set V := fun j ↦ if j ≤ p then W' j else ∅
      have hWtrunc : StrategyUses Wtrunc k := strategyUses_of_finite.mpr fun j ↦ by
        by_cases hj : j ≤ p
        · simp [Wtrunc, hj, hCard_p j hj]
        · simp [Wtrunc, hj]
      have hwin' : IsWinningStrategy G.toDigraph S Wtrunc := isWinningStrategy_iff.mpr ⟨p, by
        ext v; simp only [Set.mem_empty_iff_false, iff_false]
        intro hv
        have heq : rabbitTerritory G.toDigraph S Wtrunc p = rabbitTerritory G.toDigraph S W' p :=
          rabbitTerritory_eq_of_agree G.toDigraph S fun j hj ↦ by simp [Wtrunc, hj]
        rw [heq] at hv
        have hvR := hSub_p ⟨v, hv, rfl⟩
        exact (Set.eq_empty_iff_forall_notMem.mp hp_empty (prop42InV v)) ⟨hvR, ⟨v, rfl⟩⟩⟩
      have hle_G := (restrictedHuntingNumber_le_iff G.toDigraph S k).mpr ⟨Wtrunc, hWtrunc, hwin'⟩
      omega
  · push Not at hAB
    have hnoAB : ∀ t ≥ 0, R t ∩ (prop42APart k ∪ prop42BPart k) = ∅ := fun t _ ↦ hAB t
    have hAB_init : prop42APart (V := V) k ∪ prop42BPart k ⊆ W 0 := fun x hx ↦ by
      by_contra hxW
      have hxR : x ∈ R 0 := by
        rw [show R 0 = Set.univ \ W 0 from rabbitTerritory_zero _ _ _]
        exact ⟨Set.mem_univ _, hxW⟩
      exact (Set.eq_empty_iff_forall_notMem.mp (hnoAB 0 le_rfl) x) ⟨hxR, hx⟩
    have hinitV : prop42VPart (V := V) k \ W 0 ⊆ R 0 := fun x ⟨_, hxW⟩ ↦ by
      rw [show R 0 = Set.univ \ W 0 from rabbitTerritory_zero _ _ _]
      exact ⟨Set.mem_univ _, hxW⟩
    have hres := (prop42_endless_from_S hkV hlt hW hnoAB hAB_init hinitV T).2.2
    rw [zero_add] at hres
    obtain ⟨x, hxR, _⟩ := hres
    change x ∈ R T at hxR
    rw [show R T = ∅ from hT] at hxR; exact hxR

/-- **Proposition 4.2 (`Claim*`)**: for `1 ≤ k ≤ |S|`, `h(H) ≥ n + k`, and `h_S(G) ≤ k` if and
only if `h(H) = n + k` (equivalently `h(H) ≤ n + k`). -/
theorem huntingNumber_prop42Digraph_eq_iff {V : Type*} [Finite V]
    (G : SimpleGraph V) (S : Set V) {k : ℕ} (hk1 : 1 ≤ k) (hkS : k ≤ S.ncard) :
    Nat.card V + k ≤ huntingNumber (prop42Digraph G S k) ∧
      (restrictedHuntingNumber G.toDigraph S ≤ k ↔
        huntingNumber (prop42Digraph G S k) = Nat.card V + k) ∧
      (restrictedHuntingNumber G.toDigraph S ≤ k ↔
        huntingNumber (prop42Digraph G S k) ≤ Nat.card V + k) := by
  have hkV : k ≤ Nat.card V := hkS.trans (by simpa using Set.ncard_le_ncard (Set.subset_univ S))
  have hlb := natCard_add_le_huntingNumber_prop42Digraph G S hkV
  have hiff : restrictedHuntingNumber G.toDigraph S ≤ k ↔
      huntingNumber (prop42Digraph G S k) ≤ Nat.card V + k :=
    ⟨prop42_forward hkV, prop42_backward hk1 hkS⟩
  exact ⟨hlb, ⟨fun h ↦ le_antisymm (hiff.mp h) hlb, fun h ↦ hiff.mpr h.le⟩, hiff⟩

/-! ### Section 2: Polynomial-Time Reduction from Restricted Hunting to Digraph Hunting -/

private def prop42FinNumVerts (n k : ℕ) : ℕ := n + (n - k) + k + 2 * k

private def prop42FinEquiv (n k : ℕ) :
    Prop42Vertex (Fin n) k ≃ Fin (prop42FinNumVerts n k) where
  toFun
    | .inl u => ⟨u.1, by simp [prop42FinNumVerts]; omega⟩
    | .inr (.inl a) => ⟨n + a.1, by
        have ha : a.1 < n - k := by simpa [Nat.card_fin] using a.2
        simp [prop42FinNumVerts]; omega⟩
    | .inr (.inr (.inl b)) => ⟨n + (n - k) + b.1, by simp [prop42FinNumVerts]; omega⟩
    | .inr (.inr (.inr c)) => ⟨n + (n - k) + k + c.1, by simp [prop42FinNumVerts]⟩
  invFun x :=
    if h0 : x.1 < n then .inl ⟨x.1, h0⟩
    else if h1 : x.1 < n + (n - k) then .inr (.inl ⟨x.1 - n, by rw [Nat.card_fin]; omega⟩)
    else if h2 : x.1 < n + (n - k) + k then
      .inr (.inr (.inl ⟨x.1 - (n + (n - k)), by omega⟩))
    else .inr (.inr (.inr ⟨x.1 - (n + (n - k) + k), by
      have hx := x.2; simp [prop42FinNumVerts] at hx; omega⟩))
  left_inv x := by
    rcases x with u | a | b | c
    · simp [u.2]
    · have ha : a.1 < n - k := by simpa [Nat.card_fin] using a.2
      simp only [show ¬ n + a.1 < n by omega, ↓reduceDIte,
        show n + a.1 < n + (n - k) by omega, Nat.add_sub_cancel_left]
    · have hb := b.2
      simp only [show ¬ n + (n - k) + b.1 < n by omega, ↓reduceDIte,
        show ¬ n + (n - k) + b.1 < n + (n - k) by omega,
        show n + (n - k) + b.1 < n + (n - k) + k by omega, Nat.add_sub_cancel_left]
    · have hc := c.2
      simp only [show ¬ n + (n - k) + k + c.1 < n by omega, ↓reduceDIte,
        show ¬ n + (n - k) + k + c.1 < n + (n - k) by omega,
        show ¬ n + (n - k) + k + c.1 < n + (n - k) + k by omega, Nat.add_sub_cancel_left]
  right_inv x := by
    dsimp
    split_ifs <;> apply Fin.ext <;> dsimp <;> omega

/-- Finite-type realization of `prop42Digraph G.2 (restrictedStartSet G S_bits) k`. -/
def prop42FinDigraph (G : SimpleGraph.FinGraph) (S_bits : List Bool) (k : ℕ) :
    FinSymmetricDigraph :=
  ⟨prop42FinNumVerts G.1 k,
   ⟨fun u v ↦ (prop42Digraph G.2 (restrictedStartSet G S_bits) k).Adj
     ((prop42FinEquiv G.1 k).symm u) ((prop42FinEquiv G.1 k).symm v)⟩,
   fun _ _ h ↦ prop42Digraph_isSymmetric G.2 (restrictedStartSet G S_bits) k h⟩

private def prop42FinDigraph_iso (G : SimpleGraph.FinGraph) (S_bits : List Bool) (k : ℕ) :
    (prop42FinDigraph G S_bits k).2.1.Iso (prop42Digraph G.2 (restrictedStartSet G S_bits) k) where
  toEquiv := (prop42FinEquiv G.1 k).symm
  map_rel_iff' := Iff.rfl

private def prop42AdjBit (n k : ℕ) (Gbits Sbits : List Bool) (u v : ℕ) : Bool :=
  let n1 := n + (n - k)
  let n2 := n1 + k
  if u < n then
    if v < n then Gbits.getD (u * n + v) false
    else if v < n1 then Sbits.getD u false
    else decide (v < n2)
  else if u < n1 then
    if v < n then Sbits.getD v false else true
  else if u < n2 then decide (v < n2)
  else (decide (n ≤ v) && decide (v < n1)) || decide (n2 ≤ v)

private lemma prop42FinDigraph_adj_bit (G : SimpleGraph.FinGraph) (S_bits : List Bool) (k : ℕ)
    (u v : Fin (prop42FinDigraph G S_bits k).1) :
    (let _ := Classical.decRel (prop42FinDigraph G S_bits k).2.1.Adj
     decide ((prop42FinDigraph G S_bits k).2.1.Adj u v)) =
      prop42AdjBit G.1 k (SimpleGraph.encodeFinGraph G) S_bits u.1 v.1 := by
  classical
  apply Bool.eq_iff_iff.mpr
  dsimp only [prop42FinDigraph, prop42FinEquiv, Equiv.symm_apply_apply, Equiv.coe_fn_symm_mk,
    prop42AdjBit]
  by_cases hu0 : u.1 < G.1 <;> by_cases hv0 : v.1 < G.1
  · have hge := encodeFinGraph_getD_entry G ⟨u.1, hu0⟩ ⟨v.1, hv0⟩
    simp only [hu0, hv0, ↓reduceDIte, ↓reduceIte, prop42Digraph_adj_inl_inl]
    rw [hge]
  · by_cases hv1 : v.1 < G.1 + (G.1 - k)
    · simp [hu0, hv0, hv1, mem_restrictedStartSet_iff]
    · by_cases hv2 : v.1 < G.1 + (G.1 - k) + k <;> simp [hu0, hv0, hv1, hv2]
  · by_cases hu1 : u.1 < G.1 + (G.1 - k)
    · simp [hu0, hu1, hv0, mem_restrictedStartSet_iff]
    · by_cases hu2 : u.1 < G.1 + (G.1 - k) + k <;> simp [hu0, hu1, hu2, hv0] <;> omega
  · by_cases hu1 : u.1 < G.1 + (G.1 - k) <;> by_cases hv1 : v.1 < G.1 + (G.1 - k)
    · simp [hu0, hv0, hu1, hv1]
    · by_cases hv2 : v.1 < G.1 + (G.1 - k) + k <;> simp [hu0, hv0, hu1, hv1, hv2]
    · by_cases hu2 : u.1 < G.1 + (G.1 - k) + k <;> simp [hu0, hv0, hu1, hu2, hv1] <;> omega
    · by_cases hu2 : u.1 < G.1 + (G.1 - k) + k <;> by_cases hv2 : v.1 < G.1 + (G.1 - k) + k <;>
        simp [hu0, hv0, hu1, hu2, hv1, hv2]; omega

private lemma restrictedHuntingNumber_le_zero_iff {V : Type*} [Finite V]
    (G : SimpleGraph V) (S : Set V) :
    restrictedHuntingNumber G.toDigraph S ≤ 0 ↔ ∀ u ∈ S, ∀ v, ¬ G.Adj u v := by
  constructor
  · intro hle u hu v huv
    obtain ⟨W, hW, hwin⟩ := (restrictedHuntingNumber_le_iff G.toDigraph S 0).mp hle
    have hW0 : ∀ t, W t = ∅ := fun t ↦ by
      have ht := strategyUses_iff.mp hW t
      exact (Set.ncard_eq_zero ht.1).mp (by omega)
    let walk : ℕ → V := fun t ↦ if t % 2 = 0 then u else v
    have hesc : IsEscapeWalk G.toDigraph S W walk := isEscapeWalk_iff.mpr
      ⟨by simpa [walk] using hu, fun t ↦ by simp [hW0 t], fun t ↦ by
        rw [SimpleGraph.toDigraph_adj]
        by_cases hp : t % 2 = 0
        · simp [walk, hp, show (t + 1) % 2 ≠ 0 by omega, huv]
        · simp [walk, hp, show (t + 1) % 2 = 0 by omega, huv.symm]⟩
    exact (not_isWinningStrategy_iff_exists_escapeWalk G.toDigraph S W).mpr ⟨walk, hesc⟩ hwin
  · intro hnone
    rw [restrictedHuntingNumber_le_iff]
    refine ⟨fun _ ↦ ∅, strategyUses_of_finite.mpr fun _ ↦ by simp,
      isWinningStrategy_iff.mpr ⟨1, ?_⟩⟩
    ext v; simp only [rabbitTerritory_succ, rabbitTerritory_zero, Set.sdiff_empty,
      Digraph.mem_outImage_iff, SimpleGraph.toDigraph_adj, Set.mem_empty_iff_false, iff_false]
    rintro ⟨u, hu, huv⟩
    exact hnone u hu v huv

private def yesDigraphInstance : DigraphHuntingInstance :=
  (⟨1, ⊤, fun _ _ _ ↦ trivial⟩, 1)

private def noDigraphInstance : DigraphHuntingInstance :=
  (⟨1, ⊤, fun _ _ _ ↦ trivial⟩, 0)

private lemma yesDigraphInstance_mem : yesDigraphInstance ∈ digraphHuntingLanguage := by
  rw [mem_digraphHuntingLanguage_iff]
  change huntingNumber (⊤ : Digraph (Fin 1)) ≤ 1
  rw [huntingNumber_completeLoopedGraph]

private lemma noDigraphInstance_not_mem : noDigraphInstance ∉ digraphHuntingLanguage := by
  rw [mem_digraphHuntingLanguage_iff]
  change ¬ huntingNumber (⊤ : Digraph (Fin 1)) ≤ 0
  rw [huntingNumber_completeLoopedGraph]; decide

private noncomputable def restrictedHasEdgeInStart (I : RestrictedHuntingInstance) : Bool :=
  (List.range I.1.1.1).any fun u ↦
    I.1.2.getD u false && (List.range I.1.1.1).any fun v ↦
      (SimpleGraph.encodeFinGraph I.1.1).getD (u * I.1.1.1 + v) false

private lemma restrictedHasEdgeInStart_eq_false_iff (I : RestrictedHuntingInstance) :
    restrictedHasEdgeInStart I = false ↔
      ∀ u ∈ restrictedStartSet I.1.1 I.1.2, ∀ v, ¬ I.1.1.2.Adj u v := by
  simp only [restrictedHasEdgeInStart, Bool.eq_false_iff, ne_eq, List.any_eq_true,
    List.mem_range, Bool.and_eq_true, not_exists, not_and]
  constructor
  · intro h u hu v huv
    apply h u.1 u.2 ((mem_restrictedStartSet_iff I.1.1 I.1.2 u).mp hu) v.1 v.2
    rw [encodeFinGraph_getD_entry I.1.1 u v]
    let _ := Classical.decRel I.1.1.2.Adj; exact decide_eq_true huv
  · intro h u hu huS v hv hadj
    rw [encodeFinGraph_getD_entry I.1.1 ⟨u, hu⟩ ⟨v, hv⟩] at hadj
    let _ := Classical.decRel I.1.1.2.Adj
    exact h ⟨u, hu⟩ ((mem_restrictedStartSet_iff I.1.1 I.1.2 ⟨u, hu⟩).mpr huS)
      ⟨v, hv⟩ (of_decide_eq_true hadj)

private def restrictedStartCount (I : RestrictedHuntingInstance) : ℕ :=
  ((List.range I.1.1.1).filter fun u ↦ I.1.2.getD u false).length

private lemma restrictedStartCount_eq (I : RestrictedHuntingInstance) :
    restrictedStartCount I = (restrictedStartSet I.1.1 I.1.2).ncard :=
  count_range_ncard I.1.1.1 (fun u ↦ I.1.2.getD u false) (restrictedStartSet I.1.1 I.1.2)
    fun u ↦ (mem_restrictedStartSet_iff I.1.1 I.1.2 u).symm

/-- Karp reduction (`pro:loop`, Proposition 4.2) from `restrictedHuntingLanguage` to
`digraphHuntingLanguage`: handles `k = 0` via edge-in-`S` check, `k ≥ |S|` via a fixed yes-witness,
and `1 ≤ k < |S|` via `prop42FinDigraph` with budget `n + k`. -/
noncomputable def restrictedToDigraphHunting (I : RestrictedHuntingInstance) :
    DigraphHuntingInstance :=
  if I.2 = 0 then
    if restrictedHasEdgeInStart I then noDigraphInstance else yesDigraphInstance
  else if restrictedStartCount I ≤ I.2 then yesDigraphInstance
  else (prop42FinDigraph I.1.1 I.1.2 I.2, I.1.1.1 + I.2)

/-- Exact correctness of `restrictedToDigraphHunting` (`Claim*` + boundary cases). -/
theorem restrictedToDigraphHunting_mem_iff (I : RestrictedHuntingInstance) :
    restrictedToDigraphHunting I ∈ digraphHuntingLanguage ↔
      I ∈ restrictedHuntingLanguage := by
  rw [mem_restrictedHuntingLanguage_iff]
  dsimp only [restrictedToDigraphHunting]
  by_cases hk0 : I.2 = 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hk0).elim)]
    by_cases hedge : restrictedHasEdgeInStart I = true
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hedge).elim)]
      refine iff_of_false noDigraphInstance_not_mem ?_
      rw [hk0, restrictedHuntingNumber_le_zero_iff]
      intro hnone
      have hf := (restrictedHasEdgeInStart_eq_false_iff I).mpr hnone
      rw [hedge] at hf; exact Bool.noConfusion hf
    · have hf : restrictedHasEdgeInStart I = false := Bool.eq_false_iff.mpr hedge
      rw [ite_eq_right_iff.mpr (fun h ↦ (hedge h).elim)]
      refine iff_of_true yesDigraphInstance_mem ?_
      rw [hk0, restrictedHuntingNumber_le_zero_iff]
      exact (restrictedHasEdgeInStart_eq_false_iff I).mp hf
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hk0 h).elim)]
    have hcnt := restrictedStartCount_eq I
    by_cases hle : restrictedStartCount I ≤ I.2
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hle).elim)]
      refine iff_of_true yesDigraphInstance_mem ?_
      exact (restrictedHuntingNumber_le_start_ncard _ _).trans (hcnt ▸ hle)
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hle h).elim), mem_digraphHuntingLanguage_iff]
      have hk1 : 1 ≤ I.2 := Nat.pos_of_ne_zero hk0
      have hkS : I.2 ≤ (restrictedStartSet I.1.1 I.1.2).ncard := by omega
      have hiso := huntingNumber_congr_iso (prop42FinDigraph_iso I.1.1 I.1.2 I.2)
      have hclaim := (huntingNumber_prop42Digraph_eq_iff I.1.1.2
        (restrictedStartSet I.1.1 I.1.2) hk1 hkS).2.2
      have hk_eq : I.1.1.1 + I.2 = Nat.card (Fin I.1.1.1) + I.2 := by rw [Nat.card_fin]
      change huntingNumber (prop42FinDigraph I.1.1 I.1.2 I.2).2.1 ≤ I.1.1.1 + I.2 ↔ _
      rw [← hiso, hk_eq]
      exact hclaim.symm

/-- `restrictedToDigraphHunting` is computable in polynomial time. -/
theorem computableInPolyTime_restrictedToDigraphHunting :
    ComputableInPolyTime encodeRestrictedHunting encodeDigraphHunting
      restrictedToDigraphHunting := by
  let enc := encodeRestrictedHunting
  have hGS : ComputableInPolyTime enc (encodeProdList SimpleGraph.encodeFinGraph id) Prod.fst :=
    polyTime_comp_encode encodeRestrictedHunting_def pfst
  have hk : ComputableInPolyTime enc unaryUnit Prod.snd :=
    polyTime_comp_encode encodeRestrictedHunting_def psnd
  have hG : ComputableInPolyTime enc SimpleGraph.encodeFinGraph (fun I ↦ I.1.1) :=
    hGS.comp pfst
  have hS : ComputableInPolyTime enc (id : List Bool → List Bool) (fun I ↦ I.1.2) :=
    hGS.comp psnd
  have hGbits : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun I ↦ SimpleGraph.encodeFinGraph I.1.1) :=
    hG.comp ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  have hn : ComputableInPolyTime enc unaryUnit (fun I ↦ I.1.1.1) :=
    ((hG.comp (computableInPolyTime_length _)).comp computableInPolyTime_isqrt_unary).of_eq
      fun I ↦ by dsimp; rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]
  have hedge : ComputableInPolyTime enc encodeBool restrictedHasEdgeInStart := by
    let enc1 := encodeProdList enc unaryUnit
    let enc2 := encodeProdList enc1 unaryUnit
    have hS1 := (pfst (ea := enc) (eb := unaryUnit)).comp hS
    have hu1 : ComputableInPolyTime enc1 unaryUnit (fun p : RestrictedHuntingInstance × ℕ ↦ p.2) :=
      psnd
    have hG2 := ((pfst (ea := enc1) (eb := unaryUnit)).comp pfst).comp hGbits
    have hn2 := ((pfst (ea := enc1) (eb := unaryUnit)).comp pfst).comp hn
    have hu2 : ComputableInPolyTime enc2 unaryUnit
        (fun q : (RestrictedHuntingInstance × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
    have hv2 : ComputableInPolyTime enc2 unaryUnit
        (fun q : (RestrictedHuntingInstance × ℕ) × ℕ ↦ q.2) := psnd
    have hinner := ((pfst (ea := enc) (eb := unaryUnit)).comp hn).exists_lt
      (pgetD hG2 (padd (pmul hu2 hn2) hv2))
    exact hn.exists_lt ((pgetD hS1 hu1).and hinner)
  have hcnt : ComputableInPolyTime enc unaryUnit restrictedStartCount :=
    hn.count_lt (pgetD (pfst.comp hS) psnd)
  have hN : ComputableInPolyTime enc unaryUnit (fun I ↦ prop42FinNumVerts I.1.1.1 I.2) :=
    padd (padd (padd hn (psub hn hk)) hk) (pmul (pconst 2) hk)
  have hprop42 : ComputableInPolyTime enc encodeFinSymmetricDigraph
      (fun I ↦ prop42FinDigraph I.1.1 I.1.2 I.2) := by
    let enc1 := encodeProdList enc unaryUnit
    let enc2 := encodeProdList enc1 unaryUnit
    have hI2 : ComputableInPolyTime enc2 enc
        (fun q : (RestrictedHuntingInstance × ℕ) × ℕ ↦ q.1.1) :=
      (pfst (ea := enc1) (eb := unaryUnit)).comp (pfst (ea := enc) (eb := unaryUnit))
    have hn2 := hI2.comp hn
    have hk2 := hI2.comp hk
    have hG2 := hI2.comp hGbits
    have hS2 := hI2.comp hS
    have hu2 : ComputableInPolyTime enc2 unaryUnit
        (fun q : (RestrictedHuntingInstance × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
    have hv2 : ComputableInPolyTime enc2 unaryUnit
        (fun q : (RestrictedHuntingInstance × ℕ) × ℕ ↦ q.2) := psnd
    let hn1 := padd hn2 (psub hn2 hk2)
    let hn2b := padd hn1 hk2
    have hadj : ComputableInPolyTime enc2 encodeBool
        (fun q ↦ prop42AdjBit q.1.1.1.1.1 q.1.1.2 (SimpleGraph.encodeFinGraph q.1.1.1.1)
          q.1.1.1.2 q.1.2 q.2) :=
      (ComputableInPolyTime.ite (plt hu2 hn2)
        (ComputableInPolyTime.ite (plt hv2 hn2) (pgetD hG2 (padd (pmul hu2 hn2) hv2))
          (ComputableInPolyTime.ite (plt hv2 hn1) (pgetD hS2 hu2) (plt hv2 hn2b)))
        (ComputableInPolyTime.ite (plt hu2 hn1)
          (ComputableInPolyTime.ite (plt hv2 hn2) (pgetD hS2 hv2) (pconst true))
          (ComputableInPolyTime.ite (plt hu2 hn2b) (plt hv2 hn2b)
            (((ple hn2 hv2).and (plt hv2 hn1)).or (ple hn2b hv2))))).of_eq fun q ↦ by
        dsimp [prop42AdjBit]; simp only [decide_eq_true_eq]
    refine polyTime_finSymmetricDigraph hN hadj fun I ↦ ?_
    rw [encodeFinSymmetricDigraph_def]
    refine flatMap_finRange_eq_range _ _ _ fun u ↦ ?_
    refine map_finRange_eq_range _ _ _ fun v ↦ ?_
    exact prop42FinDigraph_adj_bit I.1.1 I.1.2 I.2 u v
  have hmain := ComputableInPolyTime.ite (peq hk (pconst 0))
    (ComputableInPolyTime.ite hedge (pconst noDigraphInstance) (pconst yesDigraphInstance))
    (ComputableInPolyTime.ite (ple hcnt hk) (pconst yesDigraphInstance)
      (hprop42.prodMk (padd hn hk)))
  refine (polyTime_reencode_out hmain fun I ↦ by rw [encodeDigraphHunting_def]).of_eq fun I ↦ ?_
  dsimp only [restrictedToDigraphHunting]
  split_ifs <;> simp_all

/-- Polynomial-time many-one reduction from `restrictedHuntingLanguage` to
`digraphHuntingLanguage`. -/
theorem polyTimeManyOneReducible_restrictedHunting_digraphHunting :
    PolyTimeManyOneReducible encodeRestrictedHunting encodeDigraphHunting
      restrictedHuntingLanguage digraphHuntingLanguage :=
  polyTimeManyOneReducible_iff.mpr ⟨restrictedToDigraphHunting,
    computableInPolyTime_restrictedToDigraphHunting,
    fun I ↦ (restrictedToDigraphHunting_mem_iff I).symm⟩

/-- Polynomial-time many-one reduction from `threeSATLanguage` to `digraphHuntingLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_digraphHunting :
    PolyTimeManyOneReducible encodeThreeSAT encodeDigraphHunting
      threeSATLanguage digraphHuntingLanguage :=
  polyTimeManyOneReducible_threeSAT_restrictedHunting.trans
    polyTimeManyOneReducible_restrictedHunting_digraphHunting

/-- **Proposition 4.2 (`pro:loop`)**: computing `h(D)` on symmetric graphs with optional loops is
unconditionally $\mathrm{NP}$-hard (`digraphHuntingLanguage`). -/
theorem digraphHuntingLanguage_isNPHard :
    IsNPHard encodeDigraphHunting digraphHuntingLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_digraphHunting

/-! ### Section 3: Theorem 4.3 (`th:main`) — NP-Hardness on Bipartite and Simple Graphs -/

private def finDoubleEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) where
  toFun
    | .inl i => ⟨i.1, by omega⟩
    | .inr j => ⟨n + j.1, by omega⟩
  invFun x := if h : x.1 < n then .inl ⟨x.1, h⟩ else .inr ⟨x.1 - n, by omega⟩
  left_inv x := by
    rcases x with i | j
    · simp [i.2]
    · simp only [show ¬ n + j.1 < n by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
  right_inv x := by
    dsimp; split_ifs <;> apply Fin.ext <;> dsimp; omega

private def bipartiteFinGraph (D : FinSymmetricDigraph) : SimpleGraph (Fin (2 * D.1)) where
  Adj u v := (bipartiteLift D.2.1).Adj ((finDoubleEquiv D.1).symm u) ((finDoubleEquiv D.1).symm v)
  symm := ⟨fun _ _ h ↦ (bipartiteLift D.2.1).symm.symm _ _ h⟩
  loopless := ⟨fun _ h ↦ (bipartiteLift D.2.1).loopless.irrefl _ h⟩

private def bipartiteFinGraph_iso (D : FinSymmetricDigraph) :
    (bipartiteFinGraph D).toDigraph.Iso (bipartiteLift D.2.1).toDigraph where
  toEquiv := (finDoubleEquiv D.1).symm
  map_rel_iff' := Iff.rfl

private lemma isBipartite_bipartiteFinGraph (D : FinSymmetricDigraph) :
    (bipartiteFinGraph D).IsBipartite := by
  refine (SimpleGraph.IsBipartiteWith.isBipartite (s := {u | u.1 < D.1})
    (t := {u | D.1 ≤ u.1}) ⟨Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [Set.mem_ofPred_eq] at h1 h2; omega, ?_⟩)
  intro u v huv
  dsimp only [bipartiteFinGraph, finDoubleEquiv, Equiv.coe_fn_symm_mk] at huv
  simp only [Set.mem_ofPred_eq]
  split_ifs at huv with hu hv hv'
  · exact False.elim (bipartiteLift_adj_inl_inl _ _ _ huv)
  · exact Or.inl ⟨hu, by omega⟩
  · exact Or.inr ⟨by omega, hv'⟩
  · exact False.elim (bipartiteLift_adj_inr_inr _ _ _ huv)

/-- Karp reduction (`th:main`, Theorem 4.3) from `digraphHuntingLanguage` to
`bipartiteHuntingLanguage` / `simpleHuntingLanguage` via `bipartiteLift`. -/
def digraphToBipartiteHunting (I : DigraphHuntingInstance) : SimpleHuntingInstance :=
  (⟨2 * I.1.1, bipartiteFinGraph I.1⟩, I.2)

/-- Exact hunting-number invariance and bipartiteness under `digraphToBipartiteHunting`. -/
theorem huntingNumber_digraphToBipartiteHunting (I : DigraphHuntingInstance) :
    (digraphToBipartiteHunting I).1.2.IsBipartite ∧
      huntingNumber (digraphToBipartiteHunting I).1.2.toDigraph = huntingNumber I.1.2.1 := by
  refine ⟨isBipartite_bipartiteFinGraph I.1, ?_⟩
  change huntingNumber (bipartiteFinGraph I.1).toDigraph = huntingNumber I.1.2.1
  exact (huntingNumber_congr_iso (bipartiteFinGraph_iso I.1)).symm.trans
    (huntingNumber_bipartiteLift I.1.2.2)

/-- Exact correctness of `digraphToBipartiteHunting` into `bipartiteHuntingLanguage`. -/
theorem digraphToBipartiteHunting_mem_bipartite_iff (I : DigraphHuntingInstance) :
    digraphToBipartiteHunting I ∈ bipartiteHuntingLanguage ↔ I ∈ digraphHuntingLanguage := by
  obtain ⟨hbip, hnum⟩ := huntingNumber_digraphToBipartiteHunting I
  rw [mem_bipartiteHuntingLanguage_iff, mem_digraphHuntingLanguage_iff, hnum]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hbip, h⟩⟩

/-- Exact correctness of `digraphToBipartiteHunting` into `simpleHuntingLanguage`. -/
theorem digraphToBipartiteHunting_mem_simple_iff (I : DigraphHuntingInstance) :
    digraphToBipartiteHunting I ∈ simpleHuntingLanguage ↔ I ∈ digraphHuntingLanguage := by
  obtain ⟨_, hnum⟩ := huntingNumber_digraphToBipartiteHunting I
  rw [mem_simpleHuntingLanguage_iff, mem_digraphHuntingLanguage_iff, hnum]; rfl

private lemma bipartiteFinGraph_adj_bit (D : FinSymmetricDigraph) (u v : Fin (2 * D.1)) :
    (let _ := Classical.decRel (bipartiteFinGraph D).Adj
     decide ((bipartiteFinGraph D).Adj u v)) =
      if u.1 < D.1 then
        if D.1 ≤ v.1 then (encodeFinSymmetricDigraph D).getD (u.1 * D.1 + (v.1 - D.1)) false
        else false
      else
        if v.1 < D.1 then (encodeFinSymmetricDigraph D).getD (v.1 * D.1 + (u.1 - D.1)) false
        else false := by
  classical
  apply Bool.eq_iff_iff.mpr
  dsimp only [bipartiteFinGraph, finDoubleEquiv, Equiv.coe_fn_symm_mk]
  by_cases hu : u.1 < D.1 <;> by_cases hv : v.1 < D.1
  · simp [hu, hv, show ¬ D.1 ≤ v.1 by omega]
  · have hge := encodeFinSymmetricDigraph_getD_entry D ⟨u.1, hu⟩ ⟨v.1 - D.1, by omega⟩
    simp only [hu, hv, ↓reduceDIte, show D.1 ≤ v.1 by omega, ↓reduceIte,
      bipartiteLift_adj_inl_inr]
    rw [hge]
  · have hge := encodeFinSymmetricDigraph_getD_entry D ⟨v.1, hv⟩ ⟨u.1 - D.1, by omega⟩
    simp only [hu, hv, ↓reduceDIte, ↓reduceIte, bipartiteLift_adj_inr_inl]
    rw [hge]
  · simp [hu, hv]

/-- `digraphToBipartiteHunting` is computable in polynomial time. -/
theorem computableInPolyTime_digraphToBipartiteHunting :
    ComputableInPolyTime encodeDigraphHunting encodeSimpleHunting digraphToBipartiteHunting := by
  let enc := encodeDigraphHunting
  have hD : ComputableInPolyTime enc encodeFinSymmetricDigraph Prod.fst :=
    polyTime_comp_encode encodeDigraphHunting_def pfst
  have hk : ComputableInPolyTime enc unaryUnit Prod.snd :=
    polyTime_comp_encode encodeDigraphHunting_def psnd
  have hn0 : ComputableInPolyTime encodeFinSymmetricDigraph unaryUnit (fun D ↦ D.1) :=
    ((computableInPolyTime_length encodeFinSymmetricDigraph).comp
      computableInPolyTime_isqrt_unary).of_eq fun D ↦ by
      dsimp; rw [length_encodeFinSymmetricDigraph, Nat.sqrt_eq]
  have hn := hD.comp hn0
  have hDbits : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun I ↦ encodeFinSymmetricDigraph I.1) :=
    hD.comp ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  let enc1 := encodeProdList enc unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hI2 : ComputableInPolyTime enc2 enc
      (fun q : (DigraphHuntingInstance × ℕ) × ℕ ↦ q.1.1) :=
    (pfst (ea := enc1) (eb := unaryUnit)).comp (pfst (ea := enc) (eb := unaryUnit))
  have hn2 := hI2.comp hn
  have hD2 := hI2.comp hDbits
  have hu2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (DigraphHuntingInstance × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hv2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (DigraphHuntingInstance × ℕ) × ℕ ↦ q.2) := psnd
  have hadj : ComputableInPolyTime enc2 encodeBool
      (fun q ↦ if q.1.2 < q.1.1.1.1 then
          if q.1.1.1.1 ≤ q.2 then
            (encodeFinSymmetricDigraph q.1.1.1).getD
              (q.1.2 * q.1.1.1.1 + (q.2 - q.1.1.1.1)) false
          else false
        else
          if q.2 < q.1.1.1.1 then
            (encodeFinSymmetricDigraph q.1.1.1).getD
              (q.2 * q.1.1.1.1 + (q.1.2 - q.1.1.1.1)) false
          else false) :=
    (ComputableInPolyTime.ite (plt hu2 hn2)
      (ComputableInPolyTime.ite (ple hn2 hv2)
        (pgetD hD2 (padd (pmul hu2 hn2) (psub hv2 hn2))) (pconst false))
      (ComputableInPolyTime.ite (plt hv2 hn2)
        (pgetD hD2 (padd (pmul hv2 hn2) (psub hu2 hn2))) (pconst false))).of_eq fun q ↦ by
      dsimp; simp only [decide_eq_true_eq]
  have hG : ComputableInPolyTime enc SimpleGraph.encodeFinGraph
      (fun I ↦ (⟨2 * I.1.1, bipartiteFinGraph I.1⟩ : SimpleGraph.FinGraph)) := by
    refine polyTime_finGraph (pmul (pconst 2) hn) hadj fun I ↦ ?_
    rw [SimpleGraph.encodeFinGraph_def]
    refine flatMap_finRange_eq_range _ _ _ fun u ↦ ?_
    refine map_finRange_eq_range _ _ _ fun v ↦ ?_
    exact bipartiteFinGraph_adj_bit I.1 u v
  exact polyTime_reencode_out (hG.prodMk hk) fun _ ↦ by rw [encodeSimpleHunting_def]; rfl

/-- Polynomial-time many-one reduction from `digraphHuntingLanguage` to
`bipartiteHuntingLanguage`. -/
theorem polyTimeManyOneReducible_digraphHunting_bipartiteHunting :
    PolyTimeManyOneReducible encodeDigraphHunting encodeSimpleHunting
      digraphHuntingLanguage bipartiteHuntingLanguage :=
  polyTimeManyOneReducible_iff.mpr ⟨digraphToBipartiteHunting,
    computableInPolyTime_digraphToBipartiteHunting,
    fun I ↦ (digraphToBipartiteHunting_mem_bipartite_iff I).symm⟩

/-- Polynomial-time many-one reduction from `digraphHuntingLanguage` to
`simpleHuntingLanguage`. -/
theorem polyTimeManyOneReducible_digraphHunting_simpleHunting :
    PolyTimeManyOneReducible encodeDigraphHunting encodeSimpleHunting
      digraphHuntingLanguage simpleHuntingLanguage :=
  polyTimeManyOneReducible_iff.mpr ⟨digraphToBipartiteHunting,
    computableInPolyTime_digraphToBipartiteHunting,
    fun I ↦ (digraphToBipartiteHunting_mem_simple_iff I).symm⟩

/-- Polynomial-time many-one reduction from `threeSATLanguage` to `bipartiteHuntingLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_bipartiteHunting :
    PolyTimeManyOneReducible encodeThreeSAT encodeSimpleHunting
      threeSATLanguage bipartiteHuntingLanguage :=
  polyTimeManyOneReducible_threeSAT_digraphHunting.trans
    polyTimeManyOneReducible_digraphHunting_bipartiteHunting

/-- Polynomial-time many-one reduction from `threeSATLanguage` to `simpleHuntingLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_simpleHunting :
    PolyTimeManyOneReducible encodeThreeSAT encodeSimpleHunting
      threeSATLanguage simpleHuntingLanguage :=
  polyTimeManyOneReducible_threeSAT_digraphHunting.trans
    polyTimeManyOneReducible_digraphHunting_simpleHunting

/-- **Theorem 4.3 (`th:main`)**: computing `h(G)` on bipartite simple graphs is unconditionally
$\mathrm{NP}$-hard (`bipartiteHuntingLanguage`). -/
theorem bipartiteHuntingLanguage_isNPHard :
    IsNPHard encodeSimpleHunting bipartiteHuntingLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_bipartiteHunting

/-- **Theorem 4.3 (`th:main`, general simple graphs)**: computing `h(G)` on finite simple graphs
is unconditionally $\mathrm{NP}$-hard (`simpleHuntingLanguage`). -/
theorem simpleHuntingLanguage_isNPHard :
    IsNPHard encodeSimpleHunting simpleHuntingLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_simpleHunting

end Papers.arxiv_2502_15982
