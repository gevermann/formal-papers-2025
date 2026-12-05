module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manju S Nair, Aparna Lakshmanan S, S
   Arumugam, "The k-Sudoku Number of Graphs", arXiv:2505.04920,
   https://arxiv.org/abs/2505.04920v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.SimpleGraph.SudokuColoring.KSudoku

import PaperLib.Combinatorics.SimpleGraph.Kempe.Defs
import PaperLib.Combinatorics.SimpleGraph.SudokuColoring.CycleListMultiplicity
import Papers.arxiv_2505_04920.BipartiteFamilies
import Papers.arxiv_2505_04920.Forcing

/-!
# The $3$-Sudoku Number of Corona Graphs $G \circ l K_1$ and Counterexamples

Formalization under standard Lean axioms of Theorem 2.2 of Nair, Lakshmanan S., and Arumugam
(`arXiv:2505.04920v1`, `k-sudoku_number.tex`, lines 171--193): the
exact evaluation $\mathrm{sn}(G \circ l K_1, 3) = l n$ for $l \ge 2$, the sharp general bounds
$n \le \mathrm{sn}(G \circ K_1, 3) \le n + 1$ for $l = 1$, exact evaluations
$\mathrm{sn}(G \circ K_1, 3) = n + 1$ for finite trees and even cycles, and the two
counterexample witnesses for the $l = 1$ corona statement discrepancies.

## Main declarations

- **Edgeless-fiber coronas (`G.corona (⊥ : SimpleGraph (Fin l))`)**:
  - `kSudokuNumber_corona_bot_three_of_two_le`:
    `(G.corona (⊥ : SimpleGraph (Fin l))).kSudokuNumber 3 = l * Fintype.card V` for every finite
    connected bipartite graph `G` and `2 ≤ l`.
  - `card_le_kSudokuNumber_corona_bot_one_three`,
    `kSudokuNumber_corona_bot_one_three_le_card_add_one`:
    sharp sandwich `Fintype.card V ≤ (G.corona (⊥ : SimpleGraph (Fin 1))).kSudokuNumber 3 ≤
    Fintype.card V + 1` for finite connected bipartite graphs `G`.
  - `kSudokuNumber_corona_bot_one_three_of_isTree`,
    `kSudokuNumber_cycleGraph_two_mul_corona_bot_one_three`:
    exact evaluation `Fintype.card V + 1` for all finite trees and `2 * m + 1` for all even cycles
    `cycleGraph (2 * m)` (`2 ≤ m`).
- **Counterexamples for statement discrepancies in Theorem 2.2**:
  - `chromaticSudokuNumber_pathGraph_two_corona_bot_one_counterexample`:
    on `G = pathGraph 2`, `((pathGraph 2).corona (⊥ : SimpleGraph (Fin 1))).chromaticSudokuNumber
    = 1 ≠ 3`.
  - `coronaCounterexampleBipartite`, `connected_coronaCounterexampleBipartite`,
    `isBipartite_coronaCounterexampleBipartite`,
    `kSudokuNumber_coronaCounterexampleBipartite_corona_bot_one_three`,
    `kSudokuNumber_coronaCounterexampleBipartite_corona_bot_one_three_ne`:
    connected bipartite $6$-vertex graph $K_{3,3} \setminus \{(1, 5), (2, 4)\}$ whose pendant
    corona satisfies `(coronaCounterexampleBipartite.corona ⊥).kSudokuNumber 3 = 6 ≠ 7`.

## Source correspondence

Corresponds to Theorem 2.2 (`k-sudoku_number.tex`, `arXiv:2505.04920v1`, lines 171--193):
- Case II (`l ≥ 2`): `kSudokuNumber_corona_bot_three_of_two_le`
- Case I (`l = 1`): `card_le_kSudokuNumber_corona_bot_one_three`,
  `kSudokuNumber_corona_bot_one_three_le_card_add_one`,
  `kSudokuNumber_corona_bot_one_three_of_isTree`,
  `kSudokuNumber_cycleGraph_two_mul_corona_bot_one_three`.

## Formalization Notes

Two statement discrepancies occur in Theorem 2.2 (`k-sudoku_number.tex`, lines 171--193):
1. Displayed equation (line 174) omits the palette parameter `, 3`, writing $\mathrm{sn}(G \circ
   l K_1)$ instead of $\mathrm{sn}(G \circ l K_1, 3)$; witnessed at $G = P_2, l = 1$ by
   `chromaticSudokuNumber_pathGraph_two_corona_bot_one_counterexample`.
2. Case I lower bound (line 183) asserts $\mathrm{sn}(G \circ K_1, 3) = n + 1$ for every
   connected bipartite graph $G$, whereas `coronaCounterexampleBipartite` ($K_{3,3}$ minus two
   edges) satisfies $\mathrm{sn}(G_6 \circ K_1, 3) = 6 \ne 7$.
-/

public section

universe u

namespace Papers.arxiv_2505_04920

open SimpleGraph

/-! ### 1. Edgeless-Fiber Coronas (`G.corona (⊥ : SimpleGraph (Fin l))`) -/

section CoronaBot

private lemma isBipartite_corona_bot {V : Type*} {G : SimpleGraph V} (hbip : G.IsBipartite)
    (W : Type*) : (G.corona (⊥ : SimpleGraph W)).IsBipartite := by
  obtain ⟨b⟩ := hbip
  refine ⟨Coloring.mk (fun x ↦ match x with
    | .inl u => b u
    | .inr (u, _) => Equiv.swap 0 1 (b u)) fun {x y} hxy ↦ ?_⟩
  rcases x with u | ⟨u, w⟩ <;> rcases y with v | ⟨v, z⟩
  · exact b.valid hxy
  · obtain rfl : u = v := hxy
    change b u ≠ Equiv.swap 0 1 (b u)
    generalize hcol : b u = col
    fin_cases col <;> decide
  · obtain rfl : u = v := hxy
    change Equiv.swap 0 1 (b u) ≠ b u
    generalize hcol : b u = col
    fin_cases col <;> decide
  · exact False.elim hxy.2

private lemma ncard_range_corona_inr (V : Type*) [Fintype V] (l : ℕ) :
    (Set.range (Sum.inr : V × Fin l → V ⊕ (V × Fin l))).ncard = l * Fintype.card V := by
  rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_fin, mul_comm]

private lemma mul_card_le_kSudokuNumber_corona_bot_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hbip : G.IsBipartite) (l : ℕ) :
    l * Fintype.card V ≤ (G.corona (⊥ : SimpleGraph (Fin l))).kSudokuNumber 3 := by
  have hcol3 : (G.corona (⊥ : SimpleGraph (Fin l))).Colorable 3 :=
    (isBipartite_corona_bot hbip (Fin l)).mono (by omega)
  have hsub : Set.range (Sum.inr : V × Fin l → V ⊕ (V × Fin l)) ⊆
      (G.corona (⊥ : SimpleGraph (Fin l))).leafSet := by
    rintro _ ⟨p, rfl⟩
    exact isLeaf_corona_bot_inr G p
  calc l * Fintype.card V
      = (Set.range (Sum.inr : V × Fin l → V ⊕ (V × Fin l))).ncard :=
        (ncard_range_corona_inr V l).symm
    _ ≤ (G.corona (⊥ : SimpleGraph (Fin l))).leafSet.ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ (G.corona (⊥ : SimpleGraph (Fin l))).kSudokuNumber 3 :=
        ncard_leafSet_le_kSudokuNumber hcol3 (by omega)

/-- For every finite connected bipartite graph `G` on `V` and every `l ≥ 2`, the `3`-Sudoku number
of `G.corona (⊥ : SimpleGraph (Fin l))` equals `l * Fintype.card V`. -/
theorem kSudokuNumber_corona_bot_three_of_two_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hbip : G.IsBipartite) {l : ℕ} (hl : 2 ≤ l) :
    (G.corona (⊥ : SimpleGraph (Fin l))).kSudokuNumber 3 = l * Fintype.card V := by
  classical
  apply le_antisymm
  · let v₀ : V := hconn.nonempty.some
    obtain ⟨b⟩ := hbip
    let j₀ : Fin l := ⟨0, by omega⟩
    let j₁ : Fin l := ⟨1, hl⟩
    let c : (G.corona (⊥ : SimpleGraph (Fin l))).Coloring (Fin 3) :=
      Coloring.mk
        (fun x ↦ match x with
          | .inl u => if b u = b v₀ then 2 else 0
          | .inr p => if p = (v₀, j₀) then 0 else 1)
        fun {x y} hxy ↦ by
          rcases x with u | p <;> rcases y with v | q
          · have hneq := fin_two_eq_iff_ne (b.valid hxy) (c := b v₀)
            by_cases hu : b u = b v₀
            · have hv : b v ≠ b v₀ := fun h ↦ hneq (by simp [hu, h])
              simp only [hu, hv, ↓reduceIte]; decide
            · have hv : b v = b v₀ := Decidable.byContradiction fun h ↦ hneq (by simp [hu, h])
              simp only [hu, hv, ↓reduceIte]; decide
          · have hu : u = q.1 := hxy
            subst u
            change (if b q.1 = b v₀ then (2 : Fin 3) else 0) ≠ if q = (v₀, j₀) then 0 else 1
            by_cases hq : q = (v₀, j₀)
            · subst hq; simp only [↓reduceIte]; decide
            · simp only [hq, ↓reduceIte]; split_ifs <;> decide
          · have hv : p.1 = v := hxy
            subst v
            change (if p = (v₀, j₀) then (0 : Fin 3) else 1) ≠ if b p.1 = b v₀ then 2 else 0
            by_cases hp : p = (v₀, j₀)
            · subst hp; simp only [↓reduceIte]; decide
            · simp only [hp, ↓reduceIte]; split_ifs <;> decide
          · exact False.elim hxy.2
    let S : Set (V ⊕ (V × Fin l)) := Set.range Sum.inr
    have hle := kSudokuNumber_le_of_forall_eq (S := S) c fun c' hc' z ↦ by
      have hv₀ : c' (.inl v₀) = c (.inl v₀) := by
        have hadj₀ : (G.corona (⊥ : SimpleGraph (Fin l))).Adj (.inl v₀) (.inr (v₀, j₀)) := rfl
        have hadj₁ : (G.corona (⊥ : SimpleGraph (Fin l))).Adj (.inl v₀) (.inr (v₀, j₁)) := rfl
        have hne_p : (v₀, j₁) ≠ (v₀, j₀) := fun h ↦ by
          have hj := (Prod.mk.inj h).2
          have hv := congrArg Fin.val hj
          dsimp [j₀, j₁] at hv
          omega
        have hne_col : c (.inr (v₀, j₀)) ≠ c (.inr (v₀, j₁)) := by
          change (if (v₀, j₀) = (v₀, j₀) then (0 : Fin 3) else 1) ≠
            (if (v₀, j₁) = (v₀, j₀) then 0 else 1)
          simp only [hne_p, ↓reduceIte]; decide
        exact eq_of_adj_two_colors hadj₀ hadj₁
          (hc' (.inr (v₀, j₀)) ⟨_, rfl⟩) (hc' (.inr (v₀, j₁)) ⟨_, rfl⟩) hne_col
      have hwalk : ∀ {x y : V} (p : G.Walk x y),
          c' (.inl x) = c (.inl x) → c' (.inl y) = c (.inl y) := by
        intro x y p
        induction p with
        | nil => exact id
        | @cons a w _ haw _ ih =>
          intro ha
          apply ih
          have hadj_a : (G.corona (⊥ : SimpleGraph (Fin l))).Adj (.inl w) (.inl a) := haw.symm
          have hadj_l : (G.corona (⊥ : SimpleGraph (Fin l))).Adj (.inl w) (.inr (w, j₁)) := rfl
          have hne_p : (w, j₁) ≠ (v₀, j₀) := fun h ↦ by
            have hj := (Prod.mk.inj h).2
            have hv := congrArg Fin.val hj
            dsimp [j₀, j₁] at hv
            omega
          have hne_col : c (.inl a) ≠ c (.inr (w, j₁)) := by
            change (if b a = b v₀ then (2 : Fin 3) else 0) ≠
              (if (w, j₁) = (v₀, j₀) then 0 else 1)
            simp only [hne_p, ↓reduceIte]
            split_ifs <;> decide
          exact eq_of_adj_two_colors hadj_a hadj_l ha (hc' (.inr (w, j₁)) ⟨_, rfl⟩) hne_col
      rcases z with u | p
      · obtain ⟨p⟩ := hconn.preconnected v₀ u
        exact hwalk p hv₀
      · exact hc' (.inr p) ⟨p, rfl⟩
    rwa [ncard_range_corona_inr V l] at hle
  · exact mul_card_le_kSudokuNumber_corona_bot_three hbip l

/-- For every finite bipartite graph `G` on `V`, `Fintype.card V` is a lower bound on the
`3`-Sudoku number of `G.corona (⊥ : SimpleGraph (Fin 1))`. -/
theorem card_le_kSudokuNumber_corona_bot_one_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hbip : G.IsBipartite) :
    Fintype.card V ≤ (G.corona (⊥ : SimpleGraph (Fin 1))).kSudokuNumber 3 := by
  simpa using mul_card_le_kSudokuNumber_corona_bot_three hbip 1

/-- For every finite connected bipartite graph `G` on `V`, the `3`-Sudoku number of
`G.corona (⊥ : SimpleGraph (Fin 1))` is at most `Fintype.card V + 1`. -/
theorem kSudokuNumber_corona_bot_one_three_le_card_add_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hbip : G.IsBipartite) :
    (G.corona (⊥ : SimpleGraph (Fin 1))).kSudokuNumber 3 ≤ Fintype.card V + 1 := by
  classical
  let v₀ : V := hconn.nonempty.some
  obtain ⟨b⟩ := hbip
  let c : (G.corona (⊥ : SimpleGraph (Fin 1))).Coloring (Fin 3) :=
    Coloring.mk
      (fun x ↦ match x with
        | .inl u => if b u = b v₀ then 1 else 2
        | .inr _ => 0)
      fun {x y} hxy ↦ by
        rcases x with u | p <;> rcases y with v | q
        · have hneq := fin_two_eq_iff_ne (b.valid hxy) (c := b v₀)
          by_cases hu : b u = b v₀
          · have hv : b v ≠ b v₀ := fun h ↦ hneq (by simp [hu, h])
            simp only [hu, hv, ↓reduceIte]; decide
          · have hv : b v = b v₀ := Decidable.byContradiction fun h ↦ hneq (by simp [hu, h])
            simp only [hu, hv, ↓reduceIte]; decide
        · change (if b u = b v₀ then (1 : Fin 3) else 2) ≠ 0; split_ifs <;> decide
        · change (0 : Fin 3) ≠ (if b v = b v₀ then 1 else 2); split_ifs <;> decide
        · exact False.elim hxy.2
  let S : Set (V ⊕ (V × Fin 1)) := insert (.inl v₀) (Set.range Sum.inr)
  have hle := kSudokuNumber_le_of_forall_eq (S := S) c fun c' hc' z ↦ by
    have hv₀ : c' (.inl v₀) = c (.inl v₀) := hc' (.inl v₀) (Set.mem_insert _ _)
    have hwalk : ∀ {x y : V} (p : G.Walk x y),
        c' (.inl x) = c (.inl x) → c' (.inl y) = c (.inl y) := by
      intro x y p
      induction p with
      | nil => exact id
      | @cons a w _ haw _ ih =>
        intro ha
        apply ih
        have hadj_a : (G.corona (⊥ : SimpleGraph (Fin 1))).Adj (.inl w) (.inl a) := haw.symm
        have hadj_l : (G.corona (⊥ : SimpleGraph (Fin 1))).Adj (.inl w) (.inr (w, 0)) := rfl
        have hne_col : c (.inl a) ≠ c (.inr (w, 0)) := by
          change (if b a = b v₀ then (1 : Fin 3) else 2) ≠ 0
          split_ifs <;> decide
        exact eq_of_adj_two_colors hadj_a hadj_l ha
          (hc' (.inr (w, 0)) (Set.mem_insert_of_mem _ ⟨_, rfl⟩)) hne_col
    rcases z with u | p
    · obtain ⟨p⟩ := hconn.preconnected v₀ u
      exact hwalk p hv₀
    · exact hc' (.inr p) (Set.mem_insert_of_mem _ ⟨p, rfl⟩)
  have hcardS : S.ncard = Fintype.card V + 1 := by
    have hnot : (Sum.inl v₀ : V ⊕ (V × Fin 1)) ∉ Set.range Sum.inr := by simp
    rw [Set.ncard_insert_of_notMem hnot (Set.toFinite _), ncard_range_corona_inr V 1]
    omega
  exact hcardS ▸ hle

private lemma card_add_one_le_kSudokuNumber_corona_bot_one_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hbip : G.IsBipartite)
    (hmult : ∀ {L : V → Finset (Fin 3)}, (∀ u, 2 ≤ (L u).card) →
      ∀ (d : G.Coloring (Fin 3)), d.RespectsList L →
      ∃ d' : G.Coloring (Fin 3), d' ≠ d ∧ d'.RespectsList L) :
    Fintype.card V + 1 ≤ (G.corona (⊥ : SimpleGraph (Fin 1))).kSudokuNumber 3 := by
  classical
  let H := G.corona (⊥ : SimpleGraph (Fin 1))
  have hcol3 : H.Colorable 3 := (isBipartite_corona_bot hbip (Fin 1)).mono (by omega)
  rw [le_kSudokuNumber_iff hcol3]
  intro S c₀ hS
  have hsub : Set.range (Sum.inr : V × Fin 1 → V ⊕ (V × Fin 1)) ⊆ S := by
    rintro _ ⟨p, rfl⟩
    exact subset_of_isKSudokuColoring_of_three_le (by omega) hS (isLeaf_corona_bot_inr G p)
  have hcard_inr : (Set.range (Sum.inr : V × Fin 1 → V ⊕ (V × Fin 1))).ncard = Fintype.card V := by
    simpa using ncard_range_corona_inr V 1
  by_contra hlt
  have hle_ncard : S.ncard ≤ (Set.range (Sum.inr : V × Fin 1 → V ⊕ (V × Fin 1))).ncard := by omega
  have hS_eq : S = Set.range Sum.inr :=
    (Set.eq_of_subset_of_ncard_le hsub hle_ncard (Set.toFinite S)).symm
  obtain ⟨c, hc⟩ := isExtendablePartialColoring_iff.mp hS.isExtendablePartialColoring
  let L : V → Finset (Fin 3) := fun u ↦ (Finset.univ : Finset (Fin 3)).erase (c (.inr (u, 0)))
  have hL : ∀ u, 2 ≤ (L u).card := fun u ↦ by
    dsimp [L]
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  let d : G.Coloring (Fin 3) := c.comap (Embedding.coronaInl G (⊥ : SimpleGraph (Fin 1))).toHom
  have hd : d.RespectsList L := Coloring.respectsList_iff.mpr fun u ↦
    Finset.mem_erase.mpr ⟨c.valid (show H.Adj (.inl u) (.inr (u, 0)) from rfl), Finset.mem_univ _⟩
  obtain ⟨d', hd'_ne, hd'_resp⟩ := hmult hL d hd
  let c' : H.Coloring (Fin 3) :=
    Coloring.mk
      (fun x ↦ match x with
        | .inl u => d' u
        | .inr p => c (.inr p))
      fun {x y} hxy ↦ by
        rcases x with u | ⟨u, i⟩ <;> rcases y with v | ⟨v, j⟩
        · exact d'.valid hxy
        · obtain rfl : u = v := hxy
          rw [Subsingleton.elim j 0]
          exact (Finset.mem_erase.mp (Coloring.respectsList_iff.mp hd'_resp u)).1
        · obtain rfl : u = v := hxy
          rw [Subsingleton.elim i 0]
          exact (Finset.mem_erase.mp (Coloring.respectsList_iff.mp hd'_resp u)).1.symm
        · exact False.elim hxy.2
  have hc' : ∀ z : S, c' z.1 = c₀ z := fun z ↦ by
    obtain ⟨p, hp⟩ : z.1 ∈ Set.range Sum.inr := hS_eq ▸ z.2
    have hcz := hc z
    rw [← hp] at hcz ⊢
    exact hcz
  have heq := hS.eq_of_extends hc' hc
  exact hd'_ne (RelHom.ext fun u ↦ DFunLike.congr_fun heq (.inl u))

private lemma exists_ne_respectsList_of_isTree (n : ℕ) :
    ∀ {V : Type u} [Fintype V] {G : SimpleGraph V}, G.IsTree →
      Fintype.card V = n → ∀ {L : V → Finset (Fin 3)}, (∀ u, 2 ≤ (L u).card) →
      ∀ (c : G.Coloring (Fin 3)), c.RespectsList L →
      ∃ c' : G.Coloring (Fin 3), c' ≠ c ∧ c'.RespectsList L := by
  induction n with
  | zero =>
    intro V instV G hG hn
    have hpos : 0 < Fintype.card V := @Fintype.card_pos V instV hG.connected.nonempty
    omega
  | succ m ih =>
    intro V instV G hG hn L hL c hc
    classical
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hss : Subsingleton V := @Fintype.card_le_one_iff_subsingleton V instV |>.mp (by omega)
      let v₀ : V := hG.connected.nonempty.some
      have hpos : 0 < ((L v₀).erase (c v₀)).card := by
        have hpred := Finset.pred_card_le_card_erase (s := L v₀) (a := c v₀)
        have h2 := hL v₀
        omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
      obtain ⟨hb_ne, hb_mem⟩ := Finset.mem_erase.mp hb
      let c' : G.Coloring (Fin 3) :=
        Coloring.mk (fun _ ↦ b) fun {x y} hxy ↦
          False.elim (G.ne_of_adj hxy (Subsingleton.elim x y))
      refine ⟨c', fun heq ↦ hb_ne (DFunLike.congr_fun heq v₀), Coloring.respectsList_iff.mpr ?_⟩
      intro u
      rw [Subsingleton.elim u v₀]
      exact hb_mem
    · have : Nontrivial V := @Fintype.one_lt_card_iff_nontrivial V instV |>.mp (by omega)
      obtain ⟨v, hv_deg⟩ := hG.exists_vert_degree_one_of_nontrivial
      obtain ⟨w, hvw, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hv_deg
      let G' := G.induce ({v}ᶜ : Set V)
      have htree' : G'.IsTree :=
        ⟨hG.connected.induce_compl_singleton_of_degree_eq_one hv_deg, hG.isAcyclic.induce _⟩
      have hcard' : Fintype.card ({v}ᶜ : Set V) = m := by
        rw [Fintype.card_of_subtype (Finset.univ.erase v) (by simp),
          Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
        omega
      let c₀ : G'.Coloring (Fin 3) := c.comap (Embedding.induce ({v}ᶜ : Set V)).toHom
      obtain ⟨d', hd'_ne, hd'_resp⟩ :=
        ih htree' hcard' (fun x ↦ hL x.1) c₀ (hc.induce ({v}ᶜ : Set V))
      let w' : ({v}ᶜ : Set V) := ⟨w, (G.ne_of_adj hvw).symm⟩
      have hpos : 0 < ((L v).erase (d' w')).card := by
        have hpred := Finset.pred_card_le_card_erase (s := L v) (a := d' w')
        have h2 := hL v
        omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
      obtain ⟨hb_ne, hb_mem⟩ := Finset.mem_erase.mp hb
      let c' : G.Coloring (Fin 3) :=
        Coloring.mk (fun u ↦ if hu : u = v then b else d' ⟨u, hu⟩) fun {x y} hxy ↦ by
          by_cases hxv : x = v
          · have hyv : y ≠ v := fun h ↦ G.ne_of_adj hxy (hxv.trans h.symm)
            rw [dite_eq_left hxv, dite_eq_right hyv]
            have hyw : (⟨y, hyv⟩ : ({v}ᶜ : Set V)) = w' := Subtype.ext (huniq y (hxv ▸ hxy))
            rw [hyw]
            exact hb_ne
          · rw [dite_eq_right hxv]
            by_cases hyv : y = v
            · rw [dite_eq_left hyv]
              have hxw : (⟨x, hxv⟩ : ({v}ᶜ : Set V)) = w' :=
                Subtype.ext (huniq x (hyv ▸ hxy.symm))
              rw [hxw]
              exact hb_ne.symm
            · rw [dite_eq_right hyv]
              exact d'.valid (v := ⟨x, hxv⟩) (w := ⟨y, hyv⟩) hxy
      have hc'_resp : c'.RespectsList L := Coloring.respectsList_iff.mpr fun u ↦ by
        by_cases huv : u = v
        · subst huv
          change (if hu : u = u then b else d' ⟨u, hu⟩) ∈ L u
          rw [dite_eq_left rfl]
          exact hb_mem
        · change (if hu : u = v then b else d' ⟨u, hu⟩) ∈ L u
          rw [dite_eq_right huv]
          exact Coloring.respectsList_iff.mp hd'_resp ⟨u, huv⟩
      have hc'_ne : c' ≠ c := fun heq ↦ hd'_ne <| RelHom.ext fun ⟨u, huv⟩ ↦ by
        have hne : u ≠ v := huv
        have hu := DFunLike.congr_fun heq u
        change (if h : u = v then b else d' ⟨u, h⟩) = c u at hu
        rwa [dite_eq_right hne] at hu
      exact ⟨c', hc'_ne, hc'_resp⟩

/-- For every finite tree `G` on `V`, the `3`-Sudoku number of `G.corona (⊥ : SimpleGraph (Fin 1))`
equals `Fintype.card V + 1`. -/
theorem kSudokuNumber_corona_bot_one_three_of_isTree {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) :
    (G.corona (⊥ : SimpleGraph (Fin 1))).kSudokuNumber 3 = Fintype.card V + 1 :=
  le_antisymm
    (kSudokuNumber_corona_bot_one_three_le_card_add_one hG.connected hG.isBipartite)
    (card_add_one_le_kSudokuNumber_corona_bot_one_three hG.isBipartite
      (exists_ne_respectsList_of_isTree (Fintype.card V) hG rfl))

/-- For every `m ≥ 2`, the `3`-Sudoku number of the pendant corona
`(cycleGraph (2 * m)).corona (⊥ : SimpleGraph (Fin 1))` of an even cycle equals `2 * m + 1`. -/
theorem kSudokuNumber_cycleGraph_two_mul_corona_bot_one_three {m : ℕ} (hm : 2 ≤ m) :
    ((cycleGraph (2 * m)).corona (⊥ : SimpleGraph (Fin 1))).kSudokuNumber 3 = 2 * m + 1 := by
  have hconn : (cycleGraph (2 * m)).Connected := by
    obtain ⟨k, hk⟩ : ∃ k, 2 * m = k + 1 := ⟨2 * m - 1, by omega⟩
    exact hk ▸ connected_cycleGraph_add_one
  have hbip := isBipartite_cycleGraph_two_mul hm
  have hcard : Fintype.card (Fin (2 * m)) = 2 * m := Fintype.card_fin (2 * m)
  have hle := kSudokuNumber_corona_bot_one_three_le_card_add_one hconn hbip
  have hge := card_add_one_le_kSudokuNumber_corona_bot_one_three hbip
    (exists_ne_respectsList_cycleGraph_fin_three (by omega : 1 ≤ 2 * m))
  rw [hcard] at hle hge
  exact le_antisymm hle hge

end CoronaBot

/-! ### 2. Counterexamples for Corona Statement Discrepancies -/

section CoronaCounterexamples

/-- Chromatic-parameter counterexample on `G = pathGraph 2`: `pathGraph 2` is connected and
bipartite, yet its pendant corona `(pathGraph 2).corona (⊥ : SimpleGraph (Fin 1))` has chromatic
Sudoku number `1` rather than `Fintype.card (Fin 2) + 1 = 3`. -/
theorem chromaticSudokuNumber_pathGraph_two_corona_bot_one_counterexample :
    (pathGraph 2).Connected ∧ (pathGraph 2).IsBipartite ∧
      ((pathGraph 2).corona (⊥ : SimpleGraph (Fin 1))).chromaticSudokuNumber = 1 ∧
      ((pathGraph 2).corona (⊥ : SimpleGraph (Fin 1))).chromaticSudokuNumber ≠
        Fintype.card (Fin 2) + 1 := by
  have hconn : (pathGraph 2).Connected := connected_pathGraph_add_one 1
  have hbip : (pathGraph 2).IsBipartite := (isTree_pathGraph_add_one 1).isBipartite
  have hχ : ((pathGraph 2).corona (⊥ : SimpleGraph (Fin 1))).chromaticNumber = 2 := by
    apply le_antisymm
    · exact (isBipartite_corona_bot hbip (Fin 1)).chromaticNumber_le
    · exact two_le_chromaticNumber_iff_ne_bot.mpr
        (ne_bot_iff_exists_adj.mpr ⟨.inl 0, .inr (0, 0), rfl⟩)
  have hsn : ((pathGraph 2).corona (⊥ : SimpleGraph (Fin 1))).chromaticSudokuNumber = 1 :=
    chromaticSudokuNumber_eq_one_of_connected_of_chromaticNumber_eq_two (hconn.corona _) hχ
  exact ⟨hconn, hbip, hsn, by rw [hsn]; decide⟩

/-- The `6`-vertex, `7`-edge connected bipartite graph `K_{3,3} \ {(1, 5), (2, 4)}` on `Fin 6` with
bipartition `{0, 1, 2} ⊔ {3, 4, 5}` and edges
`{(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (2, 3), (2, 5)}`. -/
def coronaCounterexampleBipartite : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ (v = 3 ∨ v = 4 ∨ v = 5)) ∨ (v = 0 ∧ (u = 3 ∨ u = 4 ∨ u = 5)) ∨
    (u = 1 ∧ (v = 3 ∨ v = 4)) ∨ (v = 1 ∧ (u = 3 ∨ u = 4)) ∨
    (u = 2 ∧ (v = 3 ∨ v = 5)) ∨ (v = 2 ∧ (u = 3 ∨ u = 5))
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Definitional expansion of adjacency in `coronaCounterexampleBipartite`. -/
lemma coronaCounterexampleBipartite_def (u v : Fin 6) :
    coronaCounterexampleBipartite.Adj u v =
      ((u = 0 ∧ (v = 3 ∨ v = 4 ∨ v = 5)) ∨ (v = 0 ∧ (u = 3 ∨ u = 4 ∨ u = 5)) ∨
      (u = 1 ∧ (v = 3 ∨ v = 4)) ∨ (v = 1 ∧ (u = 3 ∨ u = 4)) ∨
      (u = 2 ∧ (v = 3 ∨ v = 5)) ∨ (v = 2 ∧ (u = 3 ∨ u = 5))) := by
  unfold coronaCounterexampleBipartite; rfl

/-- Adjacency characterization for `coronaCounterexampleBipartite`. -/
@[simp, grind =]
theorem coronaCounterexampleBipartite_adj {u v : Fin 6} :
    coronaCounterexampleBipartite.Adj u v ↔
      (u = 0 ∧ (v = 3 ∨ v = 4 ∨ v = 5)) ∨ (v = 0 ∧ (u = 3 ∨ u = 4 ∨ u = 5)) ∨
      (u = 1 ∧ (v = 3 ∨ v = 4)) ∨ (v = 1 ∧ (u = 3 ∨ u = 4)) ∨
      (u = 2 ∧ (v = 3 ∨ v = 5)) ∨ (v = 2 ∧ (u = 3 ∨ u = 5)) := by
  unfold coronaCounterexampleBipartite; rfl

/-- Decidable adjacency instance for `coronaCounterexampleBipartite`. -/
instance instDecidableRelCoronaCounterexampleBipartiteAdj :
    DecidableRel coronaCounterexampleBipartite.Adj := fun _ _ ↦
  decidable_of_iff _ coronaCounterexampleBipartite_adj.symm

/-- The `6`-vertex graph `coronaCounterexampleBipartite` is connected. -/
theorem connected_coronaCounterexampleBipartite : coronaCounterexampleBipartite.Connected := by
  have hr : ∀ v : Fin 6, coronaCounterexampleBipartite.Reachable 0 v := fun v ↦ by
    fin_cases v
    · exact .refl 0
    · exact (Adj.reachable (by simp : coronaCounterexampleBipartite.Adj 0 3)).trans
        (Adj.reachable (by simp : coronaCounterexampleBipartite.Adj 3 1))
    · exact (Adj.reachable (by simp : coronaCounterexampleBipartite.Adj 0 3)).trans
        (Adj.reachable (by simp : coronaCounterexampleBipartite.Adj 3 2))
    · exact Adj.reachable (by simp)
    · exact Adj.reachable (by simp)
    · exact Adj.reachable (by simp)
  exact ⟨fun u v ↦ (hr u).symm.trans (hr v)⟩

/-- The `6`-vertex graph `coronaCounterexampleBipartite` is bipartite. -/
theorem isBipartite_coronaCounterexampleBipartite :
    coronaCounterexampleBipartite.IsBipartite :=
  ⟨Coloring.mk (fun u ↦ if u.val < 3 then 0 else 1) fun {u v} huv ↦ by
    fin_cases u <;> fin_cases v <;> simp at huv ⊢⟩

/-- Counterexample evaluation for `l = 1`: on the `6`-vertex connected bipartite graph
`coronaCounterexampleBipartite`, coloring only the `6` pendant leaves with `(2, 1, 0, 1, 0, 2)`
uniquely forces the base coloring `(1, 0, 1, 2, 2, 0)`, so
`(coronaCounterexampleBipartite.corona (⊥ : SimpleGraph (Fin 1))).kSudokuNumber 3 = 6`. -/
theorem kSudokuNumber_coronaCounterexampleBipartite_corona_bot_one_three :
    (coronaCounterexampleBipartite.corona (⊥ : SimpleGraph (Fin 1))).kSudokuNumber 3 = 6 := by
  apply le_antisymm
  · let baseCol : Fin 6 → Fin 3
      | 0 => 1 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 2 | 5 => 0
    let leafCol : Fin 6 → Fin 3
      | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 0 | 5 => 2
    let H := coronaCounterexampleBipartite.corona (⊥ : SimpleGraph (Fin 1))
    let c : H.Coloring (Fin 3) :=
      Coloring.mk
        (fun x ↦ match x with
          | .inl u => baseCol u
          | .inr (u, _) => leafCol u)
        fun {x y} hxy ↦ by
          rcases x with u | ⟨u, i⟩ <;> rcases y with v | ⟨v, j⟩
          · change coronaCounterexampleBipartite.Adj u v at hxy
            fin_cases u <;> fin_cases v <;> simp [baseCol] at hxy ⊢
          · obtain rfl : u = v := hxy
            change baseCol u ≠ leafCol u
            fin_cases u <;> decide
          · obtain rfl : u = v := hxy
            change leafCol u ≠ baseCol u
            fin_cases u <;> decide
          · exact False.elim hxy.2
    let S : Set (Fin 6 ⊕ (Fin 6 × Fin 1)) := Set.range Sum.inr
    have hle := kSudokuNumber_le_of_forall_eq (S := S) c fun c' hc' z ↦ by
      have hleaf : ∀ u : Fin 6, c' (.inr (u, 0)) = leafCol u := fun u ↦ hc' (.inr (u, 0)) ⟨_, rfl⟩
      have h0_ne_zero : c' (.inl 0) ≠ 0 := fun h0 ↦ by
        have h3 : c' (.inl 3) = 2 := by
          have ha : c' (.inl 3) ≠ 0 :=
            h0 ▸ c'.valid (show H.Adj (.inl 3) (.inl 0) by simp [H])
          have hb : c' (.inl 3) ≠ 1 := by
            have hv := c'.valid (show H.Adj (.inl 3) (.inr (3, 0)) from rfl)
            rwa [hleaf 3] at hv
          exact fin_three_eq_of_ne_pair (by decide : (0 : Fin 3) ≠ 1) ha hb (by decide) (by decide)
        have h2 : c' (.inl 2) = 1 := by
          have ha : c' (.inl 2) ≠ 2 :=
            h3 ▸ c'.valid (show H.Adj (.inl 2) (.inl 3) by simp [H])
          have hb : c' (.inl 2) ≠ 0 := by
            have hv := c'.valid (show H.Adj (.inl 2) (.inr (2, 0)) from rfl)
            rwa [hleaf 2] at hv
          exact fin_three_eq_of_ne_pair (by decide : (2 : Fin 3) ≠ 0) ha hb (by decide) (by decide)
        have h5 : c' (.inl 5) = 0 := by
          have ha : c' (.inl 5) ≠ 1 :=
            h2 ▸ c'.valid (show H.Adj (.inl 5) (.inl 2) by simp [H])
          have hb : c' (.inl 5) ≠ 2 := by
            have hv := c'.valid (show H.Adj (.inl 5) (.inr (5, 0)) from rfl)
            rwa [hleaf 5] at hv
          exact fin_three_eq_of_ne_pair (by decide : (1 : Fin 3) ≠ 2) ha hb (by decide) (by decide)
        exact c'.valid (show H.Adj (.inl 0) (.inl 5) by simp [H]) (h0.trans h5.symm)
      have h0 : c' (.inl 0) = c (.inl 0) := by
        have hb : c' (.inl 0) ≠ 2 := by
          have hv := c'.valid (show H.Adj (.inl 0) (.inr (0, 0)) from rfl)
          rwa [hleaf 0] at hv
        exact fin_three_eq_of_ne_pair (by decide : (0 : Fin 3) ≠ 2) h0_ne_zero hb
          (by decide) (by decide)
      have h4 : c' (.inl 4) = c (.inl 4) :=
        eq_of_adj_two_colors (show H.Adj (.inl 4) (.inl 0) by simp [H])
          (show H.Adj (.inl 4) (.inr (4, 0)) from rfl) h0 (hc' _ ⟨_, rfl⟩) (by decide)
      have h5 : c' (.inl 5) = c (.inl 5) :=
        eq_of_adj_two_colors (show H.Adj (.inl 5) (.inl 0) by simp [H])
          (show H.Adj (.inl 5) (.inr (5, 0)) from rfl) h0 (hc' _ ⟨_, rfl⟩) (by decide)
      have h1 : c' (.inl 1) = c (.inl 1) :=
        eq_of_adj_two_colors (show H.Adj (.inl 1) (.inl 4) by simp [H])
          (show H.Adj (.inl 1) (.inr (1, 0)) from rfl) h4 (hc' _ ⟨_, rfl⟩) (by decide)
      have h3 : c' (.inl 3) = c (.inl 3) :=
        eq_of_adj_two_colors (show H.Adj (.inl 3) (.inl 1) by simp [H])
          (show H.Adj (.inl 3) (.inr (3, 0)) from rfl) h1 (hc' _ ⟨_, rfl⟩) (by decide)
      have h2 : c' (.inl 2) = c (.inl 2) :=
        eq_of_adj_two_colors (show H.Adj (.inl 2) (.inl 3) by simp [H])
          (show H.Adj (.inl 2) (.inr (2, 0)) from rfl) h3 (hc' _ ⟨_, rfl⟩) (by decide)
      rcases z with u | p
      · fin_cases u
        · exact h0
        · exact h1
        · exact h2
        · exact h3
        · exact h4
        · exact h5
      · exact hc' (.inr p) ⟨p, rfl⟩
    have hcardS : S.ncard = 6 := by simpa using ncard_range_corona_inr (Fin 6) 1
    exact hle.trans_eq hcardS
  · simpa using card_le_kSudokuNumber_corona_bot_one_three isBipartite_coronaCounterexampleBipartite

/-- On the connected bipartite graph `coronaCounterexampleBipartite` of order `6`,
`(coronaCounterexampleBipartite.corona (⊥ : SimpleGraph (Fin 1))).kSudokuNumber 3` does not equal
`Fintype.card (Fin 6) + 1 = 7`. -/
theorem kSudokuNumber_coronaCounterexampleBipartite_corona_bot_one_three_ne :
    (coronaCounterexampleBipartite.corona (⊥ : SimpleGraph (Fin 1))).kSudokuNumber 3 ≠
      Fintype.card (Fin 6) + 1 := by
  rw [kSudokuNumber_coronaCounterexampleBipartite_corona_bot_one_three]
  decide

end CoronaCounterexamples

end Papers.arxiv_2505_04920
