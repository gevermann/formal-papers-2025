module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arun J Manattu, Aparna Lakshmanan S, "An
   edge labeling of graphs from Rados partition regularity condition", arXiv:2502.11760,
   https://arxiv.org/abs/2502.11760v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.SierpinskiGraph
public import Papers.arxiv_2502_11760.BasicResults

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# Sierpiński Graphs and Sierpiński Gasket Graphs

Formalizes Section 5 of Manattu and Lakshmanan S (`arXiv:2502.11760v1`), proving via explicit
recursive edge labelings under standard Lean axioms that all Sierpiński graphs $S(n, 3)$ and all
Sierpiński gasket graphs $S_n$ ($n \ge 1$) are AR-graphs.

## Main declarations

- `Papers.arxiv_2502_11760.sierpinskiGraph`: The Sierpiński graph $S(n, 3)$ on `Fin n → Fin 3`,
  defined as `(⊤ : SimpleGraph (Fin 3)).sierpinskiGraph n`.
- `Papers.arxiv_2502_11760.degree_sierpinskiGraph_le_three`: Maximum degree bound
  `Δ(S(n, 3)) ≤ 3`.
- `Papers.arxiv_2502_11760.card_edgeFinset_sierpinskiGraph`: Exact edge count
  `#(sierpinskiGraph n).edgeFinset = 3 * (3 ^ n - 1) / 2`.
- `Papers.arxiv_2502_11760.odd_card_edgeFinset_sierpinskiGraph_iff`: Parity characterization
  `Odd #(sierpinskiGraph n).edgeFinset ↔ Odd n`.
- `Papers.arxiv_2502_11760.isARGraph_sierpinskiGraph`: Every $S(n, 3)$ is an AR-graph.
- `Papers.arxiv_2502_11760.GasketVertex`, `Papers.arxiv_2502_11760.sierpinskiGasketGraph`:
  The Sierpiński gasket graph $S_n$ obtained from $S(n, 3)$ via the involution `gasketPartner`.
- `Papers.arxiv_2502_11760.card_edgeFinset_sierpinskiGasketGraph`: Exact edge count
  `#(sierpinskiGasketGraph n).edgeFinset = 3 ^ n` for `1 ≤ n`.
- `Papers.arxiv_2502_11760.isARGraph_sierpinskiGasketGraph`: Every $S_n$ (`1 ≤ n`) is an
  AR-graph.

## Source correspondence

- `An_Edge_Labeling_arxiv.tex:327-355`: Definition of $S(n, 3)$, degree bound, edge count, and
  Theorem 5.1 (`sierpinskiGraph`, `degree_sierpinskiGraph_le_three`,
  `card_edgeFinset_sierpinskiGraph`, `isARGraph_sierpinskiGraph`).
- `An_Edge_Labeling_arxiv.tex:357-378`: Definition of $S_n$, edge count, and Theorem 5.2
  (`GasketVertex`, `sierpinskiGasketGraph`, `card_edgeFinset_sierpinskiGasketGraph`,
  `isARGraph_sierpinskiGasketGraph`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_11760

open Finset SimpleGraph

private abbrev wcons {n : ℕ} (b : Fin 3) (u : Fin n → Fin 3) : Fin (n + 1) → Fin 3 :=
  Fin.cons (α := fun _ ↦ Fin 3) b u

private lemma wcons_inj {n : ℕ} (b : Fin 3) : Function.Injective (@wcons n b) :=
  fun _ _ h ↦ funext fun j ↦ congrFun h j.succ

private lemma fin3_cases (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  fin_cases a <;> simp

private lemma one_le_add_two (m : ℕ) : 1 ≤ m + 2 := by omega

private lemma sym2_map_inj {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro e₁ e₂ h
  induction e₁ using Sym2.inductionOn with
  | hf a₁ b₁ =>
    induction e₂ using Sym2.inductionOn with
    | hf a₂ b₂ =>
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [hf h1, hf h2]
      exact Sym2.eq_swap

private def triPairWeight (w01 w02 w12 : ℕ) (a b : Fin 3) : ℕ :=
  match a.val, b.val with
  | 0, 1 | 1, 0 => w01
  | 0, 2 | 2, 0 => w02
  | 1, 2 | 2, 1 => w12
  | _, _ => 0

private lemma triPairWeight_symm (w01 w02 w12 : ℕ) (a b : Fin 3) :
    triPairWeight w01 w02 w12 a b = triPairWeight w01 w02 w12 b a := by
  fin_cases a <;> fin_cases b <;> rfl

@[simp] private lemma triPairWeight_01 (x y z : ℕ) : triPairWeight x y z 0 1 = x := rfl
@[simp] private lemma triPairWeight_10 (x y z : ℕ) : triPairWeight x y z 1 0 = x := rfl
@[simp] private lemma triPairWeight_02 (x y z : ℕ) : triPairWeight x y z 0 2 = y := rfl
@[simp] private lemma triPairWeight_20 (x y z : ℕ) : triPairWeight x y z 2 0 = y := rfl
@[simp] private lemma triPairWeight_12 (x y z : ℕ) : triPairWeight x y z 1 2 = z := rfl
@[simp] private lemma triPairWeight_21 (x y z : ℕ) : triPairWeight x y z 2 1 = z := rfl

private lemma dss_insert_pair {x y z : ℕ} (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (hsum : x + y ≠ z) : DistinctSubsetSums (insert z {x, y}) := by
  have heq : (insert z {x, y} : Finset ℕ) = {x, y, z} := by
    ext a; simp only [mem_insert, mem_singleton]; omega
  rw [heq]; exact (distinctSubsetSums_triple_of_lt hx hxy hyz).mpr hsum

private lemma dss_four_and_card {a₁ a₂ a₃ a₄ : ℕ} (h0 : 0 < a₁) (h12 : a₁ < a₂) (h23 : a₂ < a₃)
    (hsum : a₁ + a₂ ≠ a₃) (h4_pos : 0 < a₄) (h4_ne : a₄ ∉ ({a₁, a₂, a₃} : Finset ℕ))
    (hforb : a₄ ∉ forbiddenFourthValues a₁ a₂ a₃) :
    DistinctSubsetSums ({a₁, a₂, a₃, a₄} : Finset ℕ) ∧ #({a₁, a₂, a₃, a₄} : Finset ℕ) ≤ 4 :=
  ⟨(distinctSubsetSums_quadruple_iff h12 h23
    ((distinctSubsetSums_triple_of_lt h0 h12 h23).mpr hsum) h4_pos h4_ne).mpr hforb,
    (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))⟩

/-! ### Part 1: Sierpiński Graphs $S(n, 3)$ -/

/-- The Sierpiński graph $S(n, 3)$ on words `Fin n → Fin 3`, realized as the generalized
Sierpiński graph `(⊤ : SimpleGraph (Fin 3)).sierpinskiGraph n`. -/
abbrev sierpinskiGraph (n : ℕ) : SimpleGraph (Fin n → Fin 3) :=
  (⊤ : SimpleGraph (Fin 3)).sierpinskiGraph n

/-- Unapplied definitional equation for `sierpinskiGraph`. -/
lemma sierpinskiGraph_eq (n : ℕ) :
    sierpinskiGraph n = (⊤ : SimpleGraph (Fin 3)).sierpinskiGraph n := rfl

/-- Two words `u, v : Fin n → Fin 3` are adjacent in `sierpinskiGraph n` iff at their first
differing coordinate `h`, every coordinate `t > h` satisfies `u t = v h` and `v t = u h`. -/
lemma sierpinskiGraph_adj_iff {n : ℕ} {u v : Fin n → Fin 3} :
    (sierpinskiGraph n).Adj u v ↔
      ∃ h : Fin n, (∀ t < h, u t = v t) ∧ u h ≠ v h ∧ (∀ t > h, u t = v h ∧ v t = u h) := by
  simp [sierpinskiGraph]

private def sierpinskiBlockEdge (n : ℕ) (b : Fin 3)
    (e : (sierpinskiGraph n).edgeSet) : (sierpinskiGraph (n + 1)).edgeSet :=
  ⟨Sym2.map (wcons b) e.1, by
    rcases e with ⟨e, he⟩; induction e using Sym2.inductionOn with
    | hf u w =>
      exact (SimpleGraph.sierpinskiGraph_succ_adj_cons_iff (⊤ : SimpleGraph (Fin 3))
        n b b u w).mpr (Or.inl ⟨rfl, he⟩)⟩

private def sierpinskiBridgeSym2 (n : ℕ) : Sym2 (Fin 3) → Sym2 (Fin (n + 1) → Fin 3) :=
  Sym2.lift ⟨fun a b ↦ s(wcons a (Function.const (Fin n) b),
    wcons b (Function.const (Fin n) a)), fun _ _ ↦ Sym2.eq_swap⟩

private def sierpinskiBridgeEdge (n : ℕ)
    (e : (⊤ : SimpleGraph (Fin 3)).edgeSet) : (sierpinskiGraph (n + 1)).edgeSet :=
  ⟨sierpinskiBridgeSym2 n e.1, by
    rcases e with ⟨e, he⟩; induction e using Sym2.inductionOn with
    | hf a b =>
      exact (SimpleGraph.sierpinskiGraph_succ_adj_cons_iff (⊤ : SimpleGraph (Fin 3)) n a b
        (Function.const (Fin n) b) (Function.const (Fin n) a)).mpr (Or.inr ⟨he, rfl, rfl⟩)⟩

private noncomputable def sierpinskiEdgeEquiv (n : ℕ) :
    (Fin 3 × (sierpinskiGraph n).edgeSet) ⊕ (⊤ : SimpleGraph (Fin 3)).edgeSet ≃
      (sierpinskiGraph (n + 1)).edgeSet := by
  refine Equiv.ofBijective
    (Sum.elim (fun p ↦ sierpinskiBlockEdge n p.1 p.2) (sierpinskiBridgeEdge n)) ⟨?_, ?_⟩
  · rintro (⟨b₁, ⟨e₁, he₁⟩⟩ | ⟨e₁, he₁⟩) (⟨b₂, ⟨e₂, he₂⟩⟩ | ⟨e₂, he₂⟩) hF
    · have hval := congrArg Subtype.val hF
      have hb : b₁ = b₂ := by
        have hhead := congrArg (Sym2.map fun x : Fin (n + 1) → Fin 3 ↦ x 0) hval
        induction e₁ using Sym2.inductionOn with
        | hf _ _ =>
          induction e₂ using Sym2.inductionOn with
          | hf _ _ => rcases Sym2.eq_iff.mp hhead with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
      subst hb
      have he := sym2_map_inj (wcons_inj b₁) hval; subst he; rfl
    · exfalso
      have hhead :=
        congrArg (Sym2.map fun v : Fin (n + 1) → Fin 3 ↦ v 0) (congrArg Subtype.val hF)
      induction e₁ using Sym2.inductionOn with
      | hf u w =>
        induction e₂ using Sym2.inductionOn with
        | hf a c =>
          have hac : a ≠ c := he₂
          change s(b₁, b₁) = s(a, c) at hhead
          rcases Sym2.eq_iff.mp hhead with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hac (h1.symm.trans h2)
          · exact hac (h2.symm.trans h1)
    · exfalso
      have hhead :=
        congrArg (Sym2.map fun v : Fin (n + 1) → Fin 3 ↦ v 0) (congrArg Subtype.val hF)
      induction e₁ using Sym2.inductionOn with
      | hf a c =>
        induction e₂ using Sym2.inductionOn with
        | hf u w =>
          have hac : a ≠ c := he₁
          change s(a, c) = s(b₂, b₂) at hhead
          rcases Sym2.eq_iff.mp hhead with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hac (h1.trans h2.symm)
    · have hhead :=
        congrArg (Sym2.map fun v : Fin (n + 1) → Fin 3 ↦ v 0) (congrArg Subtype.val hF)
      have he : e₁ = e₂ := by
        induction e₁ using Sym2.inductionOn with
        | hf _ _ => induction e₂ using Sym2.inductionOn with | hf _ _ => exact hhead
      subst he; rfl
  · rintro ⟨e, he⟩; induction e using Sym2.inductionOn with
    | hf x y =>
      by_cases hxy : x 0 = y 0
      · refine ⟨Sum.inl (x 0, ⟨s(Fin.tail x, Fin.tail y),
          (SimpleGraph.sierpinskiGraph_succ_adj_of_head_eq hxy).mp he⟩), Subtype.ext ?_⟩
        change s(wcons (x 0) (Fin.tail x), wcons (x 0) (Fin.tail y)) = s(x, y)
        dsimp only [wcons]; rw [Fin.cons_self_tail, hxy, Fin.cons_self_tail]
      · obtain ⟨hadj0, htx, hty⟩ := (SimpleGraph.sierpinskiGraph_succ_adj_of_head_ne hxy).mp he
        refine ⟨Sum.inr ⟨s(x 0, y 0), hadj0⟩, Subtype.ext ?_⟩
        change s(wcons (x 0) (Function.const (Fin n) (y 0)),
          wcons (y 0) (Function.const (Fin n) (x 0))) = s(x, y)
        dsimp only [wcons]; rw [← htx, ← hty, Fin.cons_self_tail, Fin.cons_self_tail]

@[simp] private lemma sierpinskiEdgeEquiv_inl (n : ℕ) (b : Fin 3)
    (e : (sierpinskiGraph n).edgeSet) :
    sierpinskiEdgeEquiv n (Sum.inl (b, e)) = sierpinskiBlockEdge n b e := rfl

@[simp] private lemma sierpinskiEdgeEquiv_inr (n : ℕ) (e : (⊤ : SimpleGraph (Fin 3)).edgeSet) :
    sierpinskiEdgeEquiv n (Sum.inr e) = sierpinskiBridgeEdge n e := rfl

private lemma card_top_fin3_edgeSet : Fintype.card (⊤ : SimpleGraph (Fin 3)).edgeSet = 3 := by
  rw [← Set.toFinset_card, ← edgeFinset, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  decide

private lemma card_edgeFinset_sierpinskiGraph_succ (n : ℕ) :
    #(sierpinskiGraph (n + 1)).edgeFinset = 3 * #(sierpinskiGraph n).edgeFinset + 3 := by
  simp only [edgeFinset, Set.toFinset_card]
  rw [← Fintype.card_congr (sierpinskiEdgeEquiv n), Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, card_top_fin3_edgeSet]

/-- The Sierpiński graph $S(n, 3)$ has `3 * (3 ^ n - 1) / 2` edges for every `n : ℕ`. -/
theorem card_edgeFinset_sierpinskiGraph (n : ℕ) :
    #(sierpinskiGraph n).edgeFinset = 3 * (3 ^ n - 1) / 2 := by
  have hdvd (k : ℕ) : 2 ∣ 3 ^ k - 1 := by
    induction k with
    | zero => decide
    | succ q ih =>
      obtain ⟨m, hm⟩ := ih
      have := Nat.one_le_pow q 3 (by omega)
      exact ⟨3 * m + 1, by rw [pow_succ']; omega⟩
  induction n with
  | zero => simp [sierpinskiGraph]
  | succ k ih =>
    rw [card_edgeFinset_sierpinskiGraph_succ, ih]
    obtain ⟨m, hm⟩ := hdvd k
    have := Nat.one_le_pow k 3 (by omega)
    rw [pow_succ']; omega

/-- The number of edges of $S(n, 3)$ is odd if and only if `n` is odd. -/
theorem odd_card_edgeFinset_sierpinskiGraph_iff (n : ℕ) :
    Odd #(sierpinskiGraph n).edgeFinset ↔ Odd n := by
  induction n with
  | zero => simp [card_edgeFinset_sierpinskiGraph]
  | succ k ih =>
    rw [card_edgeFinset_sierpinskiGraph_succ]
    rw [Nat.odd_iff, Nat.odd_iff] at ih ⊢; omega

private lemma neighborFinset_sierpinskiGraph_cons_of_not_const {n : ℕ} (b : Fin 3)
    (u : Fin n → Fin 3) (hnc : ∀ c : Fin 3, c ≠ b → u ≠ Function.const (Fin n) c) :
    (sierpinskiGraph (n + 1)).neighborFinset (wcons b u) =
      ((sierpinskiGraph n).neighborFinset u).image (wcons b) := by
  ext y; simp only [mem_neighborFinset, mem_image]
  refine ⟨fun hadj ↦ ?_, fun ⟨w, hw, hy⟩ ↦ hy ▸
    (SimpleGraph.sierpinskiGraph_succ_adj_cons_iff (⊤ : SimpleGraph (Fin 3))
      n b b u w).mpr (Or.inl ⟨rfl, hw⟩)⟩
  rw [← Fin.cons_self_tail y] at hadj ⊢
  rcases (SimpleGraph.sierpinskiGraph_succ_adj_cons_iff (⊤ : SimpleGraph (Fin 3))
      n b (y 0) u (Fin.tail y)).mp hadj with ⟨hb, htail⟩ | ⟨hne, hu, _⟩
  · exact ⟨Fin.tail y, htail, hb ▸ rfl⟩
  · exact False.elim (hnc (y 0) (Ne.symm hne) hu)

private lemma neighborFinset_sierpinskiGraph_cons_const {n : ℕ} (hn : 1 ≤ n)
    {b c : Fin 3} (hbc : c ≠ b) :
    (sierpinskiGraph (n + 1)).neighborFinset (wcons b (Function.const (Fin n) c)) =
      insert (wcons c (Function.const (Fin n) b))
        (((sierpinskiGraph n).neighborFinset (Function.const (Fin n) c)).image (wcons b)) := by
  ext y; simp only [mem_neighborFinset, mem_insert, mem_image]
  constructor
  · intro hadj; rw [← Fin.cons_self_tail y] at hadj ⊢
    rcases (SimpleGraph.sierpinskiGraph_succ_adj_cons_iff (⊤ : SimpleGraph (Fin 3))
        n b (y 0) (Function.const (Fin n) c) (Fin.tail y)).mp hadj with ⟨hb, htail⟩ | ⟨_, hu, hy⟩
    · exact Or.inr ⟨Fin.tail y, htail, hb ▸ rfl⟩
    · have hc : c = y 0 := congrFun hu ⟨0, hn⟩
      left; rw [hc, hy]
  · rintro (rfl | ⟨w, hw, rfl⟩)
    · exact (SimpleGraph.sierpinskiGraph_succ_adj_cons_iff (⊤ : SimpleGraph (Fin 3))
        n b c _ _).mpr (Or.inr ⟨hbc.symm, rfl, rfl⟩)
    · exact (SimpleGraph.sierpinskiGraph_succ_adj_cons_iff (⊤ : SimpleGraph (Fin 3))
        n b b _ w).mpr (Or.inl ⟨rfl, hw⟩)

private lemma degree_sierpinskiGraph_const {n : ℕ} (hn : 1 ≤ n) (a : Fin 3) :
    (sierpinskiGraph n).degree (Function.const (Fin n) a) = 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m generalizing a with
  | zero => fin_cases a <;> decide
  | succ k ih =>
    have hconst : Function.const (Fin (k + 2)) a = wcons a (Function.const (Fin (k + 1)) a) := by
      ext i; cases i using Fin.cases <;> rfl
    have hnc : ∀ c : Fin 3, c ≠ a →
        Function.const (Fin (k + 1)) a ≠ Function.const (Fin (k + 1)) c :=
      fun c hca h ↦ hca (congrFun h 0).symm
    rw [SimpleGraph.degree, hconst, neighborFinset_sierpinskiGraph_cons_of_not_const a _ hnc,
      card_image_of_injective _ (wcons_inj a)]
    exact ih a (Nat.succ_pos k)

/-- Every vertex of $S(n, 3)$ has degree at most `3`. -/
theorem degree_sierpinskiGraph_le_three (n : ℕ) (u : Fin n → Fin 3) :
    (sierpinskiGraph n).degree u ≤ 3 := by
  induction n with
  | zero => simp [SimpleGraph.degree]
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · have hu : u = Function.const (Fin 1) (u 0) := funext fun i ↦ by rw [Fin.eq_zero i]; rfl
      rw [hu, degree_sierpinskiGraph_const (le_refl 1) (u 0)]; omega
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      rw [(Fin.cons_self_tail u).symm]
      by_cases hex : ∃ c : Fin 3, c ≠ u 0 ∧ Fin.tail u = Function.const (Fin m) c
      · obtain ⟨c, hc, htu⟩ := hex
        rw [SimpleGraph.degree, htu, neighborFinset_sierpinskiGraph_cons_const hm1 hc]
        refine (card_insert_le _ _).trans ?_
        rw [card_image_of_injective _ (wcons_inj (u 0))]
        have hdeg := degree_sierpinskiGraph_const hm1 c
        rw [SimpleGraph.degree] at hdeg; omega
      · push Not at hex
        rw [SimpleGraph.degree, neighborFinset_sierpinskiGraph_cons_of_not_const (u 0) _ hex,
          card_image_of_injective _ (wcons_inj (u 0))]
        exact ih (Fin.tail u)

/-! #### Explicit Recursive Labeling of $S(n, 3)$ -/

private def sierpinskiWeightTwo (u v : Fin 2 → Fin 3) : ℕ :=
  if u 0 = v 0 then
    (![triPairWeight 1 2 5, triPairWeight 6 3 7, triPairWeight 4 8 9] :
      Fin 3 → Fin 3 → Fin 3 → ℕ) (u 0) (u 1) (v 1)
  else
    triPairWeight 10 11 12 (u 0) (v 0)

private def sierpinskiBridgeWeight (n : ℕ) (a b : Fin 3) : ℕ :=
  let α := 3 * (3 ^ n - 1) / 2
  if Even (n + 1) then
    triPairWeight (3 * α + 1) (3 * α + 2) (3 * α + 3) a b
  else
    triPairWeight (3 * α + 1) (3 * α + 3) (3 * α + 2) a b

private def sierpinskiWeight : (n : ℕ) → (Fin n → Fin 3) → (Fin n → Fin 3) → ℕ
  | 0, _, _ => 0
  | 1, u, v => triPairWeight 1 2 3 (u 0) (v 0)
  | 2, u, v => sierpinskiWeightTwo u v
  | m + 3, x, y =>
    let α := 3 * (3 ^ (m + 2) - 1) / 2
    if x 0 = y 0 then
      (x 0).val * α + sierpinskiWeight (m + 2) (Fin.tail x) (Fin.tail y)
    else
      sierpinskiBridgeWeight (m + 2) (x 0) (y 0)

private lemma sierpinskiWeight_symm :
    ∀ (n : ℕ) (x y : Fin n → Fin 3), sierpinskiWeight n x y = sierpinskiWeight n y x
  | 0, _, _ => rfl
  | 1, u, v => triPairWeight_symm 1 2 3 (u 0) (v 0)
  | 2, u, v => by
    dsimp only [sierpinskiWeight, sierpinskiWeightTwo]
    by_cases h : u 0 = v 0
    · simp only [h, ↓reduceIte]
      rcases fin3_cases (v 0) with hb | hb | hb <;> rw [hb] <;>
        exact triPairWeight_symm _ _ _ (u 1) (v 1)
    · simp only [h, Ne.symm h, ↓reduceIte]; exact triPairWeight_symm 10 11 12 (u 0) (v 0)
  | m + 3, x, y => by
    dsimp only [sierpinskiWeight]
    by_cases h : x 0 = y 0
    · simp only [h, ↓reduceIte, sierpinskiWeight_symm (m + 2)]
    · simp only [h, Ne.symm h, ↓reduceIte, sierpinskiBridgeWeight]
      split_ifs <;> exact triPairWeight_symm _ _ _ (x 0) (y 0)

private def sierpinskiLabeling (n : ℕ) : (sierpinskiGraph n).EdgeLabeling ℕ :=
  fun e ↦ Sym2.lift ⟨sierpinskiWeight n, sierpinskiWeight_symm n⟩ e.1

private lemma incidentLabelFinset_sierpinskiLabeling_eq (n : ℕ) (x : Fin n → Fin 3) :
    incidentLabelFinset (sierpinskiGraph n) (sierpinskiLabeling n) x =
      ((sierpinskiGraph n).neighborFinset x).image (sierpinskiWeight n x) := by
  ext c; simp [mem_incidentLabelFinset_iff, mem_neighborFinset, sierpinskiLabeling]

private lemma isARLabeling_sierpinskiTwo :
    IsARLabelingWithBound (sierpinskiGraph 2) (sierpinskiLabeling 2) 12 ∧
      incidentLabelFinset (sierpinskiGraph 2) (sierpinskiLabeling 2)
        (Function.const (Fin 2) 0) = {1, 2} ∧
      (∃ k₁, incidentLabelFinset (sierpinskiGraph 2) (sierpinskiLabeling 2)
        (Function.const (Fin 2) 1) = {k₁, k₁ + 1}) ∧
      (∃ k₂, incidentLabelFinset (sierpinskiGraph 2) (sierpinskiLabeling 2)
        (Function.const (Fin 2) 2) = {k₂, k₂ + 1}) := by
  have hinj : Function.Injective (sierpinskiLabeling 2) := by
    intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ heq; apply Subtype.ext; decide +revert
  have hbnd : ∀ e : (sierpinskiGraph 2).edgeSet,
      1 ≤ sierpinskiLabeling 2 e ∧ sierpinskiLabeling 2 e ≤ 12 := by
    rintro ⟨e, he⟩; decide +revert
  have har : ∀ v : Fin 2 → Fin 3, IsARVertex (sierpinskiGraph 2) (sierpinskiLabeling 2) v := by
    intro v
    rw [isARVertex_iff_incidentLabelFinset hinj, distinctSubsetSums_def,
      incidentLabelFinset_sierpinskiLabeling_eq]
    intro S hS T hT hsum; decide +revert
  rw [isARLabelingWithBound_def, isARLabeling_def]
  refine ⟨⟨⟨hinj, har⟩, hbnd⟩, ?_, ⟨6, ?_⟩, ⟨8, ?_⟩⟩ <;>
    (rw [incidentLabelFinset_sierpinskiLabeling_eq]; decide)

private lemma sierpinskiBridgeWeight_bounds (m : ℕ) {a b : Fin 3} (hab : a ≠ b) :
    3 * (3 * (3 ^ (m + 2) - 1) / 2) + 1 ≤ sierpinskiBridgeWeight (m + 2) a b ∧
      sierpinskiBridgeWeight (m + 2) a b ≤ 3 * (3 * (3 ^ (m + 2) - 1) / 2) + 3 := by
  dsimp only [sierpinskiBridgeWeight]
  split_ifs <;> (fin_cases a <;> fin_cases b <;> simp_all [triPairWeight])

private lemma sierpinskiBridgeWeight_inj (m : ℕ) :
    Function.Injective (fun e : (⊤ : SimpleGraph (Fin 3)).edgeSet ↦
      sierpinskiLabeling (m + 3) (sierpinskiBridgeEdge (m + 2) e)) := by
  rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ heq; apply Subtype.ext
  induction e₁ using Sym2.inductionOn with
  | hf a₁ b₁ =>
    induction e₂ using Sym2.inductionOn with
    | hf a₂ b₂ =>
      have h1 : a₁ ≠ b₁ := he₁; have h2 : a₂ ≠ b₂ := he₂
      dsimp only [sierpinskiBridgeEdge, sierpinskiBridgeSym2, sierpinskiLabeling, Sym2.lift_mk,
        sierpinskiWeight] at heq
      simp only [wcons, Fin.cons_zero, h1, h2, ↓reduceIte, sierpinskiBridgeWeight] at heq
      by_cases hev : Even (m + 3) <;> simp only [hev, ↓reduceIte] at heq <;>
        (fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
          simp_all [triPairWeight])

private lemma sierpinski_inductive_step (m : ℕ) :
    IsARLabelingWithBound (sierpinskiGraph (m + 2)) (sierpinskiLabeling (m + 2))
        (3 * (3 ^ (m + 2) - 1) / 2) ∧
      incidentLabelFinset (sierpinskiGraph (m + 2)) (sierpinskiLabeling (m + 2))
        (Function.const (Fin (m + 2)) 0) = {1, 2} ∧
      (∃ k₁, incidentLabelFinset (sierpinskiGraph (m + 2)) (sierpinskiLabeling (m + 2))
        (Function.const (Fin (m + 2)) 1) = {k₁, k₁ + 1}) ∧
      (∃ k₂, incidentLabelFinset (sierpinskiGraph (m + 2)) (sierpinskiLabeling (m + 2))
        (Function.const (Fin (m + 2)) 2) = {k₂, k₂ + 1}) := by
  induction m with
  | zero => simpa using isARLabeling_sierpinskiTwo
  | succ m ih =>
    obtain ⟨har_ih, hc0, ⟨k₁, hc1⟩, ⟨k₂, hc2⟩⟩ := ih
    obtain ⟨⟨hinj, har⟩, hbnd⟩ :=
      (isARLabelingWithBound_def.mp har_ih).imp_left isARLabeling_def.mp
    set α := 3 * (3 ^ (m + 2) - 1) / 2 with hα_def
    have hα_ge : 12 ≤ α := by
      have : 3 ^ 2 ≤ 3 ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [hα_def]; omega
    have hα_succ : 3 * (3 ^ (m + 1 + 2) - 1) / 2 = 3 * α + 3 := by
      rw [← card_edgeFinset_sierpinskiGraph (m + 3), card_edgeFinset_sierpinskiGraph_succ,
        card_edgeFinset_sierpinskiGraph, ← hα_def]
    have hodd_iff : Odd α ↔ Odd (m + 2) := by
      simpa [card_edgeFinset_sierpinskiGraph, ← hα_def] using
        odd_card_edgeFinset_sierpinskiGraph_iff (m + 2)
    have hpar : (Even (m + 2 + 1) ∧ Odd α) ∨ (¬Even (m + 2 + 1) ∧ Even α) := by
      rcases Nat.even_or_odd (m + 2) with ⟨q, hq⟩ | ⟨q, hq⟩
      · refine Or.inr ⟨fun ⟨r, hr⟩ ↦ by omega, ?_⟩
        rcases Nat.even_or_odd α with he | hoα
        · exact he
        · obtain ⟨r, hr⟩ := hodd_iff.mp hoα; omega
      · exact Or.inl ⟨⟨q + 1, by omega⟩, hodd_iff.mpr ⟨q, hq⟩⟩
    have hcorner_bnd {c : Fin 3} {k : ℕ}
        (hk : incidentLabelFinset (sierpinskiGraph (m + 2)) (sierpinskiLabeling (m + 2))
          (Function.const (Fin (m + 2)) c) = {k, k + 1}) : 1 ≤ k ∧ k + 1 ≤ α := by
      obtain ⟨w₁, hw₁, heq₁⟩ := mem_incidentLabelFinset_iff.mp (hk ▸ mem_insert_self k {k + 1})
      obtain ⟨w₂, hw₂, heq₂⟩ := mem_incidentLabelFinset_iff.mp
        (hk ▸ mem_insert_of_mem (mem_singleton_self (k + 1)))
      exact ⟨heq₁ ▸ (hbnd ⟨s(_, w₁), hw₁⟩).1, heq₂ ▸ (hbnd ⟨s(_, w₂), hw₂⟩).2⟩
    have hk₁_bnd := hcorner_bnd hc1; have hk₂_bnd := hcorner_bnd hc2
    have hblk_val (b : Fin 3) (e : (sierpinskiGraph (m + 2)).edgeSet) :
        sierpinskiLabeling (m + 3) (sierpinskiBlockEdge (m + 2) b e) =
          b.val * α + sierpinskiLabeling (m + 2) e := by
      rcases e with ⟨e, he⟩; induction e using Sym2.inductionOn with
      | hf u w => simp [sierpinskiBlockEdge, sierpinskiLabeling, sierpinskiWeight, ← hα_def]
    have hbr_low (e : (⊤ : SimpleGraph (Fin 3)).edgeSet) :
        3 * α + 1 ≤ sierpinskiLabeling (m + 3) (sierpinskiBridgeEdge (m + 2) e) ∧
          sierpinskiLabeling (m + 3) (sierpinskiBridgeEdge (m + 2) e) ≤ 3 * α + 3 := by
      rcases e with ⟨e, he⟩; induction e using Sym2.inductionOn with
      | hf a c =>
        have hac : a ≠ c := he
        simpa [sierpinskiBridgeEdge, sierpinskiBridgeSym2, sierpinskiLabeling, sierpinskiWeight,
          hac, ← hα_def] using sierpinskiBridgeWeight_bounds m hac
    have hinj_succ : Function.Injective (sierpinskiLabeling (m + 3)) := by
      intro e₁ e₂ heq
      obtain ⟨s₁, rfl⟩ := (sierpinskiEdgeEquiv (m + 2)).surjective e₁
      obtain ⟨s₂, rfl⟩ := (sierpinskiEdgeEquiv (m + 2)).surjective e₂
      congr 1
      rcases s₁ with ⟨b₁, e₁'⟩ | e₁' <;> rcases s₂ with ⟨b₂, e₂'⟩ | e₂'
      · simp only [sierpinskiEdgeEquiv_inl, hblk_val] at heq
        have h1 := hbnd e₁'; have h2 := hbnd e₂'
        have hb_eq : b₁ = b₂ := by
          rcases fin3_cases b₁ with rfl | rfl | rfl <;>
            rcases fin3_cases b₂ with rfl | rfl | rfl <;>
            simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, one_mul,
              zero_add] at heq <;>
            first | rfl | omega
        subst hb_eq; exact congrArg (fun e ↦ Sum.inl (b₁, e)) (hinj (by omega))
      · exfalso; simp only [sierpinskiEdgeEquiv_inl, sierpinskiEdgeEquiv_inr, hblk_val] at heq
        have h1 := hbnd e₁'; have h2 := hbr_low e₂'
        have : b₁.val * α ≤ 2 * α := Nat.mul_le_mul_right α (by omega)
        omega
      · exfalso; simp only [sierpinskiEdgeEquiv_inl, sierpinskiEdgeEquiv_inr, hblk_val] at heq
        have h1 := hbnd e₂'; have h2 := hbr_low e₁'
        have : b₂.val * α ≤ 2 * α := Nat.mul_le_mul_right α (by omega)
        omega
      · simp only [sierpinskiEdgeEquiv_inr] at heq
        exact congrArg Sum.inr (sierpinskiBridgeWeight_inj m heq)
    have hbnd_succ (e : (sierpinskiGraph (m + 3)).edgeSet) :
        1 ≤ sierpinskiLabeling (m + 3) e ∧ sierpinskiLabeling (m + 3) e ≤ 3 * α + 3 := by
      obtain ⟨⟨b, e'⟩ | e', rfl⟩ := (sierpinskiEdgeEquiv (m + 2)).surjective e
      · simp only [sierpinskiEdgeEquiv_inl, hblk_val]
        have h1 := hbnd e'
        have : b.val * α ≤ 2 * α := Nat.mul_le_mul_right α (by omega)
        omega
      · simp only [sierpinskiEdgeEquiv_inr]; have h1 := hbr_low e'; omega
    have hinc_nc (b : Fin 3) (u : Fin (m + 2) → Fin 3)
        (hnc : ∀ c : Fin 3, c ≠ b → u ≠ Function.const (Fin (m + 2)) c) :
        incidentLabelFinset (sierpinskiGraph (m + 3)) (sierpinskiLabeling (m + 3)) (wcons b u) =
          (incidentLabelFinset (sierpinskiGraph (m + 2)) (sierpinskiLabeling (m + 2)) u).image
            (b.val * α + ·) := by
      rw [incidentLabelFinset_sierpinskiLabeling_eq, incidentLabelFinset_sierpinskiLabeling_eq,
        neighborFinset_sierpinskiGraph_cons_of_not_const b u hnc, image_image, image_image]
      exact image_congr fun w _ ↦ by simp [sierpinskiWeight, ← hα_def]
    have hinc_c {b c : Fin 3} (hcb : c ≠ b) :
        incidentLabelFinset (sierpinskiGraph (m + 3)) (sierpinskiLabeling (m + 3))
          (wcons b (Function.const (Fin (m + 2)) c)) =
          insert (sierpinskiBridgeWeight (m + 2) b c)
            ((incidentLabelFinset (sierpinskiGraph (m + 2)) (sierpinskiLabeling (m + 2))
              (Function.const (Fin (m + 2)) c)).image (b.val * α + ·)) := by
      rw [incidentLabelFinset_sierpinskiLabeling_eq, incidentLabelFinset_sierpinskiLabeling_eq,
        neighborFinset_sierpinskiGraph_cons_const (one_le_add_two m) hcb, image_insert,
        image_image, image_image]
      congr 1
      · simp [sierpinskiWeight, hcb.symm]
      · exact image_congr fun w _ ↦ by simp [sierpinskiWeight, ← hα_def]
    have hconst_eq (b : Fin 3) :
        Function.const (Fin (m + 3)) b = wcons b (Function.const (Fin (m + 2)) b) := by
      ext i; cases i using Fin.cases <;> rfl
    have hconst_nc (b c : Fin 3) (hcb : c ≠ b) :
        Function.const (Fin (m + 2)) b ≠ Function.const (Fin (m + 2)) c :=
      fun heq ↦ hcb (congrFun heq 0).symm
    have har_succ (x : Fin (m + 3) → Fin 3) :
        IsARVertex (sierpinskiGraph (m + 3)) (sierpinskiLabeling (m + 3)) x := by
      have hx : x = wcons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
      rw [isARVertex_iff_incidentLabelFinset hinj_succ, hx]
      by_cases hex : ∃ c : Fin 3, c ≠ x 0 ∧ Fin.tail x = Function.const (Fin (m + 2)) c
      · obtain ⟨c, hc, htx⟩ := hex
        rw [htx, hinc_c hc]
        rcases fin3_cases (x 0) with hb | hb | hb <;> rw [hb] at hc ⊢ <;>
          rcases fin3_cases c with rfl | rfl | rfl
        all_goals try exact absurd rfl hc
        all_goals
          (try rw [hc0]); (try rw [hc1]); (try rw [hc2])
          dsimp only [sierpinskiBridgeWeight]; rw [← hα_def]
          rcases hpar with ⟨hev, q, hq⟩ | ⟨hnev, q, hq⟩
          · simp only [hev, ↓reduceIte, triPairWeight_01, triPairWeight_10, triPairWeight_02,
              triPairWeight_20, triPairWeight_12, triPairWeight_21, image_insert, image_singleton,
              Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, one_mul, zero_add]
            exact dss_insert_pair (by omega) (by omega) (by omega) (by omega)
          · simp only [hnev, ↓reduceIte, triPairWeight_01, triPairWeight_10, triPairWeight_02,
              triPairWeight_20, triPairWeight_12, triPairWeight_21, image_insert, image_singleton,
              Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, one_mul, zero_add]
            exact dss_insert_pair (by omega) (by omega) (by omega) (by omega)
      · push Not at hex
        rw [hinc_nc (x 0) (Fin.tail x) hex]
        have hu_dss := (isARVertex_iff_incidentLabelFinset hinj).mp (har (Fin.tail x))
        have hu_card :
            #(incidentLabelFinset (sierpinskiGraph (m + 2))
              (sierpinskiLabeling (m + 2)) (Fin.tail x)) ≤ 4 := by
          rw [card_incidentLabelFinset hinj]
          exact (degree_sierpinskiGraph_le_three (m + 2) (Fin.tail x)).trans (by omega)
        rcases fin3_cases (x 0) with hb | hb | hb <;> rw [hb]
        · simpa using hu_dss
        · refine distinctSubsetSums_shift_of_card_le_four hu_card hu_dss fun y hy ↦ ?_
          obtain ⟨w, hw, rfl⟩ := mem_incidentLabelFinset_iff.mp hy
          simpa using (hbnd ⟨s(Fin.tail x, w), hw⟩).2
        · refine distinctSubsetSums_shift_of_card_le_four hu_card hu_dss fun y hy ↦ ?_
          obtain ⟨w, hw, rfl⟩ := mem_incidentLabelFinset_iff.mp hy
          have := (hbnd ⟨s(Fin.tail x, w), hw⟩).2; simp only [Fin.val_two]; omega
    rw [hα_succ, isARLabelingWithBound_def, isARLabeling_def]
    refine ⟨⟨⟨hinj_succ, har_succ⟩, hbnd_succ⟩, ?_, ⟨α + k₁, ?_⟩, ⟨2 * α + k₂, ?_⟩⟩
    · rw [hconst_eq 0, hinc_nc 0 _ (hconst_nc 0), hc0]; simp
    · rw [hconst_eq 1, hinc_nc 1 _ (hconst_nc 1), hc1]; simp [add_assoc]
    · rw [hconst_eq 2, hinc_nc 2 _ (hconst_nc 2), hc2]; simp [add_assoc]

/-- Every Sierpiński graph $S(n, 3)$ (`sierpinskiGraph n`) is an AR-graph. -/
theorem isARGraph_sierpinskiGraph (n : ℕ) : IsARGraph (sierpinskiGraph n) := by
  match n with
  | 0 =>
    rw [isARGraph_def]
    refine ⟨sierpinskiLabeling 0, ?_⟩
    rw [isARLabelingWithBound_def, isARLabeling_def]
    refine ⟨⟨fun ⟨_, he⟩ ↦ by simp [sierpinskiGraph] at he, fun v ↦ ?_⟩,
      fun ⟨_, he⟩ ↦ by simp [sierpinskiGraph] at he⟩
    rw [isARVertex_def]; intro S T _
    have : IsEmpty {e : Sym2 (Fin 0 → Fin 3) // e ∈ (sierpinskiGraph 0).incidenceSet v} :=
      ⟨fun ⟨e, he⟩ ↦ by
        have := (sierpinskiGraph 0).incidenceSet_subset v he; simp [sierpinskiGraph] at this⟩
    exact Subsingleton.elim S T
  | 1 =>
    have hinj : Function.Injective (sierpinskiLabeling 1) := by
      intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ heq; apply Subtype.ext; decide +revert
    have hbnd : ∀ e : (sierpinskiGraph 1).edgeSet,
        1 ≤ sierpinskiLabeling 1 e ∧ sierpinskiLabeling 1 e ≤ 3 := by
      rintro ⟨e, he⟩; decide +revert
    have hcard : #(sierpinskiGraph 1).edgeFinset = 3 := card_edgeFinset_sierpinskiGraph 1
    rw [isARGraph_def]; refine ⟨sierpinskiLabeling 1, ?_⟩
    rw [isARLabelingWithBound_def, isARLabeling_def]
    refine ⟨⟨hinj, fun v ↦ isARVertex_of_degree_le_two hinj (fun e ↦ (hbnd e).1) ?_⟩,
      fun e ↦ by rw [hcard]; exact hbnd e⟩
    have hv : v = Function.const (Fin 1) (v 0) := funext fun i ↦ by rw [Fin.eq_zero i]; rfl
    rw [hv, degree_sierpinskiGraph_const (le_refl 1) (v 0)]
  | m + 2 =>
    rw [isARGraph_def, card_edgeFinset_sierpinskiGraph]
    exact ⟨sierpinskiLabeling (m + 2), (sierpinski_inductive_step m).1⟩

/-! ### Part 2: Sierpiński Gasket Graphs $S_n$ -/

/-- Canonical partner involution on words `Fin n → Fin 3` pairing opposite endpoints of every
non-bottom bridge edge in $S(n, 3)$ and fixing the three constant corner words. -/
def gasketPartner : {n : ℕ} → (Fin n → Fin 3) → (Fin n → Fin 3)
  | 0, x => x
  | 1, x => x
  | m + 2, x =>
    if Fin.tail x = Function.const (Fin (m + 1)) (x 1) then
      wcons (x 1) (Function.const (Fin (m + 1)) (x 0))
    else
      wcons (x 0) (gasketPartner (Fin.tail x))

private lemma gasketPartner_const : ∀ (n : ℕ) (a : Fin 3),
    gasketPartner (Function.const (Fin n) a) = Function.const (Fin n) a
  | 0, _ => rfl
  | 1, _ => rfl
  | m + 2, a => by
    have htail : Fin.tail (Function.const (Fin (m + 2)) a) = Function.const (Fin (m + 1)) a := rfl
    simp only [gasketPartner, htail, Function.const_apply, ↓reduceIte]
    ext i; cases i using Fin.cases <;> rfl

private lemma gasketPartner_eq_const_iff : ∀ {n : ℕ} {x : Fin n → Fin 3} {a : Fin 3},
    gasketPartner x = Function.const (Fin n) a ↔ x = Function.const (Fin n) a
  | 0, _, _ => ⟨fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
  | 1, _, _ => Iff.rfl
  | m + 2, x, a => by
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ gasketPartner_const (m + 2) a⟩
    dsimp only [gasketPartner] at h; split_ifs at h with htail
    · have hx1 : x 1 = a := congrFun h 0
      have hx0 : x 0 = a := congrFun h 1
      rw [← Fin.cons_self_tail x, htail, hx0, hx1]
      ext i; cases i using Fin.cases <;> rfl
    · exfalso
      have htx := gasketPartner_eq_const_iff.mp (funext fun j ↦ congrFun h j.succ)
      have h1 : x 1 = a := congrFun htx 0
      rw [← h1] at htx; exact htail htx

/-- `gasketPartner` is an involution on `Fin n → Fin 3` for every `n : ℕ`. -/
theorem gasketPartner_involutive : ∀ (n : ℕ), Function.Involutive (@gasketPartner n)
  | 0, _ => rfl
  | 1, _ => rfl
  | m + 2, x => by
    change gasketPartner (if Fin.tail x = Function.const (Fin (m + 1)) (x 1) then
      wcons (x 1) (Function.const (Fin (m + 1)) (x 0))
    else wcons (x 0) (gasketPartner (Fin.tail x))) = x
    split_ifs with htail
    · have h2 : Fin.tail (wcons (x 1) (Function.const (Fin (m + 1)) (x 0))) =
          Function.const (Fin (m + 1)) (wcons (x 1) (Function.const (Fin (m + 1)) (x 0)) 1) := rfl
      dsimp only [gasketPartner]; simp only [h2, ↓reduceIte]
      change wcons (x 0) (Function.const (Fin (m + 1)) (x 1)) = x
      dsimp only [wcons]; rw [← htail, Fin.cons_self_tail]
    · set y := wcons (x 0) (gasketPartner (Fin.tail x))
      have hyt : Fin.tail y ≠ Function.const (Fin (m + 1)) (y 1) := fun hyc ↦ by
        have htx := gasketPartner_eq_const_iff.mp hyc
        have hx1 : x 1 = y 1 := congrFun htx 0
        rw [← hx1] at htx; exact htail htx
      dsimp only [gasketPartner]; simp only [hyt, ↓reduceIte]
      change wcons (x 0) (gasketPartner (gasketPartner (Fin.tail x))) = x
      rw [gasketPartner_involutive (m + 1)]; exact Fin.cons_self_tail x

/-- Equivalence relation on `Fin n → Fin 3` identifying each word `x` with `gasketPartner x`. -/
def gasketSetoid (n : ℕ) : Setoid (Fin n → Fin 3) where
  r x y := x = y ∨ y = gasketPartner x
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro x _ (rfl | rfl)
        exacts [Or.inl rfl, Or.inr (gasketPartner_involutive n x).symm]
      trans := by
        rintro x _ _ (rfl | rfl) (rfl | rfl)
        exacts [Or.inl rfl, Or.inr rfl, Or.inr rfl, Or.inl (gasketPartner_involutive n x).symm] }

instance instDecidableRelGasketSetoid (n : ℕ) : DecidableRel (gasketSetoid n).r :=
  fun x y ↦ inferInstanceAs (Decidable (x = y ∨ y = gasketPartner x))

/-- Vertex type of the Sierpiński gasket graph $S_n$, realized as the quotient of `Fin n → Fin 3`
by `gasketSetoid n`. -/
abbrev GasketVertex (n : ℕ) : Type := Quotient (gasketSetoid n)

/-- Quotient projection from words `Fin n → Fin 3` to vertices of $S_n$. -/
def gasketMk {n : ℕ} (x : Fin n → Fin 3) : GasketVertex n := Quotient.mk (gasketSetoid n) x

private lemma gasketMk_eq_iff {n : ℕ} {x y : Fin n → Fin 3} :
    gasketMk x = gasketMk y ↔ x = y ∨ y = gasketPartner x := Quotient.eq

/-- The three extreme corner vertices of $S_n$ (`a : Fin 3`). -/
def gasketCorner (n : ℕ) (a : Fin 3) : GasketVertex n := gasketMk (Function.const (Fin n) a)

/-- The Sierpiński gasket graph $S_n$ on `GasketVertex n`, obtained from `sierpinskiGraph n` by
contracting non-bottom bridge edges via `gasketSetoid n`. -/
def sierpinskiGasketGraph (n : ℕ) : SimpleGraph (GasketVertex n) where
  Adj u v := u ≠ v ∧ ∃ x y : Fin n → Fin 3,
    gasketMk x = u ∧ gasketMk y = v ∧ (sierpinskiGraph n).Adj x y
  symm := ⟨fun _ _ ⟨hne, x, y, hx, hy, hadj⟩ ↦ ⟨hne.symm, y, x, hy, hx, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization for `sierpinskiGasketGraph n`. -/
@[simp]
lemma sierpinskiGasketGraph_adj_iff {n : ℕ} {u v : GasketVertex n} :
    (sierpinskiGasketGraph n).Adj u v ↔
      u ≠ v ∧ ∃ x y : Fin n → Fin 3,
        gasketMk x = u ∧ gasketMk y = v ∧ (sierpinskiGraph n).Adj x y := Iff.rfl

instance instDecidableRelSierpinskiGasketGraphAdj (n : ℕ) :
    DecidableRel (sierpinskiGasketGraph n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ∃ x y : Fin n → Fin 3,
    gasketMk x = u ∧ gasketMk y = v ∧ (sierpinskiGraph n).Adj x y))

private lemma gasketPartner_wcons_cases (m : ℕ) (b₁ b₂ : Fin 3) (x y : Fin (m + 1) → Fin 3)
    (hpart : wcons b₂ y = gasketPartner (wcons b₁ x)) :
    (x = Function.const (Fin (m + 1)) b₂ ∧ y = Function.const (Fin (m + 1)) b₁) ∨
      (b₁ = b₂ ∧ y = gasketPartner x) := by
  dsimp only [gasketPartner] at hpart; split_ifs at hpart with htx
  · have hx0 : x 0 = b₂ := (congrFun hpart 0).symm
    have htx' : x = Function.const (Fin (m + 1)) (x 0) := htx
    exact Or.inl ⟨hx0 ▸ htx', funext fun j ↦ congrFun hpart j.succ⟩
  · exact Or.inr ⟨(congrFun hpart 0).symm, funext fun j ↦ congrFun hpart j.succ⟩

private lemma gasketPartner_cons_equiv {n : ℕ} (hn : 1 ≤ n) (b : Fin 3) (u : Fin n → Fin 3) :
    gasketMk (wcons b (gasketPartner u)) = gasketMk (wcons b u) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  cases m with
  | zero => rfl
  | succ k =>
    by_cases hc : u = Function.const (Fin (k + 2)) (u 0)
    · rw [hc, gasketPartner_const]
    · apply Eq.symm; apply gasketMk_eq_iff.mpr; right
      have hc' : Fin.tail (wcons b u) ≠ Function.const (Fin (k + 2)) (wcons b u 1) := hc
      dsimp only [gasketPartner]; simp only [hc', ↓reduceIte]; rfl

private def gasketBlockEmb {n : ℕ} (hn : 1 ≤ n) (b : Fin 3) :
    GasketVertex n ↪ GasketVertex (n + 1) where
  toFun := Quotient.lift (fun u ↦ gasketMk (wcons b u)) fun u _ huv ↦ by
    rcases huv with rfl | rfl; exacts [rfl, (gasketPartner_cons_equiv hn b u).symm]
  inj' := by
    intro u v heq
    induction u using Quotient.inductionOn with
    | h x =>
      induction v using Quotient.inductionOn with
      | h y =>
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
        rcases gasketMk_eq_iff.mp heq with hcons | hpart
        · exact congrArg gasketMk (wcons_inj b hcons)
        · rcases gasketPartner_wcons_cases m b b x y hpart with ⟨hx, hy⟩ | ⟨_, hy⟩
          · change gasketMk x = gasketMk y; rw [hx, hy]
          · exact gasketMk_eq_iff.mpr (Or.inr hy)

@[simp] private lemma gasketBlockEmb_mk {n : ℕ} (hn : 1 ≤ n) (b : Fin 3) (x : Fin n → Fin 3) :
    gasketBlockEmb hn b (gasketMk x) = gasketMk (wcons b x) := rfl

private lemma gasketBlockEmb_corner {n : ℕ} (hn : 1 ≤ n) (b : Fin 3) :
    gasketBlockEmb hn b (gasketCorner n b) = gasketCorner (n + 1) b := by
  simp only [gasketCorner, gasketBlockEmb_mk]; congr 1; ext i; cases i using Fin.cases <;> rfl

private lemma gasketCorner_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (gasketCorner n) := by
  intro a b hab
  rcases gasketMk_eq_iff.mp hab with heq | hpart
  · exact congrFun heq ⟨0, hn⟩
  · rw [gasketPartner_const] at hpart; exact (congrFun hpart ⟨0, hn⟩).symm

private lemma gasketBlockEmb_eq_iff_of_ne {n : ℕ} (hn : 1 ≤ n) {b₁ b₂ : Fin 3} (hne : b₁ ≠ b₂)
    (u v : GasketVertex n) :
    gasketBlockEmb hn b₁ u = gasketBlockEmb hn b₂ v ↔
      u = gasketCorner n b₂ ∧ v = gasketCorner n b₁ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  constructor
  · induction u using Quotient.inductionOn with
    | h x =>
      induction v using Quotient.inductionOn with
      | h y =>
        intro heq
        rcases gasketMk_eq_iff.mp heq with hcons | hpart
        · exact absurd (congrFun hcons 0) hne
        · rcases gasketPartner_wcons_cases m b₁ b₂ x y hpart with ⟨hx, hy⟩ | ⟨hb, _⟩
          · exact ⟨congrArg gasketMk hx, congrArg gasketMk hy⟩
          · exact absurd hb hne
  · rintro ⟨rfl, rfl⟩; apply gasketMk_eq_iff.mpr; right
    have htx : Fin.tail (wcons b₁ (Function.const (Fin (m + 1)) b₂)) =
        Function.const (Fin (m + 1)) (wcons b₁ (Function.const (Fin (m + 1)) b₂) 1) := rfl
    dsimp only [gasketPartner]; simp only [htx, ↓reduceIte]; rfl

private lemma sierpinskiGasketGraph_succ_adj_iff {n : ℕ} (hn : 1 ≤ n)
    {u v : GasketVertex (n + 1)} :
    (sierpinskiGasketGraph (n + 1)).Adj u v ↔
      ∃ b : Fin 3, ∃ u' v' : GasketVertex n,
        gasketBlockEmb hn b u' = u ∧ gasketBlockEmb hn b v' = v ∧
          (sierpinskiGasketGraph n).Adj u' v' := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  constructor
  · rintro ⟨huv, x, y, rfl, rfl, hadj⟩
    rw [(Fin.cons_self_tail x).symm, (Fin.cons_self_tail y).symm] at hadj huv ⊢
    rcases (SimpleGraph.sierpinskiGraph_succ_adj_cons_iff (⊤ : SimpleGraph (Fin 3))
        (m + 1) (x 0) (y 0) (Fin.tail x) (Fin.tail y)).mp hadj with ⟨hb, htail⟩ | ⟨_, htx, hty⟩
    · refine ⟨x 0, gasketMk (Fin.tail x), gasketMk (Fin.tail y), rfl, by simp [hb],
        ⟨fun heq ↦ huv ?_, Fin.tail x, Fin.tail y, rfl, rfl, htail⟩⟩
      simpa [hb] using congrArg (gasketBlockEmb (Nat.succ_pos m) (x 0)) heq
    · exfalso; apply huv; rw [htx, hty]; apply gasketMk_eq_iff.mpr; right
      have hc : Fin.tail (wcons (x 0) (Function.const (Fin (m + 1)) (y 0))) =
          Function.const (Fin (m + 1)) (wcons (x 0) (Function.const (Fin (m + 1)) (y 0)) 1) := rfl
      dsimp only [gasketPartner]; simp only [hc, ↓reduceIte]; rfl
  · rintro ⟨b, u', v', rfl, rfl, hu'v', x', y', rfl, rfl, hadj'⟩
    exact ⟨fun heq ↦ hu'v' ((gasketBlockEmb (Nat.succ_pos m) b).injective heq),
      wcons b x', wcons b y', rfl, rfl,
      (SimpleGraph.sierpinskiGraph_succ_adj_cons_iff (⊤ : SimpleGraph (Fin 3))
        (m + 1) b b x' y').mpr (Or.inl ⟨rfl, hadj'⟩)⟩

private def gasketBlockEdge {n : ℕ} (hn : 1 ≤ n) (b : Fin 3)
    (e : (sierpinskiGasketGraph n).edgeSet) : (sierpinskiGasketGraph (n + 1)).edgeSet :=
  ⟨Sym2.map (gasketBlockEmb hn b) e.1, by
    rcases e with ⟨e, he⟩; induction e using Sym2.inductionOn with
    | hf u' v' => exact (sierpinskiGasketGraph_succ_adj_iff hn).mpr ⟨b, u', v', rfl, rfl, he⟩⟩

private noncomputable def gasketEdgeEquiv {n : ℕ} (hn : 1 ≤ n) :
    Fin 3 × (sierpinskiGasketGraph n).edgeSet ≃ (sierpinskiGasketGraph (n + 1)).edgeSet := by
  refine Equiv.ofBijective (fun p ↦ gasketBlockEdge hn p.1 p.2) ⟨?_, ?_⟩
  · rintro ⟨b₁, ⟨e₁, he₁⟩⟩ ⟨b₂, ⟨e₂, he₂⟩⟩ heq
    have hval := congrArg Subtype.val heq
    by_cases hb : b₁ = b₂
    · subst hb; have he := sym2_map_inj (gasketBlockEmb hn b₁).injective hval; subst he; rfl
    · exfalso
      induction e₁ using Sym2.inductionOn with
      | hf u₁ v₁ =>
        induction e₂ using Sym2.inductionOn with
        | hf u₂ v₂ =>
          rcases Sym2.eq_iff.mp hval with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            exact he₁.1 (((gasketBlockEmb_eq_iff_of_ne hn hb _ _).mp h1).1.trans
              ((gasketBlockEmb_eq_iff_of_ne hn hb _ _).mp h2).1.symm)
  · rintro ⟨e, he⟩; induction e using Sym2.inductionOn with
    | hf u v =>
      obtain ⟨b, u', v', rfl, rfl, hadj'⟩ := (sierpinskiGasketGraph_succ_adj_iff hn).mp he
      exact ⟨(b, ⟨s(u', v'), hadj'⟩), rfl⟩

@[simp] private lemma gasketEdgeEquiv_apply {n : ℕ} (hn : 1 ≤ n)
    (b : Fin 3) (e : (sierpinskiGasketGraph n).edgeSet) :
    gasketEdgeEquiv hn (b, e) = gasketBlockEdge hn b e := rfl

private def gasketOneIso : (⊤ : SimpleGraph (Fin 3)) ≃g sierpinskiGasketGraph 1 where
  toFun := gasketCorner 1
  invFun := Quotient.lift (fun x ↦ x 0) (by rintro x _ (rfl | rfl) <;> rfl)
  left_inv _ := rfl
  right_inv z := by
    induction z using Quotient.inductionOn with
    | h x => exact congrArg gasketMk (funext fun i ↦ by rw [Fin.eq_zero i]; rfl)
  map_rel_iff' := by
    intro a b; simp only [sierpinskiGasketGraph_adj_iff, top_adj]
    refine ⟨fun ⟨hne, _⟩ h ↦ hne (h ▸ rfl),
      fun hab ↦ ⟨fun h ↦ hab (gasketCorner_injective (le_refl 1) h),
        Function.const (Fin 1) a, Function.const (Fin 1) b, rfl, rfl, 0,
        fun _ ht ↦ (Fin.not_lt_zero _ ht).elim, hab,
        fun i hi ↦ (lt_irrefl (0 : Fin 1) (Fin.eq_zero i ▸ hi)).elim⟩⟩

/-- The Sierpiński gasket graph $S_n$ (`1 ≤ n`) has exactly `3 ^ n` edges. -/
theorem card_edgeFinset_sierpinskiGasketGraph {n : ℕ} (hn : 1 ≤ n) :
    #(sierpinskiGasketGraph n).edgeFinset = 3 ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
    simp only [edgeFinset, Set.toFinset_card]
    rw [← Fintype.card_congr gasketOneIso.mapEdgeSet, card_top_fin3_edgeSet]; norm_num
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
    have hprev := ih hk1
    simp only [edgeFinset, Set.toFinset_card] at hprev ⊢
    rw [← Fintype.card_congr (gasketEdgeEquiv hk1), Fintype.card_prod, Fintype.card_fin, hprev]
    ring

/-! #### Explicit Recursive Labeling of $S_n$ -/

private noncomputable def liftGasketLabeling {n : ℕ} (hn : 1 ≤ n)
    (F : Fin 3 → (sierpinskiGasketGraph n).EdgeLabeling ℕ) :
    (sierpinskiGasketGraph (n + 1)).EdgeLabeling ℕ :=
  fun e ↦ F ((gasketEdgeEquiv hn).symm e).1 ((gasketEdgeEquiv hn).symm e).2

@[simp] private lemma liftGasketLabeling_blockEdge {n : ℕ} (hn : 1 ≤ n)
    (F : Fin 3 → (sierpinskiGasketGraph n).EdgeLabeling ℕ) (b : Fin 3)
    (e : (sierpinskiGasketGraph n).edgeSet) :
    liftGasketLabeling hn F (gasketBlockEdge hn b e) = F b e := by
  change F ((gasketEdgeEquiv hn).symm (gasketEdgeEquiv hn (b, e))).1
    ((gasketEdgeEquiv hn).symm (gasketEdgeEquiv hn (b, e))).2 = F b e
  rw [Equiv.symm_apply_apply]

private lemma mem_incidentLabelFinset_liftGasketLabeling {n : ℕ} (hn : 1 ≤ n)
    (F : Fin 3 → (sierpinskiGasketGraph n).EdgeLabeling ℕ)
    (z : GasketVertex (n + 1)) (x : ℕ) :
    x ∈ incidentLabelFinset (sierpinskiGasketGraph (n + 1)) (liftGasketLabeling hn F) z ↔
      ∃ b : Fin 3, ∃ u : GasketVertex n, gasketBlockEmb hn b u = z ∧
        x ∈ incidentLabelFinset (sierpinskiGasketGraph n) (F b) u := by
  simp only [mem_incidentLabelFinset_iff]; constructor
  · rintro ⟨w, hzw, rfl⟩
    obtain ⟨b, u, v, rfl, rfl, huv⟩ := (sierpinskiGasketGraph_succ_adj_iff hn).mp hzw
    refine ⟨b, u, rfl, v, huv, ?_⟩
    have heq : (⟨s(gasketBlockEmb hn b u, gasketBlockEmb hn b v), hzw⟩ :
        (sierpinskiGasketGraph (n + 1)).edgeSet) = gasketBlockEdge hn b ⟨s(u, v), huv⟩ :=
      Subtype.ext rfl
    rw [heq, liftGasketLabeling_blockEdge]
  · rintro ⟨b, u, rfl, v, huv, rfl⟩
    have hzw := (sierpinskiGasketGraph_succ_adj_iff hn).mpr ⟨b, u, v, rfl, rfl, huv⟩
    refine ⟨gasketBlockEmb hn b v, hzw, ?_⟩
    have heq : (⟨s(gasketBlockEmb hn b u, gasketBlockEmb hn b v), hzw⟩ :
        (sierpinskiGasketGraph (n + 1)).edgeSet) = gasketBlockEdge hn b ⟨s(u, v), huv⟩ :=
      Subtype.ext rfl
    rw [heq, liftGasketLabeling_blockEdge]

private lemma incidentLabelFinset_liftGasketLabeling_nonshared {n : ℕ} (hn : 1 ≤ n)
    (F : Fin 3 → (sierpinskiGasketGraph n).EdgeLabeling ℕ) (b : Fin 3) (u : GasketVertex n)
    (hns : ∀ c : Fin 3, c ≠ b → u ≠ gasketCorner n c) :
    incidentLabelFinset (sierpinskiGasketGraph (n + 1)) (liftGasketLabeling hn F)
        (gasketBlockEmb hn b u) =
      incidentLabelFinset (sierpinskiGasketGraph n) (F b) u := by
  ext x; rw [mem_incidentLabelFinset_liftGasketLabeling]
  refine ⟨fun ⟨c, v, heq, hx⟩ ↦ ?_, fun hx ↦ ⟨b, u, rfl, hx⟩⟩
  by_cases hcb : c = b
  · subst hcb; exact (gasketBlockEmb hn c).injective heq ▸ hx
  · exact False.elim (hns c hcb ((gasketBlockEmb_eq_iff_of_ne hn hcb v u).mp heq).2)

private lemma incidentLabelFinset_liftGasketLabeling_shared {n : ℕ} (hn : 1 ≤ n)
    (F : Fin 3 → (sierpinskiGasketGraph n).EdgeLabeling ℕ) {a b : Fin 3} (hab : a ≠ b) :
    incidentLabelFinset (sierpinskiGasketGraph (n + 1)) (liftGasketLabeling hn F)
        (gasketBlockEmb hn a (gasketCorner n b)) =
      incidentLabelFinset (sierpinskiGasketGraph n) (F a) (gasketCorner n b) ∪
        incidentLabelFinset (sierpinskiGasketGraph n) (F b) (gasketCorner n a) := by
  ext x; rw [mem_incidentLabelFinset_liftGasketLabeling, mem_union]; constructor
  · rintro ⟨c, v, heq, hx⟩
    by_cases hca : c = a
    · subst hca; exact Or.inl ((gasketBlockEmb hn c).injective heq ▸ hx)
    · by_cases hcb : c = b
      · subst hcb
        exact Or.inr (((gasketBlockEmb_eq_iff_of_ne hn hca v (gasketCorner n c)).mp heq).1 ▸ hx)
      · exact False.elim (hcb (gasketCorner_injective hn
          ((gasketBlockEmb_eq_iff_of_ne hn hca v (gasketCorner n b)).mp heq).2).symm)
  · rintro (hxa | hxb)
    · exact ⟨a, gasketCorner n b, rfl, hxa⟩
    · exact ⟨b, gasketCorner n a,
        (gasketBlockEmb_eq_iff_of_ne hn hab.symm _ _).mpr ⟨rfl, rfl⟩, hxb⟩

private def gasketOneEdgeLabel (w01 w02 w12 : ℕ) : (sierpinskiGasketGraph 1).EdgeLabeling ℕ :=
  fun e ↦ Sym2.lift ⟨fun u v ↦
    Quotient.liftOn₂ u v (fun x y ↦ triPairWeight w01 w02 w12 (x 0) (y 0))
      (fun _ _ _ _ hx hy ↦ by rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rfl),
    fun u v ↦ by
      induction u using Quotient.inductionOn; induction v using Quotient.inductionOn
      exact triPairWeight_symm w01 w02 w12 _ _⟩ e.1

private lemma gasketOne_mk_eq {x y : Fin 1 → Fin 3} (h : x 0 = y 0) :
    Quotient.mk (gasketSetoid 1) x = Quotient.mk (gasketSetoid 1) y :=
  congrArg gasketMk (funext fun i ↦ by rw [Fin.eq_zero i]; exact h)

private lemma incidentLabelFinset_gasketOne_corner (w01 w02 w12 : ℕ) (a : Fin 3) :
    incidentLabelFinset (sierpinskiGasketGraph 1) (gasketOneEdgeLabel w01 w02 w12)
        (gasketCorner 1 a) =
      (Finset.univ.erase a).image (triPairWeight w01 w02 w12 a) := by
  ext c; simp only [mem_incidentLabelFinset_iff, mem_image, mem_erase, mem_univ, and_true]
  constructor
  · rintro ⟨w, hw, rfl⟩
    induction w using Quotient.inductionOn with
    | h y => exact ⟨y 0, fun h ↦ hw.1 (gasketOne_mk_eq h.symm), rfl⟩
  · rintro ⟨b, hba, rfl⟩
    exact ⟨gasketCorner 1 b, gasketOneIso.map_adj_iff.mpr hba.symm, rfl⟩

private lemma gasketOneEdgeLabel_vals {w01 w02 w12 : ℕ}
    (e : (sierpinskiGasketGraph 1).edgeSet) :
    gasketOneEdgeLabel w01 w02 w12 e = w01 ∨
      gasketOneEdgeLabel w01 w02 w12 e = w02 ∨
      gasketOneEdgeLabel w01 w02 w12 e = w12 := by
  rcases e with ⟨e, he⟩; induction e using Sym2.inductionOn with
  | hf u v =>
    induction u using Quotient.inductionOn with
    | h x =>
      induction v using Quotient.inductionOn with
      | h y =>
        have hxy : x 0 ≠ y 0 := fun h ↦ he.1 (gasketOne_mk_eq h)
        change triPairWeight w01 w02 w12 (x 0) (y 0) = w01 ∨
          triPairWeight w01 w02 w12 (x 0) (y 0) = w02 ∨
          triPairWeight w01 w02 w12 (x 0) (y 0) = w12
        rcases fin3_cases (x 0) with hx | hx | hx <;>
          rcases fin3_cases (y 0) with hy | hy | hy <;>
          simp only [hx, hy] at hxy ⊢ <;> simp_all

private lemma gasketOneEdgeLabel_inj {w01 w02 w12 : ℕ}
    (h1 : w01 ≠ w02) (h2 : w01 ≠ w12) (h3 : w02 ≠ w12) :
    Function.Injective (gasketOneEdgeLabel w01 w02 w12) := by
  rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ heq; apply Subtype.ext
  induction e₁ using Sym2.inductionOn with
  | hf u₁ v₁ =>
    induction e₂ using Sym2.inductionOn with
    | hf u₂ v₂ =>
      induction u₁ using Quotient.inductionOn with
      | h x₁ =>
        induction v₁ using Quotient.inductionOn with
        | h y₁ =>
          induction u₂ using Quotient.inductionOn with
          | h x₂ =>
            induction v₂ using Quotient.inductionOn with
            | h y₂ =>
              have hxy₁ : x₁ 0 ≠ y₁ 0 := fun h ↦ he₁.1 (gasketOne_mk_eq h)
              have hxy₂ : x₂ 0 ≠ y₂ 0 := fun h ↦ he₂.1 (gasketOne_mk_eq h)
              change triPairWeight w01 w02 w12 (x₁ 0) (y₁ 0) =
                triPairWeight w01 w02 w12 (x₂ 0) (y₂ 0) at heq
              suffices (x₁ 0 = x₂ 0 ∧ y₁ 0 = y₂ 0) ∨ (x₁ 0 = y₂ 0 ∧ y₁ 0 = x₂ 0) by
                rcases this with ⟨ha, hb⟩ | ⟨ha, hb⟩
                · exact Sym2.eq_iff.mpr (Or.inl ⟨gasketOne_mk_eq ha, gasketOne_mk_eq hb⟩)
                · exact Sym2.eq_iff.mpr (Or.inr ⟨gasketOne_mk_eq ha, gasketOne_mk_eq hb⟩)
              rcases fin3_cases (x₁ 0) with ha₁ | ha₁ | ha₁ <;>
                rcases fin3_cases (y₁ 0) with hb₁ | hb₁ | hb₁ <;>
                rcases fin3_cases (x₂ 0) with ha₂ | ha₂ | ha₂ <;>
                rcases fin3_cases (y₂ 0) with hb₂ | hb₂ | hb₂ <;>
                simp only [ha₁, hb₁, ha₂, hb₂] at hxy₁ hxy₂ heq ⊢ <;> simp_all

private def gasketTwoBlocks : Fin 3 → (sierpinskiGasketGraph 1).EdgeLabeling ℕ :=
  ![gasketOneEdgeLabel 9 5 7, gasketOneEdgeLabel 1 4 2, gasketOneEdgeLabel 3 6 8]

@[simp] private lemma gasketTwoBlocks_0 : gasketTwoBlocks 0 = gasketOneEdgeLabel 9 5 7 := rfl
@[simp] private lemma gasketTwoBlocks_1 : gasketTwoBlocks 1 = gasketOneEdgeLabel 1 4 2 := rfl
@[simp] private lemma gasketTwoBlocks_2 : gasketTwoBlocks 2 = gasketOneEdgeLabel 3 6 8 := rfl

private noncomputable def gasketLabeling :
    (m : ℕ) → (sierpinskiGasketGraph (m + 2)).EdgeLabeling ℕ
  | 0 => liftGasketLabeling (le_refl 1) gasketTwoBlocks
  | m + 1 =>
    liftGasketLabeling (one_le_add_two m) (fun b e ↦ b.val * 3 ^ (m + 2) + gasketLabeling m e)

@[simp] private lemma gasketLabeling_zero :
    gasketLabeling 0 = liftGasketLabeling (le_refl 1) gasketTwoBlocks := rfl

private lemma gasketLabeling_succ (m : ℕ) :
    gasketLabeling (m + 1) = liftGasketLabeling (one_le_add_two m)
      (fun b e ↦ b.val * 3 ^ (m + 2) + gasketLabeling m e) := rfl

private lemma gasketLabeling_succ_blockEdge (m : ℕ) (b : Fin 3)
    (e : (sierpinskiGasketGraph (m + 2)).edgeSet) :
    gasketLabeling (m + 1) (gasketBlockEdge (one_le_add_two m) b e) =
      b.val * 3 ^ (m + 2) + gasketLabeling m e :=
  liftGasketLabeling_blockEdge (one_le_add_two m) _ b e

private lemma isARLabeling_gasketTwo :
    IsARLabelingWithBound (sierpinskiGasketGraph 2) (gasketLabeling 0) 9 ∧
      (∀ z : GasketVertex 2,
        #(incidentLabelFinset (sierpinskiGasketGraph 2) (gasketLabeling 0) z) ≤ 4) ∧
      incidentLabelFinset (sierpinskiGasketGraph 2) (gasketLabeling 0)
        (gasketCorner 2 0) = {5, 9} ∧
      incidentLabelFinset (sierpinskiGasketGraph 2) (gasketLabeling 0)
        (gasketCorner 2 1) = {1, 2} ∧
      incidentLabelFinset (sierpinskiGasketGraph 2) (gasketLabeling 0)
        (gasketCorner 2 2) = {6, 8} := by
  have h1 : 1 ≤ 1 := le_refl 1
  have hns (b c : Fin 3) (hcb : c ≠ b) : gasketCorner 1 b ≠ gasketCorner 1 c :=
    fun h ↦ hcb (gasketCorner_injective h1 h).symm
  have hc0 : incidentLabelFinset (sierpinskiGasketGraph 2) (gasketLabeling 0)
      (gasketCorner 2 0) = {5, 9} := by
    rw [← gasketBlockEmb_corner h1 0, gasketLabeling_zero,
      incidentLabelFinset_liftGasketLabeling_nonshared h1 _ 0 _ (hns 0), gasketTwoBlocks_0,
      incidentLabelFinset_gasketOne_corner]; decide
  have hc1 : incidentLabelFinset (sierpinskiGasketGraph 2) (gasketLabeling 0)
      (gasketCorner 2 1) = {1, 2} := by
    rw [← gasketBlockEmb_corner h1 1, gasketLabeling_zero,
      incidentLabelFinset_liftGasketLabeling_nonshared h1 _ 1 _ (hns 1), gasketTwoBlocks_1,
      incidentLabelFinset_gasketOne_corner]; decide
  have hc2 : incidentLabelFinset (sierpinskiGasketGraph 2) (gasketLabeling 0)
      (gasketCorner 2 2) = {6, 8} := by
    rw [← gasketBlockEmb_corner h1 2, gasketLabeling_zero,
      incidentLabelFinset_liftGasketLabeling_nonshared h1 _ 2 _ (hns 2), gasketTwoBlocks_2,
      incidentLabelFinset_gasketOne_corner]; decide
  have hv01 : incidentLabelFinset (sierpinskiGasketGraph 2) (gasketLabeling 0)
      (gasketBlockEmb h1 0 (gasketCorner 1 1)) = {1, 4, 7, 9} := by
    rw [gasketLabeling_zero, incidentLabelFinset_liftGasketLabeling_shared h1 _ (by decide),
      gasketTwoBlocks_0, gasketTwoBlocks_1, incidentLabelFinset_gasketOne_corner,
      incidentLabelFinset_gasketOne_corner]; decide
  have hv02 : incidentLabelFinset (sierpinskiGasketGraph 2) (gasketLabeling 0)
      (gasketBlockEmb h1 0 (gasketCorner 1 2)) = {3, 5, 6, 7} := by
    rw [gasketLabeling_zero, incidentLabelFinset_liftGasketLabeling_shared h1 _ (by decide),
      gasketTwoBlocks_0, gasketTwoBlocks_2, incidentLabelFinset_gasketOne_corner,
      incidentLabelFinset_gasketOne_corner]; decide
  have hv12 : incidentLabelFinset (sierpinskiGasketGraph 2) (gasketLabeling 0)
      (gasketBlockEmb h1 1 (gasketCorner 1 2)) = {2, 3, 4, 8} := by
    rw [gasketLabeling_zero, incidentLabelFinset_liftGasketLabeling_shared h1 _ (by decide),
      gasketTwoBlocks_1, gasketTwoBlocks_2, incidentLabelFinset_gasketOne_corner,
      incidentLabelFinset_gasketOne_corner]; decide
  have hinj : Function.Injective (gasketLabeling 0) := by
    intro e₁ e₂ heq
    obtain ⟨⟨b₁, e₁'⟩, rfl⟩ := (gasketEdgeEquiv h1).surjective e₁
    obtain ⟨⟨b₂, e₂'⟩, rfl⟩ := (gasketEdgeEquiv h1).surjective e₂
    simp only [gasketLabeling_zero, gasketEdgeEquiv_apply, liftGasketLabeling_blockEdge] at heq
    have hb_eq : b₁ = b₂ := by
      have h10 := gasketOneEdgeLabel_vals (w01 := 9) (w02 := 5) (w12 := 7) e₁'
      have h11 := gasketOneEdgeLabel_vals (w01 := 1) (w02 := 4) (w12 := 2) e₁'
      have h12 := gasketOneEdgeLabel_vals (w01 := 3) (w02 := 6) (w12 := 8) e₁'
      have h20 := gasketOneEdgeLabel_vals (w01 := 9) (w02 := 5) (w12 := 7) e₂'
      have h21 := gasketOneEdgeLabel_vals (w01 := 1) (w02 := 4) (w12 := 2) e₂'
      have h22 := gasketOneEdgeLabel_vals (w01 := 3) (w02 := 6) (w12 := 8) e₂'
      rcases fin3_cases b₁ with rfl | rfl | rfl <;>
        rcases fin3_cases b₂ with rfl | rfl | rfl <;>
        simp only [gasketTwoBlocks_0, gasketTwoBlocks_1, gasketTwoBlocks_2] at heq <;>
        first | rfl | omega
    subst hb_eq; congr 2
    rcases fin3_cases b₁ with rfl | rfl | rfl <;>
      simp only [gasketTwoBlocks_0, gasketTwoBlocks_1, gasketTwoBlocks_2] at heq <;>
      exact gasketOneEdgeLabel_inj (by omega) (by omega) (by omega) heq
  have hbnd (e : (sierpinskiGasketGraph 2).edgeSet) :
      1 ≤ gasketLabeling 0 e ∧ gasketLabeling 0 e ≤ 9 := by
    obtain ⟨⟨b, e'⟩, rfl⟩ := (gasketEdgeEquiv h1).surjective e
    simp only [gasketLabeling_zero, gasketEdgeEquiv_apply, liftGasketLabeling_blockEdge]
    rcases fin3_cases b with rfl | rfl | rfl <;>
      simp only [gasketTwoBlocks_0, gasketTwoBlocks_1, gasketTwoBlocks_2]
    · have := gasketOneEdgeLabel_vals (w01 := 9) (w02 := 5) (w12 := 7) e'; omega
    · have := gasketOneEdgeLabel_vals (w01 := 1) (w02 := 4) (w12 := 2) e'; omega
    · have := gasketOneEdgeLabel_vals (w01 := 3) (w02 := 6) (w12 := 8) e'; omega
  have har_and_card (z : GasketVertex 2) :
      DistinctSubsetSums (incidentLabelFinset (sierpinskiGasketGraph 2) (gasketLabeling 0) z) ∧
        #(incidentLabelFinset (sierpinskiGasketGraph 2) (gasketLabeling 0) z) ≤ 4 := by
    induction z using Quotient.inductionOn with
    | h x =>
      have hx : (Quotient.mk (gasketSetoid 2) x : GasketVertex 2) =
          gasketBlockEmb h1 (x 0) (gasketCorner 1 (x 1)) := by
        change gasketMk x = gasketMk (wcons (x 0) (Function.const (Fin 1) (x 1)))
        congr 1; ext i; cases i using Fin.cases with
        | zero => rfl
        | succ j => rw [Fin.eq_zero j]; rfl
      rw [hx]
      rcases fin3_cases (x 0) with hb | hb | hb <;>
        rcases fin3_cases (x 1) with hc | hc | hc <;> rw [hb, hc]
      · rw [gasketBlockEmb_corner h1 0, hc0, distinctSubsetSums_def]; decide
      · rw [hv01, distinctSubsetSums_def]; decide
      · rw [hv02, distinctSubsetSums_def]; decide
      · rw [(gasketBlockEmb_eq_iff_of_ne h1 (by decide : (1 : Fin 3) ≠ 0) _ _).mpr ⟨rfl, rfl⟩,
          hv01, distinctSubsetSums_def]; decide
      · rw [gasketBlockEmb_corner h1 1, hc1, distinctSubsetSums_def]; decide
      · rw [hv12, distinctSubsetSums_def]; decide
      · rw [(gasketBlockEmb_eq_iff_of_ne h1 (by decide : (2 : Fin 3) ≠ 0) _ _).mpr ⟨rfl, rfl⟩,
          hv02, distinctSubsetSums_def]; decide
      · rw [(gasketBlockEmb_eq_iff_of_ne h1 (by decide : (2 : Fin 3) ≠ 1) _ _).mpr ⟨rfl, rfl⟩,
          hv12, distinctSubsetSums_def]; decide
      · rw [gasketBlockEmb_corner h1 2, hc2, distinctSubsetSums_def]; decide
  rw [isARLabelingWithBound_def, isARLabeling_def]
  exact ⟨⟨⟨hinj, fun z ↦ (isARVertex_iff_incidentLabelFinset hinj).mpr (har_and_card z).1⟩, hbnd⟩,
    fun z ↦ (har_and_card z).2, hc0, hc1, hc2⟩

private lemma gasket_inductive_step (m : ℕ) :
    IsARLabelingWithBound (sierpinskiGasketGraph (m + 2)) (gasketLabeling m) (3 ^ (m + 2)) ∧
      (∀ z : GasketVertex (m + 2),
        #(incidentLabelFinset (sierpinskiGasketGraph (m + 2)) (gasketLabeling m) z) ≤ 4) ∧
      incidentLabelFinset (sierpinskiGasketGraph (m + 2)) (gasketLabeling m)
        (gasketCorner (m + 2) 0) = {5, 9} ∧
      ∃ L : ℕ, 2 * L + 9 = 3 ^ (m + 2) ∧ (L = 0 ∨ 9 ≤ L) ∧
        incidentLabelFinset (sierpinskiGasketGraph (m + 2)) (gasketLabeling m)
          (gasketCorner (m + 2) 1) = {L + 1, L + 2} ∧
        incidentLabelFinset (sierpinskiGasketGraph (m + 2)) (gasketLabeling m)
          (gasketCorner (m + 2) 2) = {2 * L + 6, 2 * L + 8} := by
  induction m with
  | zero =>
    obtain ⟨har2, hcard2, hc0, hc1, hc2⟩ := isARLabeling_gasketTwo
    exact ⟨har2, hcard2, hc0, 0, by norm_num, Or.inl rfl, hc1, hc2⟩
  | succ m ih =>
    have hn1 : 1 ≤ m + 2 := one_le_add_two m
    obtain ⟨har_ih, hcard_ih, hc0, L, hLP, hL_cases, hc1, hc2⟩ := ih
    obtain ⟨⟨hinj, har⟩, hbnd⟩ :=
      (isARLabelingWithBound_def.mp har_ih).imp_left isARLabeling_def.mp
    set P := 3 ^ (m + 2) with hP_def
    have hP3 : 3 ^ (m + 1 + 2) = 3 * P := by rw [hP_def]; ring
    let F : Fin 3 → (sierpinskiGasketGraph (m + 2)).EdgeLabeling ℕ :=
      fun b e ↦ b.val * P + gasketLabeling m e
    have hinc_F (b : Fin 3) (u : GasketVertex (m + 2)) :
        incidentLabelFinset (sierpinskiGasketGraph (m + 2)) (F b) u =
          (incidentLabelFinset (sierpinskiGasketGraph (m + 2)) (gasketLabeling m) u).image
            (b.val * P + ·) := by
      ext y; rw [mem_incidentLabelFinset_iff, mem_image]
      refine ⟨fun ⟨w, hw, hy⟩ ↦ ⟨gasketLabeling m ⟨s(u, w), hw⟩,
        mem_incidentLabelFinset_iff.mpr ⟨w, hw, rfl⟩, hy⟩, fun ⟨_, hz, hy⟩ ↦ ?_⟩
      obtain ⟨w, hw, rfl⟩ := mem_incidentLabelFinset_iff.mp hz; exact ⟨w, hw, hy⟩
    have hinj_succ : Function.Injective (gasketLabeling (m + 1)) := by
      intro e₁ e₂ heq
      obtain ⟨⟨b₁, e₁'⟩, rfl⟩ := (gasketEdgeEquiv (one_le_add_two m)).surjective e₁
      obtain ⟨⟨b₂, e₂'⟩, rfl⟩ := (gasketEdgeEquiv (one_le_add_two m)).surjective e₂
      rw [gasketEdgeEquiv_apply, gasketEdgeEquiv_apply, gasketLabeling_succ_blockEdge,
        gasketLabeling_succ_blockEdge, ← hP_def] at heq
      have h1_b := hbnd e₁'; have h2_b := hbnd e₂'
      have hb_eq : b₁ = b₂ := by
        rcases fin3_cases b₁ with rfl | rfl | rfl <;>
          rcases fin3_cases b₂ with rfl | rfl | rfl <;>
          simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, one_mul,
            zero_add] at heq <;>
          first | rfl | omega
      subst hb_eq; congr 2; exact hinj (by omega)
    have hbnd_succ (e : (sierpinskiGasketGraph (m + 3)).edgeSet) :
        1 ≤ gasketLabeling (m + 1) e ∧ gasketLabeling (m + 1) e ≤ 3 ^ (m + 1 + 2) := by
      obtain ⟨⟨b, e'⟩, rfl⟩ := (gasketEdgeEquiv (one_le_add_two m)).surjective e
      rw [gasketEdgeEquiv_apply, gasketLabeling_succ_blockEdge, ← hP_def]
      have h1 := hbnd e'
      have : b.val * P ≤ 2 * P := Nat.mul_le_mul_right P (by omega)
      omega
    have hns_corner (b c : Fin 3) (hcb : c ≠ b) :
        gasketCorner (m + 2) b ≠ gasketCorner (m + 2) c :=
      fun h ↦ hcb (gasketCorner_injective hn1 h).symm
    have har_and_card (z : GasketVertex (m + 3)) :
        DistinctSubsetSums
          (incidentLabelFinset (sierpinskiGasketGraph (m + 3)) (gasketLabeling (m + 1)) z) ∧
        #(incidentLabelFinset (sierpinskiGasketGraph (m + 3))
          (gasketLabeling (m + 1)) z) ≤ 4 := by
      induction z using Quotient.inductionOn with
      | h x =>
        have hx : (Quotient.mk (gasketSetoid (m + 3)) x : GasketVertex (m + 3)) =
            gasketBlockEmb hn1 (x 0) (gasketMk (Fin.tail x)) := by
          change gasketMk x = gasketMk (wcons (x 0) (Fin.tail x))
          rw [wcons, Fin.cons_self_tail]
        rw [hx]
        by_cases hex : ∃ c : Fin 3, c ≠ x 0 ∧ gasketMk (Fin.tail x) = gasketCorner (m + 2) c
        · obtain ⟨c, hc, htx⟩ := hex; rw [htx]
          have hv01 : incidentLabelFinset (sierpinskiGasketGraph (m + 3))
              (gasketLabeling (m + 1)) (gasketBlockEmb hn1 0 (gasketCorner (m + 2) 1)) =
                {L + 1, L + 2, P + 5, P + 9} := by
            rw [gasketLabeling_succ, incidentLabelFinset_liftGasketLabeling_shared hn1 F
              (by decide), hinc_F, hinc_F, hc1, hc0]
            ext y; simp only [mem_union, image_insert, image_singleton, mem_insert, mem_singleton,
              Fin.val_zero, Fin.val_one]; omega
          have hv02 : incidentLabelFinset (sierpinskiGasketGraph (m + 3))
              (gasketLabeling (m + 1)) (gasketBlockEmb hn1 0 (gasketCorner (m + 2) 2)) =
                {2 * L + 6, 2 * L + 8, 2 * P + 5, 2 * P + 9} := by
            rw [gasketLabeling_succ, incidentLabelFinset_liftGasketLabeling_shared hn1 F
              (by decide), hinc_F, hinc_F, hc2, hc0]
            ext y; simp only [mem_union, image_insert, image_singleton, mem_insert, mem_singleton,
              Fin.val_zero, Fin.val_two]; omega
          have hv12 : incidentLabelFinset (sierpinskiGasketGraph (m + 3))
              (gasketLabeling (m + 1)) (gasketBlockEmb hn1 1 (gasketCorner (m + 2) 2)) =
                {P + (2 * L + 6), P + (2 * L + 8), 2 * P + (L + 1), 2 * P + (L + 2)} := by
            rw [gasketLabeling_succ, incidentLabelFinset_liftGasketLabeling_shared hn1 F
              (by decide), hinc_F, hinc_F, hc2, hc1]
            ext y; simp only [mem_union, image_insert, image_singleton, mem_insert, mem_singleton,
              Fin.val_one, Fin.val_two]; omega
          have hd01 := dss_four_and_card (a₁ := L + 1) (a₂ := L + 2) (a₃ := P + 5) (a₄ := P + 9)
            (by omega) (by omega) (by omega) (by omega) (by omega)
            (by simp; omega) (by rw [mem_forbiddenFourthValues_iff]; omega)
          have hd02 := dss_four_and_card (a₁ := 2 * L + 6) (a₂ := 2 * L + 8)
            (a₃ := 2 * P + 5) (a₄ := 2 * P + 9)
            (by omega) (by omega) (by omega) (by omega) (by omega)
            (by simp; omega) (by rw [mem_forbiddenFourthValues_iff]; omega)
          have hd12 := dss_four_and_card (a₁ := P + (2 * L + 6)) (a₂ := P + (2 * L + 8))
            (a₃ := 2 * P + (L + 1)) (a₄ := 2 * P + (L + 2))
            (by omega) (by omega) (by omega) (by omega) (by omega)
            (by simp; omega) (by rw [mem_forbiddenFourthValues_iff]; omega)
          rcases fin3_cases (x 0) with hb | hb | hb <;> rw [hb] at hc ⊢ <;>
            rcases fin3_cases c with rfl | rfl | rfl
          · exact absurd rfl hc
          · exact hv01 ▸ hd01
          · exact hv02 ▸ hd02
          · rw [(gasketBlockEmb_eq_iff_of_ne hn1 (by decide : (1 : Fin 3) ≠ 0) _ _).mpr
              ⟨rfl, rfl⟩]; exact hv01 ▸ hd01
          · exact absurd rfl hc
          · exact hv12 ▸ hd12
          · rw [(gasketBlockEmb_eq_iff_of_ne hn1 (by decide : (2 : Fin 3) ≠ 0) _ _).mpr
              ⟨rfl, rfl⟩]; exact hv02 ▸ hd02
          · rw [(gasketBlockEmb_eq_iff_of_ne hn1 (by decide : (2 : Fin 3) ≠ 1) _ _).mpr
              ⟨rfl, rfl⟩]; exact hv12 ▸ hd12
          · exact absurd rfl hc
        · push Not at hex
          rw [gasketLabeling_succ,
            incidentLabelFinset_liftGasketLabeling_nonshared hn1 F (x 0) _ hex, hinc_F]
          have hu_dss :=
            (isARVertex_iff_incidentLabelFinset hinj).mp (har (gasketMk (Fin.tail x)))
          have hu_card := hcard_ih (gasketMk (Fin.tail x))
          refine ⟨?_, card_image_le.trans hu_card⟩
          rcases fin3_cases (x 0) with hb | hb | hb <;> rw [hb]
          · simpa using hu_dss
          · refine distinctSubsetSums_shift_of_card_le_four hu_card hu_dss fun y hy ↦ ?_
            obtain ⟨w, hw, rfl⟩ := mem_incidentLabelFinset_iff.mp hy
            simpa using (hbnd ⟨s(gasketMk (Fin.tail x), w), hw⟩).2
          · refine distinctSubsetSums_shift_of_card_le_four hu_card hu_dss fun y hy ↦ ?_
            obtain ⟨w, hw, rfl⟩ := mem_incidentLabelFinset_iff.mp hy
            have := (hbnd ⟨s(gasketMk (Fin.tail x), w), hw⟩).2; simp only [Fin.val_two]; omega
    rw [isARLabelingWithBound_def, isARLabeling_def]
    refine ⟨⟨⟨hinj_succ, fun z ↦ (isARVertex_iff_incidentLabelFinset hinj_succ).mpr
        (har_and_card z).1⟩, hbnd_succ⟩, fun z ↦ (har_and_card z).2, ?_,
      P + L, by omega, Or.inr (by omega), ?_, ?_⟩
    · rw [← gasketBlockEmb_corner hn1 0, gasketLabeling_succ,
        incidentLabelFinset_liftGasketLabeling_nonshared hn1 F 0 _ (hns_corner 0), hinc_F, hc0]
      simp
    · rw [← gasketBlockEmb_corner hn1 1, gasketLabeling_succ,
        incidentLabelFinset_liftGasketLabeling_nonshared hn1 F 1 _ (hns_corner 1), hinc_F, hc1]
      simp [add_assoc]
    · rw [← gasketBlockEmb_corner hn1 2, gasketLabeling_succ,
        incidentLabelFinset_liftGasketLabeling_nonshared hn1 F 2 _ (hns_corner 2), hinc_F, hc2,
        image_insert, image_singleton]
      ext y; simp only [mem_insert, mem_singleton, Fin.val_two]; omega

/-- Every Sierpiński gasket graph $S_n$ (`1 ≤ n`) is an AR-graph. -/
theorem isARGraph_sierpinskiGasketGraph {n : ℕ} (hn : 1 ≤ n) :
    IsARGraph (sierpinskiGasketGraph n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  cases m with
  | zero =>
    exact IsARGraph.of_iso
      ((SimpleGraph.sierpinskiGraphOneIso (⊤ : SimpleGraph (Fin 3))).trans gasketOneIso)
      (isARGraph_sierpinskiGraph 1)
  | succ k =>
    rw [isARGraph_def, card_edgeFinset_sierpinskiGasketGraph (one_le_add_two k)]
    exact ⟨gasketLabeling k, (gasket_inductive_step k).1⟩

end Papers.arxiv_2502_11760
