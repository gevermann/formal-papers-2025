module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok, "Marcello's completion of
   graphs", arXiv:2507.02015, https://arxiv.org/abs/2507.02015. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02015.ClassicalGraphs
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Instances.ENat

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Marcello Index, Lemma 3, Asymptotic Divergence, and Conjectures

This module formalizes Sections 4 and 5 (*Research avenues* and *Conclusion*, L487--530) of Johan
Kok, *Marcello's completion of graphs* (`arXiv:2507.02015`,
`Rev5-Marcello_s_completion_of_Graph_Revised.tex`): the Marcello index `\varpi_i(G)` and its
lower bound `\varpi_i(G) ≥ \varpi(G) - 1` (`L490`), the `P_2 ∪ 3K_1` example (`L492`), Lemma 3
(`\label{lem3}`, L497--508) on preservation of connectivity and non-reachability of stars, the
asymptotic limit `\lim_{m → ∞} \varpi(P_n ∪ \mathfrak{N}_m) = ∞` (`L511--514`), and
Conjecture parts (a) and (b) (`L516--529`) together with a counterexample (`K_{2,6}`) disproving
Conjecture (a).

## Main declarations

* `isoSetoid`, `marcelloIndex`, `marcelloIndex_def`, `marcelloIndex_ge`,
  `marcelloIndex_pathGraph_six`: Marcello index `\varpi_i(G)` and `\varpi_i(G) ≥ \varpi(G) - 1`
  (`L490`, `L492`).
* `p2SumBot3_marcelloIndex`: `P_2 ∪ 3K_1` has exact Marcello index `\varpi_i(P_2 ∪ 3K_1) = 5`
  (`L492`).
* `lemma3_connected`, `lemma3_starGraph_step`, `lemma3_starGraph`: Lemma 3 (`\label{lem3}`,
  L497--508).
* `conclusion_tendsto_top`: `\lim_{m → ∞} \varpi(P_n ∪ \mathfrak{N}_m) = ∞` (`L511--514`).
* `MarcelloConjectureA`, `marcelloConjectureA_iff`, `MarcelloConjectureB`,
  `marcelloConjectureB_iff`, `not_marcelloConjectureA`: Conjecture parts (a) and (b)
  (`L516--529`) and universe-polymorphic disproof of part (a) via `K_{2,6}`.

## Formalization Notes

* Section 4 Problem 2 (`L490` vs. `L492`): `L490` defines `\varpi_i(G)` over *all possible minimal
  Marcello sequences*, under which `\varpi(G) = 1` implies `\varpi_i(G) = 0` because a length-`1`
  sequence `G_0 = G, G_1 = K_n` has no proper intermediate graphs (`marcelloIndex_pathGraph_six`),
  whereas `L492` remarks that `\varpi(G) = 1 \Rightarrow \varpi_i(G) = 0` fails by citing the
  non-minimal first step of `P_6` in Figure 3 (`fig3_pathGraph_six_step_ne_top`).
* Conjecture part (a) (`L518--522`) asserts that every non-complete, connected graph `G` with at
  most one pendant vertex and `\sum_{0 < deg(v) < n - 1} deg(v) + |E(G)| > n(n - 1) / 2` has
  `\varpi(G) = 1`. This fails for `K_{2,6}` (`not_marcelloConjectureA`, order `8`, connected,
  `0` pendant vertices, `24 + 12 = 36 > 28`, yet `\varpi(K_{2,6}) ≥ 2` by Proposition 2).
-/

public section

namespace Papers.arxiv_2507_02015

open SimpleGraph
open scoped Papers.arxiv_2507_02015

section MarcelloIndex

/-- Graph isomorphism equivalence relation on `SimpleGraph V`. -/
def isoSetoid (V : Type*) : Setoid (SimpleGraph V) where
  r G H := Nonempty (G ≃g H)
  iseqv :=
    { refl := fun _ ↦ ⟨SimpleGraph.Iso.refl⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

/-- The Marcello index `\varpi_i(G)` (`L490`): the number of isomorphism classes of intermediate
graphs `G_i` (`0 < i < k`) appearing in minimal Marcello sequences `G_0 = G, G_1, ..., G_k = ⊤`
of length `k = \varpi(G)`. -/
@[expose] noncomputable def marcelloIndex {V : Type*} (G : SimpleGraph V) : ℕ :=
  {c : Quotient (isoSetoid V) |
    ∃ (k : ℕ) (seq : Fin (k + 1) → SimpleGraph V) (i : Fin (k + 1)),
      marcelloNumber G = (k : ℕ∞) ∧ IsMarcelloSequence G seq ∧
      0 < i.val ∧ i.val < k ∧ Quotient.mk (isoSetoid V) (seq i) = c}.ncard

/-- Unfolding lemma for `marcelloIndex`. -/
theorem marcelloIndex_def {V : Type*} (G : SimpleGraph V) :
    marcelloIndex G =
      {c : Quotient (isoSetoid V) |
        ∃ (k : ℕ) (seq : Fin (k + 1) → SimpleGraph V) (i : Fin (k + 1)),
          marcelloNumber G = (k : ℕ∞) ∧ IsMarcelloSequence G seq ∧
          0 < i.val ∧ i.val < k ∧ Quotient.mk (isoSetoid V) (seq i) = c}.ncard := rfl

/-- Lower bound (`L490`): if `\varpi(G) = k`, then `\varpi_i(G) ≥ k - 1`. -/
theorem marcelloIndex_ge {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : marcelloNumber G = (k : ℕ∞)) :
    k - 1 ≤ marcelloIndex G := by
  by_cases hk1 : k ≤ 1
  · omega
  · obtain ⟨seq, hseq, hvarpi⟩ := claim1_sequence hk
    let φ : Fin (k - 1) → Quotient (isoSetoid V) :=
      fun j ↦ Quotient.mk (isoSetoid V) (seq ⟨j.1 + 1, by omega⟩)
    have hinj : Function.Injective φ := by
      intro j₁ j₂ heq
      have hiso : Nonempty (seq ⟨j₁.1 + 1, by omega⟩ ≃g seq ⟨j₂.1 + 1, by omega⟩) :=
        Quotient.exact heq
      rcases hiso with ⟨e⟩
      have hm1 := hvarpi ⟨j₁.1 + 1, by omega⟩
      have hm2 := hvarpi ⟨j₂.1 + 1, by omega⟩
      rw [Iso.marcelloNumber_eq e] at hm1
      rw [hm2, Nat.cast_inj] at hm1
      dsimp only at hm1
      ext
      omega
    have hsub : Set.range φ ⊆ {c : Quotient (isoSetoid V) |
        ∃ (k : ℕ) (seq : Fin (k + 1) → SimpleGraph V) (i : Fin (k + 1)),
          marcelloNumber G = (k : ℕ∞) ∧ IsMarcelloSequence G seq ∧
          0 < i.val ∧ i.val < k ∧ Quotient.mk (isoSetoid V) (seq i) = c} := by
      rintro _ ⟨j, rfl⟩
      exact ⟨k, seq, ⟨j.1 + 1, by omega⟩, hk, hseq, by dsimp only; omega, by dsimp only; omega, rfl⟩
    have hf : Fintype V := Fintype.ofFinite V
    have hcard : (Set.range φ).ncard = k - 1 := by
      rw [Set.ncard_range_of_injective hinj, Nat.card_fin]
    exact hcard ▸ Set.ncard_le_ncard hsub (Set.toFinite _)

/-- For `P_6`, `\varpi(P_6) = 1` so minimal Marcello sequences have length `1` and admit no
proper intermediate graphs `0 < i < 1`, giving `\varpi_i(P_6) = 0` under L490's definition (in
contrast to L492's informal remark citing non-optimal first steps in Figures 2 and 3). -/
theorem marcelloIndex_pathGraph_six : marcelloIndex (pathGraph 6) = 0 := by
  have hemp : {c : Quotient (isoSetoid (Fin 6)) |
      ∃ (k : ℕ) (seq : Fin (k + 1) → SimpleGraph (Fin 6)) (i : Fin (k + 1)),
        marcelloNumber (pathGraph 6) = (k : ℕ∞) ∧ IsMarcelloSequence (pathGraph 6) seq ∧
        0 < i.val ∧ i.val < k ∧ Quotient.mk (isoSetoid (Fin 6)) (seq i) = c} = ∅ := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro k _ _ hk _ h0 hlt _
    rw [fig1_pathGraph_six_marcelloNumber, ← Nat.cast_one, Nat.cast_inj] at hk
    omega
  rw [marcelloIndex, hemp, Set.ncard_empty]

open scoped Papers.arxiv_2507_02015

private abbrev p2SumBot3G2A : SimpleGraph (Fin 2 ⊕ Fin 3) :=
  (⊤ : SimpleGraph (Fin 2 ⊕ Fin 3)) \ SimpleGraph.edge (.inr 1) (.inr 2)

private abbrev p2SumBot3G2B : SimpleGraph (Fin 2 ⊕ Fin 3) :=
  (⊤ : SimpleGraph (Fin 2 ⊕ Fin 3)) \
    (SimpleGraph.edge (.inr 0) (.inr 1) ⊔ SimpleGraph.edge (.inr 0) (.inr 2) ⊔
      SimpleGraph.edge (.inr 1) (.inr 2))

private abbrev p2SumBot3G2C : SimpleGraph (Fin 2 ⊕ Fin 3) :=
  (⊤ : SimpleGraph (Fin 2 ⊕ Fin 3)) \
    (SimpleGraph.edge (.inr 0) (.inr 1) ⊔ SimpleGraph.edge (.inr 0) (.inr 2))

private local instance instDecidableRelSdiff2 {V : Type*} (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : DecidableRel (G \ H).Adj :=
  fun x y ↦ inferInstanceAs <| Decidable (G.Adj x y ∧ ¬H.Adj x y)

private local instance instDecidableRelSup2 {V : Type*} (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : DecidableRel (G ⊔ H).Adj :=
  fun x y ↦ inferInstanceAs <| Decidable (G.Adj x y ∨ H.Adj x y)

private local instance instDecidableRelEdge2 {V : Type*} [DecidableEq V] (u v : V) :
    DecidableRel (SimpleGraph.edge u v).Adj :=
  fun x y ↦ inferInstanceAs <| Decidable (s(x, y) ∈ ({s(u, v)} : Set (Sym2 V)) ∧ x ≠ y)

private lemma all_pairs_fin2_fin3 (P : Fin 2 ⊕ Fin 3 → Fin 2 ⊕ Fin 3 → Prop) [DecidableRel P]
    (h : ∀ x y, x ≠ y → decide (P x y) = true) : ∀ x y, x ≠ y → P x y :=
  fun x y hne ↦ of_decide_eq_true (h x y hne)

private lemma step_top_of_finset_decide (G : SimpleGraph (Fin 2 ⊕ Fin 3)) [DecidableRel G.Adj]
    (f : Fin 2 ⊕ Fin 3 → Finset (Fin 2 ⊕ Fin 3))
    (h1 : ∀ v, (f v).Nonempty →
      0 < (Finset.univ.filter (fun w ↦ G.Adj v w)).card ∧
        (Finset.univ.filter (fun w ↦ G.Adj v w)).card < Fintype.card (Fin 2 ⊕ Fin 3) - 1)
    (h2 : ∀ v, (f v).card ≤ (Finset.univ.filter (fun w ↦ G.Adj v w)).card)
    (h3 : ∀ x y : Fin 2 ⊕ Fin 3, x ≠ y → decide (G.Adj x y ∨ y ∈ f x ∨ x ∈ f y) = true) :
    MarcelloGlobalStep G ⊤ :=
  marcelloGlobalStep_top_of_finsetMap f
    (fun v hv ↦ by simpa only [degree_eq_card_filter_adj] using h1 v hv)
    (fun v ↦ by simpa only [degree_eq_card_filter_adj] using h2 v)
    (all_pairs_fin2_fin3 _ h3)

private lemma p2SumBot3G2A_step_top : MarcelloGlobalStep p2SumBot3G2A ⊤ :=
  step_top_of_finset_decide p2SumBot3G2A
    (fun v ↦ match v with | .inr 1 => {.inr 2} | _ => ∅)
    (by rintro (i | j) ⟨w, hw⟩ <;> [fin_cases i; fin_cases j] <;> simp at hw; decide)
    (by rintro (i | j) <;> [fin_cases i; fin_cases j] <;> decide)
    (by decide)

private lemma p2SumBot3G2B_step_top : MarcelloGlobalStep p2SumBot3G2B ⊤ :=
  step_top_of_finset_decide p2SumBot3G2B
    (fun v ↦ match v with
      | .inr 0 => {.inr 1, .inr 2}
      | .inr 1 => {.inr 2}
      | _ => ∅)
    (by rintro (i | j) ⟨w, hw⟩ <;> [fin_cases i; fin_cases j] <;> simp at hw <;> decide)
    (by rintro (i | j) <;> [fin_cases i; fin_cases j] <;> decide)
    (by decide)

private lemma p2SumBot3G2C_step_top : MarcelloGlobalStep p2SumBot3G2C ⊤ :=
  step_top_of_finset_decide p2SumBot3G2C
    (fun v ↦ match v with | .inr 0 => {.inr 1, .inr 2} | _ => ∅)
    (by rintro (i | j) ⟨w, hw⟩ <;> [fin_cases i; fin_cases j] <;> simp at hw; decide)
    (by rintro (i | j) <;> [fin_cases i; fin_cases j] <;> decide)
    (by decide)

private lemma step_of_activeVertices_fin2_fin3 {G H₂ : SimpleGraph (Fin 2 ⊕ Fin 3)}
    [DecidableRel G.Adj] {X : Finset (Fin 2 ⊕ Fin 3)}
    (h : ∀ v : Fin 2 ⊕ Fin 3, decide (v ∈ X) =
      decide (0 < (Finset.univ.filter (fun w ↦ G.Adj v w)).card ∧
        (Finset.univ.filter (fun w ↦ G.Adj v w)).card < Fintype.card (Fin 2 ⊕ Fin 3) - 1))
    (hfrom : MarcelloGlobalFrom G ↑X G H₂) :
    MarcelloGlobalStep G H₂ := by
  have hact : activeVertices G = ↑X := by
    ext v
    rw [mem_activeVertices_iff_degree, degree_eq_card_filter_adj, Finset.mem_coe]
    exact decide_eq_decide.mp (h v).symm
  rw [marcelloGlobalStep_def, hact]
  exact hfrom

private lemma adj_ext_decide {G H : SimpleGraph (Fin 2 ⊕ Fin 3)}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : ∀ x y : Fin 2 ⊕ Fin 3, decide (G.Adj x y ↔ H.Adj x y) = true) : G = H := by
  ext x y
  exact of_decide_eq_true (h x y)

private def g2aStep1 : SimpleGraph (Fin 2 ⊕ Fin 3) :=
  stepGraph p2SumBot3K3 (Sum.inl 0) ({Sum.inr 1, Sum.inr 2} : Finset (Fin 2 ⊕ Fin 3))

private local instance instDecG2a1 : DecidableRel g2aStep1.Adj :=
  instDecidableRelStepGraph p2SumBot3K3 (Sum.inl 0)
    ({Sum.inr 1, Sum.inr 2} : Finset (Fin 2 ⊕ Fin 3))

private def g2aStep2 : SimpleGraph (Fin 2 ⊕ Fin 3) :=
  stepGraph g2aStep1 (Sum.inl 1) ({Sum.inr 1, Sum.inr 2} : Finset (Fin 2 ⊕ Fin 3))

private local instance instDecG2a2 : DecidableRel g2aStep2.Adj :=
  instDecidableRelStepGraph g2aStep1 (Sum.inl 1)
    ({Sum.inr 1, Sum.inr 2} : Finset (Fin 2 ⊕ Fin 3))

private lemma p2SumBot3K3_step_G2A : MarcelloGlobalStep p2SumBot3K3 p2SumBot3G2A := by
  refine step_of_activeVertices_fin2_fin3 (X := {.inl 0, .inl 1, .inr 0}) (by decide) ?_
  refine marcelloGlobalFrom_stepGraph (.inl 0) (by decide) (.inl 0) (.inr 1)
    (by decide) (by decide) (by decide) {.inr 1, .inr 2} (by decide) (by decide) ?_
  change MarcelloGlobalFrom p2SumBot3K3 _ g2aStep1 p2SumBot3G2A
  refine marcelloGlobalFrom_stepGraph (.inl 1) (by decide) (.inl 1) (.inr 1)
    (by decide) (by decide) (by decide) {.inr 1, .inr 2} (by decide) (by decide) ?_
  change MarcelloGlobalFrom p2SumBot3K3 _ g2aStep2 p2SumBot3G2A
  refine marcelloGlobalFrom_stepGraph (.inr 0) (by decide) (.inr 0) (.inr 1)
    (by decide) (by decide) (by decide) {.inr 1, .inr 2} (by decide) (by decide) ?_
  have heq : stepGraph g2aStep2 (.inr 0) {.inr 1, .inr 2} = p2SumBot3G2A :=
    adj_ext_decide (by decide)
  rw [heq]
  refine MarcelloGlobalFrom.done (Or.inr (Or.inl ?_))
  ext v; fin_cases v <;> decide

private def g2bStep1 : SimpleGraph (Fin 2 ⊕ Fin 3) :=
  stepGraph p2SumBot3P4 (Sum.inr 0) ({Sum.inl 1} : Finset (Fin 2 ⊕ Fin 3))

private local instance instDecG2b1 : DecidableRel g2bStep1.Adj :=
  instDecidableRelStepGraph p2SumBot3P4 (Sum.inr 0) ({Sum.inl 1} : Finset (Fin 2 ⊕ Fin 3))

private def g2bStep2 : SimpleGraph (Fin 2 ⊕ Fin 3) :=
  stepGraph g2bStep1 (Sum.inr 1) ({Sum.inl 0} : Finset (Fin 2 ⊕ Fin 3))

private local instance instDecG2b2 : DecidableRel g2bStep2.Adj :=
  instDecidableRelStepGraph g2bStep1 (Sum.inr 1) ({Sum.inl 0} : Finset (Fin 2 ⊕ Fin 3))

private def g2bStep3 : SimpleGraph (Fin 2 ⊕ Fin 3) :=
  stepGraph g2bStep2 (Sum.inl 0) ({Sum.inr 2} : Finset (Fin 2 ⊕ Fin 3))

private local instance instDecG2b3 : DecidableRel g2bStep3.Adj :=
  instDecidableRelStepGraph g2bStep2 (Sum.inl 0) ({Sum.inr 2} : Finset (Fin 2 ⊕ Fin 3))

private lemma p2SumBot3P4_step_G2B : MarcelloGlobalStep p2SumBot3P4 p2SumBot3G2B := by
  refine step_of_activeVertices_fin2_fin3 (X := {.inl 0, .inl 1, .inr 0, .inr 1}) (by decide) ?_
  refine marcelloGlobalFrom_stepGraph (.inr 0) (by decide) (.inr 0) (.inl 1)
    (by decide) (by decide) (by decide) {.inl 1} (by decide) (by decide) ?_
  change MarcelloGlobalFrom p2SumBot3P4 _ g2bStep1 p2SumBot3G2B
  refine marcelloGlobalFrom_stepGraph (.inr 1) (by decide) (.inr 1) (.inl 0)
    (by decide) (by decide) (by decide) {.inl 0} (by decide) (by decide) ?_
  change MarcelloGlobalFrom p2SumBot3P4 _ g2bStep2 p2SumBot3G2B
  refine marcelloGlobalFrom_stepGraph (.inl 0) (by decide) (.inl 0) (.inr 2)
    (by decide) (by decide) (by decide) {.inr 2} (by decide) (by decide) ?_
  change MarcelloGlobalFrom p2SumBot3P4 _ g2bStep3 p2SumBot3G2B
  refine marcelloGlobalFrom_stepGraph (.inl 1) (by decide) (.inl 1) (.inr 2)
    (by decide) (by decide) (by decide) {.inr 2} (by decide) (by decide) ?_
  have heq : stepGraph g2bStep3 (.inl 1) {.inr 2} = p2SumBot3G2B :=
    adj_ext_decide (by decide)
  rw [heq]
  refine MarcelloGlobalFrom.done (Or.inr (Or.inl ?_))
  ext v; fin_cases v <;> decide

private def g2cStep1 : SimpleGraph (Fin 2 ⊕ Fin 3) :=
  stepGraph p2SumBot3P4 (Sum.inl 0) ({Sum.inr 1, Sum.inr 2} : Finset (Fin 2 ⊕ Fin 3))

private local instance instDecG2c1 : DecidableRel g2cStep1.Adj :=
  instDecidableRelStepGraph p2SumBot3P4 (Sum.inl 0)
    ({Sum.inr 1, Sum.inr 2} : Finset (Fin 2 ⊕ Fin 3))

private def g2cStep2 : SimpleGraph (Fin 2 ⊕ Fin 3) :=
  stepGraph g2cStep1 (Sum.inr 0) ({Sum.inl 1} : Finset (Fin 2 ⊕ Fin 3))

private local instance instDecG2c2 : DecidableRel g2cStep2.Adj :=
  instDecidableRelStepGraph g2cStep1 (Sum.inr 0) ({Sum.inl 1} : Finset (Fin 2 ⊕ Fin 3))

private def g2cStep3 : SimpleGraph (Fin 2 ⊕ Fin 3) :=
  stepGraph g2cStep2 (Sum.inl 1) ({Sum.inr 2} : Finset (Fin 2 ⊕ Fin 3))

private local instance instDecG2c3 : DecidableRel g2cStep3.Adj :=
  instDecidableRelStepGraph g2cStep2 (Sum.inl 1) ({Sum.inr 2} : Finset (Fin 2 ⊕ Fin 3))

private lemma p2SumBot3P4_step_G2C : MarcelloGlobalStep p2SumBot3P4 p2SumBot3G2C := by
  refine step_of_activeVertices_fin2_fin3 (X := {.inl 0, .inl 1, .inr 0, .inr 1}) (by decide) ?_
  refine marcelloGlobalFrom_stepGraph (.inl 0) (by decide) (.inl 0) (.inr 1)
    (by decide) (by decide) (by decide) {.inr 1, .inr 2} (by decide) (by decide) ?_
  change MarcelloGlobalFrom p2SumBot3P4 _ g2cStep1 p2SumBot3G2C
  refine marcelloGlobalFrom_stepGraph (.inr 0) (by decide) (.inr 0) (.inl 1)
    (by decide) (by decide) (by decide) {.inl 1} (by decide) (by decide) ?_
  change MarcelloGlobalFrom p2SumBot3P4 _ g2cStep2 p2SumBot3G2C
  refine marcelloGlobalFrom_stepGraph (.inl 1) (by decide) (.inl 1) (.inr 2)
    (by decide) (by decide) (by decide) {.inr 2} (by decide) (by decide) ?_
  change MarcelloGlobalFrom p2SumBot3P4 _ g2cStep3 p2SumBot3G2C
  refine marcelloGlobalFrom_stepGraph (.inr 1) (by decide) (.inr 1) (.inr 2)
    (by decide) (by decide) (by decide) {.inr 2} (by decide) (by decide) ?_
  have heq : stepGraph g2cStep3 (.inr 1) {.inr 2} = p2SumBot3G2C :=
    adj_ext_decide (by decide)
  rw [heq]
  refine MarcelloGlobalFrom.done (Or.inr (Or.inl ?_))
  ext v; fin_cases v <;> decide

private lemma card_edgeFinset_eq_of_sum_deg (G : SimpleGraph (Fin 2 ⊕ Fin 3)) [DecidableRel G.Adj]
    {m : ℕ} (h : (∑ v : Fin 2 ⊕ Fin 3, (Finset.univ.filter (fun w ↦ G.Adj v w)).card) = 2 * m) :
    G.edgeFinset.card = m := by
  have hs := G.sum_degrees_eq_twice_card_edges
  simp only [degree_eq_card_filter_adj] at hs
  omega

private def gs5 : Fin 5 → SimpleGraph (Fin 2 ⊕ Fin 3)
  | 0 => p2SumBot3K3
  | 1 => p2SumBot3P4
  | 2 => p2SumBot3G2A
  | 3 => p2SumBot3G2B
  | 4 => p2SumBot3G2C

private local instance instDecGs5 : (idx : Fin 5) → DecidableRel (gs5 idx).Adj
  | 0 => inferInstanceAs (DecidableRel p2SumBot3K3.Adj)
  | 1 => inferInstanceAs (DecidableRel p2SumBot3P4.Adj)
  | 2 => inferInstanceAs (DecidableRel p2SumBot3G2A.Adj)
  | 3 => inferInstanceAs (DecidableRel p2SumBot3G2B.Adj)
  | 4 => inferInstanceAs (DecidableRel p2SumBot3G2C.Adj)

private lemma gs5_edge_card (idx : Fin 5) :
    (gs5 idx).edgeFinset.card = ![3, 3, 9, 7, 8] idx :=
  card_edgeFinset_eq_of_sum_deg (gs5 idx) (by fin_cases idx <;> decide)

private lemma exists_edgeMap_max {V : Type*} [Finite V] {G : SimpleGraph V} {X : Set V}
    {H H' : SimpleGraph V} (h : MarcelloGlobalFrom G X H H') :
    ∃ f : V → Set V, (∀ v, (f v).Nonempty → v ∈ X) ∧
      (∀ v, (f v).ncard ≤ (G.neighborSet v).ncard) ∧
      (∀ v w, w ∈ f v → w ≠ v ∧ ¬H.Adj v w) ∧
      (∀ v ∈ X, ¬H'.IsUniversal v → (f v).ncard = (G.neighborSet v).ncard) ∧
      H' = H ⊔ symmEdgesGraph f := by
  classical
  induction h with
  | @done X H hdone =>
    refine ⟨fun _ ↦ ∅, fun _ ⟨_, hw⟩ ↦ by simp at hw, fun _ ↦ by simp,
      fun _ _ hw ↦ by simp at hw, fun v hv huniv ↦ ?_, by simp⟩
    exfalso
    rcases hdone with rfl | rfl | hall
    · exact huniv SimpleGraph.IsUniversal.top
    · exact hv
    · exact huniv (hall v hv)
  | @step X H H' v hv _ S hS_sub hS_card _ ih =>
    obtain ⟨f₀, hf₀_mem, hf₀_card, hf₀_nonadj, hf₀_max, hH'⟩ := ih
    refine ⟨fun u ↦ if u = v then S else f₀ u, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu
      by_cases huv : u = v
      · subst huv; exact hv
      · simp only [huv, ↓reduceIte] at hu; exact (hf₀_mem u hu).1
    · intro u
      by_cases huv : u = v
      · subst huv; simp [hS_card]
      · simp [huv, hf₀_card u]
    · intro u w hw
      by_cases huv : u = v
      · subst huv; simp only [↓reduceIte] at hw; exact hS_sub hw
      · simp only [huv, ↓reduceIte] at hw
        have h1 := hf₀_nonadj u w hw
        exact ⟨h1.1, fun hadj ↦ h1.2 ((le_addStarEdges H v S) hadj)⟩
    · intro u hu huniv
      by_cases huv : u = v
      · subst huv
        simp only [↓reduceIte, hS_card]
        by_cases hle : (G.neighborSet u).ncard ≤ (nonNeighbors H u).ncard
        · exact Nat.min_eq_left hle
        · exfalso
          have hlt : (nonNeighbors H u).ncard < (G.neighborSet u).ncard := by omega
          have hSc : S.ncard = (nonNeighbors H u).ncard := by
            rw [hS_card]; exact Nat.min_eq_right (by omega)
          have hSeq : S = nonNeighbors H u :=
            Set.eq_of_subset_of_ncard_le hS_sub (by omega) (Set.toFinite _)
          have huniv1 : (addStarEdges H u S).IsUniversal u := by
            intro w hwu
            by_cases hadj : H.Adj u w
            · exact (le_addStarEdges H u S) hadj
            · rw [addStarEdges_adj]
              refine Or.inr ⟨hwu, Or.inl ⟨rfl, ?_⟩⟩
              rw [hSeq]
              exact ⟨hwu.symm, hadj⟩
          have hleH' : addStarEdges H u S ≤ H' := MarcelloGlobalFrom.le ‹_›
          exact huniv (fun w hwu ↦ hleH' (huniv1 hwu))
      · simp only [huv, ↓reduceIte]
        exact hf₀_max u ⟨hu, huv⟩ huniv
    · rw [hH']
      ext x y
      simp only [SimpleGraph.sup_adj, symmEdgesGraph_adj, addStarEdges_adj]
      constructor
      · rintro ((hxy | ⟨hne, ⟨rfl, hy⟩ | ⟨rfl, hx⟩⟩) | ⟨hne, hy | hx⟩)
        · exact Or.inl hxy
        · exact Or.inr ⟨hne, Or.inl (by simp [hy])⟩
        · exact Or.inr ⟨hne, Or.inr (by simp [hx])⟩
        · have hx_ne : x ≠ v := fun hxv ↦ by subst hxv; exact (hf₀_mem x ⟨y, hy⟩).2 rfl
          exact Or.inr ⟨hne, Or.inl (by simp [hx_ne, hy])⟩
        · have hy_ne : y ≠ v := fun hyv ↦ by subst hyv; exact (hf₀_mem y ⟨x, hx⟩).2 rfl
          exact Or.inr ⟨hne, Or.inr (by simp [hy_ne, hx])⟩
      · rintro (hxy | ⟨hne, hy | hx⟩)
        · exact Or.inl (Or.inl hxy)
        · by_cases hxv : x = v
          · subst hxv; simp only [↓reduceIte] at hy
            exact Or.inl (Or.inr ⟨hne, Or.inl ⟨rfl, hy⟩⟩)
          · simp only [hxv, ↓reduceIte] at hy; exact Or.inr ⟨hne, Or.inl hy⟩
        · by_cases hyv : y = v
          · subst hyv; simp only [↓reduceIte] at hx
            exact Or.inl (Or.inr ⟨hne, Or.inr ⟨rfl, hx⟩⟩)
          · simp only [hyv, ↓reduceIte] at hx; exact Or.inr ⟨hne, Or.inr hx⟩

private lemma iso_of_perm {G H : SimpleGraph (Fin 2 ⊕ Fin 3)}
    (σ : Equiv.Perm (Fin 2 ⊕ Fin 3))
    (h : ∀ u v : Fin 2 ⊕ Fin 3, G.Adj u v ↔ H.Adj (σ u) (σ v)) :
    Nonempty (G ≃g H) :=
  ⟨⟨σ, (h _ _).symm⟩⟩

private def permFin3 (σ : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 2 ⊕ Fin 3) :=
  Equiv.sumCongr (Equiv.refl (Fin 2)) σ

private def permSwapInl (σ : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 2 ⊕ Fin 3) :=
  Equiv.sumCongr (Equiv.swap 0 1) σ

private lemma step_from_p2SumBot3_iso {G₁ : SimpleGraph (Fin 2 ⊕ Fin 3)}
    (hs1 : MarcelloGlobalStep p2SumBot3 G₁) :
    Nonempty (G₁ ≃g gs5 0) ∨ Nonempty (G₁ ≃g gs5 1) := by
  classical
  obtain ⟨f, hf_mem, hf_card, hf_nonadj, hf_max, hG1⟩ := exists_edgeMap_max hs1
  have hf_inr : ∀ j : Fin 3, f (.inr j) = ∅ := by
    intro j
    by_contra hne
    have hact := hf_mem (.inr j) (Set.nonempty_iff_ne_empty.mpr hne)
    rw [mem_activeVertices_iff_degree] at hact
    simp only [degree_eq_card_filter_adj] at hact
    fin_cases j <;> revert hact <;> decide
  have hf_inl : ∀ i : Fin 2, ∃ a : Fin 3, f (.inl i) = {.inr a} := by
    intro i
    have hdeg1 : (p2SumBot3.neighborSet (.inl i)).ncard = 1 := by
      rw [SimpleGraph.ncard_neighborSet, degree_eq_card_filter_adj]
      fin_cases i <;> decide
    have huniv : ¬G₁.IsUniversal (.inl i) := by
      intro hall
      have hadj0 : G₁.Adj (.inl i) (.inr 0) := hall (fun h ↦ nomatch h)
      have hadj1 : G₁.Adj (.inl i) (.inr 1) := hall (fun h ↦ nomatch h)
      have hadj2 : G₁.Adj (.inl i) (.inr 2) := hall (fun h ↦ nomatch h)
      rw [hG1] at hadj0 hadj1 hadj2
      simp only [SimpleGraph.sup_adj, symmEdgesGraph_adj, hf_inr, Set.mem_empty_iff_false,
        or_false] at hadj0 hadj1 hadj2
      have hm0 : (.inr 0 : Fin 2 ⊕ Fin 3) ∈ f (.inl i) :=
        hadj0.resolve_left (by fin_cases i <;> decide) |>.2
      have hm1 : (.inr 1 : Fin 2 ⊕ Fin 3) ∈ f (.inl i) :=
        hadj1.resolve_left (by fin_cases i <;> decide) |>.2
      have hm2 : (.inr 2 : Fin 2 ⊕ Fin 3) ∈ f (.inl i) :=
        hadj2.resolve_left (by fin_cases i <;> decide) |>.2
      have h3 : ({.inr 0, .inr 1, .inr 2} : Set (Fin 2 ⊕ Fin 3)).ncard ≤ (f (.inl i)).ncard :=
        Set.ncard_le_ncard
          (by
            intro x hx
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
            rcases hx with rfl | rfl | rfl <;> assumption)
          (Set.toFinite _)
      have hcard3 : ({.inr 0, .inr 1, .inr 2} : Set (Fin 2 ⊕ Fin 3)).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
          Set.ncard_singleton]
      have hle1 := hf_card (.inl i)
      omega
    have hact : (.inl i : Fin 2 ⊕ Fin 3) ∈ activeVertices p2SumBot3 := by
      rw [mem_activeVertices_iff_degree]
      simp only [degree_eq_card_filter_adj]
      fin_cases i <;> decide
    have hnc1 : (f (.inl i)).ncard = 1 := (hf_max (.inl i) hact huniv).trans hdeg1
    obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hnc1
    have hna := hf_nonadj (.inl i) w (by simp [hw])
    rcases w with i' | a
    · exfalso
      fin_cases i <;> fin_cases i' <;> exact absurd hna (by decide)
    · exact ⟨a, hw⟩
  obtain ⟨a, ha⟩ := hf_inl 0
  obtain ⟨b, hb⟩ := hf_inl 1
  have hG1_eq : G₁ = p2SumBot3 ⊔ SimpleGraph.edge (.inl 0) (.inr a) ⊔
      SimpleGraph.edge (.inl 1) (.inr b) := by
    rw [hG1]
    ext u v
    simp only [SimpleGraph.sup_adj, symmEdgesGraph_adj, SimpleGraph.edge_adj]
    rcases u with i | j <;> rcases v with i' | j'
    · fin_cases i <;> fin_cases i' <;> simp [ha, hb]
    · fin_cases i <;> simp [ha, hb, hf_inr, eq_comm]
    · fin_cases i' <;> simp [ha, hb, hf_inr, eq_comm]
    · simp [hf_inr]
  subst hG1_eq
  fin_cases a <;> fin_cases b
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · left; exact iso_of_perm (permFin3 (Equiv.refl _)) (by decide)
  · right; exact iso_of_perm (permFin3 (Equiv.refl _)) (by decide)
  · right; exact iso_of_perm (permFin3 (Equiv.swap 1 2)) (by decide)
  · right; exact iso_of_perm (permSwapInl (Equiv.refl _)) (by decide)
  · left; exact iso_of_perm (permFin3 (Equiv.swap 0 1)) (by decide)
  · right; exact iso_of_perm (permFin3 (Equiv.swap 0 1 * Equiv.swap 0 2)) (by decide)
  · right; exact iso_of_perm (permSwapInl (Equiv.swap 1 2)) (by decide)
  · right; exact iso_of_perm (permSwapInl (Equiv.swap 0 1 * Equiv.swap 0 2)) (by decide)
  · left; exact iso_of_perm (permFin3 (Equiv.swap 0 2)) (by decide)

private lemma step_from_gs5_0_iso {H₂ : SimpleGraph (Fin 2 ⊕ Fin 3)}
    (hs : MarcelloGlobalStep (gs5 0) H₂) : Nonempty (H₂ ≃g gs5 2) := by
  classical
  obtain ⟨f, hf_mem, _, hf_nonadj, hf_max, hH2⟩ := exists_edgeMap_max hs
  have hf_inr12 : ∀ j ∈ ({1, 2} : Finset (Fin 3)), f (.inr j) = ∅ := by
    intro j hj
    by_contra hne
    have hact := hf_mem (.inr j) (Set.nonempty_iff_ne_empty.mpr hne)
    rw [mem_activeVertices_iff_degree] at hact
    simp only [degree_eq_card_filter_adj] at hact
    fin_cases hj <;> revert hact <;> decide
  have hall_univ : ∀ v ∈ ({.inl 0, .inl 1, .inr 0} : Finset (Fin 2 ⊕ Fin 3)),
      H₂.IsUniversal v := by
    intro v hv
    by_contra huniv
    have hact : v ∈ activeVertices (gs5 0) := by
      rw [mem_activeVertices_iff_degree]
      simp only [degree_eq_card_filter_adj]
      fin_cases hv <;> decide
    have hdeg2 : ((gs5 0).neighborSet v).ncard = 2 := by
      rw [SimpleGraph.ncard_neighborSet, degree_eq_card_filter_adj]
      fin_cases hv <;> decide
    have hnc2 : (f v).ncard = 2 := (hf_max v hact huniv).trans hdeg2
    have hsub : f v ⊆ {.inr 1, .inr 2} := by
      intro w hw
      have hna := hf_nonadj v w hw
      fin_cases hv <;> rcases w with i | j <;> [fin_cases i; fin_cases j; fin_cases i; fin_cases j;
        fin_cases i; fin_cases j] <;>
        first | exact absurd hna (by decide) | simp
    have hcard2 : ({.inr 1, .inr 2} : Set (Fin 2 ⊕ Fin 3)).ncard = 2 := by
      rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_singleton]
    have hfeq : f v = {.inr 1, .inr 2} :=
      Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
    apply huniv
    intro w hne
    rw [hH2, SimpleGraph.sup_adj, symmEdgesGraph_adj]
    fin_cases hv <;> rcases w with i | j <;> [fin_cases i; fin_cases j; fin_cases i; fin_cases j;
      fin_cases i; fin_cases j]
    all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hfeq hne ⊢
    all_goals first
      | exact absurd rfl hne
      | exact Or.inl (by decide)
      | exact Or.inr ⟨hne, Or.inl (by rw [hfeq]; simp)⟩
  have huniv_l0 : H₂.IsUniversal (.inl 0) := hall_univ (.inl 0) (by decide)
  have huniv_l1 : H₂.IsUniversal (.inl 1) := hall_univ (.inl 1) (by decide)
  have huniv_r0 : H₂.IsUniversal (.inr 0) := hall_univ (.inr 0) (by decide)
  have h1_emp : f (.inr 1) = ∅ := hf_inr12 1 (by decide)
  have h2_emp : f (.inr 2) = ∅ := hf_inr12 2 (by decide)
  have hnot_r12 : ¬H₂.Adj (.inr 1) (.inr 2) := by
    rw [hH2, SimpleGraph.sup_adj, symmEdgesGraph_adj, h1_emp, h2_emp]
    rintro (h0 | ⟨_, h1 | h2⟩)
    · exact absurd h0 (by decide)
    · exact h1
    · exact h2
  have hH2_eq : H₂ = gs5 2 := by
    ext u v
    constructor
    · intro huv
      have hne : u ≠ v := H₂.ne_of_adj huv
      rcases u with i | j <;> rcases v with i' | j'
      · fin_cases i <;> fin_cases i'
        all_goals simp only [Fin.zero_eta, Fin.mk_one] at huv hne ⊢
        all_goals first | exact absurd rfl hne | decide
      · fin_cases i <;> fin_cases j' <;> decide
      · fin_cases j <;> fin_cases i' <;> decide
      · fin_cases j <;> fin_cases j'
        all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at huv hne ⊢
        all_goals first
          | exact absurd rfl hne
          | exact absurd huv hnot_r12
          | exact absurd huv.symm hnot_r12
          | decide
    · intro huv
      have hne : u ≠ v := (gs5 2).ne_of_adj huv
      rcases u with i | j <;> rcases v with i' | j'
      · fin_cases i <;> fin_cases i'
        all_goals simp only [Fin.zero_eta, Fin.mk_one] at huv hne ⊢
        all_goals first
          | exact absurd huv (by decide)
          | exact huniv_l0 hne
          | exact huniv_l1 hne
      · fin_cases i <;> fin_cases j'
        all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at huv hne ⊢
        all_goals first
          | exact huniv_l0 hne
          | exact huniv_l1 hne
      · fin_cases j <;> fin_cases i'
        all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at huv hne ⊢
        all_goals first
          | exact (huniv_l0 hne.symm).symm
          | exact (huniv_l1 hne.symm).symm
      · fin_cases j <;> fin_cases j'
        all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at huv hne ⊢
        all_goals first
          | exact absurd huv (by decide)
          | exact huniv_r0 hne
          | exact (huniv_r0 hne.symm).symm
  rw [hH2_eq]
  exact ⟨SimpleGraph.Iso.refl⟩

private lemma step_from_gs5_1_iso {H₂ : SimpleGraph (Fin 2 ⊕ Fin 3)}
    (hs : MarcelloGlobalStep (gs5 1) H₂) (hne_top : H₂ ≠ ⊤) :
    Nonempty (H₂ ≃g gs5 2) ∨ Nonempty (H₂ ≃g gs5 3) ∨ Nonempty (H₂ ≃g gs5 4) := by
  classical
  obtain ⟨f, _, _, hf_nonadj, hf_max, hH2⟩ := exists_edgeMap_max hs
  have huniv_l0 : H₂.IsUniversal (.inl 0) := by
    by_contra huniv
    have hact : (.inl 0 : Fin 2 ⊕ Fin 3) ∈ activeVertices (gs5 1) := by
      rw [mem_activeVertices_iff_degree]
      simp only [degree_eq_card_filter_adj]
      decide
    have hdeg2 : ((gs5 1).neighborSet (.inl 0)).ncard = 2 := by
      rw [SimpleGraph.ncard_neighborSet, degree_eq_card_filter_adj]
      decide
    have hnc2 : (f (.inl 0)).ncard = 2 := (hf_max (.inl 0) hact huniv).trans hdeg2
    have hsub : f (.inl 0) ⊆ {.inr 1, .inr 2} := by
      intro w hw
      have hna := hf_nonadj (.inl 0) w hw
      rcases w with i' | j <;> [fin_cases i'; fin_cases j] <;>
        first | exact absurd hna (by decide) | simp
    have hcard2 : ({.inr 1, .inr 2} : Set (Fin 2 ⊕ Fin 3)).ncard = 2 := by
      rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_singleton]
    have hfeq : f (.inl 0) = {.inr 1, .inr 2} :=
      Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
    apply huniv
    intro w hne
    rw [hH2, SimpleGraph.sup_adj, symmEdgesGraph_adj]
    rcases w with i' | j <;> [fin_cases i'; fin_cases j]
    all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hne ⊢
    all_goals first
      | exact absurd rfl hne
      | exact Or.inl (by decide)
      | exact Or.inr ⟨hne, Or.inl (by rw [hfeq]; simp)⟩
  have huniv_l1 : H₂.IsUniversal (.inl 1) := by
    by_contra huniv
    have hact : (.inl 1 : Fin 2 ⊕ Fin 3) ∈ activeVertices (gs5 1) := by
      rw [mem_activeVertices_iff_degree]
      simp only [degree_eq_card_filter_adj]
      decide
    have hdeg2 : ((gs5 1).neighborSet (.inl 1)).ncard = 2 := by
      rw [SimpleGraph.ncard_neighborSet, degree_eq_card_filter_adj]
      decide
    have hnc2 : (f (.inl 1)).ncard = 2 := (hf_max (.inl 1) hact huniv).trans hdeg2
    have hsub : f (.inl 1) ⊆ {.inr 0, .inr 2} := by
      intro w hw
      have hna := hf_nonadj (.inl 1) w hw
      rcases w with i' | j <;> [fin_cases i'; fin_cases j] <;>
        first | exact absurd hna (by decide) | simp
    have hcard2 : ({.inr 0, .inr 2} : Set (Fin 2 ⊕ Fin 3)).ncard = 2 := by
      rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_singleton]
    have hfeq : f (.inl 1) = {.inr 0, .inr 2} :=
      Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
    apply huniv
    intro w hne
    rw [hH2, SimpleGraph.sup_adj, symmEdgesGraph_adj]
    rcases w with i' | j <;> [fin_cases i'; fin_cases j]
    all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hne ⊢
    all_goals first
      | exact absurd rfl hne
      | exact Or.inl (by decide)
      | exact Or.inr ⟨hne, Or.inl (by rw [hfeq]; simp)⟩
  have hall_univ : ∀ i : Fin 2, H₂.IsUniversal (.inl i) := fun i ↦ by
    fin_cases i
    · exact huniv_l0
    · exact huniv_l1
  have hge_G2B : p2SumBot3G2B ≤ H₂ := by
    intro u v huv
    have hne : u ≠ v := p2SumBot3G2B.ne_of_adj huv
    rcases u with i | j <;> rcases v with i' | j'
    · exact hall_univ i hne
    · exact hall_univ i hne
    · exact (hall_univ i' hne.symm).symm
    · fin_cases j <;> fin_cases j' <;> exact absurd huv (by decide)
  have hnot_all3 : ¬(H₂.Adj (.inr 0) (.inr 1) ∧ H₂.Adj (.inr 0) (.inr 2) ∧
      H₂.Adj (.inr 1) (.inr 2)) := by
    rintro ⟨h01, h02, h12⟩
    apply hne_top
    ext u v
    simp only [SimpleGraph.top_adj, ne_eq]
    refine ⟨fun h ↦ H₂.ne_of_adj h, fun hne ↦ ?_⟩
    have hne' : v ≠ u := fun h ↦ hne h.symm
    rcases u with i | j <;> rcases v with i' | j'
    · exact hall_univ i hne
    · exact hall_univ i hne
    · exact (hall_univ i' hne').symm
    · fin_cases j <;> fin_cases j'
      all_goals first
        | exact absurd rfl hne
        | exact h01
        | exact h02
        | exact h12
        | exact h01.symm
        | exact h02.symm
        | exact h12.symm
  have hchar : ∀ (b01 b02 b12 : Bool),
      (H₂.Adj (.inr 0) (.inr 1) ↔ b01 = true) →
      (H₂.Adj (.inr 0) (.inr 2) ↔ b02 = true) →
      (H₂.Adj (.inr 1) (.inr 2) ↔ b12 = true) →
      H₂ = p2SumBot3G2B ⊔
          (if b01 then SimpleGraph.edge (.inr 0) (.inr 1) else ⊥) ⊔
          (if b02 then SimpleGraph.edge (.inr 0) (.inr 2) else ⊥) ⊔
          (if b12 then SimpleGraph.edge (.inr 1) (.inr 2) else ⊥) := by
    intro b01 b02 b12 hb01 hb02 hb12
    ext u v
    constructor
    · intro huv
      have hne : u ≠ v := H₂.ne_of_adj huv
      rcases u with i | j <;> rcases v with i' | j'
      · fin_cases i <;> fin_cases i'
        all_goals dsimp only at huv hne ⊢
        all_goals first
          | exact absurd rfl hne
          | exact Or.inl (Or.inl (Or.inl (by decide)))
      · fin_cases i <;> fin_cases j' <;> exact Or.inl (Or.inl (Or.inl (by decide)))
      · fin_cases j <;> fin_cases i' <;> exact Or.inl (Or.inl (Or.inl (by decide)))
      · fin_cases j <;> fin_cases j'
        all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at huv hne ⊢
        all_goals first
          | exact absurd rfl hne
          | { have hb : b01 = true := hb01.mp huv; subst hb
              exact Or.inl (Or.inl (Or.inr (by simp [SimpleGraph.edge_adj]))) }
          | { have hb : b01 = true := hb01.mp huv.symm; subst hb
              exact Or.inl (Or.inl (Or.inr (by simp [SimpleGraph.edge_adj]))) }
          | { have hb : b02 = true := hb02.mp huv; subst hb
              exact Or.inl (Or.inr (by simp [SimpleGraph.edge_adj])) }
          | { have hb : b02 = true := hb02.mp huv.symm; subst hb
              exact Or.inl (Or.inr (by simp [SimpleGraph.edge_adj])) }
          | { have hb : b12 = true := hb12.mp huv; subst hb
              exact Or.inr (by simp [SimpleGraph.edge_adj]) }
          | { have hb : b12 = true := hb12.mp huv.symm; subst hb
              exact Or.inr (by simp [SimpleGraph.edge_adj]) }
    · intro huv
      simp only [SimpleGraph.sup_adj] at huv
      rcases huv with ((h1 | h2) | h3) | h4
      · exact hge_G2B h1
      · split_ifs at h2 with hb
        · simp only [SimpleGraph.edge_adj] at h2
          rcases h2 with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
          · exact hb01.mpr hb
          · exact (hb01.mpr hb).symm
        · exact False.elim h2
      · split_ifs at h3 with hb
        · simp only [SimpleGraph.edge_adj] at h3
          rcases h3 with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
          · exact hb02.mpr hb
          · exact (hb02.mpr hb).symm
        · exact False.elim h3
      · split_ifs at h4 with hb
        · simp only [SimpleGraph.edge_adj] at h4
          rcases h4 with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
          · exact hb12.mpr hb
          · exact (hb12.mpr hb).symm
        · exact False.elim h4
  by_cases h01 : H₂.Adj (.inr 0) (.inr 1) <;>
    by_cases h02 : H₂.Adj (.inr 0) (.inr 2) <;>
    by_cases h12 : H₂.Adj (.inr 1) (.inr 2)
  · exfalso; exact hnot_all3 ⟨h01, h02, h12⟩
  · left
    rw [hchar true true false (by simp [h01]) (by simp [h02]) (by simp [h12])]
    simp only [↓reduceIte, Bool.false_eq_true, sup_bot_eq]
    exact iso_of_perm (permFin3 (Equiv.refl _)) (by decide)
  · left
    rw [hchar true false true (by simp [h01]) (by simp [h02]) (by simp [h12])]
    simp only [↓reduceIte, Bool.false_eq_true, sup_bot_eq]
    exact iso_of_perm (permFin3 (Equiv.swap 0 1)) (by decide)
  · right; right
    rw [hchar true false false (by simp [h01]) (by simp [h02]) (by simp [h12])]
    simp only [↓reduceIte, Bool.false_eq_true, sup_bot_eq]
    exact iso_of_perm (permFin3 (Equiv.swap 0 2)) (by decide)
  · left
    rw [hchar false true true (by simp [h01]) (by simp [h02]) (by simp [h12])]
    simp only [↓reduceIte, Bool.false_eq_true, sup_bot_eq]
    exact iso_of_perm (permFin3 (Equiv.swap 0 2)) (by decide)
  · right; right
    rw [hchar false true false (by simp [h01]) (by simp [h02]) (by simp [h12])]
    simp only [↓reduceIte, Bool.false_eq_true, sup_bot_eq]
    exact iso_of_perm (permFin3 (Equiv.swap 0 1)) (by decide)
  · right; right
    rw [hchar false false true (by simp [h01]) (by simp [h02]) (by simp [h12])]
    simp only [↓reduceIte, Bool.false_eq_true, sup_bot_eq]
    exact iso_of_perm (permFin3 (Equiv.refl _)) (by decide)
  · right; left
    rw [hchar false false false (by simp [h01]) (by simp [h02]) (by simp [h12])]
    simp only [↓reduceIte, Bool.false_eq_true, sup_bot_eq]
    exact iso_of_perm (permFin3 (Equiv.refl _)) (by decide)

/-- Example (`L492`): `P_2 ∪ 3K_1` has `\varpi(P_2 ∪ 3K_1) = 3` and `\varpi_i(P_2 ∪ 3K_1) = 5`,
realizing the five pairwise non-isomorphic intermediate graphs `K_3 ∪ 2K_1`, `P_4 ∪ K_1`,
`K_3 + 2K_1`, `K_2 + 3K_1`, and `\overline{P_3 ∪ 2K_1}` and no others. -/
theorem p2SumBot3_marcelloIndex : marcelloIndex p2SumBot3 = 5 := by
  let S_tgt := {c : Quotient (isoSetoid (Fin 2 ⊕ Fin 3)) |
    ∃ (k : ℕ) (seq : Fin (k + 1) → SimpleGraph (Fin 2 ⊕ Fin 3)) (i : Fin (k + 1)),
      marcelloNumber p2SumBot3 = (k : ℕ∞) ∧ IsMarcelloSequence p2SumBot3 seq ∧
      0 < i.val ∧ i.val < k ∧ Quotient.mk (isoSetoid (Fin 2 ⊕ Fin 3)) (seq i) = c}
  have hmem_of_step : ∀ {G₁ G₂ : SimpleGraph (Fin 2 ⊕ Fin 3)},
      MarcelloGlobalStep p2SumBot3 G₁ → MarcelloGlobalStep G₁ G₂ → MarcelloGlobalStep G₂ ⊤ →
      Quotient.mk (isoSetoid (Fin 2 ⊕ Fin 3)) G₁ ∈ S_tgt ∧
        Quotient.mk (isoSetoid (Fin 2 ⊕ Fin 3)) G₂ ∈ S_tgt := by
    intro G₁ G₂ hs1 hs2 hs3
    let seq : Fin (3 + 1) → SimpleGraph (Fin 2 ⊕ Fin 3) :=
      ![p2SumBot3, G₁, G₂, ⊤]
    have hseq : IsMarcelloSequence p2SumBot3 seq := by
      refine ⟨rfl, fun i ↦ ?_, rfl⟩
      fin_cases i
      · exact hs1
      · exact hs2
      · exact hs3
    exact ⟨⟨3, seq, 1, p2SumBot3_marcelloNumber, hseq, by decide, by decide, rfl⟩,
      ⟨3, seq, 2, p2SumBot3_marcelloNumber, hseq, by decide, by decide, rfl⟩⟩
  have hK3_G2A := hmem_of_step p2SumBot3_step_K3 p2SumBot3K3_step_G2A p2SumBot3G2A_step_top
  have hP4_G2B := hmem_of_step p2SumBot3_step_P4 p2SumBot3P4_step_G2B p2SumBot3G2B_step_top
  have hP4_G2C := hmem_of_step p2SumBot3_step_P4 p2SumBot3P4_step_G2C p2SumBot3G2C_step_top
  have hK3_ne_P4 : ∀ (e : p2SumBot3K3 ≃g p2SumBot3P4), False := fun e ↦ by
    have hK3_iso : (Finset.univ.filter (fun v ↦ p2SumBot3K3.degree v = 0)).card = 2 := by
      simp only [degree_eq_card_filter_adj]; decide
    have hP4_iso : (Finset.univ.filter (fun v ↦ p2SumBot3P4.degree v = 0)).card = 1 := by
      simp only [degree_eq_card_filter_adj]; decide
    have hbij : (Finset.univ.filter (fun v ↦ p2SumBot3K3.degree v = 0)).card =
        (Finset.univ.filter (fun v ↦ p2SumBot3P4.degree v = 0)).card :=
      Finset.card_bij (fun v _ ↦ e v)
        (fun v hv ↦ by
          rw [Finset.mem_filter] at hv ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          have hdeg : p2SumBot3P4.degree (e v) = p2SumBot3K3.degree v := e.degree_eq v
          simpa [hdeg] using hv.2)
        (fun _ _ _ _ h ↦ e.injective h)
        (fun w hw ↦ ⟨e.symm w, by
          rw [Finset.mem_filter] at hw ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          have hdeg : p2SumBot3P4.degree w = p2SumBot3K3.degree (e.symm w) := by simp
          simpa [← hdeg] using hw.2, e.apply_symm_apply w⟩)
    omega
  have hinj : Function.Injective (fun idx : Fin 5 ↦ Quotient.mk (isoSetoid _) (gs5 idx)) := by
    intro a b heq
    rcases Quotient.exact heq with ⟨e⟩
    have hc := SimpleGraph.Iso.card_edgeFinset_eq e
    rw [gs5_edge_card, gs5_edge_card] at hc
    fin_cases a <;> fin_cases b
    all_goals first
      | rfl
      | exact absurd hc (by decide)
      | exact False.elim (hK3_ne_P4 e)
      | exact False.elim (hK3_ne_P4 e.symm)
  have hsub : Set.range (fun idx : Fin 5 ↦ Quotient.mk (isoSetoid _) (gs5 idx)) ⊆ S_tgt := by
    rintro _ ⟨idx, rfl⟩
    fin_cases idx
    · exact hK3_G2A.1
    · exact hP4_G2C.1
    · exact hK3_G2A.2
    · exact hP4_G2B.2
    · exact hP4_G2C.2
  have hsup : S_tgt ⊆ Set.range (fun idx : Fin 5 ↦ Quotient.mk (isoSetoid _) (gs5 idx)) := by
    rintro c ⟨k, seq, i, hk, hseq, h0, hlt, rfl⟩
    rw [p2SumBot3_marcelloNumber, show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, Nat.cast_inj] at hk
    subst hk
    have hs1 : MarcelloGlobalStep p2SumBot3 (seq 1) := by
      have h0step : MarcelloGlobalStep (seq 0) (seq 1) := hseq.2.1 0
      rwa [hseq.1] at h0step
    have hs2 : MarcelloGlobalStep (seq 1) (seq 2) := hseq.2.1 1
    have hG2_ne_top : seq 2 ≠ ⊤ := by
      intro htop
      have hr2 : MarcelloReachable p2SumBot3 2 ⊤ :=
        MarcelloReachable.succ hs1 (htop ▸ MarcelloReachable.succ hs2 MarcelloReachable.zero)
      have hle := marcelloNumber_le_natCast hr2
      rw [p2SumBot3_marcelloNumber] at hle
      exact absurd hle (by decide)
    have hi_cases : i = 1 ∨ i = 2 := by
      fin_cases i <;> simp_all
    rcases hi_cases with rfl | rfl
    · rcases step_from_p2SumBot3_iso hs1 with ⟨⟨e0⟩⟩ | ⟨⟨e1⟩⟩
      · exact ⟨0, Quotient.sound ⟨e0.symm⟩⟩
      · exact ⟨1, Quotient.sound ⟨e1.symm⟩⟩
    · rcases step_from_p2SumBot3_iso hs1 with ⟨⟨e0⟩⟩ | ⟨⟨e1⟩⟩
      · have hs2' := hs2.map_iso e0
        let hmap_iso : seq 2 ≃g (seq 2).comap e0.symm := ⟨e0.toEquiv, by simp⟩
        obtain ⟨e2⟩ := step_from_gs5_0_iso hs2'
        exact ⟨2, Quotient.sound ⟨e2.symm.trans hmap_iso.symm⟩⟩
      · have hs2' := hs2.map_iso e1
        let hmap_iso : seq 2 ≃g (seq 2).comap e1.symm := ⟨e1.toEquiv, by simp⟩
        have hne' : (seq 2).comap e1.symm ≠ ⊤ := fun htop ↦ hG2_ne_top (by
          ext u v
          simp only [SimpleGraph.top_adj, ne_eq]
          refine ⟨(seq 2).ne_of_adj, fun hne ↦ ?_⟩
          have hadj : ((seq 2).comap e1.symm).Adj (e1 u) (e1 v) := by
            rw [htop]
            exact e1.injective.ne hne
          simpa [SimpleGraph.comap_adj] using hadj)
        rcases step_from_gs5_1_iso hs2' hne' with ⟨⟨e2⟩⟩ | ⟨⟨e3⟩⟩ | ⟨⟨e4⟩⟩
        · exact ⟨2, Quotient.sound ⟨e2.symm.trans hmap_iso.symm⟩⟩
        · exact ⟨3, Quotient.sound ⟨e3.symm.trans hmap_iso.symm⟩⟩
        · exact ⟨4, Quotient.sound ⟨e4.symm.trans hmap_iso.symm⟩⟩
  have h5 : (Set.range (fun idx : Fin 5 ↦ Quotient.mk (isoSetoid _) (gs5 idx))).ncard = 5 := by
    rw [Set.ncard_range_of_injective hinj, Nat.card_fin]
  have heq_set : S_tgt = Set.range (fun idx : Fin 5 ↦ Quotient.mk (isoSetoid _) (gs5 idx)) :=
    Set.Subset.antisymm hsup hsub
  change S_tgt.ncard = 5
  rw [heq_set, h5]

end MarcelloIndex

section Lemma3AndConclusion

/-- Lemma 3 part (a) (`\label{lem3}`, L500, L505): if `G` is connected and
`MarcelloReachable G k H`, then `H` is connected. -/
theorem lemma3_connected {V : Type*} {G H : SimpleGraph V} {k : ℕ}
    (hconn : G.Connected) (hreach : MarcelloReachable G k H) : H.Connected :=
  hconn.mono hreach.le

private lemma starGraph_iso_eq {V : Type*} {H : SimpleGraph V} {r : V} (e : H ≃g starGraph r) :
    H = starGraph (e.symm r) := by
  ext x y
  rw [← e.map_adj_iff, SimpleGraph.starGraph_adj, SimpleGraph.starGraph_adj,
    e.injective.ne_iff]
  constructor
  · rintro ⟨hne, hx | hy⟩
    · exact ⟨hne, Or.inl (e.injective (by simp [hx]))⟩
    · exact ⟨hne, Or.inr (e.injective (by simp [hy]))⟩
  · rintro ⟨hne, rfl | rfl⟩
    · exact ⟨hne, Or.inl (by simp)⟩
    · exact ⟨hne, Or.inr (by simp)⟩

/-- Single-step Lemma 3 part (b) (`\label{lem3}`, L502, L507): a non-null graph `G` of order
`n ≥ 3` not isomorphic to a star cannot yield a star in one global Marcello iteration. -/
theorem lemma3_starGraph_step {V : Type*} [Fintype V] {G H : SimpleGraph V}
    (hn : 3 ≤ Fintype.card V) (hbot : G ≠ ⊥) (hnot_star : ∀ r : V, ¬Nonempty (G ≃g starGraph r))
    (hstep : MarcelloGlobalStep G H) :
    ∀ r : V, ¬Nonempty (H ≃g starGraph r) := by
  classical
  rintro r ⟨e⟩
  have hH_eq : H = starGraph (e.symm r) := starGraph_iso_eq e
  set r' : V := e.symm r
  clear_value r'
  clear e
  subst hH_eq
  have hG_ne : G ≠ starGraph r' := fun h ↦ hnot_star r' ⟨h ▸ SimpleGraph.Iso.refl⟩
  have hex_edge : ∃ u v, G.Adj u v := by
    by_contra hno
    push Not at hno
    exact hbot (by ext x y; simp [hno x y])
  obtain ⟨u₀, v₀, huv₀⟩ := hex_edge
  have hadj_r' : ∃ w₀, G.Adj r' w₀ := by
    have hstar : (starGraph r').Adj u₀ v₀ := hstep.le huv₀
    rw [SimpleGraph.starGraph_adj] at hstar
    rcases hstar.2 with rfl | rfl
    · exact ⟨v₀, huv₀⟩
    · exact ⟨u₀, huv₀.symm⟩
  obtain ⟨w₀, hw₀⟩ := hadj_r'
  have hnot_adj_r' : ∃ z₀, z₀ ≠ r' ∧ ¬G.Adj r' z₀ := by
    by_contra hall
    push Not at hall
    apply hG_ne
    ext x y
    constructor
    · exact fun h ↦ hstep.le h
    · intro hxy
      rw [SimpleGraph.starGraph_adj] at hxy
      rcases hxy.2 with rfl | rfl
      · exact hall y hxy.1.symm
      · exact (hall x hxy.1).symm
  obtain ⟨z₀, hz₀_ne, hz₀_na⟩ := hnot_adj_r'
  have hr'_act : r' ∈ activeVertices G := by
    rw [mem_activeVertices_iff_degree]
    refine ⟨?_, ?_⟩
    · rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w₀, by simpa using hw₀⟩
    · have hsub : G.neighborFinset r' ⊆ (Finset.univ.erase r').erase z₀ := by
        intro x hx
        rw [SimpleGraph.mem_neighborFinset] at hx
        rw [Finset.mem_erase, Finset.mem_erase]
        refine ⟨fun hxz ↦ hz₀_na (hxz ▸ hx), (G.ne_of_adj hx).symm, Finset.mem_univ _⟩
      have hcard_le := Finset.card_le_card hsub
      rw [SimpleGraph.card_neighborFinset_eq_degree,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hz₀_ne, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hcard_le
      omega
  have hw₀_act : w₀ ∈ activeVertices G := by
    rw [mem_activeVertices_iff_degree]
    refine ⟨?_, ?_⟩
    · rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨r', by simpa using hw₀.symm⟩
    · have hsub : G.neighborFinset w₀ ⊆ {r'} := by
        intro x hx
        rw [SimpleGraph.mem_neighborFinset] at hx
        have hst : (starGraph r').Adj w₀ x := hstep.le hx
        rw [SimpleGraph.starGraph_adj] at hst
        rcases hst.2 with h1 | rfl
        · exact absurd (h1 ▸ hw₀) (G.loopless.irrefl _)
        · exact Finset.mem_singleton_self _
      have hcard_le := Finset.card_le_card hsub
      rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_singleton] at hcard_le
      omega
  suffices hgen : ∀ {X : Set V} {H₀ H₂ : SimpleGraph V},
      MarcelloGlobalFrom G X H₀ H₂ → H₂ = starGraph r' → w₀ ∈ X →
        G ≤ H₀ → H₀ ≤ starGraph r' → False from
    hgen hstep rfl hw₀_act le_rfl hstep.le
  intro X H₀ H₂ hfrom
  induction hfrom with
  | @done X H₀ hexit =>
    rintro rfl hwX _ hle
    rcases hexit with htop | h_emp | huniv
    · have hadj : (starGraph r').Adj w₀ z₀ := by
        rw [htop, top_adj]
        exact fun hwz ↦ hz₀_na (hwz ▸ hw₀)
      rw [SimpleGraph.starGraph_adj] at hadj
      rcases hadj.2 with h1 | rfl
      · exact absurd (h1 ▸ hw₀) (G.loopless.irrefl _)
      · exact hz₀_ne rfl
    · rw [h_emp] at hwX; exact hwX
    · have hst : (starGraph r').Adj w₀ z₀ := hle (huniv w₀ hwX (fun hwz ↦ hz₀_na (hwz ▸ hw₀)))
      rw [SimpleGraph.starGraph_adj] at hst
      rcases hst.2 with h1 | rfl
      · exact absurd (h1 ▸ hw₀) (G.loopless.irrefl _)
      · exact hz₀_ne rfl
  | @step X H₀ H' v hv _ S hS_sub hS_card hrest ih =>
    rintro rfl hwX hG_le hle
    have hle_next : addStarEdges H₀ v S ≤ starGraph r' := hrest.le
    by_cases hvw : v = w₀
    · subst hvw
      have hdeg_pos : 0 < (G.neighborSet v).ncard := by
        rw [SimpleGraph.ncard_neighborSet, ← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨r', by simpa using hw₀.symm⟩
      have hnon_pos : 0 < (nonNeighbors H₀ v).ncard := by
        rw [Set.ncard_pos (Set.toFinite _)]
        refine ⟨z₀, ?_, fun hadj ↦ ?_⟩
        · rintro rfl
          exact hz₀_na hw₀
        · have hst : (starGraph r').Adj v z₀ := hle hadj
          rw [SimpleGraph.starGraph_adj] at hst
          rcases hst.2 with h1 | rfl
          · exact absurd (h1 ▸ hw₀) (G.loopless.irrefl _)
          · exact hz₀_ne rfl
      obtain ⟨u, hu⟩ := (Set.ncard_pos (Set.toFinite _)).mp (hS_card ▸ lt_min hdeg_pos hnon_pos)
      have hst : (starGraph r').Adj v u :=
        hle_next (Or.inr ⟨(hS_sub hu).1.symm, Or.inl ⟨rfl, hu⟩⟩)
      rw [SimpleGraph.starGraph_adj] at hst
      rcases hst.2 with h1 | rfl
      · exact absurd (h1 ▸ hw₀) (G.loopless.irrefl _)
      · exact (hS_sub hu).2 (hG_le hw₀.symm)
    · exact ih rfl ⟨hwX, Ne.symm hvw⟩ (hG_le.trans (le_addStarEdges H₀ v ↑S)) hle_next

/-- Lemma 3 part (b) (`\label{lem3}`, L502, L507) for arbitrary positive step counts `k ≥ 1`. -/
theorem lemma3_starGraph {V : Type*} [Fintype V] {G H : SimpleGraph V} {k : ℕ}
    (hn : 3 ≤ Fintype.card V) (hk : 1 ≤ k) (hbot : G ≠ ⊥)
    (hnot_star : ∀ r : V, ¬Nonempty (G ≃g starGraph r))
    (hreach : MarcelloReachable G k H) :
    ∀ r : V, ¬Nonempty (H ≃g starGraph r) := by
  induction k generalizing G with
  | zero => omega
  | succ k ih =>
    cases hreach with
    | @succ _ _ G₁ _ hstep hrest =>
      have h1 : ∀ r : V, ¬Nonempty (G₁ ≃g starGraph r) :=
        lemma3_starGraph_step hn hbot hnot_star hstep
      cases k with
      | zero =>
        rw [marcelloReachable_zero_iff] at hrest
        rwa [hrest]
      | succ k' =>
        have hbot₁ : G₁ ≠ ⊥ := fun h ↦ hbot (le_bot_iff.mp (h ▸ hstep.le))
        exact ih (by omega) hbot₁ h1 hrest

private def nonIsoBound (n : ℕ) : ℕ → ℕ
  | 0 => n
  | j + 1 => nonIsoBound n j + nonIsoBound n j * nonIsoBound n j

private lemma ncard_nonIsolated_step {V : Type*} [Finite V] {H H' : SimpleGraph V}
    (hstep : MarcelloGlobalStep H H') :
    {v : V | ¬H'.IsIsolated v}.ncard ≤
      {v : V | ¬H.IsIsolated v}.ncard +
        {v : V | ¬H.IsIsolated v}.ncard * {v : V | ¬H.IsIsolated v}.ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨f, hf_mem, hf_card, _, heq⟩ := hstep.exists_edgeMap
  let I : Finset V := Finset.univ.filter (fun v ↦ ¬H.IsIsolated v)
  let I' : Finset V := Finset.univ.filter (fun v ↦ ¬H'.IsIsolated v)
  let added : Finset V := I.biUnion (fun v ↦ Finset.univ.filter (fun w ↦ w ∈ f v))
  have hI_eq : {v : V | ¬H.IsIsolated v} = ↑I := by ext v; simp [I]
  have hI'_eq : {v : V | ¬H'.IsIsolated v} = ↑I' := by ext v; simp [I']
  have hsub : I' ⊆ I ∪ added := by
    intro x hx
    simp only [I', Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.IsIsolated,
      not_forall, not_not] at hx
    obtain ⟨y, hxy⟩ := hx
    rw [heq, SimpleGraph.sup_adj, symmEdgesGraph_adj] at hxy
    rw [Finset.mem_union]
    rcases hxy with h0 | ⟨_, hy | hx⟩
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hiso ↦ hiso y h0⟩)
    · have hv_act := (mem_activeVertices_iff_not_isIsolated_not_isUniversal H x).mp
        (hf_mem x ⟨y, hy⟩)
      exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_act.1⟩)
    · have hy_act := (mem_activeVertices_iff_not_isIsolated_not_isUniversal H y).mp
        (hf_mem y ⟨x, hx⟩)
      refine Or.inr (Finset.mem_biUnion.mpr ⟨y, ?_, ?_⟩)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_act.1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
  have hadded_card : added.card ≤ I.card * I.card := by
    refine (Finset.card_biUnion_le).trans ?_
    have hterm : ∀ v ∈ I, (Finset.univ.filter (fun w ↦ w ∈ f v)).card ≤ I.card := by
      intro v _
      have hfv : (↑(Finset.univ.filter (fun w ↦ w ∈ f v)) : Set V) = f v := by ext w; simp
      rw [← Set.ncard_coe_finset, hfv]
      refine (hf_card v).trans ?_
      rw [← Set.ncard_coe_finset, ← hI_eq]
      refine Set.ncard_le_ncard (fun w hw hiso ↦ hiso v hw.symm) (Set.toFinite _)
    calc ∑ v ∈ I, (Finset.univ.filter (fun w ↦ w ∈ f v)).card
        ≤ ∑ _ ∈ I, I.card := Finset.sum_le_sum hterm
      _ = I.card * I.card := by simp
  rw [hI'_eq, hI_eq, Set.ncard_coe_finset, Set.ncard_coe_finset]
  have hc := Finset.card_le_card hsub
  have hu := Finset.card_union_le I added
  omega

private lemma nonIsoBound_mono {n j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    nonIsoBound n j₁ ≤ nonIsoBound n j₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    simp only [nonIsoBound]
    omega

/-- Conclusion (`L511--514`): for any fixed `n`, `\varpi(P_n ∪ \mathfrak{N}_m) → ∞` as `m → ∞`
(both as explicit lower bounds for every `B : ℕ` and as
`Filter.Tendsto ... Filter.atTop (nhds ⊤)`). -/
theorem conclusion_tendsto_top (n : ℕ) :
    Filter.Tendsto
      (fun m : ℕ ↦ marcelloNumber (pathGraph n ⊕g (⊥ : SimpleGraph (Fin m))))
      Filter.atTop (nhds ⊤) := by
  rw [ENat.tendsto_nhds_top_iff_natCast_lt]
  intro B
  rw [Filter.eventually_atTop]
  refine ⟨nonIsoBound n B + 2, fun m hm ↦ ?_⟩
  let G : SimpleGraph (Fin n ⊕ Fin m) := pathGraph n ⊕g (⊥ : SimpleGraph (Fin m))
  have hle_succ : ((B + 1 : ℕ) : ℕ∞) ≤ marcelloNumber G := by
    rw [natCast_le_marcelloNumber_iff]
    intro j hj hr
    have h0' : {v : Fin n ⊕ Fin m | ¬G.IsIsolated v}.ncard ≤ nonIsoBound n 0 := by
      have hsub : {v : Fin n ⊕ Fin m | ¬G.IsIsolated v} ⊆
          Set.range (Sum.inl : Fin n → Fin n ⊕ Fin m) := by
        rintro (i | j') hiso
        · exact ⟨i, rfl⟩
        · exfalso
          apply hiso
          rintro (i | j'') hadj
          · exact SimpleGraph.not_adj_sum_inl_inr _ _ hadj.symm
          · exact hadj
      have hcard : (Set.range (Sum.inl : Fin n → Fin n ⊕ Fin m)).ncard = n := by
        rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq hcard
    have hj_bound : ∀ {G₀ H : SimpleGraph (Fin n ⊕ Fin m)} {t d : ℕ},
        MarcelloReachable G₀ t H →
        {v : Fin n ⊕ Fin m | ¬G₀.IsIsolated v}.ncard ≤ nonIsoBound n d →
        {v : Fin n ⊕ Fin m | ¬H.IsIsolated v}.ncard ≤ nonIsoBound n (d + t) := by
      intro G₀ H t d hrt
      induction hrt generalizing d with
      | zero => exact fun h0G ↦ by simpa using h0G
      | @succ s G₀ G₁ G₂ hstep _ ih =>
        intro h0G
        have h1 := ncard_nonIsolated_step hstep
        have hle1 : {v | ¬G₁.IsIsolated v}.ncard ≤ nonIsoBound n (d + 1) := by
          simp only [nonIsoBound]
          have := Nat.mul_le_mul h0G h0G
          omega
        have hidx : (d + 1) + s = d + (s + 1) := by omega
        exact hidx ▸ ih hle1
    have htop_noniso : {v : Fin n ⊕ Fin m |
        ¬(⊤ : SimpleGraph (Fin n ⊕ Fin m)).IsIsolated v}.ncard = n + m := by
      have huniv :
          {v : Fin n ⊕ Fin m | ¬(⊤ : SimpleGraph (Fin n ⊕ Fin m)).IsIsolated v} = Set.univ := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, SimpleGraph.IsIsolated, top_adj,
          not_forall, not_not]
        rcases v with i | j'
        · exact ⟨.inr ⟨0, by omega⟩, by simp⟩
        · refine ⟨.inr ⟨if j'.val = 0 then 1 else 0, by split_ifs <;> omega⟩, ?_⟩
          simp only [Sum.inr.injEq, Fin.ext_iff]
          split_ifs <;> omega
      rw [huniv, Set.ncard_univ, Nat.card_sum, Nat.card_fin, Nat.card_fin]
    have hjb := hj_bound (d := 0) hr h0'
    rw [htop_noniso, Nat.zero_add] at hjb
    have hmono := nonIsoBound_mono (n := n) (show j ≤ B by omega)
    omega
  exact lt_of_lt_of_le (by norm_cast; omega) hle_succ

/-- Conjecture part (a) (`L518--522`): every non-complete, connected graph `G` with at most one
pendant vertex satisfying `\sum_{0 < deg(v) < n - 1} deg(v) + |E(G)| > n(n - 1) / 2` has
`\varpi(G) = 1`. (False; disproved by `not_marcelloConjectureA` using `K_{2,6}`.) -/
def MarcelloConjectureA.{u} : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G ≠ ⊤ → G.Connected → {v : V | G.IsPendant v}.ncard ≤ 1 →
    Fintype.card V * (Fintype.card V - 1) / 2 <
      (∑ v ∈ Finset.univ.filter (fun v ↦ 0 < G.degree v ∧ G.degree v < Fintype.card V - 1),
        G.degree v) + G.edgeFinset.card →
    marcelloNumber G = 1

/-- Unfolding lemma for `MarcelloConjectureA`. -/
theorem marcelloConjectureA_iff.{u} :
    MarcelloConjectureA.{u} ↔
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G ≠ ⊤ → G.Connected → {v : V | G.IsPendant v}.ncard ≤ 1 →
        Fintype.card V * (Fintype.card V - 1) / 2 <
          (∑ v ∈ Finset.univ.filter (fun v ↦ 0 < G.degree v ∧ G.degree v < Fintype.card V - 1),
            G.degree v) + G.edgeFinset.card →
        marcelloNumber G = 1 := Iff.rfl

/-- Conjecture part (b) (`L524--528`): every non-complete, connected graph `G` with at most one
pendant vertex satisfying `\sum_{0 < deg(v) < n - 1} deg(v) + |E(G)| = n(n - 1) / 2` has
`\varpi(G) = 1` or `\varpi(G) = 2`. -/
def MarcelloConjectureB.{u} : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G ≠ ⊤ → G.Connected → {v : V | G.IsPendant v}.ncard ≤ 1 →
    (∑ v ∈ Finset.univ.filter (fun v ↦ 0 < G.degree v ∧ G.degree v < Fintype.card V - 1),
      G.degree v) + G.edgeFinset.card = Fintype.card V * (Fintype.card V - 1) / 2 →
    marcelloNumber G = 1 ∨ marcelloNumber G = 2

/-- Unfolding lemma for `MarcelloConjectureB`. -/
theorem marcelloConjectureB_iff.{u} :
    MarcelloConjectureB.{u} ↔
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G ≠ ⊤ → G.Connected → {v : V | G.IsPendant v}.ncard ≤ 1 →
        (∑ v ∈ Finset.univ.filter (fun v ↦ 0 < G.degree v ∧ G.degree v < Fintype.card V - 1),
          G.degree v) + G.edgeFinset.card = Fintype.card V * (Fintype.card V - 1) / 2 →
        marcelloNumber G = 1 ∨ marcelloNumber G = 2 := Iff.rfl

/-- Disproof of Conjecture part (a) (`L518--522`): `K_{2,6} = \mathfrak{N}_2 + \mathfrak{N}_6`
(lifted to `Type u`) is non-complete, connected, has `0` pendant vertices, and satisfies
`\sum_{0 < deg(v) < n - 1} deg(v) + |E(G)| = 36 > 28 = n(n - 1) / 2`, yet `\varpi(K_{2,6}) ≠ 1`
by Proposition 2. -/
theorem not_marcelloConjectureA.{u} : ¬MarcelloConjectureA.{u} := by
  intro hconj
  let G : SimpleGraph (Fin 2 ⊕ Fin 6) :=
    (⊥ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 6))
  let GU : SimpleGraph (ULift.{u} (Fin 2 ⊕ Fin 6)) :=
    G.comap Equiv.ulift
  let eIso : GU ≃g G := ⟨Equiv.ulift, Iff.rfl⟩
  have hne_top : GU ≠ ⊤ := fun h ↦ by
    have hadj : (⊤ : SimpleGraph (ULift.{u} (Fin 2 ⊕ Fin 6))).Adj
        (ULift.up (.inr 0)) (ULift.up (.inr 1)) := by decide
    rw [← h] at hadj
    exact hadj
  have hconnG : G.Connected := by
    have h0 : ∀ x : Fin 2 ⊕ Fin 6, G.Reachable x (.inl 0) := fun x ↦ by
      rcases x with i | j
      · fin_cases i
        · exact Reachable.refl _
        · exact (Adj.reachable (SimpleGraph.join_adj_inl_inr 1 0)).trans
            (Adj.reachable (SimpleGraph.join_adj_inr_inl 0 0))
      · exact Adj.reachable (SimpleGraph.join_adj_inr_inl j 0)
    exact ⟨fun x y ↦ (h0 x).trans (h0 y).symm⟩
  have hconn : GU.Connected := eIso.symm.connected_iff.mp hconnG
  have hdeg_eq : ∀ u : ULift.{u} (Fin 2 ⊕ Fin 6), GU.degree u = G.degree u.down :=
    fun u ↦ eIso.degree_eq u |>.symm
  have hpend : {v : ULift.{u} (Fin 2 ⊕ Fin 6) | GU.IsPendant v}.ncard ≤ 1 := by
    have hemp : {v : ULift.{u} (Fin 2 ⊕ Fin 6) | GU.IsPendant v} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, SimpleGraph.isPendant_iff,
        hdeg_eq, degree_eq_card_filter_adj]
      rcases v with ⟨i | j⟩ <;> [fin_cases i; fin_cases j] <;> decide
    rw [hemp]
    simp
  have hsum_gt :
      Fintype.card (ULift.{u} (Fin 2 ⊕ Fin 6)) *
          (Fintype.card (ULift.{u} (Fin 2 ⊕ Fin 6)) - 1) / 2 <
        (∑ v ∈ Finset.univ.filter (fun v ↦
          0 < GU.degree v ∧ GU.degree v < Fintype.card (ULift.{u} (Fin 2 ⊕ Fin 6)) - 1),
          GU.degree v) + GU.edgeFinset.card := by
    have hcard_eq : Fintype.card (ULift.{u} (Fin 2 ⊕ Fin 6)) = Fintype.card (Fin 2 ⊕ Fin 6) :=
      Fintype.card_ulift (Fin 2 ⊕ Fin 6)
    have hE_eq : GU.edgeFinset.card = G.edgeFinset.card :=
      SimpleGraph.Iso.card_edgeFinset_eq eIso
    have hsum_eq :
        (∑ v ∈ Finset.univ.filter (fun v ↦
          0 < GU.degree v ∧ GU.degree v < Fintype.card (ULift.{u} (Fin 2 ⊕ Fin 6)) - 1),
          GU.degree v) =
        (∑ w ∈ Finset.univ.filter (fun w ↦
          0 < G.degree w ∧ G.degree w < Fintype.card (Fin 2 ⊕ Fin 6) - 1),
          G.degree w) := by
      refine Finset.sum_bij (fun v _ ↦ v.down) ?_ ?_ ?_ ?_
      · intro v hv
        rw [Finset.mem_filter] at hv ⊢
        exact ⟨Finset.mem_univ _, by simpa [hdeg_eq, hcard_eq] using hv.2⟩
      · intro a _ b _ h; exact ULift.ext h
      · intro w hw
        refine ⟨ULift.up w, ?_, rfl⟩
        rw [Finset.mem_filter] at hw ⊢
        exact ⟨Finset.mem_univ _, by simpa [hdeg_eq, hcard_eq] using hw.2⟩
      · intro v _; exact hdeg_eq v
    rw [hsum_eq, hcard_eq, hE_eq]
    have hdeg_sum : ∑ v ∈ Finset.univ.filter (fun v ↦
        0 < G.degree v ∧ G.degree v < Fintype.card (Fin 2 ⊕ Fin 6) - 1), G.degree v = 24 := by
      simp only [degree_eq_card_filter_adj]; decide
    have hE : G.edgeFinset.card = 12 := by
      have hs := G.sum_degrees_eq_twice_card_edges
      simp only [degree_eq_card_filter_adj] at hs
      have h24 : (∑ v : Fin 2 ⊕ Fin 6, (Finset.univ.filter (fun w ↦ G.Adj v w)).card) = 24 := by
        decide
      omega
    have h28 : Fintype.card (Fin 2 ⊕ Fin 6) * (Fintype.card (Fin 2 ⊕ Fin 6) - 1) / 2 = 28 := by
      decide
    omega
  have h1 : marcelloNumber GU = 1 :=
    hconj (ULift.{u} (Fin 2 ⊕ Fin 6)) GU hne_top hconn hpend hsum_gt
  rw [Iso.marcelloNumber_eq eIso] at h1
  have hprop := (proposition2_bot_join_bot (m := 2) (n := 6) (by decide) (by decide)).mp h1
  omega

end Lemma3AndConclusion

end Papers.arxiv_2507_02015
