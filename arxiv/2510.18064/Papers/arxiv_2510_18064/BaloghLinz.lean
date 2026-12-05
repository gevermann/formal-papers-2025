module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Hamrick, Gary Hu, "Lower Bounds on
   Intersection Families for Certain Graphs", arXiv:2510.18064 (v2),
   https://arxiv.org/abs/2510.18064. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.IntersectingFamily
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs
public import Papers.arxiv_2510_18064.Multipartite

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparison to the Balogh–Linz Bound for Complete Multipartite Intersecting Families

Formalization of Section 3 (*Comparison to the Balogh-Linz Bound*) of Paul Hamrick and Gary Hu,
*Lower Bounds on Intersection Families for Certain Graphs* (`arXiv:2510.18064v2`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). We establish the exact ordered-pair
edge-sum identity for `SimpleGraph.completeMultipartiteGraphFin`, construct the Balogh–Linz host
family of subgraphs of `K_{s_1, ..., s_r, t + 2 S}` and prove its
`K_{s_1, ..., s_r, t}`-intersecting lower bound, and analyze the validity ranges, validity gaps,
asymptotic dominance, and exact crossover thresholds comparing the linear multipartite improvement
factor against the polynomial Balogh–Linz improvement factor.

## Main declarations
- Exact multipartite edge-sum identities:
  `card_edgeFinset_completeMultipartiteGraphFin_eq_sum_lt`,
  `card_edgeFinset_completeMultipartiteGraphFin_snoc_eq_sum`.
- Balogh–Linz construction and lower bound:
  `baloghLinzSubgraph`, `baloghLinzSubgraph_le`, `baloghLinzSubgraph_injective`,
  `baloghLinzHostFamily`, `baloghLinzHostFamily_def`, `mem_baloghLinzHostFamily`,
  `card_baloghLinzHostFamily`, `isSubgraphIntersecting_baloghLinzHostFamily`,
  `exists_baloghLinz_completeMultipartite_intersecting`.
- Improvement factor comparison and crossover thresholds:
  `baloghLinzFactor`, `baloghLinzFactor_def`, `multipartiteFactor`, `multipartiteFactor_def`,
  `one_lt_multipartiteFactor_iff`, `one_lt_baloghLinzFactor_iff`, `validity_gap_nonempty`,
  `validity_gap_card_table`, `exists_forall_multipartiteFactor_lt_baloghLinzFactor`,
  `crossover_two`, `crossover_three`, `crossover_four`, `crossover_five`,
  `table_one_five_crossover_exact`, `comparison_five_at_1014`.

## Source correspondence
In `main3.tex` (`arXiv:2510.18064v2`), Section 3
(`\label{sec:Linz-Balogh}`, lines 148–207):
- Theorem 3.1 (`\label{thm:balogh-linz}`, lines 154–159):
  `card_edgeFinset_completeMultipartiteGraphFin_eq_sum_lt`,
  `card_edgeFinset_completeMultipartiteGraphFin_snoc_eq_sum`, `baloghLinzHostFamily`,
  `exists_baloghLinz_completeMultipartite_intersecting`.
- Improvement factor analysis and Table 1 (`\label{tab:comparison}`, lines 159–207):
  `baloghLinzFactor`, `multipartiteFactor`, `one_lt_multipartiteFactor_iff`,
  `one_lt_baloghLinzFactor_iff`, `validity_gap_nonempty`, `validity_gap_card_table`,
  `exists_forall_multipartiteFactor_lt_baloghLinzFactor`, `crossover_two`, `crossover_three`,
  `crossover_four`, `crossover_five`, `table_one_five_crossover_exact`,
  `comparison_five_at_1014`.
-/

public section

namespace Papers.arxiv_2510_18064

open Finset SimpleGraph
open scoped BigOperators

/-! ### 1. Exact Multipartite Edge-Sum Identity -/

section MultipartiteEdgeSum

/-- The number of edges of `completeMultipartiteGraphFin s` equals the sum of pairwise part-size
products `s i * s j` over ordered pairs `i < j`. -/
theorem card_edgeFinset_completeMultipartiteGraphFin_eq_sum_lt {r : ℕ} (s : Fin r → ℕ) :
    #(completeMultipartiteGraphFin s).edgeFinset =
      ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (i < ·), s i * s j := by
  have h2 := two_mul_card_edgeFinset_completeMultipartiteGraphFin s
  have hsq : (∑ i : Fin r, s i) ^ 2 = ∑ i : Fin r, ∑ j : Fin r, s i * s j := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
  have hsplit : ∑ i : Fin r, ∑ j : Fin r, s i * s j =
      (∑ i : Fin r, ∑ j ∈ Finset.univ.filter (i < ·), s i * s j) +
      (∑ i : Fin r, s i ^ 2) +
      (∑ i : Fin r, ∑ j ∈ Finset.univ.filter (· < i), s i * s j) := by
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdiag : s i ^ 2 = ∑ j : Fin r, if i = j then s i * s j else 0 := by
      simp [sq]
    rw [hdiag, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, hij.ne, hij.not_gt]
    · simp
    · simp [hji, hji.ne', hji.not_gt]
  have hsymm : (∑ i : Fin r, ∑ j ∈ Finset.univ.filter (· < i), s i * s j) =
      ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (i < ·), s i * s j := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm]
  rw [hsq, hsplit, hsymm] at h2
  omega

/-- Appending a part of size `t` to `completeMultipartiteGraphFin s` yields the ordered-pair edge
sum plus `∑ i, s i * t`. -/
theorem card_edgeFinset_completeMultipartiteGraphFin_snoc_eq_sum {r : ℕ} (s : Fin r → ℕ) (t : ℕ) :
    #(completeMultipartiteGraphFin (Fin.snoc s t)).edgeFinset =
      (∑ i : Fin r, ∑ j ∈ Finset.univ.filter (i < ·), s i * s j) + ∑ i : Fin r, s i * t := by
  rw [card_edgeFinset_completeMultipartiteGraphFin_snoc,
    card_edgeFinset_completeMultipartiteGraphFin_eq_sum_lt, Finset.sum_mul]

end MultipartiteEdgeSum

/-! ### 2. Balogh–Linz Host Construction and Lower Bound -/

section BaloghLinzConstruction

private def baloghLinzToA {r : ℕ} (s : Fin r → ℕ) (t : ℕ) (a : Σ i : Fin r, Fin (s i)) :
    Σ i : Fin (r + 1), Fin (Fin.snoc (α := fun _ ↦ ℕ) s (t + 2 * ∑ i, s i) i) :=
  ⟨a.1.castSucc, a.2.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) (t + 2 * ∑ i, s i) s a.1).symm⟩

private def baloghLinzToB {r : ℕ} (s : Fin r → ℕ) (t : ℕ) (b : Fin (t + 2 * ∑ i, s i)) :
    Σ i : Fin (r + 1), Fin (Fin.snoc (α := fun _ ↦ ℕ) s (t + 2 * ∑ i, s i) i) :=
  ⟨Fin.last r, b.cast (Fin.snoc_last (α := fun _ ↦ ℕ) (t + 2 * ∑ i, s i) s).symm⟩

private lemma baloghLinzToA_injective {r : ℕ} (s : Fin r → ℕ) (t : ℕ) :
    Function.Injective (baloghLinzToA s t) := by
  rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ h
  have hi : i₁ = i₂ := Fin.castSucc_injective r (congrArg Sigma.fst h)
  subst hi
  have hx : x₁.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) (t + 2 * ∑ i, s i) s i₁).symm =
      x₂.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) (t + 2 * ∑ i, s i) s i₁).symm :=
    eq_of_heq (Sigma.mk.inj h).2
  exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simpa using congrArg Fin.val hx)))

private lemma baloghLinzToB_injective {r : ℕ} (s : Fin r → ℕ) (t : ℕ) :
    Function.Injective (baloghLinzToB s t) := by
  intro b₁ b₂ h
  have hb : b₁.cast (Fin.snoc_last (α := fun _ ↦ ℕ) (t + 2 * ∑ i, s i) s).symm =
      b₂.cast (Fin.snoc_last (α := fun _ ↦ ℕ) (t + 2 * ∑ i, s i) s).symm :=
    eq_of_heq (Sigma.mk.inj h).2
  exact Fin.ext (by simpa using congrArg Fin.val hb)

private lemma baloghLinzToA_ne_toB {r : ℕ} (s : Fin r → ℕ) (t : ℕ)
    (a : Σ i : Fin r, Fin (s i)) (b : Fin (t + 2 * ∑ i, s i)) :
    baloghLinzToA s t a ≠ baloghLinzToB s t b := fun h ↦
  Fin.castSucc_ne_last a.1 (congrArg Sigma.fst h)

/-- The Balogh–Linz spanning subgraph of `K_{s_1, ..., s_r, t + 2 S}` indexed by a partial
choice `f : (Σ i, Fin (s i)) → Option (Fin (t + 2 S))`, deleting for each vertex `a` in the first
`r` parts the single edge from `a` to `b` whenever `f a = some b`. -/
def baloghLinzSubgraph {r : ℕ} (s : Fin r → ℕ) (t : ℕ)
    (f : (Σ i : Fin r, Fin (s i)) → Option (Fin (t + 2 * ∑ i, s i))) :
    SimpleGraph (Σ i : Fin (r + 1), Fin (Fin.snoc (α := fun _ ↦ ℕ) s (t + 2 * ∑ i, s i) i)) where
  Adj u v := u.1 ≠ v.1 ∧ ¬ ∃ (a : Σ i : Fin r, Fin (s i)) (b : Fin (t + 2 * ∑ i, s i)),
    f a = some b ∧
      ((u = baloghLinzToA s t a ∧ v = baloghLinzToB s t b) ∨
        (v = baloghLinzToA s t a ∧ u = baloghLinzToB s t b))
  symm.symm _ _ h := ⟨h.1.symm, fun ⟨a, b, hf, hEq⟩ ↦ h.2 ⟨a, b, hf, hEq.symm⟩⟩
  loopless.irrefl _ h := h.1 rfl

/-- Every `baloghLinzSubgraph s t f` is a spanning subgraph of the host graph
`K_{s_1, ..., s_r, t + 2 S}`. -/
theorem baloghLinzSubgraph_le {r : ℕ} (s : Fin r → ℕ) (t : ℕ)
    (f : (Σ i : Fin r, Fin (s i)) → Option (Fin (t + 2 * ∑ i, s i))) :
    baloghLinzSubgraph s t f ≤ completeMultipartiteGraphFin (Fin.snoc s (t + 2 * ∑ i, s i)) :=
  fun _ _ h ↦ h.1

private lemma baloghLinzSubgraph_adj_toA_toB {r : ℕ} (s : Fin r → ℕ) (t : ℕ)
    (f : (Σ i : Fin r, Fin (s i)) → Option (Fin (t + 2 * ∑ i, s i)))
    (a : Σ i : Fin r, Fin (s i)) (b : Fin (t + 2 * ∑ i, s i)) :
    (baloghLinzSubgraph s t f).Adj (baloghLinzToA s t a) (baloghLinzToB s t b) ↔
      f a ≠ some b := by
  constructor
  · intro hadj hfa
    exact hadj.2 ⟨a, b, hfa, Or.inl ⟨rfl, rfl⟩⟩
  · intro hne
    refine ⟨Fin.castSucc_ne_last a.1, ?_⟩
    rintro ⟨a', b', hfa', ⟨hA, hB⟩ | ⟨hBA, _⟩⟩
    · have ha : a = a' := baloghLinzToA_injective s t hA
      have hb : b = b' := baloghLinzToB_injective s t hB
      exact hne (ha ▸ hb ▸ hfa')
    · exact baloghLinzToA_ne_toB s t a' b hBA.symm

/-- Distinct deletion functions `f` produce distinct subgraphs `baloghLinzSubgraph s t f`. -/
theorem baloghLinzSubgraph_injective {r : ℕ} (s : Fin r → ℕ) (t : ℕ) :
    Function.Injective (baloghLinzSubgraph s t) := by
  intro f₁ f₂ hEq
  funext a
  have hiff : ∀ b : Fin (t + 2 * ∑ i, s i), f₁ a = some b ↔ f₂ a = some b := by
    intro b
    have hadj : (baloghLinzSubgraph s t f₁).Adj (baloghLinzToA s t a) (baloghLinzToB s t b) ↔
        (baloghLinzSubgraph s t f₂).Adj (baloghLinzToA s t a) (baloghLinzToB s t b) := by
      rw [hEq]
    rw [baloghLinzSubgraph_adj_toA_toB, baloghLinzSubgraph_adj_toA_toB] at hadj
    exact not_iff_not.mp hadj
  cases h₁ : f₁ a <;> cases h₂ : f₂ a
  · rfl
  · rename_i b₂
    have h := (hiff b₂).mpr h₂
    rw [h₁] at h
    cases h
  · rename_i b₁
    have h := (hiff b₁).mp h₁
    rw [h₂] at h
    cases h
  · rename_i b₁ b₂
    have h := (hiff b₁).mp h₁
    rw [h₂] at h
    exact h.symm

/-- The Balogh–Linz host family on `K_{s_1, ..., s_r, t + 2 S}`, consisting of all subgraphs
`baloghLinzSubgraph s t f`. -/
noncomputable def baloghLinzHostFamily {r : ℕ} (s : Fin r → ℕ) (t : ℕ) :
    Finset (SimpleGraph (Σ i : Fin (r + 1),
      Fin (Fin.snoc (α := fun _ ↦ ℕ) s (t + 2 * ∑ i, s i) i))) := by
  classical exact Finset.univ.image (baloghLinzSubgraph s t)

/-- Definitional unfolding of `baloghLinzHostFamily`. -/
lemma baloghLinzHostFamily_def {r : ℕ} (s : Fin r → ℕ) (t : ℕ) :
    baloghLinzHostFamily s t = by
      classical exact Finset.univ.image (baloghLinzSubgraph s t) := by
  rfl

/-- Membership characterization for `baloghLinzHostFamily`. -/
@[simp, grind =] theorem mem_baloghLinzHostFamily {r : ℕ} {s : Fin r → ℕ} {t : ℕ}
    {F : SimpleGraph (Σ i : Fin (r + 1),
      Fin (Fin.snoc (α := fun _ ↦ ℕ) s (t + 2 * ∑ i, s i) i))} :
    F ∈ baloghLinzHostFamily s t ↔
      ∃ f : (Σ i : Fin r, Fin (s i)) → Option (Fin (t + 2 * ∑ i, s i)),
        baloghLinzSubgraph s t f = F := by
  classical simp [baloghLinzHostFamily_def]

/-- The Balogh–Linz host family has cardinality `(t + 2 * ∑ i, s i + 1) ^ (∑ i, s i)`. -/
theorem card_baloghLinzHostFamily {r : ℕ} (s : Fin r → ℕ) (t : ℕ) :
    #(baloghLinzHostFamily s t) = (t + 2 * ∑ i, s i + 1) ^ (∑ i, s i) := by
  classical
  rw [baloghLinzHostFamily_def, Finset.card_image_of_injective _ (baloghLinzSubgraph_injective s t),
    Finset.card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_sigma]
  simp [Fintype.card_fin]

/-- The Balogh–Linz host family is `K_{s_1, ..., s_r, t}`-intersecting. -/
theorem isSubgraphIntersecting_baloghLinzHostFamily {r : ℕ} (s : Fin r → ℕ) (t : ℕ) :
    (completeMultipartiteGraphFin (Fin.snoc s t)).IsSubgraphIntersecting
      (baloghLinzHostFamily s t : Set (SimpleGraph (Σ i : Fin (r + 1),
        Fin (Fin.snoc (α := fun _ ↦ ℕ) s (t + 2 * ∑ i, s i) i)))) := by
  classical
  set S : ℕ := ∑ i : Fin r, s i
  rw [isSubgraphIntersecting_iff]
  intro F₁ h₁ F₂ h₂
  obtain ⟨f₁, rfl⟩ := mem_baloghLinzHostFamily.mp (Finset.mem_coe.mp h₁)
  obtain ⟨f₂, rfl⟩ := mem_baloghLinzHostFamily.mp (Finset.mem_coe.mp h₂)
  let bad₁ : Finset (Fin (t + 2 * S)) := Finset.univ.biUnion fun a ↦ (f₁ a).toFinset
  let bad₂ : Finset (Fin (t + 2 * S)) := Finset.univ.biUnion fun a ↦ (f₂ a).toFinset
  have hbad_le : ∀ f : (Σ i : Fin r, Fin (s i)) → Option (Fin (t + 2 * S)),
      #(Finset.univ.biUnion fun a ↦ (f a).toFinset) ≤ S := by
    intro f
    calc #(Finset.univ.biUnion fun a ↦ (f a).toFinset)
        ≤ ∑ a : Σ i : Fin r, Fin (s i), #(f a).toFinset := Finset.card_biUnion_le
      _ ≤ ∑ _a : Σ i : Fin r, Fin (s i), 1 := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          cases f a <;> simp
      _ = S := by simp [S, Fintype.card_sigma]
  have hbad_union : #(bad₁ ∪ bad₂) ≤ 2 * S := by
    calc #(bad₁ ∪ bad₂) ≤ #bad₁ + #bad₂ := Finset.card_union_le bad₁ bad₂
      _ ≤ S + S := Nat.add_le_add (hbad_le f₁) (hbad_le f₂)
      _ = 2 * S := by ring
  let good : Finset (Fin (t + 2 * S)) := Finset.univ \ (bad₁ ∪ bad₂)
  have hgood_card : t ≤ #good := by
    have hsub : #good = t + 2 * S - #(bad₁ ∪ bad₂) := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hgood_card
  let eB : Fin t ↪ Fin (t + 2 * S) :=
    (T.equivFinOfCardEq hTcard).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have heB_not_mem : ∀ (j : Fin t) (a : Σ i : Fin r, Fin (s i)),
      f₁ a ≠ some (eB j) ∧ f₂ a ≠ some (eB j) := by
    intro j a
    have hmem : eB j ∈ good := hTsub (T.equivFinOfCardEq hTcard |>.symm j).2
    have hnot : eB j ∉ bad₁ ∪ bad₂ := (Finset.mem_sdiff.mp hmem).2
    rw [Finset.mem_union, not_or] at hnot
    constructor
    · intro hEq
      exact hnot.1 (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, by simp [hEq]⟩)
    · intro hEq
      exact hnot.2 (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, by simp [hEq]⟩)
  let pH : Fin (r + 1) → ℕ := Fin.snoc s t
  let pG : Fin (r + 1) → ℕ := Fin.snoc s (t + 2 * S)
  let emb : ∀ i : Fin (r + 1), Fin (pH i) ↪ Fin (pG i) := Fin.lastCases
    ((Fin.castOrderIso (Fin.snoc_last (α := fun _ ↦ ℕ) t s)).toEquiv.toEmbedding.trans
      (eB.trans (Fin.castOrderIso
        (Fin.snoc_last (α := fun _ ↦ ℕ) (t + 2 * S) s).symm).toEquiv.toEmbedding))
    (fun j ↦ (Fin.castOrderIso ((Fin.snoc_castSucc (α := fun _ ↦ ℕ) t s j).trans
      (Fin.snoc_castSucc (α := fun _ ↦ ℕ) (t + 2 * S) s j).symm)).toEquiv.toEmbedding)
  let φ : (Σ i, Fin (pH i)) → (Σ i, Fin (pG i)) := fun u ↦ ⟨u.1, emb u.1 u.2⟩
  have hφ_inj : Function.Injective φ := fun ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ h ↦ by
    have hi : i₁ = i₂ := congrArg Sigma.fst h
    subst hi
    exact Sigma.ext rfl (heq_of_eq ((emb i₁).injective (eq_of_heq (Sigma.mk.inj h).2)))
  have hφ_not_bad : ∀ (u : Σ i, Fin (pH i)) (b : Fin (t + 2 * S)) (a : Σ i : Fin r, Fin (s i)),
      φ u = baloghLinzToB s t b → f₁ a ≠ some b ∧ f₂ a ≠ some b := by
    rintro ⟨i, x⟩ b a hEq
    have hi : i = Fin.last r := congrArg Sigma.fst hEq
    subst hi
    have hval : (emb (Fin.last r) x).val = b.val := by
      have h2 := eq_of_heq (Sigma.mk.inj hEq).2
      simpa [baloghLinzToB] using congrArg Fin.val h2
    simp only [emb, Fin.lastCases_last, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      OrderIso.coe_toEquiv, Fin.castOrderIso_apply, Fin.val_cast] at hval
    have hb : b = eB (x.cast (Fin.snoc_last (α := fun _ ↦ ℕ) t s)) := Fin.ext hval.symm
    exact hb ▸ heB_not_mem _ a
  refine ⟨⟨⟨φ, fun {u v} hadj ↦ ?_⟩, hφ_inj⟩⟩
  rw [completeMultipartiteGraphFin_adj] at hadj
  refine ⟨⟨hadj, ?_⟩, ⟨hadj, ?_⟩⟩
  · rintro ⟨a, b, hfa, ⟨_, hv⟩ | ⟨_, hu⟩⟩
    · exact (hφ_not_bad v b a hv).1 hfa
    · exact (hφ_not_bad u b a hu).1 hfa
  · rintro ⟨a, b, hfa, ⟨_, hv⟩ | ⟨_, hu⟩⟩
    · exact (hφ_not_bad v b a hv).2 hfa
    · exact (hφ_not_bad u b a hu).2 hfa

private lemma two_mul_add_one_le_two_pow_two_mul {S : ℕ} (hS : 1 ≤ S) :
    2 * S + 1 ≤ 2 ^ (2 * S) := by
  induction hS with
  | refl => norm_num
  | @step m _ ih =>
    have hpow : 2 ^ (2 * m.succ) = 4 * 2 ^ (2 * m) := by
      rw [Nat.succ_eq_add_one, mul_add, mul_one, pow_add]
      ring
    omega

/-- The Balogh–Linz construction yields a `K_{s_1, ..., s_r, t}`-intersecting graph family on
`Fin n` of size `(t + 2 S + 1) ^ S * 2 ^ (n.choose 2 - #H.edgeFinset - 2 * S ^ 2)`, strictly
exceeding the trivial bound `2 ^ (n.choose 2 - #H.edgeFinset)` whenever `t > 2 ^ (2 S) - 2 S - 1`
and `n ≥ 3 S + t`. -/
theorem exists_baloghLinz_completeMultipartite_intersecting {r : ℕ} (hr : 1 ≤ r)
    (s : Fin r → ℕ) (hs : ∀ i, 0 < s i) {t : ℕ}
    (ht : 2 ^ (2 * ∑ i, s i) - 2 * ∑ i, s i - 1 < t) {n : ℕ}
    (hn : 3 * (∑ i, s i) + t ≤ n) :
    let S := ∑ i, s i
    let H := completeMultipartiteGraphFin (Fin.snoc s t)
    ∃ ℋ : Finset (SimpleGraph (Fin n)),
      H.IsSubgraphIntersecting (ℋ : Set (SimpleGraph (Fin n))) ∧
      #ℋ = (t + 2 * S + 1) ^ S * 2 ^ (n.choose 2 - #H.edgeFinset - 2 * S ^ 2) ∧
      (#ℋ : ℝ) =
        ((t + 2 * S + 1 : ℝ) ^ S / (2 : ℝ) ^ (2 * S ^ 2)) *
          (2 : ℝ) ^ (n.choose 2 - #H.edgeFinset) ∧
      2 ^ (n.choose 2 - (∑ i : Fin r, ∑ j ∈ Finset.univ.filter (i < ·), s i * s j) -
        ∑ i : Fin r, s i * t) < #ℋ := by
  classical
  intro S H
  let pG : Fin (r + 1) → ℕ := Fin.snoc s (t + 2 * S)
  let G := completeMultipartiteGraphFin pG
  have hS_pos : 1 ≤ S := by
    let i₀ : Fin r := ⟨0, by omega⟩
    exact le_trans (hs i₀) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
  have hU_card : Fintype.card (Σ i : Fin (r + 1), Fin (pG i)) = 3 * S + t := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin, Fin.sum_univ_castSucc, pG, Fin.snoc_castSucc, Fin.snoc_last]
    change S + (t + 2 * S) = 3 * S + t
    omega
  have hle_n : Fintype.card (Σ i : Fin (r + 1), Fin (pG i)) ≤ Fintype.card (Fin n) := by
    rw [hU_card, Fintype.card_fin]
    exact hn
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hle_n
  have hG_edges : #G.edgeFinset = #H.edgeFinset + 2 * S ^ 2 := by
    rw [card_edgeFinset_completeMultipartiteGraphFin_snoc s (t + 2 * S),
      card_edgeFinset_completeMultipartiteGraphFin_snoc s t]
    change #(completeMultipartiteGraphFin s).edgeFinset + S * (t + 2 * S) =
      #(completeMultipartiteGraphFin s).edgeFinset + S * t + 2 * S ^ 2
    ring
  have hG_le_choose : #G.edgeFinset ≤ n.choose 2 := by
    calc #G.edgeFinset
        ≤ (Fintype.card (Σ i : Fin (r + 1), Fin (pG i))).choose 2 :=
          card_edgeFinset_le_card_choose_two
      _ ≤ n.choose 2 := Nat.choose_le_choose 2 (by omega)
  let ℋ := hostSupergraphFamily G ι (baloghLinzHostFamily s t)
  have hsub : ∀ ⦃F₀⦄, F₀ ∈ baloghLinzHostFamily s t → F₀ ≤ G := by
    intro F₀ hF₀
    obtain ⟨f, rfl⟩ := mem_baloghLinzHostFamily.mp hF₀
    exact baloghLinzSubgraph_le s t f
  have hcard : #ℋ = (t + 2 * S + 1) ^ S * 2 ^ (n.choose 2 - #H.edgeFinset - 2 * S ^ 2) := by
    rw [card_hostSupergraphFamily hsub, card_baloghLinzHostFamily, Fintype.card_fin, hG_edges,
      Nat.sub_add_eq]
  have hcard_real : (#ℋ : ℝ) =
      ((t + 2 * S + 1 : ℝ) ^ S / (2 : ℝ) ^ (2 * S ^ 2)) *
        (2 : ℝ) ^ (n.choose 2 - #H.edgeFinset) := by
    have hpow : (2 : ℝ) ^ (n.choose 2 - #H.edgeFinset - 2 * S ^ 2) * (2 : ℝ) ^ (2 * S ^ 2) =
        (2 : ℝ) ^ (n.choose 2 - #H.edgeFinset) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hcard, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    push_cast
    rw [div_mul_eq_mul_div, eq_div_iff (by positivity), mul_assoc, hpow]
  have hstrict : 2 ^ (n.choose 2 - (∑ i : Fin r, ∑ j ∈ Finset.univ.filter (i < ·), s i * s j) -
      ∑ i : Fin r, s i * t) < #ℋ := by
    have hH_edges := card_edgeFinset_completeMultipartiteGraphFin_snoc_eq_sum s t
    have hexp_eq :
        n.choose 2 - (∑ i : Fin r, ∑ j ∈ Finset.univ.filter (i < ·), s i * s j) -
          ∑ i : Fin r, s i * t = n.choose 2 - #H.edgeFinset := by
      rw [hH_edges, Nat.sub_add_eq]
    rw [hexp_eq, hcard]
    have hbase : 2 ^ (2 * S) < t + 2 * S + 1 := by
      have ht' : 2 ^ (2 * S) - 2 * S - 1 < t := ht
      have h2 := two_mul_add_one_le_two_pow_two_mul hS_pos
      omega
    have hpow_lt : 2 ^ (2 * S ^ 2) < (t + 2 * S + 1) ^ S := by
      have h2S2 : 2 ^ (2 * S ^ 2) = (2 ^ (2 * S)) ^ S := by
        rw [← pow_mul]
        congr 1
        ring
      rw [h2S2]
      exact Nat.pow_lt_pow_left hbase (by omega)
    have hsplit_pow : 2 ^ (n.choose 2 - #H.edgeFinset) =
        2 ^ (2 * S ^ 2) * 2 ^ (n.choose 2 - #H.edgeFinset - 2 * S ^ 2) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hsplit_pow]
    exact Nat.mul_lt_mul_of_pos_right hpow_lt (Nat.pos_of_ne_zero (by positivity))
  exact ⟨ℋ, (isSubgraphIntersecting_baloghLinzHostFamily s t).hostSupergraphFamily,
    hcard, hcard_real, hstrict⟩

end BaloghLinzConstruction

/-! ### 3. Improvement Factor Comparison and Crossover Thresholds -/

section ImprovementComparison

/-- The polynomial improvement factor `(t + 2 S + 1) ^ S / 2 ^ (2 S ^ 2)` of the Balogh–Linz
construction over the trivial bound. -/
noncomputable def baloghLinzFactor (S t : ℕ) : ℝ :=
  ((t + 2 * S + 1 : ℝ) ^ S) / (2 : ℝ) ^ (2 * S ^ 2)

/-- Definitional unfolding of `baloghLinzFactor`. -/
theorem baloghLinzFactor_def (S t : ℕ) :
    baloghLinzFactor S t = ((t + 2 * S + 1 : ℝ) ^ S) / (2 : ℝ) ^ (2 * S ^ 2) := by
  rfl

/-- The linear improvement factor `((t + 2) * (2 ^ S - 1) + 1) / 2 ^ (2 S)` of the multipartite
disjoint-complement construction over the trivial bound. -/
noncomputable def multipartiteFactor (S t : ℕ) : ℝ :=
  (((t + 2 : ℝ) * ((2 : ℝ) ^ S - 1) + 1) / (2 : ℝ) ^ (2 * S))

/-- Definitional unfolding of `multipartiteFactor`. -/
theorem multipartiteFactor_def (S t : ℕ) :
    multipartiteFactor S t = (((t + 2 : ℝ) * ((2 : ℝ) ^ S - 1) + 1) / (2 : ℝ) ^ (2 * S)) := by
  rfl

/-- For `S ≥ 1`, `multipartiteFactor S t > 1` holds if and only if `t ≥ 2 ^ S`. -/
theorem one_lt_multipartiteFactor_iff {S t : ℕ} (hS : 1 ≤ S) :
    1 < multipartiteFactor S t ↔ 2 ^ S ≤ t := by
  rw [multipartiteFactor_def, one_lt_div (by positivity)]
  have h2S_gt : (1 : ℝ) < (2 : ℝ) ^ S := one_lt_pow₀ (by norm_num) (by omega)
  have h2S_sub_pos : (0 : ℝ) < (2 : ℝ) ^ S - 1 := by linarith
  have hfactor : ((t + 2 : ℝ) * ((2 : ℝ) ^ S - 1) + 1) - (2 : ℝ) ^ (2 * S) =
      ((t : ℝ) - ((2 : ℝ) ^ S - 1)) * ((2 : ℝ) ^ S - 1) := by
    have hpow : (2 : ℝ) ^ (2 * S) = ((2 : ℝ) ^ S) ^ 2 := by rw [pow_mul', sq]
    rw [hpow]
    ring
  have hnat_sub : (1 : ℕ) ≤ 2 ^ S := Nat.one_le_pow S 2 (by norm_num)
  constructor
  · intro h
    have hpos : (0 : ℝ) < ((t : ℝ) - ((2 : ℝ) ^ S - 1)) * ((2 : ℝ) ^ S - 1) := by linarith
    have hlt : (2 : ℝ) ^ S - 1 < (t : ℝ) := by nlinarith
    have hlt_nat : ((2 ^ S - 1 : ℕ) : ℝ) < (t : ℝ) := by
      rw [Nat.cast_sub hnat_sub]
      simpa using hlt
    have : 2 ^ S - 1 < t := Nat.cast_lt.mp hlt_nat
    omega
  · intro h
    have hlt_nat : 2 ^ S - 1 < t := by omega
    have hlt : (2 : ℝ) ^ S - 1 < (t : ℝ) := by
      have hcast : ((2 ^ S - 1 : ℕ) : ℝ) < (t : ℝ) := Nat.cast_lt.mpr hlt_nat
      rw [Nat.cast_sub hnat_sub] at hcast
      simpa using hcast
    nlinarith

/-- For `S ≥ 1`, `baloghLinzFactor S t > 1` holds if and only if `t ≥ 2 ^ (2 S) - 2 S`. -/
theorem one_lt_baloghLinzFactor_iff {S t : ℕ} (hS : 1 ≤ S) :
    1 < baloghLinzFactor S t ↔ 2 ^ (2 * S) - 2 * S ≤ t := by
  rw [baloghLinzFactor_def, one_lt_div (by positivity)]
  have hpow_eq : (2 : ℝ) ^ (2 * S ^ 2) = ((2 ^ (2 * S) : ℕ) : ℝ) ^ S := by
    push_cast
    rw [← pow_mul]
    congr 1
    ring
  have hcast_eq : (t + 2 * S + 1 : ℝ) = ((t + 2 * S + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hpow_eq, hcast_eq, pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by omega),
    Nat.cast_lt]
  have hbound := two_mul_add_one_le_two_pow_two_mul hS
  omega

/-- For `S ≥ 2`, the validity-gap interval `[2 ^ S, 2 ^ (2 S) - 2 S - 1]` is nonempty. -/
theorem validity_gap_nonempty {S : ℕ} (hS : 2 ≤ S) :
    2 ^ S ≤ 2 ^ (2 * S) - 2 * S - 1 := by
  suffices h : 2 ^ S + 2 * S + 1 ≤ 2 ^ (2 * S) by omega
  induction hS with
  | refl => norm_num
  | @step m _ ih =>
    have h1 : 2 ^ m.succ = 2 * 2 ^ m := by rw [pow_succ]; ring
    have h2 : 2 ^ (2 * m.succ) = 4 * 2 ^ (2 * m) := by
      rw [Nat.succ_eq_add_one, mul_add, mul_one, pow_add]
      ring
    omega

/-- Exact cardinalities of the validity-gap intervals `[2 ^ S, 2 ^ (2 S) - 2 S - 1]` for
`S = 2, 3, 4, 5`. -/
theorem validity_gap_card_table :
    (Finset.Icc (2 ^ 2) (2 ^ 4 - 4 - 1)).card = 8 ∧
    (Finset.Icc (2 ^ 3) (2 ^ 6 - 6 - 1)).card = 50 ∧
    (Finset.Icc (2 ^ 4) (2 ^ 8 - 8 - 1)).card = 232 ∧
    (Finset.Icc (2 ^ 5) (2 ^ 10 - 10 - 1)).card = 982 := by
  simp only [Nat.card_Icc]
  norm_num

private lemma multipartiteFactor_lt_baloghLinzFactor_iff_nat {S t : ℕ} (hS : 1 ≤ S) :
    multipartiteFactor S t < baloghLinzFactor S t ↔
      ((t + 2) * (2 ^ S - 1) + 1) * 2 ^ (2 * S ^ 2 - 2 * S) < (t + 2 * S + 1) ^ S := by
  rw [multipartiteFactor_def, baloghLinzFactor_def]
  have hle : 2 * S ≤ 2 * S ^ 2 := by
    have : S ≤ S ^ 2 := by nlinarith
    omega
  have hpow : (2 : ℝ) ^ (2 * S ^ 2) = (2 : ℝ) ^ (2 * S) * (2 : ℝ) ^ (2 * S ^ 2 - 2 * S) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  have hmul : ((t + 2 : ℝ) * ((2 : ℝ) ^ S - 1) + 1) / (2 : ℝ) ^ (2 * S) =
      (((t + 2 : ℝ) * ((2 : ℝ) ^ S - 1) + 1) * (2 : ℝ) ^ (2 * S ^ 2 - 2 * S)) /
        (2 : ℝ) ^ (2 * S ^ 2) := by
    rw [hpow, mul_div_mul_right _ _ (by positivity)]
  rw [hmul, div_lt_div_iff_of_pos_right (by positivity)]
  have h1 : 1 ≤ 2 ^ S := Nat.one_le_pow S 2 (by norm_num)
  have hL : ((t + 2 : ℝ) * ((2 : ℝ) ^ S - 1) + 1) * (2 : ℝ) ^ (2 * S ^ 2 - 2 * S) =
      ((((t + 2) * (2 ^ S - 1) + 1) * 2 ^ (2 * S ^ 2 - 2 * S) : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub h1]
    ring
  have hR : (t + 2 * S + 1 : ℝ) ^ S = (((t + 2 * S + 1) ^ S : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hL, hR, Nat.cast_lt]

/-- For every `S ≥ 2`, the polynomial Balogh–Linz factor eventually strictly exceeds the linear
multipartite factor for all sufficiently large `t`. -/
theorem exists_forall_multipartiteFactor_lt_baloghLinzFactor {S : ℕ} (hS : 2 ≤ S) :
    ∃ T : ℕ, ∀ t ≥ T, multipartiteFactor S t < baloghLinzFactor S t := by
  refine ⟨2 ^ (2 * S ^ 2), fun t ht ↦ ?_⟩
  rw [multipartiteFactor_lt_baloghLinzFactor_iff_nat (by omega)]
  have h2S_le : 2 * S ≤ 2 * S ^ 2 := by nlinarith
  have hlin : (t + 2) * (2 ^ S - 1) + 1 ≤ (t + 2 * S + 1) * 2 ^ S := by
    have h1 : 1 ≤ 2 ^ S := Nat.one_le_pow S 2 (by norm_num)
    have hsub : (t + 2) * (2 ^ S - 1) + 1 ≤ (t + 2) * 2 ^ S := by
      have : (t + 2) * (2 ^ S - 1) + (t + 2) = (t + 2) * 2 ^ S := by
        rw [← mul_add_one, Nat.sub_add_cancel h1]
      omega
    exact hsub.trans (Nat.mul_le_mul_right _ (by omega))
  have hexp : 2 ^ S * 2 ^ (2 * S ^ 2 - 2 * S) = 2 ^ (2 * S ^ 2 - S) := by
    rw [← pow_add]
    congr 1
    omega
  have hpow_le : 2 ^ (2 * S ^ 2 - S) ≤ 2 ^ (2 * S ^ 2) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
  have hgt : 2 ^ (2 * S ^ 2 - S) < (t + 2 * S + 1) ^ (S - 1) := by
    calc 2 ^ (2 * S ^ 2 - S)
        ≤ 2 ^ (2 * S ^ 2) := hpow_le
      _ < t + 2 * S + 1 := by omega
      _ ≤ (t + 2 * S + 1) ^ (S - 1) := Nat.le_self_pow (by omega) _
  calc ((t + 2) * (2 ^ S - 1) + 1) * 2 ^ (2 * S ^ 2 - 2 * S)
      ≤ ((t + 2 * S + 1) * 2 ^ S) * 2 ^ (2 * S ^ 2 - 2 * S) :=
        Nat.mul_le_mul_right _ hlin
    _ = (t + 2 * S + 1) * 2 ^ (2 * S ^ 2 - S) := by rw [mul_assoc, hexp]
    _ < (t + 2 * S + 1) * (t + 2 * S + 1) ^ (S - 1) :=
        Nat.mul_lt_mul_of_pos_left hgt (by omega)
    _ = (t + 2 * S + 1) ^ S := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]

private lemma pow_second_diff_nonneg (S : ℕ) (x : ℤ) (hx : 0 ≤ x) :
    (x + 1) ^ S - x ^ S ≤ (x + 2) ^ S - (x + 1) ^ S := by
  induction S with
  | zero => simp
  | succ n ih =>
    have h2 : 0 ≤ (x + 2) ^ n - (x + 1) ^ n :=
      sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) (by linarith) n)
    have hid : (x + 2) ^ (n + 1) - (x + 1) ^ (n + 1) - ((x + 1) ^ (n + 1) - x ^ (n + 1)) =
        x * (((x + 2) ^ n - (x + 1) ^ n) - ((x + 1) ^ n - x ^ n)) +
          2 * ((x + 2) ^ n - (x + 1) ^ n) := by
      ring
    nlinarith

private lemma discrete_convex_crossover {g : ℕ → ℤ}
    (hconv : ∀ t, g (t + 1) - g t ≤ g (t + 2) - g (t + 1))
    {c : ℕ} (hc1 : 1 ≤ c) (h0 : g 0 ≤ 0) (hprev : g (c - 1) ≤ 0) (hc : 0 < g c) (t : ℕ) :
    0 < g t ↔ c ≤ t := by
  have hmono : ∀ a b, a ≤ b → g (a + 1) - g a ≤ g (b + 1) - g b := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih => exact ih.trans (hconv m)
  have hinc : ∀ a b, a ≤ b → (∀ i, a ≤ i → i < b → 0 ≤ g (i + 1) - g i) → g a ≤ g b := by
    intro a b hab hstep
    induction hab with
    | refl => exact le_rfl
    | @step m hm ih =>
      have h1 := ih fun i hi1 hi2 ↦ hstep i hi1 (Nat.lt_succ_of_lt hi2)
      have h2 := hstep m hm (Nat.lt_succ_self m)
      linarith
  have hdec : ∀ a b, a ≤ b → (∀ i, a ≤ i → i < b → g (i + 1) - g i ≤ 0) → g b ≤ g a := by
    intro a b hab hstep
    induction hab with
    | refl => exact le_rfl
    | @step m hm ih =>
      have h1 := ih fun i hi1 hi2 ↦ hstep i hi1 (Nat.lt_succ_of_lt hi2)
      have h2 := hstep m hm (Nat.lt_succ_self m)
      linarith
  constructor
  · intro hgt
    by_contra hlt
    have ht_le : t ≤ c - 1 := by omega
    cases t with
    | zero => linarith
    | succ k =>
      rcases le_total (g (k + 1) - g k) 0 with hdk | hdk
      · have hle0 : g (k + 1) ≤ g 0 := hdec 0 (k + 1) (Nat.zero_le _) fun i _ hi ↦
          (hmono i k (by omega)).trans hdk
        linarith
      · have hlec : g (k + 1) ≤ g (c - 1) := hinc (k + 1) (c - 1) ht_le fun i hi _ ↦
          hdk.trans (hmono k i (by omega))
        linarith
  · intro hge
    have hdc : 0 ≤ g ((c - 1) + 1) - g (c - 1) := by
      rw [Nat.sub_add_cancel hc1]
      linarith
    have hle : g c ≤ g t := hinc c t hge fun i hi _ ↦
      hdc.trans (hmono (c - 1) i (by omega))
    linarith

private lemma crossover_of_eval {S c : ℕ} (hS : 1 ≤ S) (hc1 : 1 ≤ c)
    (h0 : ((2 * S + 1 : ℤ) ^ S) ≤ ((2 * (2 ^ S - 1) + 1) * 2 ^ (2 * S ^ 2 - 2 * S) : ℤ))
    (hprev : (((c - 1 : ℕ) + 2 * S + 1 : ℤ) ^ S) ≤
      ((((c - 1 : ℕ) + 2) * (2 ^ S - 1) + 1) * 2 ^ (2 * S ^ 2 - 2 * S) : ℤ))
    (hc : (((c + 2) * (2 ^ S - 1) + 1) * 2 ^ (2 * S ^ 2 - 2 * S) : ℤ) <
      ((c + 2 * S + 1 : ℤ) ^ S)) (t : ℕ) :
    multipartiteFactor S t < baloghLinzFactor S t ↔ c ≤ t := by
  let g : ℕ → ℤ := fun u ↦
    ((u + 2 * S + 1 : ℤ) ^ S) -
      ((((u + 2 : ℤ) * ((2 : ℤ) ^ S - 1) + 1) * (2 : ℤ) ^ (2 * S ^ 2 - 2 * S)))
  have hconv : ∀ u, g (u + 1) - g u ≤ g (u + 2) - g (u + 1) := by
    intro u
    have hpow := pow_second_diff_nonneg S (u + 2 * S + 1 : ℤ) (by positivity)
    have h1 : g (u + 1) - g u =
        ((u + 2 * S + 1 : ℤ) + 1) ^ S - (u + 2 * S + 1 : ℤ) ^ S -
          ((2 : ℤ) ^ S - 1) * (2 : ℤ) ^ (2 * S ^ 2 - 2 * S) := by
      dsimp only [g]; push_cast; ring
    have h2 : g (u + 2) - g (u + 1) =
        ((u + 2 * S + 1 : ℤ) + 2) ^ S - ((u + 2 * S + 1 : ℤ) + 1) ^ S -
          ((2 : ℤ) ^ S - 1) * (2 : ℤ) ^ (2 * S ^ 2 - 2 * S) := by
      dsimp only [g]; push_cast; ring
    linarith
  have h1 : 1 ≤ 2 ^ S := Nat.one_le_pow S 2 (by norm_num)
  have hg_iff : ∀ u, 0 < g u ↔
      ((u + 2) * (2 ^ S - 1) + 1) * 2 ^ (2 * S ^ 2 - 2 * S) < (u + 2 * S + 1) ^ S := by
    intro u
    have hcastL : (((((u + 2) * (2 ^ S - 1) + 1) * 2 ^ (2 * S ^ 2 - 2 * S) : ℕ)) : ℤ) =
        ((u + 2 : ℤ) * ((2 : ℤ) ^ S - 1) + 1) * (2 : ℤ) ^ (2 * S ^ 2 - 2 * S) := by
      push_cast [Nat.cast_sub h1]; ring
    have hcastR : ((((u + 2 * S + 1) ^ S : ℕ)) : ℤ) = (u + 2 * S + 1 : ℤ) ^ S := by
      push_cast; ring
    rw [← Int.ofNat_lt, hcastL, hcastR]
    dsimp only [g]
    omega
  rw [multipartiteFactor_lt_baloghLinzFactor_iff_nat hS, ← hg_iff t]
  refine discrete_convex_crossover hconv hc1 ?_ ?_ ?_ t
  · dsimp only [g]; push_cast at h0 ⊢; rw [zero_add]; linarith
  · dsimp only [g]; linarith
  · dsimp only [g]; linarith

/-- Exact crossover threshold for `S = 2`: `multipartiteFactor 2 t < baloghLinzFactor 2 t` holds
if and only if `41 ≤ t`. -/
theorem crossover_two (t : ℕ) :
    multipartiteFactor 2 t < baloghLinzFactor 2 t ↔ 41 ≤ t :=
  crossover_of_eval (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) t

/-- Exact crossover threshold for `S = 3`: `multipartiteFactor 3 t < baloghLinzFactor 3 t` holds
if and only if `160 ≤ t`. -/
theorem crossover_three (t : ℕ) :
    multipartiteFactor 3 t < baloghLinzFactor 3 t ↔ 160 ≤ t :=
  crossover_of_eval (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) t

/-- Exact crossover threshold for `S = 4`: `multipartiteFactor 4 t < baloghLinzFactor 4 t` holds
if and only if `621 ≤ t`. -/
theorem crossover_four (t : ℕ) :
    multipartiteFactor 4 t < baloghLinzFactor 4 t ↔ 621 ≤ t :=
  crossover_of_eval (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) t

/-- Exact crossover threshold for `S = 5`: `multipartiteFactor 5 t < baloghLinzFactor 5 t` holds
if and only if `2403 ≤ t`. -/
theorem crossover_five (t : ℕ) :
    multipartiteFactor 5 t < baloghLinzFactor 5 t ↔ 2403 ≤ t :=
  crossover_of_eval (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) t

/-- At `S = 5`, the Balogh–Linz factor is strictly smaller than the multipartite factor at
`t = 2402` and strictly larger at `t = 2403`. -/
theorem table_one_five_crossover_exact :
    baloghLinzFactor 5 2402 < multipartiteFactor 5 2402 ∧
    multipartiteFactor 5 2403 < baloghLinzFactor 5 2403 := by
  refine ⟨?_, (crossover_five 2403).mpr le_rfl⟩
  rw [baloghLinzFactor_def, multipartiteFactor_def]
  norm_num

/-- At `S = 5` and `t = 1014` (the smallest valid `t` for the Balogh–Linz bound),
`multipartiteFactor 5 1014 = 31497 / 1024`, `baloghLinzFactor 5 1014 = (1025 / 1024) ^ 5`,
and `baloghLinzFactor 5 1014 < multipartiteFactor 5 1014`. -/
theorem comparison_five_at_1014 :
    multipartiteFactor 5 1014 = 31497 / 1024 ∧
    baloghLinzFactor 5 1014 = (1025 / 1024 : ℝ) ^ 5 ∧
    baloghLinzFactor 5 1014 < multipartiteFactor 5 1014 := by
  rw [multipartiteFactor_def, baloghLinzFactor_def]
  norm_num

end ImprovementComparison

end Papers.arxiv_2510_18064
