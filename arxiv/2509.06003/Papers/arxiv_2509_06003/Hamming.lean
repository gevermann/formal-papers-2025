module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurice Genevieva Almeida, Siddharth
   Gupta, Ravindra Pawar, Tarkeshwar Singh, "Neighborhood Balanced k-Coloring of Graphs",
   arXiv:2509.06003 (v2), https://arxiv.org/abs/2509.06003v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_06003.Operations
public import Papers.arxiv_2509_06003.Classes
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Hamming Graphs, Hypercubes, Non-Heredity, and Unequal Color Classes

Formalizes Section 4.1 (`examples_nbc.tex:134-269`, table
`\label{tab: partition of vertex set of H(4,4)}` in `partition_for_hamming_graphs.tex`, and the
non-heredity remarks in `introduction.tex:45, 55`) of Almeida, Gupta, Pawar, and Singh,
*Neighborhood Balanced $k$-Coloring of Graphs* (`arXiv:2509.06003v2`):

- **Hamming graphs and hypercubes** (`\label{th: hamming graphs}`, `examples_nbc.tex:141-226`):
  `hammingBaseColor`, `isKNBC_hammingBaseColor`, `admitsKNBC_uniformHammingGraph_self`,
  `admitsKNBC_uniformHammingGraph_iff`, `admitsKNBC_uniformHammingGraph_modEq_iff`, and
  `admitsKNBC_hypercubeGraph_iff`.
- **Non-heredity** (`introduction.tex:45, 55`, `examples_nbc.tex:262`): `lexBotEmbedding`,
  `admitsKNBC_lexProd_bot`, `exists_induced_embedding_admitsKNBC`, and
  `not_hereditary_admitsKNBC`.
- **$(2k - 1)$-vertex addition and unequal color classes** (`sec:unequalcolorclass`,
  `examples_nbc.tex:237-269`): `VertexAddVert`, `vertexAddition`,
  `vertexAdditionColor`, counterexamples for the missing disjointness / full-color-coverage /
  no-isolated hypotheses, the repaired proposition `isKNBC_vertexAddition` with exact color-class
  counts, and the unequal-color-class corollaries `exists_unequal_colorClasses_of_admitsKNBC` and
  `exists_unequal_colorClasses`.

## Formalization notes

1. `examples_nbc.tex:237-258` omits that $\{u_1, \dots, u_k\}$ and
   $\{v_1, \dots, v_k\}$ must be disjoint (`∀ i, u i ≠ v i`) and each cover all $k$ colors
   (`∀ i, c (u i) = i ∧ c (v i) = i`): when $u = v$ on $C_4$ (`vertexAddition_nondisjoint`),
   vertex $0$ acquires odd degree $5$; when $u, v$ are distinct on $C_8$ of a single color
   (`vertexAddition_incomplete_colors`), the apex $w$ has $4$ neighbors of color $0$ and $0$ of
   color $1$.
2. `examples_nbc.tex:264-269` applies `vertexaddition` directly to an arbitrary $k$-NBC graph $G$,
   which fails when $G$ has fewer than two vertices in some color class (`⊥ : SimpleGraph (Fin 2)`
   at $k = 2$). Taking the disjoint union `G ⊕g uniformHammingGraph k k` first repairs the proof
   of `exists_unequal_colorClasses_of_admitsKNBC`.
-/

public section

namespace Papers.arxiv_2509_06003

open SimpleGraph

/-! ### Section 1: Hamming Graphs and Hypercubes -/

section HammingGraphs

section HammingColor

open scoped Fin.CommRing

/-- Base-case neighborhood-balanced $k$-coloring of $H(k, k)$ (`Fin k → Fin k`), summing all
coordinates except index `0` in `Fin k` (`examples_nbc.tex:151-184`). -/
def hammingBaseColor (k : ℕ) [NeZero k] (x : Fin k → Fin k) : Fin k :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 ≠ 0), x j

/-- Definitional unfolding of `hammingBaseColor`. -/
lemma hammingBaseColor_def (k : ℕ) [NeZero k] (x : Fin k → Fin k) :
    hammingBaseColor k x = ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 ≠ 0), x j := by
  rfl

private lemma hammingBaseColor_update_zero (k : ℕ) [NeZero k] (x : Fin k → Fin k) (a : Fin k) :
    hammingBaseColor k (Function.update x 0 a) = hammingBaseColor k x := by
  rw [hammingBaseColor_def, hammingBaseColor_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj0 : j ≠ 0 := fun h ↦ by
    subst h
    simp at hj
  simp [hj0]

private lemma hammingBaseColor_update_ne_zero (k : ℕ) [NeZero k] (x : Fin k → Fin k)
    {i : Fin k} (hi : i.1 ≠ 0) (a : Fin k) :
    hammingBaseColor k (Function.update x i a) = hammingBaseColor k x + (a - x i) := by
  let S : Finset (Fin k) := Finset.univ.filter (fun j : Fin k ↦ j.1 ≠ 0)
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  have hL : hammingBaseColor k (Function.update x i a) =
      Function.update x i a i + ∑ j ∈ S.erase i, Function.update x i a j := by
    rw [hammingBaseColor_def]
    exact (Finset.add_sum_erase S (Function.update x i a) hiS).symm
  have hsum_erase : ∑ j ∈ S.erase i, Function.update x i a j = ∑ j ∈ S.erase i, x j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact Function.update_of_ne (Finset.mem_erase.mp hj).1 a x
  have hR : hammingBaseColor k x = x i + ∑ j ∈ S.erase i, x j := by
    rw [hammingBaseColor_def]
    exact (Finset.add_sum_erase S x hiS).symm
  rw [hL, Function.update_self, hsum_erase, hR]
  ring

private lemma hammingBaseColor_update_eq_iff (k : ℕ) [NeZero k] (x : Fin k → Fin k)
    {i : Fin k} (hi : i.1 ≠ 0) (a r : Fin k) :
    hammingBaseColor k (Function.update x i a) = r ↔ a = r - hammingBaseColor k x + x i := by
  rw [hammingBaseColor_update_ne_zero k x hi a]
  constructor <;> intro h
  · rw [← h]; ring
  · rw [h]; ring

/-- `hammingBaseColor k` is a neighborhood-balanced $k$-coloring of `uniformHammingGraph k k`
for every `0 < k`. -/
theorem isKNBC_hammingBaseColor (k : ℕ) [NeZero k] :
    IsKNBC (SimpleGraph.uniformHammingGraph k k) (hammingBaseColor k) := by
  classical
  rw [isKNBC_iff]
  intro x r₁ r₂
  have hadj_upd : ∀ y : Fin k → Fin k,
      (SimpleGraph.uniformHammingGraph k k).Adj x y ↔
        ∃ (i : Fin k) (a : Fin k), a ≠ x i ∧ y = Function.update x i a := by
    intro y
    rw [SimpleGraph.uniformHammingGraph_eq_hammingGraph, SimpleGraph.hammingGraph_eq_piHammingGraph]
    exact SimpleGraph.piHammingGraph_adj_iff_exists_update
  have hpart : (SimpleGraph.uniformHammingGraph k k).neighborFinset x =
      Finset.univ.biUnion fun i : Fin k ↦
        (Finset.univ.erase (x i)).image (Function.update x i) := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, hadj_upd,
      Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_erase, and_true]
    exact ⟨fun ⟨i, a, ha, hy⟩ ↦ ⟨i, a, ha, hy.symm⟩,
      fun ⟨i, a, ha, hy⟩ ↦ ⟨i, a, ha, hy.symm⟩⟩
  have hdisj : (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
      (fun i ↦ (Finset.univ.erase (x i)).image (Function.update x i)) :=
    fun i₁ _ i₂ _ hne ↦ Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ by
      obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hy₁
      obtain ⟨a₂, -, h₂⟩ := Finset.mem_image.mp hy₂
      have hval := congrFun h₂ i₁
      simp only [Function.update_self, Function.update_of_ne hne] at hval
      exact (Finset.mem_erase.mp ha₁).1 hval.symm
  have hcount : ∀ r : Fin k,
      colorNeighborCount (SimpleGraph.uniformHammingGraph k k) (hammingBaseColor k) r x =
        k - 1 := by
    intro r
    rw [colorNeighborCount_eq_card_filter, hpart, Finset.filter_biUnion,
      Finset.card_biUnion (hdisj.mono fun i ↦ Finset.filter_subset _ _)]
    have hsplit : ∑ i : Fin k,
        (((Finset.univ.erase (x i)).image (Function.update x i)).filter
          fun y ↦ hammingBaseColor k y = r).card =
        (((Finset.univ.erase (x 0)).image (Function.update x 0)).filter
          fun y ↦ hammingBaseColor k y = r).card +
        ∑ i ∈ Finset.univ.erase (0 : Fin k),
          (((Finset.univ.erase (x i)).image (Function.update x i)).filter
            fun y ↦ hammingBaseColor k y = r).card := by
      rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin k)) _ (Finset.mem_univ 0)]
    rw [hsplit]
    have h0 : ∀ a ∈ Finset.univ.erase (x 0),
        hammingBaseColor k (Function.update x 0 a) = hammingBaseColor k x :=
      fun a _ ↦ hammingBaseColor_update_zero k x a
    have hcard_zero :
        (((Finset.univ.erase (x 0)).image (Function.update x 0)).filter
          fun y ↦ hammingBaseColor k y = r).card =
          if hammingBaseColor k x = r then k - 1 else 0 := by
      rw [Finset.filter_image, Finset.card_image_of_injective _ (Function.update_injective x 0)]
      by_cases hxr : hammingBaseColor k x = r
      · simp only [hxr, ↓reduceIte]
        have hflt : (Finset.univ.erase (x 0)).filter
            (fun a ↦ hammingBaseColor k (Function.update x 0 a) = r) =
            Finset.univ.erase (x 0) :=
          Finset.filter_eq_self.mpr fun a ha ↦ (h0 a ha).trans hxr
        rw [hflt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      · simp only [hxr, ↓reduceIte]
        rw [Finset.filter_eq_empty_iff.mpr]
        · simp
        · intro a ha heq
          exact hxr ((h0 a ha).symm.trans heq)
    have hcard_nz : ∀ i ∈ Finset.univ.erase (0 : Fin k),
        (((Finset.univ.erase (x i)).image (Function.update x i)).filter
          fun y ↦ hammingBaseColor k y = r).card =
          if hammingBaseColor k x = r then 0 else 1 := by
      intro i hi
      have hi0 : i.1 ≠ 0 := by
        intro h
        exact (Finset.mem_erase.mp hi).1 (Fin.ext h)
      rw [Finset.filter_image, Finset.card_image_of_injective _ (Function.update_injective x i)]
      let a₀ : Fin k := r - hammingBaseColor k x + x i
      by_cases hxr : hammingBaseColor k x = r
      · simp only [hxr, ↓reduceIte]
        rw [Finset.filter_eq_empty_iff.mpr]
        · simp
        · intro a ha heq
          rw [hammingBaseColor_update_eq_iff k x hi0 a r, hxr, sub_self, zero_add] at heq
          exact (Finset.mem_erase.mp ha).1 heq
      · simp only [hxr, ↓reduceIte]
        have ha₀_ne : a₀ ≠ x i := by
          intro heq
          have : r - hammingBaseColor k x = 0 := by
            dsimp only [a₀] at heq
            calc
              r - hammingBaseColor k x = (r - hammingBaseColor k x + x i) - x i := by ring
              _ = x i - x i := by rw [heq]
              _ = 0 := sub_self _
          exact hxr (sub_eq_zero.mp this).symm
        have hflt : (Finset.univ.erase (x i)).filter
            (fun a ↦ hammingBaseColor k (Function.update x i a) = r) = {a₀} := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
            Finset.mem_singleton, hammingBaseColor_update_eq_iff k x hi0]
          exact ⟨fun ⟨_, ha⟩ ↦ ha, fun h ↦ ⟨h ▸ ha₀_ne, h⟩⟩
        rw [hflt, Finset.card_singleton]
    rw [hcard_zero, Finset.sum_congr rfl hcard_nz, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    by_cases hxr : hammingBaseColor k x = r <;> simp [hxr]
  rw [hcount r₁, hcount r₂]

end HammingColor

/-- Base case (`examples_nbc.tex:149-184`): $H(k, k)$ admits a $k$-NBC for every `0 < k`. -/
theorem admitsKNBC_uniformHammingGraph_self (k : ℕ) (hk : 0 < k) :
    AdmitsKNBC (SimpleGraph.uniformHammingGraph k k) k := by
  let : NeZero k := ⟨hk.ne'⟩
  rw [admitsKNBC_iff]
  exact ⟨hammingBaseColor k, isKNBC_hammingBaseColor k⟩

private lemma admitsKNBC_uniformHammingGraph_mul (n k : ℕ) (hk : 0 < k) :
    AdmitsKNBC (SimpleGraph.uniformHammingGraph (n * k) k) k := by
  induction n with
  | zero =>
    rw [Nat.zero_mul, admitsKNBC_iff]
    refine ⟨fun _ ↦ ⟨0, hk⟩, (isKNBC_iff _).mpr fun v i j ↦ ?_⟩
    have h0 : (SimpleGraph.uniformHammingGraph 0 k).neighborFinset v = ∅ := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.uniformHammingGraph_adj,
        Finset.notMem_empty, iff_false, not_exists]
      intro a
      exact Fin.elim0 a
    rw [colorNeighborCount_eq_card_filter, colorNeighborCount_eq_card_filter, h0]
    simp
  | succ n ih =>
    rw [Nat.add_one_mul]
    exact (admitsKNBC_iso_iff (SimpleGraph.uniformHammingGraphAddIsoBoxProd (n * k) k k) k).mpr
      (admitsKNBC_boxProd ih (admitsKNBC_uniformHammingGraph_self k hk))

private lemma coprime_self_sub_one (k : ℕ) (hk : 0 < k) : Nat.Coprime k (k - 1) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hd1 := Nat.gcd_dvd_left k (k - 1)
  have hd2 := Nat.gcd_dvd_right k (k - 1)
  have hdvd : Nat.gcd k (k - 1) ∣ 1 := by
    have hsub := Nat.dvd_sub hd1 hd2
    rwa [Nat.sub_sub_self hk] at hsub
  exact Nat.eq_one_of_dvd_one hdvd

/-- Theorem (`\label{th: hamming graphs}`, `examples_nbc.tex:141-210`): for every `0 < k`,
`uniformHammingGraph d k` admits a neighborhood-balanced $k$-coloring iff `k ∣ d`. -/
theorem admitsKNBC_uniformHammingGraph_iff (d : ℕ) {k : ℕ} (hk : 0 < k) :
    AdmitsKNBC (SimpleGraph.uniformHammingGraph d k) k ↔ k ∣ d := by
  constructor
  · intro hG
    have hdvd := admitsKNBC_dvd_degree hG (fun _ ↦ ⟨0, hk⟩)
    rw [SimpleGraph.degree_uniformHammingGraph] at hdvd
    exact (coprime_self_sub_one k hk).dvd_of_dvd_mul_left hdvd
  · rintro ⟨n, rfl⟩
    rw [mul_comm]
    exact admitsKNBC_uniformHammingGraph_mul n k hk

/-- Modular congruence form of `admitsKNBC_uniformHammingGraph_iff`
(`examples_nbc.tex:141-143`). -/
theorem admitsKNBC_uniformHammingGraph_modEq_iff (d : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    AdmitsKNBC (SimpleGraph.uniformHammingGraph d k) k ↔ d ≡ 0 [MOD k] := by
  rw [admitsKNBC_uniformHammingGraph_iff d (by omega), Nat.modEq_zero_iff_dvd]

/-- Hypercube corollary (`examples_nbc.tex:224-226`): the $d$-dimensional hypercube graph
`SimpleGraph.hypercubeGraph d` admits a $2$-NBC iff `d` is even. -/
theorem admitsKNBC_hypercubeGraph_iff (d : ℕ) :
    AdmitsKNBC (SimpleGraph.hypercubeGraph d) 2 ↔ Even d := by
  rw [← admitsKNBC_iso_iff (SimpleGraph.uniformHammingGraphTwoIsoHypercubeGraph d) 2,
    admitsKNBC_uniformHammingGraph_iff d (by omega), even_iff_two_dvd]

end HammingGraphs

/-! ### Section 2: Non-Heredity of Neighborhood-Balanced $k$-Colorings -/

section NonHeredity

/-- Induced embedding of `G` into `G.lexProd (⊥ : SimpleGraph (Fin k))`
(`introduction.tex:45, 55`) mapping `v` to `(v, 0)` when `0 < k`. -/
def lexBotEmbedding {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 0 < k) :
    G ↪g G.lexProd (⊥ : SimpleGraph (Fin k)) where
  toFun v := (v, ⟨0, hk⟩)
  inj' _ _ h := (Prod.ext_iff.mp h).1
  map_rel_iff' := by
    intro u v
    change (G.lexProd (⊥ : SimpleGraph (Fin k))).Adj (u, ⟨0, hk⟩) (v, ⟨0, hk⟩) ↔ G.Adj u v
    simp [SimpleGraph.lexProd_adj]

/-- Coloring `(u, j) ↦ j` is a $k$-NBC of `G.lexProd (⊥ : SimpleGraph (Fin k))`
(`introduction.tex:45, 55`). -/
theorem admitsKNBC_lexProd_bot {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    AdmitsKNBC (G.lexProd (⊥ : SimpleGraph (Fin k))) k := by
  refine admitsKNBC_lexProd_of_equicard ⟨id, ?_, fun i j ↦ ?_⟩
  · rw [isKNBC_iff]
    intro v i j
    simp [colorNeighborCount_eq_card_filter]
  · have h1 : ∀ r : Fin k, (Finset.univ.filter fun x : Fin k ↦ x = r).card = 1 := fun r ↦ by
      rw [Finset.filter_eq' Finset.univ r]
      simp
    simp only [colorVertexCount_def, colorClassFinset_def, id_eq]
    rw [h1 i, h1 j]

/-- Theorem (`introduction.tex:55`): every finite simple graph embeds as an induced subgraph of a
$k$-NBC graph. -/
theorem exists_induced_embedding_admitsKNBC {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (hk : 0 < k) :
    ∃ (H : SimpleGraph (V × Fin k)), AdmitsKNBC H k ∧ Nonempty (G ↪g H) :=
  ⟨G.lexProd (⊥ : SimpleGraph (Fin k)), admitsKNBC_lexProd_bot G k, ⟨lexBotEmbedding G hk⟩⟩

/-- Corollary (`introduction.tex:45`): for every `k ≥ 2`, the class of $k$-NBC graphs is not
hereditary (closed under induced subgraphs). -/
theorem not_hereditary_admitsKNBC {k : ℕ} (hk : 2 ≤ k) :
    ∃ (V W : Type) (_ : Fintype V) (_ : Fintype W) (G : SimpleGraph V) (H : SimpleGraph W),
      Nonempty (G ↪g H) ∧ AdmitsKNBC H k ∧ ¬ AdmitsKNBC G k := by
  let G : SimpleGraph (Fin 2) := ⊤
  obtain ⟨H, hH, hEmb⟩ := exists_induced_embedding_admitsKNBC G (by omega : 0 < k)
  exact ⟨Fin 2, Fin 2 × Fin k, inferInstance, inferInstance, G, H, hEmb, hH,
    not_admitsKNBC_completeGraph (by simp : 1 < Fintype.card (Fin 2)) hk⟩

end NonHeredity

/-! ### Section 3: `(2k - 1)`-Vertex Addition and Unequal Color Classes -/

section VertexAddition

universe u

/-- Vertex type for the `(2k - 1)`-vertex addition operation (`examples_nbc.tex:237-240`):
original vertices `V`, apex `w` (`Unit`), and `k - 1` pairs `(a_i, b_i)` (`Fin (k - 1) × Fin 2`). -/
abbrev VertexAddVert (V : Type*) (k : ℕ) := V ⊕ Unit ⊕ (Fin (k - 1) × Fin 2)

/-- The `(2k - 1)`-vertex addition graph (`examples_nbc.tex:237-240`) on `G : SimpleGraph V`
attached at `u, v : Fin k → V`. -/
def vertexAddition {V : Type*} (G : SimpleGraph V) {k : ℕ} (u v : Fin k → V) :
    SimpleGraph (VertexAddVert V k) where
  Adj x y := match x, y with
    | .inl a, .inl b => G.Adj a b
    | .inl a, .inr (.inl ()) => (∃ i : Fin k, u i = a) ∨ (∃ i : Fin k, v i = a)
    | .inr (.inl ()), .inl a => (∃ i : Fin k, u i = a) ∨ (∃ i : Fin k, v i = a)
    | .inl a, .inr (.inr (_, j)) => if j = 0 then (∃ i : Fin k, u i = a) else (∃ i : Fin k, v i = a)
    | .inr (.inr (_, j)), .inl a => if j = 0 then (∃ i : Fin k, u i = a) else (∃ i : Fin k, v i = a)
    | _, _ => False
  symm := ⟨fun x y h ↦ by
    rcases x with a | ⟨⟨⟩ | ⟨i₁, j₁⟩⟩ <;> rcases y with b | ⟨⟨⟩ | ⟨i₂, j₂⟩⟩ <;>
      first | exact h | exact G.adj_symm h⟩
  loopless := ⟨fun x h ↦ by
    rcases x with a | ⟨⟨⟩ | ⟨i, j⟩⟩ <;> first | exact h | exact G.loopless.irrefl a h⟩

/-- Definitional unfolding of `vertexAddition`. -/
lemma vertexAddition_def {V : Type*} (G : SimpleGraph V) {k : ℕ} (u v : Fin k → V) :
    vertexAddition G u v =
      { Adj := fun x y ↦ match x, y with
          | .inl a, .inl b => G.Adj a b
          | .inl a, .inr (.inl ()) => (∃ i : Fin k, u i = a) ∨ (∃ i : Fin k, v i = a)
          | .inr (.inl ()), .inl a => (∃ i : Fin k, u i = a) ∨ (∃ i : Fin k, v i = a)
          | .inl a, .inr (.inr (_, j)) =>
              if j = 0 then (∃ i : Fin k, u i = a) else (∃ i : Fin k, v i = a)
          | .inr (.inr (_, j)), .inl a =>
              if j = 0 then (∃ i : Fin k, u i = a) else (∃ i : Fin k, v i = a)
          | _, _ => False
        symm := ⟨fun x y h ↦ by
          rcases x with a | ⟨⟨⟩ | ⟨i₁, j₁⟩⟩ <;> rcases y with b | ⟨⟨⟩ | ⟨i₂, j₂⟩⟩ <;>
            first | exact h | exact G.adj_symm h⟩
        loopless := ⟨fun x h ↦ by
          rcases x with a | ⟨⟨⟩ | ⟨i, j⟩⟩ <;> first | exact h | exact G.loopless.irrefl a h⟩ } := by
  rfl

@[simp, grind =]
lemma vertexAddition_adj_inl_inl {V : Type*} (G : SimpleGraph V) {k : ℕ} (u v : Fin k → V)
    (a b : V) :
    (vertexAddition G u v).Adj (.inl a) (.inl b) ↔ G.Adj a b := Iff.rfl

@[simp, grind =]
lemma vertexAddition_adj_inl_w {V : Type*} (G : SimpleGraph V) {k : ℕ} (u v : Fin k → V) (a : V) :
    (vertexAddition G u v).Adj (.inl a) (.inr (.inl ())) ↔
      (∃ i : Fin k, u i = a) ∨ (∃ i : Fin k, v i = a) := Iff.rfl

@[simp, grind =]
lemma vertexAddition_adj_w_inl {V : Type*} (G : SimpleGraph V) {k : ℕ} (u v : Fin k → V) (a : V) :
    (vertexAddition G u v).Adj (.inr (.inl ())) (.inl a) ↔
      (∃ i : Fin k, u i = a) ∨ (∃ i : Fin k, v i = a) := Iff.rfl

@[simp, grind =]
lemma vertexAddition_adj_inl_pair {V : Type*} (G : SimpleGraph V) {k : ℕ} (u v : Fin k → V)
    (a : V) (i : Fin (k - 1)) (j : Fin 2) :
    (vertexAddition G u v).Adj (.inl a) (.inr (.inr (i, j))) ↔
      if j = 0 then (∃ idx : Fin k, u idx = a) else (∃ idx : Fin k, v idx = a) := Iff.rfl

@[simp, grind =]
lemma vertexAddition_adj_pair_inl {V : Type*} (G : SimpleGraph V) {k : ℕ} (u v : Fin k → V)
    (i : Fin (k - 1)) (j : Fin 2) (a : V) :
    (vertexAddition G u v).Adj (.inr (.inr (i, j))) (.inl a) ↔
      if j = 0 then (∃ idx : Fin k, u idx = a) else (∃ idx : Fin k, v idx = a) := Iff.rfl

@[simp, grind =]
lemma vertexAddition_adj_inr_inr {V : Type*} (G : SimpleGraph V) {k : ℕ} (u v : Fin k → V)
    (p q : Unit ⊕ (Fin (k - 1) × Fin 2)) :
    (vertexAddition G u v).Adj (.inr p) (.inr q) ↔ False := by
  rcases p with ⟨⟩ | ⟨i₁, j₁⟩ <;> rcases q with ⟨⟩ | ⟨i₂, j₂⟩ <;> exact Iff.rfl

/-- Canonical induced embedding of `G` into `vertexAddition G u v`. -/
def vertexAdditionInlEmbedding {V : Type*} (G : SimpleGraph V) {k : ℕ} (u v : Fin k → V) :
    G ↪g vertexAddition G u v where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := by intro a b; exact Iff.rfl

/-- Extended coloring for the `(2k - 1)`-vertex addition (`examples_nbc.tex:237-240`): preserves
`c` on `V`, assigns color `k - 1` to `w`, and assigns color `i` to both `a_i` and `b_i`. -/
def vertexAdditionColor {V : Type*} {k : ℕ} (hk : 1 ≤ k) (c : V → Fin k) :
    VertexAddVert V k → Fin k
  | .inl a => c a
  | .inr (.inl ()) => ⟨k - 1, by omega⟩
  | .inr (.inr (i, _)) => ⟨i.1, by omega⟩

/-- Definitional unfolding of `vertexAdditionColor`. -/
lemma vertexAdditionColor_def {V : Type*} {k : ℕ} (hk : 1 ≤ k) (c : V → Fin k) :
    vertexAdditionColor hk c = fun
      | .inl a => c a
      | .inr (.inl ()) => ⟨k - 1, by omega⟩
      | .inr (.inr (i, _)) => ⟨i.1, by omega⟩ := by
  rfl

@[simp, grind =]
lemma vertexAdditionColor_inl {V : Type*} {k : ℕ} (hk : 1 ≤ k) (c : V → Fin k) (a : V) :
    vertexAdditionColor hk c (.inl a) = c a := by rfl

@[simp, grind =]
lemma vertexAdditionColor_w {V : Type*} {k : ℕ} (hk : 1 ≤ k) (c : V → Fin k) :
    vertexAdditionColor hk c (.inr (.inl ())) = ⟨k - 1, by omega⟩ := by rfl

@[simp, grind =]
lemma vertexAdditionColor_pair {V : Type*} {k : ℕ} (hk : 1 ≤ k) (c : V → Fin k)
    (i : Fin (k - 1)) (j : Fin 2) :
    vertexAdditionColor hk c (.inr (.inr (i, j))) = ⟨i.1, by omega⟩ := by rfl

/-- Formalization note 1a on `examples_nbc.tex:237-258`: without `u i ≠ v i` (disjointness of `u`
and `v`), $(2k-1)$-vertex addition on $C_4$ with $c = [0, 0, 1, 1]$ and $u = v = [0, 2]$ gives
vertex $0$ odd degree $5$, so the resulting graph admits no $2$-NBC. -/
theorem vertexAddition_nondisjoint_counterexample :
    let G := SimpleGraph.cycleGraph 4
    let c : Fin 4 → Fin 2 := ![0, 0, 1, 1]
    let u : Fin 2 → Fin 4 := ![0, 2]
    let v : Fin 2 → Fin 4 := ![0, 2]
    IsKNBC G c ∧ (∀ i : Fin 2, c (u i) = i ∧ c (v i) = i) ∧
      ¬ IsKNBC (vertexAddition G u v) (vertexAdditionColor (by omega) c) ∧
      ¬ AdmitsKNBC (vertexAddition G u v) 2 := by
  classical
  dsimp only
  let G := SimpleGraph.cycleGraph 4
  let c : Fin 4 → Fin 2 := ![0, 0, 1, 1]
  let u : Fin 2 → Fin 4 := ![0, 2]
  let v : Fin 2 → Fin 4 := ![0, 2]
  have hc : IsKNBC G c := by
    rw [isKNBC_iff]
    intro x i j
    rw [colorNeighborCount_eq_card_filter, colorNeighborCount_eq_card_filter]
    fin_cases x <;> fin_cases i <;> fin_cases j <;> decide
  have hcov : ∀ i : Fin 2, c (u i) = i ∧ c (v i) = i := fun i ↦ by fin_cases i <;> decide
  have hnot_adm : ¬ AdmitsKNBC (vertexAddition G u v) 2 := by
    intro hadm
    have hdvd := admitsKNBC_dvd_degree hadm (.inl 0)
    have hdeg : (vertexAddition G u v).degree (.inl 0) = 5 := by
      rw [← (vertexAddition G u v).card_neighborFinset_eq_degree]
      have hnb : (vertexAddition G u v).neighborFinset (.inl 0) =
          {.inl 1, .inl 3, .inr (.inl ()), .inr (.inr (0, 0)), .inr (.inr (0, 1))} := by
        ext y
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        rcases y with a | (u₀ | ⟨i, j⟩)
        · rw [vertexAddition_adj_inl_inl]
          fin_cases a <;> (dsimp only [G]; decide)
        · cases u₀
          rw [vertexAddition_adj_inl_w]
          simp [u, v, Fin.exists_fin_two]
        · rw [vertexAddition_adj_inl_pair]
          fin_cases i
          fin_cases j <;> simp [u, v, Fin.exists_fin_two]
      rw [hnb]
      decide
    rw [hdeg] at hdvd
    exact absurd hdvd (by decide)
  exact ⟨hc, hcov, fun h ↦ hnot_adm ((admitsKNBC_iff _ _).mpr ⟨_, h⟩), hnot_adm⟩

/-- Formalization note 1b on `examples_nbc.tex:237-258`: even when all $2k$ attachment vertices in
$C_8$ are pairwise distinct (`u = ![0, 1]`, `v = ![4, 5]`), failing to cover all $k$ colors
gives the apex $w$ all $4$ neighbors of color $0$ and $0$ of color $1$. -/
theorem vertexAddition_incomplete_colors_counterexample :
    let G := SimpleGraph.cycleGraph 8
    let c : Fin 8 → Fin 2 := ![0, 0, 1, 1, 0, 0, 1, 1]
    let u : Fin 2 → Fin 8 := ![0, 1]
    let v : Fin 2 → Fin 8 := ![4, 5]
    IsKNBC G c ∧ (∀ i : Fin 2, c (u i) = c (v i)) ∧
      u 0 ≠ u 1 ∧ v 0 ≠ v 1 ∧ (∀ i j : Fin 2, u i ≠ v j) ∧
      ¬ IsKNBC (vertexAddition G u v) (vertexAdditionColor (by omega) c) := by
  classical
  dsimp only
  let G := SimpleGraph.cycleGraph 8
  let c : Fin 8 → Fin 2 := ![0, 0, 1, 1, 0, 0, 1, 1]
  let u : Fin 2 → Fin 8 := ![0, 1]
  let v : Fin 2 → Fin 8 := ![4, 5]
  have hc : IsKNBC G c := by
    rw [isKNBC_iff]
    intro x i j
    rw [colorNeighborCount_eq_card_filter, colorNeighborCount_eq_card_filter]
    fin_cases x <;> fin_cases i <;> fin_cases j <;> decide
  refine ⟨hc, fun i ↦ by fin_cases i <;> decide, by decide, by decide,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> decide, fun h ↦ ?_⟩
  have hbal := (isKNBC_iff _).mp h (.inr (.inl ())) 0 1
  have hnb : (vertexAddition G u v).neighborFinset (.inr (.inl ())) =
      {.inl 0, .inl 1, .inl 4, .inl 5} := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    rcases y with a | (u₀ | ⟨i, j⟩)
    · rw [vertexAddition_adj_w_inl]
      fin_cases a <;> simp [u, v, Fin.exists_fin_two]
    · cases u₀
      rw [vertexAddition_adj_inr_inr]
      simp
    · rw [vertexAddition_adj_inr_inr]
      simp
  rw [colorNeighborCount_eq_card_filter, colorNeighborCount_eq_card_filter, hnb] at hbal
  have h0 : (({.inl 0, .inl 1, .inl 4, .inl 5} : Finset (VertexAddVert (Fin 8) 2)).filter
      fun y ↦ vertexAdditionColor (by omega) c y = 0).card = 4 := by decide
  have h1 : (({.inl 0, .inl 1, .inl 4, .inl 5} : Finset (VertexAddVert (Fin 8) 2)).filter
      fun y ↦ vertexAdditionColor (by omega) c y = 1).card = 0 := by decide
  rw [h0, h1] at hbal
  omega

/-- Formalization note 2 on `examples_nbc.tex:264-269`: the proof of the unequal-color-classes
corollary applies `(2k-1)`-vertex addition directly to an arbitrary $k$-NBC graph $G$, which is
impossible when $G = E_2$ (`⊥ : SimpleGraph (Fin 2)` at $k = 2$), since no color class of $E_2$ has
two distinct vertices. -/
theorem vertexAddition_corollary_proof_counterexample :
    let G : SimpleGraph (Fin 2) := ⊥
    let c : Fin 2 → Fin 2 := ![0, 1]
    IsKNBC G c ∧ ¬ ∃ u v : Fin 2 → Fin 2, (∀ i, c (u i) = i ∧ c (v i) = i) ∧ ∀ i, u i ≠ v i := by
  dsimp only
  refine ⟨(isKNBC_iff _).mpr fun v i j ↦ by simp [colorNeighborCount_eq_card_filter], ?_⟩
  rintro ⟨u, v, hcov, hdisj⟩
  have hu0 : u 0 = 0 := by
    have h := (hcov 0).1
    by_contra hu
    have hne0 : (u 0).1 ≠ 0 := fun e ↦ hu (Fin.ext e)
    have hu1 : u 0 = 1 := Fin.ext (by have := (u 0).2; omega)
    rw [hu1] at h
    exact absurd h (by decide)
  have hv0 : v 0 = 0 := by
    have h := (hcov 0).2
    by_contra hv
    have hne0 : (v 0).1 ≠ 0 := fun e ↦ hv (Fin.ext e)
    have hv1 : v 0 = 1 := Fin.ext (by have := (v 0).2; omega)
    rw [hv1] at h
    exact absurd h (by decide)
  exact hdisj 0 (hu0.trans hv0.symm)

private lemma vertexAddition_range_disjoint {V : Type*} {k : ℕ} {c : V → Fin k}
    {u v : Fin k → V} (hcu : ∀ i, c (u i) = i) (hcv : ∀ i, c (v i) = i)
    (hdisj : ∀ i, u i ≠ v i) (i j : Fin k) : u i ≠ v j := by
  intro heq
  have hij : i = j := (hcu i).symm.trans ((congrArg c heq).trans (hcv j))
  subst hij
  exact hdisj i heq

/-- Repaired Proposition (`\label{vertexaddition}`, `examples_nbc.tex:256-258`): if `c` is a
$k$-NBC of `G` (`2 ≤ k`) and `u, v : Fin k → V` satisfy `c (u i) = i`, `c (v i) = i`, and
`u i ≠ v i` for all `i : Fin k`, then `vertexAdditionColor (by omega) c` is a $k$-NBC of
`vertexAddition G u v`. -/
theorem isKNBC_vertexAddition {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k)
    {c : V → Fin k} (hc : IsKNBC G c) (u v : Fin k → V)
    (hcu : ∀ i, c (u i) = i) (hcv : ∀ i, c (v i) = i) (hdisj : ∀ i, u i ≠ v i) :
    IsKNBC (vertexAddition G u v) (vertexAdditionColor (by omega) c) := by
  classical
  let c' := vertexAdditionColor (by omega : 1 ≤ k) c
  rw [isKNBC_iff] at hc ⊢
  intro x r₁ r₂
  have huv_disj : ∀ i j : Fin k, (.inl (u i) : VertexAddVert V k) ≠ .inl (v j) :=
    fun i j heq ↦ vertexAddition_range_disjoint hcu hcv hdisj i j (Sum.inl.inj heq)
  have hcount : ∀ y : VertexAddVert V k, ∀ r : Fin k,
      colorNeighborCount (vertexAddition G u v) c' r y =
        match y with
        | .inl a =>
            colorNeighborCount G c r a +
              (if ∃ i : Fin k, u i = a then 1 else 0) +
              (if ∃ i : Fin k, v i = a then 1 else 0)
        | .inr (.inl ()) => 2
        | .inr (.inr _) => 1 := by
    intro y r
    rw [colorNeighborCount_eq_card_filter]
    rcases y with a | (u₀ | ⟨idx, s⟩)
    · let fl : V ↪ VertexAddVert V k := ⟨Sum.inl, Sum.inl_injective⟩
      let L : Finset (VertexAddVert V k) := ((G.neighborFinset a).filter fun b ↦ c b = r).map fl
      let RU : Finset (VertexAddVert V k) :=
        if (∃ i : Fin k, u i = a) then
          if hrk : r.1 = k - 1 then {.inr (.inl ())} else {.inr (.inr (⟨r.1, by omega⟩, 0))}
        else ∅
      let RV : Finset (VertexAddVert V k) :=
        if (∃ i : Fin k, v i = a) then
          if hrk : r.1 = k - 1 then {.inr (.inl ())} else {.inr (.inr (⟨r.1, by omega⟩, 1))}
        else ∅
      have ha_not_both : ¬ ((∃ i : Fin k, u i = a) ∧ (∃ i : Fin k, v i = a)) := by
        rintro ⟨⟨i, rfl⟩, ⟨j, heq⟩⟩
        exact vertexAddition_range_disjoint hcu hcv hdisj i j heq.symm
      have hdisj_LR : Disjoint L (RU ∪ RV) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        rcases Finset.mem_map.mp hz1 with ⟨b, _, rfl⟩
        rcases Finset.mem_union.mp hz2 with hru | hrv
        · dsimp only [RU] at hru
          split_ifs at hru <;> simp at hru
        · dsimp only [RV] at hrv
          split_ifs at hrv <;> simp at hrv
      have hdisj_UV : Disjoint RU RV := by
        rw [Finset.disjoint_left]
        intro z hzu hzv
        dsimp only [RU] at hzu
        dsimp only [RV] at hzv
        by_cases hu : ∃ i, u i = a
        · have hv : ¬ ∃ i, v i = a := fun hv ↦ ha_not_both ⟨hu, hv⟩
          simp [hv] at hzv
        · simp [hu] at hzu
      have hdisj_LRU : Disjoint L (RU.disjUnion RV hdisj_UV) := by
        simpa [Finset.disjUnion_eq_union] using hdisj_LR
      have hflt : ((vertexAddition G u v).neighborFinset (.inl a)).filter (fun z ↦ c' z = r) =
          L.disjUnion (RU.disjUnion RV hdisj_UV) hdisj_LRU := by
        ext z
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_disjUnion,
          Finset.mem_map, L, fl, Function.Embedding.coeFn_mk]
        rcases z with b | (u₁ | ⟨i, j⟩)
        · constructor
          · rintro ⟨hadj, hcb⟩
            rw [vertexAddition_adj_inl_inl] at hadj
            simp only [c', vertexAdditionColor_inl] at hcb
            exact Or.inl ⟨b, ⟨hadj, hcb⟩, rfl⟩
          · rintro (⟨b', hb', hEq⟩ | hrv)
            · rcases Sum.inl.inj hEq with rfl
              rw [vertexAddition_adj_inl_inl]
              simp only [c', vertexAdditionColor_inl]
              exact hb'
            · exfalso
              rcases hrv with hru | hrv
              · dsimp only [RU] at hru; split_ifs at hru <;> simp at hru
              · dsimp only [RV] at hrv; split_ifs at hrv <;> simp at hrv
        · cases u₁
          constructor
          · rintro ⟨hadj, hcw⟩
            rw [vertexAddition_adj_inl_w] at hadj
            have hcw' : (⟨k - 1, by omega⟩ : Fin k) = r := hcw
            have hrk : r.1 = k - 1 := congrArg Fin.val hcw'.symm
            right
            rcases hadj with hu | hv
            · left; simp [RU, hu, hrk]
            · right; simp [RV, hv, hrk]
          · rintro (⟨_, _, hEq⟩ | (hru | hrv))
            · cases hEq
            · dsimp only [RU] at hru
              split_ifs at hru with hu hrk
              · rw [Finset.mem_singleton] at hru
                refine ⟨(vertexAddition_adj_inl_w G u v a).mpr (Or.inl hu), ?_⟩
                ext; simp [c', hrk]
              · simp at hru
              · simp at hru
            · dsimp only [RV] at hrv
              split_ifs at hrv with hv hrk
              · rw [Finset.mem_singleton] at hrv
                refine ⟨(vertexAddition_adj_inl_w G u v a).mpr (Or.inr hv), ?_⟩
                ext; simp [c', hrk]
              · simp at hrv
              · simp at hrv
        · constructor
          · rintro ⟨hadj, hcp⟩
            rw [vertexAddition_adj_inl_pair] at hadj
            have hri : i.1 = r.1 := congrArg Fin.val hcp
            have hrk : r.1 ≠ k - 1 := by omega
            have h10 : ¬ ((1 : Fin 2) = 0) := by decide
            rcases (by omega : j.1 = 0 ∨ j.1 = 1) with hj0 | hj1
            · obtain rfl : j = 0 := Fin.ext hj0
              simp only [↓reduceIte] at hadj
              right; left
              simp only [RU, hadj, ↓reduceIte, hrk, ↓reduceDIte, Finset.mem_singleton]
              exact congrArg (fun idx' : Fin (k - 1) ↦ Sum.inr (Sum.inr (idx', (0 : Fin 2))))
                (Fin.ext hri)
            · obtain rfl : j = 1 := Fin.ext hj1
              simp only [h10, ↓reduceIte] at hadj
              right; right
              simp only [RV, hadj, ↓reduceIte, hrk, ↓reduceDIte, Finset.mem_singleton]
              exact congrArg (fun idx' : Fin (k - 1) ↦ Sum.inr (Sum.inr (idx', (1 : Fin 2))))
                (Fin.ext hri)
          · rintro (⟨_, _, hEq⟩ | (hru | hrv))
            · cases hEq
            · dsimp only [RU] at hru
              split_ifs at hru with hu hrk
              · simp at hru
              · simp only [Finset.mem_singleton, Sum.inr.injEq, Prod.mk.injEq] at hru
                rcases hru with ⟨rfl, rfl⟩
                refine ⟨(vertexAddition_adj_inl_pair G u v a ⟨r.1, by omega⟩ 0).mpr ?_, ?_⟩
                · simp [hu]
                · simp [c']
              · simp at hru
            · dsimp only [RV] at hrv
              split_ifs at hrv with hv hrk
              · simp at hrv
              · simp only [Finset.mem_singleton, Sum.inr.injEq, Prod.mk.injEq] at hrv
                rcases hrv with ⟨rfl, rfl⟩
                refine ⟨(vertexAddition_adj_inl_pair G u v a ⟨r.1, by omega⟩ 1).mpr ?_, ?_⟩
                · simp [hv]
                · simp [c']
              · simp at hrv
      have hcardL : L.card = colorNeighborCount G c r a := by
        rw [Finset.card_map, colorNeighborCount_eq_card_filter]
      have hcardRU : RU.card = if ∃ i : Fin k, u i = a then 1 else 0 := by
        dsimp only [RU]
        split_ifs <;> simp
      have hcardRV : RV.card = if ∃ i : Fin k, v i = a then 1 else 0 := by
        dsimp only [RV]
        split_ifs <;> simp
      rw [hflt, Finset.card_disjUnion, Finset.card_disjUnion, hcardL, hcardRU, hcardRV]
      ring
    · cases u₀
      have hflt : ((vertexAddition G u v).neighborFinset (.inr (.inl ()))).filter
          (fun z ↦ c' z = r) = {.inl (u r), .inl (v r)} := by
        ext z
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
          Finset.mem_singleton]
        rcases z with a | p
        · rw [vertexAddition_adj_w_inl]
          simp only [c', vertexAdditionColor_inl]
          constructor
          · rintro ⟨⟨i, rfl⟩ | ⟨i, rfl⟩, hcr⟩
            · left; rw [(hcu i).symm.trans hcr]
            · right; rw [(hcv i).symm.trans hcr]
          · rintro (h | h)
            · rcases Sum.inl.inj h with rfl; exact ⟨Or.inl ⟨r, rfl⟩, hcu r⟩
            · rcases Sum.inl.inj h with rfl; exact ⟨Or.inr ⟨r, rfl⟩, hcv r⟩
        · simp [vertexAddition_adj_inr_inr]
      rw [hflt, Finset.card_pair (huv_disj r r)]
    · have h10 : ¬ ((1 : Fin 2) = 0) := by decide
      rcases (by omega : s.1 = 0 ∨ s.1 = 1) with hs0 | hs1
      · obtain rfl : s = 0 := Fin.ext hs0
        have hflt : ((vertexAddition G u v).neighborFinset (.inr (.inr (idx, 0)))).filter
            (fun z ↦ c' z = r) = {.inl (u r)} := by
          ext z
          simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
          rcases z with a | p
          · rw [vertexAddition_adj_pair_inl]
            simp only [↓reduceIte, c', vertexAdditionColor_inl]
            constructor
            · rintro ⟨⟨i, rfl⟩, hcr⟩
              rw [(hcu i).symm.trans hcr]
            · intro h
              rcases Sum.inl.inj h with rfl
              exact ⟨⟨r, rfl⟩, hcu r⟩
          · simp [vertexAddition_adj_inr_inr]
        rw [hflt, Finset.card_singleton]
      · obtain rfl : s = 1 := Fin.ext hs1
        have hflt : ((vertexAddition G u v).neighborFinset (.inr (.inr (idx, 1)))).filter
            (fun z ↦ c' z = r) = {.inl (v r)} := by
          ext z
          simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
          rcases z with a | p
          · rw [vertexAddition_adj_pair_inl]
            simp only [h10, ↓reduceIte, c', vertexAdditionColor_inl]
            constructor
            · rintro ⟨⟨i, rfl⟩, hcr⟩
              rw [(hcv i).symm.trans hcr]
            · intro h
              rcases Sum.inl.inj h with rfl
              exact ⟨⟨r, rfl⟩, hcv r⟩
          · simp [vertexAddition_adj_inr_inr]
        rw [hflt, Finset.card_singleton]
  rcases x with a | (u₀ | ⟨_, _⟩)
  · rw [hcount (.inl a) r₁, hcount (.inl a) r₂]
    dsimp only
    rw [hc a r₁ r₂]
  · cases u₀
    rw [hcount (.inr (.inl ())) r₁, hcount (.inr (.inl ())) r₂]
  · rw [hcount (.inr (.inr _)) r₁, hcount (.inr (.inr _)) r₂]

private lemma vertexAdditionColor_sum_decomp {V : Type*} [Fintype V] {k : ℕ} (hk : 1 ≤ k)
    (c : V → Fin k) (r : Fin k) :
    colorVertexCount (vertexAdditionColor hk c) r =
      colorVertexCount c r +
        (if r.1 = k - 1 then 1 else 0) +
        ((Finset.univ : Finset (Fin (k - 1) × Fin 2)).filter fun p ↦ p.1.1 = r.1).card := by
  classical
  let fL : V ↪ VertexAddVert V k := ⟨Sum.inl, Sum.inl_injective⟩
  let fW : Unit ↪ VertexAddVert V k :=
    ⟨fun u ↦ .inr (.inl u), fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)⟩
  let fP : (Fin (k - 1) × Fin 2) ↪ VertexAddVert V k :=
    ⟨fun p ↦ .inr (.inr p), fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)⟩
  let A := ((Finset.univ : Finset V).filter fun a ↦ c a = r).map fL
  let B := ((Finset.univ : Finset Unit).filter fun _ ↦ r.1 = k - 1).map fW
  let C := ((Finset.univ : Finset (Fin (k - 1) × Fin 2)).filter fun p ↦ p.1.1 = r.1).map fP
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_map.mp hz1 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hz2 with ⟨_, _, h2⟩
    cases h2
  have hdisjABC : Disjoint (A.disjUnion B hdisjAB) C := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_map.mp hz2 with ⟨_, _, rfl⟩
    rcases Finset.mem_disjUnion.mp hz1 with hzA | hzB
    · rcases Finset.mem_map.mp hzA with ⟨_, _, h1⟩; cases h1
    · rcases Finset.mem_map.mp hzB with ⟨_, _, h1⟩; cases h1
  have hEq : colorClassFinset (vertexAdditionColor hk c) r =
      (A.disjUnion B hdisjAB).disjUnion C hdisjABC := by
    ext z
    simp only [mem_colorClassFinset, Finset.mem_disjUnion, Finset.mem_map, Finset.mem_filter,
      Finset.mem_univ, true_and, A, B, C, fL, fW, fP, Function.Embedding.coeFn_mk]
    rcases z with a | ⟨⟨⟩ | ⟨i, j⟩⟩
    · constructor
      · intro h; left; left; exact ⟨a, h, rfl⟩
      · rintro ((⟨b, hb, hEq⟩ | ⟨⟨⟩, _, hEq⟩) | ⟨p, _, hEq⟩)
        · cases hEq; exact hb
        · cases hEq
        · cases hEq
    · constructor
      · intro h
        left; right
        exact ⟨(), congrArg Fin.val h.symm, rfl⟩
      · rintro ((⟨b, _, hEq⟩ | ⟨⟨⟩, hrk, _⟩) | ⟨p, _, hEq⟩)
        · cases hEq
        · exact Fin.ext hrk.symm
        · cases hEq
    · constructor
      · intro h
        right
        exact ⟨(i, j), congrArg Fin.val h, rfl⟩
      · rintro ((⟨b, _, hEq⟩ | ⟨⟨⟩, _, hEq⟩) | ⟨p, hp, hEq⟩)
        · cases hEq
        · cases hEq
        · cases hEq; exact Fin.ext hp
  rw [colorVertexCount_def, hEq, Finset.card_disjUnion, Finset.card_disjUnion, Finset.card_map,
    Finset.card_map, Finset.card_map]
  have hB : ((Finset.univ : Finset Unit).filter fun _ ↦ r.1 = k - 1).card =
      if r.1 = k - 1 then 1 else 0 := by
    by_cases hrk : r.1 = k - 1 <;> simp [hrk]
  rw [hB, ← colorClassFinset_def, ← colorVertexCount_def]

/-- Color class `k - 1` grows by `1` under `(2k-1)`-vertex addition (`examples_nbc.tex:254`). -/
theorem colorVertexCount_vertexAdditionColor_last {V : Type*} [Fintype V] {k : ℕ} (hk : 1 ≤ k)
    (c : V → Fin k) :
    colorVertexCount (vertexAdditionColor hk c) ⟨k - 1, by omega⟩ =
      colorVertexCount c ⟨k - 1, by omega⟩ + 1 := by
  rw [vertexAdditionColor_sum_decomp hk c ⟨k - 1, by omega⟩]
  simp only [↓reduceIte]
  have hC : ((Finset.univ : Finset (Fin (k - 1) × Fin 2)).filter fun p ↦ p.1.1 = k - 1) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p _ hp
    omega
  rw [hC, Finset.card_empty, add_zero]

/-- Every color class `r ≠ k - 1` grows by `2` under `(2k-1)`-vertex addition
(`examples_nbc.tex:254`). -/
theorem colorVertexCount_vertexAdditionColor_ne_last {V : Type*} [Fintype V] {k : ℕ} (hk : 1 ≤ k)
    (c : V → Fin k) {r : Fin k} (hr : r.1 ≠ k - 1) :
    colorVertexCount (vertexAdditionColor hk c) r = colorVertexCount c r + 2 := by
  rw [vertexAdditionColor_sum_decomp hk c r]
  simp only [hr, ↓reduceIte, add_zero]
  let i₀ : Fin (k - 1) := ⟨r.1, by omega⟩
  have hC : ((Finset.univ : Finset (Fin (k - 1) × Fin 2)).filter fun p ↦ p.1.1 = r.1) =
      {(i₀, 0), (i₀, 1)} := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff, i₀]
    fin_cases j <;> simp
  rw [hC, Finset.card_pair (by intro h; cases h)]

/-- Existence of disjoint full-rainbow pairs `(u, v)` in any nonempty $k$-NBC graph without
isolated vertices (`two_le_colorVertexCount_of_no_isolated`). -/
theorem exists_disjoint_rainbow_pairs_of_isKNBC_no_isolated {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty V]
    (hno : ∀ x : V, 0 < G.degree x) {k : ℕ} {c : V → Fin k} (hc : IsKNBC G c) :
    ∃ u v : Fin k → V, (∀ i, c (u i) = i) ∧ (∀ i, c (v i) = i) ∧ (∀ i, u i ≠ v i) := by
  classical
  have hiso : ∀ x : V, ¬ G.IsIsolated x := fun x hx ↦ by
    obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj x).mp (hno x)
    exact hx w hw
  have htwo : ∀ i : Fin k, 2 ≤ (colorClassFinset c i).card := fun i ↦ by
    simpa [colorVertexCount_def] using two_le_colorVertexCount_of_no_isolated hiso hc i
  have hchoose : ∀ i : Fin k, ∃ x y : V, x ∈ colorClassFinset c i ∧
      y ∈ colorClassFinset c i ∧ x ≠ y := fun i ↦ by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by omega) (htwo i))
    exact ⟨x, y, hx, hy, hxy⟩
  choose u v hu hv huv using hchoose
  exact ⟨u, v, fun i ↦ mem_colorClassFinset.mp (hu i), fun i ↦ mem_colorClassFinset.mp (hv i), huv⟩

private lemma isKNBC_comp_perm {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {c : V → Fin k} (hc : IsKNBC G c) (σ : Equiv.Perm (Fin k)) :
    IsKNBC G (σ ∘ c) := by
  classical
  rw [isKNBC_iff] at hc ⊢
  intro v r₁ r₂
  rw [colorNeighborCount_eq_card_filter, colorNeighborCount_eq_card_filter]
  have heq : ∀ r : Fin k,
      ((G.neighborFinset v).filter fun u ↦ (σ ∘ c) u = r).card =
        colorNeighborCount G c (σ.symm r) v := by
    intro r
    rw [colorNeighborCount_eq_card_filter]
    congr 1
    ext u
    simp only [Function.comp_apply, ← σ.eq_symm_apply]
  rw [heq r₁, heq r₂]
  exact hc v (σ.symm r₁) (σ.symm r₂)

private lemma colorVertexCount_comp_perm {V : Type*} [Fintype V] {k : ℕ}
    (c : V → Fin k) (σ : Equiv.Perm (Fin k)) (r : Fin k) :
    colorVertexCount (σ ∘ c) r = colorVertexCount c (σ.symm r) := by
  classical
  rw [colorVertexCount_def, colorVertexCount_def, colorClassFinset_def, colorClassFinset_def]
  congr 2
  ext v
  simp only [Function.comp_apply, ← σ.eq_symm_apply]

private lemma exists_unequal_colorClasses_iter {V : Type u} [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (hk : 2 ≤ k) (c₀ : V → Fin k) (hc₀ : IsKNBC G c₀)
    (u₀ v₀ : Fin k → V) (hcu₀ : ∀ i, c₀ (u₀ i) = i) (hcv₀ : ∀ i, c₀ (v₀ i) = i)
    (hdisj₀ : ∀ i, u₀ i ≠ v₀ i) (n : ℕ) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (c' : W → Fin k),
      IsKNBC H c' ∧ Nonempty (G ↪g H) ∧
      colorVertexCount c' ⟨k - 1, by omega⟩ = colorVertexCount c₀ ⟨k - 1, by omega⟩ + n ∧
      ∀ j : Fin k, j.1 ≠ k - 1 → colorVertexCount c' j = colorVertexCount c₀ j + 2 * n := by
  have hstep : ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (c' : W → Fin k)
      (u' v' : Fin k → W),
      IsKNBC H c' ∧ Nonempty (G ↪g H) ∧
      (∀ i, c' (u' i) = i) ∧ (∀ i, c' (v' i) = i) ∧ (∀ i, u' i ≠ v' i) ∧
      colorVertexCount c' ⟨k - 1, by omega⟩ = colorVertexCount c₀ ⟨k - 1, by omega⟩ + n ∧
      ∀ j : Fin k, j.1 ≠ k - 1 → colorVertexCount c' j = colorVertexCount c₀ j + 2 * n := by
    induction n with
    | zero =>
      exact ⟨V, inferInstance, G, c₀, u₀, v₀, hc₀, ⟨SimpleGraph.Embedding.refl⟩,
        hcu₀, hcv₀, hdisj₀, by simp, fun _ _ ↦ by simp⟩
    | succ m ih =>
      obtain ⟨W₁, _, H₁, c₁, u₁, v₁, hc₁, ⟨e₁⟩, hcu₁, hcv₁, hdisj₁, hlast₁, hother₁⟩ := ih
      classical
      refine ⟨VertexAddVert W₁ k, inferInstance, vertexAddition H₁ u₁ v₁,
        vertexAdditionColor (by omega) c₁, Sum.inl ∘ u₁, Sum.inl ∘ v₁,
        isKNBC_vertexAddition hk hc₁ u₁ v₁ hcu₁ hcv₁ hdisj₁,
        ⟨e₁.trans (vertexAdditionInlEmbedding H₁ u₁ v₁)⟩,
        fun i ↦ hcu₁ i, fun i ↦ hcv₁ i, fun i h ↦ hdisj₁ i (Sum.inl.inj h), ?_, ?_⟩
      · rw [colorVertexCount_vertexAdditionColor_last (by omega) c₁, hlast₁]
        omega
      · intro j hj
        rw [colorVertexCount_vertexAdditionColor_ne_last (by omega) c₁ hj, hother₁ j hj]
        omega
  obtain ⟨W, hfin, H, c', _, _, hc', he, _, _, _, hlast, hother⟩ := hstep
  exact ⟨W, hfin, H, c', hc', he, hlast, hother⟩

/-- Corollary (`examples_nbc.tex:260-269`, repaired): every $k$-NBC graph (`2 ≤ k`) embeds as an
induced subgraph of a $k$-NBC graph whose color class `i₀` has at least `d` fewer vertices than
every other color class `j ≠ i₀`. Taking the disjoint union with $H(k, k)$ first supplies two
distinct vertices of every color even when `G` is empty, isolated, or has singleton color classes
(`vertexAddition_corollary_proof_counterexample`). -/
theorem exists_unequal_colorClasses_of_admitsKNBC {V : Type u} [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (hk : 2 ≤ k) (hG : AdmitsKNBC G k) (i₀ : Fin k) (d : ℕ) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (c' : W → Fin k),
      IsKNBC H c' ∧ Nonempty (G ↪g H) ∧
      ∀ j : Fin k, j ≠ i₀ → colorVertexCount c' i₀ + d ≤ colorVertexCount c' j := by
  let : NeZero k := ⟨by omega⟩
  obtain ⟨c, hc⟩ := (admitsKNBC_iff G k).mp hG
  let H₀ := G ⊕g SimpleGraph.uniformHammingGraph k k
  let c₀ := Sum.elim c (hammingBaseColor k)
  have hc₀ : IsKNBC H₀ c₀ := isKNBC_sum hc (isKNBC_hammingBaseColor k)
  let u₀ : Fin k → V ⊕ (Fin k → Fin k) := fun r ↦
    .inr (fun j ↦ if j.1 = 0 then ⟨0, by omega⟩ else if j.1 = 1 then r else ⟨0, by omega⟩)
  let v₀ : Fin k → V ⊕ (Fin k → Fin k) := fun r ↦
    .inr (fun j ↦ if j.1 = 0 then ⟨1, hk⟩ else if j.1 = 1 then r else ⟨0, by omega⟩)
  have hham_eval : ∀ (a r : Fin k),
      hammingBaseColor k
          (fun j ↦ if j.1 = 0 then a else if j.1 = 1 then r else ⟨0, by omega⟩) = r := by
    intro a r
    rw [hammingBaseColor_def]
    let j₁ : Fin k := ⟨1, hk⟩
    let S : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ j.1 ≠ 0
    have hj₁ : j₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, by dsimp [j₁]; omega⟩
    rw [← Finset.add_sum_erase S _ hj₁]
    have hsum0 : ∑ j ∈ S.erase j₁,
        (if j.1 = 0 then a else if j.1 = 1 then r else (⟨0, by omega⟩ : Fin k)) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjne : j ≠ j₁ := (Finset.mem_erase.mp hj).1
      have hj0 : j.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
      have hj1 : j.1 ≠ 1 := fun h ↦ hjne (Fin.ext h)
      simp [hj0, hj1]
    rw [hsum0, add_zero]
    dsimp only [j₁]
    simp
  have hcu₀ : ∀ r : Fin k, c₀ (u₀ r) = r := fun r ↦ by
    dsimp only [c₀, u₀, Sum.elim_inr]
    exact hham_eval ⟨0, by omega⟩ r
  have hcv₀ : ∀ r : Fin k, c₀ (v₀ r) = r := fun r ↦ by
    dsimp only [c₀, v₀, Sum.elim_inr]
    exact hham_eval ⟨1, hk⟩ r
  have hdisj₀ : ∀ r : Fin k, u₀ r ≠ v₀ r := fun r heq ↦ by
    have h0 := congrFun (Sum.inr.inj heq) ⟨0, by omega⟩
    have hval := congrArg Fin.val h0
    simp at hval
  let n : ℕ := d + colorVertexCount c₀ ⟨k - 1, by omega⟩
  obtain ⟨W, hfin, H, c', hc', ⟨eH⟩, hlast, hother⟩ :=
    exists_unequal_colorClasses_iter H₀ hk c₀ hc₀ u₀ v₀ hcu₀ hcv₀ hdisj₀ n
  let σ : Equiv.Perm (Fin k) := Equiv.swap i₀ ⟨k - 1, by omega⟩
  have hσ_symm : σ.symm = σ := Equiv.symm_swap i₀ ⟨k - 1, by omega⟩
  refine ⟨W, hfin, H, σ ∘ c', isKNBC_comp_perm hc' σ,
    ⟨({ toFun := Sum.inl, inj' := Sum.inl_injective,
        map_rel_iff' := fun {_ _} ↦ Iff.rfl } : G ↪g H₀).trans eH⟩,
    fun j hj ↦ ?_⟩
  rw [colorVertexCount_comp_perm, colorVertexCount_comp_perm, hσ_symm]
  have hσi : σ i₀ = ⟨k - 1, by omega⟩ := Equiv.swap_apply_left _ _
  have hσj_ne : (σ j).1 ≠ k - 1 := by
    intro heq
    have hσj : σ j = σ i₀ := (Fin.ext heq).trans hσi.symm
    exact hj (σ.injective hσj)
  rw [hσi, hlast, hother (σ j) hσj_ne]
  dsimp only [n]
  omega

/-- First part of the corollary (`examples_nbc.tex:260-263`): for every `k ≥ 2`, `i₀ : Fin k`,
and `d : ℕ`, there exists a $k$-NBC graph with at least `d` fewer vertices of color `i₀` than
every other color `j ≠ i₀`. -/
theorem exists_unequal_colorClasses {k : ℕ} (hk : 2 ≤ k) (i₀ : Fin k) (d : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (c' : W → Fin k),
      IsKNBC H c' ∧ ∀ j : Fin k, j ≠ i₀ → colorVertexCount c' i₀ + d ≤ colorVertexCount c' j := by
  obtain ⟨W, hfin, H, c', hc', _, hle⟩ :=
    exists_unequal_colorClasses_of_admitsKNBC (SimpleGraph.uniformHammingGraph k k) hk
      (admitsKNBC_uniformHammingGraph_self k (by omega)) i₀ d
  exact ⟨W, hfin, H, c', hc', hle⟩

end VertexAddition

end Papers.arxiv_2509_06003
