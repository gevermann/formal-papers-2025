module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kinkar Chandra Das, Akbar Ali, "On the
   Augmented Sombor Index of Graphs", arXiv:2512.00618 (v1), https://arxiv.org/abs/2512.00618.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
public import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin
public import Papers.arxiv_2512_00618.Basic

/-!
# Extremal Connectivity Clique Joins and Exact ASO Index Evaluations

Formalization of the extremal graph family
`Papers.arxiv_2512_00618.connTwoCompJoinGraph` ($(K_t \cup K_s) \vee K_k$), the
connectivity-extremal graphs `Papers.arxiv_2512_00618.connMaxAsoGraph`
($(K_1 \cup K_{n - k - 1}) \vee K_k$), exact evaluations of the canonical
`SimpleGraph.augmentedSomborIndex` (via `SimpleGraph.augmentedSomborRatio` and
`SimpleGraph.augmentedSomborWeight`) on these families and on complete graphs $K_n$, and the
upper-bound expressions `Papers.arxiv_2512_00618.connAsoUpperBound` and
`Papers.arxiv_2512_00618.connAsoRealBound` appearing in the vertex-connectivity and
edge-connectivity extremal theorems.

## Main declarations

- **Two-component clique join and extremal connectivity graphs**:
  - `Papers.arxiv_2512_00618.connTwoCompJoinGraph`,
    `Papers.arxiv_2512_00618.connTwoCompJoinGraph_def`,
    `Papers.arxiv_2512_00618.instDecidableRelConnTwoCompJoinGraphAdj`,
    `Papers.arxiv_2512_00618.connTwoCompJoinGraph_adj_inl_inl`,
    `Papers.arxiv_2512_00618.connTwoCompJoinGraph_adj_inl_inr`,
    `Papers.arxiv_2512_00618.connTwoCompJoinGraph_adj_inr`,
    `Papers.arxiv_2512_00618.connTwoCompJoinGraph_adj_inl_right`,
    `Papers.arxiv_2512_00618.connTwoCompJoinGraph_adj_right_inl`,
    `Papers.arxiv_2512_00618.not_connTwoCompJoinGraph_adj_inl_inl_inr`,
    `Papers.arxiv_2512_00618.not_connTwoCompJoinGraph_adj_inl_inr_inl`,
    `Papers.arxiv_2512_00618.connected_connTwoCompJoinGraph`,
    `Papers.arxiv_2512_00618.degree_connTwoCompJoinGraph_inl_inl`,
    `Papers.arxiv_2512_00618.degree_connTwoCompJoinGraph_inl_inr`,
    `Papers.arxiv_2512_00618.degree_connTwoCompJoinGraph_inr`,
    `Papers.arxiv_2512_00618.augmentedSomborIndex_connTwoCompJoinGraph`.
  - `Papers.arxiv_2512_00618.connMaxAsoGraph`,
    `Papers.arxiv_2512_00618.connMaxAsoGraph_def`,
    `Papers.arxiv_2512_00618.instDecidableRelConnMaxAsoGraphAdj`,
    `Papers.arxiv_2512_00618.connected_connMaxAsoGraph`,
    `Papers.arxiv_2512_00618.vertexConnectivity_connMaxAsoGraph`,
    `Papers.arxiv_2512_00618.edgeConnectivity_connMaxAsoGraph`.
- **Upper-bound expressions and exact evaluations**:
  - `Papers.arxiv_2512_00618.connAsoUpperBound`,
    `Papers.arxiv_2512_00618.connAsoUpperBound_def`,
    `Papers.arxiv_2512_00618.connAsoRealBound`,
    `Papers.arxiv_2512_00618.connAsoRealBound_def`,
    `Papers.arxiv_2512_00618.connAsoUpperBound_eq_connAsoRealBound`,
    `Papers.arxiv_2512_00618.augmentedSomborIndex_connMaxAsoGraph`,
    `Papers.arxiv_2512_00618.augmentedSomborIndex_top_eq_connAsoUpperBound`.

## Source correspondence

Corresponds to `arXiv_version.tex` (`arXiv:2512.00618v1`, Section 4,
line 493 and lines 500–552, 628–636):
- Line 493 and lines 500–512 (`\label{k0}`, `\eqref{1k2}`):
  `Papers.arxiv_2512_00618.connTwoCompJoinGraph`, `Papers.arxiv_2512_00618.connMaxAsoGraph`,
  `Papers.arxiv_2512_00618.connAsoUpperBound`,
  `Papers.arxiv_2512_00618.vertexConnectivity_connMaxAsoGraph`,
  `Papers.arxiv_2512_00618.edgeConnectivity_connMaxAsoGraph`,
  `Papers.arxiv_2512_00618.augmentedSomborIndex_connMaxAsoGraph`,
  `Papers.arxiv_2512_00618.augmentedSomborIndex_top_eq_connAsoUpperBound`.
- Lines 520–530:
  `Papers.arxiv_2512_00618.augmentedSomborIndex_connTwoCompJoinGraph`.
- Lines 628–636:
  `Papers.arxiv_2512_00618.connAsoRealBound`,
  `Papers.arxiv_2512_00618.connAsoUpperBound_eq_connAsoRealBound`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2512_00618

open SimpleGraph

/-! ### 1. Two-Component Clique Join and Extremal Connectivity Graphs -/

section TwoCompJoin

/-- The complete join $(K_t \cup K_s) \vee K_k$ on `(Fin t ⊕ Fin s) ⊕ Fin k`. -/
@[expose] def connTwoCompJoinGraph (t s k : ℕ) : SimpleGraph ((Fin t ⊕ Fin s) ⊕ Fin k) :=
  ((⊤ : SimpleGraph (Fin t)) ⊕g (⊤ : SimpleGraph (Fin s))).join (⊤ : SimpleGraph (Fin k))

/-- Definitional unfolding of `Papers.arxiv_2512_00618.connTwoCompJoinGraph`. -/
theorem connTwoCompJoinGraph_def (t s k : ℕ) :
    connTwoCompJoinGraph t s k =
      ((⊤ : SimpleGraph (Fin t)) ⊕g (⊤ : SimpleGraph (Fin s))).join (⊤ : SimpleGraph (Fin k)) :=
  rfl

/-- Decidability of adjacency in `Papers.arxiv_2512_00618.connTwoCompJoinGraph`. -/
instance instDecidableRelConnTwoCompJoinGraphAdj (t s k : ℕ) :
    DecidableRel (connTwoCompJoinGraph t s k).Adj :=
  instDecidableRelJoinAdj ((⊤ : SimpleGraph (Fin t)) ⊕g (⊤ : SimpleGraph (Fin s)))
    (⊤ : SimpleGraph (Fin k))

@[simp, grind =]
theorem connTwoCompJoinGraph_adj_inl_inl {t s k : ℕ} {u v : Fin t} :
    (connTwoCompJoinGraph t s k).Adj (.inl (.inl u)) (.inl (.inl v)) ↔ u ≠ v := by
  rw [connTwoCompJoinGraph_def, join_adj_inl, sum_adj_inl, top_adj]

@[simp, grind =]
theorem connTwoCompJoinGraph_adj_inl_inr {t s k : ℕ} {u v : Fin s} :
    (connTwoCompJoinGraph t s k).Adj (.inl (.inr u)) (.inl (.inr v)) ↔ u ≠ v := by
  rw [connTwoCompJoinGraph_def, join_adj_inl, sum_adj_inr, top_adj]

@[simp, grind =]
theorem connTwoCompJoinGraph_adj_inr {t s k : ℕ} {u v : Fin k} :
    (connTwoCompJoinGraph t s k).Adj (.inr u) (.inr v) ↔ u ≠ v := by
  rw [connTwoCompJoinGraph_def, join_adj_inr, top_adj]

@[simp, grind .]
theorem connTwoCompJoinGraph_adj_inl_right {t s k : ℕ} (u : Fin t ⊕ Fin s) (v : Fin k) :
    (connTwoCompJoinGraph t s k).Adj (.inl u) (.inr v) :=
  trivial

@[simp, grind .]
theorem connTwoCompJoinGraph_adj_right_inl {t s k : ℕ} (v : Fin k) (u : Fin t ⊕ Fin s) :
    (connTwoCompJoinGraph t s k).Adj (.inr v) (.inl u) :=
  trivial

@[simp]
theorem not_connTwoCompJoinGraph_adj_inl_inl_inr {t s k : ℕ} (u : Fin t) (v : Fin s) :
    ¬ (connTwoCompJoinGraph t s k).Adj (.inl (.inl u)) (.inl (.inr v)) := by
  rw [connTwoCompJoinGraph_def, join_adj_inl]; simp

@[simp]
theorem not_connTwoCompJoinGraph_adj_inl_inr_inl {t s k : ℕ} (u : Fin s) (v : Fin t) :
    ¬ (connTwoCompJoinGraph t s k).Adj (.inl (.inr u)) (.inl (.inl v)) := by
  rw [connTwoCompJoinGraph_def, join_adj_inl]; simp

/-- `Papers.arxiv_2512_00618.connTwoCompJoinGraph t s k` is connected whenever `1 ≤ k`. -/
theorem connected_connTwoCompJoinGraph {t s k : ℕ} (hk : 1 ≤ k) :
    (connTwoCompJoinGraph t s k).Connected := by
  let v₀ : Fin k := ⟨0, hk⟩
  have : Nonempty ((Fin t ⊕ Fin s) ⊕ Fin k) := ⟨.inr v₀⟩
  refine (connected_iff_exists_forall_reachable _).mpr ⟨.inr v₀, fun x ↦ ?_⟩
  rcases x with u | w
  · exact (connTwoCompJoinGraph_adj_right_inl v₀ u).reachable
  · rcases eq_or_ne v₀ w with rfl | hne
    · exact Reachable.rfl
    · exact (connTwoCompJoinGraph_adj_inr.mpr hne).reachable

private lemma degree_top_fin_local {m : ℕ} (u : Fin m) :
    (⊤ : SimpleGraph (Fin m)).degree u = m - 1 := by
  simp [← card_neighborFinset_eq_degree, neighborFinset_top, Finset.card_compl]

/-- Every vertex in the `Fin t` clique of `connTwoCompJoinGraph t s k` has degree `t + k - 1`. -/
theorem degree_connTwoCompJoinGraph_inl_inl (t s k : ℕ) (u : Fin t) :
    (connTwoCompJoinGraph t s k).degree (.inl (.inl u)) = t + k - 1 := by
  have ht : 1 ≤ t := Fin.pos u
  have hdeg := degree_join_inl (G := (⊤ : SimpleGraph (Fin t)) ⊕g (⊤ : SimpleGraph (Fin s)))
    (H := (⊤ : SimpleGraph (Fin k))) (.inl u)
  change (connTwoCompJoinGraph t s k).degree (.inl (.inl u)) = _ at hdeg
  rw [hdeg, degree_sum_inl, degree_top_fin_local, Fintype.card_fin]
  omega

/-- Every vertex in the `Fin s` clique of `connTwoCompJoinGraph t s k` has degree `s + k - 1`. -/
theorem degree_connTwoCompJoinGraph_inl_inr (t s k : ℕ) (u : Fin s) :
    (connTwoCompJoinGraph t s k).degree (.inl (.inr u)) = s + k - 1 := by
  have hs : 1 ≤ s := Fin.pos u
  have hdeg := degree_join_inl (G := (⊤ : SimpleGraph (Fin t)) ⊕g (⊤ : SimpleGraph (Fin s)))
    (H := (⊤ : SimpleGraph (Fin k))) (.inr u)
  change (connTwoCompJoinGraph t s k).degree (.inl (.inr u)) = _ at hdeg
  rw [hdeg, degree_sum_inr, degree_top_fin_local, Fintype.card_fin]
  omega

/-- Every vertex in the join clique `Fin k` of `connTwoCompJoinGraph t s k` has degree
`t + s + k - 1`. -/
theorem degree_connTwoCompJoinGraph_inr (t s k : ℕ) (v : Fin k) :
    (connTwoCompJoinGraph t s k).degree (.inr v) = t + s + k - 1 := by
  have hk : 1 ≤ k := Fin.pos v
  have hdeg := degree_join_inr (G := (⊤ : SimpleGraph (Fin t)) ⊕g (⊤ : SimpleGraph (Fin s)))
    (H := (⊤ : SimpleGraph (Fin k))) v
  change (connTwoCompJoinGraph t s k).degree (.inr v) = _ at hdeg
  rw [hdeg, degree_top_fin_local, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  omega

private def sideTag {t s k : ℕ} : (Fin t ⊕ Fin s) ⊕ Fin k → Fin 3
  | .inl (.inl _) => 0
  | .inl (.inr _) => 1
  | .inr _ => 2

private lemma disjoint_of_sym2_tag_ne {t s k : ℕ}
    {A B : Finset (Sym2 ((Fin t ⊕ Fin s) ⊕ Fin k))} {c₁ c₂ : Sym2 (Fin 3)}
    (hA : ∀ e ∈ A, e.map sideTag = c₁) (hB : ∀ e ∈ B, e.map sideTag = c₂) (hne : c₁ ≠ c₂) :
    Disjoint A B :=
  Finset.disjoint_left.mpr fun e heA heB ↦ hne ((hA e heA).symm.trans (hB e heB))

private def sym2MapInj {α β : Type*} (f : α → β) (hf : Function.Injective f) :
    Sym2 α ↪ Sym2 β :=
  ⟨Sym2.map f, Sym2.map.injective hf⟩

private def crossPairSym2EmbLeft {t s k : ℕ} :
    Fin t × Fin k ↪ Sym2 ((Fin t ⊕ Fin s) ⊕ Fin k) :=
  ⟨fun p ↦ s(.inl (.inl p.1), .inr p.2), fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Sum.inl_injective (Sum.inl_injective h1)) (Sum.inr_injective h2)
    · cases h1⟩

private def crossPairSym2EmbRight {t s k : ℕ} :
    Fin s × Fin k ↪ Sym2 ((Fin t ⊕ Fin s) ⊕ Fin k) :=
  ⟨fun p ↦ s(.inl (.inr p.1), .inr p.2), fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Sum.inr_injective (Sum.inl_injective h1)) (Sum.inr_injective h2)
    · cases h1⟩

/-- Exact `SimpleGraph.augmentedSomborIndex` of
`Papers.arxiv_2512_00618.connTwoCompJoinGraph t s k`. -/
theorem augmentedSomborIndex_connTwoCompJoinGraph {t s k : ℕ}
    (hk : 1 ≤ k) (ht : 1 ≤ t) (hs : 1 ≤ s) (hsum : 4 ≤ t + s + k) :
    augmentedSomborIndex (connTwoCompJoinGraph t s k) =
      ((k.choose 2 : ℕ) : ℝ) *
          Real.sqrt (augmentedSomborRatio ((t : ℝ) + (s : ℝ) + (k : ℝ) - 1)
            ((t : ℝ) + (s : ℝ) + (k : ℝ) - 1)) +
        ((s.choose 2 : ℕ) : ℝ) *
          Real.sqrt (augmentedSomborRatio ((s : ℝ) + (k : ℝ) - 1) ((s : ℝ) + (k : ℝ) - 1)) +
        ((t.choose 2 : ℕ) : ℝ) *
          Real.sqrt (augmentedSomborRatio ((t : ℝ) + (k : ℝ) - 1) ((t : ℝ) + (k : ℝ) - 1)) +
        (k : ℝ) * (t : ℝ) *
          Real.sqrt (augmentedSomborRatio ((t : ℝ) + (s : ℝ) + (k : ℝ) - 1)
            ((t : ℝ) + (k : ℝ) - 1)) +
        (k : ℝ) * (s : ℝ) *
          Real.sqrt (augmentedSomborRatio ((t : ℝ) + (s : ℝ) + (k : ℝ) - 1)
            ((s : ℝ) + (k : ℝ) - 1)) := by
  let emb₁ := sym2MapInj (α := Fin t) (β := (Fin t ⊕ Fin s) ⊕ Fin k)
    (Sum.inl ∘ Sum.inl) (Sum.inl_injective.comp Sum.inl_injective)
  let emb₂ := sym2MapInj (α := Fin s) (β := (Fin t ⊕ Fin s) ⊕ Fin k)
    (Sum.inl ∘ Sum.inr) (Sum.inl_injective.comp Sum.inr_injective)
  let emb₃ := sym2MapInj (α := Fin k) (β := (Fin t ⊕ Fin s) ⊕ Fin k) Sum.inr Sum.inr_injective
  let E₁ : Finset (Sym2 ((Fin t ⊕ Fin s) ⊕ Fin k)) := (⊤ : SimpleGraph (Fin t)).edgeFinset.map emb₁
  let E₂ : Finset (Sym2 ((Fin t ⊕ Fin s) ⊕ Fin k)) := (⊤ : SimpleGraph (Fin s)).edgeFinset.map emb₂
  let E₃ : Finset (Sym2 ((Fin t ⊕ Fin s) ⊕ Fin k)) := (⊤ : SimpleGraph (Fin k)).edgeFinset.map emb₃
  let E₄ := (Finset.univ : Finset (Fin t × Fin k)).map (crossPairSym2EmbLeft (s := s))
  let E₅ := (Finset.univ : Finset (Fin s × Fin k)).map (crossPairSym2EmbRight (t := t))
  have hT₁ : ∀ e ∈ E₁, e.map sideTag = s(0, 0) := fun _ he ↦ by
    rcases Finset.mem_map.mp he with ⟨a, _, rfl⟩; induction a using Sym2.ind; rfl
  have hT₂ : ∀ e ∈ E₂, e.map sideTag = s(1, 1) := fun _ he ↦ by
    rcases Finset.mem_map.mp he with ⟨a, _, rfl⟩; induction a using Sym2.ind; rfl
  have hT₃ : ∀ e ∈ E₃, e.map sideTag = s(2, 2) := fun _ he ↦ by
    rcases Finset.mem_map.mp he with ⟨a, _, rfl⟩; induction a using Sym2.ind; rfl
  have hT₄ : ∀ e ∈ E₄, e.map sideTag = s(0, 2) := fun _ he ↦ by
    rcases Finset.mem_map.mp he with ⟨⟨_, _⟩, _, rfl⟩; rfl
  have hT₅ : ∀ e ∈ E₅, e.map sideTag = s(1, 2) := fun _ he ↦ by
    rcases Finset.mem_map.mp he with ⟨⟨_, _⟩, _, rfl⟩; rfl
  have hdisj45 : Disjoint E₄ E₅ := disjoint_of_sym2_tag_ne hT₄ hT₅ (by decide)
  have hdisj3 : Disjoint E₃ (E₄ ∪ E₅) := Finset.disjoint_union_right.mpr
    ⟨disjoint_of_sym2_tag_ne hT₃ hT₄ (by decide), disjoint_of_sym2_tag_ne hT₃ hT₅ (by decide)⟩
  have hdisj2 : Disjoint E₂ (E₃ ∪ (E₄ ∪ E₅)) := Finset.disjoint_union_right.mpr
    ⟨disjoint_of_sym2_tag_ne hT₂ hT₃ (by decide), Finset.disjoint_union_right.mpr
      ⟨disjoint_of_sym2_tag_ne hT₂ hT₄ (by decide), disjoint_of_sym2_tag_ne hT₂ hT₅ (by decide)⟩⟩
  have hdisj1 : Disjoint E₁ (E₂ ∪ (E₃ ∪ (E₄ ∪ E₅))) := Finset.disjoint_union_right.mpr
    ⟨disjoint_of_sym2_tag_ne hT₁ hT₂ (by decide), Finset.disjoint_union_right.mpr
      ⟨disjoint_of_sym2_tag_ne hT₁ hT₃ (by decide), Finset.disjoint_union_right.mpr
        ⟨disjoint_of_sym2_tag_ne hT₁ hT₄ (by decide),
          disjoint_of_sym2_tag_ne hT₁ hT₅ (by decide)⟩⟩⟩
  have hedge : (connTwoCompJoinGraph t s k).edgeFinset = E₁ ∪ (E₂ ∪ (E₃ ∪ (E₄ ∪ E₅))) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [mem_edgeFinset, mem_edgeSet]
      constructor
      · intro hxy
        rcases x with (u | u) | u <;> rcases y with (v | v) | v
        · exact Finset.mem_union_left _ (Finset.mem_map.mpr
            ⟨s(u, v), mem_edgeFinset.mpr (by simpa using hxy), rfl⟩)
        · exact (not_connTwoCompJoinGraph_adj_inl_inl_inr u v hxy).elim
        · exact Finset.mem_union_right _ <| Finset.mem_union_right _ <| Finset.mem_union_right _ <|
            Finset.mem_union_left _ (Finset.mem_map.mpr ⟨(u, v), Finset.mem_univ _, rfl⟩)
        · exact (not_connTwoCompJoinGraph_adj_inl_inr_inl u v hxy).elim
        · exact Finset.mem_union_right _ <| Finset.mem_union_left _ <| Finset.mem_map.mpr
            ⟨s(u, v), mem_edgeFinset.mpr (by simpa using hxy), rfl⟩
        · exact Finset.mem_union_right _ <| Finset.mem_union_right _ <| Finset.mem_union_right _ <|
            Finset.mem_union_right _ (Finset.mem_map.mpr ⟨(u, v), Finset.mem_univ _, rfl⟩)
        · exact Finset.mem_union_right _ <| Finset.mem_union_right _ <| Finset.mem_union_right _ <|
            Finset.mem_union_left _ (Finset.mem_map.mpr ⟨(v, u), Finset.mem_univ _, Sym2.eq_swap⟩)
        · exact Finset.mem_union_right _ <| Finset.mem_union_right _ <| Finset.mem_union_right _ <|
            Finset.mem_union_right _ (Finset.mem_map.mpr ⟨(v, u), Finset.mem_univ _, Sym2.eq_swap⟩)
        · exact Finset.mem_union_right _ <| Finset.mem_union_right _ <| Finset.mem_union_left _ <|
            Finset.mem_map.mpr ⟨s(u, v), mem_edgeFinset.mpr (by simpa using hxy), rfl⟩
      · intro he
        rcases Finset.mem_union.mp he with h1 | hrest
        · rcases Finset.mem_map.mp h1 with ⟨a, ha, ha_eq⟩; rw [← mem_edgeSet, ← ha_eq]
          induction a using Sym2.ind with | _ u v => simpa [emb₁, sym2MapInj] using ha
        · rcases Finset.mem_union.mp hrest with h2 | hrest
          · rcases Finset.mem_map.mp h2 with ⟨a, ha, ha_eq⟩; rw [← mem_edgeSet, ← ha_eq]
            induction a using Sym2.ind with | _ u v => simpa [emb₂, sym2MapInj] using ha
          · rcases Finset.mem_union.mp hrest with h3 | hrest
            · rcases Finset.mem_map.mp h3 with ⟨a, ha, ha_eq⟩; rw [← mem_edgeSet, ← ha_eq]
              induction a using Sym2.ind with | _ u v => simpa [emb₃, sym2MapInj] using ha
            · rcases Finset.mem_union.mp hrest with h4 | h5
              · rcases Finset.mem_map.mp h4 with ⟨⟨u, v⟩, _, ha_eq⟩
                change s(.inl (.inl u), .inr v) = s(x, y) at ha_eq
                rw [← mem_edgeSet, ← ha_eq]; simp
              · rcases Finset.mem_map.mp h5 with ⟨⟨u, v⟩, _, ha_eq⟩
                change s(.inl (.inr u), .inr v) = s(x, y) at ha_eq
                rw [← mem_edgeSet, ← ha_eq]; simp
  have hcast_t : ((t + k - 1 : ℕ) : ℝ) = (t : ℝ) + (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  have hcast_s : ((s + k - 1 : ℕ) : ℝ) = (s : ℝ) + (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  have hcast_n : ((t + s + k - 1 : ℕ) : ℝ) = (t : ℝ) + (s : ℝ) + (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add, Nat.cast_one]
  let f : Sym2 ((Fin t ⊕ Fin s) ⊕ Fin k) → ℝ :=
    Sym2.lift ⟨fun u v ↦
      augmentedSomborWeight ((connTwoCompJoinGraph t s k).degree u)
        ((connTwoCompJoinGraph t s k).degree v),
      fun _ _ ↦ augmentedSomborWeight_comm _ _⟩
  have hS1 : ∑ e ∈ E₁, f e = ((t.choose 2 : ℕ) : ℝ) *
      Real.sqrt (augmentedSomborRatio ((t : ℝ) + (k : ℝ) - 1) ((t : ℝ) + (k : ℝ) - 1)) := by
    rw [Finset.sum_map, Finset.sum_congr rfl (g := fun _ ↦
        Real.sqrt (augmentedSomborRatio ((t : ℝ) + (k : ℝ) - 1) ((t : ℝ) + (k : ℝ) - 1)))
      fun e _ ↦ by
        induction e using Sym2.ind
        simp [f, emb₁, sym2MapInj, degree_connTwoCompJoinGraph_inl_inl,
          augmentedSomborWeight_def, hcast_t],
      Finset.sum_const, nsmul_eq_mul, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have hS2 : ∑ e ∈ E₂, f e = ((s.choose 2 : ℕ) : ℝ) *
      Real.sqrt (augmentedSomborRatio ((s : ℝ) + (k : ℝ) - 1) ((s : ℝ) + (k : ℝ) - 1)) := by
    rw [Finset.sum_map, Finset.sum_congr rfl (g := fun _ ↦
        Real.sqrt (augmentedSomborRatio ((s : ℝ) + (k : ℝ) - 1) ((s : ℝ) + (k : ℝ) - 1)))
      fun e _ ↦ by
        induction e using Sym2.ind
        simp [f, emb₂, sym2MapInj, degree_connTwoCompJoinGraph_inl_inr,
          augmentedSomborWeight_def, hcast_s],
      Finset.sum_const, nsmul_eq_mul, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have hS3 : ∑ e ∈ E₃, f e = ((k.choose 2 : ℕ) : ℝ) *
      Real.sqrt (augmentedSomborRatio ((t : ℝ) + (s : ℝ) + (k : ℝ) - 1)
        ((t : ℝ) + (s : ℝ) + (k : ℝ) - 1)) := by
    rw [Finset.sum_map, Finset.sum_congr rfl (g := fun _ ↦
        Real.sqrt (augmentedSomborRatio ((t : ℝ) + (s : ℝ) + (k : ℝ) - 1)
          ((t : ℝ) + (s : ℝ) + (k : ℝ) - 1)))
      fun e _ ↦ by
        induction e using Sym2.ind
        simp [f, emb₃, sym2MapInj, degree_connTwoCompJoinGraph_inr,
          augmentedSomborWeight_def, hcast_n],
      Finset.sum_const, nsmul_eq_mul, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have hS4 : ∑ e ∈ E₄, f e = (k : ℝ) * (t : ℝ) *
      Real.sqrt (augmentedSomborRatio ((t : ℝ) + (s : ℝ) + (k : ℝ) - 1)
        ((t : ℝ) + (k : ℝ) - 1)) := by
    rw [Finset.sum_map, Finset.sum_congr rfl (g := fun _ ↦
        Real.sqrt (augmentedSomborRatio ((t : ℝ) + (s : ℝ) + (k : ℝ) - 1)
          ((t : ℝ) + (k : ℝ) - 1)))
      fun ⟨u, v⟩ _ ↦ by
        change augmentedSomborWeight ((connTwoCompJoinGraph t s k).degree (.inl (.inl u)))
            ((connTwoCompJoinGraph t s k).degree (.inr v)) = _
        rw [degree_connTwoCompJoinGraph_inl_inl, degree_connTwoCompJoinGraph_inr,
          augmentedSomborWeight_def, hcast_t, hcast_n, augmentedSomborRatio_comm],
      Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
    ring
  have hS5 : ∑ e ∈ E₅, f e = (k : ℝ) * (s : ℝ) *
      Real.sqrt (augmentedSomborRatio ((t : ℝ) + (s : ℝ) + (k : ℝ) - 1)
        ((s : ℝ) + (k : ℝ) - 1)) := by
    rw [Finset.sum_map, Finset.sum_congr rfl (g := fun _ ↦
        Real.sqrt (augmentedSomborRatio ((t : ℝ) + (s : ℝ) + (k : ℝ) - 1)
          ((s : ℝ) + (k : ℝ) - 1)))
      fun ⟨u, v⟩ _ ↦ by
        change augmentedSomborWeight ((connTwoCompJoinGraph t s k).degree (.inl (.inr u)))
            ((connTwoCompJoinGraph t s k).degree (.inr v)) = _
        rw [degree_connTwoCompJoinGraph_inl_inr, degree_connTwoCompJoinGraph_inr,
          augmentedSomborWeight_def, hcast_s, hcast_n, augmentedSomborRatio_comm],
      Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
    ring
  have hn3 : 3 ≤ t + s + k := Nat.le_of_lt (Nat.lt_of_lt_of_le (by omega) hsum)
  rw [augmentedSomborIndex_eq_sum_edgeFinset]
  change ∑ e ∈ (connTwoCompJoinGraph t s k).edgeFinset, f e = _
  rw [hedge, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_union hdisj3,
    Finset.sum_union hdisj45, hS1, hS2, hS3, hS4, hS5]
  ring

/-- The connectivity-extremal join graph $(K_1 \cup K_{n - k - 1}) \vee K_k$ on
`(Fin 1 ⊕ Fin (n - k - 1)) ⊕ Fin k`. -/
@[expose] def connMaxAsoGraph (n k : ℕ) : SimpleGraph ((Fin 1 ⊕ Fin (n - k - 1)) ⊕ Fin k) :=
  connTwoCompJoinGraph 1 (n - k - 1) k

/-- Definitional unfolding of `Papers.arxiv_2512_00618.connMaxAsoGraph`. -/
theorem connMaxAsoGraph_def (n k : ℕ) :
    connMaxAsoGraph n k = connTwoCompJoinGraph 1 (n - k - 1) k := rfl

/-- Decidability of adjacency in `Papers.arxiv_2512_00618.connMaxAsoGraph`. -/
instance instDecidableRelConnMaxAsoGraphAdj (n k : ℕ) :
    DecidableRel (connMaxAsoGraph n k).Adj :=
  instDecidableRelConnTwoCompJoinGraphAdj 1 (n - k - 1) k

/-- `Papers.arxiv_2512_00618.connMaxAsoGraph n k` is connected whenever `1 ≤ k`. -/
theorem connected_connMaxAsoGraph {n k : ℕ} (hk : 1 ≤ k) :
    (connMaxAsoGraph n k).Connected :=
  connected_connTwoCompJoinGraph hk

private lemma isVertexConnected_connMaxAsoGraph {n k : ℕ} (hn : 4 ≤ n) (hk2 : k ≤ n - 2) :
    (connMaxAsoGraph n k).IsVertexConnected k := by
  rw [isVertexConnected_iff]
  have hn_eq : 1 + (n - k - 1) + k = n := by omega
  have hk_lt : k + 1 ≤ n := by omega
  refine ⟨?_, fun s hs ↦ ?_⟩
  · rw [ENat.card_eq_coe_fintype_card, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin, hn_eq]
    exact_mod_cast hk_lt
  · obtain ⟨j₀, hj₀⟩ :
        ∃ j : Fin k, (Sum.inr j : (Fin 1 ⊕ Fin (n - k - 1)) ⊕ Fin k) ∉ s := by
      by_contra h
      push Not at h
      let S : Finset ((Fin 1 ⊕ Fin (n - k - 1)) ⊕ Fin k) := Finset.univ.image Sum.inr
      have hsub : (S : Set ((Fin 1 ⊕ Fin (n - k - 1)) ⊕ Fin k)) ⊆ s := by
        rintro _ hx
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨j, -, rfl⟩
        exact h j
      have hcardS : S.card = k := by
        rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
      have hcard : (S.card : ℕ∞) ≤ s.encard := by
        rw [← Set.encard_coe_eq_coe_finsetCard]
        exact Set.encard_le_encard hsub
      rw [hcardS] at hcard
      exact (lt_irrefl _ (hs.trans_le hcard)).elim
    let c : ↑(sᶜ : Set ((Fin 1 ⊕ Fin (n - k - 1)) ⊕ Fin k)) := ⟨.inr j₀, hj₀⟩
    have hreach_c : ∀ x : ↑(sᶜ : Set ((Fin 1 ⊕ Fin (n - k - 1)) ⊕ Fin k)),
        ((connMaxAsoGraph n k).induce sᶜ).Reachable x c := by
      intro ⟨x, _⟩
      rcases x with u | j
      · exact (induce_adj.mpr (connTwoCompJoinGraph_adj_inl_right u j₀)).reachable
      · rcases eq_or_ne j j₀ with rfl | hne
        · exact Reachable.rfl
        · exact (induce_adj.mpr (connTwoCompJoinGraph_adj_inr.mpr hne)).reachable
    intro x y
    exact (hreach_c x).trans (hreach_c y).symm

private lemma edgeConnectivity_le_connMaxAsoGraph {n k : ℕ} (hk1 : 1 ≤ k) :
    (connMaxAsoGraph n k).edgeConnectivity ≤ k := by
  let _ : Nonempty ((Fin 1 ⊕ Fin (n - k - 1)) ⊕ Fin k) := ⟨.inl (.inl 0)⟩
  let _ : Nontrivial ((Fin 1 ⊕ Fin (n - k - 1)) ⊕ Fin k) :=
    ⟨⟨.inl (.inl 0), .inr ⟨0, hk1⟩, by simp⟩⟩
  calc (connMaxAsoGraph n k).edgeConnectivity
      ≤ ((connMaxAsoGraph n k).degree (.inl (.inl 0)) : ℕ∞) := edgeConnectivity_le_degree _
    _ = k := by
        change ((connTwoCompJoinGraph 1 (n - k - 1) k).degree (.inl (.inl 0)) : ℕ∞) = k
        rw [degree_connTwoCompJoinGraph_inl_inl]
        simp

/-- For `4 ≤ n` and `1 ≤ k ≤ n - 2`, `connMaxAsoGraph n k` has vertex connectivity `k`. -/
theorem vertexConnectivity_connMaxAsoGraph {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k)
    (hk2 : k ≤ n - 2) :
    (connMaxAsoGraph n k).vertexConnectivity = k := by
  let _ : Nonempty ((Fin 1 ⊕ Fin (n - k - 1)) ⊕ Fin k) := ⟨.inl (.inl 0)⟩
  have hge : (k : ℕ∞) ≤ (connMaxAsoGraph n k).vertexConnectivity :=
    (isVertexConnected_iff_le_vertexConnectivity k).mp (isVertexConnected_connMaxAsoGraph hn hk2)
  have hle : (connMaxAsoGraph n k).vertexConnectivity ≤ k :=
    vertexConnectivity_le_edgeConnectivity.trans (edgeConnectivity_le_connMaxAsoGraph hk1)
  exact le_antisymm hle hge

/-- For `4 ≤ n` and `1 ≤ k ≤ n - 2`, `connMaxAsoGraph n k` has edge connectivity `k`. -/
theorem edgeConnectivity_connMaxAsoGraph {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k)
    (hk2 : k ≤ n - 2) :
    (connMaxAsoGraph n k).edgeConnectivity = k := by
  have hge : (k : ℕ∞) ≤ (connMaxAsoGraph n k).edgeConnectivity :=
    (vertexConnectivity_connMaxAsoGraph hn hk1 hk2).symm.trans_le
      vertexConnectivity_le_edgeConnectivity
  exact le_antisymm (edgeConnectivity_le_connMaxAsoGraph hk1) hge

end TwoCompJoin

/-! ### 2. Upper-Bound Expressions and Exact Evaluations -/

section UpperBounds

/-- The discrete extremal ASO upper bound as a function of order `n` and connectivity `k`. -/
@[expose] noncomputable def connAsoUpperBound (n k : ℕ) : ℝ :=
  (k : ℝ) * Real.sqrt ((((n : ℝ) - 1) ^ 2 + (k : ℝ) ^ 2) / ((n : ℝ) + (k : ℝ) - 3)) +
    ((k.choose 2 : ℕ) : ℝ) * Real.sqrt ((n : ℝ) + 1 / ((n : ℝ) - 2)) +
    (k : ℝ) * ((n - k - 1 : ℕ) : ℝ) *
      Real.sqrt ((n : ℝ) - 1 / 2 + 5 / (2 * (2 * (n : ℝ) - 5))) +
    (((n - k - 1).choose 2 : ℕ) : ℝ) * Real.sqrt ((n : ℝ) - 1 + 1 / ((n : ℝ) - 3))

/-- Definitional unfolding of `Papers.arxiv_2512_00618.connAsoUpperBound`. -/
theorem connAsoUpperBound_def (n k : ℕ) :
    connAsoUpperBound n k =
      (k : ℝ) * Real.sqrt ((((n : ℝ) - 1) ^ 2 + (k : ℝ) ^ 2) / ((n : ℝ) + (k : ℝ) - 3)) +
        ((k.choose 2 : ℕ) : ℝ) * Real.sqrt ((n : ℝ) + 1 / ((n : ℝ) - 2)) +
        (k : ℝ) * ((n - k - 1 : ℕ) : ℝ) *
          Real.sqrt ((n : ℝ) - 1 / 2 + 5 / (2 * (2 * (n : ℝ) - 5))) +
        (((n - k - 1).choose 2 : ℕ) : ℝ) * Real.sqrt ((n : ℝ) - 1 + 1 / ((n : ℝ) - 3)) := rfl

/-- Real-variable extension $g(x)$ of `Papers.arxiv_2512_00618.connAsoUpperBound`. -/
@[expose] noncomputable def connAsoRealBound (n : ℕ) (x : ℝ) : ℝ :=
  x * Real.sqrt ((((n : ℝ) - 1) ^ 2 + x ^ 2) / ((n : ℝ) + x - 3)) +
    x * (x - 1) / 2 * Real.sqrt ((n : ℝ) + 1 / ((n : ℝ) - 2)) +
    x * ((n : ℝ) - x - 1) * Real.sqrt ((n : ℝ) - 1 / 2 + 5 / (2 * (2 * (n : ℝ) - 5))) +
    ((n : ℝ) - x - 1) * ((n : ℝ) - x - 2) / 2 * Real.sqrt ((n : ℝ) - 1 + 1 / ((n : ℝ) - 3))

/-- Definitional unfolding of `Papers.arxiv_2512_00618.connAsoRealBound`. -/
theorem connAsoRealBound_def (n : ℕ) (x : ℝ) :
    connAsoRealBound n x =
      x * Real.sqrt ((((n : ℝ) - 1) ^ 2 + x ^ 2) / ((n : ℝ) + x - 3)) +
        x * (x - 1) / 2 * Real.sqrt ((n : ℝ) + 1 / ((n : ℝ) - 2)) +
        x * ((n : ℝ) - x - 1) * Real.sqrt ((n : ℝ) - 1 / 2 + 5 / (2 * (2 * (n : ℝ) - 5))) +
        ((n : ℝ) - x - 1) * ((n : ℝ) - x - 2) / 2 * Real.sqrt ((n : ℝ) - 1 + 1 / ((n : ℝ) - 3)) :=
  rfl

private lemma two_mul_choose_two_local (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd

private lemma cast_choose_two (m : ℕ) :
    ((m.choose 2 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  cases m with
  | zero => simp
  | succ m =>
    have h2 : 2 * (m + 1).choose 2 = (m + 1) * m := by
      simpa using two_mul_choose_two_local (m + 1)
    have h2R : (2 : ℝ) * (((m + 1).choose 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * ((m : ℕ) : ℝ) := by
      exact_mod_cast h2
    have hm : ((m : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) - 1 := by push_cast; ring
    rw [hm] at h2R
    linarith

/-- Agreement of `connAsoUpperBound n k` and `connAsoRealBound n k` for `k ≤ n - 1`. -/
theorem connAsoUpperBound_eq_connAsoRealBound {n k : ℕ} (hk : k ≤ n - 1) :
    connAsoUpperBound n k = connAsoRealBound n k := by
  rw [connAsoUpperBound_def, connAsoRealBound_def, cast_choose_two k, cast_choose_two (n - k - 1)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hk0 : k = 0 := by omega
    subst hk0
    have hsqrt : Real.sqrt ((-1 : ℝ) + 1 / (-3)) = 0 := Real.sqrt_eq_zero_of_nonpos (by norm_num)
    simp only [Nat.cast_zero, zero_sub, zero_mul, sub_zero, zero_div, add_zero, zero_add]
    rw [hsqrt]
    ring
  · have hcast : ((n - k - 1 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast]
    ring

/-- Exact `SimpleGraph.augmentedSomborIndex` of `Papers.arxiv_2512_00618.connMaxAsoGraph n k` for
`4 ≤ n` and `1 ≤ k ≤ n - 2`. -/
theorem augmentedSomborIndex_connMaxAsoGraph {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k)
    (hk2 : k ≤ n - 2) :
    augmentedSomborIndex (connMaxAsoGraph n k) = connAsoUpperBound n k := by
  have hs1 : 1 ≤ n - k - 1 := by omega
  have hsum : 4 ≤ 1 + (n - k - 1) + k := by omega
  change augmentedSomborIndex (connTwoCompJoinGraph 1 (n - k - 1) k) = connAsoUpperBound n k
  rw [augmentedSomborIndex_connTwoCompJoinGraph hk1 (by omega) hs1 hsum, connAsoUpperBound_def]
  have hcast_s : ((n - k - 1 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have h1sk : (1 : ℝ) + ((n - k - 1 : ℕ) : ℝ) + (k : ℝ) - 1 = (n : ℝ) - 1 := by
    rw [hcast_s]; ring
  have hsk : ((n - k - 1 : ℕ) : ℝ) + (k : ℝ) - 1 = (n : ℝ) - 2 := by
    rw [hcast_s]; ring
  have h1k : (1 : ℝ) + (k : ℝ) - 1 = (k : ℝ) := by ring
  have hchoose1 : (1 : ℕ).choose 2 = 0 := by decide
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h_self1 : augmentedSomborRatio ((n : ℝ) - 1) ((n : ℝ) - 1) = (n : ℝ) + 1 / ((n : ℝ) - 2) :=
    augmentedSomborRatio_sub_one_self (by linarith)
  have h_self2 : augmentedSomborRatio ((n : ℝ) - 2) ((n : ℝ) - 2) =
      (n : ℝ) - 1 + 1 / ((n : ℝ) - 3) :=
    augmentedSomborRatio_sub_two_self (by linarith)
  have h_sub12 : augmentedSomborRatio ((n : ℝ) - 1) ((n : ℝ) - 2) =
      (n : ℝ) - 1 / 2 + 5 / (2 * (2 * (n : ℝ) - 5)) :=
    augmentedSomborRatio_sub_one_sub_two (by linarith)
  have h_k : augmentedSomborRatio ((n : ℝ) - 1) (k : ℝ) =
      (((n : ℝ) - 1) ^ 2 + (k : ℝ) ^ 2) / ((n : ℝ) + (k : ℝ) - 3) := by
    rw [augmentedSomborRatio_def]; congr 1; ring
  simp only [Nat.cast_one]
  rw [h1sk, hsk, h1k, hchoose1, h_self1, h_self2, h_sub12, h_k]
  simp only [Nat.cast_zero, zero_mul, mul_one]
  ring

/-- Exact `SimpleGraph.augmentedSomborIndex` of the complete graph $K_n$ matched to
`Papers.arxiv_2512_00618.connAsoUpperBound n (n - 1)` for `4 ≤ n`. -/
theorem augmentedSomborIndex_top_eq_connAsoUpperBound {n : ℕ} (hn : 4 ≤ n) :
    augmentedSomborIndex (⊤ : SimpleGraph (Fin n)) = connAsoUpperBound n (n - 1) := by
  rw [augmentedSomborIndex_top (by simpa using (by omega : 3 ≤ n)), Fintype.card_fin,
    connAsoUpperBound_def]
  have hzero : n - (n - 1) - 1 = 0 := by omega
  have hchoose0 : (0 : ℕ).choose 2 = 0 := by decide
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden1 : (n : ℝ) + ((n : ℝ) - 1) - 3 ≠ 0 := by linarith
  have hden2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have hrat : ((((n : ℝ) - 1) ^ 2 + ((n : ℝ) - 1) ^ 2) / ((n : ℝ) + ((n : ℝ) - 1) - 3)) =
      (n : ℝ) + 1 / ((n : ℝ) - 2) := by
    rw [div_eq_iff hden1, add_mul, ← mul_div_cancel_right₀ ((n : ℝ) * _) hden2,
      div_mul_eq_mul_div, ← add_div, eq_div_iff hden2]
    ring
  have hpascal : ((n - 1 : ℕ) : ℝ) + (((n - 1).choose 2 : ℕ) : ℝ) = ((n.choose 2 : ℕ) : ℝ) := by
    have hnat : n - 1 + (n - 1).choose 2 = n.choose 2 := by
      cases n with
      | zero => omega
      | succ m =>
        simpa [Nat.choose_one_right, add_comm] using (Nat.choose_succ_succ m 1).symm
    exact_mod_cast hnat
  rw [hzero, hchoose0, hcast, hrat]
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
  rw [← hcast, ← add_mul, hpascal]

end UpperBounds

end Papers.arxiv_2512_00618
