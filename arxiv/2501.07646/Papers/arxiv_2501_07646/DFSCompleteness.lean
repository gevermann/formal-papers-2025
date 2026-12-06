module

/- Source paper attribution (adapted work):
   Adapted from: Manisha Garg and Igor Mineyev,
   "On zero-divisors and units in group rings of torsion-free CAT(0) groups",
   arXiv:2501.07646 (v2, 2025-09-08), https://arxiv.org/abs/2501.07646v2.
   Copyright (c) 2025 Manisha Garg and Igor Mineyev, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0, Section 5). Modifications: AI-generated Lean 4
   formalization adapted from the source preprint; no endorsement by the
   original authors is implied.
-/

public import Papers.arxiv_2501_07646.DecreasingConditions
public import Papers.arxiv_2501_07646.SearchDAG

/-!
# DFS Traversal, Completeness, and Non-Uniqueness

Formalization of finite-depth DFS traversal (`dfsSearchAux`, `dfsSearchOutputs`) on the search DAG,
equivalence with root reachability (`mem_dfsSearchOutputs_iff_reachable`), completeness up to
subpartition isomorphism for all valid `2`-cell and even-or-odd product structures
(`dfsSearchOutputs_complete`, `dfsSearchOutputs_complete_twoCellSubstructure`,
`dfsSearchOutputs_complete_evenOrOdd`), and a concrete
`Fin 3 × Fin 3` witness of duplicate isomorphic outputs
(`exists_ne_mem_dfsSearchOutputs_subpartitionIso`), following Section 3.4 of Manisha Garg and Igor
Mineyev, *"On zero-divisors and units in group rings of torsion-free CAT(0) groups"*,
`arXiv:2501.07646v2` under standard Lean axioms.

## Main declarations

- **Reusable graph and finset helpers**:
  `Papers.arxiv_2501_07646.mem_finsetCongr_iff`,
  `Papers.arxiv_2501_07646.egirth_eq_top_of_deg_le_one`.
- **DFS traversal and completeness**:
  `Papers.arxiv_2501_07646.dfsSearchAux`,
  `Papers.arxiv_2501_07646.dfsSearchOutputs`,
  `Papers.arxiv_2501_07646.mem_dfsSearchOutputs_iff_reachable`,
  `Papers.arxiv_2501_07646.mem_dfsSearchOutputs`,
  `Papers.arxiv_2501_07646.dfsSearchOutputs_complete`,
  `Papers.arxiv_2501_07646.dfsSearchOutputs_complete_twoCellSubstructure`,
  `Papers.arxiv_2501_07646.dfsSearchOutputs_complete_evenOrOdd`,
  `Papers.arxiv_2501_07646.exists_ne_mem_dfsSearchOutputs_subpartitionIso`.

## Source correspondence

- `main.tex` (`arXiv:2501.07646v2`):
  - Section 3.4 (Algorithm 1, Theorem 39, lines 1255--1316):
    `dfsSearchAux`, `dfsSearchOutputs`, `mem_dfsSearchOutputs_iff_reachable`,
    `dfsSearchOutputs_complete`, `dfsSearchOutputs_complete_twoCellSubstructure`,
    `dfsSearchOutputs_complete_evenOrOdd`, `exists_ne_mem_dfsSearchOutputs_subpartitionIso`.
-/

public section

open scoped ENNReal Sym2

namespace Papers.arxiv_2501_07646

open SimpleGraph

/-- Membership characterization for `Equiv.finsetCongr`. -/
lemma mem_finsetCongr_iff {α β : Type*} (e : α ≃ β) {s : Finset α} {y : β} :
    y ∈ e.finsetCongr s ↔ e.symm y ∈ s := by
  rw [Equiv.finsetCongr_apply, Finset.mem_map]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx,
    fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩

private lemma exists_two_ne_adj_mem_support_of_isCycle {V : Type*} {G : SimpleGraph V}
    {x : V} {c : G.Walk x x} (hc : c.IsCycle) {u : V} (hu : u ∈ c.support) :
    ∃ w₁ ∈ c.support, ∃ w₂ ∈ c.support, w₁ ≠ w₂ ∧ G.Adj u w₁ ∧ G.Adj u w₂ := by
  classical
  let c' := c.rotate u hu
  have hc' : c'.IsCycle := hc.rotate hu
  have hlen3 := hc'.three_le_length
  have hadj1 : G.Adj u (c'.getVert 1) := by simpa using c'.adj_getVert_succ (i := 0) (by omega)
  have hadj2 : G.Adj u (c'.getVert (c'.length - 1)) := by
    have h := (c'.adj_getVert_succ (i := c'.length - 1) (by omega)).symm
    have he : c'.length - 1 + 1 = c'.length := by omega
    rwa [he, c'.getVert_length] at h
  have hne : c'.getVert 1 ≠ c'.getVert (c'.length - 1) := fun h ↦ by
    have := hc'.getVert_injOn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h; omega
  exact ⟨_, (Walk.mem_support_rotate_iff c u hu).mp (c'.getVert_mem_support 1),
    _, (Walk.mem_support_rotate_iff c u hu).mp (c'.getVert_mem_support (c'.length - 1)),
    hne, hadj1, hadj2⟩

/-- A simple graph in which every vertex has at most one neighbor has infinite girth. -/
lemma egirth_eq_top_of_deg_le_one {V : Type*} {G : SimpleGraph V}
    (huniq : ∀ u w₁ w₂ : V, G.Adj u w₁ → G.Adj u w₂ → w₁ = w₂) : G.egirth = ⊤ := by
  rw [egirth_eq_top]; intro x c hc
  obtain ⟨w₁, _, w₂, _, hne, h1, h2⟩ :=
    exists_two_ne_adj_mem_support_of_isCycle hc c.start_mem_support
  exact hne (huniq x w₁ w₂ h1 h2)

section DFSTraversal

/-- Bounded-depth DFS traversal on `searchDAG m n` starting from `u` with depth budget `d`. -/
noncomputable def dfsSearchAux {m n : ℕ} :
    ℕ → SearchDAGVertex m n → Finset (SearchDAGVertex m n)
  | 0, u => {u}
  | d + 1, u => insert u ((searchDAGChildren u).biUnion (dfsSearchAux d))

/-- Base case of `dfsSearchAux` at depth `0`. -/
lemma dfsSearchAux_zero {m n : ℕ} (u : SearchDAGVertex m n) :
    dfsSearchAux 0 u = {u} := by rfl

/-- Step case of `dfsSearchAux` at depth `d + 1`. -/
lemma dfsSearchAux_succ {m n : ℕ} (d : ℕ) (u : SearchDAGVertex m n) :
    dfsSearchAux (d + 1) u = insert u ((searchDAGChildren u).biUnion (dfsSearchAux d)) := by rfl

/-- All vertices discovered by DFS on `searchDAG m n` from `searchDAGRoot m n` up to depth
`m * n / 2`. -/
noncomputable def dfsSearchOutputs (m n : ℕ) : Finset (SearchDAGVertex m n) :=
  dfsSearchAux (m * n / 2) (searchDAGRoot m n)

/-- Unfolding lemma for `dfsSearchOutputs`. -/
lemma dfsSearchOutputs_def (m n : ℕ) :
    dfsSearchOutputs m n = dfsSearchAux (m * n / 2) (searchDAGRoot m n) := by rfl

private lemma mem_dfsSearchAux_self {m n : ℕ} (d : ℕ) (u : SearchDAGVertex m n) :
    u ∈ dfsSearchAux d u := by cases d <;> simp [dfsSearchAux]

private lemma mem_dfsSearchAux_of_reflTransGen {m n : ℕ} {u v : SearchDAGVertex m n}
    (h : Relation.ReflTransGen (searchDAG m n).Adj u v) :
    ∀ d : ℕ, v.1.cells.card - u.1.cells.card ≤ d → v ∈ dfsSearchAux d u := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => intro d _; exact mem_dfsSearchAux_self d v
  | @head x y hxy hyz ih =>
    intro d hd
    have hsucc := card_cells_eq_succ_of_searchDAG_adj hxy
    have hle := card_cells_le_of_reflTransGen_searchDAG hyz
    rcases d with _ | d'
    · omega
    · rw [dfsSearchAux_succ, Finset.mem_insert, Finset.mem_biUnion]
      exact .inr ⟨y, mem_searchDAGChildren_iff.mpr hxy, ih d' (by omega)⟩

private lemma reflTransGen_of_mem_dfsSearchAux {m n : ℕ} :
    ∀ {d : ℕ} {u v : SearchDAGVertex m n},
      v ∈ dfsSearchAux d u → Relation.ReflTransGen (searchDAG m n).Adj u v
  | 0, u, v, hv => by
    rw [dfsSearchAux_zero, Finset.mem_singleton] at hv; subst hv; exact Relation.ReflTransGen.refl
  | d + 1, u, v, hv => by
    classical
    rw [dfsSearchAux_succ, Finset.mem_insert, Finset.mem_biUnion] at hv
    rcases hv with rfl | ⟨w, hw, hv'⟩
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.head (mem_searchDAGChildren_iff.mp hw)
        (reflTransGen_of_mem_dfsSearchAux hv')

/-- A vertex `v` belongs to `dfsSearchOutputs m n` iff it is reachable from `searchDAGRoot m n`
in `searchDAG m n`. -/
theorem mem_dfsSearchOutputs_iff_reachable {m n : ℕ} (v : SearchDAGVertex m n) :
    v ∈ dfsSearchOutputs m n ↔
      Relation.ReflTransGen (searchDAG m n).Adj (searchDAGRoot m n) v := by
  refine ⟨reflTransGen_of_mem_dfsSearchAux, fun h ↦ mem_dfsSearchAux_of_reflTransGen h _ ?_⟩
  have hle := ProductSubstructure.two_mul_card_cells_le_of_isEven
    (ProductSubstructure.isEven_of_isSequentiallyLeftAligned
      (ProductSubstructure.isValidLeftAligned_iff.mp v.2).2)
  rw [searchDAGRoot_val, ProductSubstructure.cells_bot, Finset.card_empty, Nat.sub_zero]; omega

/-- Every vertex of `searchDAG m n` is output by `dfsSearchOutputs m n`. -/
theorem mem_dfsSearchOutputs {m n : ℕ} (v : SearchDAGVertex m n) :
    v ∈ dfsSearchOutputs m n :=
  (mem_dfsSearchOutputs_iff_reachable v).mpr (searchDAG_reachable_from_root v)

private def eraseCell {m n : ℕ} (P : ProductSubstructure (Fin m) (Fin n))
    (C : Finset (Fin m × Fin n)) : ProductSubstructure (Fin m) (Fin n) where
  cells := P.cells.erase C
  pairwiseDisjoint := P.pairwiseDisjoint.subset (Finset.erase_subset C P.cells)
  nonempty_of_mem _ hX := P.nonempty_of_mem (Finset.mem_of_mem_erase hX)
  disjointVertex _ hX := P.disjointVertex (Finset.mem_of_mem_erase hX)

private lemma disjoint_eraseCell {m n : ℕ} {P : ProductSubstructure (Fin m) (Fin n)}
    {C : Finset (Fin m × Fin n)} (hC : C ∈ P.cells) :
    ∀ D ∈ (eraseCell P C).cells, Disjoint C D := fun D hD ↦ by
  rcases Finset.mem_erase.mp hD with ⟨hne, hD'⟩
  exact P.pairwiseDisjoint hC hD' hne.symm

private lemma addTwoCell_eraseCell {m n : ℕ} {P : ProductSubstructure (Fin m) (Fin n)}
    {C : Finset (Fin m × Fin n)} (hC : C ∈ P.cells) (h2 : IsKCell 2 C) :
    (eraseCell P C).addTwoCell C (disjoint_eraseCell hC) h2 = P := by
  ext X; rw [ProductSubstructure.mem_cells_addTwoCell_iff]
  change X = C ∨ X ∈ P.cells.erase C ↔ X ∈ P.cells
  exact ⟨fun h ↦ h.elim (fun heq ↦ heq ▸ hC) Finset.mem_of_mem_erase,
    fun hX ↦ by by_cases hXC : X = C; exacts [.inl hXC, .inr (Finset.mem_erase.mpr ⟨hXC, hX⟩)]⟩

private lemma exists_isValidLeftAligned_subpartitionIso_of_isEven {m n : ℕ} :
    ∀ (k : ℕ) (P : ProductSubstructure (Fin m) (Fin n)),
      P.cells.card = k → P.IsValid → P.IsEven →
      ∃ Q : ProductSubstructure (Fin m) (Fin n), Q.IsValidLeftAligned ∧ P.SubpartitionIso Q
  | 0, P, hcard, _, _ => by
    have hbot : P = ⊥ := ProductSubstructure.ext (Finset.card_eq_zero.mp hcard); subst hbot
    exact ⟨⊥, ProductSubstructure.isValidLeftAligned_bot,
      ProductSubstructure.SubpartitionIso.refl ⊥⟩
  | k + 1, P, hcard, hval, heven => by
    obtain ⟨C, hC⟩ := Finset.card_pos.mp (by omega : 0 < P.cells.card)
    let P₀ := eraseCell P C
    have hP₀_card : P₀.cells.card = k := by
      have hce := Finset.card_erase_add_one hC
      change P₀.cells.card + 1 = P.cells.card at hce; omega
    have h2 : IsKCell 2 C := ⟨P.disjointVertex hC, heven C hC⟩
    have hP_eq : P₀.addTwoCell C (disjoint_eraseCell hC) h2 = P := addTwoCell_eraseCell hC h2
    obtain ⟨Q₀, hQ₀, hiso₀⟩ := exists_isValidLeftAligned_subpartitionIso_of_isEven k P₀ hP₀_card
      (hval.mono (Finset.erase_subset C P.cells)) (heven.mono (Finset.erase_subset C P.cells))
    rw [ProductSubstructure.subpartitionIso_iff] at hiso₀
    obtain ⟨σ, τ, hQ₀_eq⟩ := hiso₀
    let C₁ : Finset (Fin m × Fin n) := (σ.prodCongr τ).finsetCongr C
    have h2₁ : IsKCell 2 C₁ := isKCell_finsetCongr σ τ h2
    have hdisj₁ : ∀ D ∈ Q₀.cells, Disjoint C₁ D := fun D hD ↦ by
      rw [hQ₀_eq, ProductSubstructure.mem_cells_mapEquiv_iff] at hD
      rw [Finset.disjoint_left]; intro p hpC₁ hpD; rw [mem_finsetCongr_iff] at hpC₁
      refine Finset.disjoint_left.mp (disjoint_eraseCell hC _ hD) hpC₁ ?_
      have heq : (σ.symm.prodCongr τ.symm).symm ((σ.prodCongr τ).symm p) = p :=
        Prod.ext (σ.apply_symm_apply p.1) (τ.apply_symm_apply p.2)
      rwa [mem_finsetCongr_iff, heq]
    let Q₁ := Q₀.addTwoCell C₁ hdisj₁ h2₁
    have hP_iso_Q₁ : P.SubpartitionIso Q₁ := by
      rw [ProductSubstructure.subpartitionIso_iff]
      refine ⟨σ, τ, ProductSubstructure.ext (Finset.ext fun X ↦ ?_)⟩
      rw [ProductSubstructure.mem_cells_addTwoCell_iff, ProductSubstructure.mem_cells_mapEquiv_iff,
        ← hP_eq, ProductSubstructure.mem_cells_addTwoCell_iff, hQ₀_eq,
        ProductSubstructure.mem_cells_mapEquiv_iff]
      refine or_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩ Iff.rfl
      · subst h; ext ⟨a, b⟩; simp only [C₁, mem_finsetCongr_iff]; simp
      · dsimp only [C₁]; rw [← h]; ext ⟨a, b⟩; simp
    have hQ₁_val : Q₁.IsValid := hP_iso_Q₁.isValid_iff.mp hval
    let C' := Q₀.leftAlignCell C₁ h2₁
    let Q := Q₀.addTwoCell C' (Q₀.disjoint_leftAlignCell hdisj₁ h2₁) (Q₀.isKCell_leftAlignCell h2₁)
    have hQ_val : Q.IsValid := (Q₀.isValid_addTwoCell_leftAlignCell_iff C₁ hdisj₁ h2₁).mp hQ₁_val
    exact ⟨Q, ProductSubstructure.isValidLeftAligned_addTwoCell_leftAlignCell hQ₀ hdisj₁ h2₁ hQ_val,
      hP_iso_Q₁.trans (Q₀.subpartitionIso_addTwoCell_leftAlignCell C₁ hdisj₁ h2₁)⟩

/-- Completeness of DFS on the search DAG: every valid `2`-cell subpartition `P` on `Fin m × Fin n`
is isomorphic to some vertex output by `dfsSearchOutputs m n`. -/
theorem dfsSearchOutputs_complete {m n : ℕ} {P : ProductSubstructure (Fin m) (Fin n)}
    (hval : P.IsValid) (heven : P.IsEven) :
    ∃ v ∈ dfsSearchOutputs m n, P.SubpartitionIso v.1 := by
  obtain ⟨Q, hQ, hiso⟩ :=
    exists_isValidLeftAligned_subpartitionIso_of_isEven P.cells.card P rfl hval heven
  exact ⟨⟨Q, hQ⟩, mem_dfsSearchOutputs ⟨Q, hQ⟩, hiso⟩

/-- Completeness for arbitrary valid product structures: `P.twoCellSubstructure` is isomorphic
to some vertex output by `dfsSearchOutputs m n`. -/
theorem dfsSearchOutputs_complete_twoCellSubstructure {m n : ℕ}
    {P : ProductSubstructure (Fin m) (Fin n)} (hval : P.IsValid) :
    ∃ v ∈ dfsSearchOutputs m n, P.twoCellSubstructure.SubpartitionIso v.1 :=
  dfsSearchOutputs_complete (P.isValid_twoCellSubstructure_iff.mpr hval)
    P.isEven_twoCellSubstructure

/-- Completeness for even-or-odd valid product structures: `P.twoCellSubstructure` is isomorphic
to some vertex `v ∈ dfsSearchOutputs m n`, matching `P.cells.card` in the even case and
`P.cells.card - 1` (`v.1.cells.card + 1 = P.cells.card`) in the odd case. -/
theorem dfsSearchOutputs_complete_evenOrOdd {m n : ℕ} {P : ProductSubstructure (Fin m) (Fin n)}
    (heo : P.IsEvenOrOdd) (hval : P.IsValid) :
    ∃ v ∈ dfsSearchOutputs m n, P.twoCellSubstructure.SubpartitionIso v.1 ∧
      (P.IsEven ∧ v.1.cells.card = P.cells.card ∨
        P.IsOdd ∧ v.1.cells.card + 1 = P.cells.card) := by
  obtain ⟨v, hv, hiso⟩ := dfsSearchOutputs_complete_twoCellSubstructure hval
  refine ⟨v, hv, hiso, ?_⟩
  rcases P.isEvenOrOdd_iff.mp heo with heven | hodd
  · refine .inl ⟨heven, ?_⟩
    rw [← hiso.card_cells_eq, ProductSubstructure.twoCellSubstructure_eq_self_of_isEven heven]
  · refine .inr ⟨hodd, ?_⟩
    rw [← hiso.card_cells_eq]
    exact P.card_cells_twoCellSubstructure_add_one_of_isOdd hodd

private def nonUniqSub₁ : ProductSubstructure (Fin 3) (Fin 3) where
  cells := {{(0, 0), (1, 1)}, {(0, 2), (2, 1)}}
  pairwiseDisjoint X hX Y hY hne := by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hX hY
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;>
      first | exact (hne rfl).elim | decide
  nonempty_of_mem C hC := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl <;> simp
  disjointVertex C hC := by
    rw [isDisjointVertexCell_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl <;> decide

private def nonUniqSub₂ : ProductSubstructure (Fin 3) (Fin 3) where
  cells := {{(0, 0), (1, 1)}, {(1, 2), (2, 0)}}
  pairwiseDisjoint X hX Y hY hne := by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hX hY
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;>
      first | exact (hne rfl).elim | decide
  nonempty_of_mem C hC := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl <;> simp
  disjointVertex C hC := by
    rw [isDisjointVertexCell_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl <;> decide

private lemma undirHorizGraphA_nonUniqSub₁_iff (a a' : Fin 3) :
    nonUniqSub₁.undirHorizGraphA.Adj a a' ↔ s(a, a') = s(0, 1) ∨ s(a, a') = s(0, 2) := by
  constructor
  · rintro ⟨b, b', C, hC, _, h1, h2, hne⟩
    simp only [nonUniqSub₁, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl <;> revert a a' b b' h1 h2 hne <;> decide
  · have hm1 : ({(0, 0), (1, 1)} : Finset (Fin 3 × Fin 3)) ∈ nonUniqSub₁.cells := by
      simp [nonUniqSub₁]
    have hm2 : ({(0, 2), (2, 1)} : Finset (Fin 3 × Fin 3)) ∈ nonUniqSub₁.cells := by
      simp [nonUniqSub₁]
    rintro (h | h) <;> rw [Sym2.eq_iff] at h <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨0, 1, _, hm1, by decide, by simp, by simp, by decide⟩,
      ⟨1, 0, _, hm1, by decide, by simp, by simp, by decide⟩,
      ⟨2, 1, _, hm2, by decide, by simp, by simp, by decide⟩,
      ⟨1, 2, _, hm2, by decide, by simp, by simp, by decide⟩]

private lemma undirHorizGraphB_nonUniqSub₁_iff (b b' : Fin 3) :
    nonUniqSub₁.undirHorizGraphB.Adj b b' ↔ s(b, b') = s(0, 1) ∨ s(b, b') = s(1, 2) := by
  constructor
  · rintro ⟨a, a', C, hC, _, h1, h2, hne⟩
    simp only [nonUniqSub₁, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl <;> revert a a' b b' h1 h2 hne <;> decide
  · have hm1 : ({(0, 0), (1, 1)} : Finset (Fin 3 × Fin 3)) ∈ nonUniqSub₁.cells := by
      simp [nonUniqSub₁]
    have hm2 : ({(0, 2), (2, 1)} : Finset (Fin 3 × Fin 3)) ∈ nonUniqSub₁.cells := by
      simp [nonUniqSub₁]
    rintro (h | h) <;> rw [Sym2.eq_iff] at h <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨0, 1, _, hm1, by decide, by simp, by simp, by decide⟩,
      ⟨1, 0, _, hm1, by decide, by simp, by simp, by decide⟩,
      ⟨2, 0, _, hm2, by decide, by simp, by simp, by decide⟩,
      ⟨0, 2, _, hm2, by decide, by simp, by simp, by decide⟩]

private def nonUniqOrient₁ : nonUniqSub₁.Orientation where
  horizA := ⟨fun a a' ↦ (a = 0 ∧ a' = 1) ∨ (a = 0 ∧ a' = 2)⟩
  horizB := ⟨fun b b' ↦ (b = 0 ∧ b' = 1) ∨ (b = 2 ∧ b' = 1)⟩
  isOrientationA := by
    rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    refine ⟨?_, ?_⟩
    · ext x y; simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj]
      revert x y; decide
    · ext x y; simp only [Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj,
        undirHorizGraphA_nonUniqSub₁_iff, Sym2.eq_iff]
      revert x y; decide
  isOrientationB := by
    rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    refine ⟨?_, ?_⟩
    · ext x y; simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj]
      revert x y; decide
    · ext x y; simp only [Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj,
        undirHorizGraphB_nonUniqSub₁_iff, Sym2.eq_iff]
      revert x y; decide
  compat C hC _ a a' b b' h1 h2 hne := by
    simp only [nonUniqSub₁, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl <;> revert a a' b b' h1 h2 hne <;> decide

private def nonUniqColorBool : nonUniqSub₁.Color → Bool :=
  Quotient.lift (fun e ↦ match e with | Sum.inl ⟨x, _⟩ => decide (x = s(0, 1))
                                      | Sum.inr ⟨y, _⟩ => decide (y = s(0, 1)))
    fun _ _ h ↦ by
      induction h with
      | rel _ _ hr =>
        rw [ProductSubstructure.cellLinked_def] at hr
        rcases hr with ⟨a, a', b, b', C, hC, _, h1, h2, hne, rfl, rfl⟩ |
            ⟨a, a', b, b', C, hC, _, h1, h2, hne, rfl, rfl⟩ <;>
          · dsimp only; simp only [nonUniqSub₁, Finset.mem_insert, Finset.mem_singleton] at hC
            rcases hC with rfl | rfl <;> revert a a' b b' h1 h2 hne <;> decide
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private lemma isValid_nonUniqSub₁ : nonUniqSub₁.IsValid := by
  rw [ProductSubstructure.isValid_iff_exists_hasNoFold_and_hasTripleGirth]
  have hnf : nonUniqOrient₁.HasNoFold := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro a a₁ a₂ h1 h2 ha₁ ha₂ hcol
      have hb := congrArg nonUniqColorBool hcol
      change decide (s(a, a₁) = s(0, 1)) = decide (s(a, a₂) = s(0, 1)) at hb
      clear h1 h2 hcol; dsimp only [nonUniqOrient₁] at ha₁ ha₂
      revert a a₁ a₂ ha₁ ha₂ hb; decide
    · rintro a a₁ a₂ h1 h2 ha₁ ha₂ hcol
      have hb := congrArg nonUniqColorBool hcol
      change decide (s(a₁, a) = s(0, 1)) = decide (s(a₂, a) = s(0, 1)) at hb
      clear h1 h2 hcol; dsimp only [nonUniqOrient₁] at ha₁ ha₂
      revert a a₁ a₂ ha₁ ha₂ hb; decide
    · rintro b b₁ b₂ h1 h2 hb₁ hb₂ hcol
      have hb := congrArg nonUniqColorBool hcol
      change decide (s(b, b₁) = s(0, 1)) = decide (s(b, b₂) = s(0, 1)) at hb
      clear h1 h2 hcol; dsimp only [nonUniqOrient₁] at hb₁ hb₂
      revert b b₁ b₂ hb₁ hb₂ hb; decide
    · rintro b b₁ b₂ h1 h2 hb₁ hb₂ hcol
      have hb := congrArg nonUniqColorBool hcol
      change decide (s(b₁, b) = s(0, 1)) = decide (s(b₂, b) = s(0, 1)) at hb
      clear h1 h2 hcol; dsimp only [nonUniqOrient₁] at hb₁ hb₂
      revert b b₁ b₂ hb₁ hb₂ hb; decide
  refine ⟨nonUniqOrient₁, hnf, .inl ?_⟩
  rw [ProductSubstructure.Orientation.hasGirthPair_def, nonUniqOrient₁.ugirth_horizAB]
  have hegA : nonUniqSub₁.undirHorizGraphA.egirth = ⊤ :=
    egirth_eq_top_of_bipartite_unique _ (fun a ↦ decide (a = 0))
      (fun u v h ↦ by rw [undirHorizGraphA_nonUniqSub₁_iff, Sym2.eq_iff] at h; revert u v h; decide)
      (fun u w₁ w₂ hu h₁ h₂ ↦ by
        rw [undirHorizGraphA_nonUniqSub₁_iff, Sym2.eq_iff] at h₁ h₂
        revert u w₁ w₂ hu h₁ h₂; decide)
  have hegB : nonUniqSub₁.undirHorizGraphB.egirth = ⊤ :=
    egirth_eq_top_of_bipartite_unique _ (fun b ↦ decide (b = 1))
      (fun u v h ↦ by rw [undirHorizGraphB_nonUniqSub₁_iff, Sym2.eq_iff] at h; revert u v h; decide)
      (fun u w₁ w₂ hu h₁ h₂ ↦ by
        rw [undirHorizGraphB_nonUniqSub₁_iff, Sym2.eq_iff] at h₁ h₂
        revert u w₁ w₂ hu h₁ h₂; decide)
  have hegML : nonUniqOrient₁.middleLink.egirth = ⊤ := by
    rw [egirth_eq_top]; intro x c hc
    have hnot_deg1 {v : Fin 3 ⊕ Fin 3} (hv : v ≠ Sum.inl 0 ∧ v ≠ Sum.inr 1) :
        Sum.inl v ∉ c.support := fun hm ↦ by
      obtain ⟨w₁, _, w₂, _, hne, h₁, h₂⟩ := exists_two_ne_adj_mem_support_of_isCycle hc hm
      rcases w₁ with _ | ⟨c₁, d₁⟩; · exact h₁.elim
      rcases w₂ with _ | ⟨c₂, d₂⟩; · exact h₂.elim
      apply hne ∘ congrArg Sum.inr
      rcases v with a | b <;> cases d₁ <;> cases d₂ <;>
        simp only [ProductSubstructure.Orientation.middleLink_adj_inl_inr,
          ProductSubstructure.Orientation.middleAdj_inl_outDir,
          ProductSubstructure.Orientation.middleAdj_inl_inDir,
          ProductSubstructure.Orientation.middleAdj_inr_outDir,
          ProductSubstructure.Orientation.middleAdj_inr_inDir] at h₁ h₂ <;>
        · obtain ⟨x₁, _, hx₁, rfl⟩ := h₁; obtain ⟨x₂, _, hx₂, rfl⟩ := h₂
          dsimp only [nonUniqOrient₁] at hx₁ hx₂
          first
          | (exfalso; rcases hx₁ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact hv.1 rfl)
          | (exfalso; rcases hx₂ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact hv.1 rfl)
          | (exfalso; rcases hx₁ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hv.2 rfl)
          | (exfalso; rcases hx₂ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hv.2 rfl)
          | (rcases hx₁ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases hx₂ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl)
          | (rcases hx₁ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases hx₂ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    have hnot_mid (m : nonUniqSub₁.MiddleVert) : Sum.inr m ∉ c.support := fun hm ↦ by
      obtain ⟨w₁, hw₁, w₂, hw₂, hne, h₁, h₂⟩ := exists_two_ne_adj_mem_support_of_isCycle hc hm
      rcases w₁ with v₁ | _; swap; · exact h₁.elim
      rcases w₂ with v₂ | _; swap; · exact h₂.elim
      have hv1 : v₁ = Sum.inl 0 ∨ v₁ = Sum.inr 1 :=
        by_contra fun h ↦ hnot_deg1 ⟨fun e ↦ h (.inl e), fun e ↦ h (.inr e)⟩ hw₁
      have hv2 : v₂ = Sum.inl 0 ∨ v₂ = Sum.inr 1 :=
        by_contra fun h ↦ hnot_deg1 ⟨fun e ↦ h (.inl e), fun e ↦ h (.inr e)⟩ hw₂
      rcases m with ⟨col, _ | _⟩ <;>
        rcases hv1 with rfl | rfl <;> rcases hv2 with rfl | rfl <;> try exact hne rfl
      all_goals
        simp only [ProductSubstructure.Orientation.middleLink_adj_inr_inl,
          ProductSubstructure.Orientation.middleAdj_inl_inDir,
          ProductSubstructure.Orientation.middleAdj_inr_outDir] at h₁ h₂
        first
        | (obtain ⟨_, _, h, _⟩ := h₁; dsimp only [nonUniqOrient₁] at h
           rcases h with ⟨_, h'⟩ | ⟨_, h'⟩ <;> exact absurd h' (by decide))
        | (obtain ⟨_, _, h, _⟩ := h₂; dsimp only [nonUniqOrient₁] at h
           rcases h with ⟨_, h'⟩ | ⟨_, h'⟩ <;> exact absurd h' (by decide))
        | (obtain ⟨_, _, h, _⟩ := h₁; dsimp only [nonUniqOrient₁] at h
           rcases h with ⟨h', _⟩ | ⟨h', _⟩ <;> exact absurd h' (by decide))
        | (obtain ⟨_, _, h, _⟩ := h₂; dsimp only [nonUniqOrient₁] at h
           rcases h with ⟨h', _⟩ | ⟨h', _⟩ <;> exact absurd h' (by decide))
    obtain ⟨w₁, hw₁, _, _, _, h₁, _⟩ :=
      exists_two_ne_adj_mem_support_of_isCycle hc c.start_mem_support
    rcases x with vx | mx
    · rcases w₁ with vy | my; exacts [h₁.elim, hnot_mid my hw₁]
    · exact hnot_mid mx c.start_mem_support
  rw [hegA, hegB, halfGirth_def, hegML, ENat.toENNReal_top, ENNReal.top_div_of_ne_top (by simp)]
  simp

/-- Non-uniqueness on `Fin 3 × Fin 3`: `dfsSearchOutputs 3 3` contains two distinct vertices that
are isomorphic under `SubpartitionIso`. -/
theorem exists_ne_mem_dfsSearchOutputs_subpartitionIso :
    ∃ v₁ v₂ : SearchDAGVertex 3 3,
      v₁ ∈ dfsSearchOutputs 3 3 ∧ v₂ ∈ dfsSearchOutputs 3 3 ∧
      v₁ ≠ v₂ ∧ v₁.1.SubpartitionIso v₂.1 := by
  let C₁ : Finset (Fin 3 × Fin 3) := {(0, 0), (1, 1)}
  let C₂ : Finset (Fin 3 × Fin 3) := {(0, 2), (2, 1)}
  let C₂' : Finset (Fin 3 × Fin 3) := {(1, 2), (2, 0)}
  have h2_1 : IsKCell 2 C₁ := ⟨isDisjointVertexCell_pair (by decide) (by decide), by decide⟩
  have h2_2 : IsKCell 2 C₂ := ⟨isDisjointVertexCell_pair (by decide) (by decide), by decide⟩
  have h2_2' : IsKCell 2 C₂' := ⟨isDisjointVertexCell_pair (by decide) (by decide), by decide⟩
  have hdisj1 : ∀ D ∈ (⊥ : ProductSubstructure (Fin 3) (Fin 3)).cells, Disjoint C₁ D := by simp
  let P₀ : ProductSubstructure (Fin 3) (Fin 3) :=
    (⊥ : ProductSubstructure (Fin 3) (Fin 3)).addTwoCell C₁ hdisj1 h2_1
  have hla1 : (⊥ : ProductSubstructure (Fin 3) (Fin 3)).IsLeftAlignedCell C₁ :=
    ProductSubstructure.isLeftAlignedCell_iff.mpr
      ⟨h2_1, by simpa [C₁] using ProductSubstructure.leftAlignCell_bot h2_1⟩
  have hseq0 : P₀.IsSequentiallyLeftAligned := .step .bot C₁ hdisj1 h2_1 hla1
  have huL : P₀.usedLeftCount = 2 := by simp [P₀, ProductSubstructure.usedLeftCount_def, C₁]
  have huR : P₀.usedRightCount = 2 := by simp [P₀, ProductSubstructure.usedRightCount_def, C₁]
  have hdisj2 : ∀ D ∈ P₀.cells, Disjoint C₂ D := fun D hD ↦ by
    simp only [P₀, ProductSubstructure.cells_addTwoCell, ProductSubstructure.cells_bot,
      Finset.mem_insert, Finset.notMem_empty, or_false] at hD
    rw [hD]; decide
  have hdisj2' : ∀ D ∈ P₀.cells, Disjoint C₂' D := fun D hD ↦ by
    simp only [P₀, ProductSubstructure.cells_addTwoCell, ProductSubstructure.cells_bot,
      Finset.mem_insert, Finset.notMem_empty, or_false] at hD
    rw [hD]; decide
  have hla2 : P₀.IsLeftAlignedCell C₂ := by
    rw [ProductSubstructure.isLeftAlignedCell_iff_refl h2_2,
      ProductSubstructure.isLeftAlignPerm_def, orderedPairOfTwoCell_pair (by decide) h2_2,
      huL, huR]
    refine ⟨fun _ _ ↦ rfl, by decide, by decide, fun _ _ ↦ rfl, by decide, by decide⟩
  have hla2' : P₀.IsLeftAlignedCell C₂' := by
    rw [ProductSubstructure.isLeftAlignedCell_iff_refl h2_2',
      ProductSubstructure.isLeftAlignPerm_def, orderedPairOfTwoCell_pair (by decide) h2_2',
      huL, huR]
    refine ⟨fun _ _ ↦ rfl, by decide, by decide, fun _ _ ↦ rfl, by decide, by decide⟩
  have heq1 : P₀.addTwoCell C₂ hdisj2 h2_2 = nonUniqSub₁ := ProductSubstructure.ext (by
    simp only [P₀, ProductSubstructure.cells_addTwoCell, ProductSubstructure.cells_bot,
      nonUniqSub₁, C₁, C₂]; exact Finset.pair_comm _ _)
  have heq2 : P₀.addTwoCell C₂' hdisj2' h2_2' = nonUniqSub₂ := ProductSubstructure.ext (by
    simp only [P₀, ProductSubstructure.cells_addTwoCell, ProductSubstructure.cells_bot,
      nonUniqSub₂, C₁, C₂']; exact Finset.pair_comm _ _)
  have hseq1 : nonUniqSub₁.IsSequentiallyLeftAligned := heq1 ▸ .step hseq0 C₂ hdisj2 h2_2 hla2
  have hseq2 : nonUniqSub₂.IsSequentiallyLeftAligned := heq2 ▸ .step hseq0 C₂' hdisj2' h2_2' hla2'
  let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hiso : nonUniqSub₁.SubpartitionIso nonUniqSub₂ := by
    rw [ProductSubstructure.subpartitionIso_iff]
    refine ⟨s, s, ProductSubstructure.ext (Finset.ext fun X ↦ ?_)⟩
    rw [ProductSubstructure.mem_cells_mapEquiv_iff]
    simp only [nonUniqSub₁, nonUniqSub₂, Finset.mem_insert, Finset.mem_singleton]
    have h1 : (s.symm.prodCongr s.symm).finsetCongr {(0, 0), (1, 1)} =
        ({(0, 0), (1, 1)} : Finset (Fin 3 × Fin 3)) := by decide
    have h2 : (s.symm.prodCongr s.symm).finsetCongr {(1, 2), (2, 0)} =
        ({(0, 2), (2, 1)} : Finset (Fin 3 × Fin 3)) := by decide
    refine ⟨fun h ↦ h.elim (fun e ↦ .inl (e ▸ h1)) (fun e ↦ .inr (e ▸ h2)), fun h ↦ ?_⟩
    have hs : (s.prodCongr s).finsetCongr ((s.symm.prodCongr s.symm).finsetCongr X) = X := by
      ext ⟨_, _⟩; simp
    rcases h with h | h
    · left; rw [← hs, h]; decide
    · right; rw [← hs, h]; decide
  have hval2 : nonUniqSub₂.IsValid := hiso.isValid_iff.mp isValid_nonUniqSub₁
  let v₁ : SearchDAGVertex 3 3 :=
    ⟨nonUniqSub₁, ProductSubstructure.isValidLeftAligned_iff.mpr ⟨isValid_nonUniqSub₁, hseq1⟩⟩
  let v₂ : SearchDAGVertex 3 3 :=
    ⟨nonUniqSub₂, ProductSubstructure.isValidLeftAligned_iff.mpr ⟨hval2, hseq2⟩⟩
  refine ⟨v₁, v₂, mem_dfsSearchOutputs v₁, mem_dfsSearchOutputs v₂, ?_, hiso⟩
  intro hv
  have hmem : ({(0, 2), (2, 1)} : Finset (Fin 3 × Fin 3)) ∈ nonUniqSub₂.cells :=
    (congrArg (fun u : SearchDAGVertex 3 3 ↦ u.1.cells) hv) ▸ by simp [v₁, nonUniqSub₁]
  simp only [nonUniqSub₂, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h <;> exact absurd h (by decide)

end DFSTraversal

end Papers.arxiv_2501_07646
