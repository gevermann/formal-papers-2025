module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleams Barra, "A Unified Approach to Total
   Vertex Irregularity Strength", arXiv:2506.17922v2, https://arxiv.org/abs/2506.17922. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.FriendshipGraph
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2506_17922.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith

/-!
# Total Vertex Irregularity Strength of Friendship, Complete, and Complete Bipartite Graphs

Formalizes the exact evaluation of $\mathrm{tvs}(F_n)$ for friendship graphs $F_n$ from Aleams
Barra, *A Unified Approach to Total Vertex Irregularity Strength* (`arXiv:2506.17922v2`), together
with supplementary exact evaluations for complete graphs $K_n$ and balanced complete bipartite
graphs $K_{n,n}$, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Friendship graphs (`SimpleGraph.friendshipGraph n`)**:
  `Papers.arxiv_2506_17922.friendshipGraphOneIsoCycleThree`,
  `Papers.arxiv_2506_17922.totalVertexIrregularityStrength_friendshipGraph`,
  `Papers.arxiv_2506_17922.totalVertexIrregularityStrength_friendshipGraph_nat`,
  `Papers.arxiv_2506_17922.totalVertexIrregularityStrength_friendshipGraph_one`,
  `Papers.arxiv_2506_17922.totalVertexIrregularityStrength_friendshipGraph_zero`,
  `Papers.arxiv_2506_17922.totalVertexIrregularityStrength_friendshipGraph_of_one_le`.
- **Complete graphs (`⊤ : SimpleGraph V`)**:
  `Papers.arxiv_2506_17922.totalVertexIrregularityStrength_completeGraph`,
  `Papers.arxiv_2506_17922.totalVertexIrregularityStrength_completeGraph_two`,
  `Papers.arxiv_2506_17922.totalVertexIrregularityStrength_top_of_two_le_card`,
  `Papers.arxiv_2506_17922.totalVertexIrregularityStrength_top_of_three_le_card`,
  `Papers.arxiv_2506_17922.paperCompleteLabeling`,
  `Papers.arxiv_2506_17922.isTotalKLabeling_paperCompleteLabeling`,
  `Papers.arxiv_2506_17922.not_isTotalVertexIrregularLabeling_paperCompleteLabeling_even`.
- **Balanced complete bipartite graphs (`completeBipartiteGraph`)**:
  `Papers.arxiv_2506_17922.completeBipartiteGraphTwoIsoCycleFour`,
  `Papers.arxiv_2506_17922.totalVertexIrregularityStrength_completeBipartiteGraph`,
  `Papers.arxiv_2506_17922.totalVertexIrregularityStrength_completeBipartiteGraph_of_card`,
  `Papers.arxiv_2506_17922.totalVertexIrregularityStrength_completeBipartiteGraph_of_card_eq`,
  `Papers.arxiv_2506_17922.totalVertexIrregularityStrength_completeBipartiteGraph_two`,
  `Papers.arxiv_2506_17922.totalVertexIrregularityStrength_completeBipartiteGraph_one`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2506.17922v2`):
- Section 3.3 (Theorem 3.6): friendship graph $F_n$, its lower bound from the $2n$ degree-$2$
  non-central vertices, and the $\{1, s\}$-labeling in three blade types proving
  $\mathrm{tvs}(F_n) = \lceil (2n + 2) / 3 \rceil$ for $n \ge 2$ (along with $F_1 \simeq C_3$).
- Supplementary results (not present in `arXiv:2506.17922v2`, retained from an earlier revision of
  the preprint): complete graphs $K_n$ ($n \ge 3$) giving $\mathrm{tvs}(K_n) = 2$, and complete
  bipartite graphs $K_{n,n}$ ($n \ge 3$) giving $\mathrm{tvs}(K_{n,n}) = 3$ via a
  $\{1, 3\}$-edge labeling (plus the sharp boundary $n = 2$ where $K_{2,2} \simeq C_4$ has
  $\mathrm{tvs}(K_{2,2}) = 2$).
-/

@[expose] public section

open scoped Finset SimpleGraph

namespace Papers.arxiv_2506_17922

/-! ### 1. Shared Finite-Interval Counting Helpers -/

private lemma card_filter_le_add_fin (n k : ℕ) (hk : k ≤ n) :
    #(Finset.univ.filter (fun j : Fin n ↦ n ≤ k + j.val)) = k := by
  refine (Finset.card_bij
    (fun (x : Fin k) _ ↦ (⟨n - k + x.val, by have := x.isLt; omega⟩ : Fin n))
    (fun x _ ↦ by
      have hx := x.isLt
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by dsimp only; omega⟩)
    (fun a _ b _ hab ↦ Fin.ext (by
      have hval : n - k + a.val = n - k + b.val := congrArg Fin.val hab
      omega))
    (fun j hj ↦ by
      have hj1 : n ≤ k + j.val := (Finset.mem_filter.mp hj).2
      have hj2 := j.isLt
      refine ⟨⟨j.val - (n - k), by omega⟩, Finset.mem_univ _,
        Fin.ext (by dsimp only; omega)⟩)).symm.trans (by simp)

private lemma card_filter_erase_le_add_fin {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    #((Finset.univ.erase i).filter (fun j : Fin n ↦ n ≤ i.val + j.val)) =
      if 2 * i.val ≤ n - 1 then i.val else i.val - 1 := by
  have hfilt : (Finset.univ.erase i).filter (fun j : Fin n ↦ n ≤ i.val + j.val) =
      (Finset.univ.filter (fun j : Fin n ↦ n ≤ i.val + j.val)).erase i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, ne_eq, true_and, and_comm]
  rw [hfilt]
  by_cases h : 2 * i.val ≤ n - 1
  · have hnot : i ∉ Finset.univ.filter (fun j : Fin n ↦ n ≤ i.val + j.val) := by simp; omega
    simp only [h, ↓reduceIte]
    rw [Finset.erase_eq_of_notMem hnot, card_filter_le_add_fin n i.val i.isLt.le]
  · have hmem : i ∈ Finset.univ.filter (fun j : Fin n ↦ n ≤ i.val + j.val) := by simp; omega
    simp only [h, ↓reduceIte]
    rw [Finset.card_erase_of_mem hmem, card_filter_le_add_fin n i.val i.isLt.le]

/-! ### 2. Complete Graphs (`⊤ : SimpleGraph V`) -/

private lemma completeGraph_edge_symm (n : ℕ) (u v : Fin n) :
    (if u.val + v.val ≤ n - 1 then 1 else 2) = if v.val + u.val ≤ n - 1 then 1 else 2 := by
  rw [add_comm u.val v.val]

/-- Every finite complete graph `⊤ : SimpleGraph (Fin n)` with `1 ≤ n` admits a $2$-irregular
total labeling assigning weight `n + i.val` to `i : Fin n`. -/
private lemma exists_two_labeling_completeGraph {n : ℕ} (hn : 1 ≤ n) :
    ∃ lam : TotalLabeling (⊤ : SimpleGraph (Fin n)) ℕ,
      IsTotalVertexIrregularLabeling 2 lam ∧ ∀ i : Fin n, vertexWeight lam i = n + i.val := by
  let vert : Fin n → ℕ := fun i ↦ if 2 * i.val ≤ n - 1 then 1 else 2
  let edge : Fin n → Fin n → ℕ := fun i j ↦ if i.val + j.val ≤ n - 1 then 1 else 2
  let lam := mkTotalLabeling (G := (⊤ : SimpleGraph (Fin n))) vert edge
    (fun u v _ ↦ completeGraph_edge_symm n u v)
  have hwt : ∀ i : Fin n, vertexWeight lam i = n + i.val := fun i ↦ by
    have hite : ∀ w ∈ (⊤ : SimpleGraph (Fin n)).neighborFinset i,
        edge i w = if n ≤ i.val + w.val then 2 else 1 := fun w _ ↦ by
      dsimp [edge]; split_ifs <;> omega
    have hsum := edgeVertexSum_mkTotalLabeling_of_ite (G := (⊤ : SimpleGraph (Fin n))) vert edge
      (fun u v _ ↦ completeGraph_edge_symm n u v) i (fun w ↦ n ≤ i.val + w.val) 2 hite
    rw [SimpleGraph.neighborFinset_top, Finset.compl_singleton, card_filter_erase_le_add_fin hn i,
      SimpleGraph.complete_graph_degree, Fintype.card_fin] at hsum
    simp only [vertexWeight_apply, mkTotalLabeling_vertLabel, hsum, lam]
    dsimp [vert]
    split_ifs <;> omega
  refine ⟨lam, ⟨?_, fun i j hij ↦ ?_⟩, hwt⟩
  · rw [isTotalKLabeling_mkTotalLabeling_iff]
    refine ⟨by omega, fun i ↦ ?_, fun u v _ ↦ ?_⟩
    · dsimp [vert]; split_ifs <;> omega
    · dsimp [edge]; split_ifs <;> omega
  · rw [hwt i, hwt j] at hij
    exact Fin.ext (by omega)

private lemma two_le_tvs_completeGraph {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ totalVertexIrregularityStrength (⊤ : SimpleGraph (Fin n)) := by
  refine le_totalVertexIrregularityStrength_of_forall fun l lam hlam ↦ ?_
  by_contra! hlt
  have hl1 : l = 1 := by
    have := hlam.isTotalKLabeling.one_le_bound
    omega
  subst hl1
  have hwt : ∀ v : Fin n, vertexWeight lam v = n := fun v ↦ by
    have hbd := vertexWeight_bounds hlam.isTotalKLabeling v
    rw [SimpleGraph.complete_graph_degree, Fintype.card_fin, mul_one] at hbd
    omega
  have h01 : (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ :=
    hlam.injective_vertexWeight ((hwt _).trans (hwt _).symm)
  simp at h01

/-- Exact total vertex irregularity strength of the complete graph $K_2 = \top$ on `Fin 2`:
$\mathrm{tvs}(K_2) = 2$. -/
theorem totalVertexIrregularityStrength_completeGraph_two :
    totalVertexIrregularityStrength (⊤ : SimpleGraph (Fin 2)) = 2 := by
  obtain ⟨lam, hlam, _⟩ := exists_two_labeling_completeGraph (n := 2) (by decide)
  exact totalVertexIrregularityStrength_eq_of_le_of_labeling
    (two_le_tvs_completeGraph (by decide)) hlam

/-- Exact total vertex irregularity strength of the complete graph $K_n = \top$ on `Fin n` for
`3 ≤ n`: $\mathrm{tvs}(K_n) = 2$. -/
theorem totalVertexIrregularityStrength_completeGraph {n : ℕ} (hn : 3 ≤ n) :
    totalVertexIrregularityStrength (⊤ : SimpleGraph (Fin n)) = 2 := by
  obtain ⟨lam, hlam, _⟩ := exists_two_labeling_completeGraph (n := n) (by omega)
  exact totalVertexIrregularityStrength_eq_of_le_of_labeling
    (two_le_tvs_completeGraph (by omega)) hlam

/-- Polymorphic evaluation of $\mathrm{tvs}(\top)$ on any finite vertex type of cardinality at least
`2`: $\mathrm{tvs}(K_V) = 2$. -/
theorem totalVertexIrregularityStrength_top_of_two_le_card {V : Type*} [Fintype V]
    (hn : 2 ≤ Fintype.card V) :
    totalVertexIrregularityStrength (⊤ : SimpleGraph V) = 2 := by
  have e : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph (Fin (Fintype.card V))) :=
    SimpleGraph.Iso.completeGraph (Fintype.equivFin V)
  rw [totalVertexIrregularityStrength_eq_of_iso e]
  obtain ⟨lam, hlam, _⟩ := exists_two_labeling_completeGraph (n := Fintype.card V) (by omega)
  exact totalVertexIrregularityStrength_eq_of_le_of_labeling (two_le_tvs_completeGraph hn) hlam

/-- Polymorphic evaluation of $\mathrm{tvs}(\top)$ on any finite vertex type of cardinality at least
`3`: $\mathrm{tvs}(K_V) = 2$. -/
theorem totalVertexIrregularityStrength_top_of_three_le_card {V : Type*} [Fintype V]
    (hn : 3 ≤ Fintype.card V) :
    totalVertexIrregularityStrength (⊤ : SimpleGraph V) = 2 :=
  totalVertexIrregularityStrength_top_of_two_le_card (by omega)

/-- The $2$-labeling on `⊤ : SimpleGraph (Fin n)` produced by placing the vertex-label threshold at
$i \le \lfloor n / 2 \rfloor + 1$ (in $1$-based indexing, i.e. `i.val ≤ n / 2` in `Fin n`). -/
def paperCompleteLabeling (n : ℕ) : TotalLabeling (⊤ : SimpleGraph (Fin n)) ℕ :=
  mkTotalLabeling (fun i ↦ if i.val ≤ n / 2 then 1 else 2)
    (fun i j ↦ if i.val + j.val ≤ n - 1 then 1 else 2)
    fun u v _ ↦ by rw [add_comm u.val v.val]

lemma paperCompleteLabeling_def (n : ℕ) :
    paperCompleteLabeling n =
      mkTotalLabeling (fun i : Fin n ↦ if i.val ≤ n / 2 then 1 else 2)
        (fun i j ↦ if i.val + j.val ≤ n - 1 then 1 else 2)
        (fun u v _ ↦ by rw [add_comm u.val v.val]) := rfl

@[simp, grind =]
lemma paperCompleteLabeling_vertLabel (n : ℕ) (i : Fin n) :
    (paperCompleteLabeling n).vertLabel i = if i.val ≤ n / 2 then 1 else 2 := rfl

@[simp, grind =]
lemma paperCompleteLabeling_get (n : ℕ) {u v : Fin n} (h : (⊤ : SimpleGraph (Fin n)).Adj u v) :
    (paperCompleteLabeling n).edgeLabel.get u v h =
      if u.val + v.val ≤ n - 1 then 1 else 2 := rfl

/-- `paperCompleteLabeling n` is a valid total $2$-labeling for every `n`. -/
theorem isTotalKLabeling_paperCompleteLabeling (n : ℕ) :
    IsTotalKLabeling 2 (paperCompleteLabeling n) := by
  rw [paperCompleteLabeling_def, isTotalKLabeling_mkTotalLabeling_iff]
  refine ⟨by decide, fun i ↦ ?_, fun u v _ ↦ ?_⟩
  · split_ifs <;> decide
  · split_ifs <;> decide

/-- For every even order `n = 2 * m` with `2 ≤ m`, `paperCompleteLabeling (2 * m)` is not total
vertex $2$-irregular because vertices `⟨m - 1, _⟩` and `⟨m, _⟩` both receive weight `3 * m - 1`.
-/
theorem not_isTotalVertexIrregularLabeling_paperCompleteLabeling_even {m : ℕ} (hm : 2 ≤ m) :
    ¬ IsTotalVertexIrregularLabeling 2 (paperCompleteLabeling (2 * m)) := by
  intro h
  set i₁ : Fin (2 * m) := ⟨m - 1, by omega⟩
  set i₂ : Fin (2 * m) := ⟨m, by omega⟩
  have hsum : ∀ i : Fin (2 * m),
      edgeVertexSum (paperCompleteLabeling (2 * m)) i =
        (2 * m - 1) + (if 2 * i.val ≤ 2 * m - 1 then i.val else i.val - 1) := fun i ↦ by
    have hite : ∀ w ∈ (⊤ : SimpleGraph (Fin (2 * m))).neighborFinset i,
        (if i.val + w.val ≤ 2 * m - 1 then 1 else 2) =
          if 2 * m ≤ i.val + w.val then 2 else 1 := fun w _ ↦ by
      split_ifs <;> omega
    have hres := edgeVertexSum_mkTotalLabeling_of_ite (G := (⊤ : SimpleGraph (Fin (2 * m))))
      (fun i : Fin (2 * m) ↦ if i.val ≤ (2 * m) / 2 then 1 else 2)
      (fun i j : Fin (2 * m) ↦ if i.val + j.val ≤ 2 * m - 1 then 1 else 2)
      (fun u v _ ↦ by rw [add_comm u.val v.val]) i (fun w ↦ 2 * m ≤ i.val + w.val) 2 hite
    rw [SimpleGraph.neighborFinset_top, Finset.compl_singleton,
      card_filter_erase_le_add_fin (by omega) i,
      SimpleGraph.complete_graph_degree, Fintype.card_fin] at hres
    have hcongr : edgeVertexSum (paperCompleteLabeling (2 * m)) i =
        edgeVertexSum (mkTotalLabeling (G := (⊤ : SimpleGraph (Fin (2 * m))))
          (fun i : Fin (2 * m) ↦ if i.val ≤ (2 * m) / 2 then 1 else 2)
          (fun i j : Fin (2 * m) ↦ if i.val + j.val ≤ 2 * m - 1 then 1 else 2)
          (fun u v _ ↦ by rw [add_comm u.val v.val])) i :=
      edgeVertexSum_congr_of_get fun _ _ ↦ rfl
    rw [hcongr, hres]
    split_ifs <;> omega
  have hw1 : vertexWeight (paperCompleteLabeling (2 * m)) i₁ = 3 * m - 1 := by
    rw [vertexWeight_apply, hsum i₁]
    change (2 * m - 1) + (if 2 * (m - 1) ≤ 2 * m - 1 then m - 1 else m - 1 - 1) +
      (if m - 1 ≤ (2 * m) / 2 then 1 else 2) = 3 * m - 1
    have h1 : 2 * (m - 1) ≤ 2 * m - 1 := by omega
    have h2 : m - 1 ≤ (2 * m) / 2 := by omega
    simp only [h1, h2, ↓reduceIte]
    omega
  have hw2 : vertexWeight (paperCompleteLabeling (2 * m)) i₂ = 3 * m - 1 := by
    rw [vertexWeight_apply, hsum i₂]
    change (2 * m - 1) + (if 2 * m ≤ 2 * m - 1 then m else m - 1) +
      (if m ≤ (2 * m) / 2 then 1 else 2) = 3 * m - 1
    have h1 : ¬ 2 * m ≤ 2 * m - 1 := by omega
    have h2 : m ≤ (2 * m) / 2 := by omega
    simp only [h1, h2, ↓reduceIte]
    omega
  have heq := h.injective_vertexWeight (hw1.trans hw2.symm)
  have hval : m - 1 = m := congrArg Fin.val heq
  omega

/-! ### 3. Friendship Graphs (`SimpleGraph.friendshipGraph n`) -/

/-- Canonical graph isomorphism identifying `SimpleGraph.friendshipGraph 1` with the $3$-cycle
`SimpleGraph.cycleGraph 3`. -/
def friendshipGraphOneIsoCycleThree :
    SimpleGraph.friendshipGraph 1 ≃g SimpleGraph.cycleGraph 3 :=
  SimpleGraph.friendshipGraphOneIsoTopThree.trans
    { toEquiv := Equiv.refl (Fin 3)
      map_rel_iff' := by rw [SimpleGraph.cycleGraph_three_eq_top]; simp }

@[simp, grind =]
lemma friendshipGraphOneIsoCycleThree_apply (x : Fin 1 ⊕ Σ _ : Fin 1, Fin 2) :
    friendshipGraphOneIsoCycleThree x = SimpleGraph.friendshipGraphOneIsoTopThree x := rfl

@[simp, grind =]
lemma friendshipGraphOneIsoCycleThree_symm_apply (y : Fin 3) :
    friendshipGraphOneIsoCycleThree.symm y =
      SimpleGraph.friendshipGraphOneIsoTopThree.symm y := rfl

/-- Boundary total vertex irregularity strength at $n = 0$:
$\mathrm{tvs}(F_0) = 1$, since $F_0 \simeq K_1 = \bot$. -/
theorem totalVertexIrregularityStrength_friendshipGraph_zero :
    totalVertexIrregularityStrength (SimpleGraph.friendshipGraph 0) = 1 := by
  rw [totalVertexIrregularityStrength_eq_of_iso SimpleGraph.friendshipGraphZeroIsoTopOne]
  have hbot : (⊤ : SimpleGraph (Fin 1)) = ⊥ := Subsingleton.elim _ _
  rw [hbot, totalVertexIrregularityStrength_bot_of_nonempty, Fintype.card_fin]

/-- Total vertex irregularity strength of the single-triangle friendship graph $F_1 \simeq C_3
\simeq K_3$: $\mathrm{tvs}(F_1) = 2$. -/
theorem totalVertexIrregularityStrength_friendshipGraph_one :
    totalVertexIrregularityStrength (SimpleGraph.friendshipGraph 1) = 2 := by
  rw [totalVertexIrregularityStrength_eq_of_iso SimpleGraph.friendshipGraphOneIsoTopThree]
  exact totalVertexIrregularityStrength_completeGraph (by decide)

private lemma friendshipGraph_neighborFinset_inl (n : ℕ) :
    (SimpleGraph.friendshipGraph n).neighborFinset (.inl 0) = Finset.univ.image Sum.inr := by
  ext v
  rcases v with u | p <;> simp

private lemma friendshipGraph_neighborFinset_inr (n : ℕ) (i : Fin n) (b : Fin 2) :
    (SimpleGraph.friendshipGraph n).neighborFinset (.inr ⟨i, b⟩) =
      {.inl 0, .inr ⟨i, b + 1⟩} := by
  ext v
  rcases v with u | ⟨j, c⟩
  · simp [Subsingleton.elim u 0]
  · simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.friendshipGraph_adj_inr, ne_eq,
      Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or, Sum.inr.injEq,
      Sigma.ext_iff, heq_eq_eq]
    constructor
    · rintro ⟨hne, hij⟩
      refine ⟨hij.symm, ?_⟩
      fin_cases b <;> fin_cases c <;> simp_all
    · rintro ⟨rfl, rfl⟩
      refine ⟨fun h ↦ ?_, rfl⟩
      fin_cases b <;> simp at h

private def inBladeRange {n : ℕ} (a b : ℕ) : (Fin 1 ⊕ Σ _ : Fin n, Fin 2) → Bool
  | .inl _ => false
  | .inr p => decide (a ≤ p.1.val ∧ p.1.val < b)

private lemma card_filter_inr_Ico {n a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) :
    #(Finset.univ.filter (fun v : Fin 1 ⊕ Σ _ : Fin n, Fin 2 ↦
      inBladeRange a b v = true)) = 2 * (b - a) := by
  let f : Fin (b - a) × Fin 2 → Fin 1 ⊕ Σ _ : Fin n, Fin 2 :=
    fun p ↦ Sum.inr ⟨⟨a + p.1.val, by have := p.1.isLt; omega⟩, p.2⟩
  refine (Finset.card_bij (fun p _ ↦ f p)
    (fun p _ ↦ by
      have hp := p.1.isLt
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [f, inBladeRange]; omega⟩)
    (fun p _ q _ h ↦ by
      rcases Sigma.mk.inj_iff.mp (Sum.inr.inj h) with ⟨h1, h2⟩
      have hval : a + p.1.val = a + q.1.val := congrArg Fin.val h1
      exact Prod.ext (Fin.ext (by omega)) (eq_of_heq h2))
    (fun v hv ↦ by
      rcases v with u | ⟨i, c⟩
      · simp [inBladeRange] at hv
      · have hmem : a ≤ i.val ∧ i.val < b := by simpa [inBladeRange] using hv
        have hi := i.isLt
        exact ⟨(⟨i.val - a, by omega⟩, c), Finset.mem_univ _,
          congrArg Sum.inr (Sigma.ext (Fin.ext (by dsimp only [f]; omega)) HEq.rfl)⟩)).symm.trans
    (by simp [Fintype.card_prod, mul_comm])

private lemma friendshipGraph_lower_bound {n : ℕ} :
    ⌈((2 * n + 2 : ℚ) / 3)⌉₊ ≤
      totalVertexIrregularityStrength (SimpleGraph.friendshipGraph n) := by
  let S : Finset (Fin 1 ⊕ Σ _ : Fin n, Fin 2) := Finset.univ.image Sum.inr
  have hcard : #S = 2 * n := by
    rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_sigma]
    simp [Finset.sum_const, smul_eq_mul, mul_comm]
  have hdeg : ∀ v ∈ S, (SimpleGraph.friendshipGraph n).degree v = 2 := by
    intro v hv
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
    exact SimpleGraph.degree_friendshipGraph_inr n u
  have hlb := ceil_card_add_div_le_of_degree_eq hdeg
  rwa [hcard,
    show ((2 * n : ℕ) + (2 : ℕ) : ℚ) / ((2 : ℕ) + 1) = (2 * n + 2 : ℚ) / 3 by push_cast; ring]
    at hlb

private lemma friendshipGraph_upper_bound {n : ℕ} (hn : 2 ≤ n) :
    totalVertexIrregularityStrength (SimpleGraph.friendshipGraph n) ≤ (2 * n + 4) / 3 := by
  set s := (2 * n + 4) / 3
  have hs2 : 2 ≤ s := by dsimp [s]; omega
  have hsn : s ≤ n := by
    have h3 : 3 * s ≤ 2 * n + 4 := Nat.mul_div_le (2 * n + 4) 3
    omega
  have h3s : 2 * n + 2 ≤ 3 * s := by
    have hdiv := Nat.div_add_mod (2 * n + 4) 3
    have hmod : (2 * n + 4) % 3 < 3 := Nat.mod_lt _ (by decide)
    change 3 * s + (2 * n + 4) % 3 = 2 * n + 4 at hdiv
    omega
  have h3s_hi : 3 * s ≤ 2 * n + 4 := Nat.mul_div_le (2 * n + 4) 3
  set t₁ := s / 2
  set t₂ := (s - 1) / 2
  have ht12 : t₁ + t₂ = s - 1 := by dsimp [t₁, t₂]; omega
  have ht1_pos : 1 ≤ t₁ := by dsimp [t₁]; omega
  have ht12_lt_n : t₁ + t₂ < n := by omega
  let edgeFn : (Fin 1 ⊕ Σ _ : Fin n, Fin 2) → (Fin 1 ⊕ Σ _ : Fin n, Fin 2) → ℕ
    | .inl _, .inr p => if p.1.val < t₁ then 1 else s
    | .inr p, .inl _ => if p.1.val < t₁ then 1 else s
    | .inr p, .inr q => if p.1.val < t₁ + t₂ then 1 else s
    | .inl _, .inl _ => 1
  have hedge : ∀ u v, (SimpleGraph.friendshipGraph n).Adj u v → edgeFn u v = edgeFn v u := by
    intro u v huv
    rcases u with u | p <;> rcases v with v | q
    · simp at huv
    · rfl
    · rfl
    · rw [SimpleGraph.friendshipGraph_adj_inr] at huv
      dsimp [edgeFn]
      rw [huv.2]
  let ω := mkEdgeLabeling edgeFn hedge
  have hω : IsOneSEdgeLabeling s ω := by
    rw [isOneSEdgeLabeling_mkEdgeLabeling_iff]
    intro u v huv
    rcases u with u | p <;> rcases v with v | q
    · simp at huv
    · dsimp [edgeFn]; split_ifs <;> simp
    · dsimp [edgeFn]; split_ifs <;> simp
    · dsimp [edgeFn]; split_ifs <;> simp
  let B : Fin 3 → Finset (Fin 1 ⊕ Σ _ : Fin n, Fin 2)
    | 0 => Finset.univ.filter (fun v ↦ inBladeRange 0 t₁ v = true)
    | 1 => Finset.univ.filter (fun v ↦ inBladeRange t₁ (t₁ + t₂) v = true)
    | 2 => Finset.univ.filter (fun v ↦ inBladeRange (t₁ + t₂) n v = true)
  have hB0 : #(B 0) = 2 * t₁ := card_filter_inr_Ico (Nat.zero_le t₁) (by omega)
  have hB1 : #(B 1) = 2 * t₂ := by
    simpa [B, Nat.add_sub_cancel_left] using
      card_filter_inr_Ico (Nat.le_add_right t₁ t₂) ht12_lt_n.le
  have hB2 : #(B 2) = 2 * (n - (t₁ + t₂)) := card_filter_inr_Ico ht12_lt_n.le le_rfl
  let c : Fin 3 → ℕ
    | 0 => 2
    | 1 => s + 1
    | 2 => 2 * s
  let a : Fin 3 → ℕ
    | 0 => 1
    | 1 => 2 - s % 2
    | 2 => 1
  have hcenter_ge : 2 * s + 2 ≤ ω.weightedDegree (.inl 0) := by
    rw [SimpleGraph.EdgeLabeling.weightedDegree_def]
    simp only [ω, mkEdgeLabeling_get]
    rw [Finset.sum_attach ((SimpleGraph.friendshipGraph n).neighborFinset (.inl 0))
      (fun w ↦ edgeFn (.inl 0) w), friendshipGraph_neighborFinset_inl,
      Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr.inj h), Fintype.sum_sigma]
    have hsplit : ∀ i : Fin n,
        ∑ b : Fin 2, edgeFn (.inl 0) (.inr ⟨i, b⟩) = 2 * (if i.val < t₁ then 1 else s) :=
      fun i ↦ by
        dsimp [edgeFn]
        rw [Fin.sum_univ_two, two_mul]
    simp_rw [hsplit]
    let ilast : Fin n := ⟨n - 1, by omega⟩
    let ifirst : Fin n := ⟨0, by omega⟩
    have hne0 : ifirst ≠ ilast := by
      intro h; have := congrArg Fin.val h; dsimp [ifirst, ilast] at this; omega
    have hsum1 := Finset.add_sum_erase (Finset.univ : Finset (Fin n))
      (fun i ↦ 2 * (if i.val < t₁ then 1 else s)) (Finset.mem_univ ilast)
    have hmem0 : ifirst ∈ (Finset.univ : Finset (Fin n)).erase ilast :=
      Finset.mem_erase.mpr ⟨hne0, Finset.mem_univ ifirst⟩
    have hsum2 := Finset.add_sum_erase ((Finset.univ : Finset (Fin n)).erase ilast)
      (fun i ↦ 2 * (if i.val < t₁ then 1 else s)) hmem0
    have hlast_val : ¬ ilast.val < t₁ := by dsimp [ilast]; omega
    have hfirst_val : 2 ≤ 2 * (if ifirst.val < t₁ then 1 else s) := by split_ifs <;> omega
    rw [← hsum1, ← hsum2]
    simp only [hlast_val, ↓reduceIte]
    omega
  have hsum_inr : ∀ i : Fin n, ∀ b : Fin 2,
      ω.weightedDegree (.inr ⟨i, b⟩) =
        if i.val < t₁ then 2 else if i.val < t₁ + t₂ then s + 1 else 2 * s := by
    intro i b
    rw [SimpleGraph.EdgeLabeling.weightedDegree_def]
    simp only [ω, mkEdgeLabeling_get]
    rw [Finset.sum_attach ((SimpleGraph.friendshipGraph n).neighborFinset (.inr ⟨i, b⟩))
      (fun w ↦ edgeFn (.inr ⟨i, b⟩) w), friendshipGraph_neighborFinset_inr,
      Finset.sum_pair (by simp)]
    dsimp [edgeFn]
    split_ifs <;> omega
  have hB_inl : ∀ (k : Fin 3) (u : Fin 1), Sum.inl u ∉ B k := fun k u hk ↦ by
    fin_cases k <;> simp [B, inBladeRange] at hk
  have hB_inr : ∀ (k : Fin 3) (p : Σ _ : Fin n, Fin 2), Sum.inr p ∈ B k →
      match k with
      | 0 => p.1.val < t₁
      | 1 => t₁ ≤ p.1.val ∧ p.1.val < t₁ + t₂
      | 2 => t₁ + t₂ ≤ p.1.val := fun k p hk ↦ by
    fin_cases k
    · exact (by simpa [B, inBladeRange] using hk : p.1.val < t₁)
    · exact (by simpa [B, inBladeRange] using hk : t₁ ≤ p.1.val ∧ p.1.val < t₁ + t₂)
    · exact (by simpa [B, inBladeRange] using hk : t₁ + t₂ ≤ p.1.val ∧ p.1.val < n).1
  have hchain : ∀ i j : Fin 3, i < j → (B i).Nonempty → (B j).Nonempty →
      c i + a i + #(B i) ≤ c j + a j := by
    intro i j hij _ _
    fin_cases i <;> fin_cases j <;> simp at hij
    · dsimp [c, a]; rw [hB0]; dsimp [t₁]; omega
    · dsimp [c, a]; rw [hB0]; dsimp [t₁]; omega
    · dsimp [c, a]; rw [hB1]; dsimp [t₂]; omega
  obtain ⟨lam, _, hlam⟩ := exists_labeling_of_bucket_cover_erase_center
    (G := SimpleGraph.friendshipGraph n) (by omega) ω hω B c a (.inl 0) s
    ⟨by omega, le_rfl⟩
    (fun i hi ↦ hB_inl i 0 hi)
    (by
      intro v hv
      rcases v with u | p
      · exact False.elim (hv (congrArg Sum.inl (Subsingleton.elim u 0)))
      · by_cases h1 : p.1.val < t₁
        · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [inBladeRange]; omega⟩⟩
        · by_cases h2 : p.1.val < t₁ + t₂
          · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [inBladeRange]; omega⟩⟩
          · exact ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have := p.1.isLt; simp [inBladeRange]; omega⟩⟩)
    (by
      intro i j hij
      rw [Finset.disjoint_left]
      intro v hvi hvj
      rcases v with u | p
      · exact hB_inl i u hvi
      · have hi := hB_inr i p hvi
        have hj := hB_inr j p hvj
        fin_cases i <;> fin_cases j <;> simp_all <;> omega)
    (by
      intro i v hv
      rcases v with u | ⟨idx, b⟩
      · exact False.elim (hB_inl i u hv)
      · rw [hsum_inr]
        have hi := hB_inr i ⟨idx, b⟩ hv
        fin_cases i <;> dsimp only at hi
        · simp [hi, c]
        · have hnot : ¬ idx.val < t₁ := by omega
          simp [hnot, hi.2, c]
        · have hnot1 : ¬ idx.val < t₁ := by omega
          have hnot2 : ¬ idx.val < t₁ + t₂ := by omega
          simp [hnot1, hnot2, c])
    (by
      intro i hBi
      fin_cases i
      · dsimp [a]; rw [hB0]; dsimp [t₁]; omega
      · dsimp [a]; rw [hB1]; dsimp [t₂]
        have hpos : 0 < 2 * ((s - 1) / 2) := hB1 ▸ hBi.card_pos
        omega
      · dsimp [a]; rw [hB2]; omega)
    (disjoint_bucket_Icc_of_lt_chain B c a hchain)
    (by
      intro i hBi
      fin_cases i
      · dsimp [c, a]; rw [hB0]; dsimp [t₁]; omega
      · dsimp [c, a]; rw [hB1]; dsimp [t₂]; omega
      · dsimp [c, a]; rw [hB2]; omega)
  exact totalVertexIrregularityStrength_le_of_labeling hlam

/-- Natural-number division form of the total vertex irregularity strength of the friendship graph
$F_n$ for `2 ≤ n`: $\mathrm{tvs}(F_n) = (2n + 4) / 3$. -/
theorem totalVertexIrregularityStrength_friendshipGraph_nat {n : ℕ} (hn : 2 ≤ n) :
    totalVertexIrregularityStrength (SimpleGraph.friendshipGraph n) = (2 * n + 4) / 3 := by
  refine le_antisymm (friendshipGraph_upper_bound hn) ?_
  have hlb := friendshipGraph_lower_bound (n := n)
  have hcast : ((2 * n + 2 : ℕ) : ℚ) / (3 : ℕ) = (2 * n + 2 : ℚ) / 3 := by push_cast; rfl
  rw [← hcast, ceil_div_nat_eq (2 * n + 2) 3 (by decide)] at hlb
  rwa [show 2 * n + 2 + 3 - 1 = 2 * n + 4 from rfl] at hlb

/-- Exact total vertex irregularity strength of the friendship graph $F_n$ (`2 ≤ n`):
$\mathrm{tvs}(F_n) = \lceil (2n + 2) / 3 \rceil$. -/
theorem totalVertexIrregularityStrength_friendshipGraph {n : ℕ} (hn : 2 ≤ n) :
    totalVertexIrregularityStrength (SimpleGraph.friendshipGraph n) = ⌈((2 * n + 2 : ℚ) / 3)⌉₊ := by
  rw [totalVertexIrregularityStrength_friendshipGraph_nat hn]
  have hcast : ((2 * n + 2 : ℕ) : ℚ) / (3 : ℕ) = (2 * n + 2 : ℚ) / 3 := by push_cast; rfl
  rw [← hcast, ceil_div_nat_eq (2 * n + 2) 3 (by decide)]
  rfl

/-- Unified evaluation of $\mathrm{tvs}(F_n)$ covering all `1 ≤ n`:
$\mathrm{tvs}(F_n) = \lceil (2n + 2) / 3 \rceil$. -/
theorem totalVertexIrregularityStrength_friendshipGraph_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    totalVertexIrregularityStrength (SimpleGraph.friendshipGraph n) = ⌈((2 * n + 2 : ℚ) / 3)⌉₊ := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · rw [totalVertexIrregularityStrength_friendshipGraph_one]
    have hcast : ((2 * 1 + 2 : ℕ) : ℚ) / (3 : ℕ) = (2 * (1 : ℕ) + 2 : ℚ) / 3 := by
      norm_num
    rw [← hcast, ceil_div_nat_eq (2 * 1 + 2) 3 (by decide)]
  · exact totalVertexIrregularityStrength_friendshipGraph hgt

/-! ### 4. Complete Bipartite Graphs (`completeBipartiteGraph`) -/

/-- Canonical graph isomorphism identifying $K_{2,2}$ with the $4$-cycle `SimpleGraph.cycleGraph 4`.
-/
def completeBipartiteGraphTwoIsoCycleFour :
    completeBipartiteGraph (Fin 2) (Fin 2) ≃g SimpleGraph.cycleGraph 4 where
  toFun
    | .inl i => if i = 0 then 0 else 2
    | .inr j => if j = 0 then 1 else 3
  invFun
    | 0 => .inl 0
    | 1 => .inr 0
    | 2 => .inl 1
    | 3 => .inr 1
  left_inv x := by
    rcases x with i | j
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl
  right_inv y := by fin_cases y <;> rfl
  map_rel_iff' {x y} := by
    let _ : DecidableRel (completeBipartiteGraph (Fin 2) (Fin 2)).Adj :=
      fun a b ↦ inferInstanceAs (Decidable (a.isLeft = true ∧ b.isRight = true ∨
        a.isRight = true ∧ b.isLeft = true))
    rcases x with i | j <;> rcases y with i' | j'
    · fin_cases i <;> fin_cases i' <;> decide
    · fin_cases i <;> fin_cases j' <;> decide
    · fin_cases j <;> fin_cases i' <;> decide
    · fin_cases j <;> fin_cases j' <;> decide

@[simp, grind =]
lemma completeBipartiteGraphTwoIsoCycleFour_apply_inl (i : Fin 2) :
    completeBipartiteGraphTwoIsoCycleFour (.inl i) = if i = 0 then 0 else 2 := rfl

@[simp, grind =]
lemma completeBipartiteGraphTwoIsoCycleFour_apply_inr (j : Fin 2) :
    completeBipartiteGraphTwoIsoCycleFour (.inr j) = if j = 0 then 1 else 3 := rfl

private lemma completeBipartiteGraph_neighborFinset_inl {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] [DecidableRel (completeBipartiteGraph V W).Adj] (v : V) :
    (completeBipartiteGraph V W).neighborFinset (.inl v) = Finset.univ.image Sum.inr := by
  ext x; rcases x with v' | w' <;> simp

private lemma completeBipartiteGraph_neighborFinset_inr {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] [DecidableRel (completeBipartiteGraph V W).Adj] (w : W) :
    (completeBipartiteGraph V W).neighborFinset (.inr w) = Finset.univ.image Sum.inl := by
  ext x; rcases x with v' | w' <;> simp

private lemma completeBipartiteGraph_degree_inl {V W : Type*} [Fintype V] [Fintype W]
    [DecidableRel (completeBipartiteGraph V W).Adj] (v : V) :
    (completeBipartiteGraph V W).degree (.inl v) = Fintype.card W := by
  classical
  rw [← (completeBipartiteGraph V W).card_neighborFinset_eq_degree,
    completeBipartiteGraph_neighborFinset_inl, Finset.card_image_of_injective _ Sum.inr_injective,
    Finset.card_univ]

private lemma completeBipartiteGraph_degree_inr {V W : Type*} [Fintype V] [Fintype W]
    [DecidableRel (completeBipartiteGraph V W).Adj] (w : W) :
    (completeBipartiteGraph V W).degree (.inr w) = Fintype.card V := by
  classical
  rw [← (completeBipartiteGraph V W).card_neighborFinset_eq_degree,
    completeBipartiteGraph_neighborFinset_inr, Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_univ]

private lemma isRegularOfDegree_completeBipartiteGraph (n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin n) (Fin n)).Adj] :
    (completeBipartiteGraph (Fin n) (Fin n)).IsRegularOfDegree n := by
  intro x
  rcases x with i | j
  · rw [completeBipartiteGraph_degree_inl, Fintype.card_fin]
  · rw [completeBipartiteGraph_degree_inr, Fintype.card_fin]

/-- Boundary evaluation at $n = 1$: $\mathrm{tvs}(K_{1,1}) = 2$, since $K_{1,1} \simeq K_2$. -/
theorem totalVertexIrregularityStrength_completeBipartiteGraph_one :
    totalVertexIrregularityStrength (completeBipartiteGraph (Fin 1) (Fin 1)) = 2 := by
  have e : completeBipartiteGraph (Fin 1) (Fin 1) ≃g (⊤ : SimpleGraph (Fin 2)) :=
    { toFun := fun x ↦ match x with | .inl _ => 0 | .inr _ => 1
      invFun := fun y ↦ match y with | 0 => .inl 0 | 1 => .inr 0
      left_inv := fun x ↦ by
        rcases x with i | j
        · fin_cases i; rfl
        · fin_cases j; rfl
      right_inv := fun y ↦ by fin_cases y <;> rfl
      map_rel_iff' := fun {x y} ↦ by
        rcases x with i | j <;> rcases y with i' | j'
        · fin_cases i; fin_cases i'; simp
        · fin_cases i; fin_cases j'; simp
        · fin_cases j; fin_cases i'; simp
        · fin_cases j; fin_cases j'; simp }
  rw [totalVertexIrregularityStrength_eq_of_iso e,
    totalVertexIrregularityStrength_completeGraph_two]

/-- Sharp boundary evaluation at $n = 2$: $\mathrm{tvs}(K_{2,2}) = 2$, demonstrating that the
hypothesis $n \ge 3$ for $\mathrm{tvs}(K_{n,n}) = 3$ is sharp. -/
theorem totalVertexIrregularityStrength_completeBipartiteGraph_two :
    totalVertexIrregularityStrength (completeBipartiteGraph (Fin 2) (Fin 2)) = 2 := by
  let _ : DecidableRel (completeBipartiteGraph (Fin 2) (Fin 2)).Adj := Classical.decRel _
  have hlb : 2 ≤ totalVertexIrregularityStrength (completeBipartiteGraph (Fin 2) (Fin 2)) := by
    have h := baca_lower_bound_of_isRegularOfDegree
      (isRegularOfDegree_completeBipartiteGraph 2)
    have hcard : Fintype.card (Fin 2 ⊕ Fin 2) = 4 := by decide
    have hcast : (↑(Fintype.card (Fin 2 ⊕ Fin 2)) + ↑(2 : ℕ) : ℚ) / (↑(2 : ℕ) + 1) =
        ((6 : ℕ) : ℚ) / (3 : ℕ) := by
      rw [hcard]; norm_num
    rw [hcast, ceil_div_nat_eq 6 3 (by decide)] at h
    exact h
  let vert : Fin 2 ⊕ Fin 2 → ℕ
    | .inl i => if i = 0 then 1 else 2
    | .inr j => if j = 0 then 1 else 2
  let edge : (Fin 2 ⊕ Fin 2) → (Fin 2 ⊕ Fin 2) → ℕ
    | .inl i, .inr _ => if i = 0 then 1 else 2
    | .inr _, .inl i => if i = 0 then 1 else 2
    | _, _ => 1
  have hedge : ∀ u v, (completeBipartiteGraph (Fin 2) (Fin 2)).Adj u v → edge u v = edge v u := by
    rintro (i | j) (i' | j') h <;> simp_all [edge]
  let lam := mkTotalLabeling (G := completeBipartiteGraph (Fin 2) (Fin 2)) vert edge hedge
  have hlam : IsTotalVertexIrregularLabeling 2 lam := by
    refine ⟨?_, ?_⟩
    · rw [isTotalKLabeling_mkTotalLabeling_iff]
      refine ⟨by decide, fun x ↦ ?_, fun u v _ ↦ ?_⟩
      · rcases x with i | j <;> dsimp [vert] <;> split_ifs <;> decide
      · rcases u with i | j <;> rcases v with i' | j' <;> dsimp [edge] <;>
          (try split_ifs) <;> decide
    · have hsum_inl : ∀ i : Fin 2,
          edgeVertexSum lam (.inl i) = if i = 0 then 2 else 4 := fun i ↦ by
        rw [edgeVertexSum_mkTotalLabeling, completeBipartiteGraph_neighborFinset_inl,
          Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
        fin_cases i <;> decide
      have hsum_inr : ∀ j : Fin 2, edgeVertexSum lam (.inr j) = 3 := fun j ↦ by
        rw [edgeVertexSum_mkTotalLabeling, completeBipartiteGraph_neighborFinset_inr,
          Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h)]
        fin_cases j <;> decide
      intro u v huv
      rcases u with i | j <;> rcases v with i' | j'
      · simp only [vertexWeight_apply, hsum_inl, mkTotalLabeling_vertLabel, vert, lam] at huv
        fin_cases i <;> fin_cases i' <;> simp_all
      · simp only [vertexWeight_apply, hsum_inl, hsum_inr, mkTotalLabeling_vertLabel, vert,
          lam] at huv
        fin_cases i <;> fin_cases j' <;> simp_all
      · simp only [vertexWeight_apply, hsum_inl, hsum_inr, mkTotalLabeling_vertLabel, vert,
          lam] at huv
        fin_cases j <;> fin_cases i' <;> simp_all
      · simp only [vertexWeight_apply, hsum_inr, mkTotalLabeling_vertLabel, vert, lam] at huv
        fin_cases j <;> fin_cases j' <;> simp_all
  exact totalVertexIrregularityStrength_eq_of_le_of_labeling hlb hlam

private lemma completeBipartiteGraph_edge_symm (n : ℕ) (u v : Fin n ⊕ Fin n) :
    (match u, v with
      | .inl i, .inr j => if i.val + j.val ≤ n - 1 then 1 else 3
      | .inr j, .inl i => if i.val + j.val ≤ n - 1 then 1 else 3
      | _, _ => 1) =
    (match v, u with
      | .inl i, .inr j => if i.val + j.val ≤ n - 1 then 1 else 3
      | .inr j, .inl i => if i.val + j.val ≤ n - 1 then 1 else 3
      | _, _ => 1) := by
  rcases u with i | j <;> rcases v with i' | j' <;> rfl

/-- Exact total vertex irregularity strength of the balanced complete bipartite graph $K_{n,n}$ for
`3 ≤ n`: $\mathrm{tvs}(K_{n,n}) = 3$. -/
theorem totalVertexIrregularityStrength_completeBipartiteGraph {n : ℕ} (hn : 3 ≤ n) :
    totalVertexIrregularityStrength (completeBipartiteGraph (Fin n) (Fin n)) = 3 := by
  let _ : DecidableRel (completeBipartiteGraph (Fin n) (Fin n)).Adj := Classical.decRel _
  have _ : Nonempty (Fin n ⊕ Fin n) := ⟨.inl ⟨0, by omega⟩⟩
  have hlb : 3 ≤ totalVertexIrregularityStrength (completeBipartiteGraph (Fin n) (Fin n)) := by
    have h := baca_lower_bound_of_isRegularOfDegree
      (isRegularOfDegree_completeBipartiteGraph n)
    have hcard : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by simp; omega
    have hcast : (↑(Fintype.card (Fin n ⊕ Fin n)) + ↑n : ℚ) / (↑n + 1) =
        ((3 * n : ℕ) : ℚ) / ((n + 1 : ℕ) : ℚ) := by
      rw [hcard]; push_cast; ring
    rw [hcast, ceil_div_nat_eq (3 * n) (n + 1) (Nat.succ_pos n)] at h
    have h3 : 3 ≤ (3 * n + (n + 1) - 1) / (n + 1) :=
      (Nat.le_div_iff_mul_le (Nat.succ_pos n)).mpr (by omega)
    exact h3.trans h
  let vert : Fin n ⊕ Fin n → ℕ
    | .inl _ => 1
    | .inr _ => 2
  let edge : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℕ
    | .inl i, .inr j => if i.val + j.val ≤ n - 1 then 1 else 3
    | .inr j, .inl i => if i.val + j.val ≤ n - 1 then 1 else 3
    | _, _ => 1
  let lam := mkTotalLabeling (G := completeBipartiteGraph (Fin n) (Fin n)) vert edge
    (fun u v _ ↦ completeBipartiteGraph_edge_symm n u v)
  have hsum_inl : ∀ i : Fin n, edgeVertexSum lam (.inl i) = n + 2 * i.val := fun i ↦ by
    rw [edgeVertexSum_mkTotalLabeling, completeBipartiteGraph_neighborFinset_inl,
      Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
    have hcongr : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        edge (.inl i) (.inr j) = if n ≤ i.val + j.val then 3 else 1 := fun j _ ↦ by
      dsimp [edge]; split_ifs <;> omega
    rw [Finset.sum_congr rfl hcongr, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
      smul_eq_mul, smul_eq_mul, mul_one]
    have hpos : #{j : Fin n | n ≤ i.val + j.val} = i.val := by
      simpa using card_filter_le_add_fin n i.val i.isLt.le
    have hpart : #{j : Fin n | n ≤ i.val + j.val} + #{j : Fin n | ¬ n ≤ i.val + j.val} = n := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    omega
  have hsum_inr : ∀ j : Fin n, edgeVertexSum lam (.inr j) = n + 2 * j.val := fun j ↦ by
    rw [edgeVertexSum_mkTotalLabeling, completeBipartiteGraph_neighborFinset_inr,
      Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h)]
    have hcongr : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        edge (.inr j) (.inl i) = if n ≤ j.val + i.val then 3 else 1 := fun i _ ↦ by
      dsimp [edge]; split_ifs <;> omega
    rw [Finset.sum_congr rfl hcongr, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
      smul_eq_mul, smul_eq_mul, mul_one]
    have hpos : #{i : Fin n | n ≤ j.val + i.val} = j.val := by
      simpa using card_filter_le_add_fin n j.val j.isLt.le
    have hpart : #{i : Fin n | n ≤ j.val + i.val} + #{i : Fin n | ¬ n ≤ j.val + i.val} = n := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    omega
  have hlam : IsTotalVertexIrregularLabeling 3 lam := by
    refine ⟨?_, ?_⟩
    · rw [isTotalKLabeling_mkTotalLabeling_iff]
      refine ⟨by decide, fun x ↦ ?_, fun u v _ ↦ ?_⟩
      · rcases x with i | j <;> dsimp [vert] <;> omega
      · rcases u with i | j <;> rcases v with i' | j' <;> dsimp [edge] <;>
          (try split_ifs) <;> omega
    · intro u v huv
      rcases u with i | j <;> rcases v with i' | j'
      · simp only [vertexWeight_apply, hsum_inl, mkTotalLabeling_vertLabel, vert, lam] at huv
        exact congrArg Sum.inl (Fin.ext (by omega))
      · simp only [vertexWeight_apply, hsum_inl, hsum_inr, mkTotalLabeling_vertLabel, vert,
          lam] at huv
        omega
      · simp only [vertexWeight_apply, hsum_inl, hsum_inr, mkTotalLabeling_vertLabel, vert,
          lam] at huv
        omega
      · simp only [vertexWeight_apply, hsum_inr, mkTotalLabeling_vertLabel, vert, lam] at huv
        exact congrArg Sum.inr (Fin.ext (by omega))
  exact totalVertexIrregularityStrength_eq_of_le_of_labeling hlb hlam

/-- Polymorphic evaluation of $\mathrm{tvs}(K_{V, W})$ when `V` and `W` are finite types of equal
cardinality `n ≥ 3`: $\mathrm{tvs}(K_{V, W}) = 3$. -/
theorem totalVertexIrregularityStrength_completeBipartiteGraph_of_card
    {V W : Type*} [Fintype V] [Fintype W] {n : ℕ}
    (hV : Fintype.card V = n) (hW : Fintype.card W = n) (hn : 3 ≤ n) :
    totalVertexIrregularityStrength (completeBipartiteGraph V W) = 3 := by
  have e : completeBipartiteGraph V W ≃g completeBipartiteGraph (Fin n) (Fin n) :=
    SimpleGraph.completeBipartiteGraphCongr
      (Fintype.equivFinOfCardEq hV) (Fintype.equivFinOfCardEq hW)
  rw [totalVertexIrregularityStrength_eq_of_iso e]
  exact totalVertexIrregularityStrength_completeBipartiteGraph hn

/-- Polymorphic evaluation of $\mathrm{tvs}(K_{V, W})$ when `V` and `W` are finite types of the
same cardinality at least `3`: $\mathrm{tvs}(K_{V, W}) = 3$. -/
theorem totalVertexIrregularityStrength_completeBipartiteGraph_of_card_eq
    {V W : Type*} [Fintype V] [Fintype W]
    (hVW : Fintype.card V = Fintype.card W) (hn : 3 ≤ Fintype.card V) :
    totalVertexIrregularityStrength (completeBipartiteGraph V W) = 3 :=
  totalVertexIrregularityStrength_completeBipartiteGraph_of_card rfl hVW.symm hn

end Papers.arxiv_2506_17922
