module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jehyun Lee, Melissa Keranen, "Uniformly
   resolvable decompositions of $K_v$ into $1$-factors and odd $n$-star factors",
   arXiv:2504.15148, https://arxiv.org/abs/2504.15148v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import PaperLib.Combinatorics.EdgeColoring.Factorization
public import PaperLib.Combinatorics.FailedZeroForcing.Products

/-!
# Uniformly Resolvable Decompositions and Weighted Graph Constructions

Core definitions and combinators for uniformly resolvable decompositions into $1$-factors and
$n$-star factors, weighted graphs over $\mathbb{Z}_t$, zero- and nonzero-difference subgraphs,
almost uniformly resolvable decompositions, and inner-clique decompositions, under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2504_15148.k2Graph`, `Papers.arxiv_2504_15148.starK1n`: canonical model graphs
  $K_2$ on `Fin 2` and $K_{1, n}$ on `Fin (n + 1)` centered at `0`.
- `Papers.arxiv_2504_15148.IsHFactor`, `Papers.arxiv_2504_15148.IsURD`,
  `Papers.arxiv_2504_15148.HasURD`, `Papers.arxiv_2504_15148.HasCompleteURD`: $H$-factors and
  $(H_1, H_2)$-uniformly resolvable decompositions, with partition constructor
  `IsHFactor.of_partition`, `isHFactor_k2Graph_iff`, and disjoint-union combinators.
- `Papers.arxiv_2504_15148.weightedGraph`, `Papers.arxiv_2504_15148.zeroDiffGraph`,
  `Papers.arxiv_2504_15148.nonzeroDiffGraph`, `Papers.arxiv_2504_15148.HasAURD`,
  `Papers.arxiv_2504_15148.innerClique`, `Papers.arxiv_2504_15148.innerCliquesUnion`,
  `Papers.arxiv_2504_15148.complementHGraph`: $G_{(t)}$, $J(G_{(t)})$,
  $G_{(t)} \setminus J(G_{(t)})$, almost uniformly resolvable decompositions, fiber cliques
  $K_t^x$, and $\overline{H}$.

## Source correspondence

- Section 1 (`\label{intro}`, lines 93--111), Section 3 (lines 167--245), and Section 4
  (lines 442--460) of `main.tex` (`arXiv:2504.15148`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_15148

open SimpleGraph

/-! ### Canonical Model Graphs -/

/-- The canonical complete graph $K_2$ on `Fin 2`. -/
def k2Graph : SimpleGraph (Fin 2) := completeGraph (Fin 2)
theorem k2Graph_def : k2Graph = completeGraph (Fin 2) := by rfl
@[simp, grind =] theorem k2Graph_adj (u v : Fin 2) : k2Graph.Adj u v ↔ u ≠ v := by rfl

/-- Decidability of adjacency in `k2Graph`. -/
instance instDecidableRelK2GraphAdj : DecidableRel k2Graph.Adj :=
  fun u v ↦ decidable_of_iff' _ (k2Graph_adj u v)

/-- The canonical $n$-star graph $K_{1, n}$ on `Fin (n + 1)` with center `0`. -/
def starK1n (n : ℕ) : SimpleGraph (Fin (n + 1)) := starGraph 0
theorem starK1n_def (n : ℕ) : starK1n n = starGraph 0 := by rfl
@[simp, grind =] theorem starK1n_adj {n : ℕ} (u v : Fin (n + 1)) :
    (starK1n n).Adj u v ↔ u ≠ v ∧ (u = 0 ∨ v = 0) := by exact starGraph_adj

/-- Decidability of adjacency in `starK1n n`. -/
instance instDecidableRelStarK1nAdj (n : ℕ) : DecidableRel (starK1n n).Adj :=
  fun u v ↦ decidable_of_iff' _ (starK1n_adj u v)

/-! ### $H$-Factors -/

section HFactor

variable {V V' W W' ι : Type*}

/-- A spanning subgraph `F` of `G` is an `$H$-factor` if `V` admits a finite partition into
blocks of `G.Subgraph` each isomorphic to `H` whose spanning-subgraph supremum equals `F`. -/
def IsHFactor (G : SimpleGraph V) (H : SimpleGraph W) (F : SimpleGraph V) : Prop :=
  ∃ (k : ℕ) (B : Fin k → G.Subgraph), (∀ b, Nonempty ((B b).coe ≃g H)) ∧
    Pairwise (fun b₁ b₂ ↦ Disjoint (B b₁).verts (B b₂).verts) ∧
    (⋃ b, (B b).verts) = Set.univ ∧ (⨆ b, (B b).spanningCoe) = F

theorem isHFactor_def (G : SimpleGraph V) (H : SimpleGraph W) (F : SimpleGraph V) :
    IsHFactor G H F = ∃ (k : ℕ) (B : Fin k → G.Subgraph), (∀ b, Nonempty ((B b).coe ≃g H)) ∧
      Pairwise (fun b₁ b₂ ↦ Disjoint (B b₁).verts (B b₂).verts) ∧
      (⋃ b, (B b).verts) = Set.univ ∧ (⨆ b, (B b).spanningCoe) = F := by rfl

@[simp, grind =] theorem isHFactor_iff {G : SimpleGraph V} {H : SimpleGraph W}
    {F : SimpleGraph V} :
    IsHFactor G H F ↔ ∃ (k : ℕ) (B : Fin k → G.Subgraph), (∀ b, Nonempty ((B b).coe ≃g H)) ∧
      Pairwise (fun b₁ b₂ ↦ Disjoint (B b₁).verts (B b₂).verts) ∧
      (⋃ b, (B b).verts) = Set.univ ∧ (⨆ b, (B b).spanningCoe) = F := by rfl

/-- Every $H$-factor `F` of `G` is a subgraph of `G` (`F ≤ G`). -/
theorem IsHFactor.le {G : SimpleGraph V} {H : SimpleGraph W} {F : SimpleGraph V}
    (h : IsHFactor G H F) : F ≤ G := by
  obtain ⟨k, B, -, -, -, rfl⟩ := h; exact iSup_le fun b ↦ (B b).spanningCoe_le

private def liftSubgraphOfLE {G G' : SimpleGraph V} (hle : G ≤ G') (S : G.Subgraph) :
    G'.Subgraph :=
  { verts := S.verts, Adj := S.Adj, adj_sub := fun h ↦ hle (S.adj_sub h),
    edge_vert := S.edge_vert, symm := S.symm }

/-- Monotonicity of `IsHFactor` in the ambient graph `G ≤ G'`. -/
theorem IsHFactor.mono {G G' : SimpleGraph V} {H : SimpleGraph W} {F : SimpleGraph V}
    (h : IsHFactor G H F) (hle : G ≤ G') : IsHFactor G' H F := by
  obtain ⟨k, B, hiso, hdisj, hcov, hsup⟩ := h
  exact ⟨k, fun b ↦ liftSubgraphOfLE hle (B b), hiso, hdisj, hcov, hsup⟩

private def mapSubgraphIso {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') (S : G.Subgraph) : G'.Subgraph :=
  { verts := e.symm ⁻¹' S.verts, Adj := fun u' v' ↦ S.Adj (e.symm u') (e.symm v'),
    adj_sub := fun h ↦ by simpa using e.symm.map_adj_iff.mp (S.adj_sub h),
    edge_vert := S.edge_vert, symm := ⟨fun _ _ h ↦ S.adj_symm h⟩ }

private def mapSubgraphIsoCoe {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') (S : G.Subgraph) : (mapSubgraphIso e S).coe ≃g S.coe where
  toFun u' := ⟨e.symm u'.1, u'.2⟩
  invFun u := ⟨e u.1, by change e.symm (e u.1) ∈ S.verts; rw [e.symm_apply_apply]; exact u.2⟩
  left_inv u' := Subtype.ext (e.apply_symm_apply u'.1)
  right_inv u := Subtype.ext (e.symm_apply_apply u.1)
  map_rel_iff' := Iff.rfl

/-- Transporting an $H$-factor along graph isomorphisms `eG : G ≃g G'` and `eH : H ≃g H'`. -/
theorem IsHFactor.congr {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'} {F : SimpleGraph V}
    (h : IsHFactor G H F) (eG : G ≃g G') (eH : H ≃g H') :
    IsHFactor G' H' (F.map eG.toEquiv.toEmbedding) := by
  obtain ⟨k, B, hiso, hdisj, hcov, hsup⟩ := h
  refine ⟨k, fun b ↦ mapSubgraphIso eG (B b), fun b ↦ ?_, fun b₁ b₂ hne ↦ ?_, ?_, ?_⟩
  · obtain ⟨eb⟩ := hiso b; exact ⟨(mapSubgraphIsoCoe eG (B b)).trans (eb.trans eH)⟩
  · dsimp only; rw [Set.disjoint_left]
    exact fun _ hv₁ hv₂ ↦ Set.disjoint_left.mp (hdisj hne) hv₁ hv₂
  · ext v'; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hv : eG.symm v' ∈ ⋃ b, (B b).verts := by rw [hcov]; trivial
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hv; exact ⟨b, hb⟩
  · ext u' v'
    rw [← comap_symm F eG.toEquiv, comap_adj, ← hsup, SimpleGraph.iSup_adj, SimpleGraph.iSup_adj]
    rfl

/-- Replacing the model graph `H` of an $H$-factor along an isomorphism `H ≃g H'`. -/
theorem IsHFactor.congr_model {G : SimpleGraph V} {H : SimpleGraph W} {H' : SimpleGraph W'}
    {F : SimpleGraph V} (h : IsHFactor G H F) (eH : H ≃g H') : IsHFactor G H' F := by
  obtain ⟨k, B, hiso, hdisj, hcov, hsup⟩ := h
  exact ⟨k, B, fun b ↦ ⟨(Classical.choice (hiso b)).trans eH⟩, hdisj, hcov, hsup⟩

/-- Constructing an $H$-factor from a finite vertex partition `S : ι → Set V` where every edge
of `F` lies inside a single part `S i` and each `F.induce (S i)` is isomorphic to `H`. -/
theorem IsHFactor.of_partition [Finite ι] {G F : SimpleGraph V} {H : SimpleGraph W}
    (S : ι → Set V) (hFG : F ≤ G) (hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    (hcov : (⋃ i, S i) = Set.univ) (hedges : ∀ ⦃u v : V⦄, F.Adj u v → ∃ i, u ∈ S i ∧ v ∈ S i)
    (hiso : ∀ i, Nonempty (F.induce (S i) ≃g H)) : IsHFactor G H F := by
  cases nonempty_fintype ι
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let B₀ : ι → G.Subgraph := fun i ↦
    { verts := S i, Adj := fun u v ↦ F.Adj u v ∧ u ∈ S i ∧ v ∈ S i,
      adj_sub := fun h ↦ hFG h.1, edge_vert := fun h ↦ h.2.1,
      symm := ⟨fun _ _ ⟨h1, hu, hv⟩ ↦ ⟨h1.symm, hv, hu⟩⟩ }
  refine ⟨Fintype.card ι, fun b ↦ B₀ (e b), fun b ↦ ?_,
    fun b₁ b₂ hne ↦ hdisj (e.injective.ne hne), ?_, ?_⟩
  · have hcoe : (B₀ (e b)).coe = F.induce (S (e b)) := by ext u v; simp [B₀, u.2, v.2]
    rw [hcoe]; exact hiso (e b)
  · ext v; simp only [B₀, Set.mem_iUnion, Set.mem_univ, iff_true]
    have hv : v ∈ ⋃ i, S i := by rw [hcov]; trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv; exact ⟨e.symm i, by simpa using hi⟩
  · ext u v; rw [SimpleGraph.iSup_adj]; constructor
    · rintro ⟨_, h1, -, -⟩; exact h1
    · intro huv; obtain ⟨i, hu, hv⟩ := hedges huv
      exact ⟨e.symm i, by simpa [B₀] using ⟨huv, hu, hv⟩⟩

private def fin2Other (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0
private theorem fin2Other_ne (i : Fin 2) : i ≠ fin2Other i := by fin_cases i <;> decide
private theorem eq_fin2Other_of_ne {i j : Fin 2} (h : i ≠ j) : j = fin2Other i := by
  fin_cases i <;> fin_cases j <;> simp_all [fin2Other]

/-- Every `k2Graph`-factor of `G` is a $1$-factor (`SimpleGraph.IsKFactor G F 1`). -/
theorem IsHFactor.isKFactor_k2Graph {G F : SimpleGraph V} (h : IsHFactor G k2Graph F) :
    G.IsKFactor F 1 := by
  refine ⟨h.le, fun v ↦ ?_⟩
  obtain ⟨k, B, hiso, hdisj, hcov, rfl⟩ := h
  have hv_mem : v ∈ ⋃ b, (B b).verts := by rw [hcov]; trivial
  obtain ⟨b, hv⟩ := Set.mem_iUnion.mp hv_mem; obtain ⟨eb⟩ := hiso b
  let i₀ : Fin 2 := eb ⟨v, hv⟩; let i₁ : Fin 2 := fin2Other i₀; let u : (B b).verts := eb.symm i₁
  suffices hns : (⨆ b', (B b').spanningCoe).neighborSet v = {u.1} by
    rw [hns, Set.encard_singleton, Nat.cast_one]
  ext w; rw [mem_neighborSet, SimpleGraph.iSup_adj, Set.mem_singleton_iff]; constructor
  · rintro ⟨b', hvw⟩
    have hbb' : b = b' := by
      by_contra hne; exact Set.disjoint_left.mp (hdisj hne) hv ((B b').edge_vert hvw)
    subst hbb'
    have hw : w ∈ (B b).verts := (B b).edge_vert hvw.symm
    have heq : eb ⟨w, hw⟩ = i₁ :=
      eq_fin2Other_of_ne ((k2Graph_adj _ _).mp (eb.map_adj_iff.mpr hvw))
    exact congrArg Subtype.val (eb.injective (heq.trans (eb.apply_symm_apply i₁).symm))
  · rintro rfl; refine ⟨b, ?_⟩
    have hadj : k2Graph.Adj (eb ⟨v, hv⟩) (eb u) := by
      rw [k2Graph_adj]; simpa [i₀, i₁, u] using fin2Other_ne i₀
    exact eb.map_adj_iff.mp hadj

private noncomputable def k2InducePairIso {G : SimpleGraph V} {μ : V → V}
    (hμ : G.IsOneFactor μ) {a b : V} (hab : μ a = b) :
    hμ.toSimpleGraph.induce {x : V | x ∈ (s(a, b) : Sym2 V)} ≃g k2Graph := by
  classical
  have hne : a ≠ b := hab ▸ (hμ.ne a).symm
  have hba : μ b = a := by rw [← hab, hμ.apply_apply]
  exact SimpleGraph.Iso.symm
    { toFun := fun i ↦ if i = 0 then ⟨a, Sym2.mem_mk_left a b⟩ else ⟨b, Sym2.mem_mk_right a b⟩
      invFun := fun x ↦ if x.1 = a then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> simp [hne.symm]
      right_inv := fun x ↦ by
        rcases Sym2.mem_iff.mp x.2 with hx | hx <;> ext <;> simp [hx, hne.symm]
      map_rel_iff' := fun {i j} ↦ by fin_cases i <;> fin_cases j <;> simp [hab, hba] }

/-- On a finite vertex type, being a `k2Graph`-factor is equivalent to `G.IsKFactor F 1`. -/
theorem isHFactor_k2Graph_iff [Finite V] {G F : SimpleGraph V} :
    IsHFactor G k2Graph F ↔ G.IsKFactor F 1 := by
  refine ⟨IsHFactor.isKFactor_k2Graph, fun h ↦ ?_⟩; classical
  obtain ⟨μ, hμ, rfl⟩ := isKFactor_one_iff_exists_isOneFactor.mp h
  let α := {e : Sym2 V // e ∈ hμ.toSimpleGraph.edgeSet}
  refine IsHFactor.of_partition (fun e : α ↦ {x : V | x ∈ e.1})
    hμ.isKFactor_toSimpleGraph.le ?_ ?_ ?_ ?_
  · intro e₁ e₂ hne; rw [Set.disjoint_left]; intro x hx₁ hx₂; apply hne; ext1
    have eq_sym (e : α) (hx : x ∈ e.1) : e.1 = s(x, μ x) := by
      rcases e with ⟨e_val, he⟩; change e_val = s(x, μ x); change x ∈ e_val at hx
      induction e_val using Sym2.ind with | _ a b =>
        rw [hμ.toSimpleGraph.mem_edgeSet, hμ.toSimpleGraph_adj] at he
        rcases Sym2.mem_iff.mp hx with rfl | rfl
        · rw [he]
        · rw [← he, hμ.apply_apply, Sym2.eq_swap]
    exact (eq_sym e₁ hx₁).trans (eq_sym e₂ hx₂).symm
  · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨⟨s(v, μ v), by rw [hμ.toSimpleGraph.mem_edgeSet, hμ.toSimpleGraph_adj]⟩,
      Sym2.mem_mk_left v (μ v)⟩
  · exact fun u v huv ↦ ⟨⟨s(u, v), hμ.toSimpleGraph.mem_edgeSet.mpr huv⟩,
      Sym2.mem_mk_left u v, Sym2.mem_mk_right u v⟩
  · rintro ⟨e, he⟩; induction e using Sym2.ind with | _ a b =>
      rw [hμ.toSimpleGraph.mem_edgeSet, hμ.toSimpleGraph_adj] at he
      exact ⟨k2InducePairIso hμ he⟩

/-- The spanning subgraph induced by `SimpleGraph.IsOneFactor G μ` on a finite vertex type is a
`k2Graph`-factor of `G`. -/
theorem IsOneFactor.isHFactor_k2Graph [Finite V] {G : SimpleGraph V} {μ : V → V}
    (hμ : G.IsOneFactor μ) : IsHFactor G k2Graph hμ.toSimpleGraph :=
  isHFactor_k2Graph_iff.mpr hμ.isKFactor_toSimpleGraph

end HFactor

/-! ### Uniformly Resolvable Decompositions -/

section URD

variable {V V' U₁ U₁' U₂ U₂' : Type*}

/-- A pair of factor families `(F₁, F₂)` is an `$(H_1, H_2)$-uniformly resolvable decomposition`
of `G` with `r` factors of `H₁` and `s` factors of `H₂`. -/
def IsURD (G : SimpleGraph V) (H₁ : SimpleGraph U₁) (H₂ : SimpleGraph U₂)
    {r s : ℕ} (F₁ : Fin r → SimpleGraph V) (F₂ : Fin s → SimpleGraph V) : Prop :=
  (∀ i, IsHFactor G H₁ (F₁ i)) ∧ (∀ j, IsHFactor G H₂ (F₂ j)) ∧
  Pairwise (fun a b : Fin r ⊕ Fin s ↦ Disjoint (Sum.elim F₁ F₂ a) (Sum.elim F₁ F₂ b)) ∧
  (⨆ a : Fin r ⊕ Fin s, Sum.elim F₁ F₂ a) = G

theorem isURD_def (G : SimpleGraph V) (H₁ : SimpleGraph U₁) (H₂ : SimpleGraph U₂)
    {r s : ℕ} (F₁ : Fin r → SimpleGraph V) (F₂ : Fin s → SimpleGraph V) :
    IsURD G H₁ H₂ F₁ F₂ = ((∀ i, IsHFactor G H₁ (F₁ i)) ∧ (∀ j, IsHFactor G H₂ (F₂ j)) ∧
      Pairwise (fun a b : Fin r ⊕ Fin s ↦ Disjoint (Sum.elim F₁ F₂ a) (Sum.elim F₁ F₂ b)) ∧
      (⨆ a : Fin r ⊕ Fin s, Sum.elim F₁ F₂ a) = G) := by rfl

@[simp, grind =] theorem isURD_iff {G : SimpleGraph V} {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂}
    {r s : ℕ} {F₁ : Fin r → SimpleGraph V} {F₂ : Fin s → SimpleGraph V} :
    IsURD G H₁ H₂ F₁ F₂ ↔ (∀ i, IsHFactor G H₁ (F₁ i)) ∧ (∀ j, IsHFactor G H₂ (F₂ j)) ∧
      Pairwise (fun a b : Fin r ⊕ Fin s ↦ Disjoint (Sum.elim F₁ F₂ a) (Sum.elim F₁ F₂ b)) ∧
      (⨆ a : Fin r ⊕ Fin s, Sum.elim F₁ F₂ a) = G := by rfl

/-- Existence of an $(H_1, H_2)$-uniformly resolvable decomposition of `G` into `r` classes of
`H₁` and `s` classes of `H₂`. -/
def HasURD (G : SimpleGraph V) (H₁ : SimpleGraph U₁) (H₂ : SimpleGraph U₂) (r s : ℕ) : Prop :=
  ∃ (F₁ : Fin r → SimpleGraph V) (F₂ : Fin s → SimpleGraph V), IsURD G H₁ H₂ F₁ F₂

theorem hasURD_def (G : SimpleGraph V) (H₁ : SimpleGraph U₁) (H₂ : SimpleGraph U₂) (r s : ℕ) :
    HasURD G H₁ H₂ r s =
      ∃ (F₁ : Fin r → SimpleGraph V) (F₂ : Fin s → SimpleGraph V), IsURD G H₁ H₂ F₁ F₂ := by rfl

@[simp, grind =] theorem hasURD_iff {G : SimpleGraph V} {H₁ : SimpleGraph U₁}
    {H₂ : SimpleGraph U₂} {r s : ℕ} : HasURD G H₁ H₂ r s ↔
      ∃ (F₁ : Fin r → SimpleGraph V) (F₂ : Fin s → SimpleGraph V), IsURD G H₁ H₂ F₁ F₂ := by rfl

/-- Existence of an $(H_1, H_2)$-uniformly resolvable decomposition of `completeGraph (Fin v)`. -/
def HasCompleteURD (H₁ : SimpleGraph U₁) (H₂ : SimpleGraph U₂) (v r s : ℕ) : Prop :=
  HasURD (completeGraph (Fin v)) H₁ H₂ r s
theorem hasCompleteURD_def (H₁ : SimpleGraph U₁) (H₂ : SimpleGraph U₂) (v r s : ℕ) :
    HasCompleteURD H₁ H₂ v r s = HasURD (completeGraph (Fin v)) H₁ H₂ r s := by rfl
@[simp, grind =] theorem hasCompleteURD_iff {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂}
    {v r s : ℕ} : HasCompleteURD H₁ H₂ v r s ↔ HasURD (completeGraph (Fin v)) H₁ H₂ r s := by rfl

private theorem hasURD_map {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂} {r s : ℕ}
    (h : HasURD G H₁ H₂ r s) (e : G ≃g G') : HasURD G' H₁ H₂ r s := by
  obtain ⟨F₁, F₂, hF₁, hF₂, hdisj, hsup⟩ := h; let f := e.toEquiv.toEmbedding
  refine ⟨fun i ↦ (F₁ i).map f, fun j ↦ (F₂ j).map f,
    fun i ↦ (hF₁ i).congr e Iso.refl, fun j ↦ (hF₂ j).congr e Iso.refl, fun a b hab ↦ ?_, ?_⟩
  · dsimp only; rw [SimpleGraph.disjoint_left]; intro u' v' ha hb
    obtain ⟨u, rfl⟩ := e.surjective u'; obtain ⟨v, rfl⟩ := e.surjective v'
    have hmap (c : Fin r ⊕ Fin s) :
        Sum.elim (fun i ↦ (F₁ i).map f) (fun j ↦ (F₂ j).map f) c = (Sum.elim F₁ F₂ c).map f := by
      cases c <;> rfl
    rw [hmap] at ha hb
    exact SimpleGraph.disjoint_left.mp (hdisj hab) u v (map_adj_apply.mp ha) (map_adj_apply.mp hb)
  · ext u' v'; obtain ⟨u, rfl⟩ := e.surjective u'; obtain ⟨v, rfl⟩ := e.surjective v'
    have hsup_adj : (⨆ c, Sum.elim F₁ F₂ c).Adj u v ↔ G.Adj u v := by rw [hsup]
    rw [SimpleGraph.iSup_adj, e.map_adj_iff, ← hsup_adj, SimpleGraph.iSup_adj]
    exact exists_congr fun c ↦ by cases c <;> exact map_adj_apply

/-- Graph isomorphisms preserve and reflect `HasURD`. -/
theorem HasURD.congr {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂} {r s : ℕ} (e : G ≃g G') :
    HasURD G H₁ H₂ r s ↔ HasURD G' H₁ H₂ r s :=
  ⟨fun h ↦ hasURD_map h e, fun h ↦ hasURD_map h e.symm⟩

/-- Isomorphisms of block models `H₁ ≃g H₁'` and `H₂ ≃g H₂'` preserve and reflect `HasURD`. -/
theorem HasURD.congr_blocks {G : SimpleGraph V} {H₁ : SimpleGraph U₁} {H₁' : SimpleGraph U₁'}
    {H₂ : SimpleGraph U₂} {H₂' : SimpleGraph U₂'} {r s : ℕ} (e₁ : H₁ ≃g H₁') (e₂ : H₂ ≃g H₂') :
    HasURD G H₁ H₂ r s ↔ HasURD G H₁' H₂' r s :=
  ⟨fun ⟨F₁, F₂, h₁, h₂, hd, hs⟩ ↦
    ⟨F₁, F₂, fun i ↦ (h₁ i).congr_model e₁, fun j ↦ (h₂ j).congr_model e₂, hd, hs⟩,
   fun ⟨F₁, F₂, h₁, h₂, hd, hs⟩ ↦
    ⟨F₁, F₂, fun i ↦ (h₁ i).congr_model e₁.symm, fun j ↦ (h₂ j).congr_model e₂.symm, hd, hs⟩⟩

/-- For any finite `V` with `Fintype.card V = v`, `HasCompleteURD H₁ H₂ v r s` is equivalent to
`HasURD (completeGraph V) H₁ H₂ r s`. -/
theorem hasCompleteURD_iff_of_card_eq [Fintype V] {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂}
    {v r s : ℕ} (hv : Fintype.card V = v) :
    HasCompleteURD H₁ H₂ v r s ↔ HasURD (completeGraph V) H₁ H₂ r s :=
  HasURD.congr (Iso.completeGraph (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hv])))

/-- Characterization of `HasURD G H₁ H₂ r 0` when the second factor count is zero. -/
theorem hasURD_zero_right_iff {G : SimpleGraph V} {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂}
    {r : ℕ} : HasURD G H₁ H₂ r 0 ↔ ∃ F₁ : Fin r → SimpleGraph V,
      (∀ i, IsHFactor G H₁ (F₁ i)) ∧
      Pairwise (fun i₁ i₂ ↦ Disjoint (F₁ i₁) (F₁ i₂)) ∧ (⨆ i, F₁ i) = G := by
  refine ⟨fun ⟨F₁, _, hF₁, _, hd, hs⟩ ↦ ⟨F₁, hF₁, fun _ _ h ↦ hd (Sum.inl_injective.ne h),
    by rw [iSup_sum] at hs; simpa using hs⟩, fun ⟨F₁, hF₁, hd, hs⟩ ↦
    ⟨F₁, Fin.elim0, hF₁, fun j ↦ j.elim0, ?_, by rw [iSup_sum]; simpa using hs⟩⟩
  rintro (i₁ | j₁) (i₂ | j₂) hne
  · exact hd (fun h ↦ hne (congrArg Sum.inl h))
  · exact j₂.elim0
  · exact j₁.elim0
  · exact j₁.elim0

/-- Characterization of `HasURD G H₁ H₂ 0 s` when the first factor count is zero. -/
theorem hasURD_zero_left_iff {G : SimpleGraph V} {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂}
    {s : ℕ} : HasURD G H₁ H₂ 0 s ↔ ∃ F₂ : Fin s → SimpleGraph V,
      (∀ j, IsHFactor G H₂ (F₂ j)) ∧
      Pairwise (fun j₁ j₂ ↦ Disjoint (F₂ j₁) (F₂ j₂)) ∧ (⨆ j, F₂ j) = G := by
  refine ⟨fun ⟨_, F₂, _, hF₂, hd, hs⟩ ↦ ⟨F₂, hF₂, fun _ _ h ↦ hd (Sum.inr_injective.ne h),
    by rw [iSup_sum] at hs; simpa using hs⟩, fun ⟨F₂, hF₂, hd, hs⟩ ↦
    ⟨Fin.elim0, F₂, fun i ↦ i.elim0, hF₂, ?_, by rw [iSup_sum]; simpa using hs⟩⟩
  rintro (i₁ | j₁) (i₂ | j₂) hne
  · exact i₁.elim0
  · exact i₁.elim0
  · exact i₂.elim0
  · exact hd (fun h ↦ hne (congrArg Sum.inr h))

/-- On a finite vertex type, `HasURD G k2Graph H₂ r 0` holds iff `G.IsKFactorable 1 r`. -/
theorem hasURD_k2Graph_zero_right_iff [Finite V] {G : SimpleGraph V} {H₂ : SimpleGraph U₂}
    {r : ℕ} : HasURD G k2Graph H₂ r 0 ↔ G.IsKFactorable 1 r := by
  rw [hasURD_zero_right_iff, isKFactorable_iff]; refine exists_congr fun F₁ ↦ ?_
  rw [isKFactorization_iff]
  exact and_congr_left fun _ ↦ forall_congr' fun _ ↦ isHFactor_k2Graph_iff

/-- For `2 ≤ v`, a `(K₂, H₂)`-URD of `K_v` with `s = 0` (`r = v - 1` `1`-factors) exists if and
only if `v` is even. -/
theorem hasCompleteURD_k2Graph_zero_right_iff_even {H₂ : SimpleGraph U₂} {v : ℕ} (hv : 2 ≤ v) :
    HasCompleteURD k2Graph H₂ v (v - 1) 0 ↔ Even v := by
  rw [hasCompleteURD_iff, hasURD_k2Graph_zero_right_iff]
  refine ⟨fun ⟨F, hF⟩ ↦ ?_, fun hev ↦ ?_⟩
  · simpa using even_card_of_isKFactor_one (hF.isKFactor ⟨0, by omega⟩)
  · obtain ⟨F, hF⟩ := exists_isKFactorization_top_of_even_card (V := Fin v) (by simpa using hev)
    exact ⟨F ∘ finCongr (by simp), hF.comp_equiv (finCongr (by simp))⟩

/-- The edgeless graph `⊥` admits a trivial `(0, 0)` uniformly resolvable decomposition. -/
theorem hasURD_bot_zero_zero (H₁ : SimpleGraph U₁) (H₂ : SimpleGraph U₂) :
    HasURD (⊥ : SimpleGraph V) H₁ H₂ 0 0 :=
  hasURD_zero_right_iff.mpr ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩

/-- Rewriting factor counts along equalities `r = r'` and `s = s'`. -/
theorem HasURD.cast_counts {G : SimpleGraph V} {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂}
    {r r' s s' : ℕ} (hr : r = r') (hs : s = s') (h : HasURD G H₁ H₂ r s) :
    HasURD G H₁ H₂ r' s' := by subst hr hs; exact h

/-- Combining uniformly resolvable decompositions of two edge-disjoint graphs `G₁` and `G₂`. -/
theorem HasURD.sup_of_disjoint {G₁ G₂ : SimpleGraph V} {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂}
    {r₁ s₁ r₂ s₂ : ℕ} (hd : Disjoint G₁ G₂)
    (h₁ : HasURD G₁ H₁ H₂ r₁ s₁) (h₂ : HasURD G₂ H₁ H₂ r₂ s₂) :
    HasURD (G₁ ⊔ G₂) H₁ H₂ (r₁ + r₂) (s₁ + s₂) := by
  obtain ⟨F₁₁, F₁₂, hF₁₁, hF₁₂, hdisj₁, hsup₁⟩ := h₁
  obtain ⟨F₂₁, F₂₂, hF₂₁, hF₂₂, hdisj₂, hsup₂⟩ := h₂
  let F₁ : Fin (r₁ + r₂) → SimpleGraph V := Fin.addCases F₁₁ F₂₁
  let F₂ : Fin (s₁ + s₂) → SimpleGraph V := Fin.addCases F₁₂ F₂₂
  let e : (Fin r₁ ⊕ Fin s₁) ⊕ (Fin r₂ ⊕ Fin s₂) ≃ Fin (r₁ + r₂) ⊕ Fin (s₁ + s₂) :=
    { toFun := Sum.elim (Sum.map (Fin.castAdd r₂) (Fin.castAdd s₂))
        (Sum.map (Fin.natAdd r₁) (Fin.natAdd s₁))
      invFun := Sum.elim (Fin.addCases (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inl))
        (Fin.addCases (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inr))
      left_inv := by rintro ((i₁ | j₁) | (i₂ | j₂)) <;> simp
      right_inv := Sum.rec (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp))
        (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp)) }
  have he_apply : ∀ x : (Fin r₁ ⊕ Fin s₁) ⊕ (Fin r₂ ⊕ Fin s₂),
      Sum.elim F₁ F₂ (e x) = Sum.elim (Sum.elim F₁₁ F₁₂) (Sum.elim F₂₁ F₂₂) x := by
    rintro ((i₁ | j₁) | (i₂ | j₂)) <;> simp [e, F₁, F₂]
  have hle₁ : ∀ a₁ : Fin r₁ ⊕ Fin s₁, Sum.elim F₁₁ F₁₂ a₁ ≤ G₁ :=
    Sum.rec (fun i₁ ↦ (hF₁₁ i₁).le) (fun j₁ ↦ (hF₁₂ j₁).le)
  have hle₂ : ∀ a₂ : Fin r₂ ⊕ Fin s₂, Sum.elim F₂₁ F₂₂ a₂ ≤ G₂ :=
    Sum.rec (fun i₂ ↦ (hF₂₁ i₂).le) (fun j₂ ↦ (hF₂₂ j₂).le)
  refine ⟨F₁, F₂, Fin.addCases (fun i₁ ↦ by simpa [F₁] using (hF₁₁ i₁).mono le_sup_left)
      (fun i₂ ↦ by simpa [F₁] using (hF₂₁ i₂).mono le_sup_right),
    Fin.addCases (fun j₁ ↦ by simpa [F₂] using (hF₁₂ j₁).mono le_sup_left)
      (fun j₂ ↦ by simpa [F₂] using (hF₂₂ j₂).mono le_sup_right), fun u v huv ↦ ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective u; obtain ⟨y, rfl⟩ := e.surjective v
    have hxy : x ≠ y := fun h ↦ huv (congrArg e h)
    rw [he_apply, he_apply]; rcases x with a₁ | a₂ <;> rcases y with b₁ | b₂
    · exact hdisj₁ (fun h ↦ hxy (congrArg Sum.inl h))
    · exact hd.mono (hle₁ a₁) (hle₂ b₂)
    · exact (hd.mono (hle₁ b₁) (hle₂ a₂)).symm
    · exact hdisj₂ (fun h ↦ hxy (congrArg Sum.inr h))
  · rw [← e.iSup_comp]; simp_rw [he_apply]; rw [iSup_sum]
    simp only [Sum.elim_inl, Sum.elim_inr, hsup₁, hsup₂]

/-- Combining uniformly resolvable decompositions across a `Fin t`-indexed family of pairwise
edge-disjoint graphs. -/
theorem HasURD.iSup_fin {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂}
    {t : ℕ} {G : Fin t → SimpleGraph V} (hd : Pairwise (fun i j ↦ Disjoint (G i) (G j)))
    {r s : Fin t → ℕ} (h : ∀ i, HasURD (G i) H₁ H₂ (r i) (s i)) :
    HasURD (⨆ i, G i) H₁ H₂ (∑ i, r i) (∑ i, s i) := by
  induction t with
  | zero =>
    simp only [iSup_of_empty, Finset.univ_eq_empty, Finset.sum_empty]
    exact hasURD_bot_zero_zero H₁ H₂
  | succ t ih =>
    have hsup_eq : (⨆ i : Fin (t + 1), G i) = G 0 ⊔ (⨆ i : Fin t, G i.succ) := by
      ext u v; simp only [SimpleGraph.iSup_adj, sup_adj, Fin.exists_fin_succ]
    have hd_succ : Pairwise (fun i j : Fin t ↦ Disjoint (G i.succ) (G j.succ)) :=
      fun _ _ hij ↦ hd ((Fin.succ_injective t).ne hij)
    have hd0 : Disjoint (G 0) (⨆ i : Fin t, G i.succ) :=
      disjoint_iSup_iff.mpr fun i ↦ hd (Fin.succ_ne_zero i).symm
    rw [hsup_eq, Fin.sum_univ_succ, Fin.sum_univ_succ]
    exact HasURD.sup_of_disjoint hd0 (h 0) (ih hd_succ (fun i ↦ h i.succ))

end URD

/-! ### Weighted Graphs, Difference Subgraphs, AURD, and Inner Cliques -/

section Weighted

variable {V V' ι U₁ U₂ : Type*}

/-- The weighted graph $G_{(t)}$ on `V × ZMod t` given by `G.lexProd ⊥`. -/
def weightedGraph (G : SimpleGraph V) (t : ℕ) : SimpleGraph (V × ZMod t) :=
  G.lexProd (⊥ : SimpleGraph (ZMod t))
theorem weightedGraph_def (G : SimpleGraph V) (t : ℕ) :
    weightedGraph G t = G.lexProd (⊥ : SimpleGraph (ZMod t)) := by rfl
@[simp, grind =] theorem weightedGraph_adj {G : SimpleGraph V} {t : ℕ} {p q : V × ZMod t} :
    (weightedGraph G t).Adj p q ↔ G.Adj p.1 q.1 := by simp [weightedGraph, lexProd_adj]
theorem weightedGraph_mono {G₁ G₂ : SimpleGraph V} {t : ℕ} (h : G₁ ≤ G₂) :
    weightedGraph G₁ t ≤ weightedGraph G₂ t :=
  fun _ _ hpq ↦ weightedGraph_adj.mpr (h (weightedGraph_adj.mp hpq))
@[simp] theorem weightedGraph_bot (t : ℕ) : weightedGraph (⊥ : SimpleGraph V) t = ⊥ := by
  exact bot_lexProd_bot
theorem weightedGraph_sup (G₁ G₂ : SimpleGraph V) (t : ℕ) :
    weightedGraph (G₁ ⊔ G₂) t = weightedGraph G₁ t ⊔ weightedGraph G₂ t := by
  ext p q; simp [weightedGraph_adj]
theorem weightedGraph_iSup (G : ι → SimpleGraph V) (t : ℕ) :
    weightedGraph (⨆ i, G i) t = ⨆ i, weightedGraph (G i) t := by
  ext p q; simp [weightedGraph_adj, SimpleGraph.iSup_adj]
@[simp] theorem weightedGraph_disjoint_iff {G₁ G₂ : SimpleGraph V} {t : ℕ} :
    Disjoint (weightedGraph G₁ t) (weightedGraph G₂ t) ↔ Disjoint G₁ G₂ := by
  rw [SimpleGraph.disjoint_left, SimpleGraph.disjoint_left]
  exact ⟨fun hd u v h₁ h₂ ↦
      hd (u, 0) (v, 0) (weightedGraph_adj.mpr h₁) (weightedGraph_adj.mpr h₂),
    fun hd p q h₁ h₂ ↦ hd p.1 q.1 (weightedGraph_adj.mp h₁) (weightedGraph_adj.mp h₂)⟩
theorem weightedGraph_disjoint_of_disjoint {G₁ G₂ : SimpleGraph V} {t : ℕ}
    (h : Disjoint G₁ G₂) : Disjoint (weightedGraph G₁ t) (weightedGraph G₂ t) :=
  weightedGraph_disjoint_iff.mpr h

/-- Graph isomorphism on `weightedGraph` induced by `e : G ≃g G'`. -/
def Iso.weightedGraphCongr {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') (t : ℕ) : weightedGraph G t ≃g weightedGraph G' t :=
  SimpleGraph.Iso.lexProdCongr e SimpleGraph.Iso.refl
@[simp, grind =] theorem Iso.weightedGraphCongr_apply {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') (t : ℕ) (p : V × ZMod t) : Iso.weightedGraphCongr e t p = (e p.1, p.2) := by rfl
@[simp] theorem Iso.weightedGraphCongr_symm {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') (t : ℕ) :
    (Iso.weightedGraphCongr e t).symm = Iso.weightedGraphCongr e.symm t := by
  exact SimpleGraph.Iso.lexProdCongr_symm e SimpleGraph.Iso.refl

/-- The zero-difference subgraph $J(G_{(t)})$ on `V × ZMod t`, joining `(x, i)` and `(y, i)`
whenever `G.Adj x y`. -/
def zeroDiffGraph (G : SimpleGraph V) (t : ℕ) : SimpleGraph (V × ZMod t) where
  Adj p q := G.Adj p.1 q.1 ∧ p.2 = q.2
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ ⟨h1, _⟩ ↦ G.loopless.irrefl _ h1⟩
theorem zeroDiffGraph_def (G : SimpleGraph V) (t : ℕ) :
    (zeroDiffGraph G t).Adj = fun p q ↦ G.Adj p.1 q.1 ∧ p.2 = q.2 := by rfl
@[simp, grind =] theorem zeroDiffGraph_adj {G : SimpleGraph V} {t : ℕ} {p q : V × ZMod t} :
    (zeroDiffGraph G t).Adj p q ↔ G.Adj p.1 q.1 ∧ p.2 = q.2 := by rfl
theorem zeroDiffGraph_le_weightedGraph (G : SimpleGraph V) (t : ℕ) :
    zeroDiffGraph G t ≤ weightedGraph G t :=
  fun _ _ hpq ↦ weightedGraph_adj.mpr (zeroDiffGraph_adj.mp hpq).1
theorem zeroDiffGraph_mono {G₁ G₂ : SimpleGraph V} {t : ℕ} (h : G₁ ≤ G₂) :
    zeroDiffGraph G₁ t ≤ zeroDiffGraph G₂ t :=
  fun _ _ hpq ↦ zeroDiffGraph_adj.mpr
    ⟨h (zeroDiffGraph_adj.mp hpq).1, (zeroDiffGraph_adj.mp hpq).2⟩
@[simp] theorem zeroDiffGraph_bot (t : ℕ) : zeroDiffGraph (⊥ : SimpleGraph V) t = ⊥ := by
  ext p q; simp
theorem zeroDiffGraph_sup (G₁ G₂ : SimpleGraph V) (t : ℕ) :
    zeroDiffGraph (G₁ ⊔ G₂) t = zeroDiffGraph G₁ t ⊔ zeroDiffGraph G₂ t := by
  ext p q; simp [zeroDiffGraph_adj, or_and_right]
theorem zeroDiffGraph_iSup (G : ι → SimpleGraph V) (t : ℕ) :
    zeroDiffGraph (⨆ i, G i) t = ⨆ i, zeroDiffGraph (G i) t := by
  ext p q; simp [zeroDiffGraph_adj, SimpleGraph.iSup_adj, exists_and_right]
@[simp] theorem zeroDiffGraph_disjoint_iff {G₁ G₂ : SimpleGraph V} {t : ℕ} :
    Disjoint (zeroDiffGraph G₁ t) (zeroDiffGraph G₂ t) ↔ Disjoint G₁ G₂ := by
  rw [SimpleGraph.disjoint_left, SimpleGraph.disjoint_left]
  exact ⟨fun hd u v h₁ h₂ ↦
      hd (u, 0) (v, 0) (zeroDiffGraph_adj.mpr ⟨h₁, rfl⟩) (zeroDiffGraph_adj.mpr ⟨h₂, rfl⟩),
    fun hd p q h₁ h₂ ↦ hd p.1 q.1 (zeroDiffGraph_adj.mp h₁).1 (zeroDiffGraph_adj.mp h₂).1⟩
theorem zeroDiffGraph_disjoint_of_disjoint {G₁ G₂ : SimpleGraph V} {t : ℕ}
    (h : Disjoint G₁ G₂) : Disjoint (zeroDiffGraph G₁ t) (zeroDiffGraph G₂ t) :=
  zeroDiffGraph_disjoint_iff.mpr h

/-- Graph isomorphism on `zeroDiffGraph` induced by `e : G ≃g G'`. -/
def Iso.zeroDiffGraphCongr {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') (t : ℕ) : zeroDiffGraph G t ≃g zeroDiffGraph G' t where
  toEquiv := Equiv.prodCongr e.toEquiv (Equiv.refl (ZMod t))
  map_rel_iff' := by intro p q; simp [zeroDiffGraph_adj, e.map_adj_iff]
@[simp, grind =] theorem Iso.zeroDiffGraphCongr_apply {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') (t : ℕ) (p : V × ZMod t) : Iso.zeroDiffGraphCongr e t p = (e p.1, p.2) := by rfl
@[simp] theorem Iso.zeroDiffGraphCongr_symm {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') (t : ℕ) :
    (Iso.zeroDiffGraphCongr e t).symm = Iso.zeroDiffGraphCongr e.symm t := by ext p : 1; rfl

/-- The nonzero-difference subgraph $G_{(t)} \setminus J(G_{(t)})$ on `V × ZMod t`, joining
`(x, i)` and `(y, j)` whenever `G.Adj x y` and `i ≠ j`. -/
def nonzeroDiffGraph (G : SimpleGraph V) (t : ℕ) : SimpleGraph (V × ZMod t) :=
  weightedGraph G t \ zeroDiffGraph G t
theorem nonzeroDiffGraph_def (G : SimpleGraph V) (t : ℕ) :
    nonzeroDiffGraph G t = weightedGraph G t \ zeroDiffGraph G t := by rfl
@[simp, grind =] theorem nonzeroDiffGraph_adj {G : SimpleGraph V} {t : ℕ} {p q : V × ZMod t} :
    (nonzeroDiffGraph G t).Adj p q ↔ G.Adj p.1 q.1 ∧ p.2 ≠ q.2 := by
  rw [nonzeroDiffGraph, sdiff_adj, weightedGraph_adj, zeroDiffGraph_adj]; tauto
theorem nonzeroDiffGraph_le_weightedGraph (G : SimpleGraph V) (t : ℕ) :
    nonzeroDiffGraph G t ≤ weightedGraph G t := by exact sdiff_le
theorem nonzeroDiffGraph_mono {G₁ G₂ : SimpleGraph V} {t : ℕ} (h : G₁ ≤ G₂) :
    nonzeroDiffGraph G₁ t ≤ nonzeroDiffGraph G₂ t :=
  fun _ _ hpq ↦ nonzeroDiffGraph_adj.mpr
    ⟨h (nonzeroDiffGraph_adj.mp hpq).1, (nonzeroDiffGraph_adj.mp hpq).2⟩
@[simp] theorem nonzeroDiffGraph_bot (t : ℕ) : nonzeroDiffGraph (⊥ : SimpleGraph V) t = ⊥ := by
  ext p q; simp
theorem nonzeroDiffGraph_sup (G₁ G₂ : SimpleGraph V) (t : ℕ) :
    nonzeroDiffGraph (G₁ ⊔ G₂) t = nonzeroDiffGraph G₁ t ⊔ nonzeroDiffGraph G₂ t := by
  ext p q; simp [nonzeroDiffGraph_adj, or_and_right]
theorem nonzeroDiffGraph_iSup (G : ι → SimpleGraph V) (t : ℕ) :
    nonzeroDiffGraph (⨆ i, G i) t = ⨆ i, nonzeroDiffGraph (G i) t := by
  ext p q; simp [nonzeroDiffGraph_adj, SimpleGraph.iSup_adj, exists_and_right]
theorem nonzeroDiffGraph_disjoint_of_disjoint {G₁ G₂ : SimpleGraph V} {t : ℕ}
    (h : Disjoint G₁ G₂) : Disjoint (nonzeroDiffGraph G₁ t) (nonzeroDiffGraph G₂ t) := by
  rw [SimpleGraph.disjoint_left] at h ⊢
  exact fun p q h₁ h₂ ↦ h p.1 q.1 (nonzeroDiffGraph_adj.mp h₁).1 (nonzeroDiffGraph_adj.mp h₂).1
theorem disjoint_nonzeroDiffGraph_zeroDiffGraph (G : SimpleGraph V) (t : ℕ) :
    Disjoint (nonzeroDiffGraph G t) (zeroDiffGraph G t) := by
  rw [SimpleGraph.disjoint_left]
  exact fun _ _ h₁ h₂ ↦ (nonzeroDiffGraph_adj.mp h₁).2 (zeroDiffGraph_adj.mp h₂).2
theorem nonzeroDiffGraph_sup_zeroDiffGraph (G : SimpleGraph V) (t : ℕ) :
    nonzeroDiffGraph G t ⊔ zeroDiffGraph G t = weightedGraph G t := by
  ext p q; by_cases hpq : p.2 = q.2 <;> simp [hpq]

/-- Graph isomorphism on `nonzeroDiffGraph` induced by `e : G ≃g G'`. -/
def Iso.nonzeroDiffGraphCongr {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') (t : ℕ) : nonzeroDiffGraph G t ≃g nonzeroDiffGraph G' t where
  toEquiv := Equiv.prodCongr e.toEquiv (Equiv.refl (ZMod t))
  map_rel_iff' := by intro p q; simp [nonzeroDiffGraph_adj, e.map_adj_iff]
@[simp, grind =] theorem Iso.nonzeroDiffGraphCongr_apply {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') (t : ℕ) (p : V × ZMod t) :
    Iso.nonzeroDiffGraphCongr e t p = (e p.1, p.2) := by rfl
@[simp] theorem Iso.nonzeroDiffGraphCongr_symm {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') (t : ℕ) :
    (Iso.nonzeroDiffGraphCongr e t).symm = Iso.nonzeroDiffGraphCongr e.symm t := by ext p : 1; rfl

/-- Existence of an almost uniformly resolvable decomposition
$(X, Y)\text{-}\mathrm{AURD}(G_{(t)}; r, s)$, i.e., `HasURD (nonzeroDiffGraph G t) X Y r s`. -/
def HasAURD (G : SimpleGraph V) (t : ℕ) (X : SimpleGraph U₁) (Y : SimpleGraph U₂) (r s : ℕ) :
    Prop := HasURD (nonzeroDiffGraph G t) X Y r s
theorem hasAURD_def (G : SimpleGraph V) (t : ℕ) (X : SimpleGraph U₁)
    (Y : SimpleGraph U₂) (r s : ℕ) :
    HasAURD G t X Y r s = HasURD (nonzeroDiffGraph G t) X Y r s := by rfl
@[simp, grind =] theorem hasAURD_iff {G : SimpleGraph V} {t : ℕ} {X : SimpleGraph U₁}
    {Y : SimpleGraph U₂} {r s : ℕ} :
    HasAURD G t X Y r s ↔ HasURD (nonzeroDiffGraph G t) X Y r s := by rfl
theorem HasAURD.congr {G : SimpleGraph V} {G' : SimpleGraph V'} {t : ℕ}
    {X : SimpleGraph U₁} {Y : SimpleGraph U₂} {r s : ℕ} (e : G ≃g G') :
    HasAURD G t X Y r s ↔ HasAURD G' t X Y r s :=
  HasURD.congr (Iso.nonzeroDiffGraphCongr e t)
theorem HasAURD.cast_counts {G : SimpleGraph V} {t : ℕ} {X : SimpleGraph U₁} {Y : SimpleGraph U₂}
    {r r' s s' : ℕ} (hr : r = r') (hs : s = s') (h : HasAURD G t X Y r s) :
    HasAURD G t X Y r' s' := HasURD.cast_counts hr hs h
theorem HasAURD.sup_of_disjoint {G₁ G₂ : SimpleGraph V} {t : ℕ}
    {X : SimpleGraph U₁} {Y : SimpleGraph U₂} {r₁ s₁ r₂ s₂ : ℕ} (hd : Disjoint G₁ G₂)
    (h₁ : HasAURD G₁ t X Y r₁ s₁) (h₂ : HasAURD G₂ t X Y r₂ s₂) :
    HasAURD (G₁ ⊔ G₂) t X Y (r₁ + r₂) (s₁ + s₂) := by
  rw [hasAURD_iff, nonzeroDiffGraph_sup]
  exact HasURD.sup_of_disjoint (nonzeroDiffGraph_disjoint_of_disjoint hd) h₁ h₂
theorem HasAURD.iSup_fin {t : ℕ} {X : SimpleGraph U₁} {Y : SimpleGraph U₂}
    {k : ℕ} {G : Fin k → SimpleGraph V} (hd : Pairwise (fun i j ↦ Disjoint (G i) (G j)))
    {r s : Fin k → ℕ} (h : ∀ i, HasAURD (G i) t X Y (r i) (s i)) :
    HasAURD (⨆ i, G i) t X Y (∑ i, r i) (∑ i, s i) := by
  rw [hasAURD_iff, nonzeroDiffGraph_iSup]
  exact HasURD.iSup_fin (fun _ _ hij ↦ nonzeroDiffGraph_disjoint_of_disjoint (hd hij)) h

/-- The inner fiber clique $K_t^x$ supported on `{x} × ZMod t` inside `V × ZMod t`. -/
def innerClique (V : Type*) (t : ℕ) (x : V) : SimpleGraph (V × ZMod t) where
  Adj p q := p.1 = x ∧ q.1 = x ∧ p.2 ≠ q.2
  symm := ⟨fun _ _ ⟨hp, hq, hne⟩ ↦ ⟨hq, hp, hne.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, hne⟩ ↦ hne rfl⟩
theorem innerClique_def (V : Type*) (t : ℕ) (x : V) :
    (innerClique V t x).Adj = fun p q ↦ p.1 = x ∧ q.1 = x ∧ p.2 ≠ q.2 := by rfl
@[simp, grind =] theorem innerClique_adj {t : ℕ} {x : V} {p q : V × ZMod t} :
    (innerClique V t x).Adj p q ↔ p.1 = x ∧ q.1 = x ∧ p.2 ≠ q.2 := by rfl
theorem pairwise_disjoint_innerClique (V : Type*) (t : ℕ) :
    Pairwise (fun x y : V ↦ Disjoint (innerClique V t x) (innerClique V t y)) := by
  intro x y hxy; rw [SimpleGraph.disjoint_left]
  exact fun _ _ hx hy ↦ hxy ((innerClique_adj.mp hx).1.symm.trans (innerClique_adj.mp hy).1)

/-- The union $\bigcup_{x \in V} K_t^x$ of all inner fiber cliques on `V × ZMod t`. -/
def innerCliquesUnion (V : Type*) (t : ℕ) : SimpleGraph (V × ZMod t) where
  Adj p q := p.1 = q.1 ∧ p.2 ≠ q.2
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ ⟨_, h2⟩ ↦ h2 rfl⟩
theorem innerCliquesUnion_def (V : Type*) (t : ℕ) :
    (innerCliquesUnion V t).Adj = fun p q ↦ p.1 = q.1 ∧ p.2 ≠ q.2 := by rfl
@[simp, grind =] theorem innerCliquesUnion_adj {t : ℕ} {p q : V × ZMod t} :
    (innerCliquesUnion V t).Adj p q ↔ p.1 = q.1 ∧ p.2 ≠ q.2 := by rfl
theorem iSup_innerClique_eq {t : ℕ} : (⨆ x : V, innerClique V t x) = innerCliquesUnion V t := by
  ext p q; simp only [SimpleGraph.iSup_adj, innerClique_adj, innerCliquesUnion_adj]
  exact ⟨fun ⟨_, rfl, hqx, hne⟩ ↦ ⟨hqx.symm, hne⟩, fun ⟨heq, hne⟩ ↦ ⟨p.1, rfl, heq.symm, hne⟩⟩
theorem disjoint_weightedGraph_innerCliquesUnion {t : ℕ} :
    Disjoint (weightedGraph (completeGraph V) t) (innerCliquesUnion V t) := by
  rw [SimpleGraph.disjoint_left]
  exact fun _ _ hw hi ↦ (weightedGraph_adj.mp hw) (innerCliquesUnion_adj.mp hi).1
theorem weightedGraph_sup_innerCliquesUnion {t : ℕ} :
    weightedGraph (completeGraph V) t ⊔ innerCliquesUnion V t = completeGraph (V × ZMod t) := by
  ext p q
  simp only [sup_adj, weightedGraph_adj, innerCliquesUnion_adj, top_adj, ne_eq, Prod.ext_iff]
  by_cases h1 : p.1 = q.1 <;> simp [h1]

/-- The complement subgraph $\overline{H} = K_{V \times \mathbb{Z}_t} \setminus H$ where
$H = K_{V(t)} \setminus J(K_{V(t)})$, combining difference-$0$ edges and inner fiber cliques. -/
def complementHGraph (V : Type*) (t : ℕ) : SimpleGraph (V × ZMod t) :=
  completeGraph (V × ZMod t) \ nonzeroDiffGraph (completeGraph V) t
theorem complementHGraph_def (V : Type*) (t : ℕ) :
    complementHGraph V t =
      completeGraph (V × ZMod t) \ nonzeroDiffGraph (completeGraph V) t := by rfl
@[simp, grind =] theorem complementHGraph_adj {t : ℕ} {p q : V × ZMod t} :
    (complementHGraph V t).Adj p q ↔ (p.1 ≠ q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ p.2 ≠ q.2) := by
  rw [complementHGraph, sdiff_adj, nonzeroDiffGraph_adj]; simp only [top_adj, ne_eq, Prod.ext_iff]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [h1, h2]
theorem complementHGraph_eq_sup {t : ℕ} :
    complementHGraph V t = zeroDiffGraph (completeGraph V) t ⊔ innerCliquesUnion V t := by
  ext p q; simp [complementHGraph_adj, zeroDiffGraph_adj, innerCliquesUnion_adj]
theorem disjoint_zeroDiffGraph_innerCliquesUnion {t : ℕ} :
    Disjoint (zeroDiffGraph (completeGraph V) t) (innerCliquesUnion V t) := by
  rw [SimpleGraph.disjoint_left]
  exact fun _ _ hz hi ↦ (zeroDiffGraph_adj.mp hz).1 (innerCliquesUnion_adj.mp hi).1
theorem disjoint_nonzeroDiffGraph_complementHGraph {t : ℕ} :
    Disjoint (nonzeroDiffGraph (completeGraph V) t) (complementHGraph V t) := by
  rw [SimpleGraph.disjoint_left]; intro p q h₁ h₂
  obtain ⟨hne1, hne2⟩ := nonzeroDiffGraph_adj.mp h₁
  rcases complementHGraph_adj.mp h₂ with ⟨_, heq2⟩ | ⟨heq1, _⟩
  · exact hne2 heq2
  · exact hne1 heq1
theorem nonzeroDiffGraph_sup_complementHGraph {t : ℕ} :
    nonzeroDiffGraph (completeGraph V) t ⊔ complementHGraph V t = completeGraph (V × ZMod t) := by
  ext p q
  simp only [sup_adj, nonzeroDiffGraph_adj, complementHGraph_adj, top_adj, ne_eq, Prod.ext_iff]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [h1, h2]

end Weighted

end Papers.arxiv_2504_15148
