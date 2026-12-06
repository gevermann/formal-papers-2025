module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Imran Allie, Brandon du Preez, Dean Reagon, and Adriana Roux, "Bounds on the propagation radius
in power domination", arXiv:2510.02211v2 (2026-01-21), https://arxiv.org/abs/2510.02211.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2510_02211.SharpnessGammaOne

/-!
# Sharpness of the Upper Bound on Propagation Radius for Minimum Degree at Least Three

Sharpness constructions $G(3, k)$ and $G(\delta, k)$ ($\delta \ge 4$) showing that for every
integer $\delta \ge 2$ there exist infinitely many graphs of order $n$ and minimum degree $\delta$
attaining $\mathrm{rad}_p(G) = n - \delta - 1$, formalizing Cases 2 and 4, Figures 3 and 4, and
the main sharpness theorem of Imran Allie, Brandon du Preez, Dean Reagon, and Adriana Roux,
*Bounds on the propagation radius in power domination* (`arXiv:2510.02211v2`).

## Main declarations

- **Case 2 ($\delta = 3$, $G(3, k)$)**: `Papers.arxiv_2510_02211.G3Vertex`,
  `Papers.arxiv_2510_02211.g3VertexEquiv`, `Papers.arxiv_2510_02211.g3Adj`,
  `Papers.arxiv_2510_02211.g3Graph`, `Papers.arxiv_2510_02211.card_g3Vertex`,
  `Papers.arxiv_2510_02211.minDegree_g3Graph`,
  `Papers.arxiv_2510_02211.isPowerDominatingSet_g3Graph_x`,
  `Papers.arxiv_2510_02211.propagationRadiusOf_g3Graph_x`,
  `Papers.arxiv_2510_02211.isPowerDominatingSet_g3Graph_y`,
  `Papers.arxiv_2510_02211.propagationRadiusOf_g3Graph_y`,
  `Papers.arxiv_2510_02211.not_isPowerDominatingSet_g3Graph_grid_zero`,
  `Papers.arxiv_2510_02211.isPowerDominatingSet_g3Graph_singleton_iff`,
  `Papers.arxiv_2510_02211.powerDominationNumber_g3Graph`,
  `Papers.arxiv_2510_02211.propagationRadius_g3Graph`,
  `Papers.arxiv_2510_02211.propagationRadius_g3Graph_eq_card_sub_minDegree_sub_one`.
- **Case 4 ($\delta \ge 4$, $G(\delta, k)$)**: `Papers.arxiv_2510_02211.GDeltaVertex`,
  `Papers.arxiv_2510_02211.gDeltaVertexEquiv`, `Papers.arxiv_2510_02211.gDeltaAdj`,
  `Papers.arxiv_2510_02211.gDeltaGraph`, `Papers.arxiv_2510_02211.gDeltaRevIso`,
  `Papers.arxiv_2510_02211.card_gDeltaVertex`, `Papers.arxiv_2510_02211.minDegree_gDeltaGraph`,
  `Papers.arxiv_2510_02211.isPowerDominatingSet_gDeltaGraph_u`,
  `Papers.arxiv_2510_02211.propagationRadiusOf_gDeltaGraph_u`,
  `Papers.arxiv_2510_02211.isPowerDominatingSet_gDeltaGraph_v`,
  `Papers.arxiv_2510_02211.propagationRadiusOf_gDeltaGraph_v`,
  `Papers.arxiv_2510_02211.isPowerDominatingSet_gDeltaGraph_x`,
  `Papers.arxiv_2510_02211.propagationRadiusOf_gDeltaGraph_x`,
  `Papers.arxiv_2510_02211.isPowerDominatingSet_gDeltaGraph_y`,
  `Papers.arxiv_2510_02211.propagationRadiusOf_gDeltaGraph_y`,
  `Papers.arxiv_2510_02211.isPowerDominatingSet_gDeltaGraph_singleton_iff`,
  `Papers.arxiv_2510_02211.powerDominationNumber_gDeltaGraph`,
  `Papers.arxiv_2510_02211.propagationRadius_gDeltaGraph`,
  `Papers.arxiv_2510_02211.propagationRadius_gDeltaGraph_eq_card_sub_minDegree_sub_one`.
- **Main sharpness theorem**:
  `Papers.arxiv_2510_02211.infinite_sharp_graphs_of_two_le_minDegree`.

## Source correspondence

- **Theorem 3.5** (`Bounds_on_the_propagation_radius_in_power_domination_v2.tex:225–444`):
  `Papers.arxiv_2510_02211.infinite_sharp_graphs_of_two_le_minDegree`,
  `Papers.arxiv_2510_02211.propagationRadius_g3Graph_eq_card_sub_minDegree_sub_one`,
  `Papers.arxiv_2510_02211.propagationRadius_gDeltaGraph_eq_card_sub_minDegree_sub_one`.
- **Figure 3** (`Bounds_on_the_propagation_radius_in_power_domination_v2.tex:295–351`):
  `Papers.arxiv_2510_02211.g3Graph`.
- **Figure 4** (`Bounds_on_the_propagation_radius_in_power_domination_v2.tex:361–441`):
  `Papers.arxiv_2510_02211.gDeltaGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_02211

open SimpleGraph

/-! ### Shared Proof Infrastructure -/

section Helpers

private lemma exists_other_unmonitored {V : Type*} (G : SimpleGraph V) (B : Set V)
    (a w c₁ c₂ : V) (hne : c₁ ≠ c₂) (hc₁ : c₁ ∉ B) (hc₂ : c₂ ∉ B)
    (ha₁ : G.Adj a c₁) (ha₂ : G.Adj a c₂) : ∃ c ∉ B, c ≠ w ∧ G.Adj a c :=
  (em (w = c₁)).elim (fun hw ↦ ⟨c₂, hc₂, hw ▸ hne.symm, ha₂⟩)
    (fun hw ↦ ⟨c₁, hc₁, Ne.symm hw, ha₁⟩)

private lemma zeroForcingStep_eq_insert {V : Type*} {G : SimpleGraph V} {B : Set V}
    {p w : V} (hzf : G.ZeroForces B p w)
    (hall : ∀ a ∈ B, ∀ b ∉ B, G.Adj a b → b = w ∨ ∃ c ∉ B, c ≠ b ∧ G.Adj a c) :
    G.zeroForcingStep B = insert w B := by
  ext b; simp only [mem_zeroForcingStep, Set.mem_insert_iff]
  refine ⟨fun h ↦ h.elim Or.inr fun ⟨a, haB, hbnotB, hadj, huniq⟩ ↦ ?_,
    fun h ↦ h.elim (fun hbw ↦ Or.inr ⟨p, hbw ▸ hzf⟩) Or.inl⟩
  exact (hall a haB b hbnotB hadj).elim Or.inl fun ⟨c, hcnot, hne, hadj'⟩ ↦
    absurd (huniq c hadj' hcnot) hne

private lemma not_isPowerDominatingSet_of_step_fixed {V : Type*} {G : SimpleGraph V}
    {S B : Set V} (hSB : G.setClosedNeighborSet S ⊆ B)
    (hfix : ∀ a ∈ B, ∀ b ∉ B, G.Adj a b → ∃ c ∉ B, c ≠ b ∧ G.Adj a c)
    {b₀ : V} (hb₀ : b₀ ∉ B) : ¬ IsPowerDominatingSet G S := by
  have hstep : G.zeroForcingStep B ⊆ B := fun b hb ↦ hb.elim id fun ⟨a, haB, hbnot, hadj, hu⟩ ↦
    let ⟨c, hcnot, hne, hadj'⟩ := hfix a haB b hbnot hadj; absurd (hu c hadj' hcnot) hne
  have hiter : ∀ n, (G.zeroForcingStep)^[n] (G.setClosedNeighborSet S) ⊆ B := fun n ↦
    Nat.rec hSB (fun _ ih ↦ (Function.iterate_succ_apply' _ _ _).symm ▸
      (zeroForcingStep_mono ih).trans hstep) n
  rw [isPowerDominatingSet_iff]; intro huniv
  rcases (mem_powerDomClosure G S b₀).mp (huniv ▸ Set.mem_univ b₀) with ⟨_ | n, hi⟩
  · exact (powerDomSeq_zero G S ▸ hi : b₀ ∈ (∅ : Set V))
  · exact hb₀ (hiter n hi)

private lemma isPowerDominatingSet_and_propagationRadiusOf_eq {V : Type*} [Finite V]
    {G : SimpleGraph V} {S : Set V} {r : ℕ} (hr : 2 ≤ r)
    (huniv : powerDomSeq G S r = Set.univ) (hnot : ∃ b : V, b ∉ powerDomSeq G S (r - 1)) :
    IsPowerDominatingSet G S ∧ propagationRadiusOf G S = r := by
  have hS : IsPowerDominatingSet G S := (isPowerDominatingSet_iff G S).mpr
    (Set.eq_univ_of_univ_subset (huniv ▸ powerDomSeq_subset_powerDomClosure G S r))
  refine ⟨hS, le_antisymm ((propagationRadiusOf_le_iff hS (by omega)).mpr huniv) ?_⟩
  by_contra hlt
  have heq := (propagationRadiusOf_le_iff hS (by omega : 1 ≤ r - 1)).mp (by omega)
  obtain ⟨b, hb⟩ := hnot; exact hb (heq ▸ Set.mem_univ b)

private lemma singleton_pds_mem_of_twins {V : Type*} [Finite V] {G : SimpleGraph V}
    {a b w : V} (hab : a ≠ b) (hN : G.neighborSet a \ {b} = G.neighborSet b \ {a})
    (hw : IsPowerDominatingSet G {w}) : w = a ∨ w = b ∨ G.Adj a w := by
  obtain ⟨c, hcN, hcab⟩ := hw.setClosedNeighborSet_inter_pair_nonempty hab hN
  rw [setClosedNeighborSet_singleton, mem_closedNeighborSet] at hcN
  rcases Set.mem_insert_iff.mp hcab with hca | hcb
  · rw [hca] at hcN
    exact hcN.elim (fun h ↦ Or.inl h.symm) (fun hadj ↦ Or.inr (Or.inr hadj.symm))
  · rw [Set.mem_singleton_iff.mp hcb] at hcN
    exact hcN.elim (Or.inr ∘ Or.inl ∘ Eq.symm) fun hadj ↦
      (em (w = a)).imp_right fun hwa ↦ Or.inr (((Set.ext_iff.mp hN w).mpr ⟨hadj.symm, hwa⟩).1)

private lemma powerDominationNumber_eq_one_of_singleton {V : Type*} [Finite V]
    {G : SimpleGraph V} {p : V} (hp : IsPowerDominatingSet G {p}) :
    powerDominationNumber G = 1 := by
  have : Nonempty V := ⟨p⟩
  exact le_antisymm (by simpa using powerDominationNumber_le_of_isPowerDominatingSet hp)
    (one_le_powerDominationNumber G)

private lemma propagationRadius_eq_of_forall_singleton {V : Type*} [Finite V]
    {G : SimpleGraph V} {p : V} (hp : IsPowerDominatingSet G {p}) {r : ℕ}
    (hrp : propagationRadiusOf G {p} = r)
    (hmin : ∀ w : V, IsPowerDominatingSet G {w} → r ≤ propagationRadiusOf G {w}) :
    propagationRadius G = r := by
  have hγ : powerDominationNumber G = 1 := powerDominationNumber_eq_one_of_singleton hp
  refine le_antisymm (hrp ▸ propagationRadius_le_propagationRadiusOf ⟨hp, by simp [hγ]⟩) ?_
  rw [le_propagationRadius_iff]; rintro S ⟨hSpds, hScard⟩
  obtain ⟨w, rfl⟩ := Set.ncard_eq_one.mp (hScard.trans hγ); exact hmin w hSpds

private lemma Iso.singleton_pds {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {p : V} (hp : IsPowerDominatingSet G {p}) : IsPowerDominatingSet H {e p} := by
  rw [← Set.image_singleton, Iso.isPowerDominatingSet_image_iff e]; exact hp

private lemma Iso.singleton_radius {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (p : V) : propagationRadiusOf H {e p} = propagationRadiusOf G {p} := by
  rw [← Set.image_singleton, Iso.propagationRadiusOf_image e]

private lemma three_le_degree_of_adj {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w a b c : V)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : G.Adj w a) (hb : G.Adj w b) (hc : G.Adj w c) : 3 ≤ G.degree w := by
  classical
  rw [← G.card_neighborFinset_eq_degree]
  have hsub : ({a, b, c} : Finset V) ⊆ G.neighborFinset w := fun q hq ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rw [G.mem_neighborFinset]; rcases hq with rfl | rfl | rfl <;> assumption
  exact le_trans (by simp [hab, hac, hbc]) (Finset.card_le_card hsub)

private lemma card_insert_three_map {α β : Type*} [DecidableEq β]
    {a b c : β} {s : Finset α} {f : α ↪ β} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : ∀ q, a ≠ f q) (hb : ∀ q, b ≠ f q) (hc : ∀ q, c ≠ f q) :
    (insert a (insert b (insert c (s.map f)))).card = s.card + 3 := by
  have ha_not : a ∉ insert b (insert c (s.map f)) := by
    simp only [Finset.mem_insert, Finset.mem_map]
    rintro (rfl | rfl | ⟨q, _, h⟩); exacts [hab rfl, hac rfl, ha q h.symm]
  have hb_not : b ∉ insert c (s.map f) := by
    simp only [Finset.mem_insert, Finset.mem_map]
    rintro (rfl | ⟨q, _, h⟩); exacts [hbc rfl, hb q h.symm]
  have hc_not : c ∉ s.map f := by
    simp only [Finset.mem_map]; rintro ⟨q, _, h⟩; exact hc q h.symm
  rw [Finset.card_insert_of_notMem ha_not, Finset.card_insert_of_notMem hb_not,
    Finset.card_insert_of_notMem hc_not, Finset.card_map]

private lemma fin_sharp_graph_of_carrier {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {n δ : ℕ}
    (hn : Fintype.card V = n) (hδ : H.minDegree = δ) (hrad : propagationRadius H = n - δ - 1) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.minDegree = δ ∧ propagationRadius G = n - δ - 1 := by
  let e : Fin n ≃ V := (Fintype.equivFinOfCardEq hn).symm
  exact ⟨H.comap e, inferInstance, (Iso.comap e H).minDegree_eq.trans hδ,
    (Iso.propagationRadius_eq (Iso.comap e H)).trans hrad⟩

end Helpers

/-! ### 1. Case 2 ($\delta = 3$): The Family $G(3, k)$ -/

section G3Family

/-- Vertex type of the sharpness graph $G(3, k)$ for minimum degree $\delta = 3$, consisting of
vertices `x`, `y`, and grid vertices `(i, j)` (`grid i j`) for `i : Fin k` and `j : Fin 3`. -/
inductive G3Vertex (k : ℕ) : Type
  | x | y | grid (i : Fin k) (j : Fin 3)
  deriving DecidableEq

/-- Canonical equivalence between `G3Vertex k` and `Fin 2 ⊕ (Fin k × Fin 3)`. -/
def g3VertexEquiv (k : ℕ) : G3Vertex k ≃ Fin 2 ⊕ (Fin k × Fin 3) where
  toFun | .x => Sum.inl 0 | .y => Sum.inl 1 | .grid i j => Sum.inr (i, j)
  invFun
    | Sum.inl ⟨0, _⟩ => .x | Sum.inl ⟨1, _⟩ => .y
    | Sum.inl ⟨n + 2, h⟩ => absurd h (by omega) | Sum.inr (i, j) => .grid i j
  left_inv w := by cases w <;> rfl
  right_inv s := by
    rcases s with ⟨_ | _ | n, h⟩ | ⟨i, j⟩ <;> first | rfl | exact absurd h (by omega)

/-- Finite type instance on `G3Vertex k`. -/
instance instFintypeG3Vertex (k : ℕ) : Fintype (G3Vertex k) :=
  Fintype.ofEquiv (Fin 2 ⊕ (Fin k × Fin 3)) (g3VertexEquiv k).symm

/-- The graph $G(3, k)$ has order $3k + 2$. -/
theorem card_g3Vertex (k : ℕ) : Fintype.card (G3Vertex k) = 3 * k + 2 := by
  rw [Fintype.card_congr (g3VertexEquiv k)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega

/-- Adjacency relation of $G(3, k)$ (`0`-indexed `i : Fin k` and `j : Fin 3`). -/
@[expose] def g3Adj (k : ℕ) : G3Vertex k → G3Vertex k → Prop
  | .x, .y | .y, .x => True
  | .x, .grid i _ | .grid i _, .x | .y, .grid i _ | .grid i _, .y => i.1 = 0
  | .grid i₁ j₁, .grid i₂ j₂ =>
      (1 ≤ i₁.1 ∧ i₁ = i₂ ∧ j₁ ≠ j₂) ∨
        (i₁.1 + 1 = i₂.1 ∧ (j₁ = j₂ ∨ j₂.1 + 1 = j₁.1)) ∨
        (i₂.1 + 1 = i₁.1 ∧ (j₂ = j₁ ∨ j₁.1 + 1 = j₂.1))
  | _, _ => False

@[simp] lemma g3Adj_x_y (k : ℕ) : g3Adj k .x .y := trivial
@[simp] lemma g3Adj_y_x (k : ℕ) : g3Adj k .y .x := trivial
@[simp] lemma g3Adj_x_x (k : ℕ) : ¬ g3Adj k .x .x := id
@[simp] lemma g3Adj_y_y (k : ℕ) : ¬ g3Adj k .y .y := id
@[simp, grind =] lemma g3Adj_x_grid (k : ℕ) (i : Fin k) (j : Fin 3) :
    g3Adj k .x (.grid i j) ↔ i.1 = 0 := Iff.rfl
@[simp, grind =] lemma g3Adj_grid_x (k : ℕ) (i : Fin k) (j : Fin 3) :
    g3Adj k (.grid i j) .x ↔ i.1 = 0 := Iff.rfl
@[simp, grind =] lemma g3Adj_y_grid (k : ℕ) (i : Fin k) (j : Fin 3) :
    g3Adj k .y (.grid i j) ↔ i.1 = 0 := Iff.rfl
@[simp, grind =] lemma g3Adj_grid_y (k : ℕ) (i : Fin k) (j : Fin 3) :
    g3Adj k (.grid i j) .y ↔ i.1 = 0 := Iff.rfl
@[simp, grind =] lemma g3Adj_grid_grid (k : ℕ) (i₁ i₂ : Fin k) (j₁ j₂ : Fin 3) :
    g3Adj k (.grid i₁ j₁) (.grid i₂ j₂) ↔
      (1 ≤ i₁.1 ∧ i₁ = i₂ ∧ j₁ ≠ j₂) ∨
        (i₁.1 + 1 = i₂.1 ∧ (j₁ = j₂ ∨ j₂.1 + 1 = j₁.1)) ∨
        (i₂.1 + 1 = i₁.1 ∧ (j₂ = j₁ ∨ j₁.1 + 1 = j₂.1)) := Iff.rfl

/-- Decidability of `g3Adj k`. -/
instance instDecidableRelG3Adj (k : ℕ) : DecidableRel (g3Adj k) := fun a b ↦ by
  cases a <;> cases b <;> dsimp only [g3Adj] <;> infer_instance

/-- The sharpness graph $G(3, k)$ on `G3Vertex k` for minimum degree $\delta = 3$. -/
@[expose] def g3Graph (k : ℕ) : SimpleGraph (G3Vertex k) where
  Adj := g3Adj k
  symm := ⟨fun a b h ↦ by
    cases a <;> cases b <;> simp_all only [g3Adj_x_y, g3Adj_y_x, g3Adj_x_x, g3Adj_y_y,
      g3Adj_x_grid, g3Adj_grid_x, g3Adj_y_grid, g3Adj_grid_y, g3Adj_grid_grid]
    rcases h with ⟨h1, rfl, h3⟩ | h2 | h3
    · exact Or.inl ⟨h1, rfl, h3.symm⟩
    · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl h3)⟩
  loopless := ⟨fun a h ↦ by cases a <;> simp_all⟩

lemma g3Graph_def (k : ℕ) :
    g3Graph k = { Adj := g3Adj k, symm := (g3Graph k).symm, loopless := (g3Graph k).loopless } :=
  by rfl

/-- Decidability of adjacency in `g3Graph k`. -/
instance instDecidableRelG3GraphAdj (k : ℕ) : DecidableRel (g3Graph k).Adj :=
  instDecidableRelG3Adj k

@[simp, grind =]
lemma g3Graph_adj (k : ℕ) (a b : G3Vertex k) : (g3Graph k).Adj a b ↔ g3Adj k a b := Iff.rfl

private def g3SwapXYIso (k : ℕ) : g3Graph k ≃g g3Graph k where
  toFun | .x => .y | .y => .x | w => w
  invFun | .x => .y | .y => .x | w => w
  left_inv w := by cases w <;> rfl
  right_inv w := by cases w <;> rfl
  map_rel_iff' {a b} := by cases a <;> cases b <;> simp

/-- For every $k \ge 2$, the graph $G(3, k)$ has minimum degree $3$. -/
theorem minDegree_g3Graph {k : ℕ} (hk : 2 ≤ k) : (g3Graph k).minDegree = 3 := by
  have : Nonempty (G3Vertex k) := ⟨.x⟩
  refine le_antisymm ?_ (le_minDegree_of_forall_le_degree _ 3 fun w ↦ ?_)
  · refine ((g3Graph k).minDegree_le_degree (.grid ⟨0, by omega⟩ 0)).trans ?_
    have hsub : (g3Graph k).neighborFinset (.grid ⟨0, by omega⟩ 0) ⊆
        {.x, .y, .grid ⟨1, by omega⟩ 0} := by
      intro w hw; rw [mem_neighborFinset] at hw
      rcases w with _ | _ | ⟨⟨iv, ih⟩, ⟨jv, jh⟩⟩
      · simp
      · simp
      · simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or,
          G3Vertex.grid.injEq, Fin.ext_iff, Fin.val_zero]
        simp only [g3Graph_adj, g3Adj_grid_grid, Fin.ext_iff, Fin.val_zero] at hw; omega
    rw [← card_neighborFinset_eq_degree]; exact (Finset.card_le_card hsub).trans (by simp)
  · rcases w with _ | _ | ⟨⟨iv, ih⟩, j⟩
    · exact three_le_degree_of_adj (g3Graph k) .x (.grid ⟨0, by omega⟩ 0) (.grid ⟨0, by omega⟩ 1)
        (.grid ⟨0, by omega⟩ 2) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    · exact three_le_degree_of_adj (g3Graph k) .y (.grid ⟨0, by omega⟩ 0) (.grid ⟨0, by omega⟩ 1)
        (.grid ⟨0, by omega⟩ 2) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    · by_cases hi0 : iv = 0
      · exact three_le_degree_of_adj (g3Graph k) (.grid ⟨iv, ih⟩ j) .x .y (.grid ⟨1, by omega⟩ j)
          (by simp) (by simp) (by simp) (by simp [hi0]) (by simp [hi0]) (by simp [hi0])
      · fin_cases j
        · exact three_le_degree_of_adj (g3Graph k) (.grid ⟨iv, ih⟩ 0) (.grid ⟨iv, ih⟩ 1)
            (.grid ⟨iv, ih⟩ 2) (.grid ⟨iv - 1, by omega⟩ 0) (by simp) (by simp) (by simp)
            (by simp; omega) (by simp; omega) (by simp; omega)
        · exact three_le_degree_of_adj (g3Graph k) (.grid ⟨iv, ih⟩ 1) (.grid ⟨iv, ih⟩ 0)
            (.grid ⟨iv, ih⟩ 2) (.grid ⟨iv - 1, by omega⟩ 1) (by simp) (by simp) (by simp)
            (by simp; omega) (by simp; omega) (by simp; omega)
        · exact three_le_degree_of_adj (g3Graph k) (.grid ⟨iv, ih⟩ 2) (.grid ⟨iv, ih⟩ 0)
            (.grid ⟨iv, ih⟩ 1) (.grid ⟨iv - 1, by omega⟩ 2) (by simp) (by simp) (by simp)
            (by simp; omega) (by simp; omega) (by simp; omega)

private def g3StageSet (k m s : ℕ) : Set (G3Vertex k) :=
  {w | match w with | .x | .y => True | .grid i j => i.1 ≤ m ∨ (i.1 = m + 1 ∧ j.1 < s)}

private lemma g3Graph_zeroForcingStep_stage {k m s : ℕ} (hm : m + 1 < k) (hs : s < 3) :
    (g3Graph k).zeroForcingStep (g3StageSet k m s) = g3StageSet k m (s + 1) := by
  let w₀ : G3Vertex k := .grid ⟨m + 1, hm⟩ ⟨s, hs⟩
  have hzf : (g3Graph k).ZeroForces (g3StageSet k m s) (.grid ⟨m, by omega⟩ ⟨s, hs⟩) w₀ := by
    refine ⟨by simp [g3StageSet], by simp [w₀, g3StageSet], by simp [w₀], fun w hadj hwnot ↦ ?_⟩
    rcases w with _ | _ | ⟨⟨iv, ih⟩, ⟨jv, jh⟩⟩ <;> try exact absurd trivial hwnot
    simp only [g3StageSet, Set.mem_ofPred_eq, g3Graph_adj, g3Adj_grid_grid,
      Fin.mk.injEq] at hwnot hadj
    simp only [w₀, G3Vertex.grid.injEq, Fin.mk.injEq]; omega
  have hstep : (g3Graph k).zeroForcingStep (g3StageSet k m s) = insert w₀ (g3StageSet k m s) :=
    zeroForcingStep_eq_insert hzf fun a ha b hbnot hadj ↦ by
        rcases b with _ | _ | ⟨⟨ib, hib⟩, ⟨jb, hjb⟩⟩ <;> try exact absurd trivial hbnot
        simp only [g3StageSet, Set.mem_ofPred_eq] at hbnot
        rcases a with _ | _ | ⟨⟨ia, hia⟩, ⟨ja, hja⟩⟩
        · simp only [g3Graph_adj, g3Adj_x_grid] at hadj; omega
        · simp only [g3Graph_adj, g3Adj_y_grid] at hadj; omega
        · simp only [g3StageSet, Set.mem_ofPred_eq, g3Graph_adj, g3Adj_grid_grid,
            Fin.mk.injEq] at ha hadj
          refine (em (G3Vertex.grid ⟨ib, hib⟩ ⟨jb, hjb⟩ = w₀)).imp id fun hbw ↦ ?_
          have hne_pair : ¬ (ib = m + 1 ∧ jb = s) := by
            simpa [w₀, G3Vertex.grid.injEq, Fin.mk.injEq] using hbw
          rcases (show ia = m ∨ (ia = m + 1 ∧ ja < s) by omega) with hiam | ⟨hiam1, hjas⟩
          · rcases (show jb = ja ∨ jb + 1 = ja by omega) with rfl | hjb_pred
            · exact ⟨.grid ⟨m + 1, hm⟩ ⟨jb - 1, by omega⟩, by simp [g3StageSet]; omega,
                by simp; omega, by simp [hiam]; omega⟩
            · exact ⟨.grid ⟨m + 1, hm⟩ ⟨ja, hja⟩, by simp [g3StageSet]; omega,
                by simp; omega, by simp [hiam]⟩
          · by_cases hs2 : s + 1 < 3
            · exact ⟨w₀, by simp [w₀, g3StageSet], Ne.symm hbw, by simp [w₀]; omega⟩
            · have hm2 : m + 2 < k := by omega
              by_cases hib_m1 : ib = m + 1
              · exact ⟨.grid ⟨m + 2, hm2⟩ ⟨ja, hja⟩, by simp [g3StageSet],
                  by simp [hib_m1], by simp [hiam1]⟩
              · exact ⟨w₀, by simp [w₀, g3StageSet], Ne.symm hbw, by simp [w₀]; omega⟩
  rw [hstep]
  ext w; rcases w with _ | _ | ⟨⟨iv, ih⟩, ⟨jv, jh⟩⟩ <;>
    first | (simp [w₀, g3StageSet]; done) | (simp [w₀, g3StageSet]; omega)

private lemma g3Graph_powerDomSeq_stage {k m : ℕ} (hm : m + 1 < k) :
    ∀ {s : ℕ}, s ≤ 3 → powerDomSeq (g3Graph k) {.x} (1 + m * 3 + s) = g3StageSet k m s := by
  induction m with
  | zero =>
    intro s hs; induction s with
    | zero => ext w; cases w <;> simp [powerDomSeq_one, g3StageSet]
    | succ s ihs =>
      rw [← Nat.add_assoc, powerDomSeq_add_one_of_pos (g3Graph k) {.x} (by omega), ihs (by omega)]
      exact g3Graph_zeroForcingStep_stage hm (by omega)
  | succ m ihm =>
    intro s hs; induction s with
    | zero =>
      rw [Nat.add_zero, show 1 + (m + 1) * 3 = 1 + m * 3 + 3 by omega,
        ihm (by omega) (le_rfl : 3 ≤ 3)]
      ext w; rcases w with _ | _ | ⟨⟨iv, ih⟩, ⟨jv, jh⟩⟩ <;>
        first | (simp [g3StageSet]; done) | (simp [g3StageSet]; omega)
    | succ s ihs =>
      rw [← Nat.add_assoc, powerDomSeq_add_one_of_pos (g3Graph k) {.x} (by omega), ihs (by omega)]
      exact g3Graph_zeroForcingStep_stage hm (by omega)

private lemma g3Graph_x_pds_and_radius {k : ℕ} (hk : 2 ≤ k) :
    IsPowerDominatingSet (g3Graph k) {.x} ∧
      propagationRadiusOf (g3Graph k) {.x} = 3 * (k - 1) + 1 := by
  have huniv : powerDomSeq (g3Graph k) {.x} (3 * (k - 1) + 1) = Set.univ := by
    rw [show 3 * (k - 1) + 1 = 1 + (k - 2) * 3 + 3 by omega,
      g3Graph_powerDomSeq_stage (by omega) le_rfl]
    ext w; rcases w with _ | _ | ⟨⟨iv, ih⟩, ⟨jv, jh⟩⟩ <;>
      first | (simp [g3StageSet]; done) | (simp [g3StageSet]; omega)
  refine isPowerDominatingSet_and_propagationRadiusOf_eq (by omega) huniv ?_
  rw [show 3 * (k - 1) + 1 - 1 = 1 + (k - 2) * 3 + 2 by omega,
    g3Graph_powerDomSeq_stage (by omega) (by omega)]
  exact ⟨.grid ⟨k - 1, by omega⟩ 2, by simp [g3StageSet]; omega⟩

/-- For every $k \ge 2$, `{x}` is a power dominating set of $G(3, k)$. -/
theorem isPowerDominatingSet_g3Graph_x {k : ℕ} (hk : 2 ≤ k) :
    IsPowerDominatingSet (g3Graph k) {.x} := (g3Graph_x_pds_and_radius hk).1

/-- For every $k \ge 2$, `{x}` has propagation radius $3(k - 1) + 1$ in $G(3, k)$. -/
theorem propagationRadiusOf_g3Graph_x {k : ℕ} (hk : 2 ≤ k) :
    propagationRadiusOf (g3Graph k) {.x} = 3 * (k - 1) + 1 := (g3Graph_x_pds_and_radius hk).2

/-- For every $k \ge 2$, `{y}` is a power dominating set of $G(3, k)$. -/
theorem isPowerDominatingSet_g3Graph_y {k : ℕ} (hk : 2 ≤ k) :
    IsPowerDominatingSet (g3Graph k) {.y} :=
  Iso.singleton_pds (g3SwapXYIso k) (isPowerDominatingSet_g3Graph_x hk)

/-- For every $k \ge 2$, `{y}` has propagation radius $3(k - 1) + 1$ in $G(3, k)$. -/
theorem propagationRadiusOf_g3Graph_y {k : ℕ} (hk : 2 ≤ k) :
    propagationRadiusOf (g3Graph k) {.y} = 3 * (k - 1) + 1 :=
  (Iso.singleton_radius (g3SwapXYIso k) .x).trans (propagationRadiusOf_g3Graph_x hk)

/-- For every $k \ge 3$ and every $j \in \{0, 1, 2\}$, the singleton `{(1, j + 1)}`
(`{G3Vertex.grid ⟨0, ...⟩ j}`) is not a power dominating set of $G(3, k)$. -/
theorem not_isPowerDominatingSet_g3Graph_grid_zero {k : ℕ} (hk : 3 ≤ k) (j : Fin 3) :
    ¬ IsPowerDominatingSet (g3Graph k) {.grid ⟨0, by omega⟩ j} := by
  let w₀ : G3Vertex k := .grid ⟨0, by omega⟩ j
  let B : Set (G3Vertex k) := (g3Graph k).closedNeighborSet w₀
  let j₁ : Fin 3 := if j = 0 then 1 else 0
  let j₂ : Fin 3 := if j = 2 then 1 else 2
  let j_miss : Fin 3 := if j = 2 then 0 else 2
  have hj₁_ne : j₁ ≠ j := by fin_cases j <;> decide
  have hj₂_ne : j₂ ≠ j := by fin_cases j <;> decide
  have hj₁₂_ne : j₁ ≠ j₂ := by fin_cases j <;> decide
  have hj_miss_not : G3Vertex.grid ⟨1, by omega⟩ j_miss ∉ B := by
    simp only [B, w₀, mem_closedNeighborSet, G3Vertex.grid.injEq, Fin.mk.injEq, Nat.one_ne_zero,
      false_and, g3Graph_adj, g3Adj_grid_grid, false_or]
    fin_cases j <;> decide
  refine not_isPowerDominatingSet_of_step_fixed (B := B)
    ((g3Graph k).setClosedNeighborSet_singleton w₀).le
    (fun a ha b hbnot hadj ↦ ?_) (b₀ := .grid ⟨0, by omega⟩ j₁) (by simp [B, w₀, hj₁_ne])
  rcases ha with rfl | hadj_a
  · exact absurd (Or.inr hadj) hbnot
  · rcases a with _ | _ | ⟨⟨ia, hia⟩, ja⟩
    · exact exists_other_unmonitored (g3Graph k) B .x b
        (.grid ⟨0, by omega⟩ j₁) (.grid ⟨0, by omega⟩ j₂)
        (by simp [hj₁₂_ne]) (by simp [B, w₀, hj₁_ne]) (by simp [B, w₀, hj₂_ne]) (by simp) (by simp)
    · exact exists_other_unmonitored (g3Graph k) B .y b
        (.grid ⟨0, by omega⟩ j₁) (.grid ⟨0, by omega⟩ j₂)
        (by simp [hj₁₂_ne]) (by simp [B, w₀, hj₁_ne]) (by simp [B, w₀, hj₂_ne]) (by simp) (by simp)
    · have hadj_col : (g3Graph k).Adj w₀ (.grid ⟨ia, hia⟩ ja) := hadj_a
      have hia1 : ia = 1 := by
        simp only [w₀, g3Graph_adj, g3Adj_grid_grid, Fin.mk.injEq] at hadj_col; omega
      subst hia1
      have hja_ne : ja ≠ j_miss := fun heq ↦ hj_miss_not (heq ▸ Or.inr hadj_col)
      exact exists_other_unmonitored (g3Graph k) B (.grid ⟨1, by omega⟩ ja) b
        (.grid ⟨1, by omega⟩ j_miss) (.grid ⟨2, by omega⟩ ja)
        (by simp) hj_miss_not (by simp [B, w₀]) (by simp [hja_ne]) (by simp)

/-- For every $k \ge 3$, `{w}` is a power dominating set of $G(3, k)$ iff `w = x` or `w = y`. -/
theorem isPowerDominatingSet_g3Graph_singleton_iff {k : ℕ} (hk : 3 ≤ k) (w : G3Vertex k) :
    IsPowerDominatingSet (g3Graph k) {w} ↔ w = .x ∨ w = .y := by
  refine ⟨fun hw ↦ ?_, fun h ↦ h.elim
    (fun hwx ↦ hwx ▸ isPowerDominatingSet_g3Graph_x (by omega))
    (fun hwy ↦ hwy ▸ isPowerDominatingSet_g3Graph_y (by omega))⟩
  have htwins : (g3Graph k).neighborSet .x \ {.y} = (g3Graph k).neighborSet .y \ {.x} := by
    ext a; cases a <;> simp
  rcases singleton_pds_mem_of_twins (by simp : (.x : G3Vertex k) ≠ .y) htwins hw with
    rfl | rfl | hadj
  · exact Or.inl rfl
  · exact Or.inr rfl
  · rcases w with _ | _ | ⟨i, j⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rw [show i = ⟨0, by omega⟩ from Fin.ext (by simpa using hadj)] at hw
      exact absurd hw (not_isPowerDominatingSet_g3Graph_grid_zero hk j)

/-- For every $k \ge 2$, $\gamma_p(G(3, k)) = 1$. -/
theorem powerDominationNumber_g3Graph {k : ℕ} (hk : 2 ≤ k) :
    powerDominationNumber (g3Graph k) = 1 :=
  powerDominationNumber_eq_one_of_singleton (isPowerDominatingSet_g3Graph_x hk)

/-- For every $k \ge 3$, $\mathrm{rad}_p(G(3, k)) = 3(k - 1) + 1$. -/
theorem propagationRadius_g3Graph {k : ℕ} (hk : 3 ≤ k) :
    propagationRadius (g3Graph k) = 3 * (k - 1) + 1 := by
  refine propagationRadius_eq_of_forall_singleton (isPowerDominatingSet_g3Graph_x (by omega))
    (propagationRadiusOf_g3Graph_x (by omega)) fun w hw ↦ ?_
  rcases (isPowerDominatingSet_g3Graph_singleton_iff hk w).mp hw with rfl | rfl
  · exact (propagationRadiusOf_g3Graph_x (by omega)).ge
  · exact (propagationRadiusOf_g3Graph_y (by omega)).ge

/-- For every $k \ge 3$, $\mathrm{rad}_p(G(3, k)) = |V(G(3, k))| - \delta(G(3, k)) - 1$. -/
theorem propagationRadius_g3Graph_eq_card_sub_minDegree_sub_one {k : ℕ} (hk : 3 ≤ k) :
    propagationRadius (g3Graph k) = Fintype.card (G3Vertex k) - (g3Graph k).minDegree - 1 := by
  rw [propagationRadius_g3Graph hk, card_g3Vertex, minDegree_g3Graph (by omega)]; omega

end G3Family

/-! ### 2. Case 4 ($\delta \ge 4$): The Family $G(\delta, k)$ -/

section GDeltaFamily

/-- Vertex type of the sharpness graph $G(\delta, k)$ for minimum degree $\delta \ge 4$,
consisting of four apex vertices `u`, `v`, `x`, `y` and grid vertices `(i, j)` (`grid i j`) for
`i : Fin k` and `j : Fin (δ - 2)`. -/
inductive GDeltaVertex (δ k : ℕ) : Type
  | u | v | x | y | grid (i : Fin k) (j : Fin (δ - 2))
  deriving DecidableEq

/-- Canonical equivalence between `GDeltaVertex δ k` and `Fin 4 ⊕ (Fin k × Fin (δ - 2))`. -/
def gDeltaVertexEquiv (δ k : ℕ) : GDeltaVertex δ k ≃ Fin 4 ⊕ (Fin k × Fin (δ - 2)) where
  toFun
    | .u => Sum.inl 0 | .v => Sum.inl 1 | .x => Sum.inl 2 | .y => Sum.inl 3
    | .grid i j => Sum.inr (i, j)
  invFun
    | Sum.inl ⟨0, _⟩ => .u | Sum.inl ⟨1, _⟩ => .v | Sum.inl ⟨2, _⟩ => .x | Sum.inl ⟨3, _⟩ => .y
    | Sum.inl ⟨n + 4, h⟩ => absurd h (by omega) | Sum.inr (i, j) => .grid i j
  left_inv w := by cases w <;> rfl
  right_inv s := by
    rcases s with ⟨_ | _ | _ | _ | n, h⟩ | ⟨i, j⟩ <;> first | rfl | exact absurd h (by omega)

/-- Finite type instance on `GDeltaVertex δ k`. -/
instance instFintypeGDeltaVertex (δ k : ℕ) : Fintype (GDeltaVertex δ k) :=
  Fintype.ofEquiv (Fin 4 ⊕ (Fin k × Fin (δ - 2))) (gDeltaVertexEquiv δ k).symm

/-- The graph $G(\delta, k)$ has order $(\delta - 2) k + 4$. -/
theorem card_gDeltaVertex (δ k : ℕ) :
    Fintype.card (GDeltaVertex δ k) = (δ - 2) * k + 4 := by
  rw [Fintype.card_congr (gDeltaVertexEquiv δ k)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring

/-- Adjacency relation of $G(\delta, k)$ (`0`-indexed `i : Fin k` and `j : Fin (δ - 2)`). -/
@[expose] def gDeltaAdj (δ k : ℕ) : GDeltaVertex δ k → GDeltaVertex δ k → Prop
  | .grid i₁ j₁, .grid i₂ j₂ =>
      (i₁ = i₂ ∧ j₁ ≠ j₂) ∨
        (i₁.1 + 1 = i₂.1 ∧ (j₁ = j₂ ∨ j₂.1 + 1 = j₁.1)) ∨
        (i₂.1 + 1 = i₁.1 ∧ (j₂ = j₁ ∨ j₁.1 + 1 = j₂.1))
  | .u, .grid i _ | .grid i _, .u | .v, .grid i _ | .grid i _, .v => i.1 = 0
  | .x, .grid i _ | .grid i _, .x | .y, .grid i _ | .grid i _, .y => i.1 + 1 = k
  | a, b => a ≠ b

@[simp, grind =] lemma gDeltaAdj_grid_grid (δ k : ℕ) (i₁ i₂ : Fin k) (j₁ j₂ : Fin (δ - 2)) :
    gDeltaAdj δ k (.grid i₁ j₁) (.grid i₂ j₂) ↔
      (i₁ = i₂ ∧ j₁ ≠ j₂) ∨
        (i₁.1 + 1 = i₂.1 ∧ (j₁ = j₂ ∨ j₂.1 + 1 = j₁.1)) ∨
        (i₂.1 + 1 = i₁.1 ∧ (j₂ = j₁ ∨ j₁.1 + 1 = j₂.1)) := Iff.rfl
@[simp, grind =] lemma gDeltaAdj_u_grid (δ k : ℕ) (i : Fin k) (j : Fin (δ - 2)) :
    gDeltaAdj δ k .u (.grid i j) ↔ i.1 = 0 := Iff.rfl
@[simp, grind =] lemma gDeltaAdj_grid_u (δ k : ℕ) (i : Fin k) (j : Fin (δ - 2)) :
    gDeltaAdj δ k (.grid i j) .u ↔ i.1 = 0 := Iff.rfl
@[simp, grind =] lemma gDeltaAdj_v_grid (δ k : ℕ) (i : Fin k) (j : Fin (δ - 2)) :
    gDeltaAdj δ k .v (.grid i j) ↔ i.1 = 0 := Iff.rfl
@[simp, grind =] lemma gDeltaAdj_grid_v (δ k : ℕ) (i : Fin k) (j : Fin (δ - 2)) :
    gDeltaAdj δ k (.grid i j) .v ↔ i.1 = 0 := Iff.rfl
@[simp, grind =] lemma gDeltaAdj_x_grid (δ k : ℕ) (i : Fin k) (j : Fin (δ - 2)) :
    gDeltaAdj δ k .x (.grid i j) ↔ i.1 + 1 = k := Iff.rfl
@[simp, grind =] lemma gDeltaAdj_grid_x (δ k : ℕ) (i : Fin k) (j : Fin (δ - 2)) :
    gDeltaAdj δ k (.grid i j) .x ↔ i.1 + 1 = k := Iff.rfl
@[simp, grind =] lemma gDeltaAdj_y_grid (δ k : ℕ) (i : Fin k) (j : Fin (δ - 2)) :
    gDeltaAdj δ k .y (.grid i j) ↔ i.1 + 1 = k := Iff.rfl
@[simp, grind =] lemma gDeltaAdj_grid_y (δ k : ℕ) (i : Fin k) (j : Fin (δ - 2)) :
    gDeltaAdj δ k (.grid i j) .y ↔ i.1 + 1 = k := Iff.rfl
@[simp] lemma gDeltaAdj_u_v (δ k : ℕ) : gDeltaAdj δ k .u .v := by simp [gDeltaAdj]
@[simp] lemma gDeltaAdj_v_u (δ k : ℕ) : gDeltaAdj δ k .v .u := by simp [gDeltaAdj]
@[simp] lemma gDeltaAdj_u_x (δ k : ℕ) : gDeltaAdj δ k .u .x := by simp [gDeltaAdj]
@[simp] lemma gDeltaAdj_x_u (δ k : ℕ) : gDeltaAdj δ k .x .u := by simp [gDeltaAdj]
@[simp] lemma gDeltaAdj_u_y (δ k : ℕ) : gDeltaAdj δ k .u .y := by simp [gDeltaAdj]
@[simp] lemma gDeltaAdj_y_u (δ k : ℕ) : gDeltaAdj δ k .y .u := by simp [gDeltaAdj]
@[simp] lemma gDeltaAdj_v_x (δ k : ℕ) : gDeltaAdj δ k .v .x := by simp [gDeltaAdj]
@[simp] lemma gDeltaAdj_x_v (δ k : ℕ) : gDeltaAdj δ k .x .v := by simp [gDeltaAdj]
@[simp] lemma gDeltaAdj_v_y (δ k : ℕ) : gDeltaAdj δ k .v .y := by simp [gDeltaAdj]
@[simp] lemma gDeltaAdj_y_v (δ k : ℕ) : gDeltaAdj δ k .y .v := by simp [gDeltaAdj]
@[simp] lemma gDeltaAdj_x_y (δ k : ℕ) : gDeltaAdj δ k .x .y := by simp [gDeltaAdj]
@[simp] lemma gDeltaAdj_y_x (δ k : ℕ) : gDeltaAdj δ k .y .x := by simp [gDeltaAdj]
@[simp] lemma gDeltaAdj_u_u (δ k : ℕ) : ¬ gDeltaAdj δ k .u .u := by simp [gDeltaAdj]
@[simp] lemma gDeltaAdj_v_v (δ k : ℕ) : ¬ gDeltaAdj δ k .v .v := by simp [gDeltaAdj]
@[simp] lemma gDeltaAdj_x_x (δ k : ℕ) : ¬ gDeltaAdj δ k .x .x := by simp [gDeltaAdj]
@[simp] lemma gDeltaAdj_y_y (δ k : ℕ) : ¬ gDeltaAdj δ k .y .y := by simp [gDeltaAdj]

/-- Decidability of `gDeltaAdj δ k`. -/
instance instDecidableRelGDeltaAdj (δ k : ℕ) : DecidableRel (gDeltaAdj δ k) := fun a b ↦ by
  cases a <;> cases b <;> dsimp only [gDeltaAdj] <;> infer_instance

/-- The sharpness graph $G(\delta, k)$ on `GDeltaVertex δ k` for minimum degree $\delta \ge 4$. -/
@[expose] def gDeltaGraph (δ k : ℕ) : SimpleGraph (GDeltaVertex δ k) where
  Adj := gDeltaAdj δ k
  symm := ⟨fun a b h ↦ by
    cases a <;> cases b <;> simp_all only [gDeltaAdj_u_v, gDeltaAdj_v_u, gDeltaAdj_u_x,
      gDeltaAdj_x_u, gDeltaAdj_u_y, gDeltaAdj_y_u, gDeltaAdj_v_x, gDeltaAdj_x_v, gDeltaAdj_v_y,
      gDeltaAdj_y_v, gDeltaAdj_x_y, gDeltaAdj_y_x, gDeltaAdj_u_u, gDeltaAdj_v_v, gDeltaAdj_x_x,
      gDeltaAdj_y_y, gDeltaAdj_u_grid, gDeltaAdj_grid_u, gDeltaAdj_v_grid, gDeltaAdj_grid_v,
      gDeltaAdj_x_grid, gDeltaAdj_grid_x, gDeltaAdj_y_grid, gDeltaAdj_grid_y, gDeltaAdj_grid_grid]
    rcases h with ⟨rfl, h2⟩ | h2 | h3
    · exact Or.inl ⟨rfl, h2.symm⟩
    · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl h3)⟩
  loopless := ⟨fun a h ↦ by cases a <;> simp_all⟩

lemma gDeltaGraph_def (δ k : ℕ) :
    gDeltaGraph δ k =
      { Adj := gDeltaAdj δ k
        symm := (gDeltaGraph δ k).symm
        loopless := (gDeltaGraph δ k).loopless } := by rfl

/-- Decidability of adjacency in `gDeltaGraph δ k`. -/
instance instDecidableRelGDeltaGraphAdj (δ k : ℕ) : DecidableRel (gDeltaGraph δ k).Adj :=
  instDecidableRelGDeltaAdj δ k

@[simp, grind =]
lemma gDeltaGraph_adj (δ k : ℕ) (a b : GDeltaVertex δ k) :
    (gDeltaGraph δ k).Adj a b ↔ gDeltaAdj δ k a b := Iff.rfl

private def gDeltaSwapUVIso (δ k : ℕ) : gDeltaGraph δ k ≃g gDeltaGraph δ k where
  toFun | .u => .v | .v => .u | w => w
  invFun | .u => .v | .v => .u | w => w
  left_inv w := by cases w <;> rfl
  right_inv w := by cases w <;> rfl
  map_rel_iff' {a b} := by cases a <;> cases b <;> simp

/-- Graph automorphism of $G(\delta, k)$ swapping `(u, v)` with `(x, y)` and reversing both grid
coordinates `(i, j) ↦ (i.rev, j.rev)`. -/
def gDeltaRevIso (δ k : ℕ) : gDeltaGraph δ k ≃g gDeltaGraph δ k where
  toFun | .u => .x | .v => .y | .x => .u | .y => .v | .grid i j => .grid i.rev j.rev
  invFun | .u => .x | .v => .y | .x => .u | .y => .v | .grid i j => .grid i.rev j.rev
  left_inv w := by cases w <;> simp
  right_inv w := by cases w <;> simp
  map_rel_iff' {a b} := by
    cases a with
    | u => cases b with | grid i _ => simp [Fin.val_rev]; omega | _ => simp
    | v => cases b with | grid i _ => simp [Fin.val_rev]; omega | _ => simp
    | x => cases b with | grid i _ => simp [Fin.val_rev]; omega | _ => simp
    | y => cases b with | grid i _ => simp [Fin.val_rev]; omega | _ => simp
    | grid i₁ j₁ =>
      cases b with
      | u | v | x | y => simp [Fin.val_rev]; omega
      | grid i₂ j₂ =>
        have hi₁ := i₁.2; have hi₂ := i₂.2; have hj₁ := j₁.2; have hj₂ := j₂.2
        simp only [Equiv.coe_fn_mk, gDeltaGraph_adj, gDeltaAdj_grid_grid,
          Fin.ext_iff, Fin.val_rev, ne_eq]
        omega

@[simp] lemma gDeltaRevIso_u (δ k : ℕ) : gDeltaRevIso δ k .u = .x := by rfl
@[simp] lemma gDeltaRevIso_v (δ k : ℕ) : gDeltaRevIso δ k .v = .y := by rfl
@[simp] lemma gDeltaRevIso_x (δ k : ℕ) : gDeltaRevIso δ k .x = .u := by rfl
@[simp] lemma gDeltaRevIso_y (δ k : ℕ) : gDeltaRevIso δ k .y = .v := by rfl
@[simp] lemma gDeltaRevIso_grid (δ k : ℕ) (i : Fin k) (j : Fin (δ - 2)) :
    gDeltaRevIso δ k (.grid i j) = .grid i.rev j.rev := by rfl

private lemma delta_le_degree_grid {δ k : ℕ} (hδ : 4 ≤ δ) (i : Fin k) (j : Fin (δ - 2))
    (a b c : GDeltaVertex δ k) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha_col : ∀ j', a ≠ .grid i j') (hb_col : ∀ j', b ≠ .grid i j')
    (hc_col : ∀ j', c ≠ .grid i j') (ha : (gDeltaGraph δ k).Adj (.grid i j) a)
    (hb : (gDeltaGraph δ k).Adj (.grid i j) b) (hc : (gDeltaGraph δ k).Adj (.grid i j) c) :
    δ ≤ (gDeltaGraph δ k).degree (.grid i j) := by
  let colEmb : Fin (δ - 2) ↪ GDeltaVertex δ k := ⟨.grid i, fun _ _ h ↦ by injection h⟩
  let S : Finset (GDeltaVertex δ k) :=
    insert a (insert b (insert c ((Finset.univ.erase j).map colEmb)))
  have hcard : S.card = δ := by
    rw [card_insert_three_map hab hac hbc ha_col hb_col hc_col,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]; omega
  have hsub : S ⊆ (gDeltaGraph δ k).neighborFinset (.grid i j) := by
    intro w hw; rw [mem_neighborFinset]
    simp only [S, Finset.mem_insert, Finset.mem_map, Finset.mem_erase] at hw
    rcases hw with rfl | rfl | rfl | ⟨j', ⟨hne, _⟩, rfl⟩
    · exact ha
    · exact hb
    · exact hc
    · change (gDeltaGraph δ k).Adj (.grid i j) (.grid i j'); simp [hne.symm]
  rw [← card_neighborFinset_eq_degree]; exact hcard.symm.le.trans (Finset.card_le_card hsub)

/-- For every $\delta \ge 4$ and $k \ge 2$, the graph $G(\delta, k)$ has minimum degree $\delta$. -/
theorem minDegree_gDeltaGraph {δ k : ℕ} (hδ : 4 ≤ δ) (hk : 2 ≤ k) :
    (gDeltaGraph δ k).minDegree = δ := by
  have : Nonempty (GDeltaVertex δ k) := ⟨.u⟩
  refine le_antisymm ?_ (le_minDegree_of_forall_le_degree _ δ fun w ↦ ?_)
  · let i₀ : Fin k := ⟨0, by omega⟩
    let j₀ : Fin (δ - 2) := ⟨0, by omega⟩
    refine ((gDeltaGraph δ k).minDegree_le_degree (.grid i₀ j₀)).trans ?_
    let colEmb : Fin (δ - 2) ↪ GDeltaVertex δ k := ⟨.grid i₀, fun _ _ h ↦ by injection h⟩
    let T : Finset (GDeltaVertex δ k) :=
      insert .u (insert .v (insert (.grid ⟨1, by omega⟩ j₀) ((Finset.univ.erase j₀).map colEmb)))
    have hsub : (gDeltaGraph δ k).neighborFinset (.grid i₀ j₀) ⊆ T := by
      intro w hw; rw [mem_neighborFinset] at hw
      simp only [T, Finset.mem_insert, Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true]
      rcases w with _ | _ | _ | _ | ⟨⟨iv, ih⟩, ⟨jv, jh⟩⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · simp [i₀] at hw; omega
      · simp [i₀] at hw; omega
      · simp only [gDeltaGraph_adj, gDeltaAdj_grid_grid, i₀, j₀, ne_eq, Fin.mk.injEq] at hw
        rcases hw with ⟨rfl, hj⟩ | ⟨hi, hj⟩ | ⟨hi, _⟩
        · exact Or.inr (Or.inr (Or.inr ⟨⟨jv, jh⟩, by simp [j₀]; omega, rfl⟩))
        · refine Or.inr (Or.inr (Or.inl ?_))
          simp only [GDeltaVertex.grid.injEq, j₀, Fin.mk.injEq]; omega
        · omega
    have hcard : T.card = δ := by
      rw [card_insert_three_map (by simp) (by simp) (by simp) (by simp [colEmb]) (by simp [colEmb])
        (fun q ↦ by change GDeltaVertex.grid ⟨1, _⟩ j₀ ≠ .grid i₀ q; simp [i₀]),
        Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]; omega
    rw [← card_neighborFinset_eq_degree]; exact (Finset.card_le_card hsub).trans hcard.le
  · have hu_deg : δ ≤ (gDeltaGraph δ k).degree .u := by
      let i₀ : Fin k := ⟨0, by omega⟩
      let colEmb : Fin (δ - 2) ↪ GDeltaVertex δ k := ⟨.grid i₀, fun _ _ h ↦ by injection h⟩
      let S : Finset (GDeltaVertex δ k) :=
        insert .v (insert .x (insert .y (Finset.univ.map colEmb)))
      have hsub : S ⊆ (gDeltaGraph δ k).neighborFinset .u := by
        intro q hq; rw [mem_neighborFinset]
        simp only [S, Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and] at hq
        rcases hq with rfl | rfl | rfl | ⟨j, rfl⟩
        · simp
        · simp
        · simp
        · change (gDeltaGraph δ k).Adj .u (.grid i₀ j); simp [i₀]
      have hcard : S.card = δ + 1 := by
        rw [card_insert_three_map (by simp) (by simp) (by simp) (by simp [colEmb])
          (by simp [colEmb]) (by simp [colEmb]), Finset.card_univ, Fintype.card_fin]; omega
      rw [← card_neighborFinset_eq_degree]
      exact (Nat.le_succ δ).trans (hcard.symm.le.trans (Finset.card_le_card hsub))
    have hv_deg : δ ≤ (gDeltaGraph δ k).degree .v := by
      have heq := (gDeltaSwapUVIso δ k).degree_eq .u
      change (gDeltaGraph δ k).degree .v = _ at heq; exact heq ▸ hu_deg
    rcases w with _ | _ | _ | _ | ⟨⟨iv, ih⟩, ⟨jv, jh⟩⟩
    · exact hu_deg
    · exact hv_deg
    · have heq := (gDeltaRevIso δ k).degree_eq .u; rw [gDeltaRevIso_u] at heq; exact heq ▸ hu_deg
    · have heq := (gDeltaRevIso δ k).degree_eq .v; rw [gDeltaRevIso_v] at heq; exact heq ▸ hv_deg
    · by_cases hi0 : iv = 0
      · exact delta_le_degree_grid hδ ⟨iv, ih⟩ ⟨jv, jh⟩ .u .v (.grid ⟨1, by omega⟩ ⟨jv, jh⟩)
          (by simp) (by simp) (by simp) (by simp) (by simp)
          (fun j' ↦ by simp [hi0]) (by simp [hi0]) (by simp [hi0]) (by simp [hi0])
      · by_cases hik : iv + 1 = k
        · exact delta_le_degree_grid hδ ⟨iv, ih⟩ ⟨jv, jh⟩ .x .y (.grid ⟨iv - 1, by omega⟩ ⟨jv, jh⟩)
            (by simp) (by simp) (by simp) (by simp) (by simp)
            (fun j' ↦ by simp; omega) (by simp [hik]) (by simp [hik]) (by simp; omega)
        · by_cases hj0 : jv = 0
          · exact delta_le_degree_grid hδ ⟨iv, ih⟩ ⟨jv, jh⟩
              (.grid ⟨iv - 1, by omega⟩ ⟨jv, jh⟩) (.grid ⟨iv - 1, by omega⟩ ⟨1, by omega⟩)
              (.grid ⟨iv + 1, by omega⟩ ⟨jv, jh⟩)
              (by simp [hj0]) (by simp) (by simp)
              (fun j' ↦ by simp; omega) (fun j' ↦ by simp; omega) (fun j' ↦ by simp)
              (by simp; omega) (by simp [hj0]; omega) (by simp)
          · exact delta_le_degree_grid hδ ⟨iv, ih⟩ ⟨jv, jh⟩
              (.grid ⟨iv - 1, by omega⟩ ⟨jv, jh⟩) (.grid ⟨iv + 1, by omega⟩ ⟨jv, jh⟩)
              (.grid ⟨iv + 1, by omega⟩ ⟨jv - 1, by omega⟩)
              (by simp) (by simp) (by simp; omega)
              (fun j' ↦ by simp; omega) (fun j' ↦ by simp) (fun j' ↦ by simp)
              (by simp; omega) (by simp) (by simp; omega)

private def gDeltaStageSet (δ k m s : ℕ) : Set (GDeltaVertex δ k) :=
  {w | match w with
    | .u | .v | .x | .y => True
    | .grid i j => i.1 ≤ m ∨ (i.1 = m + 1 ∧ j.1 < s)}

private lemma gDeltaGraph_zeroForcingStep_stage {δ k m s : ℕ} (hδ : 4 ≤ δ)
    (hm : m + 1 < k) (hs : s < δ - 2) :
    (gDeltaGraph δ k).zeroForcingStep (gDeltaStageSet δ k m s) =
      gDeltaStageSet δ k m (s + 1) := by
  let w₀ : GDeltaVertex δ k := .grid ⟨m + 1, hm⟩ ⟨s, hs⟩
  have hzf : (gDeltaGraph δ k).ZeroForces (gDeltaStageSet δ k m s)
      (.grid ⟨m, by omega⟩ ⟨s, hs⟩) w₀ := by
    refine ⟨by simp [gDeltaStageSet], by simp [w₀, gDeltaStageSet], by simp [w₀],
      fun w hadj hwnot ↦ ?_⟩
    rcases w with _ | _ | _ | _ | ⟨⟨iv, ih⟩, ⟨jv, jh⟩⟩ <;> try exact absurd trivial hwnot
    simp only [gDeltaStageSet, Set.mem_ofPred_eq, gDeltaGraph_adj, gDeltaAdj_grid_grid,
      Fin.mk.injEq] at hwnot hadj
    simp only [w₀, GDeltaVertex.grid.injEq, Fin.mk.injEq]; omega
  have hstep : (gDeltaGraph δ k).zeroForcingStep (gDeltaStageSet δ k m s) =
      insert w₀ (gDeltaStageSet δ k m s) :=
    zeroForcingStep_eq_insert hzf fun a ha b hbnot hadj ↦ by
      rcases b with _ | _ | _ | _ | ⟨⟨ib, hib⟩, ⟨jb, hjb⟩⟩ <;> try exact absurd trivial hbnot
      simp only [gDeltaStageSet, Set.mem_ofPred_eq] at hbnot
      refine (em (GDeltaVertex.grid ⟨ib, hib⟩ ⟨jb, hjb⟩ = w₀)).imp id fun hbw ↦ ?_
      have hne_pair : ¬ (ib = m + 1 ∧ jb = s) := by
        simpa [w₀, GDeltaVertex.grid.injEq, Fin.mk.injEq] using hbw
      have h_apex : ib + 1 = k → ∃ c ∉ gDeltaStageSet δ k m s,
          c ≠ .grid ⟨ib, hib⟩ ⟨jb, hjb⟩ ∧
            (gDeltaGraph δ k).Adj .x c ∧ (gDeltaGraph δ k).Adj .y c := fun hibk ↦ by
        by_cases hm_last : m + 1 = k - 1
        · exact (em (jb = s)).elim
            (fun _ ↦ ⟨.grid ⟨k - 1, by omega⟩ ⟨s + 1, by omega⟩, by simp [gDeltaStageSet]; omega,
              by simp; omega, by simp; omega, by simp; omega⟩)
            (fun _ ↦ ⟨w₀, by simp [w₀, gDeltaStageSet], Ne.symm hbw,
              by simp [w₀]; omega, by simp [w₀]; omega⟩)
        · exact (em (jb = 0)).elim
            (fun hjb0 ↦ ⟨.grid ⟨k - 1, by omega⟩ ⟨1, by omega⟩, by simp [gDeltaStageSet]; omega,
              by simp [hjb0], by simp; omega, by simp; omega⟩)
            (fun _ ↦ ⟨.grid ⟨k - 1, by omega⟩ ⟨0, by omega⟩, by simp [gDeltaStageSet]; omega,
              by simp; omega, by simp; omega, by simp; omega⟩)
      rcases a with _ | _ | _ | _ | ⟨⟨ia, hia⟩, ⟨ja, hja⟩⟩
      · simp only [gDeltaGraph_adj, gDeltaAdj_u_grid] at hadj; omega
      · simp only [gDeltaGraph_adj, gDeltaAdj_v_grid] at hadj; omega
      · simp only [gDeltaGraph_adj, gDeltaAdj_x_grid] at hadj
        obtain ⟨c, hcnot, hne, hcx, _⟩ := h_apex hadj; exact ⟨c, hcnot, hne, hcx⟩
      · simp only [gDeltaGraph_adj, gDeltaAdj_y_grid] at hadj
        obtain ⟨c, hcnot, hne, _, hcy⟩ := h_apex hadj; exact ⟨c, hcnot, hne, hcy⟩
      · simp only [gDeltaStageSet, Set.mem_ofPred_eq, gDeltaGraph_adj, gDeltaAdj_grid_grid,
          Fin.mk.injEq] at ha hadj
        rcases (show ia = m ∨ (ia = m + 1 ∧ ja < s) by omega) with hiam | ⟨hiam1, hjas⟩
        · rcases (show jb = ja ∨ jb + 1 = ja by omega) with rfl | hjb_pred
          · exact ⟨.grid ⟨m + 1, hm⟩ ⟨jb - 1, by omega⟩, by simp [gDeltaStageSet]; omega,
              by simp; omega, by simp [hiam]; omega⟩
          · exact ⟨.grid ⟨m + 1, hm⟩ ⟨ja, hja⟩, by simp [gDeltaStageSet]; omega,
              by simp; omega, by simp [hiam]⟩
        · by_cases hs2 : s + 1 < δ - 2
          · exact ⟨w₀, by simp [w₀, gDeltaStageSet], Ne.symm hbw, by simp [w₀]; omega⟩
          · have hm2 : m + 2 < k := by omega
            by_cases hib_m1 : ib = m + 1
            · exact ⟨.grid ⟨m + 2, hm2⟩ ⟨ja, hja⟩, by simp [gDeltaStageSet],
                by simp [hib_m1], by simp [hiam1]⟩
            · exact ⟨w₀, by simp [w₀, gDeltaStageSet], Ne.symm hbw, by simp [w₀]; omega⟩
  rw [hstep]
  ext w; rcases w with _ | _ | _ | _ | ⟨⟨iv, ih⟩, ⟨jv, jh⟩⟩ <;>
    first | (simp [w₀, gDeltaStageSet]; done) | (simp [w₀, gDeltaStageSet]; omega)

private lemma gDeltaGraph_powerDomSeq_stage {δ k m : ℕ} (hδ : 4 ≤ δ) (hm : m + 1 < k) :
    ∀ {s : ℕ}, s ≤ δ - 2 →
      powerDomSeq (gDeltaGraph δ k) {.u} (1 + m * (δ - 2) + s) = gDeltaStageSet δ k m s := by
  induction m with
  | zero =>
    intro s hs; induction s with
    | zero => ext w; cases w <;> simp [powerDomSeq_one, gDeltaStageSet]
    | succ s ihs =>
      rw [← Nat.add_assoc, powerDomSeq_add_one_of_pos (gDeltaGraph δ k) {.u} (by omega),
        ihs (by omega)]
      exact gDeltaGraph_zeroForcingStep_stage hδ hm (by omega)
  | succ m ihm =>
    intro s hs; induction s with
    | zero =>
      rw [Nat.add_zero, show 1 + (m + 1) * (δ - 2) = 1 + m * (δ - 2) + (δ - 2) by ring,
        ihm (by omega) (le_rfl : δ - 2 ≤ δ - 2)]
      ext w; rcases w with _ | _ | _ | _ | ⟨⟨iv, ih⟩, ⟨jv, jh⟩⟩ <;>
        first | (simp [gDeltaStageSet]; done) | (simp [gDeltaStageSet]; omega)
    | succ s ihs =>
      rw [← Nat.add_assoc, powerDomSeq_add_one_of_pos (gDeltaGraph δ k) {.u} (by omega),
        ihs (by omega)]
      exact gDeltaGraph_zeroForcingStep_stage hδ hm (by omega)

private lemma gDeltaGraph_u_pds_and_radius {δ k : ℕ} (hδ : 4 ≤ δ) (hk : 2 ≤ k) :
    IsPowerDominatingSet (gDeltaGraph δ k) {.u} ∧
      propagationRadiusOf (gDeltaGraph δ k) {.u} = (k - 1) * (δ - 2) + 1 := by
  have h1 : 1 + (k - 2) * (δ - 2) + (δ - 2) = (k - 1) * (δ - 2) + 1 := by
    rw [show k - 1 = (k - 2) + 1 by omega]; ring
  have huniv : powerDomSeq (gDeltaGraph δ k) {.u} ((k - 1) * (δ - 2) + 1) = Set.univ := by
    rw [← h1, gDeltaGraph_powerDomSeq_stage hδ (by omega) le_rfl]
    ext w; rcases w with _ | _ | _ | _ | ⟨⟨iv, ih⟩, ⟨jv, jh⟩⟩ <;>
      first | (simp [gDeltaStageSet]; done) | (simp [gDeltaStageSet]; omega)
  have hr : 2 ≤ (k - 1) * (δ - 2) + 1 :=
    Nat.succ_le_succ (Nat.mul_pos (by omega) (by omega))
  refine isPowerDominatingSet_and_propagationRadiusOf_eq hr huniv ?_
  have h2 : (k - 1) * (δ - 2) + 1 - 1 = 1 + (k - 2) * (δ - 2) + (δ - 3) := by
    rw [show k - 1 = (k - 2) + 1 by omega, show δ - 2 = (δ - 3) + 1 by omega]; ring_nf; omega
  rw [h2, gDeltaGraph_powerDomSeq_stage hδ (by omega) (by omega)]
  exact ⟨.grid ⟨k - 1, by omega⟩ ⟨δ - 3, by omega⟩, by simp [gDeltaStageSet]; omega⟩

/-- For every $\delta \ge 4$ and $k \ge 2$, `{u}` is a power dominating set of $G(\delta, k)$. -/
theorem isPowerDominatingSet_gDeltaGraph_u {δ k : ℕ} (hδ : 4 ≤ δ) (hk : 2 ≤ k) :
    IsPowerDominatingSet (gDeltaGraph δ k) {.u} := (gDeltaGraph_u_pds_and_radius hδ hk).1

/-- For every $\delta \ge 4$ and $k \ge 2$, `{u}` has propagation radius $(k - 1)(\delta - 2) + 1$
in $G(\delta, k)$. -/
theorem propagationRadiusOf_gDeltaGraph_u {δ k : ℕ} (hδ : 4 ≤ δ) (hk : 2 ≤ k) :
    propagationRadiusOf (gDeltaGraph δ k) {.u} = (k - 1) * (δ - 2) + 1 :=
  (gDeltaGraph_u_pds_and_radius hδ hk).2

/-- For every $\delta \ge 4$ and $k \ge 2$, `{v}` is a power dominating set of $G(\delta, k)$. -/
theorem isPowerDominatingSet_gDeltaGraph_v {δ k : ℕ} (hδ : 4 ≤ δ) (hk : 2 ≤ k) :
    IsPowerDominatingSet (gDeltaGraph δ k) {.v} :=
  Iso.singleton_pds (gDeltaSwapUVIso δ k) (isPowerDominatingSet_gDeltaGraph_u hδ hk)

/-- For every $\delta \ge 4$ and $k \ge 2$, `{v}` has propagation radius $(k - 1)(\delta - 2) + 1$
in $G(\delta, k)$. -/
theorem propagationRadiusOf_gDeltaGraph_v {δ k : ℕ} (hδ : 4 ≤ δ) (hk : 2 ≤ k) :
    propagationRadiusOf (gDeltaGraph δ k) {.v} = (k - 1) * (δ - 2) + 1 :=
  (Iso.singleton_radius (gDeltaSwapUVIso δ k) .u).trans (propagationRadiusOf_gDeltaGraph_u hδ hk)

/-- For every $\delta \ge 4$ and $k \ge 2$, `{x}` is a power dominating set of $G(\delta, k)$. -/
theorem isPowerDominatingSet_gDeltaGraph_x {δ k : ℕ} (hδ : 4 ≤ δ) (hk : 2 ≤ k) :
    IsPowerDominatingSet (gDeltaGraph δ k) {.x} :=
  Iso.singleton_pds (gDeltaRevIso δ k) (isPowerDominatingSet_gDeltaGraph_u hδ hk)

/-- For every $\delta \ge 4$ and $k \ge 2$, `{x}` has propagation radius $(k - 1)(\delta - 2) + 1$
in $G(\delta, k)$. -/
theorem propagationRadiusOf_gDeltaGraph_x {δ k : ℕ} (hδ : 4 ≤ δ) (hk : 2 ≤ k) :
    propagationRadiusOf (gDeltaGraph δ k) {.x} = (k - 1) * (δ - 2) + 1 :=
  (Iso.singleton_radius (gDeltaRevIso δ k) .u).trans (propagationRadiusOf_gDeltaGraph_u hδ hk)

/-- For every $\delta \ge 4$ and $k \ge 2$, `{y}` is a power dominating set of $G(\delta, k)$. -/
theorem isPowerDominatingSet_gDeltaGraph_y {δ k : ℕ} (hδ : 4 ≤ δ) (hk : 2 ≤ k) :
    IsPowerDominatingSet (gDeltaGraph δ k) {.y} :=
  Iso.singleton_pds (gDeltaRevIso δ k) (isPowerDominatingSet_gDeltaGraph_v hδ hk)

/-- For every $\delta \ge 4$ and $k \ge 2$, `{y}` has propagation radius $(k - 1)(\delta - 2) + 1$
in $G(\delta, k)$. -/
theorem propagationRadiusOf_gDeltaGraph_y {δ k : ℕ} (hδ : 4 ≤ δ) (hk : 2 ≤ k) :
    propagationRadiusOf (gDeltaGraph δ k) {.y} = (k - 1) * (δ - 2) + 1 :=
  (Iso.singleton_radius (gDeltaRevIso δ k) .v).trans (propagationRadiusOf_gDeltaGraph_v hδ hk)

/-- For every $\delta \ge 4$ and $k \ge 3$, a singleton `{w}` is a power dominating set of
$G(\delta, k)$ if and only if `w ∈ {u, v, x, y}`. -/
theorem isPowerDominatingSet_gDeltaGraph_singleton_iff {δ k : ℕ} (hδ : 4 ≤ δ) (hk : 3 ≤ k)
    (w : GDeltaVertex δ k) :
    IsPowerDominatingSet (gDeltaGraph δ k) {w} ↔ w = .u ∨ w = .v ∨ w = .x ∨ w = .y := by
  refine ⟨fun hw ↦ ?_, fun h ↦ ?_⟩
  · have htwins_uv :
        (gDeltaGraph δ k).neighborSet .u \ {.v} = (gDeltaGraph δ k).neighborSet .v \ {.u} := by
      ext a; cases a <;> simp
    have htwins_xy :
        (gDeltaGraph δ k).neighborSet .x \ {.y} = (gDeltaGraph δ k).neighborSet .y \ {.x} := by
      ext a; cases a <;> simp
    have huv := singleton_pds_mem_of_twins (by simp : (.u : GDeltaVertex δ k) ≠ .v) htwins_uv hw
    have hxy := singleton_pds_mem_of_twins (by simp : (.x : GDeltaVertex δ k) ≠ .y) htwins_xy hw
    rcases w with _ | _ | _ | _ | ⟨i, j⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · simp only [reduceCtorEq, gDeltaGraph_adj, gDeltaAdj_u_grid, gDeltaAdj_x_grid,
        false_or] at huv hxy; omega
  · rcases h with rfl | rfl | rfl | rfl
    · exact isPowerDominatingSet_gDeltaGraph_u hδ (by omega)
    · exact isPowerDominatingSet_gDeltaGraph_v hδ (by omega)
    · exact isPowerDominatingSet_gDeltaGraph_x hδ (by omega)
    · exact isPowerDominatingSet_gDeltaGraph_y hδ (by omega)

/-- For every $\delta \ge 4$ and $k \ge 2$, $\gamma_p(G(\delta, k)) = 1$. -/
theorem powerDominationNumber_gDeltaGraph {δ k : ℕ} (hδ : 4 ≤ δ) (hk : 2 ≤ k) :
    powerDominationNumber (gDeltaGraph δ k) = 1 :=
  powerDominationNumber_eq_one_of_singleton (isPowerDominatingSet_gDeltaGraph_u hδ hk)

/-- For every $\delta \ge 4$ and $k \ge 3$, the propagation radius of $G(\delta, k)$ is
$(k - 1)(\delta - 2) + 1$. -/
theorem propagationRadius_gDeltaGraph {δ k : ℕ} (hδ : 4 ≤ δ) (hk : 3 ≤ k) :
    propagationRadius (gDeltaGraph δ k) = (k - 1) * (δ - 2) + 1 := by
  refine propagationRadius_eq_of_forall_singleton
    (isPowerDominatingSet_gDeltaGraph_u hδ (by omega))
    (propagationRadiusOf_gDeltaGraph_u hδ (by omega)) fun w hw ↦ ?_
  rcases (isPowerDominatingSet_gDeltaGraph_singleton_iff hδ hk w).mp hw with rfl | rfl | rfl | rfl
  · exact (propagationRadiusOf_gDeltaGraph_u hδ (by omega)).ge
  · exact (propagationRadiusOf_gDeltaGraph_v hδ (by omega)).ge
  · exact (propagationRadiusOf_gDeltaGraph_x hδ (by omega)).ge
  · exact (propagationRadiusOf_gDeltaGraph_y hδ (by omega)).ge

/-- For every $\delta \ge 4$ and $k \ge 3$, $G(\delta, k)$ attains the upper bound
$\mathrm{rad}_p(G(\delta, k)) = |V(G(\delta, k))| - \delta(G(\delta, k)) - 1 =
(k - 1)(\delta - 2) + 1$. -/
theorem propagationRadius_gDeltaGraph_eq_card_sub_minDegree_sub_one {δ k : ℕ}
    (hδ : 4 ≤ δ) (hk : 3 ≤ k) :
    propagationRadius (gDeltaGraph δ k) =
      Fintype.card (GDeltaVertex δ k) - (gDeltaGraph δ k).minDegree - 1 := by
  rw [propagationRadius_gDeltaGraph hδ hk, card_gDeltaVertex, minDegree_gDeltaGraph hδ (by omega)]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hδ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  simp only [show 4 + d - 2 = d + 2 by omega, show 3 + m - 1 = m + 2 by omega]
  have hmul : (d + 2) * (3 + m) + 4 = (m + 2) * (d + 2) + (4 + d) + 2 := by ring
  rw [hmul]; omega

end GDeltaFamily

/-! ### 3. Main Sharpness Theorem for Minimum Degree at Least Two -/

/-- **Sharpness of the propagation radius upper bound for minimum degree $\delta \ge 2$**:
for every integer $\delta \ge 2$, there exist infinitely many orders $n \in \mathbb{N}$ admitting a
graph $G$ on `Fin n` with minimum degree $\delta$ and propagation radius
$\mathrm{rad}_p(G) = n - \delta - 1$. -/
theorem infinite_sharp_graphs_of_two_le_minDegree {δ : ℕ} (hδ : 2 ≤ δ) :
    {n : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.minDegree = δ ∧ propagationRadius G = n - δ - 1}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun m ↦ ?_
  let k : ℕ := max 4 (m + 1)
  have hk4 : 4 ≤ k := le_max_left _ _
  have hmk : m < k := Nat.lt_of_succ_le (le_max_right _ _)
  rcases eq_or_lt_of_le hδ with rfl | hδ3
  · refine ⟨2 * k + 3, ?_, by omega⟩
    exact fin_sharp_graph_of_carrier (g2Graph k) (card_g2Vertex k)
      (minDegree_g2Graph (by omega)) (by rw [propagationRadius_g2Graph hk4]; omega)
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hδ3) with rfl | hδ4
    · refine ⟨3 * k + 2, ?_, by omega⟩
      exact fin_sharp_graph_of_carrier (g3Graph k) (card_g3Vertex k)
        (minDegree_g3Graph (by omega)) (by rw [propagationRadius_g3Graph (by omega)]; omega)
    · have hδ_ge : 4 ≤ δ := Nat.succ_le_of_lt hδ4
      refine ⟨(δ - 2) * k + 4, ?_, ?_⟩
      · have hrad_eq := propagationRadius_gDeltaGraph_eq_card_sub_minDegree_sub_one hδ_ge
          (k := k) (by omega)
        rw [card_gDeltaVertex, minDegree_gDeltaGraph hδ_ge (by omega)] at hrad_eq
        exact fin_sharp_graph_of_carrier (gDeltaGraph δ k) (card_gDeltaVertex δ k)
          (minDegree_gDeltaGraph hδ_ge (by omega)) hrad_eq
      · have hmul : 2 * k ≤ (δ - 2) * k := Nat.mul_le_mul_right k (by omega)
        omega

end Papers.arxiv_2510_02211
