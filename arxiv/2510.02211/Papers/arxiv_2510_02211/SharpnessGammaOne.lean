module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Imran Allie, Brandon du Preez, Dean Reagon, and Adriana Roux, "Bounds on the propagation radius
in power domination", arXiv:2510.02211v2 (2026-01-21), https://arxiv.org/abs/2510.02211.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2510_02211.ForcingReversals

/-!
# Sharpness of the Upper Bound on Propagation Radius for Minimum Degree Two

Sharpness construction $G(2, k)$ showing that for minimum degree $\delta = 2$ there exist
infinitely many graphs of order $n = 2k + 3$ attaining $\mathrm{rad}_p(G) = n - \delta - 1 = 2k$
for every $k \ge 4$, together with the proof-step counterexample at $k = 3$, formalizing Case 1
and Figure 2 of Imran Allie, Brandon du Preez, Dean Reagon, and Adriana Roux, *Bounds on the
propagation radius in power domination* (`arXiv:2510.02211v2`).

## Main declarations

- **Case 1 ($\delta = 2$, $G(2, k)$)**: `Papers.arxiv_2510_02211.G2Vertex`,
  `Papers.arxiv_2510_02211.g2VertexEquiv`, `Papers.arxiv_2510_02211.g2Adj`,
  `Papers.arxiv_2510_02211.g2Graph`, `Papers.arxiv_2510_02211.card_g2Vertex`,
  `Papers.arxiv_2510_02211.minDegree_g2Graph`,
  `Papers.arxiv_2510_02211.isPowerDominatingSet_g2Graph_x`,
  `Papers.arxiv_2510_02211.propagationRadiusOf_g2Graph_x`,
  `Papers.arxiv_2510_02211.isPowerDominatingSet_g2Graph_y`,
  `Papers.arxiv_2510_02211.propagationRadiusOf_g2Graph_y`,
  `Papers.arxiv_2510_02211.not_isPowerDominatingSet_g2Graph_z`,
  `Papers.arxiv_2510_02211.not_isPowerDominatingSet_g2Graph_u0`,
  `Papers.arxiv_2510_02211.not_isPowerDominatingSet_g2Graph_v0`,
  `Papers.arxiv_2510_02211.isPowerDominatingSet_g2Graph_singleton_iff`,
  `Papers.arxiv_2510_02211.powerDominationNumber_g2Graph`,
  `Papers.arxiv_2510_02211.propagationRadius_g2Graph`,
  `Papers.arxiv_2510_02211.propagationRadius_g2Graph_eq_card_sub_minDegree_sub_one`,
  `Papers.arxiv_2510_02211.erratum_g2Graph_three_v1_isPowerDominatingSet`,
  `Papers.arxiv_2510_02211.erratum_g2Graph_three_v1_propagationRadiusOf`,
  `Papers.arxiv_2510_02211.erratum_g2Graph_three_propagationRadius`.

## Source correspondence

- **Theorem 3.5** (Case 1, $\delta = 2$,
  `Bounds_on_the_propagation_radius_in_power_domination_v2.tex:225–240`):
  `Papers.arxiv_2510_02211.propagationRadius_g2Graph_eq_card_sub_minDegree_sub_one`.
- **Figure 2** (`Bounds_on_the_propagation_radius_in_power_domination_v2.tex:242–280`):
  `Papers.arxiv_2510_02211.g2Graph`.

## Formalization Notes

- In Case 1 of the proof of Theorem 3.5 (`arXiv:2510.02211v2`,
  `Bounds_on_the_propagation_radius_in_power_domination_v2.tex:230–240`),
  the construction is introduced for $k \ge 3$ and states that none of $\{z\}$, $\{u_1\}$, $\{v_1\}$
  is a power dominating set of $G(2, k)$. At $k = 3$, $\{v_1\}$ is in fact a power dominating set of
  $G(2, 3)$ with $\mathrm{rad}_p(G(2, 3), \{v_1\}) = 5 < 6 = 2 \cdot 3$, so
  $\mathrm{rad}_p(G(2, 3)) = 5 \ne 2 \cdot 3$
  (`Papers.arxiv_2510_02211.erratum_g2Graph_three_v1_isPowerDominatingSet`,
  `Papers.arxiv_2510_02211.erratum_g2Graph_three_v1_propagationRadiusOf`,
  `Papers.arxiv_2510_02211.erratum_g2Graph_three_propagationRadius`). For all $k \ge 4$, $v_3$ has
  two unmonitored neighbors $v_4$ and $u_4$ at step 2, so $\{v_1\}$ stalls at step 2 and
  $\mathrm{rad}_p(G(2, k)) = 2k = n - \delta - 1$ holds as claimed; hence the main theorem statement
  holds unmodified.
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

private lemma two_le_degree_of_adj {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w a b : V)
    (hab : a ≠ b) (ha : G.Adj w a) (hb : G.Adj w b) : 2 ≤ G.degree w := by
  classical
  rw [← G.card_neighborFinset_eq_degree]
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset w := fun c hc ↦ by
    rw [G.mem_neighborFinset]
    exact (Finset.mem_insert.mp hc).elim (fun h ↦ h ▸ ha) fun h ↦ Finset.mem_singleton.mp h ▸ hb
  exact le_trans (by simp [hab]) (Finset.card_le_card hsub)

end Helpers

/-! ### 1. Case 1 ($\delta = 2$): The Family $G(2, k)$ and $k = 3$ Counterexample Note -/

section G2Family

/-- Vertex type of the sharpness graph $G(2, k)$ for minimum degree $\delta = 2$, consisting of
path vertices $u_1, \dots, u_k$ (`u i`), path vertices $v_1, \dots, v_k$ (`v i`), and three
additional vertices `x`, `y`, `z`. -/
inductive G2Vertex (k : ℕ) : Type
  | u (i : Fin k) | v (i : Fin k) | x | y | z
  deriving DecidableEq

/-- Canonical equivalence between `G2Vertex k` and `Fin k ⊕ Fin k ⊕ Fin 3`. -/
def g2VertexEquiv (k : ℕ) : G2Vertex k ≃ Fin k ⊕ Fin k ⊕ Fin 3 where
  toFun
    | .u i => Sum.inl i | .v i => Sum.inr (Sum.inl i)
    | .x => Sum.inr (Sum.inr 0) | .y => Sum.inr (Sum.inr 1) | .z => Sum.inr (Sum.inr 2)
  invFun
    | Sum.inl i => .u i | Sum.inr (Sum.inl i) => .v i
    | Sum.inr (Sum.inr ⟨0, _⟩) => .x | Sum.inr (Sum.inr ⟨1, _⟩) => .y
    | Sum.inr (Sum.inr ⟨2, _⟩) => .z | Sum.inr (Sum.inr ⟨n + 3, h⟩) => absurd h (by omega)
  left_inv w := by cases w <;> rfl
  right_inv s := by
    rcases s with i | (i | ⟨_ | _ | _ | n, h⟩) <;> first | rfl | exact absurd h (by omega)

/-- Finite type instance on `G2Vertex k`. -/
instance instFintypeG2Vertex (k : ℕ) : Fintype (G2Vertex k) :=
  Fintype.ofEquiv (Fin k ⊕ Fin k ⊕ Fin 3) (g2VertexEquiv k).symm

/-- The graph $G(2, k)$ has order $2k + 3$. -/
theorem card_g2Vertex (k : ℕ) : Fintype.card (G2Vertex k) = 2 * k + 3 := by
  rw [Fintype.card_congr (g2VertexEquiv k)]; simp only [Fintype.card_sum, Fintype.card_fin]; omega

/-- Adjacency relation of $G(2, k)$, where `i : Fin k` represents the $1$-indexed label
$i + 1 \in \{1, \dots, k\}$, so $i + 1$ is even iff `i.1 % 2 = 1`. -/
@[expose] def g2Adj (k : ℕ) : G2Vertex k → G2Vertex k → Prop
  | .x, .z | .z, .x | .y, .z | .z, .y => True
  | .x, .u i | .u i, .x | .x, .v i | .v i, .x => i.1 = 0
  | .y, .u i | .u i, .y | .y, .v i | .v i, .y => i.1 = 0
  | .u i, .u j | .v i, .v j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  | .u i, .v j | .v j, .u i =>
      (i.1 % 2 = 1 ∧ (j.1 + 1 = i.1 ∨ i.1 + 1 = j.1)) ∨ (i.1 + 1 = k ∧ j.1 + 1 = k)
  | _, _ => False

@[simp, grind =] lemma g2Adj_u_u (k : ℕ) (i j : Fin k) :
    g2Adj k (.u i) (.u j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := Iff.rfl
@[simp, grind =] lemma g2Adj_v_v (k : ℕ) (i j : Fin k) :
    g2Adj k (.v i) (.v j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := Iff.rfl
@[simp, grind =] lemma g2Adj_u_v (k : ℕ) (i j : Fin k) :
    g2Adj k (.u i) (.v j) ↔
      (i.1 % 2 = 1 ∧ (j.1 + 1 = i.1 ∨ i.1 + 1 = j.1)) ∨ (i.1 + 1 = k ∧ j.1 + 1 = k) := Iff.rfl
@[simp, grind =] lemma g2Adj_v_u (k : ℕ) (j i : Fin k) :
    g2Adj k (.v j) (.u i) ↔
      (i.1 % 2 = 1 ∧ (j.1 + 1 = i.1 ∨ i.1 + 1 = j.1)) ∨ (i.1 + 1 = k ∧ j.1 + 1 = k) := Iff.rfl
@[simp, grind =] lemma g2Adj_x_u (k : ℕ) (i : Fin k) : g2Adj k .x (.u i) ↔ i.1 = 0 := Iff.rfl
@[simp, grind =] lemma g2Adj_u_x (k : ℕ) (i : Fin k) : g2Adj k (.u i) .x ↔ i.1 = 0 := Iff.rfl
@[simp, grind =] lemma g2Adj_x_v (k : ℕ) (i : Fin k) : g2Adj k .x (.v i) ↔ i.1 = 0 := Iff.rfl
@[simp, grind =] lemma g2Adj_v_x (k : ℕ) (i : Fin k) : g2Adj k (.v i) .x ↔ i.1 = 0 := Iff.rfl
@[simp, grind =] lemma g2Adj_y_u (k : ℕ) (i : Fin k) : g2Adj k .y (.u i) ↔ i.1 = 0 := Iff.rfl
@[simp, grind =] lemma g2Adj_u_y (k : ℕ) (i : Fin k) : g2Adj k (.u i) .y ↔ i.1 = 0 := Iff.rfl
@[simp, grind =] lemma g2Adj_y_v (k : ℕ) (i : Fin k) : g2Adj k .y (.v i) ↔ i.1 = 0 := Iff.rfl
@[simp, grind =] lemma g2Adj_v_y (k : ℕ) (i : Fin k) : g2Adj k (.v i) .y ↔ i.1 = 0 := Iff.rfl
@[simp] lemma g2Adj_x_z (k : ℕ) : g2Adj k .x .z := trivial
@[simp] lemma g2Adj_z_x (k : ℕ) : g2Adj k .z .x := trivial
@[simp] lemma g2Adj_y_z (k : ℕ) : g2Adj k .y .z := trivial
@[simp] lemma g2Adj_z_y (k : ℕ) : g2Adj k .z .y := trivial
@[simp] lemma g2Adj_x_x (k : ℕ) : ¬ g2Adj k .x .x := id
@[simp] lemma g2Adj_y_y (k : ℕ) : ¬ g2Adj k .y .y := id
@[simp] lemma g2Adj_z_z (k : ℕ) : ¬ g2Adj k .z .z := id
@[simp] lemma g2Adj_x_y (k : ℕ) : ¬ g2Adj k .x .y := id
@[simp] lemma g2Adj_y_x (k : ℕ) : ¬ g2Adj k .y .x := id
@[simp] lemma g2Adj_z_u (k : ℕ) (i : Fin k) : ¬ g2Adj k .z (.u i) := id
@[simp] lemma g2Adj_u_z (k : ℕ) (i : Fin k) : ¬ g2Adj k (.u i) .z := id
@[simp] lemma g2Adj_z_v (k : ℕ) (i : Fin k) : ¬ g2Adj k .z (.v i) := id
@[simp] lemma g2Adj_v_z (k : ℕ) (i : Fin k) : ¬ g2Adj k (.v i) .z := id

/-- Decidability of `g2Adj k`. -/
instance instDecidableRelG2Adj (k : ℕ) : DecidableRel (g2Adj k) := fun a b ↦ by
  cases a <;> cases b <;> dsimp only [g2Adj] <;> infer_instance

/-- The sharpness graph $G(2, k)$ on `G2Vertex k` for minimum degree $\delta = 2$. -/
@[expose] def g2Graph (k : ℕ) : SimpleGraph (G2Vertex k) where
  Adj := g2Adj k
  symm := ⟨fun a b h ↦ by cases a <;> cases b <;> simp_all <;> omega⟩
  loopless := ⟨fun a h ↦ by cases a <;> simp_all⟩

lemma g2Graph_def (k : ℕ) :
    g2Graph k = { Adj := g2Adj k, symm := (g2Graph k).symm, loopless := (g2Graph k).loopless } :=
  by rfl

/-- Decidability of adjacency in `g2Graph k`. -/
instance instDecidableRelG2GraphAdj (k : ℕ) : DecidableRel (g2Graph k).Adj :=
  instDecidableRelG2Adj k

@[simp, grind =]
lemma g2Graph_adj (k : ℕ) (a b : G2Vertex k) : (g2Graph k).Adj a b ↔ g2Adj k a b := Iff.rfl

private def g2SwapXYIso (k : ℕ) : g2Graph k ≃g g2Graph k where
  toFun | .x => .y | .y => .x | w => w
  invFun | .x => .y | .y => .x | w => w
  left_inv w := by cases w <;> rfl
  right_inv w := by cases w <;> rfl
  map_rel_iff' {a b} := by cases a <;> cases b <;> simp

/-- For every $k \ge 2$, the graph $G(2, k)$ has minimum degree $2$. -/
theorem minDegree_g2Graph {k : ℕ} (hk : 2 ≤ k) : (g2Graph k).minDegree = 2 := by
  have : Nonempty (G2Vertex k) := ⟨.z⟩
  refine le_antisymm ?_ (le_minDegree_of_forall_le_degree _ 2 fun w ↦ ?_)
  · refine ((g2Graph k).minDegree_le_degree .z).trans ?_
    have hsub : (g2Graph k).neighborFinset .z ⊆ {.x, .y} := by
      intro w hw; rw [mem_neighborFinset] at hw; cases w <;> simp_all
    rw [← card_neighborFinset_eq_degree]; exact (Finset.card_le_card hsub).trans (by simp)
  · rcases w with ⟨iv, ih⟩ | ⟨iv, ih⟩ | _ | _ | _
    · by_cases hi0 : iv = 0
      · exact two_le_degree_of_adj (g2Graph k) (.u ⟨iv, ih⟩) .x .y
          (by simp) (by simp [hi0]) (by simp [hi0])
      · by_cases hik : iv + 1 < k
        · exact two_le_degree_of_adj (g2Graph k) (.u ⟨iv, ih⟩) (.u ⟨iv - 1, by omega⟩)
            (.u ⟨iv + 1, hik⟩) (by simp) (by simp; omega) (by simp)
        · exact two_le_degree_of_adj (g2Graph k) (.u ⟨iv, ih⟩) (.u ⟨iv - 1, by omega⟩)
            (.v ⟨iv, ih⟩) (by simp) (by simp; omega) (by simp; omega)
    · by_cases hi0 : iv = 0
      · exact two_le_degree_of_adj (g2Graph k) (.v ⟨iv, ih⟩) .x .y
          (by simp) (by simp [hi0]) (by simp [hi0])
      · by_cases hik : iv + 1 < k
        · exact two_le_degree_of_adj (g2Graph k) (.v ⟨iv, ih⟩) (.v ⟨iv - 1, by omega⟩)
            (.v ⟨iv + 1, hik⟩) (by simp) (by simp; omega) (by simp)
        · exact two_le_degree_of_adj (g2Graph k) (.v ⟨iv, ih⟩) (.v ⟨iv - 1, by omega⟩)
            (.u ⟨iv, ih⟩) (by simp) (by simp; omega) (by simp; omega)
    · exact two_le_degree_of_adj (g2Graph k) .x .z (.u ⟨0, by omega⟩) (by simp) (by simp) (by simp)
    · exact two_le_degree_of_adj (g2Graph k) .y .z (.u ⟨0, by omega⟩) (by simp) (by simp) (by simp)
    · exact two_le_degree_of_adj (g2Graph k) .z .x .y (by simp) (by simp) (by simp)

private def g2PrefixSet (k m : ℕ) : Set (G2Vertex k) :=
  {w | match w with | .x | .y | .z => True | .u i | .v i => i.1 < m}

private lemma g2_boundary_adj {k m : ℕ} (hm : 1 ≤ m) (hmk : m < k)
    {a b : G2Vertex k} (ha : a ∈ g2PrefixSet k m) (hb : b ∉ g2PrefixSet k m)
    (hadj : (g2Graph k).Adj a b) :
    (a = .u ⟨m - 1, by omega⟩ ∨ a = .v ⟨m - 1, by omega⟩) ∧
      (b = .u ⟨m, hmk⟩ ∨ b = .v ⟨m, hmk⟩) := by
  rcases b with ⟨jb, hjb⟩ | ⟨jb, hjb⟩ | _ | _ | _ <;> try exact absurd trivial hb
  · simp only [g2PrefixSet, Set.mem_ofPred_eq] at hb
    rcases a with ⟨ia, hia⟩ | ⟨ia, hia⟩ | _ | _ | _ <;>
      simp only [g2PrefixSet, Set.mem_ofPred_eq, g2Graph_adj, g2Adj_u_u, g2Adj_v_u, g2Adj_x_u,
        g2Adj_y_u, g2Adj_z_u] at ha hadj
    · exact ⟨Or.inl (congrArg G2Vertex.u (Fin.ext (by dsimp; omega))),
        Or.inl (congrArg G2Vertex.u (Fin.ext (by dsimp; omega)))⟩
    · exact ⟨Or.inr (congrArg G2Vertex.v (Fin.ext (by dsimp; omega))),
        Or.inl (congrArg G2Vertex.u (Fin.ext (by dsimp; omega)))⟩
    · omega
    · omega
  · simp only [g2PrefixSet, Set.mem_ofPred_eq] at hb
    rcases a with ⟨ia, hia⟩ | ⟨ia, hia⟩ | _ | _ | _ <;>
      simp only [g2PrefixSet, Set.mem_ofPred_eq, g2Graph_adj, g2Adj_u_v, g2Adj_v_v, g2Adj_x_v,
        g2Adj_y_v, g2Adj_z_v] at ha hadj
    · exact ⟨Or.inl (congrArg G2Vertex.u (Fin.ext (by dsimp; omega))),
        Or.inr (congrArg G2Vertex.v (Fin.ext (by dsimp; omega)))⟩
    · exact ⟨Or.inr (congrArg G2Vertex.v (Fin.ext (by dsimp; omega))),
        Or.inr (congrArg G2Vertex.v (Fin.ext (by dsimp; omega)))⟩
    · omega
    · omega

private lemma g2Graph_powerDomSeq_two {k : ℕ} (hk : 1 ≤ k) :
    powerDomSeq (g2Graph k) {.x} 2 = g2PrefixSet k 1 := by
  let B₀ : Set (G2Vertex k) := {.x, .z, .u ⟨0, hk⟩, .v ⟨0, hk⟩}
  have h1 : powerDomSeq (g2Graph k) {.x} 1 = B₀ := by
    ext w; rcases w with ⟨iv, ih⟩ | ⟨iv, ih⟩ | _ | _ | _ <;> simp [B₀, powerDomSeq_one]
  rw [powerDomSeq_add_one_of_pos (g2Graph k) {.x} le_rfl, h1,
    zeroForcingStep_eq_insert (p := .z) (w := .y)
      ⟨by simp [B₀], by simp [B₀], by simp, fun w hadj hwnot ↦ by cases w <;> simp_all [B₀]⟩
      fun a ha b hbnot hadj ↦ by
        rcases ha with rfl | rfl | rfl | rfl
        · rcases b with ⟨jb, hjb⟩ | ⟨jb, hjb⟩ | _ | _ | _ <;> simp_all [B₀]
        · cases b <;> simp_all [B₀]
        · exact (em (b = .y)).imp id fun hby ↦ ⟨.y, by simp [B₀], Ne.symm hby, by simp⟩
        · exact (em (b = .y)).imp id fun hby ↦ ⟨.y, by simp [B₀], Ne.symm hby, by simp⟩]
  ext w; rcases w with ⟨iv, ih⟩ | ⟨iv, ih⟩ | _ | _ | _ <;> simp [B₀, g2PrefixSet]

private lemma g2Graph_step_odd {k m : ℕ} (hm : 1 ≤ m) (hmk : m < k) (hodd : m % 2 = 1) :
    (g2Graph k).zeroForcingStep (g2PrefixSet k m) = insert (.u ⟨m, hmk⟩) (g2PrefixSet k m) ∧
      (g2Graph k).zeroForcingStep (insert (.u ⟨m, hmk⟩) (g2PrefixSet k m)) =
        g2PrefixSet k (m + 1) := by
  have hstep1 : (g2Graph k).zeroForcingStep (g2PrefixSet k m) =
      insert (.u ⟨m, hmk⟩) (g2PrefixSet k m) :=
    zeroForcingStep_eq_insert (p := .u ⟨m - 1, by omega⟩)
      ⟨by simp [g2PrefixSet]; omega, by simp [g2PrefixSet], by simp; omega, fun w hadj hwnot ↦ by
        rcases (g2_boundary_adj hm hmk (by simp [g2PrefixSet]; omega) hwnot hadj).2 with rfl | rfl
        · rfl
        · simp only [g2Graph_adj, g2Adj_u_v] at hadj; omega⟩
      fun a ha b hbnot hadj ↦ by
        obtain ⟨ha_eq, rfl | rfl⟩ := g2_boundary_adj hm hmk ha hbnot hadj
        · exact Or.inl rfl
        · rcases ha_eq with rfl | rfl
          · simp only [g2Graph_adj, g2Adj_u_v] at hadj; omega
          · exact Or.inr ⟨.u ⟨m, hmk⟩, by simp [g2PrefixSet], by simp, by simp [hodd]; omega⟩
  let B₁ : Set (G2Vertex k) := insert (.u ⟨m, hmk⟩) (g2PrefixSet k m)
  have hstep2 : (g2Graph k).zeroForcingStep B₁ = insert (.v ⟨m, hmk⟩) B₁ :=
    zeroForcingStep_eq_insert (p := .v ⟨m - 1, by omega⟩)
      ⟨Or.inr (by simp [g2PrefixSet]; omega), by simp [B₁, g2PrefixSet], by simp; omega,
        fun w hadj hwnot ↦ by
          rcases (g2_boundary_adj hm hmk (by simp [g2PrefixSet]; omega)
            (fun h ↦ hwnot (Or.inr h)) hadj).2 with rfl | rfl
          · exact absurd (Or.inl rfl) hwnot
          · rfl⟩
      fun a ha b hbnot hadj ↦ by
        rcases ha with rfl | ha0
        · refine (em (b = .v ⟨m, hmk⟩)).imp id fun hbv ↦ ?_
          have hm1k : m + 1 < k := by
            rcases b with ⟨jb, hjb⟩ | ⟨jb, hjb⟩ | _ | _ | _ <;>
              simp only [B₁, Set.mem_insert_iff, G2Vertex.u.injEq, G2Vertex.v.injEq, Fin.mk.injEq,
                reduceCtorEq, false_or, g2PrefixSet, Set.mem_ofPred_eq, g2Graph_adj, g2Adj_u_u,
                g2Adj_u_v, g2Adj_u_x, g2Adj_u_y, g2Adj_u_z] at hbnot hadj hbv <;> omega
          exact exists_other_unmonitored (g2Graph k) B₁ (.u ⟨m, hmk⟩) b
            (.u ⟨m + 1, hm1k⟩) (.v ⟨m + 1, hm1k⟩) (by simp) (by simp [B₁, g2PrefixSet])
            (by simp [B₁, g2PrefixSet]) (by simp) (by simp [hodd])
        · rcases (g2_boundary_adj hm hmk ha0 (fun h ↦ hbnot (Or.inr h)) hadj).2 with rfl | rfl
          · exact absurd (Or.inl rfl) hbnot
          · exact Or.inl rfl
  refine ⟨hstep1, hstep2.trans ?_⟩
  ext w; rcases w with ⟨iv, ih⟩ | ⟨iv, ih⟩ | _ | _ | _ <;>
    first | (simp [B₁, g2PrefixSet]; done) | (simp [B₁, g2PrefixSet]; omega)

private lemma g2Graph_step_even {k m : ℕ} (hm : 1 ≤ m) (hmk : m < k) (heven : m % 2 = 0) :
    (g2Graph k).zeroForcingStep (g2PrefixSet k m) = insert (.v ⟨m, hmk⟩) (g2PrefixSet k m) ∧
      (g2Graph k).zeroForcingStep (insert (.v ⟨m, hmk⟩) (g2PrefixSet k m)) =
        g2PrefixSet k (m + 1) := by
  have hstep1 : (g2Graph k).zeroForcingStep (g2PrefixSet k m) =
      insert (.v ⟨m, hmk⟩) (g2PrefixSet k m) :=
    zeroForcingStep_eq_insert (p := .v ⟨m - 1, by omega⟩)
      ⟨by simp [g2PrefixSet]; omega, by simp [g2PrefixSet], by simp; omega, fun w hadj hwnot ↦ by
        rcases (g2_boundary_adj hm hmk (by simp [g2PrefixSet]; omega) hwnot hadj).2 with rfl | rfl
        · simp only [g2Graph_adj, g2Adj_v_u] at hadj; omega
        · rfl⟩
      fun a ha b hbnot hadj ↦ by
        obtain ⟨ha_eq, rfl | rfl⟩ := g2_boundary_adj hm hmk ha hbnot hadj
        · rcases ha_eq with rfl | rfl
          · exact Or.inr ⟨.v ⟨m, hmk⟩, by simp [g2PrefixSet], by simp, by simp; omega⟩
          · simp only [g2Graph_adj, g2Adj_v_u] at hadj; omega
        · exact Or.inl rfl
  let B₁ : Set (G2Vertex k) := insert (.v ⟨m, hmk⟩) (g2PrefixSet k m)
  have hstep2 : (g2Graph k).zeroForcingStep B₁ = insert (.u ⟨m, hmk⟩) B₁ :=
    zeroForcingStep_eq_insert (p := .u ⟨m - 1, by omega⟩)
      ⟨Or.inr (by simp [g2PrefixSet]; omega), by simp [B₁, g2PrefixSet], by simp; omega,
        fun w hadj hwnot ↦ by
          rcases (g2_boundary_adj hm hmk (by simp [g2PrefixSet]; omega)
            (fun h ↦ hwnot (Or.inr h)) hadj).2 with rfl | rfl
          · rfl
          · exact absurd (Or.inl rfl) hwnot⟩
      fun a ha b hbnot hadj ↦ by
        rcases ha with rfl | ha0
        · refine (em (b = .u ⟨m, hmk⟩)).imp id fun hbu ↦ ?_
          have hm1k : m + 1 < k := by
            rcases b with ⟨jb, hjb⟩ | ⟨jb, hjb⟩ | _ | _ | _ <;>
              simp only [B₁, Set.mem_insert_iff, G2Vertex.u.injEq, G2Vertex.v.injEq, Fin.mk.injEq,
                reduceCtorEq, false_or, g2PrefixSet, Set.mem_ofPred_eq, g2Graph_adj, g2Adj_v_u,
                g2Adj_v_v, g2Adj_v_x, g2Adj_v_y, g2Adj_v_z] at hbnot hadj hbu <;> omega
          exact exists_other_unmonitored (g2Graph k) B₁ (.v ⟨m, hmk⟩) b
            (.v ⟨m + 1, hm1k⟩) (.u ⟨m + 1, hm1k⟩) (by simp) (by simp [B₁, g2PrefixSet])
            (by simp [B₁, g2PrefixSet]) (by simp) (by simp; omega)
        · rcases (g2_boundary_adj hm hmk ha0 (fun h ↦ hbnot (Or.inr h)) hadj).2 with rfl | rfl
          · exact Or.inl rfl
          · exact absurd (Or.inl rfl) hbnot
  refine ⟨hstep1, hstep2.trans ?_⟩
  ext w; rcases w with ⟨iv, ih⟩ | ⟨iv, ih⟩ | _ | _ | _ <;>
    first | (simp [B₁, g2PrefixSet]; done) | (simp [B₁, g2PrefixSet]; omega)

private lemma g2Graph_powerDomSeq_two_mul {k m : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k) :
    powerDomSeq (g2Graph k) {.x} (2 * m) = g2PrefixSet k m := by
  induction m with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
    · simpa using g2Graph_powerDomSeq_two hmk
    · have hnk : n < k := by omega
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
        powerDomSeq_add_one_of_pos (g2Graph k) {.x} (by omega),
        powerDomSeq_add_one_of_pos (g2Graph k) {.x} (by omega), ih (by omega) hnk.le]
      by_cases hpar : n % 2 = 1
      · obtain ⟨hs1, hs2⟩ := g2Graph_step_odd hn hnk hpar; rw [hs1, hs2]
      · obtain ⟨hs1, hs2⟩ := g2Graph_step_even hn hnk (by omega); rw [hs1, hs2]

private lemma g2Graph_x_pds_and_radius {k : ℕ} (hk : 1 ≤ k) :
    IsPowerDominatingSet (g2Graph k) {.x} ∧ propagationRadiusOf (g2Graph k) {.x} = 2 * k := by
  have huniv : powerDomSeq (g2Graph k) {.x} (2 * k) = Set.univ := by
    rw [g2Graph_powerDomSeq_two_mul hk le_rfl]; ext w; cases w <;> simp [g2PrefixSet]
  refine isPowerDominatingSet_and_propagationRadiusOf_eq (by omega) huniv ?_
  rcases eq_or_lt_of_le hk with rfl | hk2
  · exact ⟨.y, by simp [powerDomSeq_one]⟩
  · have hlt : k - 1 < k := by omega
    rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega,
      powerDomSeq_add_one_of_pos (g2Graph k) {.x} (by omega),
      g2Graph_powerDomSeq_two_mul (by omega) hlt.le]
    by_cases hpar : (k - 1) % 2 = 1
    · rw [(g2Graph_step_odd (by omega) hlt hpar).1]; exact ⟨.v ⟨k - 1, hlt⟩, by simp [g2PrefixSet]⟩
    · rw [(g2Graph_step_even (by omega) hlt (by omega)).1]
      exact ⟨.u ⟨k - 1, hlt⟩, by simp [g2PrefixSet]⟩

/-- For every $k \ge 1$, `{x}` is a power dominating set of $G(2, k)$. -/
theorem isPowerDominatingSet_g2Graph_x {k : ℕ} (hk : 1 ≤ k) :
    IsPowerDominatingSet (g2Graph k) {.x} := (g2Graph_x_pds_and_radius hk).1

/-- For every $k \ge 1$, `{x}` has propagation radius $2k$ in $G(2, k)$. -/
theorem propagationRadiusOf_g2Graph_x {k : ℕ} (hk : 1 ≤ k) :
    propagationRadiusOf (g2Graph k) {.x} = 2 * k := (g2Graph_x_pds_and_radius hk).2

/-- For every $k \ge 1$, `{y}` is a power dominating set of $G(2, k)$. -/
theorem isPowerDominatingSet_g2Graph_y {k : ℕ} (hk : 1 ≤ k) :
    IsPowerDominatingSet (g2Graph k) {.y} :=
  Iso.singleton_pds (g2SwapXYIso k) (isPowerDominatingSet_g2Graph_x hk)

/-- For every $k \ge 1$, `{y}` has propagation radius $2k$ in $G(2, k)$. -/
theorem propagationRadiusOf_g2Graph_y {k : ℕ} (hk : 1 ≤ k) :
    propagationRadiusOf (g2Graph k) {.y} = 2 * k :=
  (Iso.singleton_radius (g2SwapXYIso k) .x).trans (propagationRadiusOf_g2Graph_x hk)

/-- For every $k \ge 1$, `{z}` is not a power dominating set of $G(2, k)$. -/
theorem not_isPowerDominatingSet_g2Graph_z {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsPowerDominatingSet (g2Graph k) {.z} := by
  let B : Set (G2Vertex k) := {.z, .x, .y}
  refine not_isPowerDominatingSet_of_step_fixed (B := B)
    (fun w hw ↦ by
      simp only [setClosedNeighborSet_singleton, mem_closedNeighborSet] at hw
      cases w <;> simp_all [B])
    (fun a ha w hwnot hadj ↦ ?_) (b₀ := .u ⟨0, hk⟩) (by simp [B])
  rcases ha with rfl | rfl | rfl
  · cases w <;> simp_all [B]
  · exact exists_other_unmonitored (g2Graph k) B .x w (.u ⟨0, hk⟩) (.v ⟨0, hk⟩)
      (by simp) (by simp [B]) (by simp [B]) (by simp) (by simp)
  · exact exists_other_unmonitored (g2Graph k) B .y w (.u ⟨0, hk⟩) (.v ⟨0, hk⟩)
      (by simp) (by simp [B]) (by simp [B]) (by simp) (by simp)

/-- For every $k \ge 3$, `{u₁}` (`{G2Vertex.u ⟨0, ...⟩}`) is not a power dominating set of
$G(2, k)$. -/
theorem not_isPowerDominatingSet_g2Graph_u0 {k : ℕ} (hk : 3 ≤ k) :
    ¬ IsPowerDominatingSet (g2Graph k) {.u ⟨0, by omega⟩} := by
  let B : Set (G2Vertex k) := {.u ⟨0, by omega⟩, .x, .y, .u ⟨1, by omega⟩}
  refine not_isPowerDominatingSet_of_step_fixed (B := B)
    (fun w hw ↦ by
      simp only [setClosedNeighborSet_singleton, mem_closedNeighborSet] at hw
      rcases w with ⟨iv, ih⟩ | ⟨iv, ih⟩ | _ | _ | _ <;>
        first | (simp_all [B]; done) | (simp_all [B]; omega))
    (fun a ha w hwnot hadj ↦ ?_) (b₀ := .z) (by simp [B])
  rcases ha with rfl | rfl | rfl | rfl
  · rcases w with ⟨iv, ih⟩ | ⟨iv, ih⟩ | _ | _ | _ <;>
      first | (simp_all [B]; done) | (simp_all [B]; omega)
  · exact exists_other_unmonitored (g2Graph k) B .x w .z (.v ⟨0, by omega⟩)
      (by simp) (by simp [B]) (by simp [B]) (by simp) (by simp)
  · exact exists_other_unmonitored (g2Graph k) B .y w .z (.v ⟨0, by omega⟩)
      (by simp) (by simp [B]) (by simp [B]) (by simp) (by simp)
  · exact exists_other_unmonitored (g2Graph k) B (.u ⟨1, by omega⟩) w
      (.v ⟨0, by omega⟩) (.u ⟨2, by omega⟩)
      (by simp) (by simp [B]) (by simp [B]) (by simp) (by simp)

/-- For every $k \ge 4$, `{v₁}` (`{G2Vertex.v ⟨0, ...⟩}`) is not a power dominating set of
$G(2, k)$, stalling at $\{x, y, v_1, v_2, u_2, v_3\}$. -/
theorem not_isPowerDominatingSet_g2Graph_v0 {k : ℕ} (hk : 4 ≤ k) :
    ¬ IsPowerDominatingSet (g2Graph k) {.v ⟨0, by omega⟩} := by
  let B : Set (G2Vertex k) :=
    {.x, .y, .v ⟨0, by omega⟩, .v ⟨1, by omega⟩, .u ⟨1, by omega⟩, .v ⟨2, by omega⟩}
  refine not_isPowerDominatingSet_of_step_fixed (B := B)
    (fun w hw ↦ by
      simp only [setClosedNeighborSet_singleton, mem_closedNeighborSet] at hw
      rcases w with ⟨iv, ih⟩ | ⟨iv, ih⟩ | _ | _ | _ <;>
        first | (simp_all [B]; done) | (simp_all [B]; omega))
    (fun a ha w hwnot hadj ↦ ?_) (b₀ := .z) (by simp [B])
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · exact exists_other_unmonitored (g2Graph k) B .x w .z (.u ⟨0, by omega⟩)
      (by simp) (by simp [B]) (by simp [B]) (by simp) (by simp)
  · exact exists_other_unmonitored (g2Graph k) B .y w .z (.u ⟨0, by omega⟩)
      (by simp) (by simp [B]) (by simp [B]) (by simp) (by simp)
  · rcases w with ⟨iv, ih⟩ | ⟨iv, ih⟩ | _ | _ | _ <;>
      first | (simp_all [B]; done) | (simp_all [B]; omega)
  · rcases w with ⟨iv, ih⟩ | ⟨iv, ih⟩ | _ | _ | _ <;>
      first | (simp_all [B]; done) | (simp_all [B]; omega)
  · exact exists_other_unmonitored (g2Graph k) B (.u ⟨1, by omega⟩) w
      (.u ⟨0, by omega⟩) (.u ⟨2, by omega⟩)
      (by simp) (by simp [B]) (by simp [B]) (by simp) (by simp)
  · exact exists_other_unmonitored (g2Graph k) B (.v ⟨2, by omega⟩) w
      (.v ⟨3, by omega⟩) (.u ⟨3, by omega⟩)
      (by simp) (by simp [B]) (by simp [B]) (by simp) (by simp)

private lemma g2Graph_singleton_pds_candidates {k : ℕ} {w : G2Vertex k}
    (hw : IsPowerDominatingSet (g2Graph k) {w}) :
    w = .x ∨ w = .y ∨ w = .z ∨ (∃ hk : 0 < k, w = .u ⟨0, hk⟩ ∨ w = .v ⟨0, hk⟩) := by
  have htwins : (g2Graph k).neighborSet .x \ {.y} = (g2Graph k).neighborSet .y \ {.x} := by
    ext a; cases a <;> simp
  rcases singleton_pds_mem_of_twins (by simp : (.x : G2Vertex k) ≠ .y) htwins hw with
    rfl | rfl | hadj
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · cases w with
    | x | y => simp at hadj
    | z => exact Or.inr (Or.inr (Or.inl rfl))
    | u i =>
      simp only [g2Graph_adj, g2Adj_x_u] at hadj
      exact Or.inr (Or.inr (Or.inr ⟨i.2.trans_le' (Nat.zero_le _),
        Or.inl (congrArg G2Vertex.u (Fin.ext hadj))⟩))
    | v i =>
      simp only [g2Graph_adj, g2Adj_x_v] at hadj
      exact Or.inr (Or.inr (Or.inr ⟨i.2.trans_le' (Nat.zero_le _),
        Or.inr (congrArg G2Vertex.v (Fin.ext hadj))⟩))

/-- For every $k \ge 4$, `{w}` is a power dominating set of $G(2, k)$ iff `w = x` or `w = y`. -/
theorem isPowerDominatingSet_g2Graph_singleton_iff {k : ℕ} (hk : 4 ≤ k) (w : G2Vertex k) :
    IsPowerDominatingSet (g2Graph k) {w} ↔ w = .x ∨ w = .y := by
  refine ⟨fun hw ↦ ?_, fun h ↦ h.elim
    (fun hwx ↦ hwx ▸ isPowerDominatingSet_g2Graph_x (by omega))
    (fun hwy ↦ hwy ▸ isPowerDominatingSet_g2Graph_y (by omega))⟩
  rcases g2Graph_singleton_pds_candidates hw with rfl | rfl | rfl | ⟨_, rfl | rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd hw (not_isPowerDominatingSet_g2Graph_z (by omega))
  · exact absurd hw (not_isPowerDominatingSet_g2Graph_u0 (by omega))
  · exact absurd hw (not_isPowerDominatingSet_g2Graph_v0 hk)

/-- For every $k \ge 1$, $\gamma_p(G(2, k)) = 1$. -/
theorem powerDominationNumber_g2Graph {k : ℕ} (hk : 1 ≤ k) :
    powerDominationNumber (g2Graph k) = 1 :=
  powerDominationNumber_eq_one_of_singleton (isPowerDominatingSet_g2Graph_x hk)

/-- For every $k \ge 4$, $\mathrm{rad}_p(G(2, k)) = 2k$. -/
theorem propagationRadius_g2Graph {k : ℕ} (hk : 4 ≤ k) :
    propagationRadius (g2Graph k) = 2 * k := by
  refine propagationRadius_eq_of_forall_singleton (isPowerDominatingSet_g2Graph_x (by omega))
    (propagationRadiusOf_g2Graph_x (by omega)) fun w hw ↦ ?_
  rcases (isPowerDominatingSet_g2Graph_singleton_iff hk w).mp hw with rfl | rfl
  · exact (propagationRadiusOf_g2Graph_x (by omega)).ge
  · exact (propagationRadiusOf_g2Graph_y (by omega)).ge

/-- For every $k \ge 4$, $\mathrm{rad}_p(G(2, k)) = |V(G(2, k))| - \delta(G(2, k)) - 1 = 2k$. -/
theorem propagationRadius_g2Graph_eq_card_sub_minDegree_sub_one {k : ℕ} (hk : 4 ≤ k) :
    propagationRadius (g2Graph k) = Fintype.card (G2Vertex k) - (g2Graph k).minDegree - 1 := by
  rw [propagationRadius_g2Graph hk, card_g2Vertex, minDegree_g2Graph (by omega)]; omega

/-! #### Proof-Step Counterexample at $k = 3$ -/

private lemma forall_g2Vertex3 {P : G2Vertex 3 → Prop} :
    (∀ w, P w) ↔ P (.u 0) ∧ P (.u 1) ∧ P (.u 2) ∧ P (.v 0) ∧ P (.v 1) ∧ P (.v 2) ∧
      P .x ∧ P .y ∧ P .z :=
  ⟨fun h ↦ ⟨h _, h _, h _, h _, h _, h _, h _, h _, h _⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ w ↦ by
     rcases w with i | i | _ | _ | _
     · fin_cases i <;> assumption
     · fin_cases i <;> assumption
     · exact h7
     · exact h8
     · exact h9⟩

private lemma g2Graph_three_v0_steps :
    powerDomSeq (g2Graph 3) {.v 0} 4 = {.v 0, .x, .y, .v 1, .u 1, .v 2, .u 2, .u 0} ∧
      powerDomSeq (g2Graph 3) {.v 0} 5 = Set.univ := by
  have h1 : powerDomSeq (g2Graph 3) {.v 0} 1 = {.v 0, .x, .y, .v 1, .u 1} := by
    rw [Set.ext_iff, forall_g2Vertex3]; simp [powerDomSeq_one]
  have h2 : powerDomSeq (g2Graph 3) {.v 0} 2 = {.v 0, .x, .y, .v 1, .u 1, .v 2} := by
    rw [powerDomSeq_add_one_of_pos (g2Graph 3) _ le_rfl, h1, Set.ext_iff, forall_g2Vertex3]
    simp [mem_zeroForcingStep, zeroForces_iff, forall_g2Vertex3]
  have h3 : powerDomSeq (g2Graph 3) {.v 0} 3 = {.v 0, .x, .y, .v 1, .u 1, .v 2, .u 2} := by
    rw [powerDomSeq_add_one_of_pos (g2Graph 3) _ (by omega), h2, Set.ext_iff, forall_g2Vertex3]
    simp [mem_zeroForcingStep, zeroForces_iff, forall_g2Vertex3]
  have h4 : powerDomSeq (g2Graph 3) {.v 0} 4 = {.v 0, .x, .y, .v 1, .u 1, .v 2, .u 2, .u 0} := by
    rw [powerDomSeq_add_one_of_pos (g2Graph 3) _ (by omega), h3, Set.ext_iff, forall_g2Vertex3]
    simp [mem_zeroForcingStep, zeroForces_iff, forall_g2Vertex3]
  refine ⟨h4, ?_⟩
  rw [powerDomSeq_add_one_of_pos (g2Graph 3) _ (by omega), h4, Set.ext_iff, forall_g2Vertex3]
  simp [mem_zeroForcingStep, zeroForces_iff, forall_g2Vertex3]

/-- At $k = 3$, `{v₁}` (`{G2Vertex.v ⟨0, ...⟩}`) is a power dominating set of $G(2, 3)$. -/
theorem erratum_g2Graph_three_v1_isPowerDominatingSet :
    IsPowerDominatingSet (g2Graph 3) {G2Vertex.v ⟨0, by decide⟩} :=
  (isPowerDominatingSet_and_propagationRadiusOf_eq (r := 5) (by omega)
    g2Graph_three_v0_steps.2 ⟨.z, by rw [g2Graph_three_v0_steps.1]; simp⟩).1

/-- At $k = 3$, `{v₁}` has propagation radius $5$ in $G(2, 3)$ ($5 < 6 = 2 \cdot 3$). -/
theorem erratum_g2Graph_three_v1_propagationRadiusOf :
    propagationRadiusOf (g2Graph 3) {G2Vertex.v ⟨0, by decide⟩} = 5 :=
  (isPowerDominatingSet_and_propagationRadiusOf_eq (r := 5) (by omega)
    g2Graph_three_v0_steps.2 ⟨.z, by rw [g2Graph_three_v0_steps.1]; simp⟩).2

/-- At $k = 3$, $\mathrm{rad}_p(G(2, 3)) = 5 < |V(G(2, 3))| - \delta(G(2, 3)) - 1 = 6$. -/
theorem erratum_g2Graph_three_propagationRadius : propagationRadius (g2Graph 3) = 5 := by
  refine propagationRadius_eq_of_forall_singleton erratum_g2Graph_three_v1_isPowerDominatingSet
    erratum_g2Graph_three_v1_propagationRadiusOf fun w hw ↦ ?_
  rcases g2Graph_singleton_pds_candidates hw with rfl | rfl | rfl | ⟨_, rfl | rfl⟩
  · rw [propagationRadiusOf_g2Graph_x (by omega)]; omega
  · rw [propagationRadiusOf_g2Graph_y (by omega)]; omega
  · exact absurd hw (not_isPowerDominatingSet_g2Graph_z (by omega))
  · exact absurd hw (not_isPowerDominatingSet_g2Graph_u0 (by omega))
  · rw [erratum_g2Graph_three_v1_propagationRadiusOf]

end G2Family

end Papers.arxiv_2510_02211
