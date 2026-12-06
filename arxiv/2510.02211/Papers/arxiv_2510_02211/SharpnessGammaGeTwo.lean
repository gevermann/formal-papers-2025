module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Imran Allie, Brandon du Preez, Dean Reagon, and Adriana Roux, "Bounds on the propagation radius
in power domination", arXiv:2510.02211v2 (2026-01-21), https://arxiv.org/abs/2510.02211.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import PaperLib.Combinatorics.StructuralDecomposition.Split
public import Papers.arxiv_2510_02211.UpperBoundsGammaGeTwo

import Papers.arxiv_2510_02211.ForcingReversals

/-!
# Sharpness Constructions for the Propagation Radius Bound When $\gamma_p(G) \ge 2$

Extremal graph families and join reduction establishing sharpness of the piecewise upper bound on
$\mathrm{rad}_p(G)$ for graphs with minimum degree $\delta(G) \ge 2$ and power domination number
$\gamma_p(G) \ge 2$ in Imran Allie, Brandon du Preez, Dean Reagon, and Adriana Roux, *Bounds on
the propagation radius in power domination* (`arXiv:2510.02211v2`):

1. **Triangle-attached path family $D(k)$ (`Papers.arxiv_2510_02211.dGraph`)**: for every
   $k \ge 2$, $D(k)$ is connected of order $3k$, minimum degree $2$, power domination number $k$,
   and propagation radius $1 = 3k - k - 2k + 1$, attaining the upper bound for $\delta = 2$ and all
   $\gamma_p \ge 2$.
2. **Power domination of complete joins
   (`Papers.arxiv_2510_02211.isPowerDominatingSet_of_join_inl`,
   `Papers.arxiv_2510_02211.powerDominationNumber_and_propagationRadius_join`)**: if $G$ and $H$
   have no isolated vertices and satisfy $\gamma_p(G) \ge 2$ and $\gamma_p(H) \ge 2$, then $G + H$
   has $\gamma_p(G + H) = 2$, $\mathrm{rad}_p(G + H) = 1$, order $|V(G)| + |V(H)|$, and minimum
   degree $\min\{\delta(G) + |V(H)|, \delta(H) + |V(G)|\}$.
3. **Recursive join family $F(\delta)$ (`Papers.arxiv_2510_02211.fGraph`)**: constructed from
   $\overline{K_3}$, $2K_2$, $K_{3,3}$, and $\overline{K_3} + K_{3,3}$ via
   $F(\delta + 4) = 2K_2 + F(\delta)$ for $\delta \ne 2$, providing for every $\delta \ge 3$ a
   connected graph of order $\delta + 3$, minimum degree $\delta$, $\gamma_p(F(\delta)) = 2$, and
   $\mathrm{rad}_p(F(\delta)) = 1 = (\delta + 3) - \delta - 2$.

## Main declarations

- **Sharpness family $D(k)$ for $\delta = 2, \gamma_p \ge 2$**:
  `Papers.arxiv_2510_02211.DGraphVertex`, `Papers.arxiv_2510_02211.dGraph`,
  `Papers.arxiv_2510_02211.dGraphSpine`, `Papers.arxiv_2510_02211.card_dGraphVertex`,
  `Papers.arxiv_2510_02211.connected_dGraph`, `Papers.arxiv_2510_02211.minDegree_dGraph`,
  `Papers.arxiv_2510_02211.isDominatingSet_dGraphSpine`,
  `Papers.arxiv_2510_02211.ncard_dGraphSpine`,
  `Papers.arxiv_2510_02211.powerDominationNumber_dGraph`,
  `Papers.arxiv_2510_02211.isMinimumPowerDominatingSet_dGraphSpine`,
  `Papers.arxiv_2510_02211.propagationRadius_dGraph`,
  `Papers.arxiv_2510_02211.propagationRadius_dGraph_eq_upperBound`.
- **Complete join lemma**: `Papers.arxiv_2510_02211.connected_join`,
  `Papers.arxiv_2510_02211.degree_join_inl`, `Papers.arxiv_2510_02211.degree_join_inr`,
  `Papers.arxiv_2510_02211.minDegree_join`,
  `Papers.arxiv_2510_02211.isDominatingSet_join_pair`,
  `Papers.arxiv_2510_02211.isPowerDominatingSet_of_join_inl`,
  `Papers.arxiv_2510_02211.isPowerDominatingSet_of_join_inr`,
  `Papers.arxiv_2510_02211.powerDominationNumber_join_eq_two`,
  `Papers.arxiv_2510_02211.propagationRadius_join_eq_one`,
  `Papers.arxiv_2510_02211.powerDominationNumber_and_propagationRadius_join`.
- **Sharpness family $F(\delta)$ for $\gamma_p = 2, \delta \ge 3$**:
  `Papers.arxiv_2510_02211.isRegularOfDegree_twoK2Graph`,
  `Papers.arxiv_2510_02211.minDegree_twoK2Graph`,
  `Papers.arxiv_2510_02211.not_isIsolated_twoK2Graph`,
  `Papers.arxiv_2510_02211.powerDominationNumber_twoK2Graph`,
  `Papers.arxiv_2510_02211.FGraphVertex`, `Papers.arxiv_2510_02211.fGraph`,
  `Papers.arxiv_2510_02211.fGraphAddFourIso`, `Papers.arxiv_2510_02211.card_fGraphVertex`,
  `Papers.arxiv_2510_02211.connected_fGraph`, `Papers.arxiv_2510_02211.minDegree_fGraph`,
  `Papers.arxiv_2510_02211.not_isIsolated_fGraph`,
  `Papers.arxiv_2510_02211.powerDominationNumber_fGraph`,
  `Papers.arxiv_2510_02211.propagationRadius_fGraph`,
  `Papers.arxiv_2510_02211.propagationRadius_fGraph_eq_card_sub_minDegree_sub_two`,
  `Papers.arxiv_2510_02211.propagationRadius_fGraph_eq_upperBound`.

## Source correspondence

- **Theorem 5.2** (sharpness for $\delta = 2$ and for $\gamma_p = 2$,
  `Bounds_on_the_propagation_radius_in_power_domination_v2.tex:715–767, 799–934`):
  `Papers.arxiv_2510_02211.propagationRadius_dGraph_eq_upperBound`,
  `Papers.arxiv_2510_02211.propagationRadius_fGraph_eq_card_sub_minDegree_sub_two`,
  `Papers.arxiv_2510_02211.propagationRadius_fGraph_eq_upperBound`.
- **Figure 7** (`Bounds_on_the_propagation_radius_in_power_domination_v2.tex:718–763`):
  `Papers.arxiv_2510_02211.DGraphVertex`,
  `Papers.arxiv_2510_02211.dGraph`, `Papers.arxiv_2510_02211.dGraphSpine`,
  `Papers.arxiv_2510_02211.connected_dGraph`, `Papers.arxiv_2510_02211.minDegree_dGraph`,
  `Papers.arxiv_2510_02211.powerDominationNumber_dGraph`,
  `Papers.arxiv_2510_02211.propagationRadius_dGraph`.
- **Lemma 5.3** (`Bounds_on_the_propagation_radius_in_power_domination_v2.tex:770–797`):
  `Papers.arxiv_2510_02211.isPowerDominatingSet_of_join_inl`,
  `Papers.arxiv_2510_02211.isPowerDominatingSet_of_join_inr`,
  `Papers.arxiv_2510_02211.powerDominationNumber_join_eq_two`,
  `Papers.arxiv_2510_02211.propagationRadius_join_eq_one`,
  `Papers.arxiv_2510_02211.minDegree_join`,
  `Papers.arxiv_2510_02211.powerDominationNumber_and_propagationRadius_join`.
- **Figure 8** (`Bounds_on_the_propagation_radius_in_power_domination_v2.tex:804–930`):
  `Papers.arxiv_2510_02211.FGraphVertex`,
  `Papers.arxiv_2510_02211.fGraph`, `Papers.arxiv_2510_02211.fGraphAddFourIso`,
  `Papers.arxiv_2510_02211.card_fGraphVertex`, `Papers.arxiv_2510_02211.connected_fGraph`,
  `Papers.arxiv_2510_02211.minDegree_fGraph`,
  `Papers.arxiv_2510_02211.powerDominationNumber_fGraph`,
  `Papers.arxiv_2510_02211.propagationRadius_fGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_02211

open SimpleGraph

/-! ### 1. Sharpness Family $D(k)$ for $\delta = 2$ and $\gamma_p \ge 2$ -/

section DGraph

/-- Vertex carrier `Fin k × Fin 3` of the sharpness graph `Papers.arxiv_2510_02211.dGraph k`,
where `(i, 0)` is the `i`-th spine path vertex $v_i$ and `(i, 1), (i, 2)` form an attached
adjacent pair sharing a triangle with `(i, 0)`. -/
abbrev DGraphVertex (k : ℕ) : Type := Fin k × Fin 3

/-- The sharpness graph $D(k)$ on `Fin k × Fin 3`, formed from a spine path on
`(0, 0), ..., (k - 1, 0)` by attaching to each spine vertex `(i, 0)` an adjacent pair
`(i, 1), (i, 2)`. -/
def dGraph (k : ℕ) : SimpleGraph (DGraphVertex k) where
  Adj u v :=
    (u.1 = v.1 ∧ u.2 ≠ v.2) ∨
      (u.2 = 0 ∧ v.2 = 0 ∧ (u.1.1 + 1 = v.1.1 ∨ v.1.1 + 1 = u.1.1))
  symm.symm := fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1.symm, h2.symm⟩)
    fun ⟨h1, h2, h3⟩ ↦ Or.inr ⟨h2, h1, h3.symm⟩
  loopless.irrefl := fun _ h ↦ h.elim (fun ⟨_, hne⟩ ↦ hne rfl) fun ⟨_, _, hp⟩ ↦ by omega

lemma dGraph_def (k : ℕ) :
    (dGraph k).Adj = fun u v ↦
      (u.1 = v.1 ∧ u.2 ≠ v.2) ∨
        (u.2 = 0 ∧ v.2 = 0 ∧ (u.1.1 + 1 = v.1.1 ∨ v.1.1 + 1 = u.1.1)) := by rfl

/-- Decidable adjacency relation on `Papers.arxiv_2510_02211.dGraph`. -/
instance instDecidableRelDGraphAdj (k : ℕ) : DecidableRel (dGraph k).Adj := fun u v ↦
  inferInstanceAs (Decidable
    ((u.1 = v.1 ∧ u.2 ≠ v.2) ∨
      (u.2 = 0 ∧ v.2 = 0 ∧ (u.1.1 + 1 = v.1.1 ∨ v.1.1 + 1 = u.1.1))))

@[simp, grind =]
lemma dGraph_adj {k : ℕ} (u v : DGraphVertex k) :
    (dGraph k).Adj u v ↔
      (u.1 = v.1 ∧ u.2 ≠ v.2) ∨
        (u.2 = 0 ∧ v.2 = 0 ∧ (u.1.1 + 1 = v.1.1 ∨ v.1.1 + 1 = u.1.1)) := Iff.rfl

/-- The spine vertex set $\{v_1, \dots, v_k\} = \{(i, 0) : i \in \mathrm{Fin}\,k\}$ of `dGraph k`.
-/
def dGraphSpine (k : ℕ) : Set (DGraphVertex k) := {x | x.2 = 0}

lemma dGraphSpine_def (k : ℕ) : dGraphSpine k = {x | x.2 = 0} := by rfl

@[simp, grind =]
lemma mem_dGraphSpine {k : ℕ} (x : DGraphVertex k) : x ∈ dGraphSpine k ↔ x.2 = 0 := Iff.rfl

/-- The graph `dGraph k` has order `3 * k`. -/
theorem card_dGraphVertex (k : ℕ) : Fintype.card (DGraphVertex k) = 3 * k := by
  simp [DGraphVertex, Nat.mul_comm]

/-- For every `1 ≤ k`, `dGraph k` is connected. -/
theorem connected_dGraph {k : ℕ} (hk : 1 ≤ k) : (dGraph k).Connected := by
  let v₀ : DGraphVertex k := (⟨0, hk⟩, 0)
  have : Nonempty (DGraphVertex k) := ⟨v₀⟩
  have hspine : ∀ (n : ℕ) (hn : n < k), (dGraph k).Reachable v₀ (⟨n, hn⟩, 0) := by
    intro n; induction n with
    | zero => intro _; exact Reachable.rfl
    | succ n ih =>
      intro hn
      exact (ih (by omega)).trans (Adj.reachable (Or.inr ⟨rfl, rfl, Or.inl rfl⟩))
  have hreach : ∀ x : DGraphVertex k, (dGraph k).Reachable v₀ x := fun ⟨i, j⟩ ↦ by
    by_cases hj : j = 0
    · exact hj ▸ hspine i.1 i.2
    · exact (hspine i.1 i.2).trans (Adj.reachable (Or.inl ⟨rfl, Ne.symm hj⟩))
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

private lemma neighborSet_dGraph_of_snd_ne_zero {k : ℕ} {i : Fin k} {j : Fin 3} (hj : j ≠ 0) :
    (dGraph k).neighborSet (i, j) = {w : DGraphVertex k | w.1 = i ∧ w.2 ≠ j} := by
  ext ⟨i', j'⟩
  simp only [mem_neighborSet, dGraph_adj, Set.mem_ofPred_eq, hj, false_and, or_false]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩

/-- For every `1 ≤ k`, `dGraph k` has minimum degree `2`. -/
theorem minDegree_dGraph {k : ℕ} (hk : 1 ≤ k) : (dGraph k).minDegree = 2 := by
  let i₀ : Fin k := ⟨0, hk⟩
  have : Nonempty (DGraphVertex k) := ⟨(i₀, 0)⟩
  refine le_antisymm ?_ ((dGraph k).le_minDegree_of_forall_le_degree 2 fun ⟨i, j⟩ ↦ ?_)
  · have hN : (dGraph k).neighborSet (i₀, 1) = {(i₀, 0), (i₀, 2)} := by
      rw [neighborSet_dGraph_of_snd_ne_zero (by decide)]
      ext ⟨i', j'⟩
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      refine ⟨fun ⟨hi, hj⟩ ↦ ?_, ?_⟩
      · subst hi; fin_cases j' <;> simp at hj ⊢
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
    have hdeg : (dGraph k).degree (i₀, 1) = 2 := by
      rw [← ncard_neighborSet, hN]
      exact Set.ncard_pair (by simp)
    exact ((dGraph k).minDegree_le_degree (i₀, 1)).trans_eq hdeg
  · let a : Fin 3 := if j = 0 then 1 else 0
    let b : Fin 3 := if j = 2 then 1 else 2
    have hab : (i, a) ≠ (i, b) := by
      simp only [ne_eq, Prod.mk.injEq, true_and]; fin_cases j <;> decide
    have hsub : ({(i, a), (i, b)} : Set (DGraphVertex k)) ⊆ (dGraph k).neighborSet (i, j) := by
      rintro x (rfl | rfl)
      · exact Or.inl ⟨rfl, by dsimp [a]; fin_cases j <;> decide⟩
      · exact Or.inl ⟨rfl, by dsimp [b]; fin_cases j <;> decide⟩
    rw [← ncard_neighborSet, ← Set.ncard_pair hab]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)

/-- The spine `dGraphSpine k` is a dominating set of `dGraph k`. -/
theorem isDominatingSet_dGraphSpine (k : ℕ) : (dGraph k).IsDominatingSet (dGraphSpine k) := by
  rw [isDominatingSet_iff_setClosedNeighborSet_eq_univ]
  refine Set.eq_univ_iff_forall.mpr fun ⟨i, j⟩ ↦ (dGraph k).mem_setClosedNeighborSet _ _ |>.mpr ?_
  by_cases hj : j = 0
  · exact Or.inl hj
  · exact Or.inr ⟨(i, 0), rfl, Or.inl ⟨rfl, Ne.symm hj⟩⟩

/-- The spine `dGraphSpine k` has cardinality `k`. -/
theorem ncard_dGraphSpine (k : ℕ) : (dGraphSpine k).ncard = k := by
  have heq : dGraphSpine k = Set.range (fun i : Fin k ↦ (i, (0 : Fin 3))) := by
    ext ⟨i, j⟩; simp only [mem_dGraphSpine, Set.mem_range, Prod.mk.injEq, exists_eq_left]
    exact ⟨Eq.symm, Eq.symm⟩
  rw [heq, Set.ncard_range_of_injective (fun i₁ i₂ h ↦ (Prod.mk.inj h).1),
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- For every `k : ℕ`, `dGraph k` has power domination number `k`. -/
theorem powerDominationNumber_dGraph (k : ℕ) : powerDominationNumber (dGraph k) = k := by
  refine le_antisymm ?_ (le_powerDominationNumber_iff.mpr fun S hS ↦ ?_)
  · exact (powerDominationNumber_le_of_isPowerDominatingSet
      (IsDominatingSet.isPowerDominatingSet (isDominatingSet_dGraphSpine k))).trans_eq
      (ncard_dGraphSpine k)
  · have himg : Prod.fst '' S = (Set.univ : Set (Fin k)) := by
      refine Set.eq_univ_iff_forall.mpr fun i ↦ ?_
      have htwin : (dGraph k).neighborSet (i, 1) \ {(i, 2)} =
          (dGraph k).neighborSet (i, 2) \ {(i, 1)} := by
        rw [neighborSet_dGraph_of_snd_ne_zero (by decide),
          neighborSet_dGraph_of_snd_ne_zero (by decide)]
        ext ⟨i', j'⟩
        simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
        refine ⟨fun ⟨⟨rfl, h1⟩, h2⟩ ↦ ⟨⟨rfl, fun h ↦ h2 ⟨rfl, h⟩⟩, fun ⟨_, h⟩ ↦ h1 h⟩,
          fun ⟨⟨rfl, h2⟩, h1⟩ ↦ ⟨⟨rfl, fun h ↦ h1 ⟨rfl, h⟩⟩, fun ⟨_, h⟩ ↦ h2 h⟩⟩
      obtain ⟨y, hyNS, hy12⟩ :=
        IsPowerDominatingSet.setClosedNeighborSet_inter_pair_nonempty hS (by simp) htwin
      have hy_fst : y.1 = i ∧ y.2 ≠ 0 := by
        rcases hy12 with rfl | rfl <;> exact ⟨rfl, by simp⟩
      rcases ((dGraph k).mem_setClosedNeighborSet S y).mp hyNS with hyS | ⟨z, hzS, hzy⟩
      · exact ⟨y, hyS, hy_fst.1⟩
      · have hz_fst : z.1 = i := by
          rcases hzy with ⟨h1, _⟩ | ⟨_, hy0, _⟩
          · exact h1.trans hy_fst.1
          · exact absurd hy0 hy_fst.2
        exact ⟨z, hzS, hz_fst⟩
    have hcard : (Prod.fst '' S).ncard = k := by
      rw [himg, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact hcard.symm.le.trans (Set.ncard_image_le (Set.toFinite S))

/-- The spine `dGraphSpine k` is a minimum power dominating set of `dGraph k`. -/
theorem isMinimumPowerDominatingSet_dGraphSpine (k : ℕ) :
    IsMinimumPowerDominatingSet (dGraph k) (dGraphSpine k) :=
  ⟨IsDominatingSet.isPowerDominatingSet (isDominatingSet_dGraphSpine k),
    (ncard_dGraphSpine k).trans (powerDominationNumber_dGraph k).symm⟩

/-- For every `k : ℕ`, `dGraph k` has propagation radius `1`. -/
theorem propagationRadius_dGraph (k : ℕ) : propagationRadius (dGraph k) = 1 := by
  refine le_antisymm ?_ (one_le_propagationRadius (dGraph k))
  have hmin := isMinimumPowerDominatingSet_dGraphSpine k
  have hrad1 : propagationRadiusOf (dGraph k) (dGraphSpine k) = 1 :=
    (propagationRadiusOf_eq_one_iff_isDominatingSet hmin.1).mpr (isDominatingSet_dGraphSpine k)
  exact (propagationRadius_le_propagationRadiusOf hmin).trans_eq hrad1

/-- **Sharpness of the Propagation Radius Bound for $\delta = 2$ and $\gamma_p \ge 2$**:
for every `2 ≤ k`, `dGraph k` is connected of order `3 * k`, minimum degree `2`, power domination
number `k`, and propagation radius `1 = 3 * k - k - 2 * k + 1`, attaining the exact piecewise upper
bound of `Papers.arxiv_2510_02211.propagationRadius_le_of_two_le_powerDominationNumber`. -/
theorem propagationRadius_dGraph_eq_upperBound {k : ℕ} (hk : 2 ≤ k) :
    (dGraph k).Connected ∧
      Fintype.card (DGraphVertex k) = 3 * k ∧
      (dGraph k).minDegree = 2 ∧
      powerDominationNumber (dGraph k) = k ∧
      propagationRadius (dGraph k) = 1 ∧
      propagationRadius (dGraph k) = 3 * k - k - 2 * k + 1 ∧
      propagationRadius (dGraph k) =
        if powerDominationNumber (dGraph k) = 2 then
          if (dGraph k).minDegree = 2 then Fintype.card (DGraphVertex k) - 5
          else Fintype.card (DGraphVertex k) - (dGraph k).minDegree - 2
        else
          Fintype.card (DGraphVertex k) - powerDominationNumber (dGraph k) -
            max (2 * powerDominationNumber (dGraph k))
              (powerDominationNumber (dGraph k) + (dGraph k).minDegree) + 1 := by
  have hconn := connected_dGraph (by omega : 1 ≤ k)
  have hcard := card_dGraphVertex k
  have hmin := minDegree_dGraph (by omega : 1 ≤ k)
  have hγ := powerDominationNumber_dGraph k
  have hrad := propagationRadius_dGraph k
  refine ⟨hconn, hcard, hmin, hγ, hrad, by omega, ?_⟩
  rw [hcard, hmin, hγ, hrad]
  split_ifs <;> omega

end DGraph

/-! ### 2. Power Domination and Propagation Radius of Complete Joins -/

section JoinGammaGeTwo

private lemma neighborSet_join_inl {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (u : V) :
    (G.join H).neighborSet (Sum.inl u) = (Sum.inl '' G.neighborSet u) ∪ Set.range Sum.inr := by
  ext (v | w) <;> simp

private lemma neighborSet_join_inr {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (w : W) :
    (G.join H).neighborSet (Sum.inr w) = Set.range Sum.inl ∪ (Sum.inr '' H.neighborSet w) := by
  ext (v | w') <;> simp

private lemma setClosedNeighborSet_join_image_inl {V W : Type*} {G : SimpleGraph V}
    (H : SimpleGraph W) {S : Set V} (hS : S.Nonempty) :
    (G.join H).setClosedNeighborSet (Sum.inl '' S) =
      (Sum.inl '' G.setClosedNeighborSet S) ∪ Set.range Sum.inr := by
  obtain ⟨u₀, hu₀⟩ := hS
  ext (v | w)
  · simp [mem_setClosedNeighborSet]
  · simp only [mem_setClosedNeighborSet, Set.mem_image, reduceCtorEq, and_false, exists_false,
      false_or, Set.mem_union, Set.mem_range, exists_apply_eq_apply, or_true, iff_true]
    exact ⟨Sum.inl u₀, ⟨u₀, hu₀, rfl⟩, join_adj_inl_inr u₀ w⟩

/-- The complete join `G.join H` of two nonempty graphs is connected. -/
theorem connected_join {V W : Type*} [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) : (G.join H).Connected := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨w₀⟩ := ‹Nonempty W›
  have : Nonempty (V ⊕ W) := ⟨Sum.inr w₀⟩
  have hreach : ∀ x : V ⊕ W, (G.join H).Reachable (Sum.inr w₀) x := fun x ↦ by
    rcases x with u | w
    · exact Adj.reachable (join_adj_inr_inl w₀ u)
    · exact (Adj.reachable (join_adj_inr_inl w₀ v₀)).trans (Adj.reachable (join_adj_inl_inr v₀ w))
  exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩

/-- Degree of a left-summand vertex `Sum.inl u` in the complete join `G.join H`. -/
theorem degree_join_inl {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] (u : V) :
    (G.join H).degree (Sum.inl u) = G.degree u + Fintype.card W := by
  have hdisj : Disjoint (Sum.inl '' G.neighborSet u : Set (V ⊕ W)) (Set.range Sum.inr) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨_, _, rfl⟩ ⟨_, h⟩; simp at h
  rw [← ncard_neighborSet, neighborSet_join_inl,
    Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ Sum.inl_injective, ncard_neighborSet,
    Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card]

/-- Degree of a right-summand vertex `Sum.inr w` in the complete join `G.join H`. -/
theorem degree_join_inr {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] (w : W) :
    (G.join H).degree (Sum.inr w) = H.degree w + Fintype.card V := by
  have hdisj : Disjoint (Set.range Sum.inl : Set (V ⊕ W)) (Sum.inr '' H.neighborSet w) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨_, rfl⟩ ⟨_, _, h⟩; simp at h
  rw [← ncard_neighborSet, neighborSet_join_inr,
    Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card,
    Set.ncard_image_of_injective _ Sum.inr_injective, ncard_neighborSet, Nat.add_comm]

/-- Minimum degree of the complete join `G.join H` of two finite graphs. -/
theorem minDegree_join {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (G.join H).minDegree = min (G.minDegree + Fintype.card W) (H.minDegree + Fintype.card V) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rcases isEmpty_or_nonempty W with hW | hW
    · simp [minDegree_of_subsingleton]
    · have e : H ≃g G.join H :=
        ⟨(Equiv.emptySum V W).symm, fun {w₁ w₂} ↦ by simp⟩
      have hlt : H.minDegree < Fintype.card W := H.minDegree_lt_card
      rw [← e.minDegree_eq, @minDegree_of_subsingleton V G _ _ _,
        @Fintype.card_eq_zero V _ hV]
      omega
  · rcases isEmpty_or_nonempty W with hW | hW
    · have e : G ≃g G.join H :=
        ⟨(Equiv.sumEmpty V W).symm, fun {u₁ u₂} ↦ by simp⟩
      have hlt : G.minDegree < Fintype.card V := G.minDegree_lt_card
      rw [← e.minDegree_eq, @minDegree_of_subsingleton W H _ _ _,
        @Fintype.card_eq_zero W _ hW]
      omega
    · have : Nonempty (V ⊕ W) := ⟨Sum.inl hV.some⟩
      refine le_antisymm ?_ ((G.join H).le_minDegree_of_forall_le_degree _ fun x ↦ ?_)
      · obtain ⟨u₀, hu₀⟩ := G.exists_minimal_degree_vertex
        obtain ⟨w₀, hw₀⟩ := H.exists_minimal_degree_vertex
        have h1 : (G.join H).minDegree ≤ G.minDegree + Fintype.card W :=
          ((G.join H).minDegree_le_degree (Sum.inl u₀)).trans_eq
            ((degree_join_inl G H u₀).trans (by rw [hu₀]))
        have h2 : (G.join H).minDegree ≤ H.minDegree + Fintype.card V :=
          ((G.join H).minDegree_le_degree (Sum.inr w₀)).trans_eq
            ((degree_join_inr G H w₀).trans (by rw [hw₀]))
        exact le_min h1 h2
      · rcases x with u | w
        · rw [degree_join_inl]
          exact (min_le_left _ _).trans (Nat.add_le_add_right (G.minDegree_le_degree u) _)
        · rw [degree_join_inr]
          exact (min_le_right _ _).trans (Nat.add_le_add_right (H.minDegree_le_degree w) _)

/-- Any pair `{Sum.inl u, Sum.inr w}` consisting of one vertex from `G` and one vertex from `H`
dominates `G.join H`. -/
theorem isDominatingSet_join_pair {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (u : V) (w : W) : (G.join H).IsDominatingSet {Sum.inl u, Sum.inr w} := by
  rw [isDominatingSet_iff_setClosedNeighborSet_eq_univ]
  refine Set.eq_univ_iff_forall.mpr fun x ↦ (G.join H).mem_setClosedNeighborSet _ x |>.mpr ?_
  rcases x with u' | w'
  · exact Or.inr ⟨Sum.inr w, Set.mem_insert_of_mem _ (Set.mem_singleton _), join_adj_inr_inl w u'⟩
  · exact Or.inr ⟨Sum.inl u, Set.mem_insert _ _, join_adj_inl_inr u w'⟩

/-- **Join Power Domination Reduction (Left Summand)**: if `G` has no isolated vertices and
`Sum.inl '' S` is a power dominating set of `G.join H`, then `S` is a power dominating set of `G`.
-/
theorem isPowerDominatingSet_of_join_inl {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : ∀ v : V, ¬ G.IsIsolated v)
    {S : Set V} (hS : IsPowerDominatingSet (G.join H) (Sum.inl '' S)) :
    IsPowerDominatingSet G S := by
  rcases isEmpty_or_nonempty W with hW | hW
  · let e : G ≃g G.join H := ⟨(Equiv.sumEmpty V W).symm, fun {u₁ u₂} ↦ by simp⟩
    exact (Iso.isPowerDominatingSet_image_iff e S).mp hS
  · have hSne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr fun hemp ↦ by
      rw [hemp, Set.image_empty, isPowerDominatingSet_empty_iff] at hS
      exact not_isEmpty_of_nonempty (V ⊕ W) hS
    set B : Set V := G.setClosedNeighborSet S
    set BJ : Set (V ⊕ W) := (G.join H).setClosedNeighborSet (Sum.inl '' S)
    have hBJ_eq : BJ = (Sum.inl '' B) ∪ Set.range Sum.inr :=
      setClosedNeighborSet_join_image_inl H hSne
    have hBJ_zf : (G.join H).IsZeroForcingSet BJ := hS.isZeroForcingSet_setClosedNeighborSet
    obtain ⟨L, hL⟩ := IsZeroForcingSet.exists_isCompleteForcingSeq hBJ_zf
    by_cases hLnil : L = []
    · subst hLnil
      have hBuniv : B = Set.univ := by
        refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
        have hmem : Sum.inl v ∈ BJ ∪ {x | x ∈ ([] : List ((V ⊕ W) × (V ⊕ W))).map Prod.snd} :=
          hL.2.symm ▸ Set.mem_univ (Sum.inl v)
        simpa [hBJ_eq] using hmem
      rw [isPowerDominatingSet_iff_isZeroForcingSet_setClosedNeighborSet]
      change G.IsZeroForcingSet B
      rw [hBuniv]
      exact G.isZeroForcingSet_univ
    · have hpos : 0 < L.length := List.length_pos_iff.mpr hLnil
      have htgt_inl : ∀ (m : ℕ) (hm : m < L.length), ∃ v : V, L[m].2 = Sum.inl v := fun m hm ↦ by
        rcases h2 : L[m].2 with v | w
        · exact ⟨v, rfl⟩
        · exfalso
          have hmem_BJ : L[m].2 ∈ BJ := by rw [h2, hBJ_eq]; exact Or.inr ⟨w, rfl⟩
          exact (hL.1 ⟨m, hm⟩).2.1 (Or.inl hmem_BJ)
      obtain ⟨v₀, _⟩ := htgt_inl 0 hpos
      let unInl : V ⊕ W → V := fun x ↦ match x with | .inl v => v | .inr _ => v₀
      have htgt_eq : ∀ (m : ℕ) (hm : m < L.length), L[m].2 = Sum.inl (unInl L[m].2) := fun m hm ↦ by
        obtain ⟨v, hv⟩ := htgt_inl m hm; rw [hv]
      let k : ℕ := L.length - 1
      have hk_lt : k < L.length := by omega
      let vLast : V := unInl L[k].2
      have hvLast_eq : L[k].2 = Sum.inl vLast := htgt_eq k hk_lt
      have hsrc_eq : ∀ (m : ℕ) (hm : m < k), L[m].1 = Sum.inl (unInl L[m].1) := fun m hm ↦ by
        have hm_lt : m < L.length := by omega
        rcases h1 : L[m].1 with u | w
        · rfl
        · exfalso
          have hzf := hL.1 ⟨m, hm_lt⟩
          have hlast_not : L[k].2 ∉ forcingPrefix BJ L m := fun hmem ↦
            (hL.1 ⟨k, hk_lt⟩).2.1 (forcingPrefix_mono BJ L hm.le hmem)
          have hadj : (G.join H).Adj L[m].1 L[k].2 := by
            rw [h1, hvLast_eq]; exact join_adj_inr_inl w vLast
          have heq_snd : L[k].2 = L[m].2 := hzf.2.2.2 L[k].2 hadj hlast_not
          have hinj := List.nodup_iff_injective_getElem.mp hL.nodup_map_snd
          have hidx : k = m := Fin.val_eq_of_eq <|
            hinj (a₁ := ⟨k, by simp [hk_lt]⟩) (a₂ := ⟨m, by simp [hm_lt]⟩)
              (by simpa [List.getElem_map] using heq_snd)
          omega
      let L₀ : List (V × V) := (L.take k).map fun p ↦ (unInl p.1, unInl p.2)
      have hL₀_len : L₀.length = k := by simp [L₀, Nat.min_eq_left hk_lt.le]
      have hpref : ∀ m ≤ k, ∀ v : V,
          v ∈ forcingPrefix B L₀ m ↔ Sum.inl v ∈ forcingPrefix BJ L m := fun m hm v ↦ by
        simp only [mem_forcingPrefix, hBJ_eq, Set.mem_union, Set.mem_image, Sum.inl.injEq,
          exists_eq_right, Set.mem_range, reduceCtorEq, exists_false, or_false]
        refine or_congr_right ?_
        simp only [List.mem_map, List.mem_take_iff_getElem]
        constructor
        · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
          have hjm : j < m := (lt_min_iff.mp hj).1
          have hjk : j < k := by omega
          have hjL : j < L.length := by omega
          have hget0 : L₀[j] = (unInl L[j].1, unInl L[j].2) := by
            simp [L₀, List.getElem_map, List.getElem_take]
          exact ⟨L[j], ⟨j, lt_min hjm hjL, rfl⟩, by rw [hget0]; exact htgt_eq j hjL⟩
        · rintro ⟨_, ⟨j, hj, rfl⟩, hv_eq⟩
          have hjm : j < m := (lt_min_iff.mp hj).1
          have hjL : j < L.length := (lt_min_iff.mp hj).2
          have hj0 : j < L₀.length := by omega
          have hget0 : L₀[j] = (unInl L[j].1, unInl L[j].2) := by
            simp [L₀, List.getElem_map, List.getElem_take]
          refine ⟨L₀[j], ⟨j, lt_min hjm hj0, rfl⟩, ?_⟩
          rw [hget0]
          exact Sum.inl_injective ((htgt_eq j hjL).symm.trans hv_eq)
      have hL₀_seq : G.IsForcingSeq B L₀ := fun m ↦ by
        have hm_k : m.1 < k := hL₀_len ▸ m.2
        have hm_lt : m.1 < L.length := by omega
        have hget : L₀[m.1] = (unInl L[m.1].1, unInl L[m.1].2) := by
          simp [L₀, List.getElem_map, List.getElem_take]
        have hzf := hL.1 ⟨m.1, hm_lt⟩
        have h1 := hsrc_eq m.1 hm_k
        have h2 := htgt_eq m.1 hm_lt
        rw [Fin.getElem_fin, hget]
        refine ⟨(hpref m.1 hm_k.le _).mpr (h1 ▸ hzf.1),
          fun hv ↦ hzf.2.1 (h2 ▸ (hpref m.1 hm_k.le _).mp hv),
          join_adj_inl.mp (h1 ▸ h2 ▸ hzf.2.2.1), fun z hadj hz ↦ ?_⟩
        have heq := hzf.2.2.2 (Sum.inl z) (h1 ▸ join_adj_inl.mpr hadj)
          fun hz' ↦ hz ((hpref m.1 hm_k.le z).mpr hz')
        exact Sum.inl_injective (heq.trans h2)
      let C : Set V := B ∪ {v | v ∈ L₀.map Prod.snd}
      have hC_pref : C = forcingPrefix B L₀ k := by
        rw [forcingPrefix_of_length_le B L₀ hL₀_len.le]
      have hvLast_notC : vLast ∉ C := by
        rw [hC_pref, hpref k le_rfl]
        exact hvLast_eq ▸ (hL.1 ⟨k, hk_lt⟩).2.1
      have hC_other : ∀ v : V, v ≠ vLast → v ∈ C := fun v hvne ↦ by
        rw [hC_pref, hpref k le_rfl]
        rcases (hL.2.symm ▸ Set.mem_univ (Sum.inl v)) with hvBJ | hvsnd
        · exact Or.inl hvBJ
        · obtain ⟨p, hp, hp_eq⟩ := List.mem_map.mp hvsnd
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
          have hj_ne_k : j ≠ k := fun hjk ↦ by
            subst hjk
            exact hvne (Sum.inl_injective (hp_eq.symm.trans hvLast_eq))
          have hj_lt_k : j < k := by omega
          exact Or.inr (List.mem_map.mpr
            ⟨L[j], List.mem_take_iff_getElem.mpr ⟨j, lt_min hj_lt_k hj, rfl⟩, hp_eq⟩)
      obtain ⟨w₀, hw₀⟩ := G.neighborSet_nonempty.mpr (hG vLast)
      have hw₀_ne : w₀ ≠ vLast := (G.ne_of_adj hw₀).symm
      have hzf_last : G.ZeroForces C w₀ vLast :=
        ⟨hC_other w₀ hw₀_ne, hvLast_notC, hw₀.symm, fun z _ hzC ↦ by
          by_contra hzv; exact hzC (hC_other z hzv)⟩
      have hC_sub : C ⊆ G.zeroForcingClosure B := hL₀_seq.subset_zeroForcingClosure
      have hvLast_cl : vLast ∈ G.zeroForcingClosure B := by
        rw [← G.zeroForcingStep_zeroForcingClosure B]
        exact zeroForcingStep_mono hC_sub (Or.inr ⟨w₀, hzf_last⟩)
      rw [isPowerDominatingSet_iff_isZeroForcingSet_setClosedNeighborSet, isZeroForcingSet_iff]
      exact Set.eq_univ_iff_forall.mpr fun v ↦
        (Classical.em (v = vLast)).elim (fun hv ↦ hv ▸ hvLast_cl) (fun hv ↦ hC_sub (hC_other v hv))

/-- **Join Power Domination Reduction (Right Summand)**: if `H` has no isolated vertices and
`Sum.inr '' T` is a power dominating set of `G.join H`, then `T` is a power dominating set of `H`.
-/
theorem isPowerDominatingSet_of_join_inr {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hH : ∀ w : W, ¬ H.IsIsolated w)
    {T : Set W} (hT : IsPowerDominatingSet (G.join H) (Sum.inr '' T)) :
    IsPowerDominatingSet H T := by
  have himg : (Iso.joinComm : G.join H ≃g H.join G) '' (Sum.inr '' T) = Sum.inl '' T := by
    ext (w | u) <;> simp [Set.mem_image]
  exact isPowerDominatingSet_of_join_inl hH
    (himg ▸ (Iso.isPowerDominatingSet_image_iff (Iso.joinComm : G.join H ≃g H.join G) _).mpr hT)

private lemma powerDominationNumber_and_propagationRadius_join_of_not_singleton {V W : Type*}
    [Finite V] [Finite W] [Nonempty V] [Nonempty W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hL : ∀ u : V, ¬ IsPowerDominatingSet (G.join H) {Sum.inl u})
    (hR : ∀ w : W, ¬ IsPowerDominatingSet (G.join H) {Sum.inr w}) :
    powerDominationNumber (G.join H) = 2 ∧ propagationRadius (G.join H) = 1 := by
  obtain ⟨u₀⟩ := ‹Nonempty V›
  obtain ⟨w₀⟩ := ‹Nonempty W›
  let S₀ : Set (V ⊕ W) := {Sum.inl u₀, Sum.inr w₀}
  have hS₀_dom : (G.join H).IsDominatingSet S₀ := isDominatingSet_join_pair G H u₀ w₀
  have hS₀_card : S₀.ncard = 2 := Set.ncard_pair Sum.inl_ne_inr
  have hγ : powerDominationNumber (G.join H) = 2 := by
    refine le_antisymm
      ((powerDominationNumber_le_of_isPowerDominatingSet
        (IsDominatingSet.isPowerDominatingSet hS₀_dom)).trans_eq hS₀_card)
      (le_powerDominationNumber_iff.mpr fun S hS ↦ ?_)
    by_contra hlt
    have hle1 : S.ncard ≤ 1 := by omega
    rcases eq_or_ne S.ncard 0 with h0 | h1
    · have hemp : S = ∅ := (Set.ncard_eq_zero (Set.toFinite S)).mp h0
      have : Nonempty (V ⊕ W) := ⟨Sum.inl u₀⟩
      exact not_isEmpty_of_nonempty (V ⊕ W)
        ((isPowerDominatingSet_empty_iff (G.join H)).mp (hemp ▸ hS))
    · obtain ⟨x, rfl⟩ := Set.ncard_eq_one.mp (by omega : S.ncard = 1)
      rcases x with u | w
      · exact hL u hS
      · exact hR w hS
  have hS₀_min : IsMinimumPowerDominatingSet (G.join H) S₀ :=
    ⟨IsDominatingSet.isPowerDominatingSet hS₀_dom, hS₀_card.trans hγ.symm⟩
  have hrad : propagationRadius (G.join H) = 1 := by
    refine le_antisymm ?_ (one_le_propagationRadius (G.join H))
    exact (propagationRadius_le_propagationRadiusOf hS₀_min).trans_eq
      ((propagationRadiusOf_eq_one_iff_isDominatingSet hS₀_min.1).mpr hS₀_dom)
  exact ⟨hγ, hrad⟩

private lemma join_eq_two_and_one {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : ∀ v : V, ¬ G.IsIsolated v) (hH : ∀ w : W, ¬ H.IsIsolated w)
    (hγG : 2 ≤ powerDominationNumber G) (hγH : 2 ≤ powerDominationNumber H) :
    powerDominationNumber (G.join H) = 2 ∧ propagationRadius (G.join H) = 1 := by
  have : Nonempty V := by
    rw [← not_isEmpty_iff]; intro he
    have := (powerDominationNumber_eq_zero_iff G).mpr he; omega
  have : Nonempty W := by
    rw [← not_isEmpty_iff]; intro he
    have := (powerDominationNumber_eq_zero_iff H).mpr he; omega
  refine powerDominationNumber_and_propagationRadius_join_of_not_singleton (fun u hu ↦ ?_)
    fun w hw ↦ ?_
  · have hpds : IsPowerDominatingSet G {u} :=
      isPowerDominatingSet_of_join_inl hG (by simpa using hu)
    have hle := powerDominationNumber_le_of_isPowerDominatingSet hpds
    rw [Set.ncard_singleton] at hle; omega
  · have hpds : IsPowerDominatingSet H {w} :=
      isPowerDominatingSet_of_join_inr hH (by simpa using hw)
    have hle := powerDominationNumber_le_of_isPowerDominatingSet hpds
    rw [Set.ncard_singleton] at hle; omega

/-- If `G` and `H` are finite graphs with no isolated vertices satisfying
`2 ≤ powerDominationNumber G` and `2 ≤ powerDominationNumber H`, then
`powerDominationNumber (G.join H) = 2`. -/
theorem powerDominationNumber_join_eq_two {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : ∀ v : V, ¬ G.IsIsolated v) (hH : ∀ w : W, ¬ H.IsIsolated w)
    (hγG : 2 ≤ powerDominationNumber G) (hγH : 2 ≤ powerDominationNumber H) :
    powerDominationNumber (G.join H) = 2 :=
  (join_eq_two_and_one hG hH hγG hγH).1

/-- If `G` and `H` are finite graphs with no isolated vertices satisfying
`2 ≤ powerDominationNumber G` and `2 ≤ powerDominationNumber H`, then
`propagationRadius (G.join H) = 1`. -/
theorem propagationRadius_join_eq_one {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : ∀ v : V, ¬ G.IsIsolated v) (hH : ∀ w : W, ¬ H.IsIsolated w)
    (hγG : 2 ≤ powerDominationNumber G) (hγH : 2 ≤ powerDominationNumber H) :
    propagationRadius (G.join H) = 1 :=
  (join_eq_two_and_one hG hH hγG hγH).2

/-- **Join Invariants for Power Domination Number at Least Two**:
for finite graphs `G` and `H` with no isolated vertices satisfying `2 ≤ powerDominationNumber G`
and `2 ≤ powerDominationNumber H`, the complete join `G.join H` has power domination number `2`,
propagation radius `1`, order `Fintype.card V + Fintype.card W`, and minimum degree
`min (G.minDegree + Fintype.card W) (H.minDegree + Fintype.card V)`. -/
theorem powerDominationNumber_and_propagationRadius_join {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : ∀ v : V, ¬ G.IsIsolated v) (hH : ∀ w : W, ¬ H.IsIsolated w)
    (hγG : 2 ≤ powerDominationNumber G) (hγH : 2 ≤ powerDominationNumber H) :
    powerDominationNumber (G.join H) = 2 ∧
      propagationRadius (G.join H) = 1 ∧
      Fintype.card (V ⊕ W) = Fintype.card V + Fintype.card W ∧
      (G.join H).minDegree = min (G.minDegree + Fintype.card W) (H.minDegree + Fintype.card V) :=
  ⟨powerDominationNumber_join_eq_two hG hH hγG hγH,
    propagationRadius_join_eq_one hG hH hγG hγH,
    Fintype.card_sum,
    minDegree_join G H⟩

end JoinGammaGeTwo

/-! ### 3. Sharpness Family $F(\delta)$ for $\gamma_p = 2$ and $\delta \ge 3$ -/

section FGraph

/-- The graph `twoK2Graph` ($2K_2$) is `1`-regular. -/
theorem isRegularOfDegree_twoK2Graph : twoK2Graph.IsRegularOfDegree 1 := fun v ↦ by
  rcases v with i | i <;> fin_cases i <;> decide

/-- The graph `twoK2Graph` ($2K_2$) has minimum degree `1`. -/
theorem minDegree_twoK2Graph : twoK2Graph.minDegree = 1 :=
  isRegularOfDegree_twoK2Graph.minDegree_eq

/-- No vertex of `twoK2Graph` ($2K_2$) is isolated. -/
theorem not_isIsolated_twoK2Graph (v : Fin 2 ⊕ Fin 2) : ¬ twoK2Graph.IsIsolated v := by
  rw [← twoK2Graph.degree_pos, isRegularOfDegree_twoK2Graph v]; exact Nat.zero_lt_one

/-- The graph `twoK2Graph` ($2K_2$) has power domination number `2`. -/
theorem powerDominationNumber_twoK2Graph : powerDominationNumber twoK2Graph = 2 := by
  let S₀ : Set (Fin 2 ⊕ Fin 2) := {Sum.inl 0, Sum.inr 0}
  have hdom : twoK2Graph.IsDominatingSet S₀ := by
    rw [isDominatingSet_iff_setClosedNeighborSet_eq_univ]
    refine Set.eq_univ_iff_forall.mpr fun x ↦ twoK2Graph.mem_setClosedNeighborSet _ x |>.mpr ?_
    rcases x with i | i <;> fin_cases i
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr ⟨Sum.inl 0, Or.inl rfl, twoK2Graph_adj_inl.mpr (by decide)⟩
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr ⟨Sum.inr 0, Or.inr rfl, twoK2Graph_adj_inr.mpr (by decide)⟩
  refine le_antisymm
    ((powerDominationNumber_le_of_isPowerDominatingSet
      (IsDominatingSet.isPowerDominatingSet hdom)).trans_eq (Set.ncard_pair Sum.inl_ne_inr))
    (le_powerDominationNumber_iff.mpr fun S hS ↦ ?_)
  have hN_inl : twoK2Graph.neighborSet (Sum.inl 0) \ {Sum.inl 1} =
      twoK2Graph.neighborSet (Sum.inl 1) \ {Sum.inl 0} := by
    ext (i | i) <;> fin_cases i <;> simp [mem_neighborSet]
  have hN_inr : twoK2Graph.neighborSet (Sum.inr 0) \ {Sum.inr 1} =
      twoK2Graph.neighborSet (Sum.inr 1) \ {Sum.inr 0} := by
    ext (i | i) <;> fin_cases i <;> simp [mem_neighborSet]
  obtain ⟨x, hxNS, hx01⟩ :=
    IsPowerDominatingSet.setClosedNeighborSet_inter_pair_nonempty hS (by decide) hN_inl
  obtain ⟨y, hyNS, hy01⟩ :=
    IsPowerDominatingSet.setClosedNeighborSet_inter_pair_nonempty hS (by decide) hN_inr
  have hx_inl : ∃ a : Fin 2, Sum.inl a ∈ S := by
    rcases (twoK2Graph.mem_setClosedNeighborSet S x).mp hxNS with hxS | ⟨z, hzS, hzx⟩
    · rcases x with a | b
      · exact ⟨a, hxS⟩
      · simp at hx01
    · rcases z with a | b
      · exact ⟨a, hzS⟩
      · rcases x with a' | b'
        · exact absurd hzx (not_twoK2Graph_adj_inr_inl b a')
        · simp at hx01
  have hy_inr : ∃ b : Fin 2, Sum.inr b ∈ S := by
    rcases (twoK2Graph.mem_setClosedNeighborSet S y).mp hyNS with hyS | ⟨z, hzS, hzy⟩
    · rcases y with a | b
      · simp at hy01
      · exact ⟨b, hyS⟩
    · rcases z with a | b
      · rcases y with a' | b'
        · simp at hy01
        · exact absurd hzy (not_twoK2Graph_adj_inl_inr a b')
      · exact ⟨b, hzS⟩
  obtain ⟨a, ha⟩ := hx_inl
  obtain ⟨b, hb⟩ := hy_inr
  exact (Set.ncard_pair (Sum.inl_ne_inr (a := a) (b := b))).symm.le.trans
    (Set.ncard_le_ncard (Set.pair_subset ha hb) (Set.toFinite S))

/-- Vertex carrier of the sharpness graph `Papers.arxiv_2510_02211.fGraph δ` (`δ ≠ 2`), of
cardinality `δ + 3`. -/
@[expose] def FGraphVertex : ℕ → Type
  | 0 => Fin 3
  | 1 => Fin 2 ⊕ Fin 2
  | 2 => Fin 5
  | 3 => Fin 3 ⊕ Fin 3
  | 4 => (Fin 2 ⊕ Fin 2) ⊕ FGraphVertex 0
  | 5 => (Fin 2 ⊕ Fin 2) ⊕ FGraphVertex 1
  | 6 => Fin 3 ⊕ FGraphVertex 3
  | m + 7 => (Fin 2 ⊕ Fin 2) ⊕ FGraphVertex (m + 3)

lemma fGraphVertex_def (δ : ℕ) :
    FGraphVertex δ = match δ with
      | 0 => Fin 3
      | 1 => Fin 2 ⊕ Fin 2
      | 2 => Fin 5
      | 3 => Fin 3 ⊕ Fin 3
      | 4 => (Fin 2 ⊕ Fin 2) ⊕ FGraphVertex 0
      | 5 => (Fin 2 ⊕ Fin 2) ⊕ FGraphVertex 1
      | 6 => Fin 3 ⊕ FGraphVertex 3
      | m + 7 => (Fin 2 ⊕ Fin 2) ⊕ FGraphVertex (m + 3) := by
  rcases δ with _ | _ | _ | _ | _ | _ | _ | m <;> rfl

/-- Finite type instance for `Papers.arxiv_2510_02211.FGraphVertex`. -/
instance instFintypeFGraphVertex : (δ : ℕ) → Fintype (FGraphVertex δ)
  | 0 => inferInstanceAs (Fintype (Fin 3))
  | 1 => inferInstanceAs (Fintype (Fin 2 ⊕ Fin 2))
  | 2 => inferInstanceAs (Fintype (Fin 5))
  | 3 => inferInstanceAs (Fintype (Fin 3 ⊕ Fin 3))
  | 4 => let _ := instFintypeFGraphVertex 0
      inferInstanceAs (Fintype ((Fin 2 ⊕ Fin 2) ⊕ FGraphVertex 0))
  | 5 => let _ := instFintypeFGraphVertex 1
      inferInstanceAs (Fintype ((Fin 2 ⊕ Fin 2) ⊕ FGraphVertex 1))
  | 6 => let _ := instFintypeFGraphVertex 3; inferInstanceAs (Fintype (Fin 3 ⊕ FGraphVertex 3))
  | m + 7 => let _ := instFintypeFGraphVertex (m + 3)
      inferInstanceAs (Fintype ((Fin 2 ⊕ Fin 2) ⊕ FGraphVertex (m + 3)))

/-- Decidable equality on `Papers.arxiv_2510_02211.FGraphVertex`. -/
instance instDecidableEqFGraphVertex : (δ : ℕ) → DecidableEq (FGraphVertex δ)
  | 0 => inferInstanceAs (DecidableEq (Fin 3))
  | 1 => inferInstanceAs (DecidableEq (Fin 2 ⊕ Fin 2))
  | 2 => inferInstanceAs (DecidableEq (Fin 5))
  | 3 => inferInstanceAs (DecidableEq (Fin 3 ⊕ Fin 3))
  | 4 => let _ := instDecidableEqFGraphVertex 0
      inferInstanceAs (DecidableEq ((Fin 2 ⊕ Fin 2) ⊕ FGraphVertex 0))
  | 5 => let _ := instDecidableEqFGraphVertex 1
      inferInstanceAs (DecidableEq ((Fin 2 ⊕ Fin 2) ⊕ FGraphVertex 1))
  | 6 => let _ := instDecidableEqFGraphVertex 3
      inferInstanceAs (DecidableEq (Fin 3 ⊕ FGraphVertex 3))
  | m + 7 => let _ := instDecidableEqFGraphVertex (m + 3)
      inferInstanceAs (DecidableEq ((Fin 2 ⊕ Fin 2) ⊕ FGraphVertex (m + 3)))

/-- The sharpness graph family $F(\delta)$ (`δ ≠ 2`):
$F(0) = \overline{K_3}$, $F(1) = 2K_2$, $F(3) = K_{3,3}$, $F(6) = \overline{K_3} + K_{3,3}$, and
$F(\delta + 4) = 2K_2 + F(\delta)$ for all $\delta \ne 2$. -/
@[expose] def fGraph : (δ : ℕ) → SimpleGraph (FGraphVertex δ)
  | 0 => ⊥
  | 1 => twoK2Graph
  | 2 => ⊥
  | 3 => completeBipartiteGraph (Fin 3) (Fin 3)
  | 4 => twoK2Graph.join (fGraph 0)
  | 5 => twoK2Graph.join (fGraph 1)
  | 6 => (⊥ : SimpleGraph (Fin 3)).join (fGraph 3)
  | m + 7 => twoK2Graph.join (fGraph (m + 3))

@[simp, grind =] lemma fGraph_zero : fGraph 0 = (⊥ : SimpleGraph (Fin 3)) := by rfl
@[simp, grind =] lemma fGraph_one : fGraph 1 = twoK2Graph := by rfl
@[simp, grind =] lemma fGraph_three :
    fGraph 3 = completeBipartiteGraph (Fin 3) (Fin 3) := by rfl
@[simp, grind =] lemma fGraph_four : fGraph 4 = twoK2Graph.join (fGraph 0) := by rfl
@[simp, grind =] lemma fGraph_five : fGraph 5 = twoK2Graph.join (fGraph 1) := by rfl
@[simp, grind =] lemma fGraph_six :
    fGraph 6 = (⊥ : SimpleGraph (Fin 3)).join (fGraph 3) := by rfl
@[simp, grind =] lemma fGraph_add_seven (m : ℕ) :
    fGraph (m + 7) = twoK2Graph.join (fGraph (m + 3)) := by rfl

/-- Decidable adjacency relation on `Papers.arxiv_2510_02211.fGraph`. -/
instance instDecidableRelFGraphAdj : (δ : ℕ) → DecidableRel (fGraph δ).Adj
  | 0 => inferInstanceAs (DecidableRel (⊥ : SimpleGraph (Fin 3)).Adj)
  | 1 => inferInstanceAs (DecidableRel twoK2Graph.Adj)
  | 2 => inferInstanceAs (DecidableRel (⊥ : SimpleGraph (Fin 5)).Adj)
  | 3 => fun x y ↦
      decidable_of_iff _ (Iff.of_eq (completeBipartiteGraph_adj (Fin 3) (Fin 3) x y)).symm
  | 4 => let _ := instDecidableRelFGraphAdj 0
      inferInstanceAs (DecidableRel (twoK2Graph.join (fGraph 0)).Adj)
  | 5 => let _ := instDecidableRelFGraphAdj 1
      inferInstanceAs (DecidableRel (twoK2Graph.join (fGraph 1)).Adj)
  | 6 => let _ := instDecidableRelFGraphAdj 3
      inferInstanceAs (DecidableRel ((⊥ : SimpleGraph (Fin 3)).join (fGraph 3)).Adj)
  | m + 7 => let _ := instDecidableRelFGraphAdj (m + 3)
      inferInstanceAs (DecidableRel (twoK2Graph.join (fGraph (m + 3))).Adj)

/-- For every `δ ≠ 2`, `fGraph (δ + 4)` is canonically isomorphic to `twoK2Graph.join (fGraph δ)`.
-/
def fGraphAddFourIso {δ : ℕ} (hδ : δ ≠ 2) : fGraph (δ + 4) ≃g twoK2Graph.join (fGraph δ) := by
  rcases δ with _ | _ | _ | _ <;> first | exact Iso.refl | exact absurd rfl hδ

private lemma completeBipartiteGraph_eq_bot_join_bot (V W : Type*) :
    completeBipartiteGraph V W = (⊥ : SimpleGraph V).join (⊥ : SimpleGraph W) := by
  ext (u | w) (u' | w') <;> simp

private lemma not_isPowerDominatingSet_bot_three_join_singleton_inl {W : Type*} [Finite W]
    (H : SimpleGraph W) (i : Fin 3) :
    ¬ IsPowerDominatingSet ((⊥ : SimpleGraph (Fin 3)).join H) {Sum.inl i} := by
  intro hS
  let j : Fin 3 := i + 1; let k : Fin 3 := i + 2
  have hjk : (Sum.inl j : Fin 3 ⊕ W) ≠ Sum.inl k :=
    fun h ↦ (by fin_cases i <;> decide : j ≠ k) (Sum.inl_injective h)
  have hji : j ≠ i := by fin_cases i <;> decide
  have hki : k ≠ i := by fin_cases i <;> decide
  have htwin : ((⊥ : SimpleGraph (Fin 3)).join H).neighborSet (Sum.inl j) \ {Sum.inl k} =
      ((⊥ : SimpleGraph (Fin 3)).join H).neighborSet (Sum.inl k) \ {Sum.inl j} := by
    rw [neighborSet_join_inl, neighborSet_join_inl]; ext (a | b) <;> simp
  obtain ⟨z, hzNS, hzjk⟩ :=
    IsPowerDominatingSet.setClosedNeighborSet_inter_pair_nonempty hS hjk htwin
  rw [setClosedNeighborSet_singleton, mem_closedNeighborSet] at hzNS
  rcases hzjk with rfl | rfl
  · exact hzNS.elim (fun h ↦ hji (Sum.inl_injective h)) fun hadj ↦ join_adj_inl.mp hadj
  · exact hzNS.elim (fun h ↦ hki (Sum.inl_injective h)) fun hadj ↦ join_adj_inl.mp hadj

/-- For every `δ : ℕ`, `FGraphVertex δ` has cardinality `δ + 3`. -/
theorem card_fGraphVertex (δ : ℕ) : Fintype.card (FGraphVertex δ) = δ + 3 := by
  induction δ using Nat.strongRecOn with
  | ind δ ih =>
    have hc2 : Fintype.card (Fin 2 ⊕ Fin 2) = 4 := by simp
    rcases δ with _ | _ | _ | _ | _ | _ | _ | m
    · exact (Fintype.card_congr (Equiv.refl (Fin 3))).trans (Fintype.card_fin 3)
    · exact (Fintype.card_congr (Equiv.refl (Fin 2 ⊕ Fin 2))).trans hc2
    · exact (Fintype.card_congr (Equiv.refl (Fin 5))).trans (Fintype.card_fin 5)
    · exact (Fintype.card_congr (Equiv.refl (Fin 3 ⊕ Fin 3))).trans (by simp)
    · exact (Fintype.card_congr (Equiv.refl ((Fin 2 ⊕ Fin 2) ⊕ FGraphVertex 0))).trans
        (by rw [Fintype.card_sum, hc2, ih 0 (by omega)])
    · exact (Fintype.card_congr (Equiv.refl ((Fin 2 ⊕ Fin 2) ⊕ FGraphVertex 1))).trans
        (by rw [Fintype.card_sum, hc2, ih 1 (by omega)])
    · exact (Fintype.card_congr (Equiv.refl (Fin 3 ⊕ FGraphVertex 3))).trans
        (by rw [Fintype.card_sum, Fintype.card_fin, ih 3 (by omega)])
    · exact (Fintype.card_congr (Equiv.refl ((Fin 2 ⊕ Fin 2) ⊕ FGraphVertex (m + 3)))).trans
        (by rw [Fintype.card_sum, hc2, ih (m + 3) (by omega)]; omega)

private lemma fGraph_three_invariants :
    (fGraph 3).Connected ∧ (fGraph 3).minDegree = 3 ∧
      powerDominationNumber (fGraph 3) = 2 ∧ propagationRadius (fGraph 3) = 1 := by
  let B3 := (⊥ : SimpleGraph (Fin 3))
  have heq : fGraph 3 = B3.join B3 := completeBipartiteGraph_eq_bot_join_bot (Fin 3) (Fin 3)
  have hmin : (fGraph 3).minDegree = 3 := by
    have hiso : fGraph 3 ≃g B3.join B3 := heq ▸ Iso.refl
    rw [hiso.minDegree_eq, minDegree_join, minDegree_bot_eq_zero, Fintype.card_fin]; decide
  have hγrad : powerDominationNumber (fGraph 3) = 2 ∧ propagationRadius (fGraph 3) = 1 := by
    rw [heq]
    refine powerDominationNumber_and_propagationRadius_join_of_not_singleton
      (not_isPowerDominatingSet_bot_three_join_singleton_inl B3) fun i hi ↦ ?_
    have hpds := (Iso.isPowerDominatingSet_image_iff
      (Iso.joinComm : B3.join B3 ≃g B3.join B3) {Sum.inr i}).mpr hi
    rw [Set.image_singleton] at hpds
    exact not_isPowerDominatingSet_bot_three_join_singleton_inl B3 i hpds
  exact ⟨heq ▸ connected_join B3 B3, hmin, hγrad.1, hγrad.2⟩

private lemma fGraph_four_invariants :
    (fGraph 4).Connected ∧ (fGraph 4).minDegree = 4 ∧
      powerDominationNumber (fGraph 4) = 2 ∧ propagationRadius (fGraph 4) = 1 := by
  let B3 := (⊥ : SimpleGraph (Fin 3))
  let e0 : fGraph 0 ≃g B3 := Iso.refl
  let e4 : fGraph 4 ≃g twoK2Graph.join (fGraph 0) := Iso.refl
  have : Nonempty (FGraphVertex 0) := ⟨(0 : Fin 3)⟩
  have hmin : (fGraph 4).minDegree = 4 := by
    have hc2 : Fintype.card (Fin 2 ⊕ Fin 2) = 4 := by simp
    rw [e4.minDegree_eq, minDegree_join, minDegree_twoK2Graph, e0.minDegree_eq,
      minDegree_bot_eq_zero, card_fGraphVertex 0, hc2]; decide
  have hγrad : powerDominationNumber (fGraph 4) = 2 ∧ propagationRadius (fGraph 4) = 1 := by
    change powerDominationNumber (twoK2Graph.join (fGraph 0)) = 2 ∧
      propagationRadius (twoK2Graph.join (fGraph 0)) = 1
    refine powerDominationNumber_and_propagationRadius_join_of_not_singleton (fun u hu ↦ ?_)
      fun i hi ↦ ?_
    · have hpds : IsPowerDominatingSet twoK2Graph {u} :=
        isPowerDominatingSet_of_join_inl not_isIsolated_twoK2Graph (by simpa using hu)
      have hle := powerDominationNumber_le_of_isPowerDominatingSet hpds
      rw [powerDominationNumber_twoK2Graph, Set.ncard_singleton] at hle; omega
    · let ec : twoK2Graph.join (fGraph 0) ≃g B3.join twoK2Graph :=
        (Iso.joinCongr Iso.refl e0).trans Iso.joinComm
      have hpds := (Iso.isPowerDominatingSet_image_iff ec {Sum.inr i}).mpr hi
      rw [Set.image_singleton] at hpds
      exact not_isPowerDominatingSet_bot_three_join_singleton_inl twoK2Graph (e0 i) hpds
  exact ⟨connected_join twoK2Graph (fGraph 0), hmin, hγrad.1, hγrad.2⟩

private lemma fGraph_five_invariants :
    (fGraph 5).Connected ∧ (fGraph 5).minDegree = 5 ∧
      powerDominationNumber (fGraph 5) = 2 ∧ propagationRadius (fGraph 5) = 1 := by
  let e1 : fGraph 1 ≃g twoK2Graph := Iso.refl
  let e5 : fGraph 5 ≃g twoK2Graph.join (fGraph 1) := Iso.refl
  have : Nonempty (FGraphVertex 1) := ⟨(Sum.inl 0 : Fin 2 ⊕ Fin 2)⟩
  have hno_iso1 : ∀ v : FGraphVertex 1, ¬ (fGraph 1).IsIsolated v := not_isIsolated_twoK2Graph
  have hγ1 : 2 ≤ powerDominationNumber (fGraph 1) := powerDominationNumber_twoK2Graph.symm.le
  obtain ⟨hγ, hrad, _, hmin⟩ := powerDominationNumber_and_propagationRadius_join
    not_isIsolated_twoK2Graph hno_iso1 powerDominationNumber_twoK2Graph.symm.le hγ1
  have hc2 : Fintype.card (Fin 2 ⊕ Fin 2) = 4 := by simp
  have hmin5 : (fGraph 5).minDegree = 5 := by
    rw [e5.minDegree_eq, hmin, minDegree_twoK2Graph, e1.minDegree_eq, minDegree_twoK2Graph,
      card_fGraphVertex 1, hc2]; decide
  exact ⟨connected_join twoK2Graph (fGraph 1), hmin5, hγ, hrad⟩

private lemma fGraph_six_invariants :
    (fGraph 6).Connected ∧ (fGraph 6).minDegree = 6 ∧
      powerDominationNumber (fGraph 6) = 2 ∧ propagationRadius (fGraph 6) = 1 := by
  let B3 := (⊥ : SimpleGraph (Fin 3))
  let e6 : fGraph 6 ≃g B3.join (fGraph 3) := Iso.refl
  obtain ⟨hconn3, hmin3, hγ3, _⟩ := fGraph_three_invariants
  have : Nonempty (FGraphVertex 3) := hconn3.nonempty
  have hno_iso3 : ∀ v : FGraphVertex 3, ¬ (fGraph 3).IsIsolated v := fun v ↦ by
    rw [← (fGraph 3).degree_pos]; have hle := (fGraph 3).minDegree_le_degree v; omega
  have hmin : (fGraph 6).minDegree = 6 := by
    rw [e6.minDegree_eq, minDegree_join, minDegree_bot_eq_zero, hmin3, card_fGraphVertex 3,
      Fintype.card_fin]; decide
  have hγrad : powerDominationNumber (fGraph 6) = 2 ∧ propagationRadius (fGraph 6) = 1 := by
    change powerDominationNumber (B3.join (fGraph 3)) = 2 ∧
      propagationRadius (B3.join (fGraph 3)) = 1
    refine powerDominationNumber_and_propagationRadius_join_of_not_singleton
      (not_isPowerDominatingSet_bot_three_join_singleton_inl (fGraph 3)) fun w hw ↦ ?_
    have hpds : IsPowerDominatingSet (fGraph 3) {w} :=
      isPowerDominatingSet_of_join_inr hno_iso3 (by simpa using hw)
    have hle := powerDominationNumber_le_of_isPowerDominatingSet hpds
    rw [hγ3, Set.ncard_singleton] at hle; omega
  exact ⟨connected_join B3 (fGraph 3), hmin, hγrad.1, hγrad.2⟩

private lemma fGraph_invariants {δ : ℕ} (hδ : 3 ≤ δ) :
    (fGraph δ).Connected ∧ (fGraph δ).minDegree = δ ∧
      powerDominationNumber (fGraph δ) = 2 ∧ propagationRadius (fGraph δ) = 1 := by
  induction δ using Nat.strongRecOn with
  | ind δ ih =>
    rcases δ with _ | _ | _ | _ | _ | _ | _ | m
    · omega
    · omega
    · omega
    · exact fGraph_three_invariants
    · exact fGraph_four_invariants
    · exact fGraph_five_invariants
    · exact fGraph_six_invariants
    · let em : fGraph (m + 7) ≃g twoK2Graph.join (fGraph (m + 3)) := Iso.refl
      obtain ⟨hconn_m, hmin_m, hγ_m, _⟩ := ih (m + 3) (by omega) (by omega)
      have : Nonempty (FGraphVertex (m + 3)) := hconn_m.nonempty
      have hno_iso_m : ∀ w : FGraphVertex (m + 3), ¬ (fGraph (m + 3)).IsIsolated w := fun w ↦ by
        rw [← (fGraph (m + 3)).degree_pos]
        have hle := (fGraph (m + 3)).minDegree_le_degree w; omega
      obtain ⟨hγ, hrad, _, hmin⟩ := powerDominationNumber_and_propagationRadius_join
        not_isIsolated_twoK2Graph hno_iso_m powerDominationNumber_twoK2Graph.symm.le hγ_m.symm.le
      have hc2 : Fintype.card (Fin 2 ⊕ Fin 2) = 4 := by simp
      have hmin_eq : (fGraph (m + 7)).minDegree = m + 7 := by
        rw [em.minDegree_eq, hmin, minDegree_twoK2Graph, card_fGraphVertex (m + 3), hmin_m, hc2]
        omega
      exact ⟨connected_join twoK2Graph (fGraph (m + 3)), hmin_eq, hγ, hrad⟩

/-- For every `3 ≤ δ`, `fGraph δ` is connected. -/
theorem connected_fGraph {δ : ℕ} (hδ : 3 ≤ δ) : (fGraph δ).Connected :=
  (fGraph_invariants hδ).1

/-- For every `3 ≤ δ`, `fGraph δ` has minimum degree `δ`. -/
theorem minDegree_fGraph {δ : ℕ} (hδ : 3 ≤ δ) : (fGraph δ).minDegree = δ :=
  (fGraph_invariants hδ).2.1

/-- For every `3 ≤ δ`, no vertex of `fGraph δ` is isolated. -/
theorem not_isIsolated_fGraph {δ : ℕ} (hδ : 3 ≤ δ) (v : FGraphVertex δ) :
    ¬ (fGraph δ).IsIsolated v := by
  rw [← (fGraph δ).degree_pos]
  have hle := (fGraph δ).minDegree_le_degree v
  have hmin := minDegree_fGraph hδ; omega

/-- For every `3 ≤ δ`, `fGraph δ` has power domination number `2`. -/
theorem powerDominationNumber_fGraph {δ : ℕ} (hδ : 3 ≤ δ) :
    powerDominationNumber (fGraph δ) = 2 :=
  (fGraph_invariants hδ).2.2.1

/-- For every `3 ≤ δ`, `fGraph δ` has propagation radius `1`. -/
theorem propagationRadius_fGraph {δ : ℕ} (hδ : 3 ≤ δ) :
    propagationRadius (fGraph δ) = 1 :=
  (fGraph_invariants hδ).2.2.2

/-- For every `3 ≤ δ`, `fGraph δ` attains `propagationRadius (fGraph δ) =
Fintype.card (FGraphVertex δ) - (fGraph δ).minDegree - 2`. -/
theorem propagationRadius_fGraph_eq_card_sub_minDegree_sub_two {δ : ℕ} (hδ : 3 ≤ δ) :
    propagationRadius (fGraph δ) =
      Fintype.card (FGraphVertex δ) - (fGraph δ).minDegree - 2 := by
  rw [propagationRadius_fGraph hδ, card_fGraphVertex δ, minDegree_fGraph hδ]; omega

/-- **Sharpness of the Propagation Radius Bound for $\gamma_p = 2$ and $\delta \ge 3$**:
for every `3 ≤ δ`, `fGraph δ` is connected of order `δ + 3`, minimum degree `δ`, power domination
number `2`, and propagation radius `1 = (δ + 3) - δ - 2`, attaining the exact piecewise upper bound
of `Papers.arxiv_2510_02211.propagationRadius_le_of_two_le_powerDominationNumber`. -/
theorem propagationRadius_fGraph_eq_upperBound {δ : ℕ} (hδ : 3 ≤ δ) :
    Fintype.card (FGraphVertex δ) = δ + 3 ∧
      (fGraph δ).Connected ∧
      (fGraph δ).minDegree = δ ∧
      powerDominationNumber (fGraph δ) = 2 ∧
      propagationRadius (fGraph δ) = 1 ∧
      propagationRadius (fGraph δ) =
        Fintype.card (FGraphVertex δ) - (fGraph δ).minDegree - 2 ∧
      propagationRadius (fGraph δ) =
        if powerDominationNumber (fGraph δ) = 2 then
          if (fGraph δ).minDegree = 2 then Fintype.card (FGraphVertex δ) - 5
          else Fintype.card (FGraphVertex δ) - (fGraph δ).minDegree - 2
        else
          Fintype.card (FGraphVertex δ) - powerDominationNumber (fGraph δ) -
            max (2 * powerDominationNumber (fGraph δ))
              (powerDominationNumber (fGraph δ) + (fGraph δ).minDegree) + 1 := by
  have hcard := card_fGraphVertex δ
  have ⟨hconn, hmin, hγ, hrad⟩ := fGraph_invariants hδ
  refine ⟨hcard, hconn, hmin, hγ, hrad, ?_, ?_⟩
  · rw [hrad, hcard, hmin]; omega
  · rw [hrad, hcard, hmin, hγ]; split_ifs <;> omega

end FGraph

end Papers.arxiv_2510_02211
