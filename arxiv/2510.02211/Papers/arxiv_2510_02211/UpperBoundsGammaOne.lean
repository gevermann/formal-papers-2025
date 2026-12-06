module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Imran Allie, Brandon du Preez, Dean Reagon, and Adriana Roux, "Bounds on the propagation radius
in power domination", arXiv:2510.02211v2 (2026-01-21), https://arxiv.org/abs/2510.02211.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Papers.arxiv_2510_02211.ForcingReversals
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Upper Bounds on the Propagation Radius When $\gamma_p = 1$ and Regular Sharpness

General minimum-degree upper bounds on the power-domination propagation radius $\mathrm{rad}_p(G)$,
characterization of the extremal families attaining $n - \delta(G)$, the improved upper bound
$\mathrm{rad}_p(G) \le n - \delta(G) - 1$ outside complete graphs and complements of perfect
matchings, and the $\delta$-regular cycle-complement sharpness family
$G(\delta) = \overline{C_{\delta+3}}$ for Imran Allie, Brandon du Preez, Dean Reagon, and Adriana
Roux, *Bounds on the propagation radius in power domination* (`arXiv:2510.02211v2`).

## Main declarations

- **Closed-neighborhood upper bound**:
  `Papers.arxiv_2510_02211.ncard_setClosedNeighborSet_le_card`,
  `Papers.arxiv_2510_02211.IsPowerDominatingSet.ncard_add_propagationRadiusOf_sub_one_le_card`,
  `Papers.arxiv_2510_02211.IsPowerDominatingSet.propagationRadiusOf_le_card_sub_ncard_add_one`,
  and `IsMinimumPowerDominatingSet.propagationRadius_le_card_sub_ncard_add_one`.
- **Minimum-degree bound and extremal attainment**:
  `Papers.arxiv_2510_02211.minDegree_add_one_le_card`,
  `Papers.arxiv_2510_02211.propagationRadius_le_card_sub_minDegree`,
  `Papers.arxiv_2510_02211.propagationRadius_top`,
  `Papers.arxiv_2510_02211.propagationRadius_top_eq_card_sub_minDegree`,
  `Papers.arxiv_2510_02211.erratum_prop_attainobsbound_fin2`,
  `Papers.arxiv_2510_02211.propagationRadius_sdiff_perfectMatching_eq_card_sub_minDegree`.
- **Improved general upper bound**:
  `Papers.arxiv_2510_02211.minDegree_add_two_le_card_of_ne_top`,
  `Papers.arxiv_2510_02211.propagationRadius_le_card_sub_minDegree_sub_one`.
- **Regular sharpness construction**: `Papers.arxiv_2510_02211.regularSharpGraph`,
  `Papers.arxiv_2510_02211.isRegularOfDegree_regularSharpGraph`,
  `Papers.arxiv_2510_02211.minDegree_regularSharpGraph`,
  `Papers.arxiv_2510_02211.powerDominationNumber_regularSharpGraph`,
  `Papers.arxiv_2510_02211.propagationRadius_regularSharpGraph`,
  `Papers.arxiv_2510_02211.propagationRadius_regularSharpGraph_eq_card_sub`,
  `Papers.arxiv_2510_02211.exists_isRegularOfDegree_propagationRadius_eq`.

## Source correspondence

- **Observation 3.1** (`Bounds_on_the_propagation_radius_in_power_domination_v2.tex:164–166`):
  `Papers.arxiv_2510_02211.ncard_setClosedNeighborSet_le_card`,
  `Papers.arxiv_2510_02211.IsPowerDominatingSet.ncard_add_propagationRadiusOf_sub_one_le_card`,
  `Papers.arxiv_2510_02211.IsPowerDominatingSet.propagationRadiusOf_le_card_sub_ncard_add_one`,
  and `IsMinimumPowerDominatingSet.propagationRadius_le_card_sub_ncard_add_one`.
- **Proposition 3.2** (`Bounds_on_the_propagation_radius_in_power_domination_v2.tex:168–174`):
  `Papers.arxiv_2510_02211.minDegree_add_one_le_card`,
  `Papers.arxiv_2510_02211.propagationRadius_le_card_sub_minDegree`,
  `Papers.arxiv_2510_02211.propagationRadius_top`,
  `Papers.arxiv_2510_02211.propagationRadius_top_eq_card_sub_minDegree`,
  `Papers.arxiv_2510_02211.erratum_prop_attainobsbound_fin2`,
  `Papers.arxiv_2510_02211.propagationRadius_sdiff_perfectMatching_eq_card_sub_minDegree`.
- **Theorem 3.3** (`Bounds_on_the_propagation_radius_in_power_domination_v2.tex:176–213`):
  `Papers.arxiv_2510_02211.minDegree_add_two_le_card_of_ne_top`,
  `Papers.arxiv_2510_02211.propagationRadius_le_card_sub_minDegree_sub_one`.
- **Proposition 4.1** (`Bounds_on_the_propagation_radius_in_power_domination_v2.tex:452–458`):
  `Papers.arxiv_2510_02211.regularSharpGraph`,
  `Papers.arxiv_2510_02211.isRegularOfDegree_regularSharpGraph`,
  `Papers.arxiv_2510_02211.minDegree_regularSharpGraph`,
  `Papers.arxiv_2510_02211.powerDominationNumber_regularSharpGraph`,
  `Papers.arxiv_2510_02211.propagationRadius_regularSharpGraph`,
  `Papers.arxiv_2510_02211.propagationRadius_regularSharpGraph_eq_card_sub`,
  `Papers.arxiv_2510_02211.exists_isRegularOfDegree_propagationRadius_eq`.

## Formalization Notes

- **Statement discrepancy in Proposition 3.2 at $n = 2$ (`arXiv:2510.02211v2`,
  `Bounds_on_the_propagation_radius_in_power_domination_v2.tex:168–174`)**:
  For $n = 2$ and the unique perfect matching $M$ of $K_2$, the complement $G = K_2 - M \cong
  \overline{K_2}$ has minimum degree $\delta(G) = 0$, power domination number $\gamma_p(G) = 2$
  (unique minimum power dominating set $V(G)$), and propagation radius $\mathrm{rad}_p(G) = 1 \neq
  2 = n - \delta(G)$ (`Papers.arxiv_2510_02211.erratum_prop_attainobsbound_fin2`). For all
  $n \ge 3$ (hence every even $n \ge 4$), $G = K_n - M$ satisfies $\delta(G) = n - 2$,
  $\gamma_p(G) = 1$, and $\mathrm{rad}_p(G) = 2 = n - \delta(G)$
  (`Papers.arxiv_2510_02211.propagationRadius_sdiff_perfectMatching_eq_card_sub_minDegree`).
-/

public section

namespace Papers.arxiv_2510_02211

open SimpleGraph

/-! ### 1. Closed-Neighborhood Upper Bound on Propagation Radius -/

section ObservationBound

variable {V : Type*}

private lemma ncard_closedNeighborSet_eq_degree_add_one [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    (G.closedNeighborSet v).ncard = G.degree v + 1 := by
  rw [closedNeighborSet_def, Set.ncard_insert_of_notMem G.notMem_neighborSet_self
    (Set.toFinite _), ncard_neighborSet]

private lemma subset_setClosedNeighborSet_of_mem (G : SimpleGraph V) {S : Set V} {v : V}
    (hv : v ∈ S) : G.closedNeighborSet v ⊆ G.setClosedNeighborSet S := by
  rw [G.setClosedNeighborSet_eq_biUnion_closedNeighborSet S]
  exact Set.subset_biUnion_of_mem hv

/-- The closed neighborhood $N[S]$ of any vertex subset `S` in a finite graph has cardinality at
most `Fintype.card V`. -/
theorem ncard_setClosedNeighborSet_le_card [Fintype V] (G : SimpleGraph V) (S : Set V) :
    (G.setClosedNeighborSet S).ncard ≤ Fintype.card V := by
  simpa only [Set.ncard_univ, Nat.card_eq_fintype_card] using
    Set.ncard_le_ncard (Set.subset_univ (G.setClosedNeighborSet S)) (Set.toFinite _)

private lemma ncard_powerDomSeq_add_le_of_le [Finite V] {G : SimpleGraph V} {S : Set V}
    (hS : IsPowerDominatingSet G S) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : b ≤ propagationRadiusOf G S) :
    (powerDomSeq G S a).ncard + (b - a) ≤ (powerDomSeq G S b).ncard := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
  induction d with
  | zero => simp
  | succ d ih =>
    have hprev := ih (by omega)
    have hstep := hS.one_le_ncard_powerDomSeq_add_one_sdiff (i := a + d) (by omega) (by omega)
    have hsum := Set.ncard_sdiff_add_ncard_of_subset
      (powerDomSeq_step_subset G S (a + d)) (Set.toFinite _)
    rw [← Nat.add_assoc]
    omega

/-- For any power dominating set `S` of a finite graph `G`,
`|N[S]| + (\mathrm{rad}_p(G, S) - 1) ≤ |V(G)|`. -/
theorem IsPowerDominatingSet.ncard_add_propagationRadiusOf_sub_one_le_card [Fintype V]
    {G : SimpleGraph V} {S : Set V} (hS : IsPowerDominatingSet G S) :
    (G.setClosedNeighborSet S).ncard + (propagationRadiusOf G S - 1) ≤ Fintype.card V := by
  have hstep := ncard_powerDomSeq_add_le_of_le hS le_rfl hS.one_le_propagationRadiusOf le_rfl
  rw [powerDomSeq_one G S, hS.powerDomSeq_propagationRadiusOf, Set.ncard_univ,
    Nat.card_eq_fintype_card] at hstep
  exact hstep

/-- For any power dominating set `S` of a finite graph `G`,
$\mathrm{rad}_p(G, S) \le |V(G)| - |N[S]| + 1$. -/
theorem IsPowerDominatingSet.propagationRadiusOf_le_card_sub_ncard_add_one [Fintype V]
    {G : SimpleGraph V} {S : Set V} (hS : IsPowerDominatingSet G S) :
    propagationRadiusOf G S ≤ Fintype.card V - (G.setClosedNeighborSet S).ncard + 1 := by
  have hsum := hS.ncard_add_propagationRadiusOf_sub_one_le_card
  have hpos := hS.one_le_propagationRadiusOf
  omega

/-- For any minimum power dominating set ($\gamma_p$-set) `S` of a finite graph `G`,
$\mathrm{rad}_p(G) \le |V(G)| - |N[S]| + 1$. -/
theorem IsMinimumPowerDominatingSet.propagationRadius_le_card_sub_ncard_add_one [Fintype V]
    {G : SimpleGraph V} {S : Set V} (hS : IsMinimumPowerDominatingSet G S) :
    propagationRadius G ≤ Fintype.card V - (G.setClosedNeighborSet S).ncard + 1 :=
  (propagationRadius_le_propagationRadiusOf hS).trans
    hS.1.propagationRadiusOf_le_card_sub_ncard_add_one

end ObservationBound

/-! ### 2. Minimum-Degree Bound, Counterexample at $n = 2$, and Attainment for $n \ge 3$ -/

section MinDegreeBoundAndAttainment

variable {V : Type*}

/-- Every nonempty finite simple graph `G` satisfies `G.minDegree + 1 ≤ Fintype.card V`. -/
theorem minDegree_add_one_le_card [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.minDegree + 1 ≤ Fintype.card V :=
  Nat.succ_le_of_lt G.minDegree_lt_card

/-- For every nonempty finite simple graph `G`,
$\mathrm{rad}_p(G) \le |V(G)| - \delta(G)$. -/
theorem propagationRadius_le_card_sub_minDegree [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    propagationRadius G ≤ Fintype.card V - G.minDegree := by
  obtain ⟨S, hS⟩ := exists_isMinimumPowerDominatingSet G
  have hpos : 0 < S.ncard := by
    have h1 := one_le_powerDominationNumber G; have h2 := hS.2; omega
  obtain ⟨v, hv⟩ := (Set.ncard_pos (Set.toFinite S)).mp hpos
  have hcard_le := Set.ncard_le_ncard (subset_setClosedNeighborSet_of_mem G hv) (Set.toFinite _)
  rw [ncard_closedNeighborSet_eq_degree_add_one] at hcard_le
  have hmin := G.minDegree_le_degree v
  have hobs := hS.propagationRadius_le_card_sub_ncard_add_one
  have hbound := ncard_setClosedNeighborSet_le_card G S; omega

/-- Every finite complete graph has propagation radius `1`. -/
theorem propagationRadius_top [Finite V] : propagationRadius (⊤ : SimpleGraph V) = 1 := by
  refine le_antisymm ?_ (one_le_propagationRadius (⊤ : SimpleGraph V))
  cases isEmpty_or_nonempty V with
  | inl hE =>
    have hpds := (isPowerDominatingSet_empty_iff (⊤ : SimpleGraph V)).mpr hE
    have hmin : IsMinimumPowerDominatingSet (⊤ : SimpleGraph V) ∅ :=
      ⟨hpds, by simp [(powerDominationNumber_eq_zero_iff (⊤ : SimpleGraph V)).mpr hE]⟩
    exact (propagationRadius_le_propagationRadiusOf hmin).trans
      ((propagationRadiusOf_le_iff hpds le_rfl).mpr (Set.eq_univ_of_forall isEmptyElim))
  | inr hNE =>
    let v := Classical.choice hNE
    have hdom : (⊤ : SimpleGraph V).IsDominatingSet {v} := by
      rw [isDominatingSet_iff_setClosedNeighborSet_eq_univ, setClosedNeighborSet_singleton,
        closedNeighborSet_top]
    have hmin : IsMinimumPowerDominatingSet (⊤ : SimpleGraph V) {v} :=
      ⟨IsDominatingSet.isPowerDominatingSet hdom,
        by rw [Set.ncard_singleton, powerDominationNumber_top]⟩
    exact (propagationRadius_le_propagationRadiusOf hmin).trans_eq
      ((propagationRadiusOf_eq_one_iff_isDominatingSet
        (IsDominatingSet.isPowerDominatingSet hdom)).mpr hdom)

/-- Every nonempty finite complete graph attains $\mathrm{rad}_p(K_n) = n - \delta(K_n) = 1$. -/
theorem propagationRadius_top_eq_card_sub_minDegree [Fintype V] [Nonempty V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] :
    propagationRadius (⊤ : SimpleGraph V) = Fintype.card V - (⊤ : SimpleGraph V).minDegree := by
  classical
  have hmin : (⊤ : SimpleGraph V).minDegree = Fintype.card V - 1 := by
    convert @minDegree_top V _ (Classical.decEq V)
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  rw [propagationRadius_top, hmin]; omega

private lemma propagationRadius_bot [Finite V] : propagationRadius (⊥ : SimpleGraph V) = 1 := by
  have hstep_bot : ∀ B : Set V, (⊥ : SimpleGraph V).zeroForcingStep B = B := fun B ↦ by
    ext v; simp [mem_zeroForcingStep, zeroForces_iff]
  have hseq_bot : ∀ (S : Set V) (k : ℕ), powerDomSeq (⊥ : SimpleGraph V) S (k + 1) = S := by
    intro S k; rw [powerDomSeq_succ_eq_iterate]
    have hclosed : (⊥ : SimpleGraph V).setClosedNeighborSet S = S := by
      ext v; simp [mem_setClosedNeighborSet]
    rw [hclosed]
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hstep_bot]
  have hpds_iff : ∀ S : Set V, IsPowerDominatingSet (⊥ : SimpleGraph V) S ↔ S = Set.univ := by
    intro S; rw [isPowerDominatingSet_iff, ← powerDomSeq_natCard_add_one_eq_powerDomClosure,
      hseq_bot]
  have hmin_univ : IsMinimumPowerDominatingSet (⊥ : SimpleGraph V) Set.univ := by
    refine ⟨isPowerDominatingSet_univ (⊥ : SimpleGraph V), le_antisymm ?_
      (powerDominationNumber_le_of_isPowerDominatingSet
        (isPowerDominatingSet_univ (⊥ : SimpleGraph V)))⟩
    rw [Set.ncard_univ]
    exact le_powerDominationNumber_iff.mpr fun S hS ↦ by
      rw [(hpds_iff S).mp hS, Set.ncard_univ]
  refine le_antisymm ?_ (one_le_propagationRadius (⊥ : SimpleGraph V))
  have hrad_univ : propagationRadiusOf (⊥ : SimpleGraph V) Set.univ ≤ 1 :=
    (propagationRadiusOf_le_iff (isPowerDominatingSet_univ (⊥ : SimpleGraph V)) le_rfl).mpr
      (hseq_bot Set.univ 0)
  exact (propagationRadius_le_propagationRadiusOf hmin_univ).trans hrad_univ

/-- Counterexample on `Fin 2` ($n = 2$) showing that for the perfect matching `M` of $K_2$,
the complement $G = K_2 - M \cong \overline{K_2}$ has $\mathrm{rad}_p(G) = 1$ whereas
$|V(G)| - \delta(G) = 2 - 0 = 2$. -/
theorem erratum_prop_attainobsbound_fin2 :
    ∃ M : (⊤ : SimpleGraph (Fin 2)).Subgraph,
      M.IsPerfectMatching ∧
        ∀ [DecidableRel (((⊤ : SimpleGraph (Fin 2)) \ M.spanningCoe).Adj)],
          let G := (⊤ : SimpleGraph (Fin 2)) \ M.spanningCoe
          propagationRadius G = 1 ∧
            Fintype.card (Fin 2) - G.minDegree = 2 ∧
            propagationRadius G ≠ Fintype.card (Fin 2) - G.minDegree := by
  refine ⟨⊤, ?_, ?_⟩
  · rw [Subgraph.isPerfectMatching_iff]
    intro v; fin_cases v
    · exact ⟨1, by simp, fun w hw ↦ by fin_cases w <;> simp_all⟩
    · exact ⟨0, by simp, fun w hw ↦ by fin_cases w <;> simp_all⟩
  · intro instDec; dsimp only
    have hG_eq : (⊤ : SimpleGraph (Fin 2)) \ (⊤ : (⊤ : SimpleGraph (Fin 2)).Subgraph).spanningCoe =
        (⊥ : SimpleGraph (Fin 2)) := by rw [Subgraph.spanningCoe_top, sdiff_self]
    have hrad : propagationRadius ((⊤ : SimpleGraph (Fin 2)) \
        (⊤ : (⊤ : SimpleGraph (Fin 2)).Subgraph).spanningCoe) = 1 := by
      rw [hG_eq]; exact propagationRadius_bot
    have hmin : ((⊤ : SimpleGraph (Fin 2)) \
        (⊤ : (⊤ : SimpleGraph (Fin 2)).Subgraph).spanningCoe).minDegree = 0 := by
      have hbot : ∀ (G' : SimpleGraph (Fin 2)) [DecidableRel G'.Adj],
          G' = ⊥ → G'.minDegree = 0 := by
        rintro G' inst' rfl; convert @minDegree_bot_eq_zero (Fin 2) _
      exact hbot _ hG_eq
    have hsub : Fintype.card (Fin 2) - ((⊤ : SimpleGraph (Fin 2)) \
        (⊤ : (⊤ : SimpleGraph (Fin 2)).Subgraph).spanningCoe).minDegree = 2 := by
      rw [hmin, Fintype.card_fin]
    exact ⟨hrad, hsub, by omega⟩

/-- For every finite vertex type `V` with `3 ≤ Fintype.card V` (hence every even order $n \ge 4$)
and every perfect matching `M` of $K_n$, the graph $G = K_n - M$ satisfies
$\delta(G) = n - 2$, $\gamma_p(G) = 1$, and $\mathrm{rad}_p(G) = 2 = n - \delta(G)$. -/
theorem propagationRadius_sdiff_perfectMatching_eq_card_sub_minDegree [Fintype V]
    (hcard : 3 ≤ Fintype.card V) (M : (⊤ : SimpleGraph V).Subgraph) (hM : M.IsPerfectMatching)
    [DecidableRel (((⊤ : SimpleGraph V) \ M.spanningCoe).Adj)] :
    let G := (⊤ : SimpleGraph V) \ M.spanningCoe
    G.minDegree = Fintype.card V - 2 ∧
      powerDominationNumber G = 1 ∧
      propagationRadius G = 2 ∧
      Fintype.card V - G.minDegree = 2 ∧
      propagationRadius G = Fintype.card V - G.minDegree := by
  suffices hmain : ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
      G = (⊤ : SimpleGraph V) \ M.spanningCoe →
      G.minDegree = Fintype.card V - 2 ∧ powerDominationNumber G = 1 ∧
        propagationRadius G = 2 ∧ Fintype.card V - G.minDegree = 2 ∧
        propagationRadius G = Fintype.card V - G.minDegree from
    hmain ((⊤ : SimpleGraph V) \ M.spanningCoe) rfl
  intro G instG hG_def
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hpartner : ∀ v : V, ∃! u : V, M.Adj v u := Subgraph.isPerfectMatching_iff.mp hM
  have hN_singleton : ∀ v : V, ∃ u : V, u ≠ v ∧ G.neighborSet v = Set.univ \ {v, u} ∧
      G.closedNeighborSet v = Set.univ \ {u} ∧ M.Adj v u := by
    classical
    intro v
    obtain ⟨u, hvu, huniq⟩ := hpartner v
    have huv_ne : u ≠ v := fun heq ↦ M.loopless.irrefl v (heq ▸ hvu)
    have hM_iff : ∀ w : V, M.Adj v w ↔ w = u :=
      fun w ↦ ⟨fun hvw ↦ huniq w hvw, fun heq ↦ heq ▸ hvu⟩
    have hopen : G.neighborSet v = Set.univ \ {v, u} := by
      ext w
      simp only [hG_def, mem_neighborSet, sdiff_adj, top_adj, Subgraph.spanningCoe_adj, hM_iff,
        Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun ⟨hne, hnu⟩ ↦ ⟨Ne.symm hne, hnu⟩, fun ⟨hne, hnu⟩ ↦ ⟨Ne.symm hne, hnu⟩⟩
    have hclosed : G.closedNeighborSet v = Set.univ \ {u} := by
      rw [closedNeighborSet_def, hopen]; ext w
      simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_singleton_iff,
        not_or]
      exact ⟨fun h ↦ h.elim (fun heq ↦ heq ▸ huv_ne.symm) fun ⟨_, hnu⟩ ↦ hnu,
        fun hnu ↦ by by_cases hwv : w = v <;> [exact Or.inl hwv; exact Or.inr ⟨hwv, hnu⟩]⟩
    exact ⟨u, huv_ne, hopen, hclosed, hvu⟩
  have hreg : G.IsRegularOfDegree (Fintype.card V - 2) := fun v ↦ by
    obtain ⟨u, huv_ne, hopen, _, _⟩ := hN_singleton v
    rw [← ncard_neighborSet, hopen]
    have hsum := Set.ncard_sdiff_add_ncard_of_subset (Set.subset_univ ({v, u} : Set V))
      (Set.toFinite _)
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Set.ncard_pair huv_ne.symm] at hsum; omega
  have hminDeg : G.minDegree = Fintype.card V - 2 := hreg.minDegree_eq
  have hpds_rad : ∀ v : V, IsPowerDominatingSet G {v} ∧ propagationRadiusOf G {v} = 2 := by
    classical
    intro v; obtain ⟨u, huv_ne, _, hclosed, hvu⟩ := hN_singleton v
    have hP1 : powerDomSeq G {v} 1 = Set.univ \ {u} := by
      rw [powerDomSeq_one G, setClosedNeighborSet_singleton, hclosed]
    have hpair_lt : ({v, u} : Set V).ncard < (Set.univ : Set V).ncard := by
      rw [Set.ncard_pair huv_ne.symm, Set.ncard_univ, Nat.card_eq_fintype_card]; omega
    obtain ⟨w, -, hwnot⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hpair_lt
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hwnot
    have hadj_wu : G.Adj w u := by
      simp only [hG_def, sdiff_adj, top_adj, Subgraph.spanningCoe_adj]
      exact ⟨hwnot.2, fun hwu ↦ hwnot.1 ((hpartner u).unique hwu.symm hvu.symm)⟩
    have hzf : G.ZeroForces (powerDomSeq G {v} 1) w u := by
      rw [hP1]; refine ⟨⟨Set.mem_univ w, hwnot.2⟩, fun hu ↦ hu.2 rfl, hadj_wu, fun z _ hz ↦ ?_⟩
      by_contra hzu; exact hz ⟨Set.mem_univ z, hzu⟩
    have hP2 : powerDomSeq G {v} 2 = Set.univ := by
      rw [powerDomSeq_add_one_of_pos G {v} le_rfl]
      exact Set.eq_univ_iff_forall.mpr fun z ↦
        if hzu : z = u then hzu ▸ Or.inr ⟨w, hzf⟩ else Or.inl (hP1 ▸ ⟨Set.mem_univ z, hzu⟩)
    have hpds : IsPowerDominatingSet G {v} :=
      (isPowerDominatingSet_iff G {v}).mpr <|
        Set.eq_univ_of_univ_subset (hP2 ▸ powerDomSeq_subset_powerDomClosure G {v} 2)
    have hle2 := (propagationRadiusOf_le_iff hpds (by omega)).mpr hP2
    have hne1 : propagationRadiusOf G {v} ≠ 1 := fun h1 ↦ by
      have huniv := (propagationRadiusOf_le_iff hpds le_rfl).mp h1.le
      rw [hP1] at huniv
      exact (show u ∈ (Set.univ : Set V) \ {u} from huniv.symm ▸ Set.mem_univ u).2 rfl
    have hge1 := hpds.one_le_propagationRadiusOf
    exact ⟨hpds, by omega⟩
  let v₀ := Classical.choice hneV
  have hgamma : powerDominationNumber G = 1 := le_antisymm
    (by simpa using powerDominationNumber_le_of_isPowerDominatingSet (hpds_rad v₀).1)
    (one_le_powerDominationNumber G)
  have hrad : propagationRadius G = 2 := le_antisymm
    ((propagationRadius_le_propagationRadiusOf
      ⟨(hpds_rad v₀).1, by rw [Set.ncard_singleton, hgamma]⟩).trans_eq (hpds_rad v₀).2)
    (le_propagationRadius_iff.mpr fun S hS ↦ by
      obtain ⟨v, rfl⟩ := Set.ncard_eq_one.mp (hS.2.trans hgamma); exact (hpds_rad v).2.ge)
  exact ⟨hminDeg, hgamma, hrad, by omega, by omega⟩

end MinDegreeBoundAndAttainment

/-! ### 3. General Improved Upper Bound $n - \delta(G) - 1$ -/

section UpperBoundGeneral

variable {V : Type*}

/-- Every nonempty finite simple graph `G ≠ ⊤` satisfies `G.minDegree + 2 ≤ Fintype.card V`,
guarding the subtraction `Fintype.card V - G.minDegree - 1`. -/
theorem minDegree_add_two_le_card_of_ne_top [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hne_top : G ≠ ⊤) :
    G.minDegree + 2 ≤ Fintype.card V := by
  classical
  have hle := minDegree_add_one_le_card G
  by_contra hlt
  have hcard_eq : Fintype.card V = G.minDegree + 1 := by omega
  apply hne_top; ext u v; simp only [top_adj]
  refine ⟨G.ne_of_adj, fun huv ↦ Decidable.byContradiction fun hnadj ↦ ?_⟩
  have hcard_ge2 : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩
  have hsub : G.neighborSet u ⊆ Set.univ \ {u, v} := fun w hw ↦
    ⟨Set.mem_univ w, fun hmem ↦ (Set.mem_insert_iff.mp hmem).elim
      (fun hwu ↦ G.ne_of_adj hw hwu.symm)
      (fun hwv ↦ hnadj ((Set.mem_singleton_iff.mp hwv) ▸ hw))⟩
  have hncard_le := Set.ncard_le_ncard hsub (Set.toFinite _)
  have hsum := Set.ncard_sdiff_add_ncard_of_subset (Set.subset_univ ({u, v} : Set V))
    (Set.toFinite _)
  rw [ncard_neighborSet] at hncard_le
  rw [Set.ncard_pair huv, Set.ncard_univ, Nat.card_eq_fintype_card] at hsum
  have hmin := G.minDegree_le_degree u; omega

private lemma propagationRadius_le_one_of_card_eq_minDegree_add_two [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : Fintype.card V = G.minDegree + 2)
    (hne_pm : ∀ M : (⊤ : SimpleGraph V).Subgraph,
      M.IsPerfectMatching → G ≠ (⊤ : SimpleGraph V) \ M.spanningCoe) :
    propagationRadius G ≤ 1 := by
  by_cases hex : ∃ u : V, G.degree u = G.minDegree + 1
  · obtain ⟨u, hu⟩ := hex
    have hdom : G.IsDominatingSet {u} := by
      rw [isDominatingSet_iff_setClosedNeighborSet_eq_univ, setClosedNeighborSet_singleton]
      refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_ (Set.toFinite _)
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, ncard_closedNeighborSet_eq_degree_add_one, hu]
      omega
    have hpds := IsDominatingSet.isPowerDominatingSet hdom
    have hgamma : powerDominationNumber G = 1 :=
      le_antisymm (by simpa using powerDominationNumber_le_of_isPowerDominatingSet hpds)
        (one_le_powerDominationNumber G)
    exact (propagationRadius_le_propagationRadiusOf
      ⟨hpds, by rw [Set.ncard_singleton, hgamma]⟩).trans_eq
      ((propagationRadiusOf_eq_one_iff_isDominatingSet hpds).mpr hdom)
  · push Not at hex; exfalso
    have hdeg_all : ∀ v : V, G.degree v = G.minDegree := fun v ↦ by
      have hlo := G.minDegree_le_degree v; have hhi := G.degree_lt_card_verts v
      have hne := hex v; omega
    let M : (⊤ : SimpleGraph V).Subgraph := (⊤ : SimpleGraph V).toSubgraph Gᶜ le_top
    have hM_pm : M.IsPerfectMatching := by
      rw [Subgraph.isPerfectMatching_iff]; intro v
      have hcompl_eq : Gᶜ.neighborSet v = Set.univ \ G.closedNeighborSet v := by
        ext w; simp only [mem_neighborSet, compl_adj, Set.mem_sdiff, Set.mem_univ, true_and,
          mem_closedNeighborSet, not_or]
        exact ⟨fun ⟨hne, hnadj⟩ ↦ ⟨Ne.symm hne, hnadj⟩, fun ⟨hne, hnadj⟩ ↦ ⟨Ne.symm hne, hnadj⟩⟩
      have hncard_one : (Gᶜ.neighborSet v).ncard = 1 := by
        rw [hcompl_eq]
        have hsum := Set.ncard_sdiff_add_ncard_of_subset
          (Set.subset_univ (G.closedNeighborSet v)) (Set.toFinite _)
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, ncard_closedNeighborSet_eq_degree_add_one,
          hdeg_all v] at hsum; omega
      obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hncard_one
      exact ⟨w, show w ∈ Gᶜ.neighborSet v from hw.symm ▸ Set.mem_singleton w,
        fun y hy ↦ Set.mem_singleton_iff.mp (hw ▸ hy)⟩
    apply hne_pm M hM_pm; ext u w
    simp only [M, sdiff_adj, top_adj, Subgraph.spanningCoe_adj, toSubgraph_adj, compl_adj]
    exact ⟨fun h ↦ ⟨G.ne_of_adj h, fun hnot ↦ hnot.2 h⟩,
      fun ⟨hne, h⟩ ↦ Decidable.byContradiction fun hnadj ↦ h ⟨hne, hnadj⟩⟩

private lemma claim_one_liveSet_and_propagators [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v : V} {k : ℕ} (hk : 2 ≤ k) (hdeg_v : G.degree v = G.minDegree)
    (hPk1 : powerDomSeq G {v} (k + 1) = Set.univ) (x : Fin k → V)
    (hx : ∀ i : Fin k, powerDomSeq G {v} (i.1 + 2) \ powerDomSeq G {v} (i.1 + 1) = {x i}) :
    let lastIdx : Fin k := ⟨k - 1, by omega⟩
    powerDomSeq G {v} k = Set.univ \ {x lastIdx} ∧
      liveSet G {v} k = G.neighborSet (x lastIdx) ∧
      G.degree (x lastIdx) = G.minDegree ∧
      ∀ j, 1 ≤ j → j < k → (propagatingVertices G (powerDomSeq G {v} j)).ncard = 1 := by
  let lastIdx : Fin k := ⟨k - 1, by omega⟩
  have hx_mem : ∀ i : Fin k, x i ∈ powerDomSeq G {v} (i.1 + 2) ∧
      x i ∉ powerDomSeq G {v} (i.1 + 1) := fun i ↦ by
    have hmem : x i ∈ powerDomSeq G {v} (i.1 + 2) \ powerDomSeq G {v} (i.1 + 1) := by
      rw [hx i]; exact Set.mem_singleton (x i)
    exact hmem
  have hPk_eq : powerDomSeq G {v} k = Set.univ \ {x lastIdx} := by
    have hlast : powerDomSeq G {v} (k + 1) \ powerDomSeq G {v} k = {x lastIdx} := by
      simpa only [lastIdx, show k - 1 + 2 = k + 1 by omega,
        show k - 1 + 1 = k by omega] using hx lastIdx
    ext w; simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_singleton_iff]
    refine ⟨fun hw heq ↦ (hx_mem lastIdx).2 (by simpa [lastIdx, show k - 1 + 1 = k by omega]
      using heq ▸ hw), fun hne ↦ Classical.byContradiction fun hnot ↦
        hne (Set.mem_singleton_iff.mp (hlast ▸ ⟨hPk1 ▸ Set.mem_univ w, hnot⟩))⟩
  have hL1_card : (liveSet G {v} 1).ncard = G.minDegree := by
    have hL1_eq : liveSet G {v} 1 = G.neighborSet v := by
      rw [liveSet_one G, setNeighborSet_singleton]; ext w
      simp only [Set.mem_sdiff, mem_neighborSet, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (G.ne_of_adj h).symm⟩⟩
    rw [hL1_eq, ncard_neighborSet, hdeg_v]
  have hN_sub_Lk : G.neighborSet (x lastIdx) ⊆ liveSet G {v} k := by
    rw [liveSet_eq_powerDomSeq_sdiff_biUnion_propagatingVertices G {v} (by omega)]
    intro u hu
    have hu_Pk : u ∈ powerDomSeq G {v} k := hPk_eq.symm ▸ ⟨Set.mem_univ u, (G.ne_of_adj hu).symm⟩
    have hu_ne_v : u ≠ v := fun huv ↦ (hx_mem lastIdx).2 <|
      powerDomSeq_mono_step G {v} (i := 1) (by simp [lastIdx])
        (by rw [powerDomSeq_one G, setClosedNeighborSet_singleton]; exact Or.inr (huv ▸ hu.symm))
    refine ⟨⟨hu_Pk, Set.notMem_singleton_iff.mpr hu_ne_v⟩, ?_⟩
    simp only [Set.mem_iUnion, Finset.mem_Ico, exists_prop, not_exists, not_and]
    intro j hj ⟨_, w, hzf⟩
    have hlast_not_Pk : x lastIdx ∉ powerDomSeq G {v} k := by rw [hPk_eq]; simp
    have hw_eq : x lastIdx = w := hzf.2.2.2 (x lastIdx) hu.symm
      fun hmem ↦ hlast_not_Pk (powerDomSeq_mono_step G {v} hj.2.le hmem)
    have hw_Pj1 : w ∈ powerDomSeq G {v} (j + 1) := by
      rw [powerDomSeq_add_one_of_pos G {v} hj.1]; exact Or.inr ⟨u, hzf⟩
    exact hlast_not_Pk (hw_eq ▸ powerDomSeq_mono_step G {v} hj.2 hw_Pj1)
  have hdeg_last_ge : G.minDegree ≤ (G.neighborSet (x lastIdx)).ncard := by
    rw [ncard_neighborSet]; exact G.minDegree_le_degree (x lastIdx)
  have hN_sub_card := Set.ncard_le_ncard hN_sub_Lk (Set.toFinite _)
  have hLj_card : ∀ j, 1 ≤ j → j ≤ k → (liveSet G {v} j).ncard = G.minDegree := fun j hj1 hjk ↦ by
    have hle1 := ncard_liveSet_anti G {v} le_rfl hj1
    have hlek := ncard_liveSet_anti G {v} hj1 hjk; omega
  have hdeg_last : G.degree (x lastIdx) = G.minDegree := by
    have hLk := hLj_card k (by omega) le_rfl; rw [← ncard_neighborSet]; omega
  have hLk_eq : liveSet G {v} k = G.neighborSet (x lastIdx) :=
    (Set.eq_of_subset_of_ncard_le hN_sub_Lk
      (by rw [hLj_card k (by omega) le_rfl, ncard_neighborSet, hdeg_last]) (Set.toFinite _)).symm
  refine ⟨hPk_eq, hLk_eq, hdeg_last, fun j hj1 hjk ↦ ?_⟩
  let ij : Fin k := ⟨j - 1, by omega⟩
  have hbal := ncard_liveSet_add_one_add_propagatingVertices G {v} (i := j) hj1
  have hLj := hLj_card j hj1 hjk.le; have hLj1 := hLj_card (j + 1) (by omega) hjk
  have hsdiff : (powerDomSeq G {v} (j + 1) \ powerDomSeq G {v} j).ncard = 1 := by
    have hxeq : powerDomSeq G {v} (j + 1) \ powerDomSeq G {v} j = {x ij} := by
      simpa only [ij, show j - 1 + 2 = j + 1 by omega, show j - 1 + 1 = j by omega] using hx ij
    rw [hxeq, Set.ncard_singleton]
  omega

private lemma claim_reversal_singleton_pds [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} {k : ℕ} (hk : 2 ≤ k) (hmin_pos : 1 ≤ G.minDegree)
    (hdeg_v : G.degree v = G.minDegree) (hPk1 : powerDomSeq G {v} (k + 1) = Set.univ)
    (x : Fin k → V)
    (hx : ∀ i : Fin k, powerDomSeq G {v} (i.1 + 2) \ powerDomSeq G {v} (i.1 + 1) = {x i})
    (hPk_eq : powerDomSeq G {v} k = Set.univ \ {x ⟨k - 1, by omega⟩})
    (hLk_eq : liveSet G {v} k = G.neighborSet (x ⟨k - 1, by omega⟩))
    (hprop_card : ∀ j, 1 ≤ j → j < k →
      (propagatingVertices G (powerDomSeq G {v} j)).ncard = 1) :
    IsPowerDominatingSet G {x ⟨k - 1, by omega⟩} ∧
      ∀ i : Fin k, ∃ pi : V, G.ZeroForces (powerDomSeq G {v} (i.1 + 1)) pi (x i) := by
  classical
  let lastIdx : Fin k := ⟨k - 1, by omega⟩
  have hx_mem : ∀ i : Fin k, x i ∈ powerDomSeq G {v} (i.1 + 2) ∧
      x i ∉ powerDomSeq G {v} (i.1 + 1) := fun i ↦ by
    have hmem : x i ∈ powerDomSeq G {v} (i.1 + 2) \ powerDomSeq G {v} (i.1 + 1) := by
      rw [hx i]; exact Set.mem_singleton (x i)
    exact hmem
  have hp_exists : ∀ i : Fin k, ∃ pi : V,
      G.ZeroForces (powerDomSeq G {v} (i.1 + 1)) pi (x i) := fun i ↦ by
    have hmem := (hx_mem i).1; rw [powerDomSeq_add_one_of_pos G {v} (by omega)] at hmem
    exact hmem.resolve_left (hx_mem i).2
  let p : Fin k → V := fun i ↦ Classical.choose (hp_exists i)
  have hp_spec : ∀ i : Fin k, G.ZeroForces (powerDomSeq G {v} (i.1 + 1)) (p i) (x i) :=
    fun i ↦ Classical.choose_spec (hp_exists i)
  have hprop_eq : ∀ i : Fin k, i.1 + 1 < k →
      propagatingVertices G (powerDomSeq G {v} (i.1 + 1)) = {p i} := fun i hlt ↦ by
    have hp_mem : p i ∈ propagatingVertices G (powerDomSeq G {v} (i.1 + 1)) :=
      ⟨(hp_spec i).1, x i, hp_spec i⟩
    exact (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr hp_mem)
      (by rw [hprop_card (i.1 + 1) (by omega) hlt, Set.ncard_singleton]) (Set.toFinite _)).symm
  let W := {w : V // w ≠ v}
  let H : SimpleGraph W := G.induce ({w : V | w ≠ v})
  let B : Set W := {w : W | G.Adj v w.1}
  have hp_ne_v : ∀ i : Fin k, p i ≠ v := fun i heq ↦ by
    have hp_mem : p i ∈ propagatingVertices G (powerDomSeq G {v} (i.1 + 1)) :=
      ⟨(hp_spec i).1, x i, hp_spec i⟩
    exact Set.disjoint_left.mp (disjoint_propagatingVertices_powerDomSeq G {v} (by omega))
      (Set.mem_singleton v) (heq ▸ hp_mem)
  have hx_not_closed_v : ∀ i : Fin k, x i ∉ G.closedNeighborSet v := fun i hmem ↦ by
    have h1 : x i ∈ powerDomSeq G {v} 1 := by
      rwa [powerDomSeq_one G, setClosedNeighborSet_singleton]
    exact (hx_mem i).2 (powerDomSeq_mono_step G {v} (by omega) h1)
  let pW : Fin k → W := fun i ↦ ⟨p i, hp_ne_v i⟩
  let xW : Fin k → W := fun i ↦ ⟨x i, fun heq ↦
    hx_not_closed_v i (heq ▸ G.self_mem_closedNeighborSet v)⟩
  let L : List (W × W) := List.ofFn fun i : Fin k ↦ (pW i, xW i)
  have hP_step_eq : ∀ i : Fin k,
      powerDomSeq G {v} (i.1 + 2) = powerDomSeq G {v} (i.1 + 1) ∪ {x i} := fun i ↦ by
    rw [← hx i, Set.union_sdiff_cancel (powerDomSeq_step_subset G {v} (i.1 + 1))]
  have hpref_iff : ∀ (m : ℕ) (hm : m ≤ k) (w : W),
      w ∈ forcingPrefix B L m ↔ w.1 ∈ powerDomSeq G {v} (m + 1) := by
    intro m hm; induction m with
    | zero =>
      intro w; rw [forcingPrefix_zero, powerDomSeq_one G, setClosedNeighborSet_singleton,
        mem_closedNeighborSet]
      exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left w.2⟩
    | succ m ih =>
      intro w; have hmlt : m < k := hm
      have htake : (L.take (m + 1)).map Prod.snd =
          (L.take m).map Prod.snd ++ [xW ⟨m, hmlt⟩] := by
        have hlen : m < L.length := by simp [L, hmlt]
        rw [List.take_succ_eq_append_getElem hlen, List.map_append, List.map_singleton]; simp [L]
      rw [mem_forcingPrefix, htake, List.mem_append, List.mem_singleton, ← or_assoc,
        ← mem_forcingPrefix, ih hmlt.le, hP_step_eq ⟨m, hmlt⟩, Set.mem_union, Set.mem_singleton_iff,
        Subtype.ext_iff]
  have hL_complete : IsCompleteForcingSeq H B L := by
    refine ⟨fun idx ↦ ?_, ?_⟩
    · let i : Fin k := ⟨idx.1, by simpa [L] using idx.2⟩
      rw [Fin.getElem_fin, show L[idx.1] = (pW i, xW i) by simp [L, i]]; have hzfi := hp_spec i
      exact ⟨(hpref_iff i.1 i.2.le (pW i)).mpr hzfi.1,
        fun hmem ↦ hzfi.2.1 ((hpref_iff i.1 i.2.le (xW i)).mp hmem), hzfi.2.2.1,
        fun w hadj hnot ↦ Subtype.ext <|
          hzfi.2.2.2 w.1 hadj fun hwP ↦ hnot ((hpref_iff i.1 i.2.le w).mpr hwP)⟩
    · rw [← forcingPrefix_of_length_le B L le_rfl]; ext w; simp only [Set.mem_univ, iff_true]
      rw [show L.length = k from List.length_ofFn, hpref_iff k le_rfl w, hPk1]
      exact Set.mem_univ w.1
  let Z' : Set W := Set.univ \ {u : W | u ∈ L.map Prod.fst}
  have hZ'_sub : Subtype.val '' Z' ⊆ G.closedNeighborSet (x lastIdx) := by
    rintro z ⟨u, huZ', rfl⟩
    by_cases heq : u.1 = x lastIdx
    · exact Or.inl heq
    · refine Or.inr ?_
      have hu_Pk : u.1 ∈ powerDomSeq G {v} k := hPk_eq.symm ▸ ⟨Set.mem_univ u.1, heq⟩
      have hu_Lk : u.1 ∈ liveSet G {v} k := by
        rw [liveSet_eq_powerDomSeq_sdiff_biUnion_propagatingVertices G {v} (by omega)]
        refine ⟨⟨hu_Pk, Set.notMem_singleton_iff.mpr u.2⟩, ?_⟩
        simp only [Set.mem_iUnion, Finset.mem_Ico, exists_prop, not_exists, not_and]
        intro j hj huj; let ij : Fin k := ⟨j - 1, by omega⟩
        rw [show j = ij.1 + 1 by simp [ij]; omega, hprop_eq ij (by simp [ij]; omega),
          Set.mem_singleton_iff] at huj
        have hu_eq : u = pW ij := Subtype.ext huj
        exact huZ'.2 (hu_eq ▸ List.mem_map.mpr ⟨(pW ij, xW ij), List.mem_ofFn.mpr ⟨ij, rfl⟩, rfl⟩)
      rwa [hLk_eq, mem_neighborSet] at hu_Lk
  obtain ⟨hL'_comp, hL'_fst, _, _⟩ := hL_complete.reverse_swap (Z := Z') rfl
  let L' : List (W × W) := L.reverse.map Prod.swap
  let LV : List (V × V) := L'.map (Prod.map Subtype.val Subtype.val)
  let ZV : Set V := Subtype.val '' Z'
  have hfst_not_adj_v : ∀ a ∈ LV.map Prod.fst, ¬ G.Adj a v := fun a ha ↦ by
    have h1 : LV.map Prod.fst = ((L.map Prod.snd).reverse).map Subtype.val := by
      rw [show LV.map Prod.fst = (L'.map Prod.fst).map Subtype.val by
        simp [LV, List.map_map, Function.comp_def], hL'_fst]
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (h1 ▸ ha)
    obtain ⟨pair, hp, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hw)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact fun hadj ↦ hx_not_closed_v i (Or.inr hadj.symm)
  have hLV_seq : G.IsForcingSeq ZV LV := by
    have hpref_LV : ∀ m : ℕ, forcingPrefix ZV LV m = Subtype.val '' forcingPrefix Z' L' m := by
      intro m; ext z; simp only [mem_forcingPrefix, ZV, LV, Set.mem_image]
      rw [← List.map_take, List.map_map]; constructor
      · rintro (⟨w, hw, rfl⟩ | hz)
        · exact ⟨w, Or.inl hw, rfl⟩
        · obtain ⟨pair, hp, rfl⟩ := List.mem_map.mp hz
          exact ⟨pair.2, Or.inr (List.mem_map.mpr ⟨pair, hp, rfl⟩), rfl⟩
      · rintro ⟨w, hw | hw, rfl⟩
        · exact Or.inl ⟨w, hw, rfl⟩
        · obtain ⟨pair, hp, rfl⟩ := List.mem_map.mp hw
          exact Or.inr (List.mem_map.mpr ⟨pair, hp, rfl⟩)
    intro idx; let idx' : Fin L'.length := ⟨idx.1, by simpa [LV] using idx.2⟩
    have hget : LV[idx] = ((L'[idx']).1.1, (L'[idx']).2.1) := by
      simp only [LV, Fin.getElem_fin, List.getElem_map]; rfl
    rw [Fin.getElem_fin, show LV[idx.1] = ((L'[idx']).1.1, (L'[idx']).2.1) from hget,
      hpref_LV idx.1]
    have hzfH := hL'_comp.1 idx'
    refine ⟨⟨(L'[idx']).1, hzfH.1, rfl⟩,
      by rintro ⟨w, hw, hweq⟩; cases Subtype.ext hweq; exact hzfH.2.1 hw,
      hzfH.2.2.1, fun z hadj hznot ↦ ?_⟩
    have ha_mem : (L'[idx']).1.1 ∈ LV.map Prod.fst :=
      List.mem_map.mpr ⟨LV[idx], List.getElem_mem idx.2, by simp [hget]⟩
    have hzv : z ≠ v := fun hzv ↦ hfst_not_adj_v _ ha_mem (hzv ▸ hadj)
    exact congrArg Subtype.val <|
      hzfH.2.2.2 ⟨z, hzv⟩ hadj fun hwmem ↦ hznot ⟨⟨z, hzv⟩, hwmem, rfl⟩
  have hLV_cov : Set.univ \ {v} ⊆ G.zeroForcingClosure ZV := by
    refine Set.Subset.trans ?_ hLV_seq.subset_zeroForcingClosure
    intro z ⟨_, hzv⟩
    have hzW : (⟨z, Set.notMem_singleton_iff.mp hzv⟩ : W) ∈
        Z' ∪ {w : W | w ∈ L'.map Prod.snd} := hL'_comp.2.symm ▸ Set.mem_univ _
    exact hzW.elim (fun hzZ ↦ Or.inl ⟨_, hzZ, rfl⟩) fun hzSnd ↦
      let ⟨pair, hp, heq⟩ := List.mem_map.mp hzSnd
      Or.inr (List.mem_map.mpr ⟨(pair.1.1, pair.2.1), List.mem_map.mpr ⟨pair, hp, rfl⟩,
        congrArg Subtype.val heq⟩)
  have hZV_zfs : G.IsZeroForcingSet ZV := by
    obtain ⟨u, huv⟩ := (Set.ncard_pos (Set.toFinite _)).mp
      (show 0 < (G.neighborSet v).ncard by rw [ncard_neighborSet, hdeg_v]; exact hmin_pos)
    have hzf_v : G.ZeroForces (Set.univ \ {v}) u v :=
      ⟨⟨Set.mem_univ u, Set.notMem_singleton_iff.mpr (G.ne_of_adj huv).symm⟩,
        fun hvmem ↦ hvmem.2 rfl, huv.symm,
        fun z _ hznot ↦ Decidable.byContradiction fun hzv ↦ hznot ⟨Set.mem_univ z, hzv⟩⟩
    have hv_clos : v ∈ G.zeroForcingClosure ZV := by
      rw [← G.zeroForcingStep_zeroForcingClosure ZV]
      exact zeroForcingStep_mono hLV_cov (Or.inr ⟨u, hzf_v⟩)
    exact Set.eq_univ_iff_forall.mpr fun z ↦
      if hzv : z = v then hzv ▸ hv_clos else hLV_cov ⟨Set.mem_univ z, hzv⟩
  refine ⟨?_, hp_exists⟩
  rw [isPowerDominatingSet_iff_isZeroForcingSet_setClosedNeighborSet,
    setClosedNeighborSet_singleton]
  exact hZV_zfs.mono hZ'_sub

private lemma exists_singleton_optimal_of_extremal [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard : G.minDegree + 3 ≤ Fintype.card V)
    (hrad_eq : propagationRadius G = Fintype.card V - G.minDegree) :
    1 ≤ G.minDegree ∧ powerDominationNumber G = 1 ∧
      ∃ v : V, G.degree v = G.minDegree ∧ IsPowerDominatingSet G {v} ∧
        propagationRadiusOf G {v} = Fintype.card V - G.minDegree := by
  let k : ℕ := Fintype.card V - G.minDegree - 1
  have hrad_k : propagationRadius G = k + 1 := by omega
  obtain ⟨S, hS_min, hS_rad⟩ := exists_isOptimalPowerDominatingSet G
  have hS_pds : IsPowerDominatingSet G S := hS_min.1
  have hNS_bound : (G.setClosedNeighborSet S).ncard ≤ G.minDegree + 1 := by
    have hsum := hS_pds.ncard_add_propagationRadiusOf_sub_one_le_card
    rw [hS_rad, hrad_k] at hsum; omega
  have hS_pos : 0 < S.ncard := by
    have h1 := one_le_powerDominationNumber G; have h2 := hS_min.2; omega
  obtain ⟨v, hvS⟩ := (Set.ncard_pos (Set.toFinite S)).mp hS_pos
  have hv_sub := subset_setClosedNeighborSet_of_mem G hvS
  have hv_card_le := Set.ncard_le_ncard hv_sub (Set.toFinite _)
  rw [ncard_closedNeighborSet_eq_degree_add_one] at hv_card_le
  have hv_deg_ge := G.minDegree_le_degree v
  have hdeg_v : G.degree v = G.minDegree := by omega
  have hNS_eq : G.setClosedNeighborSet {v} = G.setClosedNeighborSet S := by
    rw [setClosedNeighborSet_singleton]
    refine Set.eq_of_subset_of_ncard_le hv_sub ?_ (Set.toFinite _)
    rw [ncard_closedNeighborSet_eq_degree_add_one, hdeg_v]; exact hNS_bound
  have hv_pds : IsPowerDominatingSet G {v} :=
    isPowerDominatingSet_of_setClosedNeighborSet_subset_powerDomSeq (k := 1) hS_pds
      (by rw [powerDomSeq_one G, hNS_eq])
  have hgamma : powerDominationNumber G = 1 :=
    le_antisymm (by simpa using powerDominationNumber_le_of_isPowerDominatingSet hv_pds)
      (one_le_powerDominationNumber G)
  have hv_rad : propagationRadiusOf G {v} = Fintype.card V - G.minDegree := by
    have h1 := propagationRadiusOf_anti_setClosedNeighborSet hS_pds hNS_eq.symm.subset
    have h2 := propagationRadiusOf_anti_setClosedNeighborSet hv_pds hNS_eq.subset; omega
  have hmin_pos : 1 ≤ G.minDegree := by
    by_contra hzero
    have hempty_nb : G.neighborSet v = ∅ :=
      (Set.ncard_eq_zero (Set.toFinite _)).mp (by rw [ncard_neighborSet]; omega)
    have hP1 : powerDomSeq G {v} 1 = {v} := by
      ext w; simp [powerDomSeq_one G, setClosedNeighborSet_singleton, closedNeighborSet_def,
        hempty_nb]
    have hP2 : powerDomSeq G {v} 2 = {v} := by
      rw [powerDomSeq_add_one_of_pos G {v} le_rfl, hP1]; ext w
      simp only [mem_zeroForcingStep, zeroForces_iff, Set.mem_singleton_iff]
      refine ⟨fun h ↦ h.elim id fun ⟨u, hu, _, hadj, _⟩ ↦ ?_, fun h ↦ Or.inl h⟩
      subst hu; have hmem : w ∈ G.neighborSet u := hadj; rw [hempty_nb] at hmem; exact hmem.elim
    have hss := hv_pds.powerDomSeq_ssubset_add_one (i := 1) le_rfl (by omega)
    rw [hP1, hP2] at hss; exact hss.ne rfl
  exact ⟨hmin_pos, hgamma, v, hdeg_v, hv_pds, hv_rad⟩

private lemma contradiction_of_card_ge_minDegree_add_three [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : G.minDegree + 3 ≤ Fintype.card V)
    (hrad_eq : propagationRadius G = Fintype.card V - G.minDegree) : False := by
  classical
  obtain ⟨hmin_pos, hgamma, v, hdeg_v, hv_pds, hv_rad⟩ :=
    exists_singleton_optimal_of_extremal hcard hrad_eq
  let k : ℕ := Fintype.card V - G.minDegree - 1
  have hk : 2 ≤ k := by omega
  have hv_rad_k : propagationRadiusOf G {v} = k + 1 := by omega
  have hP1_card : (powerDomSeq G {v} 1).ncard = G.minDegree + 1 := by
    rw [powerDomSeq_one G, setClosedNeighborSet_singleton,
      ncard_closedNeighborSet_eq_degree_add_one, hdeg_v]
  have hPk1_eq : powerDomSeq G {v} (k + 1) = Set.univ :=
    hv_rad_k ▸ hv_pds.powerDomSeq_propagationRadiusOf
  have hPk1_card : (powerDomSeq G {v} (k + 1)).ncard = G.minDegree + 1 + k := by
    rw [hPk1_eq, Set.ncard_univ, Nat.card_eq_fintype_card]; omega
  have hP_sdiff : ∀ i : Fin k, ∃ xi : V,
      powerDomSeq G {v} (i.1 + 2) \ powerDomSeq G {v} (i.1 + 1) = {xi} := fun i ↦ by
    have hge1 := hv_pds.one_le_ncard_powerDomSeq_add_one_sdiff (i := i.1 + 1) (by omega) (by omega)
    have hpre := ncard_powerDomSeq_add_le_of_le hv_pds le_rfl (b := i.1 + 1) (by omega) (by omega)
    have hsuf := ncard_powerDomSeq_add_le_of_le hv_pds (a := i.1 + 2) (b := k + 1)
      (by omega) (by omega) (by omega)
    have hstep := Set.ncard_sdiff_add_ncard_of_subset
      (powerDomSeq_step_subset G {v} (i.1 + 1)) (Set.toFinite _)
    rw [show i.1 + 1 + 1 = i.1 + 2 by omega] at hge1 hstep; exact Set.ncard_eq_one.mp (by omega)
  let x : Fin k → V := fun i ↦ Classical.choose (hP_sdiff i)
  have hx : ∀ i : Fin k, powerDomSeq G {v} (i.1 + 2) \ powerDomSeq G {v} (i.1 + 1) = {x i} :=
    fun i ↦ Classical.choose_spec (hP_sdiff i)
  obtain ⟨hPk_eq, hLk_eq, hdeg_last, hprop_card⟩ :=
    claim_one_liveSet_and_propagators hk hdeg_v hPk1_eq x hx
  obtain ⟨hpds_last, hp_exists⟩ :=
    claim_reversal_singleton_pds hk hmin_pos hdeg_v hPk1_eq x hx hPk_eq hLk_eq hprop_card
  let lastIdx : Fin k := ⟨k - 1, by omega⟩; let prevIdx : Fin k := ⟨k - 2, by omega⟩
  have hPk_prev_sdiff : powerDomSeq G {v} k \ powerDomSeq G {v} (k - 1) = {x prevIdx} := by
    simpa only [prevIdx, show k - 2 + 2 = k by omega,
      show k - 2 + 1 = k - 1 by omega] using hx prevIdx
  have hlast_not_Pk : x lastIdx ∉ powerDomSeq G {v} k := by rw [hPk_eq]; simp [lastIdx]
  have hprev_mem_Pk_sdiff : x prevIdx ∈ powerDomSeq G {v} k \ powerDomSeq G {v} (k - 1) := by
    rw [hPk_prev_sdiff]; exact Set.mem_singleton _
  have hPk1_prev_eq : powerDomSeq G {v} (k - 1) = Set.univ \ {x prevIdx, x lastIdx} := by
    ext w; simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or]
    refine ⟨fun hw ↦ ⟨fun heq ↦ hprev_mem_Pk_sdiff.2 (heq ▸ hw),
      fun heq ↦ hlast_not_Pk (powerDomSeq_mono_step G {v} (by omega) (heq ▸ hw))⟩,
      fun ⟨hne_prev, hne_last⟩ ↦ ?_⟩
    by_contra hnot
    have hw_Pk : w ∈ powerDomSeq G {v} k := by rw [hPk_eq]; exact ⟨Set.mem_univ w, hne_last⟩
    exact hne_prev (Set.mem_singleton_iff.mp (hPk_prev_sdiff ▸ ⟨hw_Pk, hnot⟩))
  have hadj_prev_last : G.Adj (x prevIdx) (x lastIdx) := by
    have hmem_Lk : x prevIdx ∈ liveSet G {v} k := by
      rw [show k = (k - 1) + 1 by omega, liveSet_add_one_of_pos G {v} (by omega)]
      exact Or.inr (by simpa only [show k - 1 + 1 = k by omega] using hprev_mem_Pk_sdiff)
    rw [hLk_eq, mem_neighborSet] at hmem_Lk; exact hmem_Lk.symm
  have hclosed_sub : G.closedNeighborSet (x lastIdx) ⊆ G.closedNeighborSet (x prevIdx) := by
    rintro y (rfl | hadj_last_y)
    · exact Or.inr hadj_prev_last
    · by_cases hy_eq : y = x prevIdx
      · exact Or.inl hy_eq
      · refine Or.inr (Decidable.byContradiction fun hnadj ↦ ?_)
        have hy_ne_last : y ≠ x lastIdx := (G.ne_of_adj hadj_last_y).symm
        have hy_Pk_prev : y ∈ powerDomSeq G {v} (k - 1) :=
          hPk1_prev_eq.symm ▸ ⟨Set.mem_univ y, fun h ↦
            (Set.mem_insert_iff.mp h).elim hy_eq fun h' ↦ hy_ne_last (Set.mem_singleton_iff.mp h')⟩
        have hlast_not_prev : x lastIdx ∉ powerDomSeq G {v} (k - 1) := fun h ↦
          hlast_not_Pk (powerDomSeq_mono_step G {v} (by omega) h)
        have hzf_early : G.ZeroForces (powerDomSeq G {v} (k - 1)) y (x lastIdx) :=
          ⟨hy_Pk_prev, hlast_not_prev, hadj_last_y.symm, fun z hadj_yz hznot ↦ by
            rw [hPk1_prev_eq] at hznot; by_contra hnez
            exact hznot ⟨Set.mem_univ z, fun hmem ↦ (Set.mem_insert_iff.mp hmem).elim
              (fun hzp ↦ hnadj (hzp ▸ hadj_yz.symm)) fun hz' ↦ hnez (Set.mem_singleton_iff.mp hz')⟩⟩
        have hlast_in_Pk : x lastIdx ∈ powerDomSeq G {v} k := by
          rw [show k = (k - 1) + 1 by omega, powerDomSeq_add_one_of_pos G {v} (by omega)]
          exact Or.inr ⟨y, hzf_early⟩
        exact hlast_not_Pk hlast_in_Pk
  obtain ⟨p_prev, hp_prev⟩ := hp_exists prevIdx
  have hp_prev' : G.ZeroForces (powerDomSeq G {v} (k - 1)) p_prev (x prevIdx) := by
    simpa only [prevIdx, show k - 2 + 1 = k - 1 by omega] using hp_prev
  have hp_in_prev : p_prev ∈ G.closedNeighborSet (x prevIdx) := Or.inr hp_prev'.2.2.1.symm
  have hp_not_last : p_prev ∉ G.closedNeighborSet (x lastIdx) := by
    rintro (heq | hadj_last_p)
    · exact hlast_not_Pk (powerDomSeq_mono_step G {v} (by omega) (heq ▸ hp_prev'.1))
    · exact hlast_not_Pk ((hp_prev'.2.2.2 (x lastIdx) hadj_last_p.symm fun h ↦
        hlast_not_Pk (powerDomSeq_mono_step G {v} (by omega) h)) ▸ hprev_mem_Pk_sdiff.1)
  have hcard_prev_ge : G.minDegree + 2 ≤ (G.setClosedNeighborSet {x prevIdx}).ncard := by
    rw [setClosedNeighborSet_singleton]
    have hle := Set.ncard_le_ncard (Set.insert_subset hp_in_prev hclosed_sub) (Set.toFinite _)
    rw [Set.ncard_insert_of_notMem hp_not_last (Set.toFinite _),
      ncard_closedNeighborSet_eq_degree_add_one, hdeg_last] at hle; omega
  have hpds_prev : IsPowerDominatingSet G {x prevIdx} :=
    isPowerDominatingSet_of_setClosedNeighborSet_subset_powerDomSeq (k := 1) hpds_last
      (by simpa only [powerDomSeq_one G, setClosedNeighborSet_singleton] using hclosed_sub)
  have hmin_prev : IsMinimumPowerDominatingSet G {x prevIdx} :=
    ⟨hpds_prev, by rw [Set.ncard_singleton, hgamma]⟩
  have hobs_prev := hmin_prev.propagationRadius_le_card_sub_ncard_add_one
  have hbound_prev := ncard_setClosedNeighborSet_le_card G {x prevIdx}
  omega

/-- For every nonempty finite simple graph `G` that is neither a complete graph nor obtained from
a complete graph by deleting the edges of a perfect matching,
$\mathrm{rad}_p(G) \le |V(G)| - \delta(G) - 1$. -/
theorem propagationRadius_le_card_sub_minDegree_sub_one [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hne_top : G ≠ ⊤)
    (hne_pm : ∀ M : (⊤ : SimpleGraph V).Subgraph,
      M.IsPerfectMatching → G ≠ (⊤ : SimpleGraph V) \ M.spanningCoe) :
    propagationRadius G ≤ Fintype.card V - G.minDegree - 1 := by
  have hge2 := minDegree_add_two_le_card_of_ne_top hne_top
  rcases eq_or_lt_of_le hge2 with heq2 | hgt2
  · have hle1 := propagationRadius_le_one_of_card_eq_minDegree_add_two heq2.symm hne_pm
    omega
  · have hle_base := propagationRadius_le_card_sub_minDegree G
    by_contra hgt
    exact contradiction_of_card_ge_minDegree_add_three hgt2 (by omega)

end UpperBoundGeneral

/-! ### 4. Regular Sharpness Construction $G(\delta) = \overline{C_{\delta+3}}$ -/

section RegularSharpness

/-- For `δ : ℕ`, `regularSharpGraph δ` is the complement $\overline{C_{\delta+3}}$ of the cycle
graph on `Fin (δ + 3)`, providing a `δ`-regular graph on `δ + 3` vertices attaining
$\mathrm{rad}_p = n - \delta - 1 = 2$ for every `2 ≤ δ`. -/
def regularSharpGraph (δ : ℕ) : SimpleGraph (Fin (δ + 3)) :=
  (cycleGraph (δ + 3))ᶜ

lemma regularSharpGraph_def (δ : ℕ) : regularSharpGraph δ = (cycleGraph (δ + 3))ᶜ := by rfl

/-- Decidable adjacency relation on `Papers.arxiv_2510_02211.regularSharpGraph`. -/
instance instDecidableRelRegularSharpGraphAdj (δ : ℕ) :
    DecidableRel (regularSharpGraph δ).Adj := by
  rw [regularSharpGraph_def]; infer_instance

@[simp, grind =]
lemma regularSharpGraph_adj (δ : ℕ) (u v : Fin (δ + 3)) :
    (regularSharpGraph δ).Adj u v ↔ u ≠ v ∧ ¬ (cycleGraph (δ + 3)).Adj u v := by
  rw [regularSharpGraph_def, compl_adj]

/-- For every `δ : ℕ`, `regularSharpGraph δ` is `δ`-regular. -/
theorem isRegularOfDegree_regularSharpGraph (δ : ℕ) :
    (regularSharpGraph δ).IsRegularOfDegree δ := by
  intro v
  rw [← ncard_neighborSet]
  have hdeg : (cycleGraph (δ + 3))ᶜ.degree v = δ := by
    rw [degree_compl, cycleGraph_degree_three_le, Fintype.card_fin]
    omega
  rw [← ncard_neighborSet] at hdeg
  simpa only [regularSharpGraph_def] using hdeg

/-- For every `δ : ℕ`, `regularSharpGraph δ` has minimum degree `δ`. -/
theorem minDegree_regularSharpGraph (δ : ℕ) : (regularSharpGraph δ).minDegree = δ :=
  (isRegularOfDegree_regularSharpGraph δ).minDegree_eq

private def regularSharpGraphShiftIso (δ : ℕ) (c : Fin (δ + 3)) :
    regularSharpGraph δ ≃g regularSharpGraph δ where
  toEquiv := Equiv.addRight c
  map_rel_iff' := by
    intro x y
    change (regularSharpGraph δ).Adj (x + c) (y + c) ↔ (regularSharpGraph δ).Adj x y
    simp only [regularSharpGraph_adj, add_left_inj, ne_eq]
    refine and_congr_right fun _ ↦ not_congr ?_
    change (cycleGraph ((δ + 1) + 2)).Adj (x + c) (y + c) ↔ (cycleGraph ((δ + 1) + 2)).Adj x y
    rw [cycleGraph_adj, cycleGraph_adj, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]

private lemma fin_mk_add_one {m k : ℕ} (hk : k + 1 < m + 2) :
    (⟨k, by omega⟩ : Fin (m + 2)) + 1 = ⟨k + 1, hk⟩ := by
  ext
  rw [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt hk]

private lemma singleton_pds_and_rad_regularSharpGraph {δ : ℕ} (hδ : 2 ≤ δ)
    (v : Fin (δ + 3)) :
    IsPowerDominatingSet (regularSharpGraph δ) {v} ∧
      propagationRadiusOf (regularSharpGraph δ) {v} = 2 := by
  let v₀ : Fin (δ + 3) := ⟨0, by omega⟩; let v₁ : Fin (δ + 3) := ⟨1, by omega⟩
  let v₂ : Fin (δ + 3) := ⟨2, by omega⟩; let v₃ : Fin (δ + 3) := ⟨3, by omega⟩
  let v₄ : Fin (δ + 3) := ⟨4, by omega⟩
  have h01 : v₀ + 1 = v₁ := fin_mk_add_one (m := δ + 1) (by omega)
  have h12 : v₁ + 1 = v₂ := fin_mk_add_one (m := δ + 1) (by omega)
  have h23 : v₂ + 1 = v₃ := fin_mk_add_one (m := δ + 1) (by omega)
  have h34 : v₃ + 1 = v₄ := fin_mk_add_one (m := δ + 1) (by omega)
  have hnb1 : (cycleGraph (δ + 3)).neighborSet v₁ = {v₀, v₂} := by
    rw [cycleGraph_neighborSet (n := δ + 1), (eq_sub_iff_add_eq.mpr h01).symm, h12]
  have hnb2 : (cycleGraph (δ + 3)).neighborSet v₂ = {v₁, v₃} := by
    rw [cycleGraph_neighborSet (n := δ + 1), (eq_sub_iff_add_eq.mpr h12).symm, h23]
  have hnb3 : (cycleGraph (δ + 3)).neighborSet v₃ = {v₂, v₄} := by
    rw [cycleGraph_neighborSet (n := δ + 1), (eq_sub_iff_add_eq.mpr h23).symm, h34]
  have hP1 : powerDomSeq (regularSharpGraph δ) {v₂} 1 = Set.univ \ {v₁, v₃} := by
    rw [powerDomSeq_one, setClosedNeighborSet_singleton]; ext w
    simp only [mem_closedNeighborSet, regularSharpGraph_adj, Set.mem_sdiff, Set.mem_univ, true_and]
    rw [← mem_neighborSet, hnb2, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun hnot ↦ if hw2 : w = v₂ then Or.inl hw2 else Or.inr ⟨Ne.symm hw2, hnot⟩⟩
    rintro (rfl | ⟨_, hnot⟩)
    · rintro (h | h) <;> simp [Fin.ext_iff, v₁, v₂, v₃] at h
    · exact hnot
  have hzf3 : (regularSharpGraph δ).ZeroForces (powerDomSeq (regularSharpGraph δ) {v₂} 1)
      v₀ v₃ := by
    rw [hP1]
    have hadj03 : (regularSharpGraph δ).Adj v₀ v₃ := by
      rw [regularSharpGraph_adj, adj_comm, ← mem_neighborSet, hnb3]
      simp [Fin.ext_iff, v₀, v₂, v₃, v₄]
    have hnadj01 : ¬ (regularSharpGraph δ).Adj v₀ v₁ := by
      rw [regularSharpGraph_adj, adj_comm, ← mem_neighborSet, hnb1]; simp
    refine ⟨⟨Set.mem_univ v₀, by simp [Fin.ext_iff, v₀, v₁, v₃]⟩,
      fun h ↦ h.2 (Set.mem_insert_of_mem _ rfl), hadj03, fun z hadjz hznot ↦ ?_⟩
    by_contra hne3; refine hznot ⟨Set.mem_univ z, fun hm ↦ ?_⟩
    exact (Set.mem_insert_iff.mp hm).elim (fun hz1 ↦ hnadj01 (hz1 ▸ hadjz))
      fun hm' ↦ hne3 (Set.mem_singleton_iff.mp hm')
  have hzf1 : (regularSharpGraph δ).ZeroForces (powerDomSeq (regularSharpGraph δ) {v₂} 1)
      v₄ v₁ := by
    rw [hP1]
    have hadj41 : (regularSharpGraph δ).Adj v₄ v₁ := by
      rw [regularSharpGraph_adj, adj_comm, ← mem_neighborSet, hnb1]
      simp [Fin.ext_iff, v₀, v₁, v₂, v₄]
    have hnadj43 : ¬ (regularSharpGraph δ).Adj v₄ v₃ := by
      rw [regularSharpGraph_adj, adj_comm, ← mem_neighborSet, hnb3]; simp
    refine ⟨⟨Set.mem_univ v₄, by simp [Fin.ext_iff, v₁, v₃, v₄]⟩,
      fun h ↦ h.2 (Set.mem_insert _ _), hadj41, fun z hadjz hznot ↦ ?_⟩
    by_contra hne1; refine hznot ⟨Set.mem_univ z, fun hm ↦ ?_⟩
    exact (Set.mem_insert_iff.mp hm).elim hne1
      fun hm' ↦ hnadj43 ((Set.mem_singleton_iff.mp hm') ▸ hadjz)
  have hP2 : powerDomSeq (regularSharpGraph δ) {v₂} 2 = Set.univ := by
    rw [powerDomSeq_add_one_of_pos (regularSharpGraph δ) {v₂} le_rfl]
    refine Set.eq_univ_iff_forall.mpr fun w ↦ ?_
    by_cases hw1 : w = v₁
    · exact hw1 ▸ Or.inr ⟨v₄, hzf1⟩
    · by_cases hw3 : w = v₃
      · exact hw3 ▸ Or.inr ⟨v₀, hzf3⟩
      · exact Or.inl (hP1 ▸ ⟨Set.mem_univ w, fun hm ↦ (Set.mem_insert_iff.mp hm).elim hw1
          fun hm' ↦ hw3 (Set.mem_singleton_iff.mp hm')⟩)
  have hpds2 : IsPowerDominatingSet (regularSharpGraph δ) {v₂} :=
    (isPowerDominatingSet_iff _ _).mpr <| Set.eq_univ_of_univ_subset
      (hP2 ▸ powerDomSeq_subset_powerDomClosure (regularSharpGraph δ) {v₂} 2)
  have hrad2 : propagationRadiusOf (regularSharpGraph δ) {v₂} = 2 := by
    have hle2 := (propagationRadiusOf_le_iff hpds2 (by omega)).mpr hP2
    have hne1 : propagationRadiusOf (regularSharpGraph δ) {v₂} ≠ 1 := fun h1 ↦ by
      have huniv := (propagationRadiusOf_le_iff hpds2 le_rfl).mp h1.le; rw [hP1] at huniv
      exact (show v₁ ∈ (Set.univ : Set _) \ {v₁, v₃} from
        huniv.symm ▸ Set.mem_univ v₁).2 (Set.mem_insert _ _)
    have hge1 := hpds2.one_le_propagationRadiusOf; omega
  let e := regularSharpGraphShiftIso δ (v - v₂)
  have himg : e '' ({v₂} : Set (Fin (δ + 3))) = {v} := by
    rw [Set.image_singleton]
    change ({v₂ + (v - v₂)} : Set (Fin (δ + 3))) = {v}; rw [add_sub_cancel]
  exact ⟨by rw [← himg, Iso.isPowerDominatingSet_image_iff e]; exact hpds2,
    by rw [← himg, Iso.propagationRadiusOf_image e]; exact hrad2⟩

/-- For every `δ ≥ 2`, `regularSharpGraph δ` has power domination number `1`. -/
theorem powerDominationNumber_regularSharpGraph {δ : ℕ} (hδ : 2 ≤ δ) :
    powerDominationNumber (regularSharpGraph δ) = 1 := by
  refine le_antisymm ?_ (one_le_powerDominationNumber (regularSharpGraph δ))
  simpa using powerDominationNumber_le_of_isPowerDominatingSet
    (singleton_pds_and_rad_regularSharpGraph hδ 0).1

/-- For every `δ ≥ 2`, `regularSharpGraph δ` has propagation radius `2`. -/
theorem propagationRadius_regularSharpGraph {δ : ℕ} (hδ : 2 ≤ δ) :
    propagationRadius (regularSharpGraph δ) = 2 := by
  refine le_antisymm ?_ ?_
  · have hmin0 : IsMinimumPowerDominatingSet (regularSharpGraph δ) {0} :=
      ⟨(singleton_pds_and_rad_regularSharpGraph hδ 0).1,
        by rw [Set.ncard_singleton, powerDominationNumber_regularSharpGraph hδ]⟩
    exact (propagationRadius_le_propagationRadiusOf hmin0).trans_eq
      (singleton_pds_and_rad_regularSharpGraph hδ 0).2
  · refine le_propagationRadius_iff.mpr fun S hS ↦ ?_
    obtain ⟨v, rfl⟩ := Set.ncard_eq_one.mp
      (hS.2.trans (powerDominationNumber_regularSharpGraph hδ))
    exact (singleton_pds_and_rad_regularSharpGraph hδ v).2.ge

/-- For every `δ ≥ 2`, `regularSharpGraph δ` attains the upper bound
`propagationRadius = Fintype.card (Fin (δ + 3)) - δ - 1`. -/
theorem propagationRadius_regularSharpGraph_eq_card_sub {δ : ℕ} (hδ : 2 ≤ δ) :
    propagationRadius (regularSharpGraph δ) = Fintype.card (Fin (δ + 3)) - δ - 1 := by
  rw [propagationRadius_regularSharpGraph hδ, Fintype.card_fin]
  omega

/-- For every integer `δ ≥ 2`, there exists a nonempty finite `δ`-regular simple graph `G` with
power domination number `1` attaining $\mathrm{rad}_p(G) = |V(G)| - \delta - 1$. -/
theorem exists_isRegularOfDegree_propagationRadius_eq {δ : ℕ} (hδ : 2 ≤ δ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      Nonempty (Fin n) ∧
        δ + 1 ≤ Fintype.card (Fin n) ∧
        powerDominationNumber G = 1 ∧
        propagationRadius G = Fintype.card (Fin n) - δ - 1 ∧
        ∀ [DecidableRel G.Adj], G.IsRegularOfDegree δ ∧ G.minDegree = δ := by
  refine ⟨δ + 3, regularSharpGraph δ, inferInstance,
    by rw [Fintype.card_fin]; omega,
    powerDominationNumber_regularSharpGraph hδ,
    propagationRadius_regularSharpGraph_eq_card_sub hδ, ?_⟩
  intro instDec
  have hreg : @IsRegularOfDegree (Fin (δ + 3)) (regularSharpGraph δ) _ δ := by
    intro v
    rw [← ncard_neighborSet]
    have h := (isRegularOfDegree_regularSharpGraph δ) v
    rwa [← ncard_neighborSet] at h
  exact ⟨hreg, hreg.minDegree_eq⟩

end RegularSharpness

end Papers.arxiv_2510_02211
