module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Imran Allie, Brandon du Preez, Dean Reagon, and Adriana Roux, "Bounds on the propagation radius
in power domination", arXiv:2510.02211v2 (2026-01-21), https://arxiv.org/abs/2510.02211.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2510_02211.Preliminaries

/-!
# Upper Bounds on the Propagation Radius When $\gamma_p(G) \ge 2$

Excess $\epsilon(S)$ of a power dominating set, the exact complement identity
$\mathrm{rad}_p(G) = |V(G)| - \epsilon(S)$ for optimal power dominating sets, and the sharp
piecewise upper bound on $\mathrm{rad}_p(G)$ for finite graphs with minimum degree $\delta(G) \ge 2$
and power domination number $\gamma_p(G) \ge 2$ in Imran Allie, Brandon du Preez, Dean Reagon, and
Adriana Roux, *Bounds on the propagation radius in power domination* (`arXiv:2510.02211v2`).

## Main declarations

- **Excess & telescoping identities**: `Papers.arxiv_2510_02211.excess`,
  `Papers.arxiv_2510_02211.Iso.excess_image`,
  `Papers.arxiv_2510_02211.IsPowerDominatingSet.one_le_ncard_powerDomSeq_sdiff`,
  `Papers.arxiv_2510_02211.IsPowerDominatingSet.ncard_setClosedNeighborSet_sub_one_le_excess`,
  `Papers.arxiv_2510_02211.IsPowerDominatingSet.excess_add_propagationRadiusOf_eq_natCard`,
  `Papers.arxiv_2510_02211.IsPowerDominatingSet.excess_add_propagationRadiusOf_eq_card`,
  `Papers.arxiv_2510_02211.IsPowerDominatingSet.excess_lt_card`,
  `Papers.arxiv_2510_02211.propagationRadiusOf_eq_card_sub_excess`,
  `Papers.arxiv_2510_02211.excess_eq_card_sub_propagationRadiusOf`.
- **Optimal power dominating sets & maximum excess**:
  `Papers.arxiv_2510_02211.IsOptimalPowerDominatingSet.propagationRadius_eq_card_sub_excess`,
  `Papers.arxiv_2510_02211.IsOptimalPowerDominatingSet.excess_le_of_isMinimumPowerDominatingSet`,
  `Papers.arxiv_2510_02211.isOptimalPowerDominatingSet_iff_forall_excess_le`.
- **Order lower bounds & piecewise upper bound when $\gamma_p \ge 2$ and $\delta \ge 2$**:
  `Papers.arxiv_2510_02211.six_le_card_of_two_le_minDegree_of_two_le_powerDominationNumber`,
  `Papers.arxiv_2510_02211.minDegree_add_three_le_card_of_two_le_powerDominationNumber`,
  `Papers.arxiv_2510_02211.powerDominationNumber_add_max_le_card_of_two_lt_powerDominationNumber`,
  `Papers.arxiv_2510_02211.propagationRadius_le_of_two_le_powerDominationNumber`.

## Source correspondence

- **Remark 5.1** (`Bounds_on_the_propagation_radius_in_power_domination_v2.tex:510–515`):
  `Papers.arxiv_2510_02211.excess`,
  `Papers.arxiv_2510_02211.IsPowerDominatingSet.one_le_ncard_powerDomSeq_sdiff`,
  `Papers.arxiv_2510_02211.IsPowerDominatingSet.excess_add_propagationRadiusOf_eq_card`,
  `Papers.arxiv_2510_02211.propagationRadiusOf_eq_card_sub_excess`,
  `Papers.arxiv_2510_02211.excess_eq_card_sub_propagationRadiusOf`,
  `Papers.arxiv_2510_02211.IsOptimalPowerDominatingSet.propagationRadius_eq_card_sub_excess`,
  `Papers.arxiv_2510_02211.IsOptimalPowerDominatingSet.excess_le_of_isMinimumPowerDominatingSet`,
  `Papers.arxiv_2510_02211.isOptimalPowerDominatingSet_iff_forall_excess_le`.
- **Theorem 5.2** (`Bounds_on_the_propagation_radius_in_power_domination_v2.tex:517–713`):
  `Papers.arxiv_2510_02211.six_le_card_of_two_le_minDegree_of_two_le_powerDominationNumber`,
  `Papers.arxiv_2510_02211.minDegree_add_three_le_card_of_two_le_powerDominationNumber`,
  `Papers.arxiv_2510_02211.powerDominationNumber_add_max_le_card_of_two_lt_powerDominationNumber`,
  `Papers.arxiv_2510_02211.propagationRadius_le_of_two_le_powerDominationNumber`
  (proved for arbitrary finite graphs without requiring `G.Connected`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_02211

open SimpleGraph

/-! ### 1. Excess of a Power Dominating Set and Complement Identity -/

section Excess

variable {V W : Type*}

/-- The **excess** $\epsilon(S)$ of a vertex set `S` in `G`:
$\sum_{i=1}^{\mathrm{rad}_p(G, S)} (|P^i_G(S) \setminus P^{i-1}_G(S)| - 1)$, measuring the total
number of extra vertices monitored beyond one per step across the propagation sequence of `S`. -/
noncomputable def excess (G : SimpleGraph V) (S : Set V) : ℕ :=
  ∑ i ∈ Finset.Icc 1 (propagationRadiusOf G S),
    ((powerDomSeq G S i \ powerDomSeq G S (i - 1)).ncard - 1)

lemma excess_def (G : SimpleGraph V) (S : Set V) :
    excess G S =
      ∑ i ∈ Finset.Icc 1 (propagationRadiusOf G S),
        ((powerDomSeq G S i \ powerDomSeq G S (i - 1)).ncard - 1) := by rfl

lemma Iso.excess_image {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : Set V) :
    excess H (e '' S) = excess G S := by
  rw [excess_def, excess_def, Iso.propagationRadiusOf_image e S]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Iso.image_powerDomSeq e S i, ← Iso.image_powerDomSeq e S (i - 1),
    ← Set.image_sdiff e.injective, Set.ncard_image_of_injective _ e.injective]

/-- The excess of any power dominating set `S` on a finite graph is at least $|N[S]| - 1$
(the step-`1` contribution to $\epsilon(S)$). -/
theorem IsPowerDominatingSet.ncard_setClosedNeighborSet_sub_one_le_excess [Finite V]
    {G : SimpleGraph V} {S : Set V} (hS : IsPowerDominatingSet G S) :
    (G.setClosedNeighborSet S).ncard - 1 ≤ excess G S := by
  rw [excess_def]
  have h1 : 1 ∈ Finset.Icc 1 (propagationRadiusOf G S) :=
    Finset.mem_Icc.mpr ⟨le_rfl, hS.one_le_propagationRadiusOf⟩
  simpa using Finset.single_le_sum
    (f := fun i ↦ (powerDomSeq G S i \ powerDomSeq G S (i - 1)).ncard - 1)
    (fun _ _ ↦ Nat.zero_le _) h1

private lemma sum_ncard_powerDomSeq_sdiff [Finite V] (G : SimpleGraph V) (S : Set V) (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, (powerDomSeq G S i \ powerDomSeq G S (i - 1)).ncard =
      (powerDomSeq G S m).ncard := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]
    exact Set.ncard_sdiff_add_ncard_of_subset (powerDomSeq_step_subset G S m) (Set.toFinite _)

/-- At every propagation step `i ∈ [1, propagationRadiusOf G S]` of a power dominating set `S` on a
nonempty finite graph, at least one new vertex is monitored. -/
theorem IsPowerDominatingSet.one_le_ncard_powerDomSeq_sdiff [Finite V] [Nonempty V]
    {G : SimpleGraph V} {S : Set V} (hS : IsPowerDominatingSet G S) {i : ℕ}
    (hi : i ∈ Finset.Icc 1 (propagationRadiusOf G S)) :
    1 ≤ (powerDomSeq G S i \ powerDomSeq G S (i - 1)).ncard := by
  obtain ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi
  rcases eq_or_lt_of_le hi1 with rfl | hgt
  · have hne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr fun hemp ↦
      not_isEmpty_of_nonempty V ((isPowerDominatingSet_empty_iff G).mp (hemp ▸ hS))
    obtain ⟨u, hu⟩ := hne
    have hpos : 0 < (powerDomSeq G S 1 \ powerDomSeq G S (1 - 1)).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, subset_powerDomSeq_one G S hu, by simp⟩
    omega
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ i by omega)
    simpa [Nat.add_comm 2 j, Nat.add_assoc] using
      hS.one_le_ncard_powerDomSeq_add_one_sdiff (i := j + 1) (by omega) (by omega)

/-- **Telescoping Excess Identity (`Nat.card`)**: for any power dominating set `S` of a nonempty
finite graph `G`, $\epsilon(S) + \mathrm{rad}_p(G, S) = |V(G)|$. -/
theorem IsPowerDominatingSet.excess_add_propagationRadiusOf_eq_natCard [Finite V] [Nonempty V]
    {G : SimpleGraph V} {S : Set V} (hS : IsPowerDominatingSet G S) :
    excess G S + propagationRadiusOf G S = Nat.card V := by
  have hrad : 1 ≤ propagationRadiusOf G S := hS.one_le_propagationRadiusOf
  have hcard_Icc : (Finset.Icc 1 (propagationRadiusOf G S)).card = propagationRadiusOf G S := by
    rw [Nat.card_Icc]; omega
  calc
    excess G S + propagationRadiusOf G S
      = (∑ i ∈ Finset.Icc 1 (propagationRadiusOf G S),
            ((powerDomSeq G S i \ powerDomSeq G S (i - 1)).ncard - 1)) +
          ∑ _i ∈ Finset.Icc 1 (propagationRadiusOf G S), 1 := by
        rw [excess_def, Finset.sum_const, smul_eq_mul, mul_one, hcard_Icc]
    _ = ∑ i ∈ Finset.Icc 1 (propagationRadiusOf G S),
          (powerDomSeq G S i \ powerDomSeq G S (i - 1)).ncard := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have h1 := hS.one_le_ncard_powerDomSeq_sdiff hi
        omega
    _ = (powerDomSeq G S (propagationRadiusOf G S)).ncard :=
        sum_ncard_powerDomSeq_sdiff G S (propagationRadiusOf G S)
    _ = Nat.card V := by rw [hS.powerDomSeq_propagationRadiusOf, Set.ncard_univ]

/-- **Telescoping Excess Identity**: for any power dominating set `S` of a nonempty finite graph
`G`, $\epsilon(S) + \mathrm{rad}_p(G, S) = |V(G)|$. -/
theorem IsPowerDominatingSet.excess_add_propagationRadiusOf_eq_card [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {S : Set V} (hS : IsPowerDominatingSet G S) :
    excess G S + propagationRadiusOf G S = Fintype.card V := by
  simpa [Nat.card_eq_fintype_card] using hS.excess_add_propagationRadiusOf_eq_natCard

/-- On a nonempty finite graph, the excess of any power dominating set is strictly less than
`Fintype.card V`. -/
theorem IsPowerDominatingSet.excess_lt_card [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {S : Set V} (hS : IsPowerDominatingSet G S) :
    excess G S < Fintype.card V := by
  have hsum := hS.excess_add_propagationRadiusOf_eq_card
  have h1 := hS.one_le_propagationRadiusOf; omega

/-- For any power dominating set `S` of a nonempty finite graph `G`,
$\mathrm{rad}_p(G, S) = |V(G)| - \epsilon(S)$. -/
theorem propagationRadiusOf_eq_card_sub_excess [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {S : Set V} (hS : IsPowerDominatingSet G S) :
    propagationRadiusOf G S = Fintype.card V - excess G S := by
  have hsum := hS.excess_add_propagationRadiusOf_eq_card; omega

/-- For any power dominating set `S` of a nonempty finite graph `G`,
$\epsilon(S) = |V(G)| - \mathrm{rad}_p(G, S)$. -/
theorem excess_eq_card_sub_propagationRadiusOf [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {S : Set V} (hS : IsPowerDominatingSet G S) :
    excess G S = Fintype.card V - propagationRadiusOf G S := by
  have hsum := hS.excess_add_propagationRadiusOf_eq_card; omega

/-- For any optimal power dominating set `S` of a nonempty finite graph `G`,
$\mathrm{rad}_p(G) = |V(G)| - \epsilon(S)$. -/
theorem IsOptimalPowerDominatingSet.propagationRadius_eq_card_sub_excess [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {S : Set V} (hS : IsOptimalPowerDominatingSet G S) :
    propagationRadius G = Fintype.card V - excess G S := by
  rw [← hS.2, propagationRadiusOf_eq_card_sub_excess hS.1.1]

/-- An optimal power dominating set maximizes excess among all minimum power dominating sets on a
nonempty finite graph. -/
theorem IsOptimalPowerDominatingSet.excess_le_of_isMinimumPowerDominatingSet [Finite V]
    [Nonempty V] {G : SimpleGraph V} {S S' : Set V} (hS : IsOptimalPowerDominatingSet G S)
    (hS' : IsMinimumPowerDominatingSet G S') :
    excess G S' ≤ excess G S := by
  have hsum := hS.1.1.excess_add_propagationRadiusOf_eq_natCard
  have hsum' := hS'.1.excess_add_propagationRadiusOf_eq_natCard
  have hle := hS.2 ▸ propagationRadius_le_propagationRadiusOf hS'; omega

/-- On a nonempty finite graph, `S` is an optimal power dominating set if and only if `S` is a
minimum power dominating set of maximum excess among all minimum power dominating sets. -/
theorem isOptimalPowerDominatingSet_iff_forall_excess_le [Finite V] [Nonempty V]
    {G : SimpleGraph V} {S : Set V} :
    IsOptimalPowerDominatingSet G S ↔
      IsMinimumPowerDominatingSet G S ∧
        ∀ S' : Set V, IsMinimumPowerDominatingSet G S' → excess G S' ≤ excess G S := by
  refine ⟨fun hS ↦ ⟨hS.1, fun _ hS' ↦ hS.excess_le_of_isMinimumPowerDominatingSet hS'⟩,
    fun ⟨hmin, hmax⟩ ↦ ⟨hmin, le_antisymm ?_ (propagationRadius_le_propagationRadiusOf hmin)⟩⟩
  obtain ⟨S₀, hS₀⟩ := exists_isOptimalPowerDominatingSet G
  have hle := hmax S₀ hS₀.1
  have hsum := hmin.1.excess_add_propagationRadiusOf_eq_natCard
  have hsum₀ := hS₀.1.1.excess_add_propagationRadiusOf_eq_natCard
  rw [← hS₀.2]; omega

end Excess

/-! ### 2. Piecewise Upper Bound When $\gamma_p(G) \ge 2$ and $\delta(G) \ge 2$ -/

section UpperBoundGammaGeTwo

variable {V : Type*} {G : SimpleGraph V}

private lemma nonempty_of_two_le_powerDominationNumber [Finite V]
    (hγ : 2 ≤ powerDominationNumber G) : Nonempty V := by
  rw [← not_isEmpty_iff]; intro hemp
  have h0 : powerDominationNumber G = 0 := (powerDominationNumber_eq_zero_iff G).mpr hemp
  omega

private def IsMaxOptimalPDS (G : SimpleGraph V) (S : Set V) : Prop :=
  IsOptimalPowerDominatingSet G S ∧
    ∀ T : Set V, IsOptimalPowerDominatingSet G T →
      (G.setClosedNeighborSet T).ncard ≤ (G.setClosedNeighborSet S).ncard

private lemma exists_isMaxOptimalPDS [Finite V] (G : SimpleGraph V) :
    ∃ S : Set V, IsMaxOptimalPDS G S := by
  let M : Set ℕ :=
    {k : ℕ | ∃ S : Set V, IsOptimalPowerDominatingSet G S ∧ (G.setClosedNeighborSet S).ncard = k}
  obtain ⟨S₀, hS₀⟩ := exists_isOptimalPowerDominatingSet G
  have hne : M.Nonempty := ⟨(G.setClosedNeighborSet S₀).ncard, S₀, hS₀, rfl⟩
  have hbdd : BddAbove M := ⟨Nat.card V, fun k ⟨T, _, hk⟩ ↦ by
    rw [← hk, ← Set.ncard_univ V]; exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)⟩
  obtain ⟨S, hS, hScard⟩ := Nat.sSup_mem hne hbdd
  exact ⟨S, hS, fun S' hS' ↦ hScard ▸ le_csSup hbdd ⟨S', hS', rfl⟩⟩

private lemma not_ssubset_setClosedNeighborSet_of_max [Finite V] {S S' : Set V}
    (hS : IsMaxOptimalPDS G S) (hcard : S'.ncard ≤ powerDominationNumber G)
    (hssub : G.setClosedNeighborSet S ⊂ G.setClosedNeighborSet S') : False := by
  have hS'pds : IsPowerDominatingSet G S' :=
    isPowerDominatingSet_of_setClosedNeighborSet_subset_powerDomSeq (k := 1) hS.1.1.1
      (by simpa only [powerDomSeq_one] using hssub.subset)
  have hS'min : IsMinimumPowerDominatingSet G S' :=
    ⟨hS'pds, le_antisymm hcard (powerDominationNumber_le_of_isPowerDominatingSet hS'pds)⟩
  have hrad : propagationRadiusOf G S' = propagationRadius G :=
    le_antisymm
      ((propagationRadiusOf_anti_setClosedNeighborSet hS.1.1.1 hssub.subset).trans_eq hS.1.2)
      (propagationRadius_le_propagationRadiusOf hS'min)
  have hlt := Set.ncard_lt_ncard hssub (Set.toFinite _)
  have hle := hS.2 S' ⟨hS'min, hrad⟩
  omega

private def adjPart (G : SimpleGraph V) (S : Set V) : Set V := {u ∈ S | ∃ v ∈ S, G.Adj u v}
private def isoPart (G : SimpleGraph V) (S : Set V) : Set V := {u ∈ S | ∀ v ∈ S, ¬ G.Adj u v}

private lemma adjPart_union_isoPart (G : SimpleGraph V) (S : Set V) :
    adjPart G S ∪ isoPart G S = S := by
  ext u; simp only [Set.mem_union, adjPart, isoPart, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ h.elim (fun h ↦ h.1) fun h ↦ h.1, fun hu ↦ ?_⟩
  by_cases h : ∃ v ∈ S, G.Adj u v
  · exact Or.inl ⟨hu, h⟩
  · push Not at h; exact Or.inr ⟨hu, h⟩

private lemma disjoint_adjPart_isoPart (G : SimpleGraph V) (S : Set V) :
    Disjoint (adjPart G S) (isoPart G S) :=
  Set.disjoint_left.mpr fun _ ⟨_, v, hv, hadj⟩ ⟨_, hall⟩ ↦ hall v hv hadj

private lemma ncard_adjPart_add_ncard_isoPart [Finite V] (G : SimpleGraph V) (S : Set V) :
    (adjPart G S).ncard + (isoPart G S).ncard = S.ncard := by
  rw [← Set.ncard_union_eq (disjoint_adjPart_isoPart G S) (Set.toFinite _) (Set.toFinite _),
    adjPart_union_isoPart G S]

private lemma ncard_adjPart_ne_one (G : SimpleGraph V) (S : Set V) :
    (adjPart G S).ncard ≠ 1 := by
  intro h1; obtain ⟨u, hu_eq⟩ := Set.ncard_eq_one.mp h1
  obtain ⟨huS, v, hvS, huv⟩ : u ∈ adjPart G S := hu_eq ▸ Set.mem_singleton u
  have hv : v ∈ adjPart G S := ⟨hvS, u, huS, huv.symm⟩
  exact G.ne_of_adj huv (Set.mem_singleton_iff.mp (hu_eq ▸ hv)).symm

private lemma ncard_setClosedNeighborSet_eq_add_ext [Finite V] (G : SimpleGraph V) (S : Set V) :
    (G.setClosedNeighborSet S).ncard = S.ncard + (G.setNeighborSet S \ S).ncard := by
  have heq : G.setClosedNeighborSet S = S ∪ (G.setNeighborSet S \ S) := by
    rw [setClosedNeighborSet_def]; ext x; simp only [Set.mem_union, Set.mem_sdiff]; tauto
  rw [heq, Set.ncard_union_eq disjoint_sdiff_self_right (Set.toFinite _) (Set.toFinite _)]

private lemma two_le_ncard_externalPrivateNeighbors_of_mem_adjPart [Finite V]
    {S : Set V} (hS : IsMinimumPowerDominatingSet G S) {u : V} (hu : u ∈ adjPart G S) :
    2 ≤ (externalPrivateNeighbors G S u).ncard := by
  by_contra hlt
  have hle1 : (externalPrivateNeighbors G S u).ncard ≤ 1 := by omega
  obtain ⟨huS, v₀, hv₀S, huv₀⟩ := hu
  set S' : Set V := S \ {u}
  let B : Set V := G.setClosedNeighborSet S'
  have huB : u ∈ B := (G.mem_setClosedNeighborSet S' u).mpr
    (Or.inr ⟨v₀, ⟨hv₀S, (G.ne_of_adj huv₀).symm⟩, huv₀.symm⟩)
  have hsdiff : G.setClosedNeighborSet S \ B ⊆ externalPrivateNeighbors G S u := by
    rintro x ⟨hx, hx_notB⟩
    have hx_notS : x ∉ S := fun hxS ↦ by
      by_cases hxu : x = u
      · exact hx_notB (hxu ▸ huB)
      · exact hx_notB ((G.mem_setClosedNeighborSet S' x).mpr (Or.inl ⟨hxS, hxu⟩))
    obtain ⟨w, hwS, hwx⟩ := ((G.mem_setClosedNeighborSet S x).mp hx).resolve_left hx_notS
    have hwu : w = u := by
      by_contra hne
      exact hx_notB ((G.mem_setClosedNeighborSet S' x).mpr (Or.inr ⟨w, ⟨hwS, hne⟩, hwx⟩))
    subst hwu
    exact ⟨⟨huS, hwx, fun z hzS hzu hzx ↦
      hx_notB ((G.mem_setClosedNeighborSet S' x).mpr (Or.inr ⟨z, ⟨hzS, hzu⟩, hzx⟩))⟩, hx_notS⟩
  have hsub2 : G.setClosedNeighborSet S ⊆ powerDomSeq G S' 2 := by
    rw [powerDomSeq_add_one_of_pos G S' le_rfl, powerDomSeq_one]
    intro x hx; by_cases hxB : x ∈ B
    · exact Or.inl hxB
    · have hx_priv := hsdiff ⟨hx, hxB⟩
      refine Or.inr ⟨u, huB, hxB, hx_priv.1.2.1, fun z huz hzB ↦ ?_⟩
      have hz_in := (G.mem_setClosedNeighborSet S z).mpr (Or.inr ⟨u, huS, huz⟩)
      exact (Set.ncard_le_one_iff (Set.toFinite _)).mp hle1 (hsdiff ⟨hz_in, hzB⟩) hx_priv
  have hle : powerDominationNumber G ≤ (S \ {u}).ncard :=
    powerDominationNumber_le_of_isPowerDominatingSet
      (isPowerDominatingSet_of_setClosedNeighborSet_subset_powerDomSeq hS.1 hsub2)
  have hcard := Set.ncard_sdiff_singleton_add_one huS (Set.toFinite _)
  have hScard := hS.2
  omega

private noncomputable def chosenPair (G : SimpleGraph V) (S : Set V) (u : V) : Set V := by
  classical exact
    if h : ∃ T : Set V, T ⊆ externalPrivateNeighbors G S u ∧ T.ncard = 2 then h.choose else ∅

private noncomputable def chosenSingle (G : SimpleGraph V) (S : Set V) (u : V) : V := by
  classical exact if h : (externalPrivateNeighbors G S u).Nonempty then h.some else u

private noncomputable def tcSet (G : SimpleGraph V) (S : Set V) : Set V :=
  ⋃ u ∈ adjPart G S, chosenPair G S u
private noncomputable def tiSet (G : SimpleGraph V) (S : Set V) : Set V :=
  chosenSingle G S '' isoPart G S
private noncomputable def trSet (G : SimpleGraph V) (S : Set V) : Set V :=
  (G.setNeighborSet S \ S) \ (tcSet G S ∪ tiSet G S)

private lemma chosenPair_subset_and_ncard [Finite V] {S : Set V}
    (hS : IsMinimumPowerDominatingSet G S) {u : V} (hu : u ∈ adjPart G S) :
    chosenPair G S u ⊆ externalPrivateNeighbors G S u ∧ (chosenPair G S u).ncard = 2 := by
  have h2 := two_le_ncard_externalPrivateNeighbors_of_mem_adjPart hS hu
  obtain ⟨x, y, hx, hy, hxy⟩ :=
    (Set.one_lt_ncard_iff (s := externalPrivateNeighbors G S u) (Set.toFinite _)).mp (by omega)
  have hex : ∃ T : Set V, T ⊆ externalPrivateNeighbors G S u ∧ T.ncard = 2 :=
    ⟨{x, y}, Set.pair_subset hx hy, Set.ncard_pair hxy⟩
  simpa only [chosenPair, hex, ↓reduceDIte] using hex.choose_spec

private lemma tcSet_subset_ext [Finite V] {S : Set V} (hS : IsMinimumPowerDominatingSet G S) :
    tcSet G S ⊆ G.setNeighborSet S \ S :=
  Set.iUnion₂_subset fun u hu ↦
    (chosenPair_subset_and_ncard hS hu).1.trans
      (externalPrivateNeighbors_subset_setNeighborSet_sdiff G S u)

private lemma ncard_tcSet [Finite V] {S : Set V} (hS : IsMinimumPowerDominatingSet G S) :
    (tcSet G S).ncard = 2 * (adjPart G S).ncard := by
  classical
  let A : Finset V := (Set.toFinite (adjPart G S)).toFinset
  let F : V → Finset V := fun u ↦ (Set.toFinite (chosenPair G S u)).toFinset
  have hcoe : (A.biUnion F : Set V) = tcSet G S := by ext z; simp [A, F, tcSet]
  have hdisj : (A : Set V).PairwiseDisjoint F := by
    intro u₁ hu₁ u₂ hu₂ hne; change Disjoint (F u₁) (F u₂); rw [← Finset.disjoint_coe]
    have hp₁ : (F u₁ : Set V) ⊆ externalPrivateNeighbors G S u₁ := by
      simpa [F] using (chosenPair_subset_and_ncard hS (by simpa [A] using hu₁)).1
    have hp₂ : (F u₂ : Set V) ⊆ externalPrivateNeighbors G S u₂ := by
      simpa [F] using (chosenPair_subset_and_ncard hS (by simpa [A] using hu₂)).1
    exact (disjoint_externalPrivateNeighbors hne).mono hp₁ hp₂
  rw [← hcoe, Set.ncard_coe_finset, Finset.card_biUnion hdisj]
  have hsum : ∑ u ∈ A, (F u).card = ∑ _u ∈ A, 2 := Finset.sum_congr rfl fun u hu ↦ by
    rw [← Set.ncard_coe_finset]
    simpa [F] using (chosenPair_subset_and_ncard hS (by simpa [A] using hu)).2
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 1; rw [← Set.ncard_coe_finset]; simp [A]

private lemma eq_of_mem_tcSet_of_adj [Finite V] {S : Set V}
    (hS : IsMinimumPowerDominatingSet G S) {u y w : V}
    (huS : u ∈ S) (huy : G.Adj u y) (hw : w ∈ adjPart G S) (hyw : y ∈ chosenPair G S w) :
    u = w := by
  by_contra huw; exact ((chosenPair_subset_and_ncard hS hw).1 hyw).1.2.2 u huS huw huy

private lemma clique_subset_setClosedNeighborSet {S S' : Set V} {s₀ : V} (hs₀S : s₀ ∈ S)
    (hs₀S' : s₀ ∈ S') (hclique : ∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁ ≠ w₂ → G.Adj w₁ w₂)
    (hadj_tr : ∀ w ∈ S, ∀ r ∈ trSet G S, G.Adj w r) :
    S ⊆ G.setClosedNeighborSet S' ∧ trSet G S ⊆ G.setClosedNeighborSet S' := by
  refine ⟨fun v hv ↦ ?_, fun r hr ↦
    (G.mem_setClosedNeighborSet S' r).mpr (Or.inr ⟨s₀, hs₀S', hadj_tr s₀ hs₀S r hr⟩)⟩
  by_cases hvs : v = s₀
  · exact hvs ▸ (G.mem_setClosedNeighborSet S' s₀).mpr (Or.inl hs₀S')
  · exact (G.mem_setClosedNeighborSet S' v).mpr
      (Or.inr ⟨s₀, hs₀S', hclique s₀ hs₀S v hv (Ne.symm hvs)⟩)

private lemma mem_zeroForcingStep_of_pair_neighbor {S B : Set V} {w a b : V}
    (hwB : w ∈ B) (hS_B : S ⊆ B) (hTr_B : trSet G S ⊆ B) (haB : a ∈ B) (hw_adj : G.Adj w b)
    (hNw : G.neighborSet w = (S \ {w}) ∪ {a, b} ∪ trSet G S) :
    b ∈ G.zeroForcingStep B := by
  by_cases hbB : b ∈ B
  · exact Or.inl hbB
  · refine Or.inr ⟨w, hwB, hbB, hw_adj, fun t hwt htB ↦ ?_⟩
    have ht_mem : t ∈ (S \ {w}) ∪ {a, b} ∪ trSet G S := hNw ▸ (hwt : t ∈ G.neighborSet w)
    rcases ht_mem with (htS | (rfl | rfl)) | htTr
    · exact absurd (hS_B htS.1) htB
    · exact absurd haB htB
    · rfl
    · exact absurd (hTr_B htTr) htB

section OptimalPartition

variable [Fintype V] [DecidableRel G.Adj] {S : Set V}

private lemma externalPrivateNeighbors_nonempty_of_mem_isoPart
    (hδ : 2 ≤ G.minDegree) (hS : IsMaxOptimalPDS G S) {u : V} (hu : u ∈ isoPart G S) :
    (externalPrivateNeighbors G S u).Nonempty := by
  classical
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hNu_sub : ∀ y ∈ G.neighborSet u, y ∈ G.setClosedNeighborSet (S \ {u}) := fun y huy ↦ by
    have hyS : y ∉ S := fun hy ↦ hu.2 y hy huy
    have hex : ∃ w ∈ S, w ≠ u ∧ G.Adj w y := by
      by_contra! hall; exact Set.notMem_empty y (hemp ▸ ⟨⟨hu.1, huy, hall⟩, hyS⟩)
    obtain ⟨w, hwS, hwu, hwy⟩ := hex
    exact (G.mem_setClosedNeighborSet _ y).mpr (Or.inr ⟨w, ⟨hwS, hwu⟩, hwy⟩)
  have hdiff_sub : G.setClosedNeighborSet S \ {u} ⊆ G.setClosedNeighborSet (S \ {u}) := by
    rintro x ⟨hx, hxu⟩
    have hne : x ≠ u := Set.mem_singleton_iff.not.mp hxu
    rcases (G.mem_setClosedNeighborSet S x).mp hx with hxS | ⟨v, hvS, hvx⟩
    · exact (G.mem_setClosedNeighborSet _ x).mpr (Or.inl ⟨hxS, hne⟩)
    · exact if hvu : v = u then hNu_sub x (hvu ▸ hvx)
      else (G.mem_setClosedNeighborSet _ x).mpr (Or.inr ⟨v, ⟨hvS, hvu⟩, hvx⟩)
  by_cases hz : ∃ z ∉ G.setClosedNeighborSet S, (G.neighborSet z ∩ G.neighborSet u).Nonempty
  · obtain ⟨z, hz_not, y, hzy, huy⟩ := hz
    set S' : Set V := insert y (S \ {u})
    have hyS' : y ∉ S \ {u} := fun hy ↦ hu.2 y hy.1 huy
    have hS'card : S'.ncard ≤ powerDominationNumber G := by
      have h1 : S'.ncard = (S \ {u}).ncard + 1 :=
        Set.ncard_insert_of_notMem hyS' (Set.toFinite _)
      have h2 := Set.ncard_sdiff_singleton_add_one hu.1 (Set.toFinite _)
      have h3 := hS.1.1.2; omega
    have hsub : G.setClosedNeighborSet S ⊆ G.setClosedNeighborSet S' := fun x hx ↦ by
      by_cases hxu : x = u
      · exact hxu ▸ (G.mem_setClosedNeighborSet S' u).mpr
          (Or.inr ⟨y, Set.mem_insert _ _, huy.symm⟩)
      · rcases (G.mem_setClosedNeighborSet _ x).mp (hdiff_sub ⟨hx, hxu⟩) with hx1 | ⟨w, hw1, hwx⟩
        · exact (G.mem_setClosedNeighborSet S' x).mpr (Or.inl (Set.mem_insert_of_mem y hx1))
        · exact (G.mem_setClosedNeighborSet S' x).mpr
            (Or.inr ⟨w, Set.mem_insert_of_mem y hw1, hwx⟩)
    have hz_in := (G.mem_setClosedNeighborSet S' z).mpr (Or.inr ⟨y, Set.mem_insert _ _, hzy.symm⟩)
    exact not_ssubset_setClosedNeighborSet_of_max hS hS'card
      (hsub.ssubset_of_ne fun heq ↦ hz_not (heq ▸ hz_in))
  · push Not at hz
    have hdeg : 2 ≤ (G.neighborSet u).ncard := by
      rw [G.ncard_neighborSet]; exact hδ.trans (G.minDegree_le_degree u)
    obtain ⟨y, huy⟩ := (Set.ncard_pos (s := G.neighborSet u) (Set.toFinite _)).mp (by omega)
    set S' : Set V := S \ {u}
    let B : Set V := G.setClosedNeighborSet S'
    have hu_notB : u ∉ B := by
      rw [mem_setClosedNeighborSet]
      exact fun h ↦ h.elim (fun ⟨_, hne⟩ ↦ hne rfl) fun ⟨v, ⟨hvS, _⟩, hvu⟩ ↦ hu.2 v hvS hvu.symm
    have hzf : G.ZeroForces B y u := ⟨hNu_sub y huy, hu_notB, huy.symm, fun z hyz hz_notB ↦ by
      by_cases hzS : z ∈ G.setClosedNeighborSet S
      · by_contra hzu; exact hz_notB (hdiff_sub ⟨hzS, hzu⟩)
      · exact False.elim (Set.notMem_empty y (hz z hzS ▸ ⟨hyz.symm, huy⟩))⟩
    have hsub2 : G.setClosedNeighborSet S ⊆ powerDomSeq G S' 2 := by
      rw [powerDomSeq_add_one_of_pos G S' le_rfl, powerDomSeq_one]
      exact fun x hx ↦ if hxu : x = u then hxu ▸ Or.inr ⟨y, hzf⟩ else Or.inl (hdiff_sub ⟨hx, hxu⟩)
    have hle : powerDominationNumber G ≤ (S \ {u}).ncard :=
      powerDominationNumber_le_of_isPowerDominatingSet
        (isPowerDominatingSet_of_setClosedNeighborSet_subset_powerDomSeq hS.1.1.1 hsub2)
    have hcard := Set.ncard_sdiff_singleton_add_one hu.1 (Set.toFinite _)
    have hScard := hS.1.1.2; omega

private lemma chosenSingle_mem (hδ : 2 ≤ G.minDegree) (hS : IsMaxOptimalPDS G S)
    {u : V} (hu : u ∈ isoPart G S) :
    chosenSingle G S u ∈ externalPrivateNeighbors G S u := by
  have hne := externalPrivateNeighbors_nonempty_of_mem_isoPart hδ hS hu
  simpa only [chosenSingle, hne, ↓reduceDIte] using hne.some_mem

private lemma tiSet_subset_ext (hδ : 2 ≤ G.minDegree) (hS : IsMaxOptimalPDS G S) :
    tiSet G S ⊆ G.setNeighborSet S \ S := by
  rintro _ ⟨u, hu, rfl⟩
  exact externalPrivateNeighbors_subset_setNeighborSet_sdiff G S u (chosenSingle_mem hδ hS hu)

private lemma setClosedNeighborSet_eq_parts (hδ : 2 ≤ G.minDegree) (hS : IsMaxOptimalPDS G S) :
    G.setClosedNeighborSet S = S ∪ tcSet G S ∪ tiSet G S ∪ trSet G S := by
  ext x; simp only [setClosedNeighborSet_def, trSet, Set.mem_union, Set.mem_sdiff]
  have htc : x ∈ tcSet G S → x ∈ G.setNeighborSet S ∧ x ∉ S := fun h ↦ tcSet_subset_ext hS.1.1 h
  have hti : x ∈ tiSet G S → x ∈ G.setNeighborSet S ∧ x ∉ S := fun h ↦ tiSet_subset_ext hδ hS h
  tauto

private lemma disjoint_tcSet_tiSet (hδ : 2 ≤ G.minDegree) (hS : IsMaxOptimalPDS G S) :
    Disjoint (tcSet G S) (tiSet G S) := by
  refine Set.disjoint_left.mpr fun z hzc hzi ↦ ?_
  obtain ⟨u, hu, hzu⟩ := Set.mem_iUnion₂.mp hzc
  obtain ⟨w, hw, rfl⟩ := hzi
  have hne : u ≠ w := fun heq ↦ Set.disjoint_left.mp (disjoint_adjPart_isoPart G S) hu (heq ▸ hw)
  exact Set.disjoint_left.mp (disjoint_externalPrivateNeighbors hne)
    ((chosenPair_subset_and_ncard hS.1.1 hu).1 hzu) (chosenSingle_mem hδ hS hw)

private lemma ncard_tiSet (hδ : 2 ≤ G.minDegree) (hS : IsMaxOptimalPDS G S) :
    (tiSet G S).ncard = (isoPart G S).ncard := by
  refine Set.InjOn.ncard_image fun u₁ hu₁ u₂ hu₂ heq ↦ ?_
  by_contra hne
  exact Set.disjoint_left.mp (disjoint_externalPrivateNeighbors hne)
    (chosenSingle_mem hδ hS hu₁) (heq ▸ chosenSingle_mem hδ hS hu₂)

private lemma ncard_setClosedNeighborSet_eq_sum (hδ : 2 ≤ G.minDegree) (hS : IsMaxOptimalPDS G S) :
    (G.setClosedNeighborSet S).ncard =
        powerDominationNumber G + 2 * (adjPart G S).ncard +
          (isoPart G S).ncard + (trSet G S).ncard ∧
      (adjPart G S).ncard + (isoPart G S).ncard = powerDominationNumber G := by
  have hsub := Set.union_subset (tcSet_subset_ext hS.1.1) (tiSet_subset_ext hδ hS)
  have hdiff := Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite _)
  have hunion := Set.ncard_union_eq (disjoint_tcSet_tiSet hδ hS) (Set.toFinite _) (Set.toFinite _)
  rw [ncard_tcSet hS.1.1, ncard_tiSet hδ hS] at hunion
  change (trSet G S).ncard + (tcSet G S ∪ tiSet G S).ncard = (G.setNeighborSet S \ S).ncard at hdiff
  have hclosed := ncard_setClosedNeighborSet_eq_add_ext G S
  have hpart := ncard_adjPart_add_ncard_isoPart G S
  have hScard := hS.1.1.2
  exact ⟨by omega, by omega⟩

private lemma eq_of_mem_tiSet_of_adj (hδ : 2 ≤ G.minDegree) (hS : IsMaxOptimalPDS G S) {u w : V}
    (huS : u ∈ S) (hw : w ∈ isoPart G S) (huy : G.Adj u (chosenSingle G S w)) : u = w := by
  by_contra huw; exact (chosenSingle_mem hδ hS hw).1.2.2 u huS huw huy

private lemma neighborSet_eq_of_mem_isoPart (hδ : 2 ≤ G.minDegree) (hS : IsMaxOptimalPDS G S)
    {u : V} (hu : u ∈ isoPart G S) :
    G.neighborSet u = insert (chosenSingle G S u) (G.neighborSet u ∩ trSet G S) ∧
      G.minDegree ≤ (G.neighborSet u ∩ trSet G S).ncard + 1 ∧
      (G.neighborSet u ∩ trSet G S).ncard ≤ (trSet G S).ncard := by
  have htu_priv := chosenSingle_mem hδ hS hu
  have htu_not_tr : chosenSingle G S u ∉ G.neighborSet u ∩ trSet G S :=
    fun ⟨_, _, hnot⟩ ↦ hnot (Or.inr ⟨u, hu, rfl⟩)
  have heq : G.neighborSet u = insert (chosenSingle G S u) (G.neighborSet u ∩ trSet G S) := by
    ext y; simp only [Set.mem_insert_iff, Set.mem_inter_iff, mem_neighborSet]
    refine ⟨fun huy ↦ ?_, fun h ↦ h.elim (fun hy ↦ hy ▸ htu_priv.1.2.1) fun hy ↦ hy.1⟩
    have hy_ext : y ∈ G.setNeighborSet S \ S :=
      ⟨(G.mem_setNeighborSet S y).mpr ⟨u, hu.1, huy⟩, fun hyS ↦ hu.2 y hyS huy⟩
    by_cases hy_tc : y ∈ tcSet G S
    · obtain ⟨w, hw, hyw⟩ := Set.mem_iUnion₂.mp hy_tc
      exact absurd (eq_of_mem_tcSet_of_adj hS.1.1 hu.1 huy hw hyw ▸ hu)
        (Set.disjoint_left.mp (disjoint_adjPart_isoPart G S) hw)
    · by_cases hy_ti : y ∈ tiSet G S
      · obtain ⟨w, hw, rfl⟩ := hy_ti
        exact Or.inl (congrArg (chosenSingle G S) (eq_of_mem_tiSet_of_adj hδ hS hu.1 hw huy).symm)
      · exact Or.inr ⟨huy, hy_ext, fun h ↦ h.elim hy_tc hy_ti⟩
  have hdeg : G.degree u = (G.neighborSet u ∩ trSet G S).ncard + 1 := by
    conv_lhs => rw [← G.ncard_neighborSet, heq]
    exact Set.ncard_insert_of_notMem htu_not_tr (Set.toFinite _)
  exact ⟨heq, hdeg ▸ G.minDegree_le_degree u,
    Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)⟩

private lemma neighborSet_eq_of_mem_adjPart (hδ : 2 ≤ G.minDegree) (hS : IsMaxOptimalPDS G S)
    {u : V} (hu : u ∈ adjPart G S) :
    G.neighborSet u =
        (G.neighborSet u ∩ (S \ {u})) ∪ chosenPair G S u ∪ (G.neighborSet u ∩ trSet G S) ∧
      G.degree u =
        (G.neighborSet u ∩ (S \ {u})).ncard + 2 + (G.neighborSet u ∩ trSet G S).ncard := by
  obtain ⟨hp_sub, hp_card⟩ := chosenPair_subset_and_ncard hS.1.1 hu
  have hp_tc : chosenPair G S u ⊆ tcSet G S :=
    Set.subset_iUnion₂ (s := fun v _ ↦ chosenPair G S v) u hu
  have heq : G.neighborSet u =
      (G.neighborSet u ∩ (S \ {u})) ∪ chosenPair G S u ∪ (G.neighborSet u ∩ trSet G S) := by
    ext y; simp only [Set.mem_union, Set.mem_inter_iff, mem_neighborSet, Set.mem_sdiff,
      Set.mem_singleton_iff]
    refine ⟨fun huy ↦ ?_, fun h ↦
      h.elim (fun h ↦ h.elim (fun hy ↦ hy.1) fun hyp ↦ (hp_sub hyp).1.2.1) fun hy ↦ hy.1⟩
    by_cases hyS : y ∈ S
    · exact Or.inl (Or.inl ⟨huy, hyS, (G.ne_of_adj huy).symm⟩)
    · have hy_ext : y ∈ G.setNeighborSet S \ S :=
        ⟨(G.mem_setNeighborSet S y).mpr ⟨u, hu.1, huy⟩, hyS⟩
      by_cases hy_tc : y ∈ tcSet G S
      · obtain ⟨w, hw, hyw⟩ := Set.mem_iUnion₂.mp hy_tc
        exact Or.inl (Or.inr (eq_of_mem_tcSet_of_adj hS.1.1 hu.1 huy hw hyw ▸ hyw))
      · by_cases hy_ti : y ∈ tiSet G S
        · obtain ⟨w, hw, rfl⟩ := hy_ti
          exact absurd (eq_of_mem_tiSet_of_adj hδ hS hu.1 hw huy ▸ hw)
            (Set.disjoint_left.mp (disjoint_adjPart_isoPart G S) hu)
        · exact Or.inr ⟨huy, hy_ext, fun h ↦ h.elim hy_tc hy_ti⟩
  have hd1 : Disjoint (G.neighborSet u ∩ (S \ {u})) (chosenPair G S u) :=
    Set.disjoint_left.mpr fun _ ⟨_, hxS, _⟩ hxp ↦ (hp_sub hxp).2 hxS
  have hd2 : Disjoint ((G.neighborSet u ∩ (S \ {u})) ∪ chosenPair G S u)
      (G.neighborSet u ∩ trSet G S) :=
    Set.disjoint_left.mpr fun _ hx ⟨_, ⟨_, hxnotS⟩, hxnot_t⟩ ↦
      hx.elim (fun ⟨_, hxS, _⟩ ↦ hxnotS hxS) fun hxp ↦ hxnot_t (Or.inl (hp_tc hxp))
  refine ⟨heq, ?_⟩
  conv_lhs => rw [← G.ncard_neighborSet, heq]
  rw [Set.ncard_union_eq hd2 (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq hd1 (Set.toFinite _) (Set.toFinite _), hp_card]

private lemma tiSet_subset_zeroForcingStep {B : Set V} (hδ : 2 ≤ G.minDegree)
    (hS : IsMaxOptimalPDS G S) (hSi : isoPart G S ⊆ B) (hTr : trSet G S ⊆ B) :
    tiSet G S ⊆ G.zeroForcingStep B := by
  rintro _ ⟨u, hu, rfl⟩
  by_cases hxB : chosenSingle G S u ∈ B
  · exact Or.inl hxB
  · obtain ⟨hNu, _, _⟩ := neighborSet_eq_of_mem_isoPart hδ hS hu
    refine Or.inr ⟨u, hSi hu, hxB, (chosenSingle_mem hδ hS hu).1.2.1, fun z huz hzB ↦ ?_⟩
    have hz_mem : z ∈ insert (chosenSingle G S u) (G.neighborSet u ∩ trSet G S) :=
      hNu ▸ (huz : z ∈ G.neighborSet u)
    exact hz_mem.resolve_right fun ⟨_, hzTr⟩ ↦ hzB (hTr hzTr)

private lemma isPowerDominatingSet_adjPart_union_trSet (hδ : 2 ≤ G.minDegree)
    (hS : IsMaxOptimalPDS G S) :
    IsPowerDominatingSet G (adjPart G S ∪ trSet G S) := by
  set S' : Set V := adjPart G S ∪ trSet G S
  let B : Set V := G.setClosedNeighborSet S'
  have hSc_sub : adjPart G S ⊆ B :=
    fun _ hx ↦ (G.mem_setClosedNeighborSet S' _).mpr (Or.inl (Or.inl hx))
  have hTr_sub : trSet G S ⊆ B :=
    fun _ hx ↦ (G.mem_setClosedNeighborSet S' _).mpr (Or.inl (Or.inr hx))
  have hSi_sub : isoPart G S ⊆ B := fun u hu ↦ by
    have hge := (neighborSet_eq_of_mem_isoPart hδ hS hu).2.1
    obtain ⟨r, hur, hrTr⟩ := (Set.ncard_pos (s := G.neighborSet u ∩ trSet G S)
      (Set.toFinite _)).mp (by omega)
    exact (G.mem_setClosedNeighborSet S' u).mpr (Or.inr ⟨r, Or.inr hrTr, hur.symm⟩)
  have hTc_sub : tcSet G S ⊆ B := fun z hz ↦ by
    obtain ⟨w, hw, hzw⟩ := Set.mem_iUnion₂.mp hz
    exact (G.mem_setClosedNeighborSet S' z).mpr
      (Or.inr ⟨w, Or.inl hw, ((chosenPair_subset_and_ncard hS.1.1 hw).1 hzw).1.2.1⟩)
  have hS_sub : S ⊆ B := adjPart_union_isoPart G S ▸ Set.union_subset hSc_sub hSi_sub
  have hsub2 : G.setClosedNeighborSet S ⊆ powerDomSeq G S' 2 := by
    rw [setClosedNeighborSet_eq_parts hδ hS,
      powerDomSeq_add_one_of_pos G S' le_rfl, powerDomSeq_one]
    exact Set.union_subset (Set.union_subset
      (Set.union_subset (hS_sub.trans (G.subset_zeroForcingStep B))
        (hTc_sub.trans (G.subset_zeroForcingStep B)))
      (tiSet_subset_zeroForcingStep hδ hS hSi_sub hTr_sub))
      (hTr_sub.trans (G.subset_zeroForcingStep B))
  exact isPowerDominatingSet_of_setClosedNeighborSet_subset_powerDomSeq hS.1.1.1 hsub2

private lemma ncard_isoPart_le_ncard_trSet (hδ : 2 ≤ G.minDegree) (hS : IsMaxOptimalPDS G S) :
    (isoPart G S).ncard ≤ (trSet G S).ncard := by
  have hpds := isPowerDominatingSet_adjPart_union_trSet hδ hS
  have hdisj : Disjoint (adjPart G S) (trSet G S) :=
    Set.disjoint_left.mpr fun _ hx ⟨⟨_, hxnotS⟩, _⟩ ↦ hxnotS hx.1
  have hle := powerDominationNumber_le_of_isPowerDominatingSet hpds
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)] at hle
  have hpart := ncard_adjPart_add_ncard_isoPart G S
  have hScard := hS.1.1.2; omega

private lemma three_mul_le_ncard_and_excess (hδ : 2 ≤ G.minDegree) (hS : IsMaxOptimalPDS G S) :
    3 * powerDominationNumber G ≤ (G.setClosedNeighborSet S).ncard ∧
      3 * powerDominationNumber G - 1 ≤ excess G S := by
  obtain ⟨hsum, hpart⟩ := ncard_setClosedNeighborSet_eq_sum hδ hS
  have hle := ncard_isoPart_le_ncard_trSet hδ hS
  have hex := hS.1.1.1.ncard_setClosedNeighborSet_sub_one_le_excess
  omega

private lemma isoPart_eq_empty_of_lt (hδ : 2 ≤ G.minDegree) (hS : IsMaxOptimalPDS G S)
    (hγ : 2 < powerDominationNumber G)
    (hlt : excess G S < 2 * powerDominationNumber G + G.minDegree - 1) :
    isoPart G S = ∅ := by
  obtain ⟨hsum, hpart⟩ := ncard_setClosedNeighborSet_eq_sum hδ hS
  have hne1 := ncard_adjPart_ne_one G S
  have hex := hS.1.1.1.ncard_setClosedNeighborSet_sub_one_le_excess
  have hSc_Tr_lt : (adjPart G S).ncard + (trSet G S).ncard < G.minDegree := by omega
  by_contra hSi_ne
  obtain ⟨u, hu⟩ := Set.nonempty_iff_ne_empty.mpr hSi_ne
  obtain ⟨_, hmin_u, hsub_u⟩ := neighborSet_eq_of_mem_isoPart hδ hS hu
  have hSc_emp : adjPart G S = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp (by omega)
  have hTc_emp : tcSet G S = ∅ := by simp [tcSet, hSc_emp]
  have hSi_eq : isoPart G S = S := by
    have h := adjPart_union_isoPart G S; rwa [hSc_emp, Set.empty_union] at h
  have hall_adj : ∀ w ∈ S, trSet G S ⊆ G.neighborSet w := fun w hw ↦ by
    obtain ⟨_, hmin_w, hsub_w⟩ := neighborSet_eq_of_mem_isoPart hδ hS (hSi_eq.symm ▸ hw)
    have heq_inter : G.neighborSet w ∩ trSet G S = trSet G S :=
      Set.eq_of_subset_of_ncard_le Set.inter_subset_right (by omega) (Set.toFinite _)
    exact fun r hr ↦ (heq_inter ▸ hr).1
  obtain ⟨v, hv⟩ := (Set.ncard_pos (s := trSet G S) (Set.toFinite _)).mp (by omega)
  set S' : Set V := {u, v}
  let B : Set V := G.setClosedNeighborSet S'
  have hS_sub_B : S ⊆ B := fun w hw ↦
    (G.mem_setClosedNeighborSet S' w).mpr (Or.inr ⟨v, Or.inr rfl, (hall_adj w hw hv).symm⟩)
  have hTr_sub_B : trSet G S ⊆ B := fun r hr ↦
    (G.mem_setClosedNeighborSet S' r).mpr (Or.inr ⟨u, Or.inl rfl, hall_adj u hu.1 hr⟩)
  have hsub2 : G.setClosedNeighborSet S ⊆ powerDomSeq G S' 2 := by
    rw [setClosedNeighborSet_eq_parts hδ hS, hTc_emp, Set.union_empty,
      powerDomSeq_add_one_of_pos G S' le_rfl, powerDomSeq_one]
    exact Set.union_subset (Set.union_subset (hS_sub_B.trans (G.subset_zeroForcingStep B))
      (tiSet_subset_zeroForcingStep hδ hS (by rwa [hSi_eq]) hTr_sub_B))
      (hTr_sub_B.trans (G.subset_zeroForcingStep B))
  have hle_pds : powerDominationNumber G ≤ ({u, v} : Set V).ncard :=
    powerDominationNumber_le_of_isPowerDominatingSet
      (isPowerDominatingSet_of_setClosedNeighborSet_subset_powerDomSeq hS.1.1.1 hsub2)
  have hcard_le : ({u, v} : Set V).ncard ≤ 2 := (Set.ncard_insert_le u {v}).trans_eq (by simp)
  omega

private lemma clique_and_trSet_of_lt (hδ : 2 ≤ G.minDegree) (hS : IsMaxOptimalPDS G S)
    (hγ : 2 < powerDominationNumber G)
    (hlt : excess G S < 2 * powerDominationNumber G + G.minDegree - 1) :
    adjPart G S = S ∧ tiSet G S = ∅ ∧
      (trSet G S).ncard + powerDominationNumber G + 1 = G.minDegree ∧
      (∀ w ∈ S, G.neighborSet w = (S \ {w}) ∪ chosenPair G S w ∪ trSet G S) ∧
      (∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁ ≠ w₂ → G.Adj w₁ w₂) ∧
      (∀ w ∈ S, ∀ r ∈ trSet G S, G.Adj w r) := by
  have hSi_emp := isoPart_eq_empty_of_lt hδ hS hγ hlt
  have hSc_eq : adjPart G S = S := by
    have h := adjPart_union_isoPart G S; rwa [hSi_emp, Set.union_empty] at h
  have hTi_emp : tiSet G S = ∅ := by simp [tiSet, hSi_emp]
  obtain ⟨hsum, _⟩ := ncard_setClosedNeighborSet_eq_sum hδ hS
  rw [hSc_eq, hSi_emp, Set.ncard_empty] at hsum
  have hex := hS.1.1.1.ncard_setClosedNeighborSet_sub_one_le_excess
  have hScard := hS.1.1.2
  have hTr_ub : powerDominationNumber G + (trSet G S).ncard < G.minDegree := by omega
  obtain ⟨u₀, hu₀S⟩ := (Set.ncard_pos (s := S) (Set.toFinite _)).mp (by omega)
  have hall : ∀ w ∈ S, G.neighborSet w ∩ (S \ {w}) = S \ {w} ∧
      G.neighborSet w ∩ trSet G S = trSet G S ∧
      (trSet G S).ncard + powerDominationNumber G + 1 = G.minDegree := fun w hwS ↦ by
    obtain ⟨_, hdeg⟩ := neighborSet_eq_of_mem_adjPart hδ hS (hSc_eq.symm ▸ hwS)
    have hmin_w := G.minDegree_le_degree w
    have hsub_S := Set.ncard_le_ncard (Set.inter_subset_right (s := G.neighborSet w)
      (t := S \ {w})) (Set.toFinite _)
    have hS_diff := Set.ncard_sdiff_singleton_add_one hwS (Set.toFinite _)
    have hsub_tr := Set.ncard_le_ncard (Set.inter_subset_right (s := G.neighborSet w)
      (t := trSet G S)) (Set.toFinite _)
    exact ⟨Set.eq_of_subset_of_ncard_le Set.inter_subset_right (by omega) (Set.toFinite _),
      Set.eq_of_subset_of_ncard_le Set.inter_subset_right (by omega) (Set.toFinite _), by omega⟩
  refine ⟨hSc_eq, hTi_emp, (hall u₀ hu₀S).2.2, fun w hwS ↦ ?_, fun w₁ hw₁ w₂ hw₂ hne ↦ ?_,
    fun w hwS r hr ↦ ?_⟩
  · obtain ⟨hNw, _⟩ := neighborSet_eq_of_mem_adjPart hδ hS (hSc_eq.symm ▸ hwS)
    rw [hNw, (hall w hwS).1, (hall w hwS).2.1]
  · have hmem : w₂ ∈ G.neighborSet w₁ ∩ (S \ {w₁}) := by
      rw [(hall w₁ hw₁).1]; exact ⟨hw₂, hne.symm⟩
    exact hmem.1
  · exact ((hall w hwS).2.1.symm ▸ hr).1

private lemma not_adj_tcSet_sdiff_of_lt (hδ : 2 ≤ G.minDegree) (hS : IsMaxOptimalPDS G S)
    (hγ : 2 < powerDominationNumber G)
    (hlt : excess G S < 2 * powerDominationNumber G + G.minDegree - 1)
    {u x y : V} (huS : u ∈ S) (hpair : chosenPair G S u = {x, y})
    {z : V} (hz : z ∈ tcSet G S \ {y}) :
    ¬ G.Adj x z := by
  classical
  intro hxz
  obtain ⟨hSc_eq, hTi_emp, _, hNw_eq, hclique, hadj_tr⟩ := clique_and_trSet_of_lt hδ hS hγ hlt
  obtain ⟨hz_tc, hzy⟩ := hz
  obtain ⟨w, hwSc, hzw⟩ := Set.mem_iUnion₂.mp hz_tc
  have hwS : w ∈ S := hSc_eq ▸ hwSc
  have hwu : w ≠ u := by
    intro h_eq; rw [h_eq, hpair] at hzw
    rcases hzw with rfl | rfl <;> [exact G.ne_of_adj hxz rfl; exact hzy rfl]
  obtain ⟨hpw_sub, hpw_card⟩ := chosenPair_subset_and_ncard hS.1.1 hwSc
  obtain ⟨a, b, hab, hpw_eq⟩ := Set.ncard_eq_two.mp hpw_card
  obtain ⟨q, _, hpw_zq⟩ : ∃ q, z ≠ q ∧ chosenPair G S w = {z, q} := by
    rcases hpw_eq ▸ hzw with rfl | rfl
    · exact ⟨b, hab, hpw_eq⟩
    · exact ⟨a, hab.symm, by rw [hpw_eq, Set.pair_comm]⟩
  set S' : Set V := insert x (S \ {u, w})
  let B : Set V := G.setClosedNeighborSet S'
  have hx_notS : x ∉ S :=
    ((chosenPair_subset_and_ncard hS.1.1 (hSc_eq.symm ▸ huS)).1 (hpair ▸ Set.mem_insert x {y})).2
  have hdiff_uw : (S \ {u, w}).ncard + 2 = S.ncard := by
    have h1 : S \ {u, w} = (S \ {u}) \ {w} := by
      ext v; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have h2 := Set.ncard_sdiff_singleton_add_one (s := S \ {u}) ⟨hwS, hwu⟩ (Set.toFinite _)
    have h3 := Set.ncard_sdiff_singleton_add_one huS (Set.toFinite _)
    rw [h1]; omega
  have hScard := hS.1.1.2
  obtain ⟨s₀, hs₀⟩ := (Set.ncard_pos (s := S \ {u, w}) (Set.toFinite _)).mp (by omega)
  obtain ⟨hS_sub_B, hTr_sub_B⟩ :=
    clique_subset_setClosedNeighborSet hs₀.1 (Set.mem_insert_of_mem x hs₀) hclique hadj_tr
  have hxB : x ∈ B := (G.mem_setClosedNeighborSet S' x).mpr (Or.inl (Set.mem_insert _ _))
  have hzB : z ∈ B := (G.mem_setClosedNeighborSet S' z).mpr (Or.inr ⟨x, Set.mem_insert _ _, hxz⟩)
  have huy := ((chosenPair_subset_and_ncard hS.1.1 (hSc_eq.symm ▸ huS)).1
    (hpair ▸ Set.mem_insert_of_mem x (Set.mem_singleton y))).1.2.1
  have hwq := (hpw_sub (hpw_zq ▸ Set.mem_insert_of_mem z (Set.mem_singleton q))).1.2.1
  have hy_step := mem_zeroForcingStep_of_pair_neighbor (hS_sub_B huS) hS_sub_B hTr_sub_B hxB huy
    (by simpa only [hpair] using hNw_eq u huS)
  have hq_step := mem_zeroForcingStep_of_pair_neighbor (hS_sub_B hwS) hS_sub_B hTr_sub_B hzB hwq
    (by simpa only [hpw_zq] using hNw_eq w hwS)
  have hTc_step : tcSet G S ⊆ G.zeroForcingStep B := fun t ht ↦ by
    obtain ⟨v, hvSc, htv⟩ := Set.mem_iUnion₂.mp ht
    by_cases hvu : v = u
    · rw [hvu, hpair] at htv; rcases htv with rfl | rfl <;> [exact Or.inl hxB; exact hy_step]
    · by_cases hvw : v = w
      · rw [hvw, hpw_zq] at htv; rcases htv with rfl | rfl <;> [exact Or.inl hzB; exact hq_step]
      · have hvS' : v ∈ S' := Set.mem_insert_of_mem x ⟨hSc_eq ▸ hvSc, by simp [hvu, hvw]⟩
        exact Or.inl ((G.mem_setClosedNeighborSet S' t).mpr
          (Or.inr ⟨v, hvS', ((chosenPair_subset_and_ncard hS.1.1 hvSc).1 htv).1.2.1⟩))
  have hsub2 : G.setClosedNeighborSet S ⊆ powerDomSeq G S' 2 := by
    rw [setClosedNeighborSet_eq_parts hδ hS, hTi_emp, Set.union_empty,
      powerDomSeq_add_one_of_pos G S' le_rfl, powerDomSeq_one]
    exact Set.union_subset (Set.union_subset
      (hS_sub_B.trans (G.subset_zeroForcingStep B)) hTc_step)
      (hTr_sub_B.trans (G.subset_zeroForcingStep B))
  have hle_pds : powerDominationNumber G ≤ (insert x (S \ {u, w})).ncard :=
    powerDominationNumber_le_of_isPowerDominatingSet
      (isPowerDominatingSet_of_setClosedNeighborSet_subset_powerDomSeq hS.1.1.1 hsub2)
  have hS'card := Set.ncard_insert_of_notMem (a := x) (s := S \ {u, w})
    (fun h ↦ hx_notS h.1) (Set.toFinite _)
  omega

private lemma two_mul_add_minDegree_sub_one_le_excess (hδ : 2 ≤ G.minDegree)
    (hS : IsMaxOptimalPDS G S) (hγ : 2 < powerDominationNumber G) :
    2 * powerDominationNumber G + G.minDegree - 1 ≤ excess G S := by
  classical
  have : Nonempty V := nonempty_of_two_le_powerDominationNumber hγ.le
  by_contra hlt_not
  have hlt : excess G S < 2 * powerDominationNumber G + G.minDegree - 1 := by omega
  obtain ⟨hSc_eq, hTi_emp, hTr_card, hNw_eq, hclique, hadj_tr⟩ :=
    clique_and_trSet_of_lt hδ hS hγ hlt
  have hScard := hS.1.1.2
  have hNS_card : (G.setClosedNeighborSet S).ncard =
      2 * powerDominationNumber G + G.minDegree - 1 := by
    obtain ⟨hsum, _⟩ := ncard_setClosedNeighborSet_eq_sum hδ hS
    rw [hSc_eq, isoPart_eq_empty_of_lt hδ hS hγ hlt, Set.ncard_empty] at hsum; omega
  obtain ⟨u, huS⟩ := (Set.ncard_pos (s := S) (Set.toFinite _)).mp (by omega)
  obtain ⟨hpu_sub, hpu_card⟩ := chosenPair_subset_and_ncard hS.1.1 (hSc_eq.symm ▸ huS)
  obtain ⟨x, y, _, hpair⟩ := Set.ncard_eq_two.mp hpu_card
  have hx_priv := hpu_sub (hpair ▸ Set.mem_insert x {y})
  have hy_priv := hpu_sub (hpair ▸ Set.mem_insert_of_mem x (Set.mem_singleton y))
  have hy_NS := (G.mem_setClosedNeighborSet S y).mpr (Or.inr ⟨u, huS, hy_priv.1.2.1⟩)
  set S' : Set V := insert x (S \ {u})
  let B : Set V := G.setClosedNeighborSet S'
  have hdiff_u := Set.ncard_sdiff_singleton_add_one huS (Set.toFinite _)
  obtain ⟨s₀, hs₀⟩ := (Set.ncard_pos (s := S \ {u}) (Set.toFinite _)).mp (by omega)
  obtain ⟨hS_sub_B, hTr_sub_B⟩ :=
    clique_subset_setClosedNeighborSet hs₀.1 (Set.mem_insert_of_mem x hs₀) hclique hadj_tr
  have hxB : x ∈ B := (G.mem_setClosedNeighborSet S' x).mpr (Or.inl (Set.mem_insert _ _))
  have hNS_diff_sub_B : G.setClosedNeighborSet S \ {y} ⊆ B := by
    rw [setClosedNeighborSet_eq_parts hδ hS, hTi_emp, Set.union_empty]
    rintro t ⟨(htS | ht_tc) | htTr, hty⟩
    · exact hS_sub_B htS
    · obtain ⟨v, hvSc, htv⟩ := Set.mem_iUnion₂.mp ht_tc
      by_cases hvu : v = u
      · rw [hvu, hpair] at htv; rcases htv with rfl | rfl
        · exact hxB
        · exact absurd rfl hty
      · exact (G.mem_setClosedNeighborSet S' t).mpr (Or.inr ⟨v,
          Set.mem_insert_of_mem x ⟨hSc_eq ▸ hvSc, hvu⟩,
          ((chosenPair_subset_and_ncard hS.1.1 hvSc).1 htv).1.2.1⟩)
    · exact hTr_sub_B htTr
  have hy_step := mem_zeroForcingStep_of_pair_neighbor (hS_sub_B huS) hS_sub_B hTr_sub_B hxB
    hy_priv.1.2.1 (by simpa only [hpair] using hNw_eq u huS)
  have hsub2 : G.setClosedNeighborSet S ⊆ powerDomSeq G S' 2 := by
    rw [powerDomSeq_add_one_of_pos G S' le_rfl, powerDomSeq_one]
    exact fun t ht ↦ if hty : t = y then hty ▸ hy_step else Or.inl (hNS_diff_sub_B ⟨ht, hty⟩)
  have hS'pds := isPowerDominatingSet_of_setClosedNeighborSet_subset_powerDomSeq hS.1.1.1 hsub2
  have hS'card : S'.ncard = powerDominationNumber G := by
    have h1 : S'.ncard = (S \ {u}).ncard + 1 :=
      Set.ncard_insert_of_notMem (fun h ↦ hx_priv.2 h.1) (Set.toFinite _)
    omega
  let N_in : Set V := G.neighborSet x ∩ G.setClosedNeighborSet S
  let N_out : Set V := G.neighborSet x \ G.setClosedNeighborSet S
  have hdeg_x : G.minDegree ≤ N_in.ncard + N_out.ncard := by
    have h := Set.ncard_sdiff_add_ncard_of_subset
      (show N_in ⊆ G.neighborSet x from Set.inter_subset_left) (Set.toFinite _)
    have h1 : G.neighborSet x \ N_in = N_out := by
      ext z; simp only [N_in, N_out, Set.mem_sdiff, Set.mem_inter_iff]; tauto
    rw [h1, G.ncard_neighborSet] at h
    have hmin_x := G.minDegree_le_degree x; omega
  have hNin_sub : N_in ⊆ insert u (insert y (trSet G S)) := by
    rintro z ⟨hxz, hzNS⟩
    rw [setClosedNeighborSet_eq_parts hδ hS, hTi_emp, Set.union_empty] at hzNS
    rcases hzNS with (hzS | hzTc) | hzTr
    · exact if hzu : z = u then Set.mem_insert_iff.mpr (Or.inl hzu)
      else absurd hxz.symm (hx_priv.1.2.2 z hzS hzu)
    · exact if hzy : z = y then Set.mem_insert_of_mem u (Set.mem_insert_iff.mpr (Or.inl hzy))
      else absurd hxz (not_adj_tcSet_sdiff_of_lt hδ hS hγ hlt huS hpair ⟨hzTc, hzy⟩)
    · exact Set.mem_insert_of_mem u (Set.mem_insert_of_mem y hzTr)
  have hB_lb_of_sub : ∀ C : Set V, C ⊆ G.setClosedNeighborSet S → C ⊆ B →
      C.ncard + N_out.ncard ≤ B.ncard := fun C hCNS hCB ↦ by
    have hd : Disjoint C N_out := Set.disjoint_left.mpr fun _ hz ⟨_, hnot⟩ ↦ hnot (hCNS hz)
    rw [← Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _)]
    exact Set.ncard_le_ncard (Set.union_subset hCB fun z ⟨hxz, _⟩ ↦
      (G.mem_setClosedNeighborSet S' z).mpr (Or.inr ⟨x, Set.mem_insert _ _, hxz⟩)) (Set.toFinite _)
  have hB_ge : 2 * powerDominationNumber G + G.minDegree + 1 ≤ B.ncard := by
    by_cases hxy_adj : G.Adj x y
    · have hyB := (G.mem_setClosedNeighborSet S' y).mpr (Or.inr ⟨x, Set.mem_insert _ _, hxy_adj⟩)
      have hB_lb := hB_lb_of_sub _ Set.Subset.rfl fun z hz ↦
        if hzy : z = y then hzy ▸ hyB else hNS_diff_sub_B ⟨hz, hzy⟩
      have hNin_card : N_in.ncard ≤ (trSet G S).ncard + 2 :=
        (Set.ncard_le_ncard hNin_sub (Set.toFinite _)).trans
          ((Set.ncard_insert_le _ _).trans (Nat.add_le_add_right (Set.ncard_insert_le _ _) 1))
      omega
    · have hNin_sub' : N_in ⊆ insert u (trSet G S) := fun z hz ↦
        (Set.mem_insert_iff.mp (hNin_sub hz)).elim (fun hzu ↦ Set.mem_insert_iff.mpr (Or.inl hzu))
          fun hrest ↦ (Set.mem_insert_iff.mp hrest).elim (fun hzy ↦ absurd (hzy ▸ hz.1) hxy_adj)
            (Set.mem_insert_of_mem u)
      have hNin_card : N_in.ncard ≤ (trSet G S).ncard + 1 :=
        (Set.ncard_le_ncard hNin_sub' (Set.toFinite _)).trans (Set.ncard_insert_le _ _)
      have hB_lb := hB_lb_of_sub _ Set.sdiff_subset hNS_diff_sub_B
      have hNS_diff_card := Set.ncard_sdiff_singleton_add_one hy_NS (Set.toFinite _)
      omega
  have hex_S' : B.ncard - 1 ≤ excess G S' := hS'pds.ncard_setClosedNeighborSet_sub_one_le_excess
  have hex_le := hS.1.excess_le_of_isMinimumPowerDominatingSet ⟨hS'pds, hS'card⟩
  omega

private lemma minDegree_add_two_le_excess_of_eq_two (hδ : 3 ≤ G.minDegree)
    (hγ : powerDominationNumber G = 2) (hS : IsMaxOptimalPDS G S) :
    G.minDegree + 2 ≤ excess G S := by
  have hδ2 : 2 ≤ G.minDegree := by omega
  obtain ⟨hsum, hpart⟩ := ncard_setClosedNeighborSet_eq_sum hδ2 hS
  have hne1 := ncard_adjPart_ne_one G S
  have hex := hS.1.1.1.ncard_setClosedNeighborSet_sub_one_le_excess
  rcases eq_or_ne (adjPart G S).ncard 0 with hSc0 | hSc_pos
  · obtain ⟨u, hu⟩ := (Set.ncard_pos (s := isoPart G S) (Set.toFinite _)).mp (by omega)
    obtain ⟨_, hmin_u, hsub_u⟩ := neighborSet_eq_of_mem_isoPart hδ2 hS hu
    omega
  · obtain ⟨u, hu⟩ := (Set.ncard_pos (s := adjPart G S) (Set.toFinite _)).mp (by omega)
    obtain ⟨_, hdeg⟩ := neighborSet_eq_of_mem_adjPart hδ2 hS hu
    have hmin_u := G.minDegree_le_degree u
    have hsub_S := Set.ncard_le_ncard (Set.inter_subset_right (s := G.neighborSet u)
      (t := S \ {u})) (Set.toFinite _)
    have hS_diff := Set.ncard_sdiff_singleton_add_one hu.1 (Set.toFinite _)
    have hScard := hS.1.1.2
    have hsub_tr := Set.ncard_le_ncard (Set.inter_subset_right (s := G.neighborSet u)
      (t := trSet G S)) (Set.toFinite _)
    omega

end OptimalPartition

private lemma excess_lower_bound_of_two_le [Fintype V] [DecidableRel G.Adj]
    (hδ : 2 ≤ G.minDegree) (hγ : 2 ≤ powerDominationNumber G) :
    ∃ S : Set V, IsOptimalPowerDominatingSet G S ∧
      (if powerDominationNumber G = 2 then
        if G.minDegree = 2 then 5
        else G.minDegree + 2
      else
        powerDominationNumber G +
          max (2 * powerDominationNumber G) (powerDominationNumber G + G.minDegree) - 1) ≤
        excess G S := by
  obtain ⟨S, hS⟩ := exists_isMaxOptimalPDS G
  refine ⟨S, hS.1, ?_⟩
  have hbase := (three_mul_le_ncard_and_excess hδ hS).2
  split_ifs with hγ2 hδ2
  · omega
  · exact minDegree_add_two_le_excess_of_eq_two (by omega) hγ2 hS
  · have h1 := two_mul_add_minDegree_sub_one_le_excess hδ hS (by omega)
    omega

/-- Every finite graph with minimum degree at least `2` and power domination number at least `2`
has at least `6` vertices. -/
theorem six_le_card_of_two_le_minDegree_of_two_le_powerDominationNumber
    [Fintype V] [DecidableRel G.Adj]
    (hδ : 2 ≤ G.minDegree) (hγ : 2 ≤ powerDominationNumber G) :
    6 ≤ Fintype.card V := by
  have : Nonempty V := nonempty_of_two_le_powerDominationNumber hγ
  obtain ⟨S, hS⟩ := exists_isMaxOptimalPDS G
  have h3 := (three_mul_le_ncard_and_excess hδ hS).2
  have hlt := hS.1.1.1.excess_lt_card; omega

/-- Every finite graph with minimum degree at least `2` and power domination number at least `2`
has order at least `G.minDegree + 3`. -/
theorem minDegree_add_three_le_card_of_two_le_powerDominationNumber
    [Fintype V] [DecidableRel G.Adj] (hδ : 2 ≤ G.minDegree) (hγ : 2 ≤ powerDominationNumber G) :
    G.minDegree + 3 ≤ Fintype.card V := by
  have : Nonempty V := nonempty_of_two_le_powerDominationNumber hγ
  obtain ⟨S, hS, hle⟩ := excess_lower_bound_of_two_le hδ hγ
  have hlt := hS.1.1.excess_lt_card; split_ifs at hle <;> omega

/-- Every finite graph with minimum degree at least `2` and power domination number strictly
greater than `2` has order at least `powerDominationNumber G +
max (2 * powerDominationNumber G) (powerDominationNumber G + G.minDegree)`. -/
theorem powerDominationNumber_add_max_le_card_of_two_lt_powerDominationNumber
    [Fintype V] [DecidableRel G.Adj] (hδ : 2 ≤ G.minDegree) (hγ : 2 < powerDominationNumber G) :
    powerDominationNumber G +
      max (2 * powerDominationNumber G) (powerDominationNumber G + G.minDegree) ≤
        Fintype.card V := by
  have : Nonempty V := nonempty_of_two_le_powerDominationNumber hγ.le
  obtain ⟨S, hS, hle⟩ := excess_lower_bound_of_two_le hδ hγ.le
  have hlt := hS.1.1.excess_lt_card; split_ifs at hle <;> omega

/-- **Piecewise Upper Bound on Propagation Radius When $\gamma_p(G) \ge 2$ and $\delta(G) \ge 2$**:
for any finite graph `G` with `2 ≤ G.minDegree` and `2 ≤ powerDominationNumber G`,
$\mathrm{rad}_p(G) \le |V(G)| - 5$ when $\gamma_p(G) = 2$ and $\delta(G) = 2$,
$\mathrm{rad}_p(G) \le |V(G)| - \delta(G) - 2$ when $\gamma_p(G) = 2$ and $\delta(G) > 2$, and
$\mathrm{rad}_p(G) \le |V(G)| - \gamma_p(G) - \max\{2\gamma_p(G), \gamma_p(G) + \delta(G)\} + 1$
when $\gamma_p(G) > 2$. -/
theorem propagationRadius_le_of_two_le_powerDominationNumber
    [Fintype V] [DecidableRel G.Adj] (hδ : 2 ≤ G.minDegree) (hγ : 2 ≤ powerDominationNumber G) :
    propagationRadius G ≤
      if powerDominationNumber G = 2 then
        if G.minDegree = 2 then Fintype.card V - 5
        else Fintype.card V - G.minDegree - 2
      else
        Fintype.card V - powerDominationNumber G -
          max (2 * powerDominationNumber G) (powerDominationNumber G + G.minDegree) + 1 := by
  have : Nonempty V := nonempty_of_two_le_powerDominationNumber hγ
  obtain ⟨S, hS, hle⟩ := excess_lower_bound_of_two_le hδ hγ
  have hsum : excess G S + propagationRadius G = Fintype.card V :=
    hS.2 ▸ hS.1.1.excess_add_propagationRadiusOf_eq_card
  have hrad1 : 1 ≤ propagationRadius G := one_le_propagationRadius G; split_ifs at hle ⊢ <;> omega

end UpperBoundGammaGeTwo

end Papers.arxiv_2510_02211
