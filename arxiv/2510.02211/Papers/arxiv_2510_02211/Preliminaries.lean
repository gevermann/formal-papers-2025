module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imran Allie, Brandon du Preez, Dean Reagon,
   Adriana Roux, "Bounds on the propagation radius in power domination", arXiv:2510.02211v2,
   https://arxiv.org/abs/2510.02211. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GrundyDomination.ZeroForcing
public import Mathlib.Data.List.Chain

/-!
# Preliminaries on Power Domination, Live Sets, Propagation Radius, and Private Neighbors

Foundational definitions and preliminary lemmas on power domination, live sets, propagation
radius, and private neighbors for Imran Allie, Brandon du Preez, Dean Reagon, and Adriana Roux,
*Bounds on the propagation radius in power domination* (`arXiv:2510.02211v2`).

## Main declarations

- **Power domination sequence, closure & number**: `Papers.arxiv_2510_02211.powerDomSeq`,
  `Papers.arxiv_2510_02211.powerDomClosure`, `Papers.arxiv_2510_02211.IsPowerDominatingSet`,
  `Papers.arxiv_2510_02211.powerDominationNumber`,
  `Papers.arxiv_2510_02211.IsMinimumPowerDominatingSet`.
- **Propagating vertices & live sets**: `Papers.arxiv_2510_02211.propagatingVertices`,
  `Papers.arxiv_2510_02211.liveSet`.
- **Propagation radius, optimal PDS & private neighbors**:
  `Papers.arxiv_2510_02211.propagationRadiusOf`,
  `Papers.arxiv_2510_02211.propagationRadius`,
  `Papers.arxiv_2510_02211.IsOptimalPowerDominatingSet`,
  `Papers.arxiv_2510_02211.IsPrivateNeighbor`,
  `Papers.arxiv_2510_02211.IsExternalPrivateNeighbor`,
  `Papers.arxiv_2510_02211.externalPrivateNeighbors`.

## Source correspondence

- **Definition 2.1** (`Bounds_on_the_propagation_radius_in_power_domination_v2.tex:85–91`):
  `Papers.arxiv_2510_02211.powerDomSeq`,
  `Papers.arxiv_2510_02211.powerDomClosure`,
  `Papers.arxiv_2510_02211.IsPowerDominatingSet`,
  `Papers.arxiv_2510_02211.powerDominationNumber`,
  `Papers.arxiv_2510_02211.IsMinimumPowerDominatingSet`.
- **Definition 2.2** (`Bounds_on_the_propagation_radius_in_power_domination_v2.tex:97–101`):
  `Papers.arxiv_2510_02211.propagatingVertices`,
  `Papers.arxiv_2510_02211.liveSet`.
- **Definition 2.3** (`Bounds_on_the_propagation_radius_in_power_domination_v2.tex:103–111`):
  `Papers.arxiv_2510_02211.propagationRadiusOf`,
  `Papers.arxiv_2510_02211.propagationRadius`,
  `Papers.arxiv_2510_02211.IsOptimalPowerDominatingSet`,
  `Papers.arxiv_2510_02211.IsPrivateNeighbor`,
  `Papers.arxiv_2510_02211.IsExternalPrivateNeighbor`,
  `Papers.arxiv_2510_02211.externalPrivateNeighbors`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_02211

open SimpleGraph

/-! ### 1. Power Domination Sequence, Closure, and Number -/

section PowerDomination
variable {V W : Type*}

private lemma Iso.image_setNeighborSet {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Set V) : e '' G.setNeighborSet S = H.setNeighborSet (e '' S) := by
  ext w; obtain ⟨u, rfl⟩ := e.surjective w
  simp only [e.injective.mem_set_image, mem_setNeighborSet]
  exact ⟨fun ⟨v, hv, hadj⟩ ↦ ⟨e v, ⟨v, hv, rfl⟩, e.map_adj_iff.mpr hadj⟩,
    fun ⟨_, ⟨v, hv, rfl⟩, hadj⟩ ↦ ⟨v, hv, e.map_adj_iff.mp hadj⟩⟩

private lemma Iso.image_setClosedNeighborSet {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Set V) : e '' G.setClosedNeighborSet S = H.setClosedNeighborSet (e '' S) := by
  rw [setClosedNeighborSet_def, setClosedNeighborSet_def, Set.image_union,
    Iso.image_setNeighborSet e]

private lemma setClosedNeighborSet_mono {G : SimpleGraph V} {S T : Set V} (hST : S ⊆ T) :
    G.setClosedNeighborSet S ⊆ G.setClosedNeighborSet T := by
  rw [setClosedNeighborSet_def, setClosedNeighborSet_def]
  exact Set.union_subset_union (fun _ hu ↦ let ⟨v, hv, hadj⟩ := (G.mem_setNeighborSet S _).mp hu
    (G.mem_setNeighborSet T _).mpr ⟨v, hST hv, hadj⟩) hST

/-- The **power domination propagation sequence** $P^i_G(S)$ (`i : ℕ`) starting from `S` in `G`:
$P^0_G(S) = \emptyset$, $P^1_G(S) = N[S]$, and $P^{i+1}_G(S)$ for $i \ge 1$ is obtained by
applying `i` synchronous zero-forcing steps to $N[S]$. -/
@[expose] def powerDomSeq (G : SimpleGraph V) (S : Set V) : ℕ → Set V
  | 0 => ∅
  | i + 1 => (G.zeroForcingStep)^[i] (G.setClosedNeighborSet S)

lemma powerDomSeq_def (G : SimpleGraph V) (S : Set V) (n : ℕ) :
    powerDomSeq G S n = match n with
      | 0 => ∅
      | i + 1 => (G.zeroForcingStep)^[i] (G.setClosedNeighborSet S) := by cases n <;> rfl

@[simp, grind =]
lemma powerDomSeq_zero (G : SimpleGraph V) (S : Set V) : powerDomSeq G S 0 = ∅ := by rfl

@[simp, grind =]
lemma powerDomSeq_one (G : SimpleGraph V) (S : Set V) :
    powerDomSeq G S 1 = G.setClosedNeighborSet S := by rfl

lemma powerDomSeq_succ_eq_iterate (G : SimpleGraph V) (S : Set V) (i : ℕ) :
    powerDomSeq G S (i + 1) = (G.zeroForcingStep)^[i] (G.setClosedNeighborSet S) := by rfl

@[simp, grind =]
lemma powerDomSeq_succ_succ (G : SimpleGraph V) (S : Set V) (i : ℕ) :
    powerDomSeq G S (i + 2) = G.zeroForcingStep (powerDomSeq G S (i + 1)) :=
  Function.iterate_succ_apply' G.zeroForcingStep i (G.setClosedNeighborSet S)

lemma powerDomSeq_add_one_of_pos (G : SimpleGraph V) (S : Set V) {i : ℕ} (hi : 1 ≤ i) :
    powerDomSeq G S (i + 1) = G.zeroForcingStep (powerDomSeq G S i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi; rw [Nat.add_comm 1 k]
  exact powerDomSeq_succ_succ G S k

lemma subset_powerDomSeq_one (G : SimpleGraph V) (S : Set V) : S ⊆ powerDomSeq G S 1 :=
  fun _ hv ↦ (G.mem_setClosedNeighborSet S _).mpr (Or.inl hv)

lemma subset_powerDomSeq_of_pos (G : SimpleGraph V) (S : Set V) {i : ℕ} (hi : 1 ≤ i) :
    S ⊆ powerDomSeq G S i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi; induction k with
  | zero => exact subset_powerDomSeq_one G S
  | succ k ih =>
    rw [← Nat.add_assoc, powerDomSeq_add_one_of_pos G S (by omega)]
    exact (ih (by omega)).trans (G.subset_zeroForcingStep _)

lemma powerDomSeq_step_subset (G : SimpleGraph V) (S : Set V) (i : ℕ) :
    powerDomSeq G S i ⊆ powerDomSeq G S (i + 1) := by
  cases i with
  | zero => simp
  | succ k => rw [powerDomSeq_succ_succ G S k]; exact G.subset_zeroForcingStep _

lemma powerDomSeq_mono_step (G : SimpleGraph V) (S : Set V) {i j : ℕ} (hij : i ≤ j) :
    powerDomSeq G S i ⊆ powerDomSeq G S j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij; clear hij; induction d with
  | zero => exact Set.Subset.rfl
  | succ d ih => rw [← Nat.add_assoc]; exact ih.trans (powerDomSeq_step_subset G S (i + d))

lemma powerDomSeq_mono_setClosedNeighborSet {G : SimpleGraph V} {S T : Set V}
    (hST : G.setClosedNeighborSet S ⊆ G.setClosedNeighborSet T) (i : ℕ) :
    powerDomSeq G S i ⊆ powerDomSeq G T i := by
  cases i with
  | zero => simp
  | succ k =>
    simp only [powerDomSeq_succ_eq_iterate]; induction k with
    | zero => exact hST
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact zeroForcingStep_mono ih

lemma powerDomSeq_mono_set {G : SimpleGraph V} {S T : Set V} (hST : S ⊆ T) (i : ℕ) :
    powerDomSeq G S i ⊆ powerDomSeq G T i :=
  powerDomSeq_mono_setClosedNeighborSet (setClosedNeighborSet_mono hST) i

@[simp]
lemma powerDomSeq_empty (G : SimpleGraph V) (i : ℕ) : powerDomSeq G ∅ i = ∅ := by
  cases i with
  | zero => rfl
  | succ k =>
    simp only [powerDomSeq_succ_eq_iterate, setClosedNeighborSet_empty]; induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, zeroForcingStep_empty]

lemma Iso.image_powerDomSeq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Set V) (i : ℕ) : e '' powerDomSeq G S i = powerDomSeq H (e '' S) i := by
  cases i with
  | zero => simp
  | succ k =>
    simp only [powerDomSeq_succ_eq_iterate]; induction k with
    | zero => exact Iso.image_setClosedNeighborSet e S
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e.image_zeroForcingStep, ih]

/-- Set-builder characterization of `SimpleGraph.zeroForcingStep` via closed-neighborhood
deficiency at most `1`. -/
theorem zeroForcingStep_eq_union_setClosedNeighborSet [Finite V] (G : SimpleGraph V) (B : Set V) :
    G.zeroForcingStep B =
      B ∪ G.setClosedNeighborSet {v ∈ B | (G.closedNeighborSet v \ B).ncard ≤ 1} := by
  have hdiff : ∀ v ∈ B, G.closedNeighborSet v \ B = G.neighborSet v \ B := fun v hv ↦ by
    ext w; simp only [Set.mem_sdiff, mem_closedNeighborSet, mem_neighborSet]
    exact ⟨fun ⟨hw, hwB⟩ ↦ ⟨hw.resolve_left fun heq ↦ hwB (heq ▸ hv), hwB⟩,
      fun ⟨hadj, hwB⟩ ↦ ⟨Or.inr hadj, hwB⟩⟩
  ext w
  simp only [mem_zeroForcingStep, Set.mem_union, mem_setClosedNeighborSet, Set.mem_ofPred_eq]
  refine ⟨fun hw ↦ hw.elim (fun hwB ↦ Or.inl hwB) fun ⟨u, huB, hwB, hadj, huniq⟩ ↦ ?_,
    fun hw ↦ hw.elim (fun hwB ↦ Or.inl hwB) fun h ↦ ?_⟩
  · refine Or.inr (Or.inr ⟨u, ⟨huB, ?_⟩, hadj⟩)
    have hzf : G.neighborSet u \ B = {w} :=
      ((G.zeroForces_iff_neighborSet_sdiff_eq_singleton B u w).mp ⟨huB, hwB, hadj, huniq⟩).2
    rw [hdiff u huB, hzf, Set.ncard_singleton]
  · rcases h with ⟨hwB, _⟩ | ⟨u, ⟨huB, hcard⟩, hadj⟩
    · exact Or.inl hwB
    · by_cases hwB : w ∈ B
      · exact Or.inl hwB
      · refine Or.inr ⟨u, huB, hwB, hadj, fun x hux hxB ↦ ?_⟩
        rw [hdiff u huB] at hcard
        exact (Set.ncard_le_one_iff (Set.toFinite _)).mp hcard
          (show x ∈ G.neighborSet u \ B from ⟨hux, hxB⟩)
          (show w ∈ G.neighborSet u \ B from ⟨hadj, hwB⟩)

/-- Exact set-builder characterization of `Papers.arxiv_2510_02211.powerDomSeq` on finite
    graphs: for every
`1 ≤ i`, $P^{i+1}_G(S) = P^i_G(S) \cup N[\{v \in P^i_G(S) : |N[v] \setminus P^i_G(S)| \le 1\}]$. -/
theorem powerDomSeq_add_one_eq_union_setClosedNeighborSet [Finite V] (G : SimpleGraph V)
    (S : Set V) {i : ℕ} (hi : 1 ≤ i) :
    powerDomSeq G S (i + 1) =
      powerDomSeq G S i ∪
        G.setClosedNeighborSet {v ∈ powerDomSeq G S i |
          (G.closedNeighborSet v \ powerDomSeq G S i).ncard ≤ 1} := by
  rw [powerDomSeq_add_one_of_pos G S hi, zeroForcingStep_eq_union_setClosedNeighborSet G]

/-- The **power domination closure** $P^\infty_G(S)$ of `S` in `G`: the zero forcing closure of
the closed neighborhood $N[S]$. -/
def powerDomClosure (G : SimpleGraph V) (S : Set V) : Set V :=
  G.zeroForcingClosure (G.setClosedNeighborSet S)

lemma powerDomClosure_def (G : SimpleGraph V) (S : Set V) :
    powerDomClosure G S = G.zeroForcingClosure (G.setClosedNeighborSet S) := by rfl

/-- $P^\infty_G(S)$ equals the union of all propagation steps $P^i_G(S)$. -/
theorem powerDomClosure_eq_iUnion_powerDomSeq (G : SimpleGraph V) (S : Set V) :
    powerDomClosure G S = ⋃ i : ℕ, powerDomSeq G S i := by
  ext v; simp only [powerDomClosure_def, mem_zeroForcingClosure, Set.mem_iUnion]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨n + 1, hn⟩, fun ⟨i, hi⟩ ↦ by
    cases i with
    | zero => exact absurd hi (Set.notMem_empty v)
    | succ n => exact ⟨n, hi⟩⟩

@[simp, grind =] lemma mem_powerDomClosure (G : SimpleGraph V) (S : Set V) (v : V) :
    v ∈ powerDomClosure G S ↔ ∃ i : ℕ, v ∈ powerDomSeq G S i := by
  rw [powerDomClosure_eq_iUnion_powerDomSeq G S, Set.mem_iUnion]

lemma powerDomSeq_subset_powerDomClosure (G : SimpleGraph V) (S : Set V) (i : ℕ) :
    powerDomSeq G S i ⊆ powerDomClosure G S := by
  rw [powerDomClosure_eq_iUnion_powerDomSeq G S]; exact Set.subset_iUnion (powerDomSeq G S) i

lemma setClosedNeighborSet_subset_powerDomClosure (G : SimpleGraph V) (S : Set V) :
    G.setClosedNeighborSet S ⊆ powerDomClosure G S :=
  G.subset_zeroForcingClosure (G.setClosedNeighborSet S)

lemma subset_powerDomClosure (G : SimpleGraph V) (S : Set V) : S ⊆ powerDomClosure G S :=
  (subset_powerDomSeq_one G S).trans (powerDomSeq_subset_powerDomClosure G S 1)

lemma powerDomClosure_mono {G : SimpleGraph V} {S T : Set V} (hST : S ⊆ T) :
    powerDomClosure G S ⊆ powerDomClosure G T :=
  zeroForcingClosure_mono (setClosedNeighborSet_mono hST)

@[simp] lemma powerDomClosure_empty (G : SimpleGraph V) : powerDomClosure G ∅ = ∅ := by
  simp [powerDomClosure_def]

@[simp] lemma powerDomClosure_univ (G : SimpleGraph V) : powerDomClosure G Set.univ = Set.univ :=
  Set.eq_univ_of_univ_subset (subset_powerDomClosure G Set.univ)

/-- On a finite graph, the power domination sequence stabilizes at `Nat.card V + 1` steps. -/
theorem powerDomSeq_natCard_add_one_eq_powerDomClosure [Finite V]
    (G : SimpleGraph V) (S : Set V) :
    powerDomSeq G S (Nat.card V + 1) = powerDomClosure G S :=
  G.zeroForcingStep_iterate_natCard_eq_zeroForcingClosure (G.setClosedNeighborSet S)

/-- The power domination closure on a finite graph is a fixed point of `zeroForcingStep`. -/
theorem zeroForcingStep_powerDomClosure [Finite V] (G : SimpleGraph V) (S : Set V) :
    G.zeroForcingStep (powerDomClosure G S) = powerDomClosure G S :=
  G.zeroForcingStep_zeroForcingClosure (G.setClosedNeighborSet S)

lemma Iso.image_powerDomClosure {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : Set V) :
    e '' powerDomClosure G S = powerDomClosure H (e '' S) := by
  rw [powerDomClosure_def, powerDomClosure_def, e.image_zeroForcingClosure,
    Iso.image_setClosedNeighborSet e]

/-- A vertex set `S` is a **power dominating set** (PDS) of `G` if $P^\infty_G(S) = V(G)$. -/
@[expose] def IsPowerDominatingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  powerDomClosure G S = Set.univ

lemma isPowerDominatingSet_def (G : SimpleGraph V) (S : Set V) :
    IsPowerDominatingSet G S = (powerDomClosure G S = Set.univ) := by rfl

@[simp, grind =] lemma isPowerDominatingSet_iff (G : SimpleGraph V) (S : Set V) :
    IsPowerDominatingSet G S ↔ powerDomClosure G S = Set.univ := Iff.rfl

/-- `S` is a power dominating set of `G` if and only if $N[S]$ is a zero forcing set of `G`. -/
theorem isPowerDominatingSet_iff_isZeroForcingSet_setClosedNeighborSet
    (G : SimpleGraph V) (S : Set V) :
    IsPowerDominatingSet G S ↔ G.IsZeroForcingSet (G.setClosedNeighborSet S) := Iff.rfl

lemma IsPowerDominatingSet.isZeroForcingSet_setClosedNeighborSet {G : SimpleGraph V} {S : Set V}
    (hS : IsPowerDominatingSet G S) : G.IsZeroForcingSet (G.setClosedNeighborSet S) := hS

lemma IsPowerDominatingSet.mono {G : SimpleGraph V} {S T : Set V}
    (hS : IsPowerDominatingSet G S) (hST : S ⊆ T) : IsPowerDominatingSet G T :=
  Set.eq_univ_of_univ_subset (hS ▸ powerDomClosure_mono hST)

lemma IsDominatingSet.isPowerDominatingSet {G : SimpleGraph V} {S : Set V}
    (hS : G.IsDominatingSet S) : IsPowerDominatingSet G S := by
  rw [isPowerDominatingSet_iff_isZeroForcingSet_setClosedNeighborSet,
    (G.isDominatingSet_iff_setClosedNeighborSet_eq_univ S).mp hS]
  exact G.isZeroForcingSet_univ

/-- If `S` is a power dominating set and $N[S] \subseteq P^k_G(S')$, then `S'` is also a power
dominating set. -/
theorem isPowerDominatingSet_of_setClosedNeighborSet_subset_powerDomSeq {G : SimpleGraph V}
    {S S' : Set V} {k : ℕ} (hS : IsPowerDominatingSet G S)
    (hsub : G.setClosedNeighborSet S ⊆ powerDomSeq G S' k) :
    IsPowerDominatingSet G S' := by
  cases k with
  | zero =>
    rw [powerDomSeq_zero, Set.subset_empty_iff] at hsub
    have : IsEmpty V :=
      G.isZeroForcingSet_empty_iff.mp (hsub ▸ hS.isZeroForcingSet_setClosedNeighborSet)
    exact Set.eq_univ_of_forall isEmptyElim
  | succ m =>
    have hiter : ∀ n, (G.zeroForcingStep)^[n] (G.setClosedNeighborSet S) ⊆
        (G.zeroForcingStep)^[n + m] (G.setClosedNeighborSet S') := by
      intro n; induction n with
      | zero => simpa only [Nat.zero_add, Function.iterate_zero_apply, powerDomSeq_succ_eq_iterate]
          using hsub
      | succ n ih =>
        rw [Nat.succ_add, Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact zeroForcingStep_mono ih
    rw [isPowerDominatingSet_iff, powerDomClosure_def]
    refine Set.eq_univ_of_univ_subset ?_
    rw [← hS, powerDomClosure_def]
    intro v hv; obtain ⟨n, hn⟩ := (G.mem_zeroForcingClosure _ v).mp hv
    exact (G.mem_zeroForcingClosure _ v).mpr ⟨n + m, hiter n hn⟩

lemma isPowerDominatingSet_univ (G : SimpleGraph V) : IsPowerDominatingSet G Set.univ := by simp

lemma isPowerDominatingSet_empty_iff (G : SimpleGraph V) :
    IsPowerDominatingSet G ∅ ↔ IsEmpty V := by
  rw [isPowerDominatingSet_iff_isZeroForcingSet_setClosedNeighborSet, setClosedNeighborSet_empty,
    isZeroForcingSet_empty_iff]

lemma Iso.isPowerDominatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) : IsPowerDominatingSet H (e '' S) ↔ IsPowerDominatingSet G S := by
  rw [isPowerDominatingSet_iff_isZeroForcingSet_setClosedNeighborSet,
    isPowerDominatingSet_iff_isZeroForcingSet_setClosedNeighborSet,
    ← Iso.image_setClosedNeighborSet e S, e.isZeroForcingSet_image_iff]

/-- The **power domination number** $\gamma_p(G)$ of a graph `G`: the minimum cardinality of a
power dominating set of `G`. -/
noncomputable def powerDominationNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Set V, IsPowerDominatingSet G S ∧ S.ncard = k}

lemma powerDominationNumber_def (G : SimpleGraph V) :
    powerDominationNumber G =
      sInf {k : ℕ | ∃ S : Set V, IsPowerDominatingSet G S ∧ S.ncard = k} := by rfl

/-- A vertex set `S` is a **minimum power dominating set** ($\gamma_p$-set) of `G` if `S` is a
power dominating set of `G` with `S.ncard = powerDominationNumber G`. -/
@[expose] def IsMinimumPowerDominatingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  IsPowerDominatingSet G S ∧ S.ncard = powerDominationNumber G

lemma isMinimumPowerDominatingSet_def (G : SimpleGraph V) (S : Set V) :
    IsMinimumPowerDominatingSet G S =
      (IsPowerDominatingSet G S ∧ S.ncard = powerDominationNumber G) := by rfl

@[simp, grind =] lemma isMinimumPowerDominatingSet_iff (G : SimpleGraph V) (S : Set V) :
    IsMinimumPowerDominatingSet G S ↔
      IsPowerDominatingSet G S ∧ S.ncard = powerDominationNumber G := Iff.rfl

/-- Every graph admits a minimum power dominating set. -/
theorem exists_isMinimumPowerDominatingSet (G : SimpleGraph V) :
    ∃ S : Set V, IsMinimumPowerDominatingSet G S :=
  Nat.sInf_mem (s := {k : ℕ | ∃ S : Set V, IsPowerDominatingSet G S ∧ S.ncard = k})
    ⟨Nat.card V, Set.univ, (isPowerDominatingSet_univ G), Set.ncard_univ V⟩

lemma powerDominationNumber_le_of_isPowerDominatingSet {G : SimpleGraph V} {S : Set V}
    (hS : IsPowerDominatingSet G S) : powerDominationNumber G ≤ S.ncard :=
  Nat.sInf_le ⟨S, hS, rfl⟩

lemma le_powerDominationNumber_iff {G : SimpleGraph V} {k : ℕ} :
    k ≤ powerDominationNumber G ↔ ∀ S : Set V, IsPowerDominatingSet G S → k ≤ S.ncard := by
  refine ⟨fun hk S hS ↦ hk.trans (powerDominationNumber_le_of_isPowerDominatingSet hS),
    fun h ↦ ?_⟩
  obtain ⟨S, hS, hcard⟩ := exists_isMinimumPowerDominatingSet G; exact hcard ▸ h S hS

lemma powerDominationNumber_le_natCard (G : SimpleGraph V) :
    powerDominationNumber G ≤ Nat.card V :=
  (powerDominationNumber_le_of_isPowerDominatingSet (isPowerDominatingSet_univ G)).trans_eq
    (Set.ncard_univ V)

lemma powerDominationNumber_le_card [Fintype V] (G : SimpleGraph V) :
    powerDominationNumber G ≤ Fintype.card V := by
  simpa [Nat.card_eq_fintype_card] using powerDominationNumber_le_natCard G

lemma powerDominationNumber_eq_zero_iff [Finite V] (G : SimpleGraph V) :
    powerDominationNumber G = 0 ↔ IsEmpty V := by
  refine ⟨fun h ↦ ?_,
    fun _ ↦ Nat.eq_zero_of_le_zero (by simpa using powerDominationNumber_le_natCard G)⟩
  obtain ⟨S, hS, hcard⟩ := exists_isMinimumPowerDominatingSet G
  exact (isPowerDominatingSet_empty_iff G).mp
    ((Set.ncard_eq_zero (Set.toFinite S)).mp (hcard.trans h) ▸ hS)

lemma one_le_powerDominationNumber [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ powerDominationNumber G :=
  Nat.pos_of_ne_zero fun h ↦ not_isEmpty_of_nonempty V ((powerDominationNumber_eq_zero_iff G).mp h)

/-- Every nonempty finite complete graph has power domination number `1`. -/
theorem powerDominationNumber_top [Finite V] [Nonempty V] :
    powerDominationNumber (⊤ : SimpleGraph V) = 1 := by
  refine le_antisymm ?_ (one_le_powerDominationNumber (⊤ : SimpleGraph V))
  obtain ⟨v⟩ := ‹Nonempty V›
  have hdom : (⊤ : SimpleGraph V).IsDominatingSet {v} := by
    rw [isDominatingSet_iff_setClosedNeighborSet_eq_univ, setClosedNeighborSet_singleton,
      closedNeighborSet_top]
  simpa using powerDominationNumber_le_of_isPowerDominatingSet
    (IsDominatingSet.isPowerDominatingSet hdom)

lemma Iso.powerDominationNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    powerDominationNumber G = powerDominationNumber H := by
  rw [powerDominationNumber_def, powerDominationNumber_def]; congr 1; ext k
  exact ⟨fun ⟨S, hS, hk⟩ ↦ ⟨e '' S, (Iso.isPowerDominatingSet_image_iff e S).mpr hS,
      by rw [Set.ncard_image_of_injective S e.injective, hk]⟩,
    fun ⟨T, hT, hk⟩ ↦ ⟨e.symm '' T, (Iso.isPowerDominatingSet_image_iff e.symm T).mpr hT,
      by rw [Set.ncard_image_of_injective T e.symm.injective, hk]⟩⟩

lemma Iso.isMinimumPowerDominatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) :
    IsMinimumPowerDominatingSet H (e '' S) ↔ IsMinimumPowerDominatingSet G S := by
  rw [isMinimumPowerDominatingSet_iff, isMinimumPowerDominatingSet_iff,
    Iso.isPowerDominatingSet_image_iff e, Set.ncard_image_of_injective S e.injective,
    Iso.powerDominationNumber_eq e]
end PowerDomination

/-! ### 2. Propagating Vertices and Live Sets -/

section LiveSets
variable {V W : Type*}

/-- The set of **propagating vertices** in `B` during one synchronous zero-forcing round in `G`:
vertices `u ∈ B` that zero-force some vertex `v` outside `B`. -/
@[expose] def propagatingVertices (G : SimpleGraph V) (B : Set V) : Set V :=
  {u ∈ B | ∃ v, G.ZeroForces B u v}

lemma propagatingVertices_def (G : SimpleGraph V) (B : Set V) :
    propagatingVertices G B = {u ∈ B | ∃ v, G.ZeroForces B u v} := by rfl

@[simp, grind =] lemma mem_propagatingVertices (G : SimpleGraph V) (B : Set V) (u : V) :
    u ∈ propagatingVertices G B ↔ u ∈ B ∧ ∃ v, G.ZeroForces B u v := Iff.rfl

lemma propagatingVertices_subset (G : SimpleGraph V) (B : Set V) :
    propagatingVertices G B ⊆ B := fun _ hu ↦ hu.1

@[simp] lemma propagatingVertices_empty (G : SimpleGraph V) : propagatingVertices G ∅ = ∅ := by
  ext; simp

lemma Iso.image_propagatingVertices {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (B : Set V) :
    e '' propagatingVertices G B = propagatingVertices H (e '' B) := by
  ext w; obtain ⟨u, rfl⟩ := e.surjective w
  simp only [e.injective.mem_set_image, mem_propagatingVertices]
  refine and_congr_right fun _ ↦
    ⟨fun ⟨v, hv⟩ ↦ ⟨e v, (e.zeroForces_iff B u v).mpr hv⟩, fun ⟨v', hv'⟩ ↦ ?_⟩
  obtain ⟨v, rfl⟩ := e.surjective v'; exact ⟨v, (e.zeroForces_iff B u v).mp hv'⟩

/-- Every newly colored vertex in a zero-forcing step is forced by a vertex of
`propagatingVertices G B`, bounding the step increment by `(propagatingVertices G B).ncard`. -/
theorem ncard_zeroForcingStep_sdiff_le_propagatingVertices [Finite V]
    (G : SimpleGraph V) (B : Set V) :
    (G.zeroForcingStep B \ B).ncard ≤ (propagatingVertices G B).ncard := by
  by_cases hemp : propagatingVertices G B = ∅
  · have hstep : G.zeroForcingStep B \ B = ∅ := by
      ext v; simp only [Set.mem_sdiff, mem_zeroForcingStep, Set.notMem_empty, iff_false, not_and]
      rintro (hvB | ⟨u, hu⟩) hvnotB
      · exact hvnotB hvB
      · have hmem : u ∈ propagatingVertices G B := ⟨hu.1, v, hu⟩
        rw [hemp] at hmem; exact hmem
    rw [hstep, hemp]
  · classical
    obtain ⟨u₀, _⟩ := Set.nonempty_iff_ne_empty.mpr hemp
    let f : V → V := fun u ↦ if hu : u ∈ propagatingVertices G B then hu.2.choose else u₀
    have hsub : G.zeroForcingStep B \ B ⊆ f '' propagatingVertices G B := by
      rintro v ⟨hv, hvB⟩; obtain ⟨u, hu⟩ := hv.resolve_left hvB
      have huP : u ∈ propagatingVertices G B := ⟨hu.1, v, hu⟩
      refine ⟨u, huP, ?_⟩
      simpa only [f, dite_eq_ite, huP, ↓reduceDIte] using huP.2.choose_spec.unique_target hu
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))

/-- No vertex of `S` ever propagates at step `j ≥ 1`, because all neighbors of `S` already lie in
$P^1_G(S) = N[S] \subseteq P^j_G(S)$. -/
lemma disjoint_propagatingVertices_powerDomSeq (G : SimpleGraph V) (S : Set V) {j : ℕ}
    (hj : 1 ≤ j) : Disjoint S (propagatingVertices G (powerDomSeq G S j)) := by
  refine Set.disjoint_left.mpr fun u huS ⟨_, v, hzf⟩ ↦ hzf.2.1 (powerDomSeq_mono_step G S hj ?_)
  exact (G.mem_setClosedNeighborSet S v).mpr (Or.inr ⟨u, huS, hzf.2.2.1⟩)

/-- Propagating vertex sets at distinct propagation steps are disjoint. -/
lemma disjoint_propagatingVertices_powerDomSeq_of_lt (G : SimpleGraph V) (S : Set V)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    Disjoint (propagatingVertices G (powerDomSeq G S i))
      (propagatingVertices G (powerDomSeq G S j)) := by
  refine Set.disjoint_left.mpr fun u ⟨_, v, hzfi⟩ ⟨_, w, hzfj⟩ ↦ ?_
  have hw_eq_v : w = v :=
    hzfi.2.2.2 w hzfj.2.2.1 fun hwi ↦ hzfj.2.1 (powerDomSeq_mono_step G S hij.le hwi)
  have hv_next : v ∈ powerDomSeq G S (i + 1) := by
    rw [powerDomSeq_add_one_of_pos G S hi]; exact Or.inr ⟨u, hzfi⟩
  exact hzfj.2.1 (hw_eq_v ▸ powerDomSeq_mono_step G S hij hv_next)

/-- The **live set** $L^i_G(S)$ (`i : ℕ`) of `S` in `G`:
$L^0_G(S) = \emptyset$, $L^1_G(S) = N(S) \setminus S$, and for $i \ge 1$,
$L^{i+1}_G(S)$ removes the vertices of $P^i_G(S)$ that propagate at step `i` and adds the newly
monitored vertices $P^{i+1}_G(S) \setminus P^i_G(S)$. -/
def liveSet (G : SimpleGraph V) (S : Set V) : ℕ → Set V
  | 0 => ∅
  | 1 => G.setNeighborSet S \ S
  | i + 2 =>
      (liveSet G S (i + 1) \ propagatingVertices G (powerDomSeq G S (i + 1))) ∪
        (powerDomSeq G S (i + 2) \ powerDomSeq G S (i + 1))

lemma liveSet_def (G : SimpleGraph V) (S : Set V) (n : ℕ) :
    liveSet G S n = match n with
      | 0 => ∅
      | 1 => G.setNeighborSet S \ S
      | i + 2 =>
          (liveSet G S (i + 1) \ propagatingVertices G (powerDomSeq G S (i + 1))) ∪
            (powerDomSeq G S (i + 2) \ powerDomSeq G S (i + 1)) := by
  rcases n with _ | _ | i <;> rfl

@[simp, grind =] lemma liveSet_zero (G : SimpleGraph V) (S : Set V) : liveSet G S 0 = ∅ := by rfl
@[simp, grind =] lemma liveSet_one (G : SimpleGraph V) (S : Set V) :
    liveSet G S 1 = G.setNeighborSet S \ S := by rfl

lemma liveSet_one_eq_powerDomSeq_one_sdiff (G : SimpleGraph V) (S : Set V) :
    liveSet G S 1 = powerDomSeq G S 1 \ S := by
  rw [liveSet_one, powerDomSeq_one, setClosedNeighborSet_def, Set.union_sdiff_right]

@[simp, grind =] lemma liveSet_succ_succ (G : SimpleGraph V) (S : Set V) (i : ℕ) :
    liveSet G S (i + 2) =
      (liveSet G S (i + 1) \ propagatingVertices G (powerDomSeq G S (i + 1))) ∪
        (powerDomSeq G S (i + 2) \ powerDomSeq G S (i + 1)) := by rfl

lemma liveSet_add_one_of_pos (G : SimpleGraph V) (S : Set V) {i : ℕ} (hi : 1 ≤ i) :
    liveSet G S (i + 1) =
      (liveSet G S i \ propagatingVertices G (powerDomSeq G S i)) ∪
        (powerDomSeq G S (i + 1) \ powerDomSeq G S i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi; rw [Nat.add_comm 1 k]; rfl

lemma Iso.image_liveSet {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Set V) (i : ℕ) : e '' liveSet G S i = liveSet H (e '' S) i := by
  induction i with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => rw [liveSet_one, liveSet_one, Set.image_sdiff e.injective, Iso.image_setNeighborSet e]
    | succ m =>
      rw [liveSet_succ_succ, liveSet_succ_succ, Set.image_union, Set.image_sdiff e.injective,
        Set.image_sdiff e.injective, ih, Iso.image_propagatingVertices e, Iso.image_powerDomSeq e,
        Iso.image_powerDomSeq e]

/-- Explicit characterization of the live set $L^i_G(S)$ (`1 ≤ i`) as the set of vertices in
$P^i_G(S) \setminus S$ that have not propagated during steps `1, ..., i - 1`. -/
theorem liveSet_eq_powerDomSeq_sdiff_biUnion_propagatingVertices (G : SimpleGraph V) (S : Set V)
    {i : ℕ} (hi : 1 ≤ i) :
    liveSet G S i =
      (powerDomSeq G S i \ S) \
        ⋃ j ∈ Finset.Ico 1 i, propagatingVertices G (powerDomSeq G S j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi; clear hi
  induction k with
  | zero => simp [liveSet_one_eq_powerDomSeq_one_sdiff G S]
  | succ k ih =>
    have hpos : 1 ≤ 1 + k := by omega
    rw [← Nat.add_assoc, liveSet_add_one_of_pos G S hpos, ih]
    have hsubS : S ⊆ powerDomSeq G S (1 + k) := subset_powerDomSeq_of_pos G S hpos
    have hsubP : powerDomSeq G S (1 + k) ⊆ powerDomSeq G S (1 + k + 1) :=
      powerDomSeq_step_subset G S (1 + k)
    have hd_prop : ∀ j ∈ Finset.Ico 1 (1 + k),
        Disjoint (powerDomSeq G S (1 + k + 1) \ powerDomSeq G S (1 + k))
          (propagatingVertices G (powerDomSeq G S j)) := fun j hj ↦
      Set.disjoint_left.mpr fun x ⟨_, hxnot⟩ hxprop ↦ hxnot
        (powerDomSeq_mono_step G S (Finset.mem_Ico.mp hj).2.le
          (propagatingVertices_subset G _ hxprop))
    have hd_curr : Disjoint (powerDomSeq G S (1 + k + 1) \ powerDomSeq G S (1 + k))
        (propagatingVertices G (powerDomSeq G S (1 + k))) :=
      Set.disjoint_left.mpr fun x ⟨_, hxnot⟩ hxprop ↦ hxnot (propagatingVertices_subset G _ hxprop)
    have hIco : ∀ j, j ∈ Finset.Ico 1 (1 + k + 1) ↔ j = 1 + k ∨ j ∈ Finset.Ico 1 (1 + k) := by
      intro j; simp only [Finset.mem_Ico]; omega
    ext x; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_iUnion, exists_prop, hIco]
    refine ⟨?_, ?_⟩
    · rintro (⟨⟨⟨hxk, hxS⟩, hxU⟩, hxcurr⟩ | ⟨hxk1, hxk⟩)
      · exact ⟨⟨hsubP hxk, hxS⟩, fun ⟨j, hj, hxj⟩ ↦
          hj.elim (fun heq ↦ hxcurr (heq ▸ hxj)) fun hmem ↦ hxU ⟨j, hmem, hxj⟩⟩
      · exact ⟨⟨hxk1, fun hxS ↦ hxk (hsubS hxS)⟩, fun ⟨j, hj, hxj⟩ ↦
          hj.elim (fun heq ↦ Set.disjoint_left.mp hd_curr ⟨hxk1, hxk⟩ (heq ▸ hxj))
            fun hmem ↦ Set.disjoint_left.mp (hd_prop j hmem) ⟨hxk1, hxk⟩ hxj⟩
    · rintro ⟨⟨hxk1, hxS⟩, hnot⟩
      by_cases hxk : x ∈ powerDomSeq G S (1 + k)
      · exact Or.inl ⟨⟨⟨hxk, hxS⟩, fun ⟨j, hj, hxj⟩ ↦ hnot ⟨j, Or.inr hj, hxj⟩⟩,
          fun hxcurr ↦ hnot ⟨1 + k, Or.inl rfl, hxcurr⟩⟩
      · exact Or.inr ⟨hxk1, hxk⟩

lemma liveSet_subset_powerDomSeq_sdiff (G : SimpleGraph V) (S : Set V) {i : ℕ} (hi : 1 ≤ i) :
    liveSet G S i ⊆ powerDomSeq G S i \ S := by
  rw [liveSet_eq_powerDomSeq_sdiff_biUnion_propagatingVertices G S hi]; exact Set.sdiff_subset

lemma liveSet_subset_powerDomSeq (G : SimpleGraph V) (S : Set V) (i : ℕ) :
    liveSet G S i ⊆ powerDomSeq G S i := by
  cases i with
  | zero => simp
  | succ k => exact (liveSet_subset_powerDomSeq_sdiff G S (by omega)).trans Set.sdiff_subset

/-- Every vertex that propagates at step `j ≥ 1` belongs to the live set $L^j_G(S)$. -/
theorem propagatingVertices_subset_liveSet (G : SimpleGraph V) (S : Set V) {j : ℕ} (hj : 1 ≤ j) :
    propagatingVertices G (powerDomSeq G S j) ⊆ liveSet G S j := by
  rw [liveSet_eq_powerDomSeq_sdiff_biUnion_propagatingVertices G S hj]
  intro u hu
  refine ⟨⟨hu.1, Set.disjoint_right.mp (disjoint_propagatingVertices_powerDomSeq G S hj) hu⟩, ?_⟩
  simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
  intro i hi hui
  exact Set.disjoint_left.mp (disjoint_propagatingVertices_powerDomSeq_of_lt G S
    (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2) hui hu

/-- Stepwise cardinality bound on newly monitored vertices at step `i ≥ 1`. -/
theorem ncard_powerDomSeq_add_one_sdiff_le_propagatingVertices [Finite V]
    (G : SimpleGraph V) (S : Set V) {i : ℕ} (hi : 1 ≤ i) :
    (powerDomSeq G S (i + 1) \ powerDomSeq G S i).ncard ≤
      (propagatingVertices G (powerDomSeq G S i)).ncard := by
  rw [powerDomSeq_add_one_of_pos G S hi]
  exact ncard_zeroForcingStep_sdiff_le_propagatingVertices G (powerDomSeq G S i)

/-- Exact stepwise cardinality balance for live sets on finite graphs:
$|L^{i+1}_G(S)| + |\mathrm{Prop}(P^i_G(S))| = |L^i_G(S)| + |P^{i+1}_G(S) \setminus P^i_G(S)|$. -/
theorem ncard_liveSet_add_one_add_propagatingVertices [Finite V]
    (G : SimpleGraph V) (S : Set V) {i : ℕ} (hi : 1 ≤ i) :
    (liveSet G S (i + 1)).ncard + (propagatingVertices G (powerDomSeq G S i)).ncard =
      (liveSet G S i).ncard + (powerDomSeq G S (i + 1) \ powerDomSeq G S i).ncard := by
  have hsub_prop := propagatingVertices_subset_liveSet G S hi
  have hdisj : Disjoint (liveSet G S i \ propagatingVertices G (powerDomSeq G S i))
      (powerDomSeq G S (i + 1) \ powerDomSeq G S i) :=
    Set.disjoint_left.mpr fun x ⟨hxL, _⟩ ⟨_, hxnot⟩ ↦ hxnot (liveSet_subset_powerDomSeq G S i hxL)
  rw [liveSet_add_one_of_pos G S hi, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
  have hdiff := Set.ncard_sdiff_add_ncard_of_subset hsub_prop (Set.toFinite _)
  omega

/-- The sequence of live-set cardinalities $|L^1_G(S)|, |L^2_G(S)|, \dots$ is non-increasing. -/
theorem ncard_liveSet_add_one_le [Finite V] (G : SimpleGraph V) (S : Set V) {i : ℕ} (hi : 1 ≤ i) :
    (liveSet G S (i + 1)).ncard ≤ (liveSet G S i).ncard := by
  have hbal := ncard_liveSet_add_one_add_propagatingVertices G S hi
  have hle := ncard_powerDomSeq_add_one_sdiff_le_propagatingVertices G S hi
  omega

/-- Antitonicity of live-set cardinalities for `1 ≤ i ≤ j`. -/
theorem ncard_liveSet_anti [Finite V] (G : SimpleGraph V) (S : Set V) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) : (liveSet G S j).ncard ≤ (liveSet G S i).ncard := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij; clear hij
  induction d with
  | zero => exact le_rfl
  | succ d ih => rw [← Nat.add_assoc]; exact (ncard_liveSet_add_one_le G S (by omega)).trans ih

/-- The number of newly monitored vertices at step `i + 1` (`1 ≤ i`) is bounded by $|L^i_G(S)|$. -/
theorem ncard_powerDomSeq_add_one_sdiff_le_liveSet [Finite V]
    (G : SimpleGraph V) (S : Set V) {i : ℕ} (hi : 1 ≤ i) :
    (powerDomSeq G S (i + 1) \ powerDomSeq G S i).ncard ≤ (liveSet G S i).ncard :=
  (ncard_powerDomSeq_add_one_sdiff_le_propagatingVertices G S hi).trans
    (Set.ncard_le_ncard (propagatingVertices_subset_liveSet G S hi) (Set.toFinite _))
end LiveSets

/-! ### 3. Propagation Radius, Optimal Power Dominating Sets, and Private Neighbors -/

section PropagationRadius
variable {V W : Type*}

/-- The **propagation radius of `G` with respect to `S`**, denoted $\mathrm{rad}_p(G, S)$:
the minimum positive step `i ≥ 1` at which $P^i_G(S) = V(G)$. -/
noncomputable def propagationRadiusOf (G : SimpleGraph V) (S : Set V) : ℕ :=
  sInf {i : ℕ | 1 ≤ i ∧ powerDomSeq G S i = Set.univ}

lemma propagationRadiusOf_def (G : SimpleGraph V) (S : Set V) :
    propagationRadiusOf G S = sInf {i : ℕ | 1 ≤ i ∧ powerDomSeq G S i = Set.univ} := by rfl

private lemma exists_powerDomSeq_eq_univ_of_isPowerDominatingSet [Finite V]
    {G : SimpleGraph V} {S : Set V} (hS : IsPowerDominatingSet G S) :
    ∃ i : ℕ, 1 ≤ i ∧ powerDomSeq G S i = Set.univ :=
  ⟨Nat.card V + 1, by omega, by rw [powerDomSeq_natCard_add_one_eq_powerDomClosure G S, hS]⟩

/-- For any power dominating set `S` of a finite graph `G`, `1 ≤ propagationRadiusOf G S` and
$P^{\mathrm{rad}_p(G, S)}_G(S) = V(G)$. -/
theorem IsPowerDominatingSet.one_le_propagationRadiusOf_and_powerDomSeq_eq_univ [Finite V]
    {G : SimpleGraph V} {S : Set V} (hS : IsPowerDominatingSet G S) :
    1 ≤ propagationRadiusOf G S ∧ powerDomSeq G S (propagationRadiusOf G S) = Set.univ :=
  Nat.sInf_mem (s := {i : ℕ | 1 ≤ i ∧ powerDomSeq G S i = Set.univ})
    (exists_powerDomSeq_eq_univ_of_isPowerDominatingSet hS)

theorem IsPowerDominatingSet.one_le_propagationRadiusOf [Finite V]
    {G : SimpleGraph V} {S : Set V} (hS : IsPowerDominatingSet G S) :
    1 ≤ propagationRadiusOf G S :=
  hS.one_le_propagationRadiusOf_and_powerDomSeq_eq_univ.1

theorem IsPowerDominatingSet.powerDomSeq_propagationRadiusOf [Finite V]
    {G : SimpleGraph V} {S : Set V} (hS : IsPowerDominatingSet G S) :
    powerDomSeq G S (propagationRadiusOf G S) = Set.univ :=
  hS.one_le_propagationRadiusOf_and_powerDomSeq_eq_univ.2

/-- For a power dominating set `S` on a finite graph and `1 ≤ i`,
`propagationRadiusOf G S ≤ i` iff $P^i_G(S) = V(G)$. -/
theorem propagationRadiusOf_le_iff [Finite V] {G : SimpleGraph V} {S : Set V}
    (hS : IsPowerDominatingSet G S) {i : ℕ} (hi : 1 ≤ i) :
    propagationRadiusOf G S ≤ i ↔ powerDomSeq G S i = Set.univ := by
  refine ⟨fun hle ↦ Set.eq_univ_of_univ_subset ?_, fun huniv ↦ Nat.sInf_le ⟨hi, huniv⟩⟩
  rw [← hS.powerDomSeq_propagationRadiusOf]; exact powerDomSeq_mono_step G S hle

lemma IsPowerDominatingSet.powerDomSeq_ne_univ_of_lt_propagationRadiusOf [Finite V]
    {G : SimpleGraph V} {S : Set V} (hS : IsPowerDominatingSet G S) {i : ℕ}
    (hi : 1 ≤ i) (hlt : i < propagationRadiusOf G S) : powerDomSeq G S i ≠ Set.univ := by
  intro huniv; have hle := (propagationRadiusOf_le_iff hS hi).mpr huniv; omega

/-- Before reaching $\mathrm{rad}_p(G, S)$, each propagation step strictly grows $P^i_G(S)$. -/
theorem IsPowerDominatingSet.powerDomSeq_ssubset_add_one [Finite V]
    {G : SimpleGraph V} {S : Set V} (hS : IsPowerDominatingSet G S) {i : ℕ}
    (hi : 1 ≤ i) (hlt : i < propagationRadiusOf G S) :
    powerDomSeq G S i ⊂ powerDomSeq G S (i + 1) := by
  refine (powerDomSeq_step_subset G S i).ssubset_of_ne fun heq ↦ ?_
  have hconst : ∀ j, i ≤ j → powerDomSeq G S j = powerDomSeq G S i := by
    intro j hj; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj; clear hj
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [← Nat.add_assoc, powerDomSeq_add_one_of_pos G S (by omega), ih,
        ← powerDomSeq_add_one_of_pos G S hi, heq.symm]
  have huniv : powerDomSeq G S i = Set.univ := by
    rw [← hconst (propagationRadiusOf G S) hlt.le, hS.powerDomSeq_propagationRadiusOf]
  exact hS.powerDomSeq_ne_univ_of_lt_propagationRadiusOf hi hlt huniv

/-- At each step `1 ≤ i < propagationRadiusOf G S`, at least one new vertex is monitored. -/
theorem IsPowerDominatingSet.one_le_ncard_powerDomSeq_add_one_sdiff [Finite V]
    {G : SimpleGraph V} {S : Set V} (hS : IsPowerDominatingSet G S) {i : ℕ}
    (hi : 1 ≤ i) (hlt : i < propagationRadiusOf G S) :
    1 ≤ (powerDomSeq G S (i + 1) \ powerDomSeq G S i).ncard := by
  obtain ⟨v, hv1, hvnot⟩ := Set.exists_of_ssubset (hS.powerDomSeq_ssubset_add_one hi hlt)
  exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hv1, hvnot⟩

/-- Enlarging $N[S]$ cannot increase the propagation radius. -/
theorem propagationRadiusOf_anti_setClosedNeighborSet [Finite V] {G : SimpleGraph V}
    {S S' : Set V} (hS : IsPowerDominatingSet G S)
    (hsub : G.setClosedNeighborSet S ⊆ G.setClosedNeighborSet S') :
    propagationRadiusOf G S' ≤ propagationRadiusOf G S := by
  have hS' : IsPowerDominatingSet G S' :=
    isPowerDominatingSet_of_setClosedNeighborSet_subset_powerDomSeq (k := 1) hS
      (by simpa only [powerDomSeq_one] using hsub)
  rw [propagationRadiusOf_le_iff hS' hS.one_le_propagationRadiusOf]
  refine Set.eq_univ_of_univ_subset ?_
  rw [← hS.powerDomSeq_propagationRadiusOf]
  exact powerDomSeq_mono_setClosedNeighborSet hsub (propagationRadiusOf G S)

/-- For a power dominating set `S` of a finite graph, $\mathrm{rad}_p(G, S) = 1$ iff `S` is a
dominating set of `G`. -/
theorem propagationRadiusOf_eq_one_iff_isDominatingSet [Finite V] {G : SimpleGraph V}
    {S : Set V} (hS : IsPowerDominatingSet G S) :
    propagationRadiusOf G S = 1 ↔ G.IsDominatingSet S := by
  rw [G.isDominatingSet_iff_setClosedNeighborSet_eq_univ S, ← powerDomSeq_one G S,
    ← propagationRadiusOf_le_iff hS le_rfl]
  exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h hS.one_le_propagationRadiusOf⟩

lemma Iso.propagationRadiusOf_image {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) : propagationRadiusOf H (e '' S) = propagationRadiusOf G S := by
  rw [propagationRadiusOf_def, propagationRadiusOf_def]; congr 1; ext i
  refine and_congr_right fun _ ↦ ?_
  rw [← Iso.image_powerDomSeq e S i]
  exact ⟨fun h ↦ Set.eq_univ_iff_forall.mpr fun v ↦
      e.injective.mem_set_image.mp (h ▸ Set.mem_univ (e v)),
    fun h ↦ by rw [h, Set.image_univ, e.surjective.range_eq]⟩

/-- The **propagation radius** $\mathrm{rad}_p(G)$ of a graph `G`: the minimum propagation radius
over all minimum power dominating sets ($\gamma_p$-sets) of `G`. -/
noncomputable def propagationRadius (G : SimpleGraph V) : ℕ :=
  sInf {r : ℕ | ∃ S : Set V, IsMinimumPowerDominatingSet G S ∧ propagationRadiusOf G S = r}

lemma propagationRadius_def (G : SimpleGraph V) :
    propagationRadius G = sInf
      {r : ℕ | ∃ S : Set V, IsMinimumPowerDominatingSet G S ∧ propagationRadiusOf G S = r} := by
  rfl

/-- A set `S` is an **optimal power dominating set** of `G` if `S` is a minimum power dominating
set of `G` (`|S| = γ_p(G)`) attaining `rad_p(G, S) = rad_p(G)`. -/
@[expose] def IsOptimalPowerDominatingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  IsMinimumPowerDominatingSet G S ∧ propagationRadiusOf G S = propagationRadius G

lemma isOptimalPowerDominatingSet_def (G : SimpleGraph V) (S : Set V) :
    IsOptimalPowerDominatingSet G S =
      (IsMinimumPowerDominatingSet G S ∧ propagationRadiusOf G S = propagationRadius G) := by rfl

@[simp, grind =] lemma isOptimalPowerDominatingSet_iff (G : SimpleGraph V) (S : Set V) :
    IsOptimalPowerDominatingSet G S ↔
      IsMinimumPowerDominatingSet G S ∧ propagationRadiusOf G S = propagationRadius G := Iff.rfl

/-- Every graph admits an optimal power dominating set. -/
theorem exists_isOptimalPowerDominatingSet (G : SimpleGraph V) :
    ∃ S : Set V, IsOptimalPowerDominatingSet G S := by
  obtain ⟨S₀, hS₀⟩ := exists_isMinimumPowerDominatingSet G
  exact Nat.sInf_mem
    (s := {r : ℕ | ∃ S : Set V, IsMinimumPowerDominatingSet G S ∧ propagationRadiusOf G S = r})
    ⟨propagationRadiusOf G S₀, S₀, hS₀, rfl⟩

lemma propagationRadius_le_propagationRadiusOf {G : SimpleGraph V} {S : Set V}
    (hS : IsMinimumPowerDominatingSet G S) : propagationRadius G ≤ propagationRadiusOf G S :=
  Nat.sInf_le ⟨S, hS, rfl⟩

lemma le_propagationRadius_iff {G : SimpleGraph V} {k : ℕ} :
    k ≤ propagationRadius G ↔
      ∀ S : Set V, IsMinimumPowerDominatingSet G S → k ≤ propagationRadiusOf G S := by
  refine ⟨fun hk S hS ↦ hk.trans (propagationRadius_le_propagationRadiusOf hS), fun h ↦ ?_⟩
  obtain ⟨S, hS, hrad⟩ := exists_isOptimalPowerDominatingSet G; exact hrad ▸ h S hS

/-- Every finite graph has propagation radius at least `1`. -/
theorem one_le_propagationRadius [Finite V] (G : SimpleGraph V) : 1 ≤ propagationRadius G :=
  le_propagationRadius_iff.mpr fun _ hS ↦ hS.1.one_le_propagationRadiusOf

lemma Iso.propagationRadius_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    propagationRadius G = propagationRadius H := by
  rw [propagationRadius_def, propagationRadius_def]; congr 1; ext r
  exact ⟨fun ⟨S, hS, hr⟩ ↦ ⟨e '' S, (Iso.isMinimumPowerDominatingSet_image_iff e S).mpr hS,
      by rw [Iso.propagationRadiusOf_image e S, hr]⟩,
    fun ⟨T, hT, hr⟩ ↦ ⟨e.symm '' T, (Iso.isMinimumPowerDominatingSet_image_iff e.symm T).mpr hT,
      by rw [Iso.propagationRadiusOf_image e.symm T, hr]⟩⟩

lemma Iso.isOptimalPowerDominatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) :
    IsOptimalPowerDominatingSet H (e '' S) ↔ IsOptimalPowerDominatingSet G S := by
  rw [isOptimalPowerDominatingSet_iff, isOptimalPowerDominatingSet_iff,
    Iso.isMinimumPowerDominatingSet_image_iff e, Iso.propagationRadiusOf_image e,
    Iso.propagationRadius_eq e]

/-- Vertex `v` is an **`S`-private neighbor** of `u` in `G` if `u ∈ S`, `u` is adjacent to `v`,
and no other vertex of `S` is adjacent to `v`. -/
@[expose] def IsPrivateNeighbor (G : SimpleGraph V) (S : Set V) (u v : V) : Prop :=
  u ∈ S ∧ G.Adj u v ∧ ∀ w ∈ S, w ≠ u → ¬ G.Adj w v

lemma isPrivateNeighbor_def (G : SimpleGraph V) (S : Set V) (u v : V) :
    IsPrivateNeighbor G S u v = (u ∈ S ∧ G.Adj u v ∧ ∀ w ∈ S, w ≠ u → ¬ G.Adj w v) := by rfl

@[simp, grind =] lemma isPrivateNeighbor_iff (G : SimpleGraph V) (S : Set V) (u v : V) :
    IsPrivateNeighbor G S u v ↔ u ∈ S ∧ G.Adj u v ∧ ∀ w ∈ S, w ≠ u → ¬ G.Adj w v := Iff.rfl

/-- Vertex `v` is an **external `S`-private neighbor** of `u` in `G` if `v` is an `S`-private
neighbor of `u` and `v ∉ S`. -/
@[expose] def IsExternalPrivateNeighbor (G : SimpleGraph V) (S : Set V) (u v : V) : Prop :=
  IsPrivateNeighbor G S u v ∧ v ∉ S

lemma isExternalPrivateNeighbor_def (G : SimpleGraph V) (S : Set V) (u v : V) :
    IsExternalPrivateNeighbor G S u v = (IsPrivateNeighbor G S u v ∧ v ∉ S) := by rfl

@[simp, grind =] lemma isExternalPrivateNeighbor_iff (G : SimpleGraph V) (S : Set V) (u v : V) :
    IsExternalPrivateNeighbor G S u v ↔ IsPrivateNeighbor G S u v ∧ v ∉ S := Iff.rfl

/-- The set of external `S`-private neighbors of `u` in `G`. -/
@[expose] def externalPrivateNeighbors (G : SimpleGraph V) (S : Set V) (u : V) : Set V :=
  {v | IsExternalPrivateNeighbor G S u v}

lemma externalPrivateNeighbors_def (G : SimpleGraph V) (S : Set V) (u : V) :
    externalPrivateNeighbors G S u = {v | IsExternalPrivateNeighbor G S u v} := by rfl

@[simp, grind =] lemma mem_externalPrivateNeighbors (G : SimpleGraph V) (S : Set V) (u v : V) :
    v ∈ externalPrivateNeighbors G S u ↔ IsExternalPrivateNeighbor G S u v := Iff.rfl

lemma externalPrivateNeighbors_subset_neighborSet_sdiff (G : SimpleGraph V) (S : Set V) (u : V) :
    externalPrivateNeighbors G S u ⊆ G.neighborSet u \ S := fun _ hv ↦ ⟨hv.1.2.1, hv.2⟩

lemma externalPrivateNeighbors_subset_setNeighborSet_sdiff (G : SimpleGraph V) (S : Set V) (u : V) :
    externalPrivateNeighbors G S u ⊆ G.setNeighborSet S \ S :=
  fun v hv ↦ ⟨(G.mem_setNeighborSet S v).mpr ⟨u, hv.1.1, hv.1.2.1⟩, hv.2⟩

/-- External `S`-private neighbor sets of distinct vertices are disjoint. -/
theorem disjoint_externalPrivateNeighbors {G : SimpleGraph V} {S : Set V} {u₁ u₂ : V}
    (hne : u₁ ≠ u₂) :
    Disjoint (externalPrivateNeighbors G S u₁) (externalPrivateNeighbors G S u₂) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₁.1.2.2 u₂ h₂.1.1 hne.symm h₂.1.2.1
end PropagationRadius

end Papers.arxiv_2510_02211
