module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Audace A. V. Dossou-Olory, Eric O.
   Andriantiana, "On the average size of $1$-nearly independent vertex sets in graphs",
   arXiv:2510.23670, https://arxiv.org/abs/2510.23670. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2510_23670.Decompositions
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Special Graph Families and Sharp Bounds on $av_0$

This module computes $\sigma_0$, $S_0$, $av_0$, $\sigma_1$, $S_1$, and $av_1$ for edgeless graphs
$E_n$, star graphs $S_n$, and complete graphs $K_n$, and establishes the sharp lower and upper
bounds $av_0(K_n) = n/(n+1) \le av_0(G) \le av_0(E_n) = n/2$ (with strict upper inequality for
non-edgeless graphs) used in Dossou-Olory and Andriantiana, *On the average size of $1$-nearly
independent vertex sets in graphs* (`arXiv:2510.23670`).

## Main declarations

- `sigma_zero_bot`, `sizeSum_zero_bot`, `avgSize_zero_bot`: $\sigma_0(E_n) = 2^n$,
  $S_0(E_n) = n \cdot 2^{n-1}$, $av_0(E_n) = n / 2$.
- `sigma_zero_top`, `sizeSum_zero_top`, `avgSize_zero_top`: $\sigma_0(K_n) = n + 1$,
  $S_0(K_n) = n$, $av_0(K_n) = n / (n + 1)$.
- `sigma_one_bot`, `sizeSum_one_bot`, `sigma_one_starGraph`, `sizeSum_one_starGraph`,
  `avgSize_one_starGraph`, `sigma_one_top`, `sizeSum_one_top`, `avgSize_one_top`: explicit
  values of $\sigma_1$ and $S_1$ for $E_n$, $S_n$, and $K_n$.
- `avgSize_zero_ge_top`, `avgSize_zero_le_half`, `avgSize_zero_lt_half_of_ne_bot`,
  `avgSize_zero_eq_half_iff`: sharp bounds on $av_0(G)$ over all $n$-vertex graphs.

## Source correspondence

- Section 2 (`\label{Sect:Prelim}`): `\label{Prop:Few}`.
- Section 3 (`\label{Sect: extr}`): lower/upper $av_0$ bounds (line 406) and `\label{Pro:avo}`.
- Section 4 (`\label{sect:tree}`): $\sigma_0(E_m) = 2^m$ and $S_0(E_m) = m 2^{m-1}$ (line 942).
-/

public section

namespace Papers.arxiv_2510_23670

open Finset SimpleGraph

section EmptyType

variable {V : Type*} [Fintype V]

/-- On an empty vertex type, $\sigma_0(G) = 1$. -/
theorem sigma_zero_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : sigma G 0 = 1 := by
  have huniv : nearlyIndepSets G 0 = {∅} := by
    ext S
    simp only [mem_nearlyIndepSets, isNearlyIndepSet_zero_iff, Finset.mem_singleton]
    have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
    subst hS
    simp [SimpleGraph.isIndepSet_iff]
  rw [sigma_def, huniv, Finset.card_singleton]

/-- On an empty vertex type, $S_0(G) = 0$. -/
theorem sizeSum_zero_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : sizeSum G 0 = 0 := by
  have huniv : nearlyIndepSets G 0 = {∅} := by
    ext S
    simp only [mem_nearlyIndepSets, isNearlyIndepSet_zero_iff, Finset.mem_singleton]
    have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
    subst hS
    simp [SimpleGraph.isIndepSet_iff]
  rw [sizeSum_def, huniv, Finset.sum_singleton, Finset.card_empty]

/-- On an empty vertex type, $av_0(G) = 0$. -/
theorem avgSize_zero_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : avgSize G 0 = 0 := by
  simp [avgSize_def, sizeSum_zero_of_isEmpty G]

end EmptyType

section EdgelessGraph

variable {V : Type*} [Fintype V]

private lemma nearlyIndepSets_zero_bot :
    nearlyIndepSets (⊥ : SimpleGraph V) 0 = Finset.univ := by
  ext S
  simp [SimpleGraph.isIndepSet_iff, Set.Pairwise]

/-- The edgeless graph $E_n$ has $\sigma_0(E_n) = 2^n$. -/
theorem sigma_zero_bot : sigma (⊥ : SimpleGraph V) 0 = 2 ^ Fintype.card V := by
  rw [sigma_def, nearlyIndepSets_zero_bot, Finset.card_univ, Fintype.card_finset]

private lemma two_mul_sizeSum_zero_bot :
    2 * sizeSum (⊥ : SimpleGraph V) 0 = Fintype.card V * 2 ^ Fintype.card V := by
  classical
  rw [sizeSum_def, nearlyIndepSets_zero_bot]
  have hcomp :
      ∑ S : Finset V, S.card = ∑ S : Finset V, (Sᶜ : Finset V).card := by
    refine Fintype.sum_equiv (Equiv.ofBijective (fun S : Finset V ↦ Sᶜ)
      ⟨fun _ _ h ↦ compl_injective h, fun T ↦ ⟨Tᶜ, compl_compl T⟩⟩) _ _ ?_
    intro S
    exact (congrArg Finset.card (compl_compl S)).symm
  have hadd :
      (∑ S : Finset V, S.card) + (∑ S : Finset V, (Sᶜ : Finset V).card) =
        ∑ _S : Finset V, Fintype.card V := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.card_compl]
    have hle := Finset.card_le_univ S
    omega
  rw [← hcomp, ← two_mul, Finset.sum_const, Finset.card_univ, Fintype.card_finset,
    smul_eq_mul] at hadd
  linarith

/-- The edgeless graph $E_n$ has $S_0(E_n) = n \cdot 2^{n - 1}$. -/
theorem sizeSum_zero_bot :
    sizeSum (⊥ : SimpleGraph V) 0 = Fintype.card V * 2 ^ (Fintype.card V - 1) := by
  have h2 := two_mul_sizeSum_zero_bot (V := V)
  cases hc : Fintype.card V with
  | zero =>
    rw [hc] at h2
    omega
  | succ m =>
    rw [hc, pow_succ', ← mul_assoc, mul_comm (m + 1) 2, mul_assoc] at h2
    simp only [Nat.add_sub_cancel]
    omega

/-- The edgeless graph $E_n$ has $av_0(E_n) = n / 2$. -/
theorem avgSize_zero_bot : avgSize (⊥ : SimpleGraph V) 0 = (Fintype.card V : ℚ) / 2 := by
  have h2 : (2 : ℚ) * (sizeSum (⊥ : SimpleGraph V) 0 : ℚ) =
      (Fintype.card V : ℚ) * (2 ^ Fintype.card V : ℚ) := by
    exact_mod_cast two_mul_sizeSum_zero_bot (V := V)
  have hpow : (2 ^ Fintype.card V : ℚ) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [avgSize_def, sigma_zero_bot]
  push_cast
  field_simp
  linarith

/-- The edgeless graph $E_n$ has $\sigma_1(E_n) = 0$. -/
theorem sigma_one_bot : sigma (⊥ : SimpleGraph V) 1 = 0 :=
  sigma_one_eq_zero_of_eq_bot (⊥ : SimpleGraph V) rfl

/-- The edgeless graph $E_n$ has $S_1(E_n) = 0$. -/
theorem sizeSum_one_bot : sizeSum (⊥ : SimpleGraph V) 1 = 0 :=
  sizeSum_one_eq_zero_of_eq_bot (⊥ : SimpleGraph V) rfl

end EdgelessGraph

section CompleteAndStarGraphs

variable {V : Type*}

private lemma isIndepSet_top_iff (S : Finset V) :
    (⊤ : SimpleGraph V).IsIndepSet (S : Set V) ↔ S = ∅ ∨ ∃ v : V, S = {v} := by
  rw [SimpleGraph.isIndepSet_iff]
  constructor
  · intro h
    by_cases hemp : S = ∅
    · exact Or.inl hemp
    · right
      obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      refine ⟨v, ?_⟩
      ext w
      simp only [Finset.mem_singleton]
      refine ⟨fun hw ↦ ?_, fun hw ↦ hw ▸ hv⟩
      by_contra hne
      exact h (Finset.mem_coe.mpr hw) (Finset.mem_coe.mpr hv) hne hne
  · rintro (rfl | ⟨v, rfl⟩)
    · simp
    · intro a ha b hb hab _
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
      exact hab (ha.trans hb.symm)

private lemma starGraph_delete_center_eq_bot (r : V) :
    deleteVerts (SimpleGraph.starGraph r) {r} = ⊥ := by
  ext ⟨a, ha⟩ ⟨b, hb⟩
  simp only [SimpleGraph.induce_adj, SimpleGraph.starGraph_adj, SimpleGraph.bot_adj, iff_false]
  simp only [Finset.coe_singleton, Set.mem_compl_iff, Set.mem_singleton_iff] at ha hb
  rintro ⟨_, rfl | rfl⟩
  · exact ha rfl
  · exact hb rfl

variable [Fintype V]

private lemma nearlyIndepSets_zero_top [DecidableEq V] :
    nearlyIndepSets (⊤ : SimpleGraph V) 0 =
      insert ∅ (Finset.univ.image (fun v : V ↦ ({v} : Finset V))) := by
  ext S
  simp only [mem_nearlyIndepSets, isNearlyIndepSet_zero_iff, isIndepSet_top_iff,
    Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, eq_comm]

/-- The complete graph $K_n$ has $\sigma_0(K_n) = n + 1$. -/
theorem sigma_zero_top : sigma (⊤ : SimpleGraph V) 0 = Fintype.card V + 1 := by
  classical
  rw [sigma_def, nearlyIndepSets_zero_top, Finset.card_insert_of_notMem,
    Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ]
  simp

/-- The complete graph $K_n$ has $S_0(K_n) = n$. -/
theorem sizeSum_zero_top : sizeSum (⊤ : SimpleGraph V) 0 = Fintype.card V := by
  classical
  rw [sizeSum_def, nearlyIndepSets_zero_top, Finset.sum_insert,
    Finset.sum_image (fun _ _ _ _ h ↦ Finset.singleton_injective h)]
  · simp
  · simp

/-- The complete graph $K_n$ has $av_0(K_n) = n / (n + 1)$. -/
theorem avgSize_zero_top :
    avgSize (⊤ : SimpleGraph V) 0 = (Fintype.card V : ℚ) / (Fintype.card V + 1) := by
  rw [avgSize_def, sizeSum_zero_top, sigma_zero_top]
  push_cast
  rfl

private lemma closedNeighborFinset_starGraph_center [DecidableEq V] (r : V) :
    (SimpleGraph.starGraph r).closedNeighborFinset r = Finset.univ := by
  ext w
  simp only [SimpleGraph.mem_closedNeighborFinset, SimpleGraph.starGraph_adj, Finset.mem_univ,
    iff_true]
  by_cases h : w = r
  · exact Or.inl h
  · exact Or.inr ⟨Ne.symm h, Or.inl trivial⟩

private lemma edgeNeighborFinset_starGraph_center [DecidableEq V] (r u : V) (hru : r ≠ u) :
    edgeNeighborFinset (SimpleGraph.starGraph r) s(r, u) = Finset.univ := by
  have hadj : (SimpleGraph.starGraph r).Adj r u :=
    SimpleGraph.starGraph_adj.mpr ⟨hru, Or.inl rfl⟩
  rw [edgeNeighborFinset_mk, ← closedNeighborFinset_union_of_adj _ hadj,
    closedNeighborFinset_starGraph_center]
  simp

private lemma isEmpty_compl_univ : IsEmpty ↥(((Finset.univ : Finset V) : Set V)ᶜ) :=
  ⟨fun ⟨x, hx⟩ ↦ hx (by simp)⟩

private lemma card_neighborFinset_starGraph_center [DecidableEq V] (r : V) :
    ((SimpleGraph.starGraph r).neighborFinset r).card = Fintype.card V - 1 := by
  have hnf : (SimpleGraph.starGraph r).neighborFinset r = Finset.univ.erase r := by
    ext u
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.starGraph_adj, Finset.mem_erase,
      Finset.mem_univ, and_true, ne_comm]
    tauto
  rw [hnf, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]

/-- The star graph $S_n$ on $n = |V|$ vertices satisfies $\sigma_1(S_n) = n - 1$. -/
theorem sigma_one_starGraph (r : V) :
    sigma (SimpleGraph.starGraph r) 1 = Fintype.card V - 1 := by
  classical
  rw [sigma_one_eq_delete_vertex (SimpleGraph.starGraph r) r]
  have h1 : sigma (deleteVerts (SimpleGraph.starGraph r) {r}) 1 = 0 := by
    rw [starGraph_delete_center_eq_bot]
    exact sigma_one_bot
  have h2 : sigma (deleteVerts (SimpleGraph.starGraph r)
      ((SimpleGraph.starGraph r).closedNeighborFinset r)) 1 = 0 := by
    rw [closedNeighborFinset_starGraph_center]
    have : IsEmpty ↥(((Finset.univ : Finset V) : Set V)ᶜ) := isEmpty_compl_univ
    exact sigma_one_eq_zero_of_eq_bot _ (Subsingleton.elim _ _)
  have h3 : ∑ u ∈ (SimpleGraph.starGraph r).neighborFinset r,
      sigma (deleteVerts (SimpleGraph.starGraph r)
        (edgeNeighborFinset (SimpleGraph.starGraph r) s(r, u))) 0 =
      ((SimpleGraph.starGraph r).neighborFinset r).card := by
    have hconst : ∑ _u ∈ (SimpleGraph.starGraph r).neighborFinset r, (1 : ℕ) =
        ((SimpleGraph.starGraph r).neighborFinset r).card := by simp
    rw [← hconst]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hru : r ≠ u :=
      (SimpleGraph.starGraph r).ne_of_adj ((SimpleGraph.mem_neighborFinset _ r u).mp hu)
    rw [edgeNeighborFinset_starGraph_center r u hru]
    have : IsEmpty ↥(((Finset.univ : Finset V) : Set V)ᶜ) := isEmpty_compl_univ
    exact sigma_zero_of_isEmpty _
  rw [h1, h2, h3, card_neighborFinset_starGraph_center, zero_add, zero_add]

/-- The star graph $S_n$ on $n = |V|$ vertices satisfies $S_1(S_n) = 2(n - 1)$. -/
theorem sizeSum_one_starGraph (r : V) :
    sizeSum (SimpleGraph.starGraph r) 1 = 2 * (Fintype.card V - 1) := by
  classical
  rw [sizeSum_one_eq_delete_vertex (SimpleGraph.starGraph r) r]
  have h1 : sizeSum (deleteVerts (SimpleGraph.starGraph r) {r}) 1 = 0 := by
    rw [starGraph_delete_center_eq_bot]
    exact sizeSum_one_bot
  have h2a : sigma (deleteVerts (SimpleGraph.starGraph r)
      ((SimpleGraph.starGraph r).closedNeighborFinset r)) 1 = 0 := by
    rw [closedNeighborFinset_starGraph_center]
    have : IsEmpty ↥(((Finset.univ : Finset V) : Set V)ᶜ) := isEmpty_compl_univ
    exact sigma_one_eq_zero_of_eq_bot _ (Subsingleton.elim _ _)
  have h2b : sizeSum (deleteVerts (SimpleGraph.starGraph r)
      ((SimpleGraph.starGraph r).closedNeighborFinset r)) 1 = 0 := by
    rw [closedNeighborFinset_starGraph_center]
    have : IsEmpty ↥(((Finset.univ : Finset V) : Set V)ᶜ) := isEmpty_compl_univ
    exact sizeSum_one_eq_zero_of_eq_bot _ (Subsingleton.elim _ _)
  have h3 : ∑ u ∈ (SimpleGraph.starGraph r).neighborFinset r,
      (2 * sigma (deleteVerts (SimpleGraph.starGraph r)
        (edgeNeighborFinset (SimpleGraph.starGraph r) s(r, u))) 0 +
      sizeSum (deleteVerts (SimpleGraph.starGraph r)
        (edgeNeighborFinset (SimpleGraph.starGraph r) s(r, u))) 0) =
      2 * ((SimpleGraph.starGraph r).neighborFinset r).card := by
    have hconst : ∑ _u ∈ (SimpleGraph.starGraph r).neighborFinset r, (2 : ℕ) =
        2 * ((SimpleGraph.starGraph r).neighborFinset r).card := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hru : r ≠ u :=
      (SimpleGraph.starGraph r).ne_of_adj ((SimpleGraph.mem_neighborFinset _ r u).mp hu)
    rw [edgeNeighborFinset_starGraph_center r u hru]
    have : IsEmpty ↥(((Finset.univ : Finset V) : Set V)ᶜ) := isEmpty_compl_univ
    rw [sigma_zero_of_isEmpty, sizeSum_zero_of_isEmpty]
  rw [h1, h2a, h2b, h3, card_neighborFinset_starGraph_center]
  omega

/-- Every star graph $S_n$ with $n \ge 2$ vertices satisfies $av_1(S_n) = 2$. -/
theorem avgSize_one_starGraph (r : V) (hn : 2 ≤ Fintype.card V) :
    avgSize (SimpleGraph.starGraph r) 1 = 2 := by
  have hpos : (Fintype.card V - 1 : ℚ) ≠ 0 := by
    have h1 : (1 : ℚ) ≤ (Fintype.card V : ℚ) - 1 := by
      have : (2 : ℚ) ≤ Fintype.card V := by exact_mod_cast hn
      linarith
    linarith
  rw [avgSize_def, sizeSum_one_starGraph, sigma_one_starGraph]
  have hle : 1 ≤ Fintype.card V := by omega
  push_cast [hle]
  field_simp

private lemma edgeNeighborFinset_top [DecidableEq V] {e : Sym2 V}
    (he : e ∈ (⊤ : SimpleGraph V).edgeFinset) :
    edgeNeighborFinset (⊤ : SimpleGraph V) e = Finset.univ := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := SimpleGraph.mem_edgeFinset.mp he
    ext w
    simp only [edgeNeighborFinset_mk, Finset.mem_union, SimpleGraph.mem_neighborFinset,
      SimpleGraph.top_adj, Finset.mem_univ, iff_true]
    by_cases h : v = w
    · exact Or.inr (h ▸ huv)
    · exact Or.inl h

/-- The complete graph $K_n$ satisfies $\sigma_1(K_n) = \binom{n}{2}$. -/
theorem sigma_one_top : sigma (⊤ : SimpleGraph V) 1 = (Fintype.card V).choose 2 := by
  classical
  rw [sigma_one_eq_sum_edges, ← SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  have hconst : ∑ _e ∈ (⊤ : SimpleGraph V).edgeFinset, (1 : ℕ) =
      (⊤ : SimpleGraph V).edgeFinset.card := by simp
  rw [← hconst]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [edgeNeighborFinset_top he]
  have : IsEmpty ↥(((Finset.univ : Finset V) : Set V)ᶜ) := isEmpty_compl_univ
  exact sigma_zero_of_isEmpty _

/-- Rational form of $\sigma_1(K_n) = n(n - 1)/2$. -/
theorem sigma_one_top_rat :
    (sigma (⊤ : SimpleGraph V) 1 : ℚ) =
      (Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1) / 2 := by
  have h2 : 2 * sigma (⊤ : SimpleGraph V) 1 = Fintype.card V * (Fintype.card V - 1) := by
    rw [sigma_one_top, Nat.choose_two_right,
      Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
  cases hc : Fintype.card V with
  | zero =>
    rw [hc] at h2
    have h0 : sigma (⊤ : SimpleGraph V) 1 = 0 := by omega
    simp [h0]
  | succ m =>
    have h2q : (2 : ℚ) * (sigma (⊤ : SimpleGraph V) 1 : ℚ) =
        ((m + 1 : ℕ) : ℚ) * (m : ℚ) := by
      rw [hc, Nat.add_sub_cancel] at h2
      exact_mod_cast h2
    push_cast at h2q ⊢
    linarith

/-- The complete graph $K_n$ satisfies $S_1(K_n) = n(n - 1)$. -/
theorem sizeSum_one_top :
    sizeSum (⊤ : SimpleGraph V) 1 = Fintype.card V * (Fintype.card V - 1) := by
  classical
  rw [sizeSum_one_eq_sum_edges]
  have hsum :
      ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset,
        (2 * sigma (deleteVerts (⊤ : SimpleGraph V)
          (edgeNeighborFinset (⊤ : SimpleGraph V) e)) 0 +
        sizeSum (deleteVerts (⊤ : SimpleGraph V)
          (edgeNeighborFinset (⊤ : SimpleGraph V) e)) 0) =
      2 * (⊤ : SimpleGraph V).edgeFinset.card := by
    have hconst : ∑ _e ∈ (⊤ : SimpleGraph V).edgeFinset, (2 : ℕ) =
        2 * (⊤ : SimpleGraph V).edgeFinset.card := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [edgeNeighborFinset_top he]
    have : IsEmpty ↥(((Finset.univ : Finset V) : Set V)ᶜ) := isEmpty_compl_univ
    rw [sigma_zero_of_isEmpty, sizeSum_zero_of_isEmpty]
  rw [hsum, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Nat.choose_two_right,
    Nat.mul_div_cancel' (Nat.even_mul_pred_self _ |>.two_dvd)]

/-- Every complete graph $K_n$ with $n \ge 2$ vertices satisfies $av_1(K_n) = 2$. -/
theorem avgSize_one_top (hn : 2 ≤ Fintype.card V) :
    avgSize (⊤ : SimpleGraph V) 1 = 2 := by
  rw [avgSize_def, sizeSum_one_top, sigma_one_top_rat]
  have h1 : 1 ≤ Fintype.card V := by omega
  have hne1 : (Fintype.card V : ℚ) ≠ 0 := by
    have : (2 : ℚ) ≤ Fintype.card V := by exact_mod_cast hn
    linarith
  have hne2 : (Fintype.card V : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ Fintype.card V := by exact_mod_cast hn
    linarith
  push_cast [h1]
  field_simp

end CompleteAndStarGraphs

section AvgZeroBounds

/-- Every finite simple graph $G$ on $n$ vertices satisfies $av_0(G) \ge av_0(K_n) = n/(n+1)$. -/
theorem avgSize_zero_ge_top {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (Fintype.card V : ℚ) / (Fintype.card V + 1) ≤ avgSize G 0 := by
  classical
  have hsig_pos : (0 : ℚ) < (sigma G 0 : ℚ) := Nat.cast_pos.mpr (sigma_zero_pos G)
  have hden_pos : (0 : ℚ) < (Fintype.card V : ℚ) + 1 := by positivity
  rw [avgSize_def, div_le_div_iff₀ hden_pos hsig_pos]
  suffices hnat : Fintype.card V * sigma G 0 ≤ sizeSum G 0 * (Fintype.card V + 1) by
    exact_mod_cast hnat
  let A : Finset (Finset V) :=
    insert ∅ (Finset.univ.image (fun v : V ↦ ({v} : Finset V)))
  let B : Finset (Finset V) := (nearlyIndepSets G 0) \ A
  have hA_sub : A ⊆ nearlyIndepSets G 0 := by
    intro S hS
    simp only [A, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hS
    rw [mem_nearlyIndepSets, isNearlyIndepSet_zero_iff]
    rcases hS with rfl | ⟨v, rfl⟩
    · simp
    · intro a ha b hb hab _
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
      exact hab (ha.trans hb.symm)
  have hdisj : Disjoint A B := Finset.disjoint_sdiff
  have hunion : A ∪ B = nearlyIndepSets G 0 := Finset.union_sdiff_of_subset hA_sub
  have hA_card : A.card = Fintype.card V + 1 := by
    rw [Finset.card_insert_of_notMem,
      Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ]
    simp
  have hA_sum : ∑ S ∈ A, S.card = Fintype.card V := by
    rw [Finset.sum_insert,
      Finset.sum_image (fun _ _ _ _ h ↦ Finset.singleton_injective h)]
    · simp
    · simp
  have hB_card : ∀ S ∈ B, 2 ≤ S.card := by
    intro S hS
    simp only [B, A, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
      true_and, not_or, not_exists] at hS
    have hne0 : S.card ≠ 0 := fun hc ↦ hS.2.1 (Finset.card_eq_zero.mp hc)
    have hne1 : S.card ≠ 1 := by
      intro hc
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hc
      exact hS.2.2 v hv.symm
    omega
  have hsig : sigma G 0 = (Fintype.card V + 1) + B.card := by
    rw [sigma_def, ← hunion, Finset.card_union_of_disjoint hdisj, hA_card]
  have hsum : sizeSum G 0 = Fintype.card V + ∑ S ∈ B, S.card := by
    rw [sizeSum_def, ← hunion, Finset.sum_union hdisj, hA_sum]
  have hB_ge : 2 * B.card ≤ ∑ S ∈ B, S.card := by
    have hconst : ∑ _S ∈ B, (2 : ℕ) = 2 * B.card := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    exact Finset.sum_le_sum fun S hS ↦ hB_card S hS
  rw [hsig, hsum]
  nlinarith

/-- The cardinality of the complement subtype of a finset $A \subseteq V$ equals $|V| - |A|$. -/
theorem card_compl_finset {V : Type*} [Fintype V] [DecidableEq V] (A : Finset V) :
    Fintype.card ↥((A : Set V)ᶜ) = Fintype.card V - A.card := by
  classical
  have heq : Fintype.card ↥((A : Set V)ᶜ) = Fintype.card ↥(Aᶜ : Finset V) :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ by simp)
  rw [heq, Fintype.card_coe, Finset.card_compl]

private lemma two_mul_sizeSum_zero_le_aux :
    ∀ n : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V), Fintype.card V = n →
      2 * sizeSum G 0 ≤ n * sigma G 0 ∧ (G ≠ ⊥ → 2 * sizeSum G 0 < n * sigma G 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard
    classical
    cases n with
    | zero =>
      have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
      refine ⟨by rw [sizeSum_zero_of_isEmpty]; simp, fun hne ↦ (hne (Subsingleton.elim _ _)).elim⟩
    | succ m =>
      have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨v⟩ := hneV
      have hsig := sigma_zero_eq_delete_vertex G v
      have hsum := sizeSum_zero_eq_delete_vertex G v
      have hc1 : Fintype.card ↥(({v} : Finset V)ᶜ : Set V) = m := by
        rw [card_compl_finset, Finset.card_singleton, hcard]
        omega
      have hc2 : Fintype.card ↥((G.closedNeighborFinset v : Set V)ᶜ) = m - G.degree v := by
        rw [card_compl_finset, card_closedNeighborFinset, hcard]
        omega
      have hdeg_le : G.degree v ≤ m := by
        have hle : (G.closedNeighborFinset v).card ≤ Fintype.card V := Finset.card_le_univ _
        rw [card_closedNeighborFinset, hcard] at hle
        omega
      have ih1 := ih m (by omega) (deleteVerts G {v}) hc1
      have ih2 := ih (m - G.degree v) (by omega) (deleteVerts G (G.closedNeighborFinset v)) hc2
      by_cases hdeg0 : G.degree v = 0
      · have hNempty : G.neighborFinset v = ∅ :=
          Finset.card_eq_zero.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg0)
        have hNf : G.closedNeighborFinset v = {v} := by
          simp [SimpleGraph.closedNeighborFinset_def, hNempty]
        have hsig' : sigma G 0 = 2 * sigma (deleteVerts G {v}) 0 := by
          rw [hsig, hNf, two_mul]
        have hsum' : sizeSum G 0 = 2 * sizeSum (deleteVerts G {v}) 0 +
            sigma (deleteVerts G {v}) 0 := by
          rw [hsum, hNf, two_mul]
        refine ⟨?_, ?_⟩
        · rw [hsig', hsum']
          nlinarith [ih1.1]
        · intro hGne
          have hdel_ne : deleteVerts G {v} ≠ ⊥ := by
            intro hbot
            apply hGne
            ext a b
            simp only [SimpleGraph.bot_adj, iff_false]
            intro hadj
            have hav : a ≠ v := by
              rintro rfl
              have hmem : b ∈ G.neighborFinset a := (SimpleGraph.mem_neighborFinset G a b).mpr hadj
              rw [hNempty] at hmem
              exact Finset.notMem_empty b hmem
            have hbv : b ≠ v := by
              rintro rfl
              have hmem : a ∈ G.neighborFinset b :=
                (SimpleGraph.mem_neighborFinset G b a).mpr hadj.symm
              rw [hNempty] at hmem
              exact Finset.notMem_empty a hmem
            have hadj' : (deleteVerts G {v}).Adj ⟨a, by simpa using hav⟩ ⟨b, by simpa using hbv⟩ :=
              hadj
            rw [hbot] at hadj'
            exact hadj'
          have hlt1 := ih1.2 hdel_ne
          rw [hsig', hsum']
          nlinarith
      · have hdeg_pos : 1 ≤ G.degree v := by omega
        have hsig1_pos : 1 ≤ sigma (deleteVerts G {v}) 0 := sigma_zero_pos _
        have hmul_sub : (m - G.degree v) * sigma (deleteVerts G (G.closedNeighborFinset v)) 0 +
            G.degree v * sigma (deleteVerts G (G.closedNeighborFinset v)) 0 =
            m * sigma (deleteVerts G (G.closedNeighborFinset v)) 0 := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hdeg_le]
        have hstrict : 2 * sizeSum G 0 < (m + 1) * sigma G 0 := by
          rw [hsig, hsum]
          nlinarith [ih1.1, ih2.1, hmul_sub, hdeg_pos, hsig1_pos]
        exact ⟨le_of_lt hstrict, fun _ ↦ hstrict⟩

/-- Every finite simple graph $G$ on $n$ vertices satisfies $av_0(G) \le n / 2$. -/
theorem avgSize_zero_le_half {V : Type*} [Fintype V] (G : SimpleGraph V) :
    avgSize G 0 ≤ (Fintype.card V : ℚ) / 2 := by
  have hnat := (two_mul_sizeSum_zero_le_aux (Fintype.card V) G rfl).1
  have hq : (2 : ℚ) * (sizeSum G 0 : ℚ) ≤ (Fintype.card V : ℚ) * (sigma G 0 : ℚ) := by
    exact_mod_cast hnat
  have hsig_pos : (0 : ℚ) < (sigma G 0 : ℚ) := Nat.cast_pos.mpr (sigma_zero_pos G)
  rw [avgSize_def, div_le_div_iff₀ hsig_pos (by norm_num : (0 : ℚ) < 2)]
  linarith

/-- For every non-edgeless finite simple graph $G$ on $n$ vertices,
$av_0(G) < av_0(E_n) = n / 2$. -/
theorem avgSize_zero_lt_half_of_ne_bot {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G ≠ ⊥) :
    avgSize G 0 < (Fintype.card V : ℚ) / 2 := by
  have hnat := (two_mul_sizeSum_zero_le_aux (Fintype.card V) G rfl).2 hG
  have hq : (2 : ℚ) * (sizeSum G 0 : ℚ) < (Fintype.card V : ℚ) * (sigma G 0 : ℚ) := by
    exact_mod_cast hnat
  have hsig_pos : (0 : ℚ) < (sigma G 0 : ℚ) := Nat.cast_pos.mpr (sigma_zero_pos G)
  rw [avgSize_def, div_lt_div_iff₀ hsig_pos (by norm_num : (0 : ℚ) < 2)]
  linarith

/-- For every non-edgeless finite simple graph $G$, $av_0(G) < av_0(E_n)$. -/
theorem avgSize_zero_lt_bot_of_ne_bot {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G ≠ ⊥) :
    avgSize G 0 < avgSize (⊥ : SimpleGraph V) 0 := by
  rw [avgSize_zero_bot]
  exact avgSize_zero_lt_half_of_ne_bot G hG

/-- A finite simple graph $G$ on $n$ vertices attains $av_0(G) = n / 2$ if and only if $G$ is
edgeless. -/
theorem avgSize_zero_eq_half_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    avgSize G 0 = (Fintype.card V : ℚ) / 2 ↔ G = ⊥ := by
  constructor
  · intro h
    by_contra hne
    exact (ne_of_lt (avgSize_zero_lt_half_of_ne_bot G hne)) h
  · rintro rfl
    exact avgSize_zero_bot

end AvgZeroBounds

end Papers.arxiv_2510_23670
