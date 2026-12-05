module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Wouter Cames van Batenburg,
   Daniel W. Cranston, Jan van den Heuvel, Ross J. Kang, "Reconfiguration of List Colourings",
   arXiv:2505.08020, https://arxiv.org/abs/2505.08020. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_08020.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Few Frozen Colourings

Formalizes the exponential upper bound on the fraction of frozen `+1`-list colourings of a
connected non-complete graph, together with the non-emptiness of unfrozen colourings and the
asymptotic vanishing bound when `Δ = o(n^{1/4})`, using standard Lean axioms only.

## Main declarations

- `finite_respectsList`, `finite_frozen`, `finite_unfrozen`, `natCard_frozen_add_unfrozen`,
  `natCard_respectsList_pos`: finiteness, partition identity, and positivity for list colourings.
- `natCard_frozen_mul_pow_le`: combinatorial bound `2 ^ s * |C^f(G, L)| ≤ |C(G, L)|` with
  `|V| ≤ s * Δ ^ 4`.
- `frozen_ratio_le_rpow`: Lemma `lem:exp_nonfrozen_swap`, proving
  `|C^f(G, L)| / |C(G, L)| ≤ 2 ^ (-n / Δ ^ 4)` for connected non-complete `G` with `+1`-list `L`.
- `exists_unfrozen_of_ne_top_of_isPlusList`: every connected non-complete graph with a `+1`-list
  admits an unfrozen proper `L`-colouring.
- `frozen_ratio_tendsto_zero`, `frozen_to_unfrozen_ratio_tendsto_zero`: Main Theorem item 2
  asymptotic vanishing of frozen colourings when `Δ = o(n^{1/4})`.

## Source correspondence

Corresponds to `arXiv:2505.08020` (`arXiv-version.tex`):
- Main Theorem item 2 (line 180): `frozen_ratio_tendsto_zero`,
  `frozen_to_unfrozen_ratio_tendsto_zero`.
- Subsection "Few Frozen Colourings", Lemma `\label{lem:exp_nonfrozen_swap}` (lines 1409-1443):
  `natCard_frozen_mul_pow_le`, `frozen_ratio_le_rpow`, `exists_unfrozen_of_ne_top_of_isPlusList`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_08020

open SimpleGraph Finset Filter Asymptotics
open scoped Topology

section FinitenessAndCounts

variable {V α : Type*}

/-- Proper `L`-colourings of a finite graph form a finite type (without assuming `Finite α`). -/
theorem finite_respectsList [Finite V] {G : SimpleGraph V} (L : V → Finset α) :
    Finite {c : G.Coloring α // c.RespectsList L} := by
  let f : {c : G.Coloring α // c.RespectsList L} → ∀ v : V, ↥(L v) :=
    fun c v ↦ ⟨c.1 v, c.2 v⟩
  have hf : Function.Injective f := fun c₁ c₂ h ↦
    Subtype.ext (DFunLike.ext _ _ fun v ↦ congrArg Subtype.val (congrFun h v))
  exact Finite.of_injective f hf

/-- Frozen proper `L`-colourings of a finite graph form a finite type. -/
theorem finite_frozen [Finite V] {G : SimpleGraph V} (L : V → Finset α) :
    Finite {c : G.Coloring α // c.RespectsList L ∧ IsColoringFrozen G L c} := by
  have : Finite {c : G.Coloring α // c.RespectsList L} := finite_respectsList L
  exact Finite.of_injective (fun c ↦ (⟨c.1, c.2.1⟩ : {c : G.Coloring α // c.RespectsList L}))
    (by rintro ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ h; simpa using h)

/-- Unfrozen proper `L`-colourings of a finite graph form a finite type. -/
theorem finite_unfrozen [Finite V] {G : SimpleGraph V} (L : V → Finset α) :
    Finite {c : G.Coloring α // c.RespectsList L ∧ IsColoringUnfrozen G L c} := by
  have : Finite {c : G.Coloring α // c.RespectsList L} := finite_respectsList L
  exact Finite.of_injective (fun c ↦ (⟨c.1, c.2.1⟩ : {c : G.Coloring α // c.RespectsList L}))
    (by rintro ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ h; simpa using h)

/-- The counts of frozen and unfrozen proper `L`-colourings sum to the total number of proper
`L`-colourings. -/
theorem natCard_frozen_add_unfrozen [Finite V] {G : SimpleGraph V} (L : V → Finset α) :
    Nat.card {c : G.Coloring α // c.RespectsList L ∧ IsColoringFrozen G L c} +
      Nat.card {c : G.Coloring α // c.RespectsList L ∧ IsColoringUnfrozen G L c} =
      Nat.card {c : G.Coloring α // c.RespectsList L} := by
  classical
  have hfinF : Finite {c : G.Coloring α // c.RespectsList L ∧ IsColoringFrozen G L c} :=
    finite_frozen L
  have hfinU : Finite {c : G.Coloring α // c.RespectsList L ∧ IsColoringUnfrozen G L c} :=
    finite_unfrozen L
  let e : {c : G.Coloring α // c.RespectsList L ∧ IsColoringFrozen G L c} ⊕
      {c : G.Coloring α // c.RespectsList L ∧ IsColoringUnfrozen G L c} ≃
      {c : G.Coloring α // c.RespectsList L} :=
    { toFun := Sum.elim (fun c ↦ ⟨c.1, c.2.1⟩) (fun c ↦ ⟨c.1, c.2.1⟩)
      invFun := fun c ↦
        if h : IsColoringUnfrozen G L c.1 then Sum.inr ⟨c.1, c.2, h⟩
        else Sum.inl ⟨c.1, c.2, h⟩
      left_inv := fun x ↦ by
        cases x with
        | inl c =>
          dsimp
          split_ifs with h
          · exact absurd h c.2.2
          · rfl
        | inr c =>
          dsimp
          split_ifs with h
          · rfl
          · exact absurd c.2.2 h
      right_inv := fun c ↦ by
        dsimp
        split_ifs <;> rfl }
  rw [← Nat.card_sum, Nat.card_congr e]

/-- Every finite graph with a `+1`-list assignment admits at least one proper `L`-colouring. -/
theorem natCard_respectsList_pos [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (hplus : IsPlusList G L 1) :
    0 < Nat.card {c : G.Coloring α // c.RespectsList L} := by
  have hfin : Finite {c : G.Coloring α // c.RespectsList L} := finite_respectsList L
  let c₀ : (G.induce ((∅ : Finset V) : Set V)).Coloring α :=
    Coloring.mk (fun v ↦ (Finset.notMem_empty v.1 v.2).elim)
      fun {u _} _ ↦ (Finset.notMem_empty u.1 u.2).elim
  have hc₀ : c₀.RespectsList (fun v ↦ L v.1) := fun v ↦ (Finset.notMem_empty v.1 v.2).elim
  obtain ⟨c, hcL, _⟩ := exists_respectsList_extending_all hplus ∅ c₀ hc₀
  have hne : Nonempty {c : G.Coloring α // c.RespectsList L} := ⟨⟨c, hcL⟩⟩
  exact Nat.card_pos

end FinitenessAndCounts

section GraphGeometry

variable {V : Type*}

private lemma exists_ne_not_adj_of_ne_top {G : SimpleGraph V} (hne : G ≠ ⊤) :
    ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
  by_contra h
  push Not at h
  apply hne
  ext u v
  simp only [top_adj]
  exact ⟨fun hadj ↦ hadj.ne, h u v⟩

private lemma two_le_maxDegree_of_connected_of_ne_top [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hne : G ≠ ⊤) : 2 ≤ G.maxDegree := by
  classical
  obtain ⟨u, v, huv_ne, huv_nadj⟩ := exists_ne_not_adj_of_ne_top hne
  have hdist : 1 < G.dist u v := hconn.one_lt_dist_of_ne_of_not_adj huv_ne huv_nadj
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  obtain ⟨x, a, b, hxa, hab, _, hxb⟩ := SimpleGraph.Walk.exists_adj_adj_not_adj_ne hp hdist
  have hsub : ({x, b} : Finset V) ⊆ G.neighborFinset a := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact (G.mem_neighborFinset a z).mpr hxa.symm
    · rw [Finset.mem_singleton.mp hz']
      exact (G.mem_neighborFinset a b).mpr hab
  have hcard : 2 ≤ (G.neighborFinset a).card := by
    calc 2 = ({x, b} : Finset V).card := (Finset.card_pair hxb).symm
      _ ≤ (G.neighborFinset a).card := Finset.card_le_card hsub
  rw [G.card_neighborFinset_eq_degree] at hcard
  exact hcard.trans (G.degree_le_maxDegree a)

private noncomputable def distSphere [Fintype V] (G : SimpleGraph V) (v : V) (k : ℕ) :
    Finset V := by
  classical
  exact Finset.univ.filter fun u ↦ G.dist v u = k

private noncomputable def distBall4 [Fintype V] (G : SimpleGraph V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun u ↦ G.dist v u ≤ 4

private lemma exists_adj_dist_eq_of_dist_eq_succ {G : SimpleGraph V} (hconn : G.Connected)
    {v u : V} {k : ℕ} (hdist : G.dist v u = k + 1) :
    ∃ w : V, G.Adj u w ∧ G.dist v w = k := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  have hp_len : p.length = k + 1 := by rw [hp, G.dist_comm, hdist]
  cases p with
  | nil => simp at hp_len
  | @cons _ w _ huw q =>
    simp only [Walk.length_cons, Nat.add_right_cancel_iff] at hp_len
    refine ⟨w, huw, ?_⟩
    have hle : G.dist v w ≤ k := by
      rw [G.dist_comm]
      exact (G.dist_le q).trans hp_len.le
    have htri : G.dist v u ≤ G.dist v w + G.dist w u := hconn.dist_triangle
    have hwu : G.dist w u = 1 := G.dist_eq_one_iff_adj.mpr huw.symm
    omega

private lemma card_distSphere_zero [Fintype V] {G : SimpleGraph V} (hconn : G.Connected) (v : V) :
    (distSphere G v 0).card = 1 := by
  classical
  have heq : distSphere G v 0 = {v} := by
    ext u
    simp only [distSphere, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      hconn.dist_eq_zero_iff, eq_comm]
  rw [heq, Finset.card_singleton]

private lemma card_distSphere_one [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (v : V) :
    (distSphere G v 1).card ≤ G.maxDegree := by
  classical
  have heq : distSphere G v 1 = G.neighborFinset v := by
    ext u
    simp only [distSphere, Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborFinset,
      G.dist_eq_one_iff_adj]
  rw [heq, G.card_neighborFinset_eq_degree]
  exact G.degree_le_maxDegree v

private lemma card_distSphere_succ_succ [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (v : V) (k : ℕ) :
    (distSphere G v (k + 2)).card ≤ (distSphere G v (k + 1)).card * (G.maxDegree - 1) := by
  classical
  have hsub : distSphere G v (k + 2) ⊆
      (distSphere G v (k + 1)).biUnion
        (fun w ↦ G.neighborFinset w ∩ distSphere G v (k + 2)) := by
    intro u hu
    have hdu : G.dist v u = k + 2 := (Finset.mem_filter.mp hu).2
    obtain ⟨w, huw, hdw⟩ := exists_adj_dist_eq_of_dist_eq_succ hconn hdu
    refine Finset.mem_biUnion.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hdw⟩, ?_⟩
    exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w u).mpr huw.symm, hu⟩
  have hstep : ∀ w ∈ distSphere G v (k + 1),
      (G.neighborFinset w ∩ distSphere G v (k + 2)).card ≤ G.maxDegree - 1 := by
    intro w hw
    have hdw : G.dist v w = k + 1 := (Finset.mem_filter.mp hw).2
    obtain ⟨p, hwp, hdp⟩ := exists_adj_dist_eq_of_dist_eq_succ hconn hdw
    have hp_mem : p ∈ G.neighborFinset w := (G.mem_neighborFinset w p).mpr hwp
    have hsub_erase : G.neighborFinset w ∩ distSphere G v (k + 2) ⊆
        (G.neighborFinset w).erase p := by
      intro u hu
      obtain ⟨huN, huS⟩ := Finset.mem_inter.mp hu
      have hdu : G.dist v u = k + 2 := (Finset.mem_filter.mp huS).2
      refine Finset.mem_erase.mpr ⟨fun hup ↦ ?_, huN⟩
      subst hup
      omega
    calc (G.neighborFinset w ∩ distSphere G v (k + 2)).card
        ≤ ((G.neighborFinset w).erase p).card := Finset.card_le_card hsub_erase
      _ = (G.neighborFinset w).card - 1 := Finset.card_erase_of_mem hp_mem
      _ = G.degree w - 1 := by rw [G.card_neighborFinset_eq_degree]
      _ ≤ G.maxDegree - 1 := Nat.sub_le_sub_right (G.degree_le_maxDegree w) 1
  calc (distSphere G v (k + 2)).card
      ≤ ((distSphere G v (k + 1)).biUnion
          (fun w ↦ G.neighborFinset w ∩ distSphere G v (k + 2))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ w ∈ distSphere G v (k + 1), (G.neighborFinset w ∩ distSphere G v (k + 2)).card :=
        Finset.card_biUnion_le
    _ ≤ (distSphere G v (k + 1)).card * (G.maxDegree - 1) := by
        simpa [smul_eq_mul] using Finset.sum_le_card_nsmul _ _ _ hstep

private lemma card_distBall4_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hne : G ≠ ⊤) (v : V) :
    (distBall4 G v).card ≤ G.maxDegree ^ 4 := by
  classical
  have hΔ : 2 ≤ G.maxDegree := two_le_maxDegree_of_connected_of_ne_top hconn hne
  have hsub : distBall4 G v ⊆ (Finset.range 5).biUnion (distSphere G v) := by
    intro u hu
    have hdu : G.dist v u ≤ 4 := (Finset.mem_filter.mp hu).2
    refine Finset.mem_biUnion.mpr ⟨G.dist v u, Finset.mem_range.mpr (by omega), ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩
  have h0 : (distSphere G v 0).card = 1 := card_distSphere_zero hconn v
  have h1 : (distSphere G v 1).card ≤ G.maxDegree := card_distSphere_one v
  have h2 : (distSphere G v 2).card ≤ G.maxDegree * (G.maxDegree - 1) :=
    (card_distSphere_succ_succ hconn v 0).trans (Nat.mul_le_mul_right _ h1)
  have h3 : (distSphere G v 3).card ≤ G.maxDegree * (G.maxDegree - 1) ^ 2 := by
    calc (distSphere G v 3).card
        ≤ (distSphere G v 2).card * (G.maxDegree - 1) := card_distSphere_succ_succ hconn v 1
      _ ≤ G.maxDegree * (G.maxDegree - 1) * (G.maxDegree - 1) := Nat.mul_le_mul_right _ h2
      _ = G.maxDegree * (G.maxDegree - 1) ^ 2 := by ring
  have h4 : (distSphere G v 4).card ≤ G.maxDegree * (G.maxDegree - 1) ^ 3 := by
    calc (distSphere G v 4).card
        ≤ (distSphere G v 3).card * (G.maxDegree - 1) := card_distSphere_succ_succ hconn v 2
      _ ≤ G.maxDegree * (G.maxDegree - 1) ^ 2 * (G.maxDegree - 1) := Nat.mul_le_mul_right _ h3
      _ = G.maxDegree * (G.maxDegree - 1) ^ 3 := by ring
  have hsum : (distBall4 G v).card ≤
      1 + G.maxDegree + G.maxDegree * (G.maxDegree - 1) +
        G.maxDegree * (G.maxDegree - 1) ^ 2 + G.maxDegree * (G.maxDegree - 1) ^ 3 := by
    calc (distBall4 G v).card
        ≤ ((Finset.range 5).biUnion (distSphere G v)).card := Finset.card_le_card hsub
      _ ≤ ∑ k ∈ Finset.range 5, (distSphere G v k).card := Finset.card_biUnion_le
      _ = (distSphere G v 0).card + (distSphere G v 1).card + (distSphere G v 2).card +
            (distSphere G v 3).card + (distSphere G v 4).card := by
          simp [Finset.sum_range_succ]
      _ ≤ 1 + G.maxDegree + G.maxDegree * (G.maxDegree - 1) +
            G.maxDegree * (G.maxDegree - 1) ^ 2 + G.maxDegree * (G.maxDegree - 1) ^ 3 := by
          omega
  obtain ⟨d, hd⟩ : ∃ d : ℕ, G.maxDegree = d + 1 := ⟨G.maxDegree - 1, by omega⟩
  have halg : 1 + (d + 1) + (d + 1) * d + (d + 1) * d ^ 2 + (d + 1) * d ^ 3 ≤ (d + 1) ^ 4 := by
    have : 1 ≤ d := by omega
    nlinarith [sq_nonneg d, mul_self_nonneg d]
  rw [hd, Nat.add_sub_cancel] at hsum
  rw [hd]
  exact hsum.trans halg

private lemma exists_five_separated_covering [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hne : G ≠ ⊤) :
    ∃ I : Finset V,
      (∀ u ∈ I, ∀ v ∈ I, u ≠ v → 5 ≤ G.dist u v) ∧
      Fintype.card V ≤ I.card * G.maxDegree ^ 4 := by
  classical
  let valid : Finset (Finset V) :=
    (Finset.univ : Finset V).powerset.filter fun A ↦ ∀ u ∈ A, ∀ v ∈ A, u ≠ v → 5 ≤ G.dist u v
  have hempty : ∅ ∈ valid := by
    simp [valid]
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image valid Finset.card ⟨∅, hempty⟩
  have hsep : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → 5 ≤ G.dist u v := (Finset.mem_filter.mp hI_mem).2
  have hcov : ∀ x : V, ∃ v ∈ I, G.dist v x ≤ 4 := by
    intro x
    by_contra h
    push Not at h
    have hxI : x ∉ I := by
      intro hx
      have := h x hx
      rw [G.dist_self] at this
      omega
    have hins : insert x I ∈ valid := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with rfl | huI <;>
        rcases Finset.mem_insert.mp hv with rfl | hvI
      · exact absurd rfl huv
      · rw [G.dist_comm]; exact h v hvI
      · exact h u huI
      · exact hsep u huI v hvI huv
    have hle := hI_max (insert x I) hins
    rw [Finset.card_insert_of_notMem hxI] at hle
    omega
  have huniv : (Finset.univ : Finset V) ⊆ I.biUnion (distBall4 G) := by
    intro x _
    obtain ⟨v, hvI, hdvx⟩ := hcov x
    exact Finset.mem_biUnion.mpr ⟨v, hvI, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hdvx⟩⟩
  refine ⟨I, hsep, ?_⟩
  calc Fintype.card V = (Finset.univ : Finset V).card := rfl
    _ ≤ (I.biUnion (distBall4 G)).card := Finset.card_le_card huniv
    _ ≤ ∑ v ∈ I, (distBall4 G v).card := Finset.card_biUnion_le
    _ ≤ I.card * G.maxDegree ^ 4 := by
        simpa [smul_eq_mul] using
          Finset.sum_le_card_nsmul I (fun v ↦ (distBall4 G v).card) (G.maxDegree ^ 4)
            fun v _ ↦ card_distBall4_le hconn hne v

private noncomputable def closedNbhd (G : SimpleGraph V) (v : V) : Set V :=
  insert v (G.neighborSet v)

private lemma mem_closedNbhd_iff {G : SimpleGraph V} {v u : V} :
    u ∈ closedNbhd G v ↔ u = v ∨ G.Adj v u := by
  simp [closedNbhd]

private lemma exists_adj_closedNbhd_ne {G : SimpleGraph V}
    (hconn : G.Connected) (hne : G ≠ ⊤) (v : V) :
    ∃ w : V, G.Adj v w ∧ closedNbhd G v ≠ closedNbhd G w := by
  by_contra h
  push Not at h
  have hstep : ∀ {a b : V}, G.Walk a b → a ∈ closedNbhd G v → b ∈ closedNbhd G v := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons a c b hac q ih =>
      intro ha
      apply ih
      rcases mem_closedNbhd_iff.mp ha with rfl | hva
      · exact mem_closedNbhd_iff.mpr (Or.inr hac)
      · rw [h a hva]
        exact mem_closedNbhd_iff.mpr (Or.inr hac)
  have hall : ∀ u : V, u ∈ closedNbhd G v := fun u ↦ by
    obtain ⟨p⟩ := hconn v u
    exact hstep p (mem_closedNbhd_iff.mpr (Or.inl rfl))
  apply hne
  ext x y
  simp only [top_adj]
  refine ⟨fun hxy ↦ hxy.ne, fun hxy ↦ ?_⟩
  rcases mem_closedNbhd_iff.mp (hall x) with rfl | hvx
  · rcases mem_closedNbhd_iff.mp (hall y) with rfl | hvy
    · exact absurd rfl hxy
    · exact hvy
  · have hy : y ∈ closedNbhd G x := by
      rw [← h x hvx]
      exact hall y
    rcases mem_closedNbhd_iff.mp hy with rfl | hxy'
    · exact absurd rfl hxy
    · exact hxy'

private lemma exists_swap_triple {G : SimpleGraph V}
    (hconn : G.Connected) (hne : G ≠ ⊤) (v : V) :
    ∃ p q x : V,
      G.Adj p q ∧ G.dist v p ≤ 1 ∧ G.dist v q ≤ 1 ∧
      G.Adj p x ∧ ¬ G.Adj q x ∧ x ≠ p ∧ x ≠ q := by
  obtain ⟨w, hvw, hneN⟩ := exists_adj_closedNbhd_ne hconn hne v
  have hdiff : (∃ x ∈ closedNbhd G v, x ∉ closedNbhd G w) ∨
      (∃ x ∈ closedNbhd G w, x ∉ closedNbhd G v) := by
    by_contra h
    push Not at h
    exact hneN (Set.Subset.antisymm h.1 h.2)
  rcases hdiff with ⟨x, hxv, hxw⟩ | ⟨x, hxw, hxv⟩
  · have hxp : x ≠ v := fun h ↦ hxw (h ▸ mem_closedNbhd_iff.mpr (Or.inr hvw.symm))
    have hxq : x ≠ w := fun h ↦ hxw (h ▸ mem_closedNbhd_iff.mpr (Or.inl rfl))
    have hpx : G.Adj v x := (mem_closedNbhd_iff.mp hxv).resolve_left hxp
    have hqx : ¬ G.Adj w x := fun h ↦ hxw (mem_closedNbhd_iff.mpr (Or.inr h))
    exact ⟨v, w, x, hvw, by rw [G.dist_self]; omega,
      by rw [G.dist_eq_one_iff_adj.mpr hvw], hpx, hqx, hxp, hxq⟩
  · have hxp : x ≠ w := fun h ↦ hxv (h ▸ mem_closedNbhd_iff.mpr (Or.inr hvw))
    have hxq : x ≠ v := fun h ↦ hxv (h ▸ mem_closedNbhd_iff.mpr (Or.inl rfl))
    have hpx : G.Adj w x := (mem_closedNbhd_iff.mp hxw).resolve_left hxp
    have hqx : ¬ G.Adj v x := fun h ↦ hxv (mem_closedNbhd_iff.mpr (Or.inr h))
    exact ⟨w, v, x, hvw.symm, by rw [G.dist_eq_one_iff_adj.mpr hvw],
      by rw [G.dist_self]; omega, hpx, hqx, hxp, hxq⟩

end GraphGeometry

section FrozenSwap

variable {V α : Type*}

private lemma frozen_adj_color_mem_and_inj [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (hplus : IsPlusList G L 1) {c : G.Coloring α}
    (hfr : IsColoringFrozen G L c) (v : V) :
    (∀ w : V, G.Adj v w → c w ∈ L v) ∧
      (∀ u₁ u₂ : V, G.Adj v u₁ → G.Adj v u₂ → c u₁ = c u₂ → u₁ = u₂) := by
  classical
  let img := (G.neighborFinset v).image c
  have hsub : L v ⊆ insert (c v) img := by
    intro a ha
    by_cases hav : a = c v
    · exact hav ▸ Finset.mem_insert_self _ _
    · obtain ⟨u, hvu, hcu⟩ := isColoringFrozen_iff.mp hfr v a ha hav
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨u, (G.mem_neighborFinset v u).mpr hvu, hcu⟩)
  have hcv_not_mem : c v ∉ img := by
    intro h
    obtain ⟨u, hu, hcu⟩ := Finset.mem_image.mp h
    exact c.valid ((G.mem_neighborFinset v u).mp hu) hcu.symm
  have hle1 : (L v).card ≤ (insert (c v) img).card := Finset.card_le_card hsub
  have hcard_ins : (insert (c v) img).card = img.card + 1 :=
    Finset.card_insert_of_notMem hcv_not_mem
  have hle2 : img.card ≤ (G.neighborFinset v).card := Finset.card_image_le
  have hdeg : (G.neighborFinset v).card = G.degree v := G.card_neighborFinset_eq_degree v
  have hplusv : G.degree v + 1 ≤ (L v).card := hplus v
  have heq_set : L v = insert (c v) img :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have himg_card : img.card = (G.neighborFinset v).card := by omega
  have hinj : Set.InjOn c (G.neighborFinset v : Set V) := Finset.card_image_iff.mp himg_card
  refine ⟨fun w hvw ↦ ?_, fun u₁ u₂ hu₁ hu₂ hceq ↦ ?_⟩
  · rw [heq_set]
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨w, (G.mem_neighborFinset v w).mpr hvw, rfl⟩)
  · exact hinj ((G.mem_neighborFinset v u₁).mpr hu₁) ((G.mem_neighborFinset v u₂).mpr hu₂) hceq

private noncomputable def swapVert (M : Finset V) (p q : V → V) (z : V) : V := by
  classical
  exact
    if h : ∃ u ∈ M, z = p u then q h.choose
    else if h' : ∃ u ∈ M, z = q u then p h'.choose
    else z

private lemma pair_eq_of_dist_le_one {G : SimpleGraph V} (hconn : G.Connected)
    {I : Finset V} (hsep : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → 5 ≤ G.dist u v)
    {u v : V} (hu : u ∈ I) (hv : v ∈ I) {a b : V}
    (ha : G.dist u a ≤ 1) (hb : G.dist v b ≤ 1) (hab : a = b ∨ G.Adj a b) : u = v := by
  by_contra huv
  have h5 : 5 ≤ G.dist u v := hsep u hu v hv huv
  have habd : G.dist a b ≤ 1 := by
    rcases hab with rfl | hadj
    · rw [G.dist_self]; omega
    · rw [G.dist_eq_one_iff_adj.mpr hadj]
  have htri1 : G.dist u v ≤ G.dist u a + G.dist a v := hconn.dist_triangle
  have htri2 : G.dist a v ≤ G.dist a b + G.dist b v := hconn.dist_triangle
  have hbv : G.dist b v = G.dist v b := G.dist_comm
  omega

private lemma swapVert_p {G : SimpleGraph V} (hconn : G.Connected)
    {I M : Finset V} (hM : M ⊆ I) (hsep : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → 5 ≤ G.dist u v)
    {p q : V → V}
    (hp : ∀ u ∈ I, G.dist u (p u) ≤ 1)
    {u : V} (hu : u ∈ M) : swapVert M p q (p u) = q u := by
  classical
  have hex : ∃ w ∈ M, p u = p w := ⟨u, hu, rfl⟩
  simp only [swapVert, hex, ↓reduceDIte]
  have hwM : hex.choose ∈ M := hex.choose_spec.1
  have hweq : p u = p hex.choose := hex.choose_spec.2
  have huw : u = hex.choose :=
    pair_eq_of_dist_le_one hconn hsep (hM hu) (hM hwM) (hp u (hM hu)) (hp _ (hM hwM)) (Or.inl hweq)
  rw [← huw]

private lemma swapVert_q {G : SimpleGraph V} (hconn : G.Connected)
    {I M : Finset V} (hM : M ⊆ I) (hsep : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → 5 ≤ G.dist u v)
    {p q : V → V}
    (hadj : ∀ u ∈ I, G.Adj (p u) (q u))
    (hp : ∀ u ∈ I, G.dist u (p u) ≤ 1)
    (hq : ∀ u ∈ I, G.dist u (q u) ≤ 1)
    {u : V} (hu : u ∈ M) : swapVert M p q (q u) = p u := by
  classical
  have hnotp : ¬ ∃ w ∈ M, q u = p w := by
    rintro ⟨w, hwM, hqp⟩
    have huw : u = w :=
      pair_eq_of_dist_le_one hconn hsep (hM hu) (hM hwM) (hq u (hM hu)) (hp w (hM hwM))
        (Or.inl hqp)
    subst huw
    exact (hadj u (hM hu)).ne' hqp
  have hex : ∃ w ∈ M, q u = q w := ⟨u, hu, rfl⟩
  simp only [swapVert, hnotp, ↓reduceDIte, hex]
  have hwM : hex.choose ∈ M := hex.choose_spec.1
  have hweq : q u = q hex.choose := hex.choose_spec.2
  have huw : u = hex.choose :=
    pair_eq_of_dist_le_one hconn hsep (hM hu) (hM hwM) (hq u (hM hu)) (hq _ (hM hwM)) (Or.inl hweq)
  rw [← huw]

private lemma swapVert_of_not_mem {M : Finset V} {p q : V → V} {z : V}
    (hz : ∀ u ∈ M, z ≠ p u ∧ z ≠ q u) : swapVert M p q z = z := by
  classical
  have h1 : ¬ ∃ u ∈ M, z = p u := fun ⟨u, hu, h⟩ ↦ (hz u hu).1 h
  have h2 : ¬ ∃ u ∈ M, z = q u := fun ⟨u, hu, h⟩ ↦ (hz u hu).2 h
  simp only [swapVert, h1, h2, ↓reduceDIte]

private lemma swapVert_involutive {G : SimpleGraph V} (hconn : G.Connected)
    {I M : Finset V} (hM : M ⊆ I) (hsep : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → 5 ≤ G.dist u v)
    {p q : V → V}
    (hadj : ∀ u ∈ I, G.Adj (p u) (q u))
    (hp : ∀ u ∈ I, G.dist u (p u) ≤ 1)
    (hq : ∀ u ∈ I, G.dist u (q u) ≤ 1)
    (z : V) : swapVert M p q (swapVert M p q z) = z := by
  by_cases h1 : ∃ u ∈ M, z = p u
  · obtain ⟨u, hu, rfl⟩ := h1
    rw [swapVert_p hconn hM hsep hp hu, swapVert_q hconn hM hsep hadj hp hq hu]
  · by_cases h2 : ∃ u ∈ M, z = q u
    · obtain ⟨u, hu, rfl⟩ := h2
      rw [swapVert_q hconn hM hsep hadj hp hq hu, swapVert_p hconn hM hsep hp hu]
    · have hz : ∀ u ∈ M, z ≠ p u ∧ z ≠ q u := fun u hu ↦
        ⟨fun h ↦ h1 ⟨u, hu, h⟩, fun h ↦ h2 ⟨u, hu, h⟩⟩
      rw [swapVert_of_not_mem hz, swapVert_of_not_mem hz]

private noncomputable def swapColoring [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {L : V → Finset α} (hplus : IsPlusList G L 1)
    {I M : Finset V} (hM : M ⊆ I) (hsep : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → 5 ≤ G.dist u v)
    {p q : V → V}
    (hadj : ∀ u ∈ I, G.Adj (p u) (q u))
    (hp : ∀ u ∈ I, G.dist u (p u) ≤ 1)
    (hq : ∀ u ∈ I, G.dist u (q u) ≤ 1)
    (c : {c : G.Coloring α // c.RespectsList L ∧ IsColoringFrozen G L c}) :
    {c : G.Coloring α // c.RespectsList L} := by
  have hvalid : ∀ {a b : V}, G.Adj a b →
      c.1 (swapVert M p q a) ≠ c.1 (swapVert M p q b) := by
    intro a b hab
    by_cases ha : ∃ u ∈ M, a = p u ∨ a = q u
    · obtain ⟨u, hu, hau⟩ := ha
      by_cases hb : ∃ v ∈ M, b = p v ∨ b = q v
      · obtain ⟨v, hv, hbv⟩ := hb
        have hda : G.dist u a ≤ 1 := hau.elim (· ▸ hp u (hM hu)) (· ▸ hq u (hM hu))
        have hdb : G.dist v b ≤ 1 := hbv.elim (· ▸ hp v (hM hv)) (· ▸ hq v (hM hv))
        have huv : u = v := pair_eq_of_dist_le_one hconn hsep (hM hu) (hM hv) hda hdb (Or.inr hab)
        subst huv
        rcases hau with rfl | rfl <;> rcases hbv with rfl | rfl
        · exact (G.irrefl hab).elim
        · rw [swapVert_p hconn hM hsep hp hu, swapVert_q hconn hM hsep hadj hp hq hu]
          exact c.1.valid (hadj u (hM hu)).symm
        · rw [swapVert_q hconn hM hsep hadj hp hq hu, swapVert_p hconn hM hsep hp hu]
          exact c.1.valid (hadj u (hM hu))
        · exact (G.irrefl hab).elim
      · have hbn : ∀ v ∈ M, b ≠ p v ∧ b ≠ q v := fun v hv ↦
          ⟨fun h ↦ hb ⟨v, hv, Or.inl h⟩, fun h ↦ hb ⟨v, hv, Or.inr h⟩⟩
        rw [swapVert_of_not_mem hbn]
        rcases hau with rfl | rfl
        · rw [swapVert_p hconn hM hsep hp hu]
          have hinj := (frozen_adj_color_mem_and_inj hplus c.2.2 (p u)).2
          exact fun hceq ↦ (hbn u hu).2 (hinj (q u) b (hadj u (hM hu)) hab hceq).symm
        · rw [swapVert_q hconn hM hsep hadj hp hq hu]
          have hinj := (frozen_adj_color_mem_and_inj hplus c.2.2 (q u)).2
          exact fun hceq ↦ (hbn u hu).1 (hinj (p u) b (hadj u (hM hu)).symm hab hceq).symm
    · have han : ∀ u ∈ M, a ≠ p u ∧ a ≠ q u := fun u hu ↦
        ⟨fun h ↦ ha ⟨u, hu, Or.inl h⟩, fun h ↦ ha ⟨u, hu, Or.inr h⟩⟩
      rw [swapVert_of_not_mem han]
      by_cases hb : ∃ v ∈ M, b = p v ∨ b = q v
      · obtain ⟨v, hv, hbv⟩ := hb
        rcases hbv with rfl | rfl
        · rw [swapVert_p hconn hM hsep hp hv]
          have hinj := (frozen_adj_color_mem_and_inj hplus c.2.2 (p v)).2
          exact fun hceq ↦ (han v hv).2 (hinj a (q v) hab.symm (hadj v (hM hv)) hceq)
        · rw [swapVert_q hconn hM hsep hadj hp hq hv]
          have hinj := (frozen_adj_color_mem_and_inj hplus c.2.2 (q v)).2
          exact fun hceq ↦ (han v hv).1 (hinj a (p v) hab.symm (hadj v (hM hv)).symm hceq)
      · have hbn : ∀ v ∈ M, b ≠ p v ∧ b ≠ q v := fun v hv ↦
          ⟨fun h ↦ hb ⟨v, hv, Or.inl h⟩, fun h ↦ hb ⟨v, hv, Or.inr h⟩⟩
        rw [swapVert_of_not_mem hbn]
        exact c.1.valid hab
  refine ⟨Coloring.mk (fun z ↦ c.1 (swapVert M p q z)) hvalid, fun z ↦ ?_⟩
  change c.1 (swapVert M p q z) ∈ L z
  by_cases h1 : ∃ u ∈ M, z = p u
  · obtain ⟨u, hu, rfl⟩ := h1
    rw [swapVert_p hconn hM hsep hp hu]
    exact (frozen_adj_color_mem_and_inj hplus c.2.2 (p u)).1 (q u) (hadj u (hM hu))
  · by_cases h2 : ∃ u ∈ M, z = q u
    · obtain ⟨u, hu, rfl⟩ := h2
      rw [swapVert_q hconn hM hsep hadj hp hq hu]
      exact (frozen_adj_color_mem_and_inj hplus c.2.2 (q u)).1 (p u) (hadj u (hM hu)).symm
    · have hz : ∀ u ∈ M, z ≠ p u ∧ z ≠ q u := fun u hu ↦
        ⟨fun h ↦ h1 ⟨u, hu, h⟩, fun h ↦ h2 ⟨u, hu, h⟩⟩
      rw [swapVert_of_not_mem hz]
      exact c.2.1 z

private lemma isVertexUnfrozen_swapColoring_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {L : V → Finset α} (hplus : IsPlusList G L 1)
    {I M : Finset V} (hM : M ⊆ I) (hsep : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → 5 ≤ G.dist u v)
    {p q x : V → V}
    (hadj : ∀ u ∈ I, G.Adj (p u) (q u))
    (hp : ∀ u ∈ I, G.dist u (p u) ≤ 1)
    (hq : ∀ u ∈ I, G.dist u (q u) ≤ 1)
    (hpx : ∀ u ∈ I, G.Adj (p u) (x u))
    (hqx : ∀ u ∈ I, ¬ G.Adj (q u) (x u))
    (hxp : ∀ u ∈ I, x u ≠ p u)
    (hxq : ∀ u ∈ I, x u ≠ q u)
    (c : {c : G.Coloring α // c.RespectsList L ∧ IsColoringFrozen G L c})
    {u : V} (hu : u ∈ I) :
    IsVertexUnfrozen G L
      (swapColoring hconn hplus hM hsep hadj hp hq c).1 (x u) ↔ u ∈ M := by
  have hdux : G.dist u (x u) ≤ 2 := by
    have htri : G.dist u (x u) ≤ G.dist u (p u) + G.dist (p u) (x u) := hconn.dist_triangle
    have h1 : G.dist (p u) (x u) = 1 := G.dist_eq_one_iff_adj.mpr (hpx u hu)
    have h2 : G.dist u (p u) ≤ 1 := hp u hu
    omega
  have hx_not_mem : ∀ v ∈ M, x u ≠ p v ∧ x u ≠ q v := by
    intro v hvM
    have hvI : v ∈ I := hM hvM
    by_cases huv : u = v
    · subst huv; exact ⟨hxp u hu, hxq u hu⟩
    · have h5 : 5 ≤ G.dist u v := hsep u hu v hvI huv
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have htri : G.dist u v ≤ G.dist u (x u) + G.dist (x u) v := hconn.dist_triangle
        have hc : G.dist (x u) v = G.dist v (p v) := by rw [h, G.dist_comm]
        have hpv := hp v hvI
        omega
      · have htri : G.dist u v ≤ G.dist u (x u) + G.dist (x u) v := hconn.dist_triangle
        have hc : G.dist (x u) v = G.dist v (q v) := by rw [h, G.dist_comm]
        have hqv := hq v hvI
        omega
  have hnbr_unique : ∀ z : V, G.Adj (x u) z → ∀ v ∈ M, (z = p v ∨ z = q v) → v = u ∧ z = p u := by
    intro z hxz v hvM hzv
    have hvI : v ∈ I := hM hvM
    have hduz : G.dist u z ≤ 3 := by
      have htri : G.dist u z ≤ G.dist u (x u) + G.dist (x u) z := hconn.dist_triangle
      have h1 : G.dist (x u) z = 1 := G.dist_eq_one_iff_adj.mpr hxz
      omega
    have hdvz : G.dist v z ≤ 1 := hzv.elim (· ▸ hp v hvI) (· ▸ hq v hvI)
    have huv : v = u := by
      by_contra hne
      have h5 : 5 ≤ G.dist u v := hsep u hu v hvI (Ne.symm hne)
      have htri : G.dist u v ≤ G.dist u z + G.dist z v := hconn.dist_triangle
      have hzv_comm : G.dist z v = G.dist v z := G.dist_comm
      omega
    subst huv
    rcases hzv with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · exact absurd hxz.symm (hqx v hvI)
  constructor
  · intro hunf
    by_contra huM
    obtain ⟨a, haL, hane, hanbr⟩ := hunf
    apply c.2.2
    refine ⟨x u, a, haL, ?_, fun z hxz ↦ ?_⟩
    · have hcx : (swapColoring hconn hplus hM hsep hadj hp hq c).1 (x u) = c.1 (x u) :=
        congrArg c.1 (swapVert_of_not_mem hx_not_mem)
      exact hcx ▸ hane
    · have hz_not_mem : ∀ v ∈ M, z ≠ p v ∧ z ≠ q v := fun v hvM ↦
        ⟨fun h ↦ huM ((hnbr_unique z hxz v hvM (Or.inl h)).1 ▸ hvM),
         fun h ↦ huM ((hnbr_unique z hxz v hvM (Or.inr h)).1 ▸ hvM)⟩
      have hcz : (swapColoring hconn hplus hM hsep hadj hp hq c).1 z = c.1 z :=
        congrArg c.1 (swapVert_of_not_mem hz_not_mem)
      exact hcz ▸ hanbr z hxz
  · intro huM
    refine ⟨c.1 (p u), ?_, ?_, fun z hxz ↦ ?_⟩
    · exact (frozen_adj_color_mem_and_inj hplus c.2.2 (x u)).1 (p u) (hpx u hu).symm
    · have hcx : (swapColoring hconn hplus hM hsep hadj hp hq c).1 (x u) = c.1 (x u) :=
        congrArg c.1 (swapVert_of_not_mem hx_not_mem)
      rw [hcx]
      exact c.1.valid (hpx u hu)
    · by_cases hzp : z = p u
      · subst hzp
        change c.1 (swapVert M p q (p u)) ≠ c.1 (p u)
        rw [swapVert_p hconn hM hsep hp huM]
        exact c.1.valid (hadj u hu).symm
      · have hz_not_mem : ∀ v ∈ M, z ≠ p v ∧ z ≠ q v := fun v hvM ↦
          ⟨fun h ↦ hzp (hnbr_unique z hxz v hvM (Or.inl h)).2,
           fun h ↦ hzp (hnbr_unique z hxz v hvM (Or.inr h)).2⟩
        change c.1 (swapVert M p q z) ≠ c.1 (p u)
        rw [swapVert_of_not_mem hz_not_mem]
        have hinj := (frozen_adj_color_mem_and_inj hplus c.2.2 (x u)).2
        exact fun hceq ↦ hzp (hinj z (p u) hxz (hpx u hu).symm hceq)

/-- Combinatorial core of Lemma `lem:exp_nonfrozen_swap`: for a connected non-complete graph `G`
with a `+1`-list `L`, there exists `s` with `|V| ≤ s * Δ ^ 4` and `2 ^ s * |C^f(G, L)| ≤ |C(G, L)|`.
-/
theorem natCard_frozen_mul_pow_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (hconn : G.Connected) (hne : G ≠ ⊤) (hplus : IsPlusList G L 1) :
    ∃ s : ℕ, Fintype.card V ≤ s * G.maxDegree ^ 4 ∧
      2 ^ s * Nat.card {c : G.Coloring α // c.RespectsList L ∧ IsColoringFrozen G L c} ≤
        Nat.card {c : G.Coloring α // c.RespectsList L} := by
  classical
  obtain ⟨I, hsep, hcov⟩ := exists_five_separated_covering hconn hne
  have htriple : ∀ v : V, ∃ t : V × V × V,
      G.Adj t.1 t.2.1 ∧ G.dist v t.1 ≤ 1 ∧ G.dist v t.2.1 ≤ 1 ∧
      G.Adj t.1 t.2.2 ∧ ¬ G.Adj t.2.1 t.2.2 ∧ t.2.2 ≠ t.1 ∧ t.2.2 ≠ t.2.1 := by
    intro v
    obtain ⟨p, q, x, h⟩ := exists_swap_triple hconn hne v
    exact ⟨(p, q, x), h⟩
  let p : V → V := fun v ↦ (htriple v).choose.1
  let q : V → V := fun v ↦ (htriple v).choose.2.1
  let x : V → V := fun v ↦ (htriple v).choose.2.2
  have hadj : ∀ u ∈ I, G.Adj (p u) (q u) := fun u _ ↦ (htriple u).choose_spec.1
  have hp : ∀ u ∈ I, G.dist u (p u) ≤ 1 := fun u _ ↦ (htriple u).choose_spec.2.1
  have hq : ∀ u ∈ I, G.dist u (q u) ≤ 1 := fun u _ ↦ (htriple u).choose_spec.2.2.1
  have hpx : ∀ u ∈ I, G.Adj (p u) (x u) := fun u _ ↦ (htriple u).choose_spec.2.2.2.1
  have hqx : ∀ u ∈ I, ¬ G.Adj (q u) (x u) := fun u _ ↦ (htriple u).choose_spec.2.2.2.2.1
  have hxp : ∀ u ∈ I, x u ≠ p u := fun u _ ↦ (htriple u).choose_spec.2.2.2.2.2.1
  have hxq : ∀ u ∈ I, x u ≠ q u := fun u _ ↦ (htriple u).choose_spec.2.2.2.2.2.2
  let Φ : {M : Finset V // M ⊆ I} ×
      {c : G.Coloring α // c.RespectsList L ∧ IsColoringFrozen G L c} →
      {c : G.Coloring α // c.RespectsList L} :=
    fun ⟨⟨M, hM⟩, c⟩ ↦ swapColoring hconn hplus hM hsep hadj hp hq c
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨⟨M₁, hM₁⟩, c₁⟩ ⟨⟨M₂, hM₂⟩, c₂⟩ heq
    have hM_eq : M₁ = M₂ := by
      ext u
      by_cases huI : u ∈ I
      · rw [← isVertexUnfrozen_swapColoring_iff hconn hplus hM₁ hsep hadj hp hq hpx hqx hxp hxq
          c₁ huI,
          ← isVertexUnfrozen_swapColoring_iff hconn hplus hM₂ hsep hadj hp hq hpx hqx hxp hxq
          c₂ huI]
        exact iff_of_eq (congrArg (fun d : {c : G.Coloring α // c.RespectsList L} ↦
          IsVertexUnfrozen G L d.1 (x u)) heq)
      · exact iff_of_false (fun h ↦ huI (hM₁ h)) (fun h ↦ huI (hM₂ h))
    subst hM_eq
    have hc_eq : c₁ = c₂ := by
      apply Subtype.ext
      apply DFunLike.ext
      intro z
      have hz := DFunLike.congr_fun (congrArg Subtype.val heq) (swapVert M₁ p q z)
      change c₁.1 (swapVert M₁ p q (swapVert M₁ p q z)) =
        c₂.1 (swapVert M₁ p q (swapVert M₁ p q z)) at hz
      rwa [swapVert_involutive hconn hM₁ hsep hadj hp hq z] at hz
    subst hc_eq
    rfl
  have hfin_cod : Finite {c : G.Coloring α // c.RespectsList L} := finite_respectsList L
  have hle : Nat.card ({M : Finset V // M ⊆ I} ×
      {c : G.Coloring α // c.RespectsList L ∧ IsColoringFrozen G L c}) ≤
      Nat.card {c : G.Coloring α // c.RespectsList L} :=
    Nat.card_le_card_of_injective Φ hΦ_inj
  have hpow : Nat.card {M : Finset V // M ⊆ I} = 2 ^ I.card := by
    let e : {M : Finset V // M ⊆ I} ≃ ↥I.powerset :=
      { toFun := fun M ↦ ⟨M.1, Finset.mem_powerset.mpr M.2⟩
        invFun := fun M ↦ ⟨M.1, Finset.mem_powerset.mp M.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powerset]
  rw [Nat.card_prod, hpow] at hle
  exact ⟨I.card, hcov, hle⟩

/-- Lemma `lem:exp_nonfrozen_swap`: for a connected non-complete graph `G` with `n` vertices,
maximum degree `Δ`, and a `+1`-list assignment `L`,
`|C^f(G, L)| / |C(G, L)| ≤ 2 ^ (-n / Δ ^ 4)`. -/
theorem frozen_ratio_le_rpow [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (hconn : G.Connected) (hne : G ≠ ⊤) (hplus : IsPlusList G L 1) :
    (Nat.card {c : G.Coloring α // c.RespectsList L ∧ IsColoringFrozen G L c} : ℝ) /
        (Nat.card {c : G.Coloring α // c.RespectsList L} : ℝ) ≤
      (2 : ℝ) ^ (-(Fintype.card V : ℝ) / (G.maxDegree : ℝ) ^ 4) := by
  obtain ⟨s, hcov, hmul⟩ := natCard_frozen_mul_pow_le hconn hne hplus
  have hposC : (0 : ℝ) < (Nat.card {c : G.Coloring α // c.RespectsList L} : ℝ) :=
    Nat.cast_pos.mpr (natCard_respectsList_pos hplus)
  have hΔ : 2 ≤ G.maxDegree := two_le_maxDegree_of_connected_of_ne_top hconn hne
  have hΔpos : (0 : ℝ) < (G.maxDegree : ℝ) ^ 4 := by
    have : (0 : ℝ) < (G.maxDegree : ℝ) := by exact_mod_cast (by omega : 0 < G.maxDegree)
    positivity
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have hmulR : (2 : ℝ) ^ s *
      (Nat.card {c : G.Coloring α // c.RespectsList L ∧ IsColoringFrozen G L c} : ℝ) ≤
      (Nat.card {c : G.Coloring α // c.RespectsList L} : ℝ) := by
    exact_mod_cast hmul
  have hstep1 :
      (Nat.card {c : G.Coloring α // c.RespectsList L ∧ IsColoringFrozen G L c} : ℝ) /
        (Nat.card {c : G.Coloring α // c.RespectsList L} : ℝ) ≤ (2 : ℝ) ^ (-(s : ℝ)) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, div_le_iff₀ hposC,
      inv_mul_eq_div, le_div_iff₀ hpow_pos, mul_comm]
    exact hmulR
  have hcovR : (Fintype.card V : ℝ) ≤ (s : ℝ) * (G.maxDegree : ℝ) ^ 4 := by
    exact_mod_cast hcov
  have hexp : -(s : ℝ) ≤ -(Fintype.card V : ℝ) / (G.maxDegree : ℝ) ^ 4 := by
    rw [neg_div, neg_le_neg_iff, div_le_iff₀ hΔpos]
    exact hcovR
  exact hstep1.trans ((Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr hexp)

/-- Every connected non-complete graph with a `+1`-list assignment admits an unfrozen proper
`L`-colouring. -/
theorem exists_unfrozen_of_ne_top_of_isPlusList [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (hconn : G.Connected) (hne : G ≠ ⊤) (hplus : IsPlusList G L 1) :
    ∃ c : G.Coloring α, c.RespectsList L ∧ IsColoringUnfrozen G L c := by
  have hratio := frozen_ratio_le_rpow hconn hne hplus
  have hposC : 0 < Nat.card {c : G.Coloring α // c.RespectsList L} := natCard_respectsList_pos hplus
  have hposV : (0 : ℝ) < (Fintype.card V : ℝ) := by
    have : Nonempty V := hconn.nonempty
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hΔ : 2 ≤ G.maxDegree := two_le_maxDegree_of_connected_of_ne_top hconn hne
  have hΔpos : (0 : ℝ) < (G.maxDegree : ℝ) ^ 4 := by
    have : (0 : ℝ) < (G.maxDegree : ℝ) := by exact_mod_cast (by omega : 0 < G.maxDegree)
    positivity
  have hlt1 : (2 : ℝ) ^ (-(Fintype.card V : ℝ) / (G.maxDegree : ℝ) ^ 4) < 1 := by
    have hneg : -(Fintype.card V : ℝ) / (G.maxDegree : ℝ) ^ 4 < 0 := by
      rw [neg_div]
      exact neg_lt_zero.mpr (div_pos hposV hΔpos)
    calc (2 : ℝ) ^ (-(Fintype.card V : ℝ) / (G.maxDegree : ℝ) ^ 4)
        < (2 : ℝ) ^ (0 : ℝ) :=
          (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr hneg
      _ = 1 := Real.rpow_zero 2
  have hltC :
      Nat.card {c : G.Coloring α // c.RespectsList L ∧ IsColoringFrozen G L c} <
        Nat.card {c : G.Coloring α // c.RespectsList L} := by
    have hposCR : (0 : ℝ) < (Nat.card {c : G.Coloring α // c.RespectsList L} : ℝ) :=
      Nat.cast_pos.mpr hposC
    have hltR :
        (Nat.card {c : G.Coloring α // c.RespectsList L ∧ IsColoringFrozen G L c} : ℝ) <
          (Nat.card {c : G.Coloring α // c.RespectsList L} : ℝ) := by
      have := hratio.trans_lt hlt1
      rwa [div_lt_one hposCR] at this
    exact_mod_cast hltR
  have hsum := natCard_frozen_add_unfrozen (G := G) L
  have hposU : 0 < Nat.card {c : G.Coloring α // c.RespectsList L ∧ IsColoringUnfrozen G L c} := by
    omega
  obtain ⟨⟨c, hcL, hcU⟩⟩ := (Nat.card_pos_iff.mp hposU).1
  exact ⟨c, hcL, hcU⟩

end FrozenSwap

section AsymptoticCorollaries

universe u v

/-- Main Theorem item 2 (asymptotic vanishing of frozen colourings relative to all proper
`L`-colourings): for any sequence of connected non-complete graphs `G_k` with `+1`-lists `L_k`
satisfying `Δ_k = o(n_k^{1/4})`, the fraction `|C^f(G_k, L_k)| / |C(G_k, L_k)|` tends to `0`. -/
theorem frozen_ratio_tendsto_zero {V : ℕ → Type u} {α : ℕ → Type v}
    [∀ k, Fintype (V k)]
    (G : ∀ k, SimpleGraph (V k)) [∀ k, DecidableRel (G k).Adj]
    (L : ∀ k, V k → Finset (α k))
    (hconn : ∀ k, (G k).Connected)
    (hne : ∀ k, G k ≠ ⊤)
    (hplus : ∀ k, IsPlusList (G k) (L k) 1)
    (hΔ : (fun k ↦ ((G k).maxDegree : ℝ)) =o[atTop]
      (fun k ↦ (Fintype.card (V k) : ℝ) ^ ((1 : ℝ) / 4))) :
    Tendsto
      (fun k ↦
        (Nat.card {c : (G k).Coloring (α k) //
            c.RespectsList (L k) ∧ IsColoringFrozen (G k) (L k) c} : ℝ) /
          (Nat.card {c : (G k).Coloring (α k) // c.RespectsList (L k)} : ℝ))
      atTop (𝓝 0) := by
  have hdiv : Tendsto
      (fun k ↦ ((G k).maxDegree : ℝ) / (Fintype.card (V k) : ℝ) ^ ((1 : ℝ) / 4))
      atTop (𝓝 0) :=
    hΔ.tendsto_div_nhds_zero
  have hpow4 : Tendsto
      (fun k ↦ ((G k).maxDegree : ℝ) ^ 4 / (Fintype.card (V k) : ℝ))
      atTop (𝓝 0) := by
    have h4 : Tendsto
        (fun k ↦ (((G k).maxDegree : ℝ) / (Fintype.card (V k) : ℝ) ^ ((1 : ℝ) / 4)) ^ 4)
        atTop (𝓝 ((0 : ℝ) ^ 4)) :=
      hdiv.pow 4
    simp only [zero_pow (by norm_num : 4 ≠ 0)] at h4
    refine h4.congr fun k ↦ ?_
    rw [div_pow, ← Real.rpow_natCast ((Fintype.card (V k) : ℝ) ^ ((1 : ℝ) / 4)) 4,
      ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hpos : ∀ k, 0 < ((G k).maxDegree : ℝ) ^ 4 / (Fintype.card (V k) : ℝ) := fun k ↦ by
    have : Nonempty (V k) := (hconn k).nonempty
    have hΔ2 : 2 ≤ (G k).maxDegree :=
      two_le_maxDegree_of_connected_of_ne_top (hconn k) (hne k)
    have hΔp : (0 : ℝ) < ((G k).maxDegree : ℝ) := by exact_mod_cast (by omega : 0 < (G k).maxDegree)
    have hnp : (0 : ℝ) < (Fintype.card (V k) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  have hwithin : Tendsto
      (fun k ↦ ((G k).maxDegree : ℝ) ^ 4 / (Fintype.card (V k) : ℝ))
      atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpow4
      (Eventually.of_forall hpos)
  have hinv : Tendsto
      (fun k ↦ (Fintype.card (V k) : ℝ) / ((G k).maxDegree : ℝ) ^ 4)
      atTop atTop := by
    have h := tendsto_inv_nhdsGT_zero.comp hwithin
    refine h.congr fun k ↦ ?_
    simp [Function.comp_apply, inv_div]
  have hneg : Tendsto
      (fun k ↦ -(Fintype.card (V k) : ℝ) / ((G k).maxDegree : ℝ) ^ 4)
      atTop atBot := by
    have h := tendsto_neg_atTop_atBot.comp hinv
    refine h.congr fun k ↦ ?_
    simp [Function.comp_apply, neg_div]
  have hupper : Tendsto
      (fun k ↦ (2 : ℝ) ^ (-(Fintype.card (V k) : ℝ) / ((G k).maxDegree : ℝ) ^ 4))
      atTop (𝓝 0) :=
    (tendsto_rpow_atBot_of_base_gt_one 2 (by norm_num)).comp hneg
  exact squeeze_zero
    (fun k ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun k ↦ frozen_ratio_le_rpow (hconn k) (hne k) (hplus k))
    hupper

/-- Main Theorem item 2 (asymptotic vanishing of frozen colourings relative to unfrozen
colourings): under the hypotheses of `frozen_ratio_tendsto_zero`, the ratio
`|C^f(G_k, L_k)| / |C^u(G_k, L_k)|` tends to `0`. -/
theorem frozen_to_unfrozen_ratio_tendsto_zero {V : ℕ → Type u} {α : ℕ → Type v}
    [∀ k, Fintype (V k)]
    (G : ∀ k, SimpleGraph (V k)) [∀ k, DecidableRel (G k).Adj]
    (L : ∀ k, V k → Finset (α k))
    (hconn : ∀ k, (G k).Connected)
    (hne : ∀ k, G k ≠ ⊤)
    (hplus : ∀ k, IsPlusList (G k) (L k) 1)
    (hΔ : (fun k ↦ ((G k).maxDegree : ℝ)) =o[atTop]
      (fun k ↦ (Fintype.card (V k) : ℝ) ^ ((1 : ℝ) / 4))) :
    Tendsto
      (fun k ↦
        (Nat.card {c : (G k).Coloring (α k) //
            c.RespectsList (L k) ∧ IsColoringFrozen (G k) (L k) c} : ℝ) /
          (Nat.card {c : (G k).Coloring (α k) //
            c.RespectsList (L k) ∧ IsColoringUnfrozen (G k) (L k) c} : ℝ))
      atTop (𝓝 0) := by
  have hr := frozen_ratio_tendsto_zero G L hconn hne hplus hΔ
  have hdiv : Tendsto
      (fun k ↦
        ((Nat.card {c : (G k).Coloring (α k) //
            c.RespectsList (L k) ∧ IsColoringFrozen (G k) (L k) c} : ℝ) /
          (Nat.card {c : (G k).Coloring (α k) // c.RespectsList (L k)} : ℝ)) /
        (1 -
          (Nat.card {c : (G k).Coloring (α k) //
            c.RespectsList (L k) ∧ IsColoringFrozen (G k) (L k) c} : ℝ) /
          (Nat.card {c : (G k).Coloring (α k) // c.RespectsList (L k)} : ℝ)))
      atTop (𝓝 (0 / (1 - 0))) :=
    hr.div (tendsto_const_nhds.sub hr) (by norm_num)
  simp only [sub_zero, zero_div] at hdiv
  refine hdiv.congr fun k ↦ ?_
  have hsum :
      (Nat.card {c : (G k).Coloring (α k) //
          c.RespectsList (L k) ∧ IsColoringFrozen (G k) (L k) c} : ℝ) +
        (Nat.card {c : (G k).Coloring (α k) //
          c.RespectsList (L k) ∧ IsColoringUnfrozen (G k) (L k) c} : ℝ) =
        (Nat.card {c : (G k).Coloring (α k) // c.RespectsList (L k)} : ℝ) := by
    exact_mod_cast natCard_frozen_add_unfrozen (G := G k) (L k)
  have hposC : (0 : ℝ) < (Nat.card {c : (G k).Coloring (α k) // c.RespectsList (L k)} : ℝ) :=
    Nat.cast_pos.mpr (natCard_respectsList_pos (hplus k))
  have hneC : (Nat.card {c : (G k).Coloring (α k) // c.RespectsList (L k)} : ℝ) ≠ 0 :=
    ne_of_gt hposC
  have hu :
      (Nat.card {c : (G k).Coloring (α k) //
          c.RespectsList (L k) ∧ IsColoringUnfrozen (G k) (L k) c} : ℝ) =
        (Nat.card {c : (G k).Coloring (α k) // c.RespectsList (L k)} : ℝ) -
          (Nat.card {c : (G k).Coloring (α k) //
            c.RespectsList (L k) ∧ IsColoringFrozen (G k) (L k) c} : ℝ) := by
    linarith
  rw [hu, one_sub_div hneC, div_div_div_cancel_right₀ hneC]

end AsymptoticCorollaries

end Papers.arxiv_2505_08020
