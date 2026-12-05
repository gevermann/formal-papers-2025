module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Fischer, Marvin Künnemann, Mirza
   Redžić, Julian Stieß, "The Role of Regularity in (Hyper-)Clique Detection and Implications
   for Optimizing Boolean CSPs", arXiv:2505.17314, https://arxiv.org/abs/2505.17314, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2025.78. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17314.Defs

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4.1 Combinatorial Case Analysis (Part 1: Observation 4.7 and Case 1 `β > 0`)

Formalizes `Observation 4.7`, `Claim 4.10`, `Claim 4.14`, and Case 1 (`β > 0`: `Lemma 4.7`,
`Corollary 4.8`, `Lemma 4.9`, `Lemma 4.11`) of `arXiv:2505.17314`, together with `0`-axiom
counterexamples and sharp repairs for the minor algebraic/threshold slips in `Corollary 4.8` and
`Lemma 4.9`, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2505_17314

open Finset PaperLib PaperLib.BooleanFunction

/-! ### 1. Target Hypergraph `G'`, Observation 4.7, and Partite Assignment Statistics -/

/-- Sum of `(l.flatMap f)` in any `AddCommMonoid`. -/
theorem list_sum_flatMap {α β : Type*} [AddCommMonoid β] (l : List α) (f : α → List β) :
    (l.flatMap f).sum = (l.map fun a ↦ (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- Sum of `f` over `l.toFinset` for a duplicate-free list `l` equals `(l.map f).sum`. -/
theorem list_sum_toFinset {α β : Type*} [DecidableEq α] [AddCommMonoid β] (f : α → β)
    {l : List α} (hl : l.Nodup) : ∑ x ∈ l.toFinset, f x = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hnd⟩ := List.nodup_cons.mp hl
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using ha), List.map_cons, List.sum_cons,
      ih hnd]

private lemma compl_eq_explicit {h k : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (H : PartiteHypergraph h k α) :
    H.compl =
      { edges := (Finset.univ.powersetCard h).filter fun e ↦ IsPartiteSubset e ∧ e ∉ H.edges
        edge_card := fun _ he ↦ (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
        partite := fun _ he ↦ (Finset.mem_filter.mp he).2.1 } := by
  ext e
  simp [PartiteHypergraph.mem_compl_edges_iff, Finset.mem_powersetCard]

/-- Target `k`-partite `3`-uniform hypergraph `G'` (`article.tex:543–545`): `G` if `α > 0`, and
the partite complement `G.compl` otherwise (`α < 0`). -/
@[expose] def targetGraph (φ : (Fin 3 → Bool) → Bool) {k n : ℕ}
    (G : PartiteHypergraph 3 k (Fin n)) : PartiteHypergraph 3 k (Fin n) :=
  if 0 < symAlpha φ then G else G.compl

/-- Branch expansion of `targetGraph φ G`. -/
theorem targetGraph_eq (φ : (Fin 3 → Bool) → Bool) {k n : ℕ}
    (G : PartiteHypergraph 3 k (Fin n)) :
    targetGraph φ G = if 0 < symAlpha φ then G else G.compl := rfl

/-- Target codegree `λ` of `targetGraph φ G` (`article.tex:548–552`). -/
@[expose] def targetLambda (φ : (Fin 3 → Bool) → Bool) (k n μ : ℕ) : ℕ :=
  if 0 < symAlpha φ then μ else (k - 2) * n - μ

/-- Branch expansion of `targetLambda φ k n μ`. -/
theorem targetLambda_eq (φ : (Fin 3 → Bool) → Bool) (k n μ : ℕ) :
    targetLambda φ k n μ = if 0 < symAlpha φ then μ else (k - 2) * n - μ := rfl

/-- Observation 4.7 (`article.tex:547–553`): for `3 < k` and `G` a `(2, μ)`-regular `k`-partite
`3`-uniform hypergraph on `Fin k × Fin n`:
1. if `0 < symAlpha φ`, `targetGraph φ G = G` is `(2, μ)`-regular;
2. if `symAlpha φ < 0`, `targetGraph φ G = G.compl` is `(2, (k - 2) * n - μ)`-regular;
in both cases `(targetGraph φ G).IsRegular (targetLambda φ k n μ)`. -/
theorem obs_regularity_targetGraph (φ : (Fin 3 → Bool) → Bool) {k n μ : ℕ}
    (hk : 3 < k) (hα : symAlpha φ ≠ 0) {G : PartiteHypergraph 3 k (Fin n)} (hG : G.IsRegular μ) :
    (targetGraph φ G).IsRegular (targetLambda φ k n μ) ∧
    (0 < symAlpha φ → targetLambda φ k n μ = μ) ∧
    (symAlpha φ < 0 → targetLambda φ k n μ = (k - 2) * n - μ) := by
  have _ := hα
  refine ⟨?_, fun hpos ↦ by simp [targetLambda, hpos],
    fun hneg ↦ by simp [targetLambda, not_lt_of_gt hneg]⟩
  unfold targetGraph targetLambda
  split_ifs with hpos
  · exact hG
  · have hc := (PartiteHypergraph.IsPartiteRegular.compl (by decide : 2 ≤ 3) hk hG).1
    have hsub : k - 3 + 1 = k - 2 := by omega
    rwa [hsub] at hc

/-- Support subset `S ⊆ Fin k × Fin n` of a Boolean assignment `a : Fin (k * n) → Bool`. -/
@[expose] def supportPartiteSet {k n : ℕ} (a : Fin (k * n) → Bool) : Finset (Fin k × Fin n) :=
  Finset.univ.filter fun p ↦ a (partiteVertexEquiv k n p) = true

/-- Membership in `supportPartiteSet a`. -/
@[simp] theorem mem_supportPartiteSet {k n : ℕ} {a : Fin (k * n) → Bool} {p : Fin k × Fin n} :
    p ∈ supportPartiteSet a ↔ a (partiteVertexEquiv k n p) = true := by
  simp [supportPartiteSet]

/-- Cardinality of `supportPartiteSet a` equals the Hamming weight of `a`. -/
theorem card_supportPartiteSet {k n : ℕ} (a : Fin (k * n) → Bool) :
    (supportPartiteSet a).card = #(Finset.univ.filter fun u : Fin (k * n) ↦ a u = true) := by
  refine Finset.card_bij (fun p _ ↦ partiteVertexEquiv k n p)
    (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_supportPartiteSet.mp hp)⟩)
    (fun _ _ _ _ h ↦ (partiteVertexEquiv k n).injective h)
    (fun u hu ↦ ⟨(partiteVertexEquiv k n).symm u,
      mem_supportPartiteSet.mpr (by simpa using (Finset.mem_filter.mp hu).2),
      Equiv.apply_symm_apply _ u⟩)

/-- `IsWeightK k a` holds iff `(supportPartiteSet a).card = k`. -/
theorem isWeightK_iff_card_supportPartiteSet {k n : ℕ} (a : Fin (k * n) → Bool) :
    IsWeightK k a ↔ (supportPartiteSet a).card = k := by
  rw [isWeightK_iff, card_supportPartiteSet]

/-- An assignment `a : Fin (k * n) → Bool` is `k`-partite (`article.tex:555`) if it has weight `k`
and sets at most (hence exactly) one variable in each part `V_i` to `true`. -/
@[expose] def IsKPartiteAssignment {k n : ℕ} (a : Fin (k * n) → Bool) : Prop :=
  IsWeightK k a ∧ IsPartiteSubset (supportPartiteSet a)

/-- Per-part count `k_i = |S ∩ V_i|` (`article.tex:567`). -/
@[expose] def partCount {k n : ℕ} (S : Finset (Fin k × Fin n)) (i : Fin k) : ℕ :=
  #(S.filter fun p ↦ p.1 = i)

/-- Cardinality formula for `partCount S i`. -/
theorem partCount_eq {k n : ℕ} (S : Finset (Fin k × Fin n)) (i : Fin k) :
    partCount S i = #(S.filter fun p ↦ p.1 = i) := rfl

/-- Sum of `partCount S i` over all `i : Fin k` equals `S.card`. -/
theorem sum_partCount {k n : ℕ} (S : Finset (Fin k × Fin n)) :
    (∑ i : Fin k, partCount S i) = S.card := by
  simp only [partCount, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm,
    Finset.sum_congr rfl fun p _ ↦ (by simp : (∑ i : Fin k, if p.1 = i then 1 else 0) = 1)]

/-- Number of induced hyperedges `m(S) = |E(H[S])|` (`article.tex:567`). -/
@[expose] def inducedEdges {h k n : ℕ} (H : PartiteHypergraph h k (Fin n))
    (S : Finset (Fin k × Fin n)) : ℕ :=
  #(H.edges.filter (· ⊆ S))

/-- `inducedEdges H S = 0` when `H.edges = ∅`. -/
theorem inducedEdges_empty {h k n : ℕ} (H : PartiteHypergraph h k (Fin n))
    (he : H.edges = ∅) (S : Finset (Fin k × Fin n)) : inducedEdges H S = 0 := by
  simp [inducedEdges, he]

/-- For any `S` of cardinality `k`, `inducedEdges H S ≤ k.choose h`. -/
theorem inducedEdges_le_choose {h k n : ℕ} (H : PartiteHypergraph h k (Fin n))
    {S : Finset (Fin k × Fin n)} (hS : S.card = k) :
    inducedEdges H S ≤ k.choose h := by
  have hsub : H.edges.filter (· ⊆ S) ⊆ S.powersetCard h := fun e he ↦
    Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp he).2,
      H.edge_card e (Finset.mem_filter.mp he).1⟩
  calc inducedEdges H S ≤ (S.powersetCard h).card := Finset.card_le_card hsub
    _ = k.choose h := by rw [Finset.card_powersetCard, hS]

/-! ### 2. Claim 4.10 and Claim 4.14: Part-Count Quadratic Identities -/

/-- Claim 4.14 (`article.tex:788–803`): for any `c : Fin k → ℕ`,
`∑ p ∈ Finset.univ.powersetCard 2, (∏ i ∈ p, c i) + ∑ i : Fin k, (c i).choose 2 =
(∑ i : Fin k, c i).choose 2`. -/
theorem sum_pair_mul_add_sum_choose_two {k : ℕ} (c : Fin k → ℕ) :
    (∑ p ∈ (Finset.univ : Finset (Fin k)).powersetCard 2, ∏ i ∈ p, c i) +
      (∑ i : Fin k, (c i).choose 2) = (∑ i : Fin k, c i).choose 2 := by
  -- Combinatorial double-counting of `2`-element subsets of the disjoint union `Σ i : Fin k, Fin (c
  -- i)`
  let U := Finset.univ (α := Σ i : Fin k, Fin (c i))
  have hU_card : U.card = ∑ i : Fin k, c i := by
    simp [U, Fintype.card_sigma]
  rw [← hU_card, ← Finset.card_powersetCard]
  let same := (U.powersetCard 2).filter fun P ↦ (P.image Sigma.fst).card = 1
  let diff := (U.powersetCard 2).filter fun P ↦ (P.image Sigma.fst).card = 2
  have hunion : U.powersetCard 2 = diff ∪ same := by
    ext P
    simp only [diff, same, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hP ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    have hP2 : P.card = 2 := (Finset.mem_powersetCard.mp hP).2
    obtain ⟨x, y, _, rfl⟩ := Finset.card_eq_two.mp hP2
    by_cases hxy : x.1 = y.1
    · refine Or.inr ⟨hP, ?_⟩
      rw [Finset.image_insert, Finset.image_singleton, hxy, Finset.insert_eq_of_mem (by simp),
        Finset.card_singleton]
    · refine Or.inl ⟨hP, ?_⟩
      rw [Finset.image_insert, Finset.image_singleton, Finset.card_pair hxy]
  have hdisj : Disjoint diff same :=
    Finset.disjoint_filter.mpr fun _ _ h2 h1 ↦ absurd (h2.symm.trans h1) (by decide)
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  congr 1
  · -- `diff.card = ∑ p ∈ powersetCard 2, ∏ i ∈ p, c i`
    have hpart : diff = ((Finset.univ : Finset (Fin k)).powersetCard 2).biUnion fun p ↦
        (U.powersetCard 2).filter fun P ↦ P.image Sigma.fst = p := by
      ext P
      simp only [diff, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      exact ⟨fun ⟨hP2, him2⟩ ↦ ⟨P.image Sigma.fst, him2, hP2, rfl⟩,
        fun ⟨p, hp2, hP2, him⟩ ↦ ⟨hP2, him.symm ▸ hp2⟩⟩
    rw [hpart, Finset.card_biUnion (fun p₁ _ p₂ _ hne ↦
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2))]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hp).2
    rw [Finset.prod_pair hij]
    have hprod_card : ((Finset.univ : Finset (Fin (c i))) ×ˢ
        (Finset.univ : Finset (Fin (c j)))).card = c i * c j := by simp
    rw [← hprod_card]
    refine Finset.card_bij (fun ab _ ↦ ({⟨i, ab.1⟩, ⟨j, ab.2⟩} : Finset (Σ t, Fin (c t)))) ?_ ?_ ?_
    · intro ab _
      have hne_s : (⟨i, ab.1⟩ : Σ t, Fin (c t)) ≠ ⟨j, ab.2⟩ := fun h ↦ hij (congrArg Sigma.fst h)
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        Finset.card_pair hne_s⟩, ?_⟩
      rw [Finset.image_insert, Finset.image_singleton]
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ hEq
      have hm₁ : (⟨i, a₁⟩ : Σ t, Fin (c t)) ∈ ({⟨i, a₂⟩, ⟨j, b₂⟩} : Finset _) :=
        hEq ▸ Finset.mem_insert_self _ _
      have hm₂ : (⟨j, b₁⟩ : Σ t, Fin (c t)) ∈ ({⟨i, a₂⟩, ⟨j, b₂⟩} : Finset _) :=
        hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have ha : a₁ = a₂ := by
        rcases Finset.mem_insert.mp hm₁ with h1 | h2
        · exact eq_of_heq (Sigma.mk.inj h1).2
        · exact absurd (congrArg Sigma.fst (Finset.mem_singleton.mp h2)) hij
      have hb : b₁ = b₂ := by
        rcases Finset.mem_insert.mp hm₂ with h1 | h2
        · exact absurd (congrArg Sigma.fst h1).symm hij
        · exact eq_of_heq (Sigma.mk.inj (Finset.mem_singleton.mp h2)).2
      exact Prod.ext ha hb
    · intro P hP
      obtain ⟨hP_pow, him⟩ := Finset.mem_filter.mp hP
      have hi_im : i ∈ P.image Sigma.fst := by rw [him]; simp
      have hj_im : j ∈ P.image Sigma.fst := by rw [him]; simp
      obtain ⟨⟨i', a⟩, haP, hiEq⟩ := Finset.mem_image.mp hi_im
      obtain ⟨⟨j', b⟩, hbP, hjEq⟩ := Finset.mem_image.mp hj_im
      dsimp only at hiEq hjEq
      subst hiEq hjEq
      have hne_s : (⟨i', a⟩ : Σ t, Fin (c t)) ≠ ⟨j', b⟩ := fun h ↦ hij (congrArg Sigma.fst h)
      have hsub : ({⟨i', a⟩, ⟨j', b⟩} : Finset _) ⊆ P := fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact haP
        · rw [Finset.mem_singleton.mp hz']; exact hbP
      have hEqP := Finset.eq_of_subset_of_card_le hsub
        (by rw [(Finset.mem_powersetCard.mp hP_pow).2, Finset.card_pair hne_s])
      exact ⟨(a, b), by simp, hEqP⟩
  · -- `same.card = ∑ i : Fin k, (c i).choose 2`
    have hpart : same = Finset.univ.biUnion fun i : Fin k ↦
        (U.powersetCard 2).filter fun P ↦ P.image Sigma.fst = {i} := by
      ext P
      simp only [same, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hP, h1⟩ ↦ let ⟨i, hi⟩ := Finset.card_eq_one.mp h1; ⟨i, hP, hi⟩,
        fun ⟨i, hP, hi⟩ ↦ ⟨hP, by rw [hi, Finset.card_singleton]⟩⟩
    rw [hpart, Finset.card_biUnion (fun i₁ _ i₂ _ hne ↦
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
        hne (Finset.singleton_injective (h1.symm.trans h2)))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpow_ci : ((Finset.univ : Finset (Fin (c i))).powersetCard 2).card = (c i).choose 2 := by
      simp
    rw [← hpow_ci]
    refine Finset.card_bij
      (fun Q _ ↦ Q.map ⟨fun a ↦ (⟨i, a⟩ : Σ t, Fin (c t)),
        fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2⟩)
      ?_ ?_ ?_
    · intro Q hQ
      have hQ2 := (Finset.mem_powersetCard.mp hQ).2
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hQ2
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        by rw [Finset.card_map, Finset.card_pair hab]⟩, ?_⟩
      rw [Finset.map_insert, Finset.map_singleton, Finset.image_insert, Finset.image_singleton]
      change ({(⟨i, a⟩ : Σ t, Fin (c t)).1, (⟨i, b⟩ : Σ t, Fin (c t)).1} : Finset (Fin k)) = {i}
      ext t
      simp
    · intro Q₁ _ Q₂ _ hEq
      ext a
      have hm := congrArg ((⟨i, a⟩ : Σ t, Fin (c t)) ∈ ·) hEq
      simp only [Finset.mem_map] at hm
      exact ⟨fun h1 ↦ by
          obtain ⟨a', ha', hEq'⟩ := hm.mp ⟨a, h1, rfl⟩
          exact eq_of_heq (Sigma.mk.inj hEq').2 ▸ ha',
        fun h2 ↦ by
          obtain ⟨a', ha', hEq'⟩ := hm.mpr ⟨a, h2, rfl⟩
          exact eq_of_heq (Sigma.mk.inj hEq').2 ▸ ha'⟩
    · intro P hP
      obtain ⟨hP_pow, him⟩ := Finset.mem_filter.mp hP
      obtain ⟨⟨i₁, a⟩, ⟨i₂, b⟩, hne_s, rfl⟩ :=
        Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hP_pow).2
      have hi₁ : i₁ = i := Finset.mem_singleton.mp (him ▸ Finset.mem_image_of_mem Sigma.fst
        (Finset.mem_insert_self _ _))
      have hi₂ : i₂ = i := Finset.mem_singleton.mp (him ▸ Finset.mem_image_of_mem Sigma.fst
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      cases hi₁; cases hi₂
      have hab : a ≠ b := fun h ↦ hne_s (congrArg (Sigma.mk i) h)
      refine ⟨{a, b}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hab⟩, ?_⟩
      rw [Finset.map_insert, Finset.map_singleton]
      rfl

/-- Claim 4.10 (`article.tex:630–654`): if `∑ i : Fin k, c i = k`, then
`∑ p ∈ Finset.univ.powersetCard 2, (∏ i ∈ p, c i) ≤ k.choose 2`, with equality if and only if
`∀ i : Fin k, c i = 1`. -/
theorem sum_pair_mul_le_choose_two_iff {k : ℕ} {c : Fin k → ℕ} (hsum : (∑ i : Fin k, c i) = k) :
    (∑ p ∈ (Finset.univ : Finset (Fin k)).powersetCard 2, ∏ i ∈ p, c i) ≤ k.choose 2 ∧
    ((∑ p ∈ (Finset.univ : Finset (Fin k)).powersetCard 2, ∏ i ∈ p, c i) = k.choose 2 ↔
      ∀ i : Fin k, c i = 1) := by
  have hid := sum_pair_mul_add_sum_choose_two c
  rw [hsum] at hid
  refine ⟨by omega, ?_⟩
  have heq_iff : (∑ p ∈ (Finset.univ : Finset (Fin k)).powersetCard 2, ∏ i ∈ p, c i) = k.choose 2 ↔
      (∑ i : Fin k, (c i).choose 2) = 0 := ⟨by omega, by omega⟩
  rw [heq_iff, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)]
  constructor
  · intro hle1
    have hci_le1 : ∀ i : Fin k, c i ≤ 1 := fun i ↦ by
      by_contra hgt
      have hge2 : 2 ≤ c i := by omega
      have hpos : 0 < (c i).choose 2 := Nat.choose_pos hge2
      have h0 := hle1 i (Finset.mem_univ i)
      omega
    intro i
    by_contra hne1
    have hci0 : c i = 0 := by have := hci_le1 i; omega
    have hlt : (∑ j : Fin k, c j) < k := by
      calc ∑ j : Fin k, c j = c i + ∑ j ∈ Finset.univ.erase i, c j :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
        _ ≤ 0 + ∑ _j ∈ Finset.univ.erase i, 1 :=
            Nat.add_le_add (by omega) (Finset.sum_le_sum fun j _ ↦ hci_le1 j)
        _ = k - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
        _ < k := by
            have hk_pos : 0 < k := Fin.pos i
            omega
    omega
  · intro hall1 i _
    rw [hall1 i]; decide

/-- An assignment `a` of weight `k` is `k`-partite if and only if
`partCount (supportPartiteSet a) i = 1` for every `i : Fin k` (equivalently
`∑ i, (partCount (supportPartiteSet a) i).choose 2 = 0`). -/
theorem isKPartiteAssignment_iff_forall_partCount_eq_one {k n : ℕ} {a : Fin (k * n) → Bool}
    (ha : IsWeightK k a) :
    IsKPartiteAssignment a ↔ ∀ i : Fin k, partCount (supportPartiteSet a) i = 1 := by
  let S := supportPartiteSet a
  have hScard : S.card = k := (isWeightK_iff_card_supportPartiteSet a).mp ha
  have hsum : (∑ i : Fin k, partCount S i) = k := (sum_partCount S).trans hScard
  constructor
  · rintro ⟨_, hpart⟩ i
    have hle1 : ∀ j : Fin k, partCount S j ≤ 1 := fun j ↦
      Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦
        hpart p₁ (Finset.mem_filter.mp hp₁).1 p₂ (Finset.mem_filter.mp hp₂).1
          ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
    have h0 : (∑ j : Fin k, (partCount S j).choose 2) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Nat.choose_eq_zero_of_lt (by have := hle1 j; omega)
    have hid := sum_pair_mul_add_sum_choose_two (partCount S)
    rw [hsum, h0, add_zero] at hid
    exact (sum_pair_mul_le_choose_two_iff hsum).2.mp hid i
  · intro hall1
    refine ⟨ha, fun p₁ hp₁ p₂ hp₂ h1 ↦ ?_⟩
    have hc1 : #(S.filter fun p ↦ p.1 = p₁.1) = 1 := hall1 p₁.1
    exact Finset.card_le_one.mp hc1.le
      p₁ (Finset.mem_filter.mpr ⟨hp₁, rfl⟩) p₂ (Finset.mem_filter.mpr ⟨hp₂, h1.symm⟩)

/-! ### 3. Construction 1 (`β > 0`) and Case 1 Theorems (`Lemma 4.7` – `Lemma 4.11`) -/

/-- Emit the `6` symmetrized `S_3` constraints of `φ` on an ordered triple `(u_0, u_1, u_2)` in
`Fin N` for the singleton family `[ConstraintPred.mk 3 φ]`. -/
@[expose] def symTripleConstraints (φ : (Fin 3 → Bool) → Bool) {N : ℕ} (u₀ u₁ u₂ : Fin N) :
    List (CSPConstraint [ConstraintPred.mk 3 φ] N) :=
  let base : Fin 3 → Fin N := ![u₀, u₁, u₂]
  permsFin3.map fun π ↦
    { predIdx := ⟨0, Nat.zero_lt_succ 0⟩
      vars := base ∘ π }

/-- Expansion of `symTripleConstraints φ u₀ u₁ u₂`. -/
theorem symTripleConstraints_eq (φ : (Fin 3 → Bool) → Bool) {N : ℕ} (u₀ u₁ u₂ : Fin N) :
    symTripleConstraints φ u₀ u₁ u₂ =
      permsFin3.map fun π ↦
        { predIdx := ⟨0, Nat.zero_lt_succ 0⟩
          vars := (![u₀, u₁, u₂] : Fin 3 → Fin N) ∘ π } := rfl

/-- Exact evaluation of `symTripleConstraints φ u₀ u₁ u₂` on a Boolean assignment `a`. -/
theorem eval_symTripleConstraints (φ : (Fin 3 → Bool) → Bool) {N : ℕ}
    (u₀ u₁ u₂ : Fin N) (a : Fin N → Bool) :
    ((symTripleConstraints φ u₀ u₁ u₂).map fun c ↦
      boolToInt ((([ConstraintPred.mk 3 φ] : ConstraintFamily)[c.predIdx]).pred
        (a ∘ c.vars))).sum =
      symAlpha φ * (boolToInt (a u₀) * boolToInt (a u₁) * boolToInt (a u₂)) +
      symBeta φ * (boolToInt (a u₀) * boolToInt (a u₁) + boolToInt (a u₀) * boolToInt (a u₂) +
        boolToInt (a u₁) * boolToInt (a u₂)) +
      symGamma φ * (boolToInt (a u₀) + boolToInt (a u₁) + boolToInt (a u₂)) +
      symDelta φ := by
  let x : Fin 3 → Bool := ![a u₀, a u₁, a u₂]
  have hmap : ((symTripleConstraints φ u₀ u₁ u₂).map fun c ↦
      boolToInt ((([ConstraintPred.mk 3 φ] : ConstraintFamily)[c.predIdx]).pred (a ∘ c.vars))) =
      (permsFin3.map fun π ↦ boolToInt (φ (x ∘ π))) := by
    simp only [symTripleConstraints, List.map_map]
    refine List.map_congr_left fun π _ ↦ ?_
    change boolToInt (φ (a ∘ (![u₀, u₁, u₂] ∘ π))) = boolToInt (φ (x ∘ π))
    refine congrArg (fun g ↦ boolToInt (φ g)) (funext fun i ↦ ?_)
    have h3 : π i = 0 ∨ π i = 1 ∨ π i = 2 := by
      have hlt := (π i).isLt
      rcases hv : (π i).val with _ | _ | _ | m
      · exact Or.inl (Fin.ext hv)
      · exact Or.inr (Or.inl (Fin.ext hv))
      · exact Or.inr (Or.inr (Fin.ext hv))
      · omega
    rcases h3 with h0 | h1 | h2
    · simp [Function.comp_apply, h0, x]
    · simp [Function.comp_apply, h1, x]
    · simp [Function.comp_apply, h2, x]
  rw [hmap, (sum_permsFin3_boolToInt_eq φ x).1, (sum_permsFin3_boolToInt_eq φ x).2]
  simp [x]

/-- Extract the sorted `3`-tuple `(u_0, u_1, u_2)` (`u_0 < u_1 < u_2`) of an edge `c` in
`((toFinUniform H).edges.image (listBaseCode (k * n) ∘ edgeSortedList)).sort (· ≤ ·)`. -/
@[expose] def hypergraphSymConstraints (φ : (Fin 3 → Bool) → Bool) {k n : ℕ}
    (H : PartiteHypergraph 3 k (Fin n)) :
    List (CSPConstraint [ConstraintPred.mk 3 φ] (k * n)) :=
  if hkn : 0 < k * n then
    let N := k * n
    let codes := ((toFinUniform H).edges.image fun e ↦ listBaseCode N (edgeSortedList e)).sort (· ≤
      ·)
    codes.flatMap fun c ↦
      let u₀ : Fin N := ⟨c % N, Nat.mod_lt _ hkn⟩
      let u₁ : Fin N := ⟨(c / N) % N, Nat.mod_lt _ hkn⟩
      let u₂ : Fin N := ⟨(c / N / N) % N, Nat.mod_lt _ hkn⟩
      symTripleConstraints φ u₀ u₁ u₂
  else []

/-- Expansion of `hypergraphSymConstraints φ H`. -/
theorem hypergraphSymConstraints_eq (φ : (Fin 3 → Bool) → Bool) {k n : ℕ}
    (H : PartiteHypergraph 3 k (Fin n)) :
    hypergraphSymConstraints φ H =
      if hkn : 0 < k * n then
        let N := k * n
        let codes :=
          ((toFinUniform H).edges.image fun e ↦ listBaseCode N (edgeSortedList e)).sort (· ≤ ·)
        codes.flatMap fun c ↦
          let u₀ : Fin N := ⟨c % N, Nat.mod_lt _ hkn⟩
          let u₁ : Fin N := ⟨(c / N) % N, Nat.mod_lt _ hkn⟩
          let u₂ : Fin N := ⟨(c / N / N) % N, Nat.mod_lt _ hkn⟩
          symTripleConstraints φ u₀ u₁ u₂
      else [] := rfl

/-- Construction 4.1 (`article.tex:558–562`): Case 1 (`β > 0`) CSP instance placing `φ_sym(u, v, w)`
on every hyperedge `{u, v, w} ∈ E(targetGraph φ G)`. -/
@[expose, simps] def construction1Instance (φ : (Fin 3 → Bool) → Bool) {k n : ℕ}
    (G : PartiteHypergraph 3 k (Fin n)) : CSPInstance [ConstraintPred.mk 3 φ] where
  n := k * n
  constraints := hypergraphSymConstraints φ (targetGraph φ G)

/-- Exact constraint count `6 * |E(targetGraph φ G)|` of `construction1Instance φ G`. -/
theorem length_construction1Instance (φ : (Fin 3 → Bool) → Bool) {k n : ℕ}
    (G : PartiteHypergraph 3 k (Fin n)) :
    (construction1Instance φ G).constraints.length = 6 * (targetGraph φ G).edges.card := by
  dsimp only [construction1Instance, hypergraphSymConstraints]
  split_ifs with hkn
  · rw [List.length_flatMap]
    have hlen6 : ∀ u₀ u₁ u₂ : Fin (k * n), (symTripleConstraints φ u₀ u₁ u₂).length = 6 :=
      fun _ _ _ ↦ rfl
    simp only [hlen6, List.map_const', Finset.length_sort,
      card_image_edgeCode (by decide : 1 ≤ 3) (k * n) (toFinUniform (targetGraph φ G)),
      card_edges_toFinUniform, List.sum_replicate, smul_eq_mul]
    ring
  · have hemp : (targetGraph φ G).edges = ∅ := by
      ext e
      simp only [Finset.notMem_empty, iff_false]
      intro he
      obtain ⟨p, _⟩ := Finset.card_pos.mp (by rw [(targetGraph φ G).edge_card e he]; decide)
      exact hkn (by have := (partiteVertexEquiv k n p).isLt; omega)
    simp [hemp]

private lemma sum_hypergraphSymConstraints_eq (φ : (Fin 3 → Bool) → Bool) {k n : ℕ}
    (H : PartiteHypergraph 3 k (Fin n)) (a : Fin (k * n) → Bool) :
    ((hypergraphSymConstraints φ H).map fun c ↦
      boolToInt ((([ConstraintPred.mk 3 φ] : ConstraintFamily)[c.predIdx]).pred
        (a ∘ c.vars))).sum =
      ∑ e ∈ H.edges,
        (symAlpha φ * (∏ p ∈ e, boolToInt (a (partiteVertexEquiv k n p))) +
         symBeta φ * (∑ q ∈ e.powersetCard 2, ∏ p ∈ q, boolToInt (a (partiteVertexEquiv k n p))) +
         symGamma φ * (∑ p ∈ e, boolToInt (a (partiteVertexEquiv k n p))) +
         symDelta φ) := by
  let val (p : Fin k × Fin n) : ℤ := boolToInt (a (partiteVertexEquiv k n p))
  let edgeTerm (e : Finset (Fin k × Fin n)) : ℤ :=
    symAlpha φ * (∏ p ∈ e, val p) +
    symBeta φ * (∑ q ∈ e.powersetCard 2, ∏ p ∈ q, val p) +
    symGamma φ * (∑ p ∈ e, val p) + symDelta φ
  dsimp only [hypergraphSymConstraints]
  split_ifs with hkn
  · let N := k * n
    let codeFn (e' : Finset (Fin N)) : ℕ := listBaseCode N (edgeSortedList e')
    let img := (toFinUniform H).edges.image codeFn
    rw [List.map_flatMap, list_sum_flatMap,
      ← list_sum_toFinset _ (Finset.sort_nodup img (· ≤ ·)),
      (by ext x; simp : (img.sort (· ≤ ·)).toFinset = img)]
    have hinj_code : Set.InjOn codeFn ((toFinUniform H).edges : Set _) := fun e₁ he₁ e₂ he₂ hEq ↦
      edgeSortedList_inj (listBaseCode_inj hkn
        (by rw [length_edgeSortedList, length_edgeSortedList, (toFinUniform H).edge_card e₁ he₁,
          (toFinUniform H).edge_card e₂ he₂])
        (fun _ hx ↦ mem_edgeSortedList_lt e₁ hx) (fun _ hx ↦ mem_edgeSortedList_lt e₂ hx) hEq)
    rw [Finset.sum_image hinj_code]
    simp only [toFinUniform_edges]
    have hinj_map : Set.InjOn (fun e : Finset (Fin k × Fin n) ↦
        e.map (partiteVertexEquiv k n).toEmbedding) (H.edges : Set _) := fun e₁ _ e₂ _ hEq ↦ by
      ext p; simpa using congrArg (partiteVertexEquiv k n p ∈ ·) hEq
    rw [Finset.sum_image hinj_map]
    refine Finset.sum_congr rfl fun e heH ↦ ?_
    let e' := e.map (partiteVertexEquiv k n).toEmbedding
    have he'_card : e'.card = 3 := by rw [Finset.card_map]; exact H.edge_card e heH
    have hdec : decodeBaseList N 3 (codeFn e') = edgeSortedList e' := by
      have hlen : (edgeSortedList e').length = 3 := (length_edgeSortedList e').trans he'_card
      rw [← hlen]
      exact decodeBaseList_listBaseCode hkn fun _ hx ↦ mem_edgeSortedList_lt e' hx
    let c := codeFn e'
    let u₀ : Fin N := ⟨c % N, Nat.mod_lt _ hkn⟩
    let u₁ : Fin N := ⟨(c / N) % N, Nat.mod_lt _ hkn⟩
    let u₂ : Fin N := ⟨(c / N / N) % N, Nat.mod_lt _ hkn⟩
    have hlist_eq : edgeSortedList e' = [u₀.val, u₁.val, u₂.val] := by
      rw [← hdec]; rfl
    have hpw := pairwise_lt_edgeSortedList e'
    rw [hlist_eq] at hpw
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true] at hpw
    have h01 : u₀ ≠ u₁ := fun h ↦ Nat.ne_of_lt hpw.1.1 (congrArg Fin.val h)
    have h02 : u₀ ≠ u₂ := fun h ↦ Nat.ne_of_lt hpw.1.2 (congrArg Fin.val h)
    have h12 : u₁ ≠ u₂ := fun h ↦ Nat.ne_of_lt hpw.2.1 (congrArg Fin.val h)
    have he'_eq : e' = {u₀, u₁, u₂} := by
      ext v
      have hm : v.val ∈ edgeSortedList e' ↔ v ∈ e' := by
        rw [mem_edgeSortedList]
        exact ⟨fun ⟨w, hw, hEq⟩ ↦ Fin.ext hEq ▸ hw, fun hv ↦ ⟨v, hv, rfl⟩⟩
      rw [← hm, hlist_eq]
      simp [Fin.ext_iff]
    let p₀ := (partiteVertexEquiv k n).symm u₀
    let p₁ := (partiteVertexEquiv k n).symm u₁
    let p₂ := (partiteVertexEquiv k n).symm u₂
    have hp01 : p₀ ≠ p₁ := fun h ↦ h01 ((partiteVertexEquiv k n).symm.injective h)
    have hp02 : p₀ ≠ p₂ := fun h ↦ h02 ((partiteVertexEquiv k n).symm.injective h)
    have hp12 : p₁ ≠ p₂ := fun h ↦ h12 ((partiteVertexEquiv k n).symm.injective h)
    have he_eq : e = {p₀, p₁, p₂} := by
      ext p
      have hm : partiteVertexEquiv k n p ∈ e' ↔ p ∈ e := by simp [e']
      rw [← hm, he'_eq]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.elim (fun h0 ↦ Or.inl ((partiteVertexEquiv k n).eq_symm_apply.mpr h0))
        (fun h1 ↦ h1.elim
          (fun h1' ↦ Or.inr (Or.inl ((partiteVertexEquiv k n).eq_symm_apply.mpr h1')))
          (fun h2' ↦ Or.inr (Or.inr ((partiteVertexEquiv k n).eq_symm_apply.mpr h2')))),
        by rintro (rfl | rfl | rfl) <;> simp [p₀, p₁, p₂]⟩
    change ((symTripleConstraints φ u₀ u₁ u₂).map fun c' ↦
      boolToInt ((([ConstraintPred.mk 3 φ] : ConstraintFamily)[c'.predIdx]).pred
        (a ∘ c'.vars))).sum = _
    rw [eval_symTripleConstraints φ u₀ u₁ u₂ a, he_eq]
    have hp_pow2 : ({p₀, p₁, p₂} : Finset (Fin k × Fin n)).powersetCard 2 =
        {{p₀, p₁}, {p₀, p₂}, {p₁, p₂}} := by
      ext q
      simp only [Finset.mem_powersetCard, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hsub, hq2⟩
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hq2
        have hx := hsub (Finset.mem_insert_self x {y})
        have hy := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (Finset.pair_comm _ _)
        · exact absurd rfl hxy
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl (Finset.pair_comm _ _))
        · exact Or.inr (Or.inr (Finset.pair_comm _ _))
        · exact absurd rfl hxy
      · rintro (rfl | rfl | rfl)
        · exact ⟨by intro z hz; simp at hz ⊢; tauto, Finset.card_pair hp01⟩
        · exact ⟨by intro z hz; simp at hz ⊢; tauto, Finset.card_pair hp02⟩
        · exact ⟨by intro z hz; simp at hz ⊢; tauto, Finset.card_pair hp12⟩
    have hneq_01_02 : ({p₀, p₁} : Finset _) ≠ {p₀, p₂} := fun h ↦ by
      have : p₁ ∈ ({p₀, p₂} : Finset _) := h ▸ (by simp)
      rcases Finset.mem_insert.mp this with h1 | h2
      · exact hp01 h1.symm
      · exact hp12 (Finset.mem_singleton.mp h2)
    have hneq_01_12 : ({p₀, p₁} : Finset _) ≠ {p₁, p₂} := fun h ↦ by
      have : p₀ ∈ ({p₁, p₂} : Finset _) := h ▸ (by simp)
      rcases Finset.mem_insert.mp this with h1 | h2
      · exact hp01 h1
      · exact hp02 (Finset.mem_singleton.mp h2)
    have hneq_02_12 : ({p₀, p₂} : Finset _) ≠ {p₁, p₂} := fun h ↦ by
      have : p₀ ∈ ({p₁, p₂} : Finset _) := h ▸ (by simp)
      rcases Finset.mem_insert.mp this with h1 | h2
      · exact hp01 h1
      · exact hp02 (Finset.mem_singleton.mp h2)
    rw [hp_pow2, Finset.sum_insert (by simp [hneq_01_02, hneq_01_12]),
      Finset.sum_insert (by simp [hneq_02_12]), Finset.sum_singleton,
      Finset.prod_pair hp01, Finset.prod_pair hp02, Finset.prod_pair hp12,
      Finset.prod_insert (by simp [hp01, hp02]), Finset.prod_pair hp12,
      Finset.sum_insert (by simp [hp01, hp02]), Finset.sum_pair hp12]
    simp only [p₀, p₁, p₂, Equiv.apply_symm_apply]
    ring
  · have hemp : H.edges = ∅ := by
      ext e
      simp only [Finset.notMem_empty, iff_false]
      intro he
      obtain ⟨p, _⟩ := Finset.card_pos.mp (by rw [H.edge_card e he]; decide)
      exact hkn (by have := (partiteVertexEquiv k n p).isLt; omega)
    simp [hemp]

/-- Lemma 4.7 (`article.tex:565–607`): on any `(2, λ)`-regular `k`-partite `3`-uniform hypergraph
`H` (`3 ≤ k`) and any weight-`k` assignment `a` (`S = supportPartiteSet a`,
`k_i = partCount S i`), evaluating `hypergraphSymConstraints φ H` equals
`m(S) * α + (∑_{i < j} k_i k_j) * λ * β + k * deg_1(H) * γ + |E(H)| * δ`. -/
theorem eval_hypergraphSymConstraints_weightK (φ : (Fin 3 → Bool) → Bool) {k n lam : ℕ}
    (hk : 3 ≤ k) {H : PartiteHypergraph 3 k (Fin n)} (hH : H.IsRegular lam)
    {a : Fin (k * n) → Bool} (ha : IsWeightK k a) :
    let S := supportPartiteSet a
    let deg1 := lam * (k - 1) * n / 2
    (((CSPInstance.mk (k * n) (hypergraphSymConstraints φ H)).eval a : ℤ)) =
      (inducedEdges H S : ℤ) * symAlpha φ +
      (∑ p ∈ (Finset.univ : Finset (Fin k)).powersetCard 2, ∏ i ∈ p, (partCount S i : ℤ)) *
        (lam : ℤ) * symBeta φ +
      (k : ℤ) * (deg1 : ℤ) * symGamma φ +
      (H.edges.card : ℤ) * symDelta φ := by
  intro S deg1
  have hScard : S.card = k := (isWeightK_iff_card_supportPartiteSet a).mp ha
  have hdeg1_reg : H.IsPartiteRegular 1 deg1 := by
    simpa [deg1, Nat.choose_one_right, pow_one] using
      (hH.mono_le (s' := 1) (by decide) (by decide) hk).2
  rw [CSPInstance.eval_cast_eq_sum, sum_hypergraphSymConstraints_eq]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  let val (p : Fin k × Fin n) : ℤ := boolToInt (a (partiteVertexEquiv k n p))
  -- 1. `α` term: `∑ e ∈ H.edges, ∏ p ∈ e, val p = inducedEdges H S`
  have hα_term : (∑ e ∈ H.edges, ∏ p ∈ e, val p) = (inducedEdges H S : ℤ) := by
    have hterm : ∀ e ∈ H.edges, (∏ p ∈ e, val p) = if e ⊆ S then (1 : ℤ) else 0 := fun e _ ↦ by
      split_ifs with hsub
      · exact Finset.prod_eq_one fun p hp ↦ by
          simp [val, mem_supportPartiteSet.mp (hsub hp)]
      · obtain ⟨p, hpe, hpS⟩ := Finset.not_subset.mp hsub
        exact Finset.prod_eq_zero hpe (by
          have : a (partiteVertexEquiv k n p) = false :=
            Bool.eq_false_iff.mpr fun ht ↦ hpS (mem_supportPartiteSet.mpr ht)
          simp [val, this])
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rfl
  -- 2. `γ` term: `∑ e ∈ H.edges, ∑ p ∈ e, val p = k * deg1`
  have hγ_term : (∑ e ∈ H.edges, ∑ p ∈ e, val p) = (k : ℤ) * (deg1 : ℤ) := by
    have h1 : (∑ e ∈ H.edges, ∑ p ∈ e, val p) =
        ∑ e ∈ H.edges, ∑ p ∈ S, if p ∈ e then (1 : ℤ) else 0 :=
      Finset.sum_congr rfl fun e _ ↦ by
        have hl : (∑ p ∈ e, val p) = ∑ p ∈ e, if p ∈ S then (1 : ℤ) else 0 :=
          Finset.sum_congr rfl fun p _ ↦ by
            by_cases hp : p ∈ S
            · simp [hp, val, mem_supportPartiteSet.mp hp]
            · have hf : a (partiteVertexEquiv k n p) = false :=
                Bool.eq_false_iff.mpr fun ht ↦ hp (mem_supportPartiteSet.mpr ht)
              simp [hp, val, hf]
        rw [hl, ← Finset.sum_filter, ← Finset.sum_filter]
        exact Finset.sum_congr (by ext p; simp [and_comm]) fun _ _ ↦ rfl
    rw [h1, Finset.sum_comm]
    have hcodeg : ∀ p ∈ S, (∑ e ∈ H.edges, if p ∈ e then (1 : ℤ) else 0) = (deg1 : ℤ) :=
      fun p _ ↦ by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have heq_f : H.edges.filter (p ∈ ·) = H.edges.filter ({p} ⊆ ·) := by
          ext e; simp
        rw [heq_f, ← TauCeti.UniformHypergraph.codegree_def]
        exact_mod_cast hdeg1_reg {p} (Finset.card_singleton p)
          (fun _ hu _ hv _ ↦ by simp_all)
    rw [Finset.sum_congr rfl hcodeg, Finset.sum_const, hScard, nsmul_eq_mul]
  -- 3. `β` term: `∑ e ∈ H.edges, ∑ q ∈ e.powersetCard 2, ∏ p ∈ q, val p = (∑_{i < j} k_i k_j) * λ`
  have hβ_term : (∑ e ∈ H.edges, ∑ q ∈ e.powersetCard 2, ∏ p ∈ q, val p) =
      (∑ p ∈ (Finset.univ : Finset (Fin k)).powersetCard 2, ∏ i ∈ p, (partCount S i : ℤ)) *
        (lam : ℤ) := by
    let partPairs := (S.powersetCard 2).filter IsPartiteSubset
    have hswap : (∑ e ∈ H.edges, ∑ q ∈ e.powersetCard 2, ∏ p ∈ q, val p) =
        ∑ q ∈ partPairs, ∑ e ∈ H.edges, if q ⊆ e then (1 : ℤ) else 0 := by
      have hlhs : ∀ e ∈ H.edges, (∑ q ∈ e.powersetCard 2, ∏ p ∈ q, val p) =
          ∑ q ∈ partPairs, if q ⊆ e then (1 : ℤ) else 0 := fun e heH ↦ by
        have hterm : ∀ q ∈ e.powersetCard 2, (∏ p ∈ q, val p) =
            if q ⊆ S then (1 : ℤ) else 0 := fun q _ ↦ by
          split_ifs with hsub
          · exact Finset.prod_eq_one fun p hp ↦ by simp [val, mem_supportPartiteSet.mp (hsub hp)]
          · obtain ⟨p, hpq, hpS⟩ := Finset.not_subset.mp hsub
            exact Finset.prod_eq_zero hpq (by
              have hf : a (partiteVertexEquiv k n p) = false :=
                Bool.eq_false_iff.mpr fun ht ↦ hpS (mem_supportPartiteSet.mpr ht)
              simp [val, hf])
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext q
        simp only [partPairs, Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨fun ⟨⟨hqe, hq2⟩, hqS⟩ ↦
            ⟨⟨⟨hqS, hq2⟩, fun u hu v hv h ↦ H.partite e heH u (hqe hu) v (hqe hv) h⟩, hqe⟩,
          fun ⟨⟨⟨hqS, hq2⟩, _⟩, hqe⟩ ↦ ⟨⟨hqe, hq2⟩, hqS⟩⟩
      rw [Finset.sum_congr rfl hlhs, Finset.sum_comm]
    rw [hswap]
    have hlam_each : ∀ q ∈ partPairs, (∑ e ∈ H.edges, if q ⊆ e then (1 : ℤ) else 0) = (lam : ℤ) :=
      fun q hq ↦ by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
          ← TauCeti.UniformHypergraph.codegree_def]
        obtain ⟨hq_pow, hq_part⟩ := Finset.mem_filter.mp hq
        exact_mod_cast hH q (Finset.mem_powersetCard.mp hq_pow).2 hq_part
    rw [Finset.sum_congr rfl hlam_each, Finset.sum_const, nsmul_eq_mul]
    congr 1
    -- Count `partPairs` by grouping on `q.image Prod.fst ∈ powersetCard 2`
    have hpart_count : (partPairs.card : ℤ) =
        ∑ p ∈ (Finset.univ : Finset (Fin k)).powersetCard 2, ∏ i ∈ p, (partCount S i : ℤ) := by
      have hbi : partPairs = ((Finset.univ : Finset (Fin k)).powersetCard 2).biUnion fun P ↦
          partPairs.filter fun q ↦ q.image Prod.fst = P := by
        ext q
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powersetCard,
          Finset.subset_univ, true_and]
        refine ⟨fun hq ↦ ⟨q.image Prod.fst, ?_, hq, rfl⟩, fun ⟨_, _, hq, _⟩ ↦ hq⟩
        obtain ⟨hq_pow, hq_part⟩ := Finset.mem_filter.mp hq
        exact hq_part.card_image_fst.trans (Finset.mem_powersetCard.mp hq_pow).2
      rw [hbi, Finset.card_biUnion (fun P₁ _ P₂ _ hne ↦
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)), Nat.cast_sum]
      refine Finset.sum_congr rfl fun P hP ↦ ?_
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hP).2
      rw [Finset.prod_pair hij, ← Nat.cast_mul]
      congr 1
      let Si := S.filter fun p ↦ p.1 = i
      let Sj := S.filter fun p ↦ p.1 = j
      change (partPairs.filter fun q ↦ q.image Prod.fst = {i, j}).card = Si.card * Sj.card
      rw [← Finset.card_product]
      symm
      refine Finset.card_bij (fun ab _ ↦ ({ab.1, ab.2} : Finset (Fin k × Fin n))) ?_ ?_ ?_
      · rintro ⟨u, v⟩ huv
        obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
        obtain ⟨huS, hui⟩ := Finset.mem_filter.mp hu
        obtain ⟨hvS, hvj⟩ := Finset.mem_filter.mp hv
        have huv_ne : u ≠ v := fun h ↦ hij (hui.symm.trans (congrArg Prod.fst h |>.trans hvj))
        have hpart_uv : IsPartiteSubset ({u, v} : Finset _) := fun x hx y hy h1 ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx' <;>
            rcases Finset.mem_insert.mp hy with rfl | hy'
          · rfl
          · rw [Finset.mem_singleton.mp hy'] at h1
            exact absurd (hui.symm.trans (h1.trans hvj)) hij
          · rw [Finset.mem_singleton.mp hx'] at h1
            exact absurd (hui.symm.trans (h1.symm.trans hvj)) hij
          · rw [Finset.mem_singleton.mp hx', Finset.mem_singleton.mp hy']
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨fun z hz ↦ by
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact huS
            · rw [Finset.mem_singleton.mp hz']; exact hvS, Finset.card_pair huv_ne⟩, hpart_uv⟩, ?_⟩
        rw [Finset.image_insert, Finset.image_singleton, hui, hvj]
      · rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hEq
        have hui₁ := (Finset.mem_filter.mp (Finset.mem_product.mp h₁).1).2
        have hvj₁ := (Finset.mem_filter.mp (Finset.mem_product.mp h₁).2).2
        have hui₂ := (Finset.mem_filter.mp (Finset.mem_product.mp h₂).1).2
        have hvj₂ := (Finset.mem_filter.mp (Finset.mem_product.mp h₂).2).2
        have hm_u : u₁ ∈ ({u₂, v₂} : Finset _) := hEq ▸ Finset.mem_insert_self u₁ _
        have hm_v : v₁ ∈ ({u₂, v₂} : Finset _) :=
          hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
        have huEq : u₁ = u₂ := by
          rcases Finset.mem_insert.mp hm_u with rfl | h'
          · rfl
          · exact absurd (hui₁.symm.trans
              (congrArg Prod.fst (Finset.mem_singleton.mp h') |>.trans hvj₂)) hij
        have hvEq : v₁ = v₂ := by
          rcases Finset.mem_insert.mp hm_v with rfl | h'
          · exact absurd (hui₂.symm.trans hvj₁) hij
          · exact Finset.mem_singleton.mp h'
        exact Prod.ext huEq hvEq
      · intro q hq
        obtain ⟨hq_pp, him⟩ := Finset.mem_filter.mp hq
        obtain ⟨hq_pow, hq_part⟩ := Finset.mem_filter.mp hq_pp
        obtain ⟨hqS, hq2⟩ := Finset.mem_powersetCard.mp hq_pow
        have hi_in : i ∈ q.image Prod.fst := by rw [him]; simp
        have hj_in : j ∈ q.image Prod.fst := by rw [him]; simp
        obtain ⟨u, huq, hui⟩ := Finset.mem_image.mp hi_in
        obtain ⟨v, hvq, hvj⟩ := Finset.mem_image.mp hj_in
        have huv_ne : u ≠ v := fun h ↦ hij (hui.symm.trans (congrArg Prod.fst h |>.trans hvj))
        have hsub : ({u, v} : Finset _) ⊆ q := fun z hz ↦ by
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact huq
          · rw [Finset.mem_singleton.mp hz']; exact hvq
        have hEq := Finset.eq_of_subset_of_card_le hsub (by rw [hq2, Finset.card_pair huv_ne])
        exact ⟨(u, v), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨hqS huq, hui⟩, Finset.mem_filter.mpr ⟨hqS hvq, hvj⟩⟩, hEq⟩
    exact hpart_count
  rw [hα_term, hβ_term, hγ_term]
  ring

/-- Lemma 4.7 (`article.tex:565–573`) specialized to `construction1Instance φ G`: for `3 < k`,
`symAlpha φ ≠ 0`, `G.IsRegular μ`, and any weight-`k` assignment `a`,
`(construction1Instance φ G).eval a` equals `m(S) α + (∑_{i < j} k_i k_j) λ β + c_1` where `c_1` is
independent of `a`. -/
theorem case1_eval_any_weightK (φ : (Fin 3 → Bool) → Bool) {k n μ : ℕ}
    (hk : 3 < k) (hα : symAlpha φ ≠ 0) {G : PartiteHypergraph 3 k (Fin n)} (hG : G.IsRegular μ) :
    let G' := targetGraph φ G
    let lam := targetLambda φ k n μ
    let deg1 := lam * (k - 1) * n / 2
    let c₁ : ℤ := (k : ℤ) * (deg1 : ℤ) * symGamma φ + (G'.edges.card : ℤ) * symDelta φ
    ∀ {a : Fin (k * n) → Bool}, IsWeightK k a →
      let S := supportPartiteSet a
      (((construction1Instance φ G).eval a : ℤ)) =
        (inducedEdges G' S : ℤ) * symAlpha φ +
        (∑ p ∈ (Finset.univ : Finset (Fin k)).powersetCard 2, ∏ i ∈ p, (partCount S i : ℤ)) *
          (lam : ℤ) * symBeta φ + c₁ := by
  intro G' lam deg1 c₁ a ha S
  have hReg' := (obs_regularity_targetGraph φ hk hα hG).1
  have h := eval_hypergraphSymConstraints_weightK φ (by omega) hReg' ha
  dsimp only [construction1Instance, S, G', lam, deg1, c₁] at h ⊢
  linarith

/-- Sharp repair of Corollary 4.8 (`article.tex:610–616`, `679`): for any `k`-partite assignment
`a`, `(construction1Instance φ G).eval a = m(S) α + \binom{k}{2} λ β + k deg(u) γ + |E(G')| δ`
(replacing the typo `|E(G)| δ` in `article.tex:614` with `|E(G')| δ` as in `article.tex:679`). -/
theorem case1_eval_kPartite (φ : (Fin 3 → Bool) → Bool) {k n μ : ℕ}
    (hk : 3 < k) (hα : symAlpha φ ≠ 0) {G : PartiteHypergraph 3 k (Fin n)} (hG : G.IsRegular μ)
    {a : Fin (k * n) → Bool} (ha : IsKPartiteAssignment a) :
    let G' := targetGraph φ G
    let lam := targetLambda φ k n μ
    let deg1 := lam * (k - 1) * n / 2
    let S := supportPartiteSet a
    (((construction1Instance φ G).eval a : ℤ)) =
      (inducedEdges G' S : ℤ) * symAlpha φ +
      (k.choose 2 : ℤ) * (lam : ℤ) * symBeta φ +
      (k : ℤ) * (deg1 : ℤ) * symGamma φ +
      (G'.edges.card : ℤ) * symDelta φ := by
  intro G' lam deg1 S
  have h1 := case1_eval_any_weightK φ hk hα hG ha.1
  have hall1 := (isKPartiteAssignment_iff_forall_partCount_eq_one ha.1).mp ha
  have hpair : (∑ p ∈ (Finset.univ : Finset (Fin k)).powersetCard 2,
      ∏ i ∈ p, (partCount S i : ℤ)) = (k.choose 2 : ℤ) := by
    have hterm : ∀ p ∈ (Finset.univ : Finset (Fin k)).powersetCard 2,
        (∏ i ∈ p, (partCount S i : ℤ)) = 1 := fun p _ ↦
      Finset.prod_eq_one fun i _ ↦ by rw [hall1 i]; rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  dsimp only [G', lam, deg1, S] at h1 ⊢
  rw [hpair] at h1
  linarith

/-- Baseline `k`-partite assignment selecting vertex `(i, 0)` in each part `i : Fin k` (`1 ≤ n`). -/
@[expose] def aBasePartite (k n : ℕ) (hn : 1 ≤ n) : Fin (k * n) → Bool :=
  fun u ↦ decide (((partiteVertexEquiv k n).symm u).2 = ⟨0, hn⟩)

/-- Support of `aBasePartite k n hn` is `{(i, 0) | i : Fin k}`. -/
theorem supportPartiteSet_aBasePartite (k n : ℕ) (hn : 1 ≤ n) :
    supportPartiteSet (aBasePartite k n hn) =
      Finset.univ.image (fun i : Fin k ↦ (i, (⟨0, hn⟩ : Fin n))) := by
  ext p
  simp only [mem_supportPartiteSet, aBasePartite, Equiv.symm_apply_apply, decide_eq_true_eq,
    Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ ⟨p.1, Prod.ext rfl h.symm⟩, fun ⟨_, h⟩ ↦ (congrArg Prod.snd h).symm⟩

/-- `aBasePartite k n hn` is always a `k`-partite assignment. -/
theorem isKPartiteAssignment_aBasePartite (k n : ℕ) (hn : 1 ≤ n) :
    IsKPartiteAssignment (aBasePartite k n hn) := by
  have hS := supportPartiteSet_aBasePartite k n hn
  refine ⟨(isWeightK_iff_card_supportPartiteSet _).mpr ?_, ?_⟩
  · rw [hS, Finset.card_image_of_injective _ fun _ _ h ↦ congrArg Prod.fst h,
      Finset.card_univ, Fintype.card_fin]
  · rw [hS]
    intro p₁ hp₁ p₂ hp₂ h1
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₁
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₂
    exact congrArg (fun i : Fin k ↦ (i, (⟨0, hn⟩ : Fin n))) h1

/-- Balanced `4`-partite `3`-uniform hypergraph on `Fin 4 × Fin m` whose hyperedges are all partite
triples `e` satisfying `(∑ p ∈ e, p.2.val) % m = r`. -/
@[expose] def modPartiteHypergraph (m r : ℕ) : PartiteHypergraph 3 4 (Fin m) where
  edges := (Finset.univ.powersetCard 3).filter fun e ↦
    IsPartiteSubset e ∧ (∑ p ∈ e, p.2.val) % m = r
  edge_card _ he := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
  partite _ he := (Finset.mem_filter.mp he).2.1

/-- `modPartiteHypergraph m r` (`0 < m`, `r < m`) is `(2, 2)`-regular with `4 * m ^ 2` hyperedges,
and for `2 ≤ m` its partite complement has `4 * (m - 1) * m ^ 2` hyperedges. -/
theorem isRegular_modPartiteHypergraph {m r : ℕ} (hm : 0 < m) (hr : r < m) :
    (modPartiteHypergraph m r).IsRegular 2 ∧
    (modPartiteHypergraph m r).edges.card = 4 * m ^ 2 ∧
    (2 ≤ m → (modPartiteHypergraph m r).compl.edges.card = 4 * (m - 1) * m ^ 2) := by
  have hReg : (modPartiteHypergraph m r).IsRegular 2 := by
    intro S hScard hSpart
    rw [TauCeti.UniformHypergraph.codegree_def]
    let P₀ := S.image Prod.fst
    have hP₀ : P₀.card = 2 := hSpart.card_image_fst.trans hScard
    let rem := (Finset.univ : Finset (Fin 4)) \ P₀
    have hrem : rem.card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ P₀), Finset.card_univ, Fintype.card_fin,
        hP₀]
    let s := (∑ p ∈ S, p.2.val) % m
    have hs_lt : s < m := Nat.mod_lt _ hm
    let vt : Fin m := ⟨(m + r - s) % m, Nat.mod_lt _ hm⟩
    have hvt_mod : (vt.val + ∑ p ∈ S, p.2.val) % m = r := by
      calc (vt.val + ∑ p ∈ S, p.2.val) % m
          = ((m + r - s) % m + s % m) % m := by
              dsimp only [vt, s]; rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod]
        _ = (m + r - s + s) % m := (Nat.add_mod (m + r - s) s m).symm
        _ = (m + r) % m := by rw [Nat.sub_add_cancel (by omega : s ≤ m + r)]
        _ = r := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hr]
    have hvt_uniq : ∀ v : Fin m, (v.val + ∑ p ∈ S, p.2.val) % m = r → v = vt := fun v hv ↦ by
      have hv_s : (v.val + s) % m = r := by dsimp only [s]; rwa [Nat.add_mod_mod]
      have hvt_s : (vt.val + s) % m = r := by dsimp only [s]; rwa [Nat.add_mod_mod]
      have hlt1 : (v.val + s) / m < 2 := Nat.div_lt_of_lt_mul (by have := v.isLt; omega)
      have hlt2 : (vt.val + s) / m < 2 := Nat.div_lt_of_lt_mul (by have := vt.isLt; omega)
      have hd1 : m * ((v.val + s) / m) + r = v.val + s := by
        rw [← hv_s]; exact Nat.div_add_mod _ _
      have hd2 : m * ((vt.val + s) / m) + r = vt.val + s := by
        rw [← hvt_s]; exact Nat.div_add_mod _ _
      generalize (v.val + s) / m = q1 at hlt1 hd1
      generalize (vt.val + s) / m = q2 at hlt2 hd2
      have := v.isLt; have := vt.isLt
      rcases (by omega : q1 = 0 ∨ q1 = 1) with rfl | rfl <;>
        rcases (by omega : q2 = 0 ∨ q2 = 1) with rfl | rfl <;>
        exact Fin.ext (by omega)
    rw [← hrem]
    symm
    refine Finset.card_bij (fun i _ ↦ insert (i, vt) S) ?_ ?_ ?_
    · intro i hi
      have hi_not : i ∉ P₀ := (Finset.mem_sdiff.mp hi).2
      have hv_not : ((i, vt) : Fin 4 × Fin m) ∉ S :=
        fun hmS ↦ hi_not (Finset.mem_image_of_mem Prod.fst hmS)
      have hcard_ins : (insert (i, vt) S).card = 3 := by
        rw [Finset.card_insert_of_notMem hv_not, hScard]
      have hpart_ins : IsPartiteSubset (insert (i, vt) S) := fun a ha b hb h1 ↦ by
        rcases Finset.mem_insert.mp ha with rfl | ha' <;>
          rcases Finset.mem_insert.mp hb with rfl | hb'
        · rfl
        · dsimp only at h1; rw [h1] at hi_not
          exact absurd (Finset.mem_image_of_mem Prod.fst hb') hi_not
        · dsimp only at h1; rw [← h1] at hi_not
          exact absurd (Finset.mem_image_of_mem Prod.fst ha') hi_not
        · exact hSpart a ha' b hb' h1
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard_ins⟩, hpart_ins, ?_⟩,
        Finset.subset_insert _ _⟩
      rw [Finset.sum_insert hv_not]
      exact hvt_mod
    · intro i₁ hi₁ i₂ _ hEq
      have hi₁_not : i₁ ∉ P₀ := (Finset.mem_sdiff.mp hi₁).2
      have hv₁_not : ((i₁, vt) : Fin 4 × Fin m) ∉ S :=
        fun hmS ↦ hi₁_not (Finset.mem_image_of_mem Prod.fst hmS)
      have hmS : ((i₁, vt) : Fin 4 × Fin m) ∈ insert (i₂, vt) S :=
        hEq ▸ Finset.mem_insert_self _ S
      exact congrArg Prod.fst ((Finset.mem_insert.mp hmS).resolve_right hv₁_not)
    · intro e he
      obtain ⟨heG, hsub⟩ := Finset.mem_filter.mp he
      have he_card := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp heG).1).2
      obtain ⟨he_part, he_mod⟩ := (Finset.mem_filter.mp heG).2
      have hc : (e \ S).card = 1 := by
        rw [Finset.card_sdiff_of_subset hsub, he_card, hScard]
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc
      have hp_sdiff : p ∈ e \ S := by rw [hp]; simp
      obtain ⟨hp_e, hp_not⟩ := Finset.mem_sdiff.mp hp_sdiff
      have hins_eq : insert p S = e := by
        rw [← Finset.union_sdiff_of_subset hsub, hp, Finset.union_comm, Finset.singleton_union]
      have hp1_not : p.1 ∉ P₀ := fun hmP ↦ by
        obtain ⟨q, hq, hq1⟩ := Finset.mem_image.mp hmP
        exact hp_not (he_part p hp_e q (hsub hq) hq1.symm ▸ hq)
      rw [← hins_eq, Finset.sum_insert hp_not] at he_mod
      have hp2 : p.2 = vt := hvt_uniq p.2 he_mod
      refine ⟨p.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hp1_not⟩, ?_⟩
      rw [← hp2, Prod.eta, hins_eq]
  have hcard_of_reg : ∀ (H : PartiteHypergraph 3 4 (Fin m)) (lam : ℕ),
      H.IsRegular lam → H.edges.card = 2 * lam * m ^ 2 := fun H lam hH ↦ by
    have h0 := (hH.mono_le (s' := 0) (by decide) (by decide) (by decide)).2
      ∅ Finset.card_empty (fun _ h ↦ absurd h (Finset.notMem_empty _))
    rw [TauCeti.UniformHypergraph.codegree_def,
      (by ext e; simp : H.edges.filter (∅ ⊆ ·) = H.edges)] at h0
    have hc42 : (4 - 0).choose (2 - 0) = 6 := by decide
    have hc32 : (3 - 0).choose (2 - 0) = 3 := by decide
    rw [hc42, hc32] at h0
    exact h0.trans (by
      have hmul : lam * 6 * m ^ 2 = 3 * (2 * lam * m ^ 2) := by ring
      rw [hmul]
      exact Nat.mul_div_cancel_left _ (by decide : 0 < 3))
  refine ⟨hReg, (hcard_of_reg _ 2 hReg).trans (by ring), fun hm2 ↦ ?_⟩
  have hRegC := (PartiteHypergraph.IsPartiteRegular.compl (by decide : 2 ≤ 3)
    (by decide : 3 < 4) hReg).1
  refine (hcard_of_reg _ _ hRegC).trans ?_
  have hsub : (4 - 3 + 1) * m - 2 = 2 * (m - 1) := by omega
  rw [hsub]
  ring

/-- Disproof of the literal `|E(G)| δ` formula in Corollary 4.8 (`article.tex:610–616`): at
`k = 4 > 3`, `n = 3`, `μ = 2` (`q = 1/3 ∈ (0, 1)`), on `G = modPartiteHypergraph 3 0` (`36` edges,
while `G' = G.compl` has `72` edges) and `φ(x) = !(x_0 || x_1 || x_2)` (`charDeg φ = 3`,
`symAlpha φ = -6 < 0`, `symBeta φ = 6 > 0`, `symDelta φ = 6 ≠ 0`),
`(construction1Instance φ G).eval a ≠ m(S) α + \binom{k}{2} λ β + k deg(u) γ + |E(G)| δ`. -/
theorem corollary_4_8_literal_counterexample :
    ∃ (k n μ : ℕ) (φ : (Fin 3 → Bool) → Bool) (G : PartiteHypergraph 3 k (Fin n))
      (a : Fin (k * n) → Bool),
      3 < k ∧ 0 < n ∧ 0 < μ ∧ μ < (k - 2) * n ∧
      charDeg φ = 3 ∧ 0 < symBeta φ ∧
      G.IsRegular μ ∧ IsKPartiteAssignment a ∧
      let G' := targetGraph φ G
      let lam := targetLambda φ k n μ
      let deg1 := lam * (k - 1) * n / 2
      let S := supportPartiteSet a
      (((construction1Instance φ G).eval a : ℤ)) ≠
        (inducedEdges G' S : ℤ) * symAlpha φ +
        (k.choose 2 : ℤ) * (lam : ℤ) * symBeta φ +
        (k : ℤ) * (deg1 : ℤ) * symGamma φ +
        (G.edges.card : ℤ) * symDelta φ := by
  let φ : (Fin 3 → Bool) → Bool := fun x ↦ !(x 0 || x 1 || x 2)
  let G : PartiteHypergraph 3 4 (Fin 3) := modPartiteHypergraph 3 0
  let a : Fin (4 * 3) → Bool := aBasePartite 4 3 (by decide)
  have hdeg3 : charDeg φ = 3 := by rw [charDeg_eq_sup]; decide
  have hα : symAlpha φ = -6 := by decide
  have hβ : symBeta φ = 6 := by decide
  have hδ : symDelta φ = 6 := by decide
  obtain ⟨hReg, hcardG, hcardC⟩ := isRegular_modPartiteHypergraph (m := 3) (r := 0)
    (by decide) (by decide)
  have ha_part : IsKPartiteAssignment a := isKPartiteAssignment_aBasePartite 4 3 (by decide)
  have hcardG' : (targetGraph φ G).edges.card = 72 := by
    have hneg : ¬(0 < symAlpha φ) := by rw [hα]; decide
    have htg : targetGraph φ G = G.compl := ite_eq_right hneg
    rw [htg, hcardC (by decide)]
    decide
  have hcardG36 : G.edges.card = 36 := hcardG
  refine ⟨4, 3, 2, φ, G, a, by decide, by decide, by decide, by decide, hdeg3,
    by rw [hβ]; decide, hReg, ha_part, ?_⟩
  have htrue := case1_eval_kPartite φ (by decide : 3 < 4) (by rw [hα]; decide) hReg ha_part
  dsimp only at htrue ⊢
  intro hEq
  rw [htrue, hcardG', hcardG36, hδ] at hEq
  have h72 : ((72 : ℕ) : ℤ) = 72 := rfl
  have h36 : ((36 : ℕ) : ℤ) = 36 := rfl
  rw [h72, h36] at hEq
  linarith

/-- Sharp thresholded repair of Lemma 4.9 (`article.tex:618–622`, `665`): when `symBeta φ > 0` and
`k.choose 3 * (symAlpha φ).natAbs < lam * (symBeta φ).natAbs` (`lam = targetLambda φ k n μ`), every
`k`-partite assignment `a` strictly dominates every non-`k`-partite weight-`k` assignment `a'`. -/
theorem case1_kPartite_gt_nonPartite (φ : (Fin 3 → Bool) → Bool) {k n μ : ℕ}
    (hk : 3 < k) (hα : symAlpha φ ≠ 0) (hβ : 0 < symBeta φ)
    {G : PartiteHypergraph 3 k (Fin n)} (hG : G.IsRegular μ)
    (hthresh : (k.choose 3 : ℤ) * |symAlpha φ| < (targetLambda φ k n μ : ℤ) * symBeta φ)
    {a a' : Fin (k * n) → Bool} (ha : IsKPartiteAssignment a) (ha'_wt : IsWeightK k a')
    (ha'_non : ¬ IsKPartiteAssignment a') :
    (construction1Instance φ G).eval a' < (construction1Instance φ G).eval a := by
  have hev_a := case1_eval_kPartite φ hk hα hG ha
  have hev_a' := case1_eval_any_weightK φ hk hα hG ha'_wt
  let G' := targetGraph φ G
  let lam := targetLambda φ k n μ
  let S := supportPartiteSet a
  let S' := supportPartiteSet a'
  have hS'_card : S'.card = k := (isWeightK_iff_card_supportPartiteSet a').mp ha'_wt
  have hS_card : S.card = k := (isWeightK_iff_card_supportPartiteSet a).mp ha.1
  have hsum_S' : (∑ i : Fin k, partCount S' i) = k := (sum_partCount S').trans hS'_card
  obtain ⟨hle_pair, heq_iff⟩ := sum_pair_mul_le_choose_two_iff hsum_S'
  have hne_pair : (∑ p ∈ (Finset.univ : Finset (Fin k)).powersetCard 2,
      ∏ i ∈ p, partCount S' i) ≠ k.choose 2 := fun hEq ↦
    ha'_non ((isKPartiteAssignment_iff_forall_partCount_eq_one ha'_wt).mpr (heq_iff.mp hEq))
  have hgap_nat : 1 ≤ k.choose 2 -
      (∑ p ∈ (Finset.univ : Finset (Fin k)).powersetCard 2, ∏ i ∈ p, partCount S' i) := by omega
  have hgap_int : (1 : ℤ) ≤ (k.choose 2 : ℤ) -
      (∑ p ∈ (Finset.univ : Finset (Fin k)).powersetCard 2, ∏ i ∈ p, (partCount S' i : ℤ)) := by
    have hcast : ((∑ p ∈ (Finset.univ : Finset (Fin k)).powersetCard 2,
        ∏ i ∈ p, partCount S' i : ℕ) : ℤ) =
        ∑ p ∈ (Finset.univ : Finset (Fin k)).powersetCard 2, ∏ i ∈ p, (partCount S' i : ℤ) := by
      push_cast; rfl
    rw [← hcast]
    omega
  have hmS_le : inducedEdges G' S ≤ k.choose 3 := inducedEdges_le_choose G' hS_card
  have hmS'_le : inducedEdges G' S' ≤ k.choose 3 := inducedEdges_le_choose G' hS'_card
  have hdiff_m : -((k.choose 3 : ℤ) * |symAlpha φ|) ≤
      ((inducedEdges G' S : ℤ) - (inducedEdges G' S' : ℤ)) * symAlpha φ := by
    have habs_m : |(inducedEdges G' S : ℤ) - (inducedEdges G' S' : ℤ)| ≤ (k.choose 3 : ℤ) := by
      rw [abs_le]; constructor <;> omega
    have hmul_abs : |((inducedEdges G' S : ℤ) - (inducedEdges G' S' : ℤ)) * symAlpha φ| ≤
        (k.choose 3 : ℤ) * |symAlpha φ| := by
      rw [abs_mul]
      exact mul_le_mul habs_m le_rfl (abs_nonneg _) (by positivity)
    linarith [(abs_le.mp hmul_abs).1]
  have hlam_β_nonneg : 0 ≤ (lam : ℤ) * symBeta φ := by dsimp only [lam]; positivity
  have hβ_gain : (lam : ℤ) * symBeta φ ≤
      ((k.choose 2 : ℤ) -
        (∑ p ∈ (Finset.univ : Finset (Fin k)).powersetCard 2, ∏ i ∈ p, (partCount S' i : ℤ))) *
      ((lam : ℤ) * symBeta φ) := by
    nlinarith
  suffices hlt_int : (((construction1Instance φ G).eval a' : ℤ)) <
      (((construction1Instance φ G).eval a : ℤ)) by exact_mod_cast hlt_int
  dsimp only [G', lam, S] at hev_a
  dsimp only [G', lam, S'] at hev_a'
  linarith

/-- Small-`n` counterexample to unthresholded Lemma 4.9 (`article.tex:618–622`): at `k = 4 > 3`,
`n = 2`, `μ = 2` (`q = 1/2 ∈ (0, 1)`), with `φ(x) = (x_0 && x_1) || (x_1 && x_2)`
(`charDeg φ = 3`, `symAlpha φ = -6`, `symBeta φ = 4 > 0`), there exist a `4`-partite assignment `a`
and a non-`4`-partite weight-`4` assignment `a'` with `Φ(a) < Φ(a')`. -/
theorem lemma_4_9_unthresholded_counterexample :
    ∃ (k n μ : ℕ) (φ : (Fin 3 → Bool) → Bool) (G : PartiteHypergraph 3 k (Fin n))
      (a a' : Fin (k * n) → Bool),
      3 < k ∧ 0 < n ∧ 0 < μ ∧ μ < (k - 2) * n ∧
      charDeg φ = 3 ∧ 0 < symBeta φ ∧
      G.IsRegular μ ∧ IsKPartiteAssignment a ∧ IsWeightK k a' ∧ ¬ IsKPartiteAssignment a' ∧
      (construction1Instance φ G).eval a < (construction1Instance φ G).eval a' := by
  let φ : (Fin 3 → Bool) → Bool := fun x ↦ (x 0 && x 1) || (x 1 && x 2)
  let G : PartiteHypergraph 3 4 (Fin 2) := modPartiteHypergraph 2 1
  let a : Fin (4 * 2) → Bool := aBasePartite 4 2 (by decide)
  let S' : Finset (Fin 4 × Fin 2) := {(0, 0), (0, 1), (1, 0), (2, 1)}
  let a' : Fin (4 * 2) → Bool := fun u ↦ decide ((partiteVertexEquiv 4 2).symm u ∈ S')
  have hS'_supp : supportPartiteSet a' = S' := by ext p; simp [a']
  have hS'_card : S'.card = 4 := by decide
  have hdeg3 : charDeg φ = 3 := by rw [charDeg_eq_sup]; decide
  have hα : symAlpha φ = -6 := by decide
  have hβ_val : symBeta φ = 4 := by decide
  have hReg : G.IsRegular 2 :=
    (isRegular_modPartiteHypergraph (m := 2) (r := 1) (by decide) (by decide)).1
  have ha : IsKPartiteAssignment a := isKPartiteAssignment_aBasePartite 4 2 (by decide)
  have ha'_wt : IsWeightK 4 a' :=
    (isWeightK_iff_card_supportPartiteSet a').mpr (hS'_supp ▸ hS'_card)
  have ha'_non : ¬ IsKPartiteAssignment a' := fun hkp ↦ by
    have hp := hS'_supp ▸ hkp.2
    have hEq := hp (0, 0) (by decide) (0, 1) (by decide) rfl
    exact absurd (congrArg Prod.snd hEq) (by decide)
  have hev_lt : (construction1Instance φ G).eval a < (construction1Instance φ G).eval a' := by
    have hev_a := case1_eval_kPartite φ (by decide : 3 < 4) (by rw [hα]; decide) hReg ha
    have hev_a' := case1_eval_any_weightK φ (by decide : 3 < 4) (by rw [hα]; decide) hReg ha'_wt
    have hneg : ¬(0 < symAlpha φ) := by rw [hα]; decide
    have htg : targetGraph φ G = G.compl := ite_eq_right hneg
    have hlam : targetLambda φ 4 2 2 = 2 := by simp [targetLambda, hneg]
    -- `inducedEdges G.compl (supportPartiteSet a) = 4`
    have hm_a : inducedEdges G.compl (supportPartiteSet a) = 4 := by
      have hSa := supportPartiteSet_aBasePartite 4 2 (by decide)
      have hSa_card : (supportPartiteSet a).card = 4 :=
        (isWeightK_iff_card_supportPartiteSet a).mp ha.1
      have hsub1 : G.compl.edges.filter (· ⊆ supportPartiteSet a) =
          (supportPartiteSet a).powersetCard 3 := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_powersetCard,
          PartiteHypergraph.mem_compl_edges_iff]
        refine ⟨fun ⟨⟨he3, _, _⟩, heS⟩ ↦ ⟨heS, he3⟩, fun ⟨heS, he3⟩ ↦ ⟨⟨he3, ha.2.subset heS, ?_⟩,
          heS⟩⟩
        intro heG
        have hmod := (Finset.mem_filter.mp heG).2.2
        have h0 : ∀ p ∈ e, p.2.val = 0 := fun p hp ↦ by
          have hpS := hSa ▸ heS hp
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hpS; rfl
        rw [Finset.sum_eq_zero h0] at hmod
        exact absurd hmod (by decide)
      change (G.compl.edges.filter (· ⊆ supportPartiteSet a)).card = 4
      rw [hsub1, Finset.card_powersetCard, hSa_card]; decide
    -- `inducedEdges G.compl S' ≤ 2` since `{(0, 0), (0, 1), (1, 0)}` and `{(0, 0), (0, 1), (2, 1)}`
    -- are non-partite (not in `G.compl.edges`)!
    have hm_a' : inducedEdges G.compl S' ≤ 2 := by
      have hsub2 : G.compl.edges.filter (· ⊆ S') ⊆
          (S'.powersetCard 3).filter IsPartiteSubset := fun e he ↦
        Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp he).2,
          G.compl.edge_card e (Finset.mem_filter.mp he).1⟩,
          G.compl.partite e (Finset.mem_filter.mp he).1⟩
      have hcard2 : ((S'.powersetCard 3).filter IsPartiteSubset).card = 2 := by decide
      exact (Finset.card_le_card hsub2).trans (by rw [hcard2])
    have hpair_S' : (∑ p ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
        ∏ i ∈ p, (partCount S' i : ℤ)) = 5 := by decide
    suffices hlt_int : (((construction1Instance φ G).eval a : ℤ)) <
        (((construction1Instance φ G).eval a' : ℤ)) by exact_mod_cast hlt_int
    dsimp only at hev_a hev_a'
    rw [htg, hlam, hα, hβ_val, hm_a] at hev_a
    rw [htg, hlam, hα, hβ_val, hS'_supp, hpair_S'] at hev_a'
    have hm_a'_int : (inducedEdges G.compl S' : ℤ) ≤ 2 := by exact_mod_cast hm_a'
    have hc42 : (Nat.choose 4 2 : ℤ) = 6 := by decide
    have h4c : ((4 : ℕ) : ℤ) = 4 := rfl
    have h2c : ((2 : ℕ) : ℤ) = 2 := rfl
    rw [hc42, h4c, h2c] at hev_a
    rw [h4c, h2c] at hev_a'
    linarith
  exact ⟨4, 2, 2, φ, G, a, a', by decide, by decide, by decide, by decide, hdeg3,
    by rw [hβ_val]; decide, hReg, ha, ha'_wt, ha'_non, hev_lt⟩

/-- Case 1 threshold `τ` (`article.tex:684, 686`). -/
@[expose] def case1Threshold (φ : (Fin 3 → Bool) → Bool) {k n : ℕ} (μ : ℕ)
    (G : PartiteHypergraph 3 k (Fin n)) : ℤ :=
  let G' := targetGraph φ G
  let lam := targetLambda φ k n μ
  let deg1 := lam * (k - 1) * n / 2
  let c := (k.choose 2 : ℤ) * (lam : ℤ) * symBeta φ +
    (k : ℤ) * (deg1 : ℤ) * symGamma φ + (G'.edges.card : ℤ) * symDelta φ
  if 0 < symAlpha φ then (k.choose 3 : ℤ) * symAlpha φ + c else c

/-- Closed-form formula for `case1Threshold φ μ G`. -/
theorem case1Threshold_eq (φ : (Fin 3 → Bool) → Bool) {k n : ℕ} (μ : ℕ)
    (G : PartiteHypergraph 3 k (Fin n)) :
    let G' := targetGraph φ G
    let lam := targetLambda φ k n μ
    let deg1 := lam * (k - 1) * n / 2
    let c := (k.choose 2 : ℤ) * (lam : ℤ) * symBeta φ +
      (k : ℤ) * (deg1 : ℤ) * symGamma φ + (G'.edges.card : ℤ) * symDelta φ
    case1Threshold φ μ G =
      if 0 < symAlpha φ then (k.choose 3 : ℤ) * symAlpha φ + c else c := rfl

/-- Lemma 4.11 (`article.tex:670–690`): in Case 1 (`symBeta φ > 0`, `symAlpha φ ≠ 0`, `3 < k`,
`1 ≤ n`, under the threshold `(k.choose 3) * |α| < λ * β`), there exists a weight-`k` assignment
`a` with `case1Threshold φ μ G ≤ (construction1Instance φ G).eval a` if and only if `G` contains a
`k`-clique (`G.HasPartiteClique`, equivalently `UniformHypergraph.HasClique G.toUniformHypergraph
k`). -/
theorem case1_main_lemma (φ : (Fin 3 → Bool) → Bool) {k n μ : ℕ}
    (hk : 3 < k) (hn : 1 ≤ n) (hα : symAlpha φ ≠ 0) (hβ : 0 < symBeta φ)
    {G : PartiteHypergraph 3 k (Fin n)} (hG : G.IsRegular μ)
    (hthresh : (k.choose 3 : ℤ) * |symAlpha φ| < (targetLambda φ k n μ : ℤ) * symBeta φ) :
    (∃ a : Fin (k * n) → Bool, IsWeightK k a ∧
      case1Threshold φ μ G ≤ ((construction1Instance φ G).eval a : ℤ)) ↔
    UniformHypergraph.HasClique G.toUniformHypergraph k := by
  rw [G.hasClique_iff_hasPartiteClique (by decide) (by omega)]
  -- Build a baseline `k`-partite assignment (`(i, 0)` for each `i : Fin k`) since `1 ≤ n`
  let v0 : Fin n := ⟨0, hn⟩
  let aBase : Fin (k * n) → Bool := fun u ↦ decide (((partiteVertexEquiv k n).symm u).2 = v0)
  have haBase_part : IsKPartiteAssignment aBase := by
    have hS : supportPartiteSet aBase = Finset.univ.image (fun i : Fin k ↦ (i, v0)) := by
      ext p
      simp only [mem_supportPartiteSet, aBase, Equiv.symm_apply_apply, decide_eq_true_eq,
        Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ ⟨p.1, Prod.ext rfl h.symm⟩, fun ⟨i, h⟩ ↦ (congrArg Prod.snd h).symm⟩
    refine ⟨(isWeightK_iff_card_supportPartiteSet aBase).mpr ?_, ?_⟩
    · rw [hS, Finset.card_image_of_injective _ fun _ _ h ↦ congrArg Prod.fst h,
        Finset.card_univ, Fintype.card_fin]
    · rw [hS]
      intro p₁ hp₁ p₂ hp₂ h1
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₂
      exact congrArg (·, v0) h1
  -- Equivalence between `k`-partite `S ⊆ Fin k × Fin n` and `IsKPartiteAssignment a`
  have hS_to_a : ∀ S : Finset (Fin k × Fin n), S.card = k → IsPartiteSubset S →
      ∃ a : Fin (k * n) → Bool, IsKPartiteAssignment a ∧ supportPartiteSet a = S :=
    fun S hScard hSpart ↦ by
      let a : Fin (k * n) → Bool := fun u ↦ decide ((partiteVertexEquiv k n).symm u ∈ S)
      have hsupp : supportPartiteSet a = S := by
        ext p; simp [a]
      exact ⟨a, ⟨(isWeightK_iff_card_supportPartiteSet a).mpr (hsupp ▸ hScard),
        hsupp ▸ hSpart⟩, hsupp⟩
  constructor
  · rintro ⟨a, ha_wt, hge⟩
    have ha_kp : IsKPartiteAssignment a := by
      by_contra hnon
      have hlt : (((construction1Instance φ G).eval a : ℤ)) <
          (((construction1Instance φ G).eval aBase : ℤ)) := by
        exact_mod_cast case1_kPartite_gt_nonPartite φ hk hα hβ hG hthresh haBase_part ha_wt hnon
      have hev_base := case1_eval_kPartite φ hk hα hG haBase_part
      have hm_le : inducedEdges (targetGraph φ G) (supportPartiteSet aBase) ≤ k.choose 3 :=
        inducedEdges_le_choose _ ((isWeightK_iff_card_supportPartiteSet aBase).mp haBase_part.1)
      have hbase_le_τ : (((construction1Instance φ G).eval aBase : ℤ)) ≤
          case1Threshold φ μ G := by
        dsimp only [case1Threshold] at hev_base ⊢
        split_ifs with hpos
        · have : (inducedEdges (targetGraph φ G) (supportPartiteSet aBase) : ℤ) * symAlpha φ ≤
              (k.choose 3 : ℤ) * symAlpha φ := by
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm_le) hpos.le
          linarith
        · have hneg : symAlpha φ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hα
          have : (inducedEdges (targetGraph φ G) (supportPartiteSet aBase) : ℤ) * symAlpha φ ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg.le
          linarith
      linarith
    have hev_a := case1_eval_kPartite φ hk hα hG ha_kp
    let S := supportPartiteSet a
    have hScard : S.card = k := (isWeightK_iff_card_supportPartiteSet a).mp ha_kp.1
    dsimp only [case1Threshold] at hge hev_a
    by_cases hpos : 0 < symAlpha φ
    · rw [ite_eq_left hpos] at hge
      have htg : targetGraph φ G = G := ite_eq_left hpos
      rw [htg] at hev_a hge
      have hm_ge : (k.choose 3 : ℤ) * symAlpha φ ≤ (inducedEdges G S : ℤ) * symAlpha φ := by
        linarith
      have hm_ge_nat : k.choose 3 ≤ inducedEdges G S := by
        have := le_of_mul_le_mul_right hm_ge hpos
        exact_mod_cast this
      have hm_eq : inducedEdges G S = k.choose 3 :=
        le_antisymm (inducedEdges_le_choose G hScard) hm_ge_nat
      refine ⟨S, ha_kp.2, hScard, fun e heS he3 ↦ ?_⟩
      have hsub : G.edges.filter (· ⊆ S) ⊆ S.powersetCard 3 := fun e' he' ↦
        Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp he').2,
          G.edge_card e' (Finset.mem_filter.mp he').1⟩
      have hEq_set : G.edges.filter (· ⊆ S) = S.powersetCard 3 :=
        Finset.eq_of_subset_of_card_le hsub (by
          rw [Finset.card_powersetCard, hScard]
          exact hm_eq.ge)
      have hm_in : e ∈ G.edges.filter (· ⊆ S) :=
        hEq_set.symm ▸ Finset.mem_powersetCard.mpr ⟨heS, he3⟩
      exact (Finset.mem_filter.mp hm_in).1
    · rw [ite_eq_right hpos] at hge
      have hneg : symAlpha φ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hα
      have htg : targetGraph φ G = G.compl := ite_eq_right hpos
      rw [htg] at hev_a hge
      have hm0 : inducedEdges G.compl S = 0 := by
        by_contra hne0
        have hgt0 : (0 : ℤ) < (inducedEdges G.compl S : ℤ) :=
          by exact_mod_cast Nat.pos_of_ne_zero hne0
        have : (inducedEdges G.compl S : ℤ) * symAlpha φ < 0 := mul_neg_of_pos_of_neg hgt0 hneg
        linarith
      have hind : G.compl.IsPartiteIndependentSet S := by
        refine ⟨hScard, ha_kp.2, fun e heS _ heCompl ↦ ?_⟩
        have hm : e ∈ G.compl.edges.filter (· ⊆ S) := Finset.mem_filter.mpr ⟨heCompl, heS⟩
        have hpos_card : 0 < inducedEdges G.compl S := Finset.card_pos.mpr ⟨e, hm⟩
        omega
      exact ⟨S, G.isPartiteClique_iff_compl_isPartiteIndependentSet.mpr hind⟩
  · rintro ⟨S, hSpart, hScard, hSclq⟩
    obtain ⟨a, ha_kp, hSa⟩ := hS_to_a S hScard hSpart
    refine ⟨a, ha_kp.1, ?_⟩
    have hev_a := case1_eval_kPartite φ hk hα hG ha_kp
    dsimp only [case1Threshold] at hev_a ⊢
    rw [hSa] at hev_a
    split_ifs with hpos
    · have htg : targetGraph φ G = G := ite_eq_left hpos
      rw [htg] at hev_a ⊢
      have hm_eq : inducedEdges G S = k.choose 3 := by
        have heq_f : G.edges.filter (· ⊆ S) = S.powersetCard 3 := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_powersetCard]
          exact ⟨fun ⟨he, hsub⟩ ↦ ⟨hsub, G.edge_card e he⟩,
            fun ⟨hsub, he3⟩ ↦ ⟨hSclq e hsub he3, hsub⟩⟩
        change (G.edges.filter (· ⊆ S)).card = k.choose 3
        rw [heq_f, Finset.card_powersetCard, hScard]
      rw [hm_eq] at hev_a
      linarith
    · have htg : targetGraph φ G = G.compl := ite_eq_right hpos
      rw [htg] at hev_a ⊢
      have hind : G.compl.IsPartiteIndependentSet S :=
        G.isPartiteClique_iff_compl_isPartiteIndependentSet.mp ⟨hSpart, hScard, hSclq⟩
      have hm_eq : inducedEdges G.compl S = 0 := by
        change (G.compl.edges.filter (· ⊆ S)).card = 0
        rw [Finset.card_eq_zero]
        refine Finset.eq_empty_of_forall_notMem fun e he ↦ ?_
        obtain ⟨heC, heS⟩ := Finset.mem_filter.mp he
        exact hind.2.2 e heS (G.compl.edge_card e heC) heC
      rw [hm_eq, Nat.cast_zero, zero_mul, zero_add] at hev_a
      linarith


end Papers.arxiv_2505_17314

end
