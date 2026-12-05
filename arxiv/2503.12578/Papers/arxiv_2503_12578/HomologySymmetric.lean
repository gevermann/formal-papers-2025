module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismar Volic, Leah Valentiner, "The topology
   of simple games", arXiv:2503.12578 (v1), https://arxiv.org/abs/2503.12578. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12578.Correspondence
public import Papers.arxiv_2503_12578.SkeletonHomology
public import Mathlib.Algebra.Field.Rat

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Homological Characterization of Symmetric Simple Games

This module formalizes Theorem `\label{T:HomologySymmetric}`, its application to `V(5; 4, 3, 2)`
(`main.tex:493`), and the corresponding source discrepancy counterexamples from Ismar Volic and Leah
Valentiner, *The topology of simple games* (`main.tex`,
`arXiv:2503.12578v1`), under standard Lean axioms.

## Main declarations

- `SimpleGame.symmetricGame_not_isPasser`,
  `SimpleGame.symmetricGame_losingAbstractComplex_eq_skeleton`:
  passer-freeness of `symmetricGame ι q` for `2 ≤ q` and identification of its losing complex with
  `(⊤ : AbstractSimplicialComplex ι).skeleton (q - 2)`.
- `SimpleGame.orderFreeReducedBetti_activeComplex_eq_of_not_isPasser`,
  `SimpleGame.orderFreeBetti_activeComplex_eq_of_not_isPasser`,
  `SimpleGameIso.orderFreeReducedBetti_activeComplex_eq`,
  `SimpleGameIso.orderFreeBetti_activeComplex_eq`: transfer of Betti numbers between the active
  complex and `losingAbstractComplex`, and invariance under `SimpleGameIso`.
- `eq_symmetricGame_of_orderFreeReducedBetti_activeComplex`,
  `orderFreeReducedBetti_activeComplex_eq_iff_eq_symmetricGame`,
  `homologySymmetric_reduced_iff`, `homologySymmetric_unreduced_iff`,
  `homologySymmetric_losingAbstractComplex_iff`: repaired Theorem `\label{T:HomologySymmetric}` over
  any division ring `𝔽` (including `ℚ`) for `2 ≤ q ≤ Fintype.card ι`, in single-degree reduced,
  full-spectrum reduced, and full-spectrum unreduced forms.
- `weightedFiveFourThreeTwo_betti`: homological verification of `V(5; 4, 3, 2) ≃ V(2; 1, 1, 1)`.
- `symmetricGame_four_three_counterexample`, `symmetricGame_four_two_counterexample`,
  `symmetricGame_quota_one_counterexample`, `dictator_counterexample_quota_gt_card`,
  `cone_nonpasser_counterexample_quota_gt_card`: compiling counterexamples documenting the
  binomial-formula, degree-0, and side-condition discrepancies in `main.tex:1148-1158`.

## Formalization Notes

- Theorem `\label{T:HomologySymmetric}` (`main.tex:1148-1158`) states `β_{q-2}(K_L) = \binom{n}{q}`
  and `β_i(K_L) = 0` for `i ≠ q - 2`. In reality, over any division ring `𝔽` (and in particular
  `ℚ`), the `(q - 2)`-th reduced Betti number for `2 ≤ q ≤ n` is `\binom{n - 1}{q - 1}` rather than
  `\binom{n}{q}`, and in unreduced homology `β_0(K_L) = 1` for `3 ≤ q ≤ n` (and `β_0 = n` for
  `q = 2`). Moreover, the converse direction requires `2 ≤ q ≤ n` (failing for `q = 1`, where
  `K_L = ⊥`, and for `q > n`, where any cone game with or without passers has vanishing reduced
  Betti numbers).
-/

@[expose] public section

namespace Papers.arxiv_2503_12578

section SymmetricGameComplexes

universe u v w

variable {ι : Type u}

/-- For `2 ≤ q`, `symmetricGame ι q` has no passer players. -/
theorem SimpleGame.symmetricGame_not_isPasser (q : ℕ) (hq : 2 ≤ q) (p : ι) :
    ¬ (symmetricGame ι q).IsPasser p := by
  rw [SimpleGame.isPasser_iff_wins_singleton, symmetricGame_wins_iff, Finset.card_singleton]
  omega

/-- For `2 ≤ q`, the losing complex of `symmetricGame ι q` equals the `(q - 2)`-skeleton of the
full simplex on `ι`. -/
theorem SimpleGame.symmetricGame_losingAbstractComplex_eq_skeleton (q : ℕ) (hq : 2 ≤ q)
    (hnp : ∀ p : ι, ¬ (symmetricGame ι q).IsPasser p) :
    (symmetricGame ι q).losingAbstractComplex hnp =
      (⊤ : AbstractSimplicialComplex ι).skeleton (q - 2) := by
  apply AbstractSimplicialComplex.toPreAbstractSimplicialComplex_injective
  refine SetLike.ext fun σ ↦ ?_
  rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    SimpleGame.mem_losingAbstractComplex_iff, symmetricGame_isLosing_iff,
    AbstractSimplicialComplex.mem_skeleton, TauCeti.AbstractSimplicialComplex.mem_top_iff]
  constructor
  · rintro ⟨hne, hcard⟩
    exact ⟨hne, by omega⟩
  · rintro ⟨hne, hcard⟩
    exact ⟨hne, by omega⟩

/-- When `G` has no passers, the reduced Betti numbers of `G.losingComplex.activeComplex` agree
with those of `G.losingAbstractComplex hnp`. -/
theorem SimpleGame.orderFreeReducedBetti_activeComplex_eq_of_not_isPasser {G : SimpleGame ι}
    (hnp : ∀ p : ι, ¬ G.IsPasser p) (𝔽 : Type v) [DivisionRing 𝔽] (k : ℕ) :
    G.losingComplex.activeComplex.orderFreeReducedBetti 𝔽 k =
      (G.losingAbstractComplex hnp).orderFreeReducedBetti 𝔽 k :=
  AbstractSimplicialComplex.orderFreeReducedBetti_eq_of_equiv
    (G.losingActiveSimplicialEquiv hnp).toEquiv (fun σ ↦
      (G.losingActiveSimplicialEquiv hnp).map_mem_iff σ) 𝔽 k

/-- When `G` has no passers, the unreduced Betti numbers of `G.losingComplex.activeComplex` agree
with those of `G.losingAbstractComplex hnp`. -/
theorem SimpleGame.orderFreeBetti_activeComplex_eq_of_not_isPasser {G : SimpleGame ι}
    (hnp : ∀ p : ι, ¬ G.IsPasser p) (𝔽 : Type v) [DivisionRing 𝔽] (k : ℕ) :
    orderFreeBetti G.losingComplex.activeComplex 𝔽 k =
      orderFreeBetti (G.losingAbstractComplex hnp) 𝔽 k :=
  orderFreeBetti_eq_of_equiv (G.losingActiveSimplicialEquiv hnp).toEquiv (fun σ ↦
    (G.losingActiveSimplicialEquiv hnp).map_mem_iff σ) 𝔽 k

/-- Isomorphic simple games have equal reduced Betti numbers on their active losing complexes. -/
theorem SimpleGameIso.orderFreeReducedBetti_activeComplex_eq {α : Type u} {β : Type w}
    {G₁ : SimpleGame α} {G₂ : SimpleGame β} (e : SimpleGameIso G₁ G₂)
    (𝔽 : Type v) [DivisionRing 𝔽] (k : ℕ) :
    G₁.losingComplex.activeComplex.orderFreeReducedBetti 𝔽 k =
      G₂.losingComplex.activeComplex.orderFreeReducedBetti 𝔽 k :=
  AbstractSimplicialComplex.orderFreeReducedBetti_eq_of_equiv
    e.activeComplexSimplicialEquiv.toEquiv
    (fun σ ↦ e.activeComplexSimplicialEquiv.map_mem_iff σ) 𝔽 k

/-- Isomorphic simple games have equal unreduced Betti numbers on their active losing complexes. -/
theorem SimpleGameIso.orderFreeBetti_activeComplex_eq {α : Type u} {β : Type w}
    {G₁ : SimpleGame α} {G₂ : SimpleGame β} (e : SimpleGameIso G₁ G₂)
    (𝔽 : Type v) [DivisionRing 𝔽] (k : ℕ) :
    orderFreeBetti G₁.losingComplex.activeComplex 𝔽 k =
      orderFreeBetti G₂.losingComplex.activeComplex 𝔽 k :=
  orderFreeBetti_eq_of_equiv e.activeComplexSimplicialEquiv.toEquiv
    (fun σ ↦ e.activeComplexSimplicialEquiv.map_mem_iff σ) 𝔽 k

end SymmetricGameComplexes

section HomologySymmetricTheorem

universe u v

variable {ι : Type u}

/-- Forward reduced homology formula for `symmetricGame ι q` (`2 ≤ q`):
`\tilde{β}_k(K_L; 𝔽) = \binom{n - 1}{q - 1}` for `k = q - 2` and `0` otherwise. -/
theorem symmetricGame_orderFreeReducedBetti [Fintype ι] [Nonempty ι] {q : ℕ} (hq : 2 ≤ q)
    (hnp : ∀ p : ι, ¬ (symmetricGame ι q).IsPasser p)
    (𝔽 : Type v) [DivisionRing 𝔽] (k : ℕ) :
    ((symmetricGame ι q).losingAbstractComplex hnp).orderFreeReducedBetti 𝔽 k =
      if k = q - 2 then (Fintype.card ι - 1).choose (q - 1) else 0 := by
  rw [SimpleGame.symmetricGame_losingAbstractComplex_eq_skeleton q hq hnp,
    orderFreeReducedBetti_top_skeleton, show q - 2 + 1 = q - 1 by omega]

/-- Forward unreduced homology formula for `symmetricGame ι q` (`2 ≤ q`):
`β_k(K_L; 𝔽) = δ_{k, 0} + \binom{n - 1}{q - 1} δ_{k, q - 2}`. -/
theorem symmetricGame_bettiNumber [LinearOrder ι] [Fintype ι] [Nonempty ι] {q : ℕ} (hq : 2 ≤ q)
    (hnp : ∀ p : ι, ¬ (symmetricGame ι q).IsPasser p)
    (𝔽 : Type v) [DivisionRing 𝔽] (k : ℕ) :
    ((symmetricGame ι q).losingAbstractComplex hnp).bettiNumber 𝔽 k =
      (if k = 0 then 1 else 0) +
        (if k = q - 2 then (Fintype.card ι - 1).choose (q - 1) else 0) := by
  rw [← orderFreeBetti_eq_bettiNumber]
  cases k with
  | zero =>
    have h0 := orderFreeBetti_zero_add_one
      ((symmetricGame ι q).losingAbstractComplex hnp) 𝔽
    rw [symmetricGame_orderFreeReducedBetti hq hnp 𝔽 0] at h0
    simp only [↓reduceIte]
    omega
  | succ m =>
    rw [orderFreeBetti_succ, symmetricGame_orderFreeReducedBetti hq hnp 𝔽 (m + 1)]
    simp

/-- Forward reduced homology formula on `losingComplex.activeComplex` for `symmetricGame ι q`. -/
theorem symmetricGame_orderFreeReducedBetti_activeComplex [Fintype ι] [Nonempty ι]
    {q : ℕ} (hq : 2 ≤ q) (𝔽 : Type v) [DivisionRing 𝔽] (k : ℕ) :
    (symmetricGame ι q).losingComplex.activeComplex.orderFreeReducedBetti 𝔽 k =
      if k = q - 2 then (Fintype.card ι - 1).choose (q - 1) else 0 := by
  have hnp := SimpleGame.symmetricGame_not_isPasser (ι := ι) q hq
  rw [SimpleGame.orderFreeReducedBetti_activeComplex_eq_of_not_isPasser hnp,
    symmetricGame_orderFreeReducedBetti hq hnp]

/-- Forward unreduced homology formula on `losingComplex.activeComplex` for `symmetricGame ι q`. -/
theorem symmetricGame_orderFreeBetti_activeComplex [Fintype ι] [Nonempty ι]
    {q : ℕ} (hq : 2 ≤ q) (𝔽 : Type v) [DivisionRing 𝔽] (k : ℕ) :
    orderFreeBetti (symmetricGame ι q).losingComplex.activeComplex 𝔽 k =
      (if k = 0 then 1 else 0) +
        (if k = q - 2 then (Fintype.card ι - 1).choose (q - 1) else 0) := by
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  have hnp := SimpleGame.symmetricGame_not_isPasser (ι := ι) q hq
  rw [SimpleGame.orderFreeBetti_activeComplex_eq_of_not_isPasser hnp, orderFreeBetti_eq_bettiNumber,
    symmetricGame_bettiNumber hq hnp]

/-- Single-degree homological rigidity (reverse direction): for `2 ≤ q ≤ |ι|`, attaining
`\tilde{β}_{q - 2}(K_L; 𝔽) = \binom{|ι| - 1}{q - 1}` forces `G = symmetricGame ι q`
(passer-freeness and vanishing of all other reduced Betti numbers follow automatically). -/
theorem eq_symmetricGame_of_orderFreeReducedBetti_activeComplex [Fintype ι]
    {G : SimpleGame ι} (𝔽 : Type v) [DivisionRing 𝔽] {q : ℕ}
    (hq2 : 2 ≤ q) (hqn : q ≤ Fintype.card ι)
    (hbet : G.losingComplex.activeComplex.orderFreeReducedBetti 𝔽 (q - 2) =
      (Fintype.card ι - 1).choose (q - 1)) :
    G = symmetricGame ι q := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let κ := {v : ι // ({v} : Finset ι) ∈ G.losingComplex}
  let A := G.losingComplex.activeComplex
  have hpos : 0 < (Fintype.card ι - 1).choose (q - 1) :=
    Nat.choose_pos (by omega)
  have hA_pos : 0 < A.orderFreeReducedBetti 𝔽 (q - 2) := by
    rw [hbet]
    exact hpos
  have hneκ : Nonempty κ := by
    by_contra hem
    rw [not_nonempty_iff] at hem
    let : LinearOrder κ := IsWellOrder.linearOrder WellOrderingRel
    have hc_emp : IsEmpty (A.RealizationCell (q - 2)) := ⟨fun c ↦ by
      have hcard := c.2
      have hne_c : c.1.1.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, _⟩ := hne_c
      exact IsEmpty.false v⟩
    have hsub : Subsingleton (A.AugmentedChain 𝔽 (q - 1)) := by
      have heq : q - 1 = (q - 2) + 1 := by omega
      rw [heq]
      exact inferInstance
    have hsubH : Subsingleton (A.ReducedSimplicialHomology 𝔽 (q - 2)) := by
      refine (A.reducedSimplicialHomologyEquivQuotient 𝔽 (q - 2)).toEquiv.subsingleton
    have h0 : A.orderFreeReducedBetti 𝔽 (q - 2) = 0 := by
      rw [AbstractSimplicialComplex.orderFreeReducedBetti_eq_reducedBettiNumber,
        AbstractSimplicialComplex.reducedBettiNumber_def]
      exact Module.finrank_zero_of_subsingleton
    omega
  have hcard_le : Fintype.card κ ≤ Fintype.card ι :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hcard_eq : Fintype.card κ = Fintype.card ι := by
    refine le_antisymm hcard_le ?_
    by_contra hlt
    have hlt' : Fintype.card {v : ι // ({v} : Finset ι) ∈ G.losingComplex} < Fintype.card ι :=
      Nat.lt_of_not_ge hlt
    have hκ_pos : 0 < Fintype.card {v : ι // ({v} : Finset ι) ∈ G.losingComplex} :=
      Fintype.card_pos
    let : LinearOrder κ := IsWellOrder.linearOrder WellOrderingRel
    have hle_choose := reducedBettiNumber_le_choose A 𝔽 (q - 2)
    rw [← AbstractSimplicialComplex.orderFreeReducedBetti_eq_reducedBettiNumber,
      show (q - 2) + 1 = q - 1 by omega] at hle_choose
    dsimp only [A] at hle_choose
    have hstrict := choose_lt_choose_of_lt
      (a := Fintype.card {v : ι // ({v} : Finset ι) ∈ G.losingComplex} - 1)
      (b := Fintype.card ι - 1) (r := q - 1) (by omega) (by omega) (by omega)
    omega
  have hbij : Function.Bijective (Subtype.val : κ → ι) :=
    (Fintype.bijective_iff_injective_and_card Subtype.val).mpr ⟨Subtype.val_injective, hcard_eq⟩
  have hnp : ∀ p : ι, ¬ G.IsPasser p := fun p ↦ by
    obtain ⟨v, hv⟩ := hbij.2 p
    rw [SimpleGame.isPasser_iff_notMem_singleton_losingComplex, not_not, ← hv]
    exact v.2
  have hbet_abs : (G.losingAbstractComplex hnp).orderFreeReducedBetti 𝔽 (q - 2) =
      (Fintype.card ι - 1).choose (q - 1) := by
    rw [← SimpleGame.orderFreeReducedBetti_activeComplex_eq_of_not_isPasser hnp]
    exact hbet
  have hskel : G.losingAbstractComplex hnp =
      (⊤ : AbstractSimplicialComplex ι).skeleton (q - 2) :=
    (orderFreeReducedBetti_eq_choose_iff_eq_skeleton 𝔽 (by omega : (q - 2) + 2 ≤ Fintype.card ι)).mp
      (by simpa [show (q - 2) + 1 = q - 1 by omega] using hbet_abs)
  ext S
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · have hv0 : ({Classical.arbitrary ι} : Finset ι) ∈ G.losingAbstractComplex hnp :=
      (G.losingAbstractComplex hnp).singleton_mem (Classical.arbitrary ι)
    have hL0 : G.IsLosing ∅ := G.isLosing_mono hv0.2 (Finset.empty_subset _)
    have hLs0 : (symmetricGame ι q).IsLosing ∅ := by
      rw [symmetricGame_isLosing_iff, Finset.card_empty]
      omega
    exact not_iff_not.mp (iff_of_true hL0 hLs0)
  · have hmem : S ∈ G.losingAbstractComplex hnp ↔
        S ∈ (⊤ : AbstractSimplicialComplex ι).skeleton (q - 2) := by
      rw [hskel]
    rw [SimpleGame.mem_losingAbstractComplex_iff, AbstractSimplicialComplex.mem_skeleton,
      TauCeti.AbstractSimplicialComplex.mem_top_iff] at hmem
    rw [← not_iff_not, ← SimpleGame.isLosing_iff, ← SimpleGame.isLosing_iff,
      symmetricGame_isLosing_iff]
    constructor
    · intro hGL
      have hcard := ((hmem.mp ⟨hSne, hGL⟩).2)
      omega
    · intro hcard
      exact (hmem.mpr ⟨hSne, by omega⟩).2

/-- Single-degree reduced Betti characterization of symmetric simple games (`2 ≤ q ≤ n`). -/
theorem orderFreeReducedBetti_activeComplex_eq_iff_eq_symmetricGame [Fintype ι]
    (G : SimpleGame ι) (𝔽 : Type v) [DivisionRing 𝔽] {q : ℕ}
    (hq2 : 2 ≤ q) (hqn : q ≤ Fintype.card ι) :
    G.losingComplex.activeComplex.orderFreeReducedBetti 𝔽 (q - 2) =
        (Fintype.card ι - 1).choose (q - 1) ↔
      G = symmetricGame ι q := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  refine ⟨eq_symmetricGame_of_orderFreeReducedBetti_activeComplex 𝔽 hq2 hqn, ?_⟩
  rintro rfl
  simp [symmetricGame_orderFreeReducedBetti_activeComplex hq2]

/-- Homological characterization of symmetric simple games in reduced homology (`2 ≤ q ≤ n`):
`G = symmetricGame ι q` iff the reduced Betti numbers of its active losing complex satisfy
`\tilde{β}_{q - 2} = \binom{n - 1}{q - 1}` and `\tilde{β}_k = 0` for `k ≠ q - 2`. -/
theorem homologySymmetric_reduced_iff [Fintype ι]
    (G : SimpleGame ι) (𝔽 : Type v) [DivisionRing 𝔽] {q : ℕ}
    (hq2 : 2 ≤ q) (hqn : q ≤ Fintype.card ι) :
    G = symmetricGame ι q ↔
      ∀ k : ℕ, G.losingComplex.activeComplex.orderFreeReducedBetti 𝔽 k =
        if k = q - 2 then (Fintype.card ι - 1).choose (q - 1) else 0 := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  constructor
  · rintro rfl k
    exact symmetricGame_orderFreeReducedBetti_activeComplex hq2 𝔽 k
  · intro hforall
    have hq := hforall (q - 2)
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim] at hq
    exact eq_symmetricGame_of_orderFreeReducedBetti_activeComplex 𝔽 hq2 hqn hq

/-- Homological characterization of symmetric simple games in unreduced homology (`2 ≤ q ≤ n`):
`G = symmetricGame ι q` iff
`β_k(K_L^{act}; 𝔽) = δ_{k, 0} + \binom{n - 1}{q - 1} δ_{k, q - 2}` for every `k : ℕ`. -/
theorem homologySymmetric_unreduced_iff [Fintype ι]
    (G : SimpleGame ι) (𝔽 : Type v) [DivisionRing 𝔽] {q : ℕ}
    (hq2 : 2 ≤ q) (hqn : q ≤ Fintype.card ι) :
    G = symmetricGame ι q ↔
      ∀ k : ℕ, orderFreeBetti G.losingComplex.activeComplex 𝔽 k =
        (if k = 0 then 1 else 0) +
          (if k = q - 2 then (Fintype.card ι - 1).choose (q - 1) else 0) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  constructor
  · rintro rfl k
    exact symmetricGame_orderFreeBetti_activeComplex hq2 𝔽 k
  · intro hforall
    have hdeg := hforall (q - 2)
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim] at hdeg
    have hred : G.losingComplex.activeComplex.orderFreeReducedBetti 𝔽 (q - 2) =
        (Fintype.card ι - 1).choose (q - 1) := by
      by_cases hq2' : q = 2
      · subst hq2'
        simp only [Nat.sub_self, ↓reduceIte, show (2 - 1 : ℕ) = 1 by decide] at hdeg ⊢
        have hne : Nonempty {v : ι // ({v} : Finset ι) ∈ G.losingComplex} := by
          by_contra hem
          rw [not_nonempty_iff] at hem
          rw [orderFreeBetti_of_isEmpty] at hdeg
          omega
        have h0 := orderFreeBetti_zero_add_one G.losingComplex.activeComplex 𝔽
        omega
      · have hne0 : q - 2 ≠ 0 := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne0), zero_add] at hdeg
        have hsucc : q - 2 = (q - 3) + 1 := by omega
        rw [hsucc, orderFreeBetti_succ] at hdeg
        simpa [hsucc] using hdeg
    exact eq_symmetricGame_of_orderFreeReducedBetti_activeComplex 𝔽 hq2 hqn hred

/-- Homological characterization of a passer-free simple game directly on `G.losingAbstractComplex`
with a chosen vertex ordering (`2 ≤ q ≤ n`). -/
theorem homologySymmetric_losingAbstractComplex_iff [LinearOrder ι] [Fintype ι]
    (G : SimpleGame ι) (hnp : ∀ p : ι, ¬ G.IsPasser p)
    (𝔽 : Type v) [DivisionRing 𝔽] {q : ℕ} (hq2 : 2 ≤ q) (hqn : q ≤ Fintype.card ι) :
    G = symmetricGame ι q ↔
      ∀ k : ℕ, (G.losingAbstractComplex hnp).bettiNumber 𝔽 k =
        (if k = 0 then 1 else 0) +
          (if k = q - 2 then (Fintype.card ι - 1).choose (q - 1) else 0) := by
  have hsame : ∀ k, (G.losingAbstractComplex hnp).bettiNumber 𝔽 k =
      orderFreeBetti G.losingComplex.activeComplex 𝔽 k := fun k ↦ by
    rw [← orderFreeBetti_eq_bettiNumber,
      SimpleGame.orderFreeBetti_activeComplex_eq_of_not_isPasser hnp]
  simpa only [hsame] using homologySymmetric_unreduced_iff G 𝔽 hq2 hqn

end HomologySymmetricTheorem

section ApplicationAndCounterexamples

/-- The weighted game `V(5; 4, 3, 2)` is symmetric of quota `2` on `Fin 3`, so its active losing
complex has `β_0 = 3`, `\tilde{β}_0 = 2`, and vanishing higher Betti numbers. -/
theorem weightedFiveFourThreeTwo_betti (𝔽 : Type*) [DivisionRing 𝔽] :
    let G := weightedGame 5 ![4, 3, 2] (fun i ↦ by fin_cases i <;> norm_num)
    (∀ k : ℕ, orderFreeBetti G.losingComplex.activeComplex 𝔽 k = if k = 0 then 3 else 0) ∧
      (∀ k : ℕ, G.losingComplex.activeComplex.orderFreeReducedBetti 𝔽 k =
        if k = 0 then 2 else 0) := by
  intro G
  have hG : G = symmetricGame (Fin 3) 2 := weightedFiveFourThreeTwo_eq_symmetricGame
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [hG, symmetricGame_orderFreeBetti_activeComplex (by decide : 2 ≤ 2) 𝔽 k]
    simp only [Nat.sub_self, Fintype.card_fin]
    split_ifs <;> decide
  · rw [hG, symmetricGame_orderFreeReducedBetti_activeComplex (by decide : 2 ≤ 2) 𝔽 k]
    simp only [Nat.sub_self, Fintype.card_fin]
    split_ifs <;> decide

/-- Counterexample for `(n = 4, q = 3)`: `β_0 = 1 ≠ 0` and
`β_1 = \tilde{β}_1 = 3 ≠ 4 = \binom{4}{3}`. -/
theorem symmetricGame_four_three_counterexample :
    let K := (symmetricGame (Fin 4) 3).losingComplex.activeComplex
    orderFreeBetti K ℚ 0 = 1 ∧
      orderFreeBetti K ℚ 1 = 3 ∧
      K.orderFreeReducedBetti ℚ 1 = 3 ∧
      Nat.choose 4 3 = 4 := by
  intro K
  refine ⟨?_, ?_, ?_, by decide⟩
  · rw [symmetricGame_orderFreeBetti_activeComplex (ι := Fin 4) (q := 3) (by decide) ℚ 0]
    norm_num
  · rw [symmetricGame_orderFreeBetti_activeComplex (ι := Fin 4) (q := 3) (by decide) ℚ 1]
    norm_num
  · rw [symmetricGame_orderFreeReducedBetti_activeComplex (ι := Fin 4) (q := 3) (by decide) ℚ 1]
    norm_num

/-- Counterexample for `(n = 4, q = 2)`: `β_0 = 4 ≠ 6 = \binom{4}{2}` and `\tilde{β}_0 = 3 ≠ 6`. -/
theorem symmetricGame_four_two_counterexample :
    let K := (symmetricGame (Fin 4) 2).losingComplex.activeComplex
    orderFreeBetti K ℚ 0 = 4 ∧
      K.orderFreeReducedBetti ℚ 0 = 3 ∧
      Nat.choose 4 2 = 6 := by
  intro K
  refine ⟨?_, ?_, by decide⟩
  · rw [symmetricGame_orderFreeBetti_activeComplex (ι := Fin 4) (q := 2) (by decide) ℚ 0]
    norm_num
  · rw [symmetricGame_orderFreeReducedBetti_activeComplex (ι := Fin 4) (q := 2) (by decide) ℚ 0]
    norm_num

/-- Counterexample at `q = 1`: in `symmetricGame (Fin 2) 1`, every player is a passer, so `K_L = ⊥`,
its active complex has empty vertex set, and every Betti number (reduced and unreduced) is `0`,
differing from both `\binom{2}{1} = 2` and `\binom{1}{0} = 1`. -/
theorem symmetricGame_quota_one_counterexample :
    let K := (symmetricGame (Fin 2) 1).losingComplex.activeComplex
    IsEmpty {v : Fin 2 // ({v} : Finset (Fin 2)) ∈ (symmetricGame (Fin 2) 1).losingComplex} ∧
      (∀ k : ℕ, orderFreeBetti K ℚ k = 0) ∧
      (∀ k : ℕ, K.orderFreeReducedBetti ℚ k = 0) := by
  intro K
  have hem : IsEmpty
      {v : Fin 2 // ({v} : Finset (Fin 2)) ∈ (symmetricGame (Fin 2) 1).losingComplex} :=
    ⟨fun ⟨v, hv⟩ ↦ hv.2 (by simp)⟩
  refine ⟨hem, fun k ↦ orderFreeBetti_of_isEmpty K ℚ k, fun k ↦ ?_⟩
  cases k with
  | zero =>
    let : LinearOrder
        {v : Fin 2 // ({v} : Finset (Fin 2)) ∈ (symmetricGame (Fin 2) 1).losingComplex} :=
      IsWellOrder.linearOrder WellOrderingRel
    have hsub : Subsingleton (K.RealizationCell 0) := inferInstance
    have hc_emp : IsEmpty (K.RealizationCell 0) := ⟨fun c ↦ by
      obtain ⟨v, _⟩ := Finset.card_pos.mp (by omega : 0 < c.1.1.card)
      exact hem.false v⟩
    have hsubC : Subsingleton (K.AugmentedChain ℚ 1) := inferInstance
    have hsubH : Subsingleton (K.ReducedSimplicialHomology ℚ 0) :=
      (K.reducedSimplicialHomologyEquivQuotient ℚ 0).toEquiv.subsingleton
    rw [AbstractSimplicialComplex.orderFreeReducedBetti_eq_reducedBettiNumber,
      AbstractSimplicialComplex.reducedBettiNumber_def]
    exact Module.finrank_zero_of_subsingleton
  | succ m =>
    rw [← orderFreeBetti_succ, orderFreeBetti_of_isEmpty K ℚ (m + 1)]

/-- Counterexample for `q > n` (`n = 2, q = 3`): both `SimpleGame.dictatorGame (Fin 2) 0` and
`symmetricGame (Fin 2) 3` have identical reduced and unreduced Betti spectra, yet
`dictatorGame (Fin 2) 0 ≠ symmetricGame (Fin 2) 3`. -/
theorem dictator_counterexample_quota_gt_card :
    let G₁ := SimpleGame.dictatorGame (Fin 2) 0
    let G₂ := symmetricGame (Fin 2) 3
    (∀ k : ℕ, G₁.losingComplex.activeComplex.orderFreeReducedBetti ℚ k =
        G₂.losingComplex.activeComplex.orderFreeReducedBetti ℚ k) ∧
      (∀ k : ℕ, orderFreeBetti G₁.losingComplex.activeComplex ℚ k =
        orderFreeBetti G₂.losingComplex.activeComplex ℚ k) ∧
      G₁ ≠ G₂ := by
  intro G₁ G₂
  have hv1 : ({(1 : Fin 2)} : Finset (Fin 2)) ∈ G₁.losingComplex :=
    ⟨Finset.singleton_nonempty 1, by simp [G₁]⟩
  have h1_cone : ∀ σ ∈ G₁.losingComplex.activeComplex,
      insert ⟨(1 : Fin 2), hv1⟩ σ ∈ G₁.losingComplex.activeComplex := by
    intro σ hσ
    rw [PreAbstractSimplicialComplex.mem_activeComplex_iff] at hσ ⊢
    refine ⟨Finset.map_nonempty.mpr (Finset.insert_nonempty _ _), fun hW ↦ ?_⟩
    rw [SimpleGame.dictatorGame_wins_iff, Finset.mem_map] at hW
    obtain ⟨x, hx, hxq⟩ := hW
    rcases Finset.mem_insert.mp hx with h1 | hxσ
    · have : (1 : Fin 2) = 0 := (congrArg Subtype.val h1).symm.trans hxq
      revert this; decide
    · have h0not : (0 : Fin 2) ∉ σ.map (Function.Embedding.subtype _) := hσ.2
      exact h0not (Finset.mem_map.mpr ⟨x, hxσ, hxq⟩)
  have hv2 : ({(0 : Fin 2)} : Finset (Fin 2)) ∈ G₂.losingComplex :=
    ⟨Finset.singleton_nonempty 0, by simp [G₂]⟩
  have h2_cone : ∀ σ ∈ G₂.losingComplex.activeComplex,
      insert ⟨(0 : Fin 2), hv2⟩ σ ∈ G₂.losingComplex.activeComplex := by
    intro σ _
    rw [PreAbstractSimplicialComplex.mem_activeComplex_iff]
    refine ⟨Finset.map_nonempty.mpr (Finset.insert_nonempty _ _), ?_⟩
    rw [SimpleGame.isLosing_iff, symmetricGame_wins_iff]
    have hle : (Finset.map (Function.Embedding.subtype
        fun v : Fin 2 ↦ ({v} : Finset (Fin 2)) ∈ G₂.losingComplex)
        (insert ⟨0, hv2⟩ σ)).card ≤ 2 := by
      have := Finset.card_le_univ (Finset.map (Function.Embedding.subtype
        fun v : Fin 2 ↦ ({v} : Finset (Fin 2)) ∈ G₂.losingComplex)
        (insert ⟨0, hv2⟩ σ))
      simpa using this
    omega
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun heq ↦ ?_⟩
  · rw [G₁.losingComplex.activeComplex.orderFreeReducedBetti_eq_zero_of_cone ℚ h1_cone k,
      G₂.losingComplex.activeComplex.orderFreeReducedBetti_eq_zero_of_cone ℚ h2_cone k]
  · rw [orderFreeBetti_eq_of_cone G₁.losingComplex.activeComplex ℚ h1_cone k,
      orderFreeBetti_eq_of_cone G₂.losingComplex.activeComplex ℚ h2_cone k]
  · have hwin : G₁.Wins {0} := by simp [G₁]
    rw [heq] at hwin
    simp [G₂] at hwin

/-- Passer-free counterexample for `q > n` (`n = 3, q = 4`): the game with minimal winning
coalition `{0, 1}` has no passers (`2` is a dummy), `G.IsLosing ∅`, and a cone losing complex
matching all reduced and unreduced Betti numbers of `symmetricGame (Fin 3) 4`, yet
`G ≠ symmetricGame (Fin 3) 4`. -/
theorem cone_nonpasser_counterexample_quota_gt_card :
    let G : SimpleGame (Fin 3) :=
      ⟨fun S ↦ ({0, 1} : Finset (Fin 3)) ⊆ S, fun _ _ h hST ↦ h.trans hST⟩
    let Gsym := symmetricGame (Fin 3) 4
    (∀ p : Fin 3, ¬ G.IsPasser p) ∧ G.IsLosing ∅ ∧
      (∀ k : ℕ, G.losingComplex.activeComplex.orderFreeReducedBetti ℚ k =
        Gsym.losingComplex.activeComplex.orderFreeReducedBetti ℚ k) ∧
      (∀ k : ℕ, orderFreeBetti G.losingComplex.activeComplex ℚ k =
        orderFreeBetti Gsym.losingComplex.activeComplex ℚ k) ∧
      G ≠ Gsym := by
  intro G Gsym
  have hnp : ∀ p : Fin 3, ¬ G.IsPasser p := fun p hp ↦ by
    rw [SimpleGame.isPasser_iff_wins_singleton] at hp
    change ({0, 1} : Finset (Fin 3)) ⊆ {p} at hp
    fin_cases p <;> revert hp <;> decide
  have h0 : G.IsLosing ∅ := by simp [G]
  have hv1 : ({(2 : Fin 3)} : Finset (Fin 3)) ∈ G.losingComplex :=
    ⟨Finset.singleton_nonempty 2, by change ¬ ({0, 1} : Finset (Fin 3)) ⊆ {2}; decide⟩
  have h1_cone : ∀ σ ∈ G.losingComplex.activeComplex,
      insert ⟨(2 : Fin 3), hv1⟩ σ ∈ G.losingComplex.activeComplex := by
    intro σ hσ
    rw [PreAbstractSimplicialComplex.mem_activeComplex_iff] at hσ ⊢
    refine ⟨Finset.map_nonempty.mpr (Finset.insert_nonempty _ _), ?_⟩
    simp only [SimpleGame.isLosing_iff, Finset.mem_map, Function.Embedding.coe_subtype,
      Finset.insert_subset_iff, not_and, G]
    intro h0in h1in
    have h0' : (0 : Fin 3) ∈ σ.map (Function.Embedding.subtype _) := by
      rcases h0in with ⟨x, hx, hxq⟩
      rcases Finset.mem_insert.mp hx with rfl | hxσ
      · exact absurd hxq (by decide : (2 : Fin 3) ≠ 0)
      · exact Finset.mem_map.mpr ⟨x, hxσ, hxq⟩
    have h1' : (1 : Fin 3) ∈ σ.map (Function.Embedding.subtype _) := by
      have h1m := h1in (Finset.mem_singleton_self 1)
      rw [Finset.mem_map] at h1m
      rcases h1m with ⟨x, hx, hxq⟩
      rcases Finset.mem_insert.mp hx with rfl | hxσ
      · exact absurd hxq (by decide : (2 : Fin 3) ≠ 1)
      · exact Finset.mem_map.mpr ⟨x, hxσ, hxq⟩
    exact hσ.2 (Finset.insert_subset_iff.mpr ⟨h0', Finset.singleton_subset_iff.mpr h1'⟩)
  have hv2 : ({(0 : Fin 3)} : Finset (Fin 3)) ∈ Gsym.losingComplex :=
    ⟨Finset.singleton_nonempty 0, by simp [Gsym]⟩
  have h2_cone : ∀ σ ∈ Gsym.losingComplex.activeComplex,
      insert ⟨(0 : Fin 3), hv2⟩ σ ∈ Gsym.losingComplex.activeComplex := by
    intro σ _
    rw [PreAbstractSimplicialComplex.mem_activeComplex_iff]
    refine ⟨Finset.map_nonempty.mpr (Finset.insert_nonempty _ _), ?_⟩
    rw [SimpleGame.isLosing_iff, symmetricGame_wins_iff]
    have hle : (Finset.map (Function.Embedding.subtype
        fun v : Fin 3 ↦ ({v} : Finset (Fin 3)) ∈ Gsym.losingComplex)
        (insert ⟨0, hv2⟩ σ)).card ≤ 3 := by
      have := Finset.card_le_univ (Finset.map (Function.Embedding.subtype
        fun v : Fin 3 ↦ ({v} : Finset (Fin 3)) ∈ Gsym.losingComplex)
        (insert ⟨0, hv2⟩ σ))
      simpa using this
    omega
  refine ⟨hnp, h0, fun k ↦ ?_, fun k ↦ ?_, fun heq ↦ ?_⟩
  · rw [G.losingComplex.activeComplex.orderFreeReducedBetti_eq_zero_of_cone ℚ h1_cone k,
      Gsym.losingComplex.activeComplex.orderFreeReducedBetti_eq_zero_of_cone ℚ h2_cone k]
  · rw [orderFreeBetti_eq_of_cone G.losingComplex.activeComplex ℚ h1_cone k,
      orderFreeBetti_eq_of_cone Gsym.losingComplex.activeComplex ℚ h2_cone k]
  · have hwin : G.Wins {0, 1} := Finset.Subset.rfl
    rw [heq] at hwin
    simp [Gsym] at hwin

end ApplicationAndCounterexamples

end Papers.arxiv_2503_12578
