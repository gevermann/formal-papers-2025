module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Badie, R. Nikandish, and M. Pirniia,
   "Sombor index of clean graphs", arXiv:2505.10090 (sombor_index_clean_graph.tex),
   https://arxiv.org/abs/2505.10090. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2505_10090.ProductCleanGraph

/-!
# Master Sombor Index Formula for Products of Local Commutative Rings

Lean 4 formalization (under standard Lean axioms) of the block-partition combinatorial identity
for the Sombor index of $Cl_2(\prod_{i \in \iota} R_i)$ over a finite product of finite local
commutative rings, from `sombor_index_clean_graph.tex`.

## Main declarations

- `Papers.arxiv_2505_10090.somborIndex_cleanGraph₂_pi`: closed-form Sombor index of
  `cleanGraph₂ (∀ i : ι, R i)` decomposed by idempotent support sizes `s, t ∈ [1, |ι|]` into
  intra-block edges, disjoint-support complete bipartite blocks, and intersecting-support unit
  matchings.

## Source correspondence

Corresponds to `sombor_index_clean_graph.tex`:
- Section 2: `somborIndex_cleanGraph₂_pi`.

## Formalization Notes

See `README.md#formalization-notes` for the statement discrepancies in Theorem `\label{akhar}`
regarding internal edges within non-identity idempotent blocks and support-dependent orthogonality
counts for $k \ge 3$.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2505_10090

/-! ### 1. Block-Sum and Subset-Counting Combinatorial Helpers -/

section PiSomborHelpers

private lemma mem_selfInverseSet_units_iff {M : Type*} [Monoid M] (u : Mˣ) :
    (u : M) ∈ selfInverseSet M ↔ u⁻¹ = u := by
  rw [mem_selfInverseSet_iff]
  refine ⟨fun h ↦ (eq_inv_of_mul_eq_one_right (Units.ext h)).symm, fun h ↦ ?_⟩
  have hu : u * u = 1 := by nth_rw 2 [← h]; exact mul_inv_cancel u
  exact congrArg Units.val hu

private lemma card_filter_selfInverse_units {M : Type*} [Monoid M] [Fintype M] [DecidableEq M]
    [Fintype Mˣ] :
    #(Finset.univ.filter fun u : Mˣ ↦ (u : M) ∈ selfInverseSet M) =
      Fintype.card (selfInverseSet M) := by
  classical
  rw [← Fintype.card_coe]
  refine (Fintype.card_congr ?_).symm
  refine (selfInverseSetEquivUnits M).trans ?_
  exact
    { toFun := fun u ↦ ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [sq, mem_selfInverseSet_iff] using congrArg Units.val u.2⟩⟩
      invFun := fun u ↦ ⟨u.1, Units.ext <| by
        simpa [sq, mem_selfInverseSet_iff] using (Finset.mem_filter.mp u.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma card_filter_not_selfInverse_units {M : Type*} [Monoid M] [Fintype M] [DecidableEq M]
    [Fintype Mˣ] :
    #(Finset.univ.filter fun u : Mˣ ↦ (u : M) ∉ selfInverseSet M) =
      Fintype.card Mˣ - Fintype.card (selfInverseSet M) := by
  classical
  have hsum := (Finset.univ : Finset Mˣ).card_filter_add_card_filter_not
    (fun u : Mˣ ↦ (u : M) ∈ selfInverseSet M)
  rw [Finset.card_univ, card_filter_selfInverse_units] at hsum
  omega

private lemma inv_mem_selfInverseSet_iff {M : Type*} [Monoid M] (u : Mˣ) :
    (u⁻¹ : Mˣ).1 ∈ selfInverseSet M ↔ (u : M) ∈ selfInverseSet M := by
  simp only [mem_selfInverseSet_units_iff, inv_inv, eq_comm]

private lemma sum_ite_selfInverse {S : Type*} [Monoid S] [Fintype S] [DecidableEq S]
    [Fintype Sˣ] (a b : ℝ) :
    (∑ u : Sˣ, if (u : S) ∈ selfInverseSet S then a else b) =
      (Fintype.card (selfInverseSet S) : ℝ) * a +
        ((Fintype.card Sˣ : ℝ) - (Fintype.card (selfInverseSet S) : ℝ)) * b := by
  classical
  have hr := card_selfInverseSet_le_card_units S
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    card_filter_selfInverse_units, card_filter_not_selfInverse_units, Nat.cast_sub hr]

private lemma sum_units_eq_diag {S : Type*} [Monoid S] [Fintype S] [DecidableEq S]
    [Fintype Sˣ] (d_si d_ns : ℕ) :
    (∑ u : Sˣ, ∑ w : Sˣ,
      if u ≠ w ∧ u * w = 1 then
        SimpleGraph.somborWeight (if (u : S) ∈ selfInverseSet S then d_si else d_ns)
          (if (w : S) ∈ selfInverseSet S then d_si else d_ns)
      else 0) =
      ((Fintype.card Sˣ : ℝ) - (Fintype.card (selfInverseSet S) : ℝ)) *
        Real.sqrt 2 * (d_ns : ℝ) := by
  classical
  have hinner : ∀ u : Sˣ,
      (∑ w : Sˣ,
        if u ≠ w ∧ u * w = 1 then
          SimpleGraph.somborWeight (if (u : S) ∈ selfInverseSet S then d_si else d_ns)
            (if (w : S) ∈ selfInverseSet S then d_si else d_ns)
        else 0) =
      if (u : S) ∈ selfInverseSet S then 0 else Real.sqrt 2 * (d_ns : ℝ) := by
    intro u
    by_cases hsi : (u : S) ∈ selfInverseSet S
    · simp only [hsi, ↓reduceIte]
      exact Finset.sum_eq_zero fun w _ ↦ ite_eq_right fun ⟨hne, hmul⟩ ↦
        absurd ((eq_inv_of_mul_eq_one_right hmul).trans
          ((mem_selfInverseSet_units_iff u).mp hsi)) hne.symm
    · simp only [hsi, ↓reduceIte]
      rw [Finset.sum_eq_single u⁻¹]
      · have hu_ne : u ≠ u⁻¹ := fun h ↦ hsi ((mem_selfInverseSet_units_iff u).mpr h.symm)
        have hinv_nsi : (u⁻¹ : Sˣ).1 ∉ selfInverseSet S := by
          rwa [inv_mem_selfInverseSet_iff]
        simp only [hu_ne, ne_eq, not_false_eq_true, mul_inv_cancel, and_self, ↓reduceIte]
        rw [ite_eq_right (fun h ↦ absurd h hinv_nsi)]
        exact SimpleGraph.somborWeight_self (Nat.cast_nonneg d_ns)
      · intro w _ hne
        exact ite_eq_right fun ⟨_, hmul⟩ ↦ absurd (eq_inv_of_mul_eq_one_right hmul) hne
      · simp
  simp_rw [hinner]
  rw [sum_ite_selfInverse]
  ring

private lemma sum_units_disj {S : Type*} [Monoid S] [Fintype S] [DecidableEq S] [Fintype Sˣ]
    (si_s ns_s si_t ns_t : ℕ) :
    (∑ u : Sˣ, ∑ w : Sˣ,
      SimpleGraph.somborWeight (if (u : S) ∈ selfInverseSet S then si_s else ns_s)
        (if (w : S) ∈ selfInverseSet S then si_t else ns_t)) =
      (Fintype.card (selfInverseSet S) : ℝ) ^ 2 * SimpleGraph.somborWeight si_s si_t +
      (Fintype.card (selfInverseSet S) : ℝ) *
        ((Fintype.card Sˣ : ℝ) - (Fintype.card (selfInverseSet S) : ℝ)) *
        SimpleGraph.somborWeight si_s ns_t +
      ((Fintype.card Sˣ : ℝ) - (Fintype.card (selfInverseSet S) : ℝ)) *
        (Fintype.card (selfInverseSet S) : ℝ) *
        SimpleGraph.somborWeight ns_s si_t +
      ((Fintype.card Sˣ : ℝ) - (Fintype.card (selfInverseSet S) : ℝ)) ^ 2 *
        SimpleGraph.somborWeight ns_s ns_t := by
  classical
  have hinner : ∀ u : Sˣ,
      (∑ w : Sˣ,
        SimpleGraph.somborWeight (if (u : S) ∈ selfInverseSet S then si_s else ns_s)
          (if (w : S) ∈ selfInverseSet S then si_t else ns_t)) =
      if (u : S) ∈ selfInverseSet S then
        (Fintype.card (selfInverseSet S) : ℝ) * SimpleGraph.somborWeight si_s si_t +
          ((Fintype.card Sˣ : ℝ) - (Fintype.card (selfInverseSet S) : ℝ)) *
            SimpleGraph.somborWeight si_s ns_t
      else
        (Fintype.card (selfInverseSet S) : ℝ) * SimpleGraph.somborWeight ns_s si_t +
          ((Fintype.card Sˣ : ℝ) - (Fintype.card (selfInverseSet S) : ℝ)) *
            SimpleGraph.somborWeight ns_s ns_t := by
    intro u
    by_cases hsi : (u : S) ∈ selfInverseSet S
    · simp only [hsi, ↓reduceIte, apply_ite (SimpleGraph.somborWeight si_s)]
      exact sum_ite_selfInverse _ _
    · simp only [hsi, ↓reduceIte, apply_ite (SimpleGraph.somborWeight ns_s)]
      exact sum_ite_selfInverse _ _
  simp_rw [hinner]
  rw [sum_ite_selfInverse]
  ring

private lemma sum_units_inter {S : Type*} [Monoid S] [Fintype S] [DecidableEq S] [Fintype Sˣ]
    (si_s ns_s si_t ns_t : ℕ) :
    (∑ u : Sˣ, ∑ w : Sˣ,
      if u * w = 1 then
        SimpleGraph.somborWeight (if (u : S) ∈ selfInverseSet S then si_s else ns_s)
          (if (w : S) ∈ selfInverseSet S then si_t else ns_t)
      else 0) =
      (Fintype.card (selfInverseSet S) : ℝ) * SimpleGraph.somborWeight si_s si_t +
        ((Fintype.card Sˣ : ℝ) - (Fintype.card (selfInverseSet S) : ℝ)) *
          SimpleGraph.somborWeight ns_s ns_t := by
  classical
  have hinner : ∀ u : Sˣ,
      (∑ w : Sˣ,
        if u * w = 1 then
          SimpleGraph.somborWeight (if (u : S) ∈ selfInverseSet S then si_s else ns_s)
            (if (w : S) ∈ selfInverseSet S then si_t else ns_t)
        else 0) =
      if (u : S) ∈ selfInverseSet S then SimpleGraph.somborWeight si_s si_t
      else SimpleGraph.somborWeight ns_s ns_t := by
    intro u
    rw [Finset.sum_eq_single u⁻¹]
    · simp only [mul_inv_cancel, ↓reduceIte, inv_mem_selfInverseSet_iff]
      split_ifs <;> rfl
    · intro w _ hne
      exact ite_eq_right fun h ↦ absurd (eq_inv_of_mul_eq_one_right h) hne
    · simp
  simp_rw [hinner]
  exact sum_ite_selfInverse _ _

private lemma choose_mul_choose_sub_comm (k s t : ℕ) :
    k.choose s * (k - s).choose t = k.choose t * (k - t).choose s := by
  have h1 := Nat.choose_mul (n := k) (k := s + t) (s := s) (Nat.le_add_right s t)
  have h2 := Nat.choose_mul (n := k) (k := s + t) (s := t) (Nat.le_add_left t s)
  rw [Nat.add_sub_cancel_left] at h1
  rw [Nat.add_sub_cancel_right, ← Nat.choose_symm_add] at h2
  exact h1.symm.trans h2

private lemma sum_nonempty_finset_eq_sum_Icc {ι : Type*} [Fintype ι] (g : Finset ι → ℝ) :
    (∑ X : {X : Finset ι // X.Nonempty}, g X.1) =
      ∑ t ∈ Finset.Icc 1 (Fintype.card ι), ∑ X ∈ Finset.univ.powersetCard t, g X := by
  classical
  let heq : {X : Finset ι // X.Nonempty} ≃ {X : Finset ι // X ∈ Finset.univ.erase ∅} :=
    Equiv.subtypeEquivRight fun X ↦ by simp [Finset.nonempty_iff_ne_empty]
  rw [Fintype.sum_equiv heq (fun X ↦ g X.1) (fun X ↦ g X.1) fun _ ↦ rfl, Finset.sum_coe_sort]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 1 (Fintype.card ι))]
  · refine Finset.sum_congr rfl fun t ht ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext X
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨fun h ↦ h.2, fun hc ↦ ⟨fun h0 ↦ by rw [h0, Finset.card_empty] at hc; omega, hc⟩⟩
  · intro X hX
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hX
    exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hX),
      Finset.card_le_univ X⟩

private lemma card_disjoint_powersetCard_filter {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Finset ι} {s t : ℕ} (hX : X ∈ Finset.univ.powersetCard s) :
    #((Finset.univ.powersetCard t).filter (Disjoint X)) = (Fintype.card ι - s).choose t := by
  have hsub :
      (Finset.univ.powersetCard t).filter (Disjoint X) = (Finset.univ \ X).powersetCard t := by
    ext Y
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.subset_sdiff]
    tauto
  rw [hsub, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ X),
    Finset.card_univ, (Finset.mem_powersetCard.mp hX).2]

private lemma card_inter_powersetCard_pairs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s t : ℕ} (hs : 1 ≤ s) :
    #((((Finset.univ : Finset ι).powersetCard s) ×ˢ
        ((Finset.univ : Finset ι).powersetCard t)).filter
        (fun p ↦ p.1 ≠ p.2 ∧ ¬ Disjoint p.1 p.2)) =
      (Fintype.card ι).choose s * (Fintype.card ι).choose t -
        (Fintype.card ι).choose s * (Fintype.card ι - s).choose t -
        (if s = t then (Fintype.card ι).choose s else 0) := by
  set Ps := (Finset.univ : Finset ι).powersetCard s
  set Pt := (Finset.univ : Finset ι).powersetCard t
  set All := Ps ×ˢ Pt
  set Disj := All.filter (fun p ↦ Disjoint p.1 p.2)
  set EqP := All.filter (fun p ↦ p.1 = p.2)
  have hEq : All.filter (fun p ↦ p.1 ≠ p.2 ∧ ¬ Disjoint p.1 p.2) = All \ (Disj ∪ EqP) := by
    ext p; simp only [All, Disj, EqP, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union]; tauto
  have hDisjSub : Disj ⊆ All := Finset.filter_subset _ _
  have hEqSub : EqP ⊆ All := Finset.filter_subset _ _
  have hDE : Disjoint Disj EqP := by
    rw [Finset.disjoint_left]
    intro p hpD hpE
    have hcard : 1 ≤ p.1.card :=
      (Finset.mem_powersetCard.mp (Finset.mem_product.mp (hDisjSub hpD)).1).2 ▸ hs
    have hd : Disjoint p.1 p.1 := (Finset.mem_filter.mp hpE).2 ▸ (Finset.mem_filter.mp hpD).2
    rw [Finset.disjoint_self_iff_empty] at hd
    exact (Finset.card_pos.mp hcard).ne_empty hd
  have hcard_all : #All = (Fintype.card ι).choose s * (Fintype.card ι).choose t := by
    simp [All, Ps, Pt, Finset.card_product]
  have hcard_disj : #Disj = (Fintype.card ι).choose s * (Fintype.card ι - s).choose t := by
    have h1 : Disj = Ps.biUnion (fun X ↦ (Pt.filter (Disjoint X)).map
        ⟨fun Y ↦ (X, Y), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩) := by
      ext ⟨X, Y⟩
      simp only [Disj, All, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_map]
      constructor
      · rintro ⟨⟨hX, hY⟩, hXY⟩; exact ⟨X, hX, Y, ⟨hY, hXY⟩, rfl⟩
      · rintro ⟨X', hX', Y', ⟨hY', hXY'⟩, hEq⟩
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hEq
        exact ⟨⟨hX', hY'⟩, hXY'⟩
    rw [h1, Finset.card_biUnion]
    · simp only [Finset.card_map]
      calc ∑ X ∈ Ps, #(Pt.filter (Disjoint X)) = ∑ _X ∈ Ps, (Fintype.card ι - s).choose t :=
            Finset.sum_congr rfl fun X hX ↦ card_disjoint_powersetCard_filter hX
        _ = (Fintype.card ι).choose s * (Fintype.card ι - s).choose t := by
            simp [Ps, Finset.sum_const, smul_eq_mul]
    · intro X₁ _ X₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨A, B⟩ hA hB
      obtain ⟨_, _, hEqA⟩ := Finset.mem_map.mp hA
      obtain ⟨_, _, hEqB⟩ := Finset.mem_map.mp hB
      exact hne ((Prod.ext_iff.mp hEqA).1.trans (Prod.ext_iff.mp hEqB).1.symm)
  have hcard_eq : #EqP = if s = t then (Fintype.card ι).choose s else 0 := by
    by_cases hst : s = t
    · subst hst
      simp only [↓reduceIte]
      have hbij : #EqP = #Ps := Finset.card_bij (fun p _ ↦ p.1)
        (fun p hp ↦ (Finset.mem_product.mp (hEqSub hp)).1)
        (fun p₁ hp₁ p₂ hp₂ h12 ↦ Prod.ext h12
          (((Finset.mem_filter.mp hp₁).2.symm.trans h12).trans (Finset.mem_filter.mp hp₂).2))
        (fun X hX ↦ ⟨(X, X), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hX, hX⟩, rfl⟩, rfl⟩)
      simpa [Ps] using hbij
    · simp only [hst, ↓reduceIte, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have hpAll := hEqSub hp
      have hs1 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hpAll).1).2
      have ht1 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hpAll).2).2
      rw [← hs1, ← ht1, (Finset.mem_filter.mp hp).2] at hst
      exact hst rfl
  rw [hEq, Finset.card_sdiff_of_subset (Finset.union_subset hDisjSub hEqSub),
    Finset.card_union_of_disjoint hDE, hcard_all, hcard_disj, hcard_eq, Nat.sub_sub]

private lemma sum_eq_case_Icc {ι : Type*} [Fintype ι] (φ r : ℕ) :
    (1 / 2 : ℝ) * (∑ A : {X : Finset ι // X.Nonempty},
      ((φ : ℝ) - (r : ℝ)) * Real.sqrt 2 *
        (cleanDegreeNonSelfInv (Fintype.card ι) φ A.1.card : ℝ)) =
      ∑ t ∈ Finset.Icc 1 (Fintype.card ι),
        ((Fintype.card ι).choose t : ℝ) * (((φ : ℝ) - (r : ℝ)) / 2) * Real.sqrt 2 *
          (cleanDegreeNonSelfInv (Fintype.card ι) φ t : ℝ) := by
  classical
  rw [sum_nonempty_finset_eq_sum_Icc (fun A ↦
    ((φ : ℝ) - (r : ℝ)) * Real.sqrt 2 *
      (cleanDegreeNonSelfInv (Fintype.card ι) φ A.card : ℝ)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hconst :
      ∑ X ∈ (Finset.univ : Finset ι).powersetCard t,
        ((φ : ℝ) - (r : ℝ)) * Real.sqrt 2 *
          (cleanDegreeNonSelfInv (Fintype.card ι) φ X.card : ℝ) =
        ((Fintype.card ι).choose t : ℝ) * (((φ : ℝ) - (r : ℝ)) * Real.sqrt 2 *
          (cleanDegreeNonSelfInv (Fintype.card ι) φ t : ℝ)) := by
    calc
      _ = ∑ _X ∈ (Finset.univ : Finset ι).powersetCard t,
            ((φ : ℝ) - (r : ℝ)) * Real.sqrt 2 *
              (cleanDegreeNonSelfInv (Fintype.card ι) φ t : ℝ) :=
        Finset.sum_congr rfl fun X hX ↦ by rw [(Finset.mem_powersetCard.mp hX).2]
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  rw [hconst]; ring

private lemma sum_disj_case_Icc {ι : Type*} [Fintype ι] [DecidableEq ι] (φ r : ℕ) :
    (∑ A : {X : Finset ι // X.Nonempty}, ∑ B : {X : Finset ι // X.Nonempty},
      if Disjoint A.1 B.1 then
        ((r : ℝ) ^ 2 *
          SimpleGraph.somborWeight (cleanDegreeSelfInv (Fintype.card ι) φ A.1.card)
            (cleanDegreeSelfInv (Fintype.card ι) φ B.1.card) +
         (r : ℝ) * ((φ : ℝ) - (r : ℝ)) *
          SimpleGraph.somborWeight (cleanDegreeSelfInv (Fintype.card ι) φ A.1.card)
            (cleanDegreeNonSelfInv (Fintype.card ι) φ B.1.card) +
         ((φ : ℝ) - (r : ℝ)) * (r : ℝ) *
          SimpleGraph.somborWeight (cleanDegreeNonSelfInv (Fintype.card ι) φ A.1.card)
            (cleanDegreeSelfInv (Fintype.card ι) φ B.1.card) +
         ((φ : ℝ) - (r : ℝ)) ^ 2 *
          SimpleGraph.somborWeight (cleanDegreeNonSelfInv (Fintype.card ι) φ A.1.card)
            (cleanDegreeNonSelfInv (Fintype.card ι) φ B.1.card))
      else 0) =
      ∑ s ∈ Finset.Icc 1 (Fintype.card ι), ∑ t ∈ Finset.Icc 1 (Fintype.card ι),
        ((Fintype.card ι).choose s * (Fintype.card ι - s).choose t : ℝ) *
          ((r : ℝ) ^ 2 *
            SimpleGraph.somborWeight (cleanDegreeSelfInv (Fintype.card ι) φ s)
              (cleanDegreeSelfInv (Fintype.card ι) φ t) +
           2 * (r : ℝ) * ((φ : ℝ) - (r : ℝ)) *
            SimpleGraph.somborWeight (cleanDegreeSelfInv (Fintype.card ι) φ s)
              (cleanDegreeNonSelfInv (Fintype.card ι) φ t) +
           ((φ : ℝ) - (r : ℝ)) ^ 2 *
            SimpleGraph.somborWeight (cleanDegreeNonSelfInv (Fintype.card ι) φ s)
              (cleanDegreeNonSelfInv (Fintype.card ι) φ t)) := by
  let k := Fintype.card ι
  let term : ℕ → ℕ → ℝ := fun s t ↦
    (r : ℝ) ^ 2 * SimpleGraph.somborWeight (cleanDegreeSelfInv k φ s) (cleanDegreeSelfInv k φ t) +
    (r : ℝ) * ((φ : ℝ) - (r : ℝ)) *
      SimpleGraph.somborWeight (cleanDegreeSelfInv k φ s) (cleanDegreeNonSelfInv k φ t) +
    ((φ : ℝ) - (r : ℝ)) * (r : ℝ) *
      SimpleGraph.somborWeight (cleanDegreeNonSelfInv k φ s) (cleanDegreeSelfInv k φ t) +
    ((φ : ℝ) - (r : ℝ)) ^ 2 *
      SimpleGraph.somborWeight (cleanDegreeNonSelfInv k φ s) (cleanDegreeNonSelfInv k φ t)
  have hB (A : {X : Finset ι // X.Nonempty}) :
      (∑ B : {X : Finset ι // X.Nonempty},
        if Disjoint A.1 B.1 then term A.1.card B.1.card else 0) =
        ∑ t ∈ Finset.Icc 1 k, ∑ B ∈ (Finset.univ : Finset ι).powersetCard t,
          if Disjoint A.1 B then term A.1.card B.card else 0 :=
    sum_nonempty_finset_eq_sum_Icc fun B ↦ if Disjoint A.1 B then term A.1.card B.card else 0
  change (∑ A : {X : Finset ι // X.Nonempty}, ∑ B : {X : Finset ι // X.Nonempty},
    if Disjoint A.1 B.1 then term A.1.card B.1.card else 0) = _
  simp_rw [hB]
  rw [sum_nonempty_finset_eq_sum_Icc (fun A ↦
    ∑ t ∈ Finset.Icc 1 k, ∑ B ∈ (Finset.univ : Finset ι).powersetCard t,
      if Disjoint A B then term A.card B.card else 0)]
  have hcount : ∀ s ∈ Finset.Icc 1 k, ∑ A ∈ (Finset.univ : Finset ι).powersetCard s,
      ∑ t ∈ Finset.Icc 1 k, ∑ B ∈ (Finset.univ : Finset ι).powersetCard t,
        (if Disjoint A B then term A.card B.card else 0) =
      ∑ t ∈ Finset.Icc 1 k, (k.choose s * (k - s).choose t : ℝ) * term s t := by
    intro s _; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hsub : ∀ A ∈ (Finset.univ : Finset ι).powersetCard s,
        (∑ B ∈ (Finset.univ : Finset ι).powersetCard t,
          if Disjoint A B then term A.card B.card else 0) =
        ((k - s).choose t : ℝ) * term s t := by
      intro A hA
      rw [← Finset.sum_filter, Finset.sum_congr rfl fun B hB ↦ by
        rw [(Finset.mem_powersetCard.mp hA).2,
          (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).2],
        Finset.sum_const, nsmul_eq_mul, card_disjoint_powersetCard_filter hA]
    rw [Finset.sum_congr rfl hsub, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
  rw [Finset.sum_congr rfl hcount]
  have hswap :
      (∑ s ∈ Finset.Icc 1 k, ∑ t ∈ Finset.Icc 1 k,
        (k.choose s * (k - s).choose t : ℝ) *
          (((φ : ℝ) - (r : ℝ)) * (r : ℝ) *
            SimpleGraph.somborWeight (cleanDegreeNonSelfInv k φ s) (cleanDegreeSelfInv k φ t))) =
      ∑ s ∈ Finset.Icc 1 k, ∑ t ∈ Finset.Icc 1 k,
        (k.choose s * (k - s).choose t : ℝ) *
          ((r : ℝ) * ((φ : ℝ) - (r : ℝ)) *
            SimpleGraph.somborWeight (cleanDegreeSelfInv k φ s) (cleanDegreeNonSelfInv k φ t)) :=
    by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    rw [show (k.choose t * (k - t).choose s : ℝ) = (k.choose s * (k - s).choose t : ℝ) by
      exact_mod_cast choose_mul_choose_sub_comm k t s,
      SimpleGraph.somborWeight_comm (cleanDegreeNonSelfInv k φ t) (cleanDegreeSelfInv k φ s)]
    ring
  simp_rw [term, mul_add, Finset.sum_add_distrib]
  rw [hswap]
  simp_rw [← Finset.sum_add_distrib, ← mul_add]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring

private lemma sum_inter_case_Icc {ι : Type*} [Fintype ι] [DecidableEq ι] (φ r : ℕ) :
    (∑ A : {X : Finset ι // X.Nonempty}, ∑ B : {X : Finset ι // X.Nonempty},
      if A.1 ≠ B.1 ∧ ¬ Disjoint A.1 B.1 then
        ((r : ℝ) *
          SimpleGraph.somborWeight (cleanDegreeSelfInv (Fintype.card ι) φ A.1.card)
            (cleanDegreeSelfInv (Fintype.card ι) φ B.1.card) +
         ((φ : ℝ) - (r : ℝ)) *
          SimpleGraph.somborWeight (cleanDegreeNonSelfInv (Fintype.card ι) φ A.1.card)
            (cleanDegreeNonSelfInv (Fintype.card ι) φ B.1.card))
      else 0) =
      ∑ s ∈ Finset.Icc 1 (Fintype.card ι), ∑ t ∈ Finset.Icc 1 (Fintype.card ι),
        (((Fintype.card ι).choose s * (Fintype.card ι).choose t -
          (Fintype.card ι).choose s * (Fintype.card ι - s).choose t -
          (if s = t then (Fintype.card ι).choose s else 0) : ℕ) : ℝ) *
          ((r : ℝ) *
            SimpleGraph.somborWeight (cleanDegreeSelfInv (Fintype.card ι) φ s)
              (cleanDegreeSelfInv (Fintype.card ι) φ t) +
           ((φ : ℝ) - (r : ℝ)) *
            SimpleGraph.somborWeight (cleanDegreeNonSelfInv (Fintype.card ι) φ s)
              (cleanDegreeNonSelfInv (Fintype.card ι) φ t)) := by
  let k := Fintype.card ι
  let tInter : ℕ → ℕ → ℝ := fun s t ↦
    (r : ℝ) * SimpleGraph.somborWeight (cleanDegreeSelfInv k φ s) (cleanDegreeSelfInv k φ t) +
    ((φ : ℝ) - (r : ℝ)) *
      SimpleGraph.somborWeight (cleanDegreeNonSelfInv k φ s) (cleanDegreeNonSelfInv k φ t)
  have hB (A : {X : Finset ι // X.Nonempty}) :
      (∑ B : {X : Finset ι // X.Nonempty},
        if A.1 ≠ B.1 ∧ ¬ Disjoint A.1 B.1 then tInter A.1.card B.1.card else 0) =
        ∑ t ∈ Finset.Icc 1 k, ∑ B ∈ (Finset.univ : Finset ι).powersetCard t,
          if A.1 ≠ B ∧ ¬ Disjoint A.1 B then tInter A.1.card B.card else 0 :=
    sum_nonempty_finset_eq_sum_Icc fun B ↦
      if A.1 ≠ B ∧ ¬ Disjoint A.1 B then tInter A.1.card B.card else 0
  change (∑ A : {X : Finset ι // X.Nonempty}, ∑ B : {X : Finset ι // X.Nonempty},
    if A.1 ≠ B.1 ∧ ¬ Disjoint A.1 B.1 then tInter A.1.card B.1.card else 0) = _
  simp_rw [hB]
  rw [sum_nonempty_finset_eq_sum_Icc (fun A ↦
    ∑ t ∈ Finset.Icc 1 k, ∑ B ∈ (Finset.univ : Finset ι).powersetCard t,
      if A ≠ B ∧ ¬ Disjoint A B then tInter A.card B.card else 0)]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← Finset.sum_product', ← Finset.sum_filter]
  have hhs : 1 ≤ s := (Finset.mem_Icc.mp hs).1
  have hconst :
      ∑ p ∈ (((Finset.univ : Finset ι).powersetCard s) ×ˢ
          ((Finset.univ : Finset ι).powersetCard t)).filter
          (fun p ↦ p.1 ≠ p.2 ∧ ¬ Disjoint p.1 p.2), tInter p.1.card p.2.card =
        ∑ _p ∈ (((Finset.univ : Finset ι).powersetCard s) ×ˢ
            ((Finset.univ : Finset ι).powersetCard t)).filter
            (fun p ↦ p.1 ≠ p.2 ∧ ¬ Disjoint p.1 p.2), tInter s t := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpAll := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    rw [(Finset.mem_powersetCard.mp hpAll.1).2, (Finset.mem_powersetCard.mp hpAll.2).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, card_inter_powersetCard_pairs hhs]

end PiSomborHelpers

/-! ### 2. Master Sombor Index Formula for Products of Local Rings -/

section PiSomborTheorem

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*}
  [∀ i, CommRing (R i)] [∀ i, IsLocalRing (R i)]

/-- Master Sombor index formula for `cleanGraph₂ (∀ i : ι, R i)` over a finite product of finite
local commutative rings. -/
theorem somborIndex_cleanGraph₂_pi [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] :
    (cleanGraph₂ (∀ i : ι, R i)).somborIndex =
      (∑ t ∈ Finset.Icc 1 (Fintype.card ι),
        ((Fintype.card ι).choose t : ℝ) *
          (((Fintype.card (∀ i : ι, R i)ˣ : ℝ) -
            (Fintype.card (selfInverseSet (∀ i : ι, R i)) : ℝ)) / 2) *
          Real.sqrt 2 *
          (cleanDegreeNonSelfInv (Fintype.card ι) (Fintype.card (∀ i : ι, R i)ˣ) t : ℝ)) +
      (1 / 2 : ℝ) * (∑ s ∈ Finset.Icc 1 (Fintype.card ι), ∑ t ∈ Finset.Icc 1 (Fintype.card ι),
        ((Fintype.card ι).choose s * (Fintype.card ι - s).choose t : ℝ) *
          ((Fintype.card (selfInverseSet (∀ i : ι, R i)) : ℝ) ^ 2 *
            SimpleGraph.somborWeight
              (cleanDegreeSelfInv (Fintype.card ι) (Fintype.card (∀ i : ι, R i)ˣ) s)
              (cleanDegreeSelfInv (Fintype.card ι) (Fintype.card (∀ i : ι, R i)ˣ) t) +
           2 * (Fintype.card (selfInverseSet (∀ i : ι, R i)) : ℝ) *
            ((Fintype.card (∀ i : ι, R i)ˣ : ℝ) -
              (Fintype.card (selfInverseSet (∀ i : ι, R i)) : ℝ)) *
            SimpleGraph.somborWeight
              (cleanDegreeSelfInv (Fintype.card ι) (Fintype.card (∀ i : ι, R i)ˣ) s)
              (cleanDegreeNonSelfInv (Fintype.card ι) (Fintype.card (∀ i : ι, R i)ˣ) t) +
           ((Fintype.card (∀ i : ι, R i)ˣ : ℝ) -
             (Fintype.card (selfInverseSet (∀ i : ι, R i)) : ℝ)) ^ 2 *
            SimpleGraph.somborWeight
              (cleanDegreeNonSelfInv (Fintype.card ι) (Fintype.card (∀ i : ι, R i)ˣ) s)
              (cleanDegreeNonSelfInv (Fintype.card ι) (Fintype.card (∀ i : ι, R i)ˣ) t))) +
      (1 / 2 : ℝ) * (∑ s ∈ Finset.Icc 1 (Fintype.card ι), ∑ t ∈ Finset.Icc 1 (Fintype.card ι),
        (((Fintype.card ι).choose s * (Fintype.card ι).choose t -
          (Fintype.card ι).choose s * (Fintype.card ι - s).choose t -
          (if s = t then (Fintype.card ι).choose s else 0) : ℕ) : ℝ) *
          ((Fintype.card (selfInverseSet (∀ i : ι, R i)) : ℝ) *
            SimpleGraph.somborWeight
              (cleanDegreeSelfInv (Fintype.card ι) (Fintype.card (∀ i : ι, R i)ˣ) s)
              (cleanDegreeSelfInv (Fintype.card ι) (Fintype.card (∀ i : ι, R i)ˣ) t) +
           ((Fintype.card (∀ i : ι, R i)ˣ : ℝ) -
             (Fintype.card (selfInverseSet (∀ i : ι, R i)) : ℝ)) *
            SimpleGraph.somborWeight
              (cleanDegreeNonSelfInv (Fintype.card ι) (Fintype.card (∀ i : ι, R i)ˣ) s)
              (cleanDegreeNonSelfInv (Fintype.card ι) (Fintype.card (∀ i : ι, R i)ˣ) t))) := by
  classical
  let k := Fintype.card ι
  let φ := Fintype.card (∀ i : ι, R i)ˣ
  let r := Fintype.card (selfInverseSet (∀ i : ι, R i))
  let d : ℕ → (∀ i : ι, R i)ˣ → ℕ := fun t u ↦
    if (u : ∀ i : ι, R i) ∈ selfInverseSet (∀ i : ι, R i) then
      cleanDegreeSelfInv k φ t
    else cleanDegreeNonSelfInv k φ t
  have hdeg : ∀ v : nonzeroIdempotents (∀ i : ι, R i) × (∀ i : ι, R i)ˣ,
      (cleanGraph₂ (∀ i : ι, R i)).degree v =
        d (piNonzeroIdempotentsEquivNonemptyFinset v.1).1.card v.2 :=
    fun v ↦ degree_cleanGraph₂_pi v
  rw [SimpleGraph.somborIndex_eq_degreeTopologicalIndex, SimpleGraph.degreeTopologicalIndex_def]
  let eV : (nonzeroIdempotents (∀ i : ι, R i) × (∀ i : ι, R i)ˣ) ≃
      {X : Finset ι // X.Nonempty} × (∀ i : ι, R i)ˣ :=
    Equiv.prodCongr piNonzeroIdempotentsEquivNonemptyFinset (Equiv.refl _)
  let inner : {X : Finset ι // X.Nonempty} × (∀ i : ι, R i)ˣ →
      {X : Finset ι // X.Nonempty} × (∀ i : ι, R i)ˣ → ℝ := fun p₁ p₂ ↦
    if (p₁.1.1 ≠ p₂.1.1 ∨ p₁.2 ≠ p₂.2) ∧ (Disjoint p₁.1.1 p₂.1.1 ∨ p₁.2 * p₂.2 = 1) then
      SimpleGraph.somborWeight (d p₁.1.1.card p₁.2) (d p₂.1.1.card p₂.2)
    else 0
  let block : {X : Finset ι // X.Nonempty} → {X : Finset ι // X.Nonempty} → ℝ :=
    fun A B ↦ ∑ u : (∀ i : ι, R i)ˣ, ∑ w : (∀ i : ι, R i)ˣ, inner (A, u) (B, w)
  have hsum_deg :
      (∑ v₁ : nonzeroIdempotents (∀ i : ι, R i) × (∀ i : ι, R i)ˣ,
        ∑ v₂ : nonzeroIdempotents (∀ i : ι, R i) × (∀ i : ι, R i)ˣ,
          if (cleanGraph₂ (∀ i : ι, R i)).Adj v₁ v₂ then
            SimpleGraph.somborWeight ((cleanGraph₂ (∀ i : ι, R i)).degree v₁)
              ((cleanGraph₂ (∀ i : ι, R i)).degree v₂)
          else 0) =
      ∑ A : {X : Finset ι // X.Nonempty}, ∑ B : {X : Finset ι // X.Nonempty}, block A B := by
    have hpair (v₁ v₂ : nonzeroIdempotents (∀ i : ι, R i) × (∀ i : ι, R i)ˣ) :
        (if (cleanGraph₂ (∀ i : ι, R i)).Adj v₁ v₂ then
          SimpleGraph.somborWeight ((cleanGraph₂ (∀ i : ι, R i)).degree v₁)
            ((cleanGraph₂ (∀ i : ι, R i)).degree v₂)
        else 0) = inner (eV v₁) (eV v₂) := by
      have hadj : (cleanGraph₂ (∀ i : ι, R i)).Adj v₁ v₂ ↔
          (eV v₁ ≠ eV v₂) ∧ (Disjoint (eV v₁).1.1 (eV v₂).1.1 ∨ (eV v₁).2 * (eV v₂).2 = 1) := by
        rw [cleanGraph₂_adj, pi_nonzeroIdempotents_mul_eq_zero_iff_disjoint]
        exact and_congr eV.injective.ne_iff.symm Iff.rfl
      have hne : eV v₁ ≠ eV v₂ ↔ (eV v₁).1.1 ≠ (eV v₂).1.1 ∨ (eV v₁).2 ≠ (eV v₂).2 := by
        rw [ne_eq, Prod.ext_iff, Subtype.ext_iff, not_and_or]
      simp only [inner, hadj, hne, hdeg v₁, hdeg v₂]; rfl
    calc
      (∑ v₁, ∑ v₂, _) = ∑ v₁, ∑ v₂, inner (eV v₁) (eV v₂) :=
        Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ hpair v₁ v₂
      _ = ∑ p₁, ∑ p₂, inner p₁ p₂ := by
        rw [Fintype.sum_equiv eV _ (fun p₁ ↦ ∑ p₂, inner p₁ p₂)
          (fun v₁ ↦ Fintype.sum_equiv eV _ _ (fun _ ↦ rfl))]
      _ = ∑ A, ∑ B, block A B := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun A _ ↦ ?_
        simp_rw [Fintype.sum_prod_type]; exact Finset.sum_comm
  have hblock : ∀ A B : {X : Finset ι // X.Nonempty},
      block A B =
        (if A.1 = B.1 then
          ((φ : ℝ) - (r : ℝ)) * Real.sqrt 2 * (cleanDegreeNonSelfInv k φ A.1.card : ℝ)
        else 0) +
        (if Disjoint A.1 B.1 then
          ((r : ℝ) ^ 2 * SimpleGraph.somborWeight (cleanDegreeSelfInv k φ A.1.card)
            (cleanDegreeSelfInv k φ B.1.card) +
           (r : ℝ) * ((φ : ℝ) - (r : ℝ)) *
            SimpleGraph.somborWeight (cleanDegreeSelfInv k φ A.1.card)
            (cleanDegreeNonSelfInv k φ B.1.card) +
           ((φ : ℝ) - (r : ℝ)) * (r : ℝ) *
            SimpleGraph.somborWeight (cleanDegreeNonSelfInv k φ A.1.card)
            (cleanDegreeSelfInv k φ B.1.card) +
           ((φ : ℝ) - (r : ℝ)) ^ 2 *
            SimpleGraph.somborWeight (cleanDegreeNonSelfInv k φ A.1.card)
            (cleanDegreeNonSelfInv k φ B.1.card))
        else 0) +
        (if A.1 ≠ B.1 ∧ ¬ Disjoint A.1 B.1 then
          ((r : ℝ) * SimpleGraph.somborWeight (cleanDegreeSelfInv k φ A.1.card)
            (cleanDegreeSelfInv k φ B.1.card) +
           ((φ : ℝ) - (r : ℝ)) * SimpleGraph.somborWeight (cleanDegreeNonSelfInv k φ A.1.card)
            (cleanDegreeNonSelfInv k φ B.1.card))
        else 0) := by
    intro A B
    by_cases hAB : A.1 = B.1
    · have hBne : B.1 ≠ ∅ := B.2.ne_empty
      simp only [block, inner, hAB, ↓reduceIte, hBne, ne_eq, not_true_eq_false, false_and,
        add_zero, false_or, Finset.disjoint_self_iff_empty]
      simpa [d, hAB, k, φ, r] using sum_units_eq_diag (S := ∀ i : ι, R i)
        (cleanDegreeSelfInv k φ B.1.card) (cleanDegreeNonSelfInv k φ B.1.card)
    · by_cases hdisj : Disjoint A.1 B.1
      · simp only [block, inner, hAB, ↓reduceIte, hdisj, ne_eq, not_false_eq_true,
          not_true_eq_false, and_false, zero_add, add_zero, true_or, and_self]
        simpa [d, k, φ, r] using sum_units_disj (S := ∀ i : ι, R i)
          (cleanDegreeSelfInv k φ A.1.card) (cleanDegreeNonSelfInv k φ A.1.card)
          (cleanDegreeSelfInv k φ B.1.card) (cleanDegreeNonSelfInv k φ B.1.card)
      · simp only [block, inner, hAB, ↓reduceIte, hdisj, ne_eq, not_false_eq_true, and_self,
          true_or, false_or, true_and, zero_add]
        simpa [d, k, φ, r] using sum_units_inter (S := ∀ i : ι, R i)
          (cleanDegreeSelfInv k φ A.1.card) (cleanDegreeNonSelfInv k φ A.1.card)
          (cleanDegreeSelfInv k φ B.1.card) (cleanDegreeNonSelfInv k φ B.1.card)
  rw [hsum_deg]
  simp_rw [hblock, Finset.sum_add_distrib]
  have hdiag :
      (∑ A : {X : Finset ι // X.Nonempty}, ∑ B : {X : Finset ι // X.Nonempty},
        if A.1 = B.1 then
          ((φ : ℝ) - (r : ℝ)) * Real.sqrt 2 * (cleanDegreeNonSelfInv k φ A.1.card : ℝ)
        else 0) =
      ∑ A : {X : Finset ι // X.Nonempty},
        ((φ : ℝ) - (r : ℝ)) * Real.sqrt 2 * (cleanDegreeNonSelfInv k φ A.1.card : ℝ) := by
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [Finset.sum_eq_single A
      (fun B _ hBA ↦ ite_eq_right fun (h : A.1 = B.1) ↦ hBA (Subtype.ext h.symm))
      (fun h ↦ absurd (Finset.mem_univ A) h)]
    simp
  rw [hdiag, mul_add, mul_add, sum_eq_case_Icc φ r, sum_disj_case_Icc φ r, sum_inter_case_Icc φ r]

end PiSomborTheorem

end Papers.arxiv_2505_10090
