/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanna F. de Rezende and Marc Vinyals,
   "Lifting with Colourful Sunflowers", lipics-ccc-2025-36, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2025.36. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2025_36.Defs
public import Papers.lipics_ccc_2025_36.FullRange

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lifting with Colourful Sunflowers — DAG-like Lifting Theorem

Formalizes Theorem 11 (Lifting Theorem for triangle-DAGs over arbitrary finite alphabets `Λ`) from
*Lifting with Colourful Sunflowers* by Susanna F. de Rezende and Marc Vinyals (LIPIcs CCC 2025,
`doi:10.4230/LIPIcs.CCC.2025.36`), strictly under standard Lean axioms, together with compositional
subcube-DAG builders shared with downstream modules.

## Main results

* `Papers.lipics_ccc_2025_36.theorem_11_lifting`: Theorem 11 — every triangle-DAG protocol
  solving `S ∘ Ind_m^n` has size at least `(m / (A · |Λ| · w(S) · log(m n))) ^ w(S)`.
-/

public section

namespace Papers.lipics_ccc_2025_36

/-! ### 1. Alice Subcubes, Bob Slices, and Density-Restoring Partition -/

private def aliceSubcube {n m : ℕ} (I : Finset (Fin n)) (α : I → Fin m) :
    Finset (Fin n → Fin m) :=
  Finset.univ.filter fun x ↦ ∀ i : I, x i.val = α i

private def bobSlice {n m : ℕ} {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I : Finset (Fin n)) (α : I → Fin m) (β : I → Λ) :
    Finset (Fin n → Fin m → Λ) :=
  Finset.univ.filter fun y ↦ ∀ i : I, y i.val (α i) = β i

private lemma card_aliceSubcube {n m : ℕ} (I : Finset (Fin n)) (α : I → Fin m) :
    (aliceSubcube I α).card = m ^ (n - I.card) := by
  let Target := (i : {i : Fin n // i ∉ I}) → Fin m
  let e : {x : Fin n → Fin m // ∀ i : I, x i.val = α i} ≃ Target :=
    { toFun := fun ⟨x, _⟩ ⟨i, _⟩ ↦ x i
      invFun := fun f ↦ ⟨fun i ↦ if h : i ∈ I then α ⟨i, h⟩ else f ⟨i, h⟩,
        fun ⟨i, hi⟩ ↦ by simp [hi]⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (funext fun i ↦ by
        by_cases h : i ∈ I
        · simp [h, hx ⟨i, h⟩]
        · simp [h])
      right_inv := fun f ↦ funext fun ⟨i, hi⟩ ↦ by simp [hi] }
  have h1 : (aliceSubcube I α).card = Fintype.card Target := by
    rw [aliceSubcube, ← Fintype.card_subtype]
    exact Fintype.card_congr e
  rw [h1, Fintype.card_pi]
  simp only [Fintype.card_fin, Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl,
    Fintype.card_coe]

private lemma card_bobSlice {n m : ℕ} {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I : Finset (Fin n)) (α : I → Fin m) (β : I → Λ) :
    (bobSlice I α β).card = Fintype.card Λ ^ (m * n - I.card) := by
  classical
  let P : Fin n × Fin m → Prop := fun q ↦ ∃ h : q.1 ∈ I, q.2 = α ⟨q.1, h⟩
  let Target := (q : {q : Fin n × Fin m // ¬ P q}) → Λ
  let e : {y : Fin n → Fin m → Λ // ∀ i : I, y i.val (α i) = β i} ≃ Target :=
    { toFun := fun ⟨y, _⟩ ⟨q, _⟩ ↦ y q.1 q.2
      invFun := fun f ↦
        ⟨fun i j ↦ if h : P (i, j) then β ⟨i, h.1⟩ else f ⟨(i, j), h⟩,
          fun ⟨i, hi⟩ ↦ by
            have hP : P (i, α ⟨i, hi⟩) := ⟨hi, rfl⟩
            simp [hP]⟩
      left_inv := fun ⟨y, hy⟩ ↦ Subtype.ext (funext fun i ↦ funext fun j ↦ by
        by_cases hP : P (i, j)
        · rcases hP with ⟨hi, hj⟩
          dsimp only at hi hj
          rw [hj]
          simp [show P (i, α ⟨i, hi⟩) from ⟨hi, rfl⟩, hy ⟨i, hi⟩]
        · simp [hP])
      right_inv := fun f ↦ funext fun ⟨⟨i, j⟩, hP⟩ ↦ by simp [hP] }
  have h1 : (bobSlice I α β).card = Fintype.card Target := by
    rw [bobSlice, ← Fintype.card_subtype]
    exact Fintype.card_congr e
  have hcardP : (Finset.univ.filter P).card = I.card := by
    refine Finset.card_bij (fun q _ ↦ q.1) ?_ ?_ ?_
    · intro q hq; exact (Finset.mem_filter.mp hq).2.1
    · intro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 hEq
      rcases (Finset.mem_filter.mp h1).2 with ⟨h1', h1j⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨h2', h2j⟩
      dsimp only at hEq h1' h1j h2' h2j
      subst hEq
      rw [h1j, h2j]
    · intro i hi
      exact ⟨(i, α ⟨i, hi⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hi, rfl⟩⟩, rfl⟩
  rw [h1, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_subtype, hcardP,
    Nat.mul_comm]

private lemma sum_card_bobSlice {n m : ℕ} {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I : Finset (Fin n)) (α : I → Fin m) :
    ∑ β : I → Λ, (bobSlice I α β).card = Fintype.card Λ ^ (m * n) := by
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (I → Λ)) : Set (I → Λ))
      (fun β ↦ bobSlice I α β) := by
    intro β₁ _ β₂ _ hne
    exact Finset.disjoint_left.mpr fun y h1 h2 ↦ hne <| funext fun i ↦
      ((Finset.mem_filter.mp h1).2 i).symm.trans ((Finset.mem_filter.mp h2).2 i)
  have hunion : (Finset.univ : Finset (I → Λ)).biUnion (fun β ↦ bobSlice I α β) = Finset.univ := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, bobSlice, Finset.mem_filter]
    exact ⟨fun i ↦ y i.val (α i), fun _ ↦ rfl⟩
  rw [← Finset.card_biUnion hdisj, hunion, Finset.card_univ]
  simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul]

/-- Density-restoring partition: any `U ⊆ [m]^n` with `|U| > (r / m)^w * m^n` contains a nonempty
subset `A = U ∩ aliceSubcube I α` with `|I| < w` and blockwise min-entropy `log r` on `Iᶜ`. -/
private lemma exists_max_dense_subcube {n m w : ℕ} {r : ℝ} (hm : 0 < m)
    (hr0 : 0 < r) (hrm : r < (m : ℝ))
    (U : Finset (Fin n → Fin m)) (hU : (r / (m : ℝ)) ^ w * (m : ℝ) ^ n < (U.card : ℝ)) :
    ∃ (I : Finset (Fin n)) (α : I → Fin m),
      I.card < w ∧
      (U ∩ aliceSubcube I α).Nonempty ∧
      HasBlockwiseMinEntropyOn (U ∩ aliceSubcube I α) Iᶜ r := by
  classical
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hUpos : (0 : ℝ) < U.card := lt_of_le_of_lt (by positivity) hU
  let Good : ℕ → Prop := fun k ↦
    ∃ (I : Finset (Fin n)) (α : I → Fin m),
      I.card = k ∧ (U.card : ℝ) ≤ ((U ∩ aliceSubcube I α).card : ℝ) * r ^ k
  let S : Finset ℕ := (Finset.range (n + 1)).filter Good
  have h0 : 0 ∈ S := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.succ_pos n, ∅, fun i ↦ False.elim (Finset.notMem_empty i.val i.property),
      Finset.card_empty, ?_⟩
    have huniv : aliceSubcube (m := m) (∅ : Finset (Fin n))
        (fun i ↦ False.elim (Finset.notMem_empty i.val i.property)) = Finset.univ := by
      ext x; simp [aliceSubcube]
    rw [huniv, Finset.inter_univ, pow_zero, mul_one]
  let k₀ : ℕ := S.max' ⟨0, h0⟩
  have hk₀_mem : k₀ ∈ S := Finset.max'_mem S ⟨0, h0⟩
  obtain ⟨I, α, hIcard, hIbound⟩ := (Finset.mem_filter.mp hk₀_mem).2
  let A := U ∩ aliceSubcube I α
  have hA_ne : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h0' : (A.card : ℝ) = 0 := by simp [hemp]
    rw [show U ∩ aliceSubcube I α = A from rfl, h0', zero_mul] at hIbound
    linarith
  have hIw : I.card < w := by
    have hA_le : (A.card : ℝ) ≤ (m : ℝ) ^ (n - I.card) := by
      have h1 : A.card ≤ (aliceSubcube I α).card := Finset.card_le_card Finset.inter_subset_right
      rw [card_aliceSubcube] at h1
      exact_mod_cast h1
    have hI_le_n : I.card ≤ n := (Finset.card_le_univ I).trans_eq (Fintype.card_fin n)
    have hpow : (r / (m : ℝ)) ^ w * (m : ℝ) ^ n < (r / (m : ℝ)) ^ I.card * (m : ℝ) ^ n := by
      calc (r / (m : ℝ)) ^ w * (m : ℝ) ^ n
          < (U.card : ℝ) := hU
        _ ≤ (A.card : ℝ) * r ^ I.card := by simpa [hIcard] using hIbound
        _ ≤ (m : ℝ) ^ (n - I.card) * r ^ I.card :=
            mul_le_mul_of_nonneg_right hA_le (pow_nonneg hr0.le _)
        _ = (r / (m : ℝ)) ^ I.card * (m : ℝ) ^ n := by
            rw [div_pow]
            have hsplit : (m : ℝ) ^ n = (m : ℝ) ^ I.card * (m : ℝ) ^ (n - I.card) := by
              rw [← pow_add, Nat.add_sub_of_le hI_le_n]
            rw [hsplit]
            field_simp [hm_pos.ne']
    have hlt : (r / (m : ℝ)) ^ w < (r / (m : ℝ)) ^ I.card :=
      lt_of_mul_lt_mul_right hpow (pow_nonneg hm_pos.le n)
    have hratio_pos : 0 < r / (m : ℝ) := div_pos hr0 hm_pos
    have hratio_lt1 : r / (m : ℝ) < 1 := (div_lt_one hm_pos).mpr hrm
    by_contra hge
    push Not at hge
    have : (r / (m : ℝ)) ^ I.card ≤ (r / (m : ℝ)) ^ w :=
      pow_le_pow_of_le_one hratio_pos.le hratio_lt1.le hge
    linarith
  have hME : HasBlockwiseMinEntropyOn A Iᶜ r := by
    intro J hJIc γ
    by_cases hJ0 : J = ∅
    · subst hJ0; simp
    · have hJpos : 0 < J.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hJ0)
      have hdisj : Disjoint I J := Finset.disjoint_left.mpr fun i hiI hiJ ↦
        (Finset.mem_compl.mp (hJIc hiJ)) hiI
      let IJ : Finset (Fin n) := I ∪ J
      have hIJ_card : IJ.card = I.card + J.card := Finset.card_union_of_disjoint hdisj
      let αγ : IJ → Fin m := fun i ↦
        if hi : i.val ∈ I then α ⟨i.val, hi⟩
        else γ ⟨i.val, (Finset.mem_union.mp i.property).resolve_left hi⟩
      have hflt_eq : (A.filter fun x ↦ ∀ j : J, x j.val = γ j) = U ∩ aliceSubcube IJ αγ := by
        ext x
        simp only [A, Finset.mem_filter, Finset.mem_inter, aliceSubcube, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨hxU, hxI⟩, hxJ⟩
          refine ⟨hxU, fun ⟨i, hi⟩ ↦ ?_⟩
          dsimp only [αγ]
          split_ifs with hI'
          · exact hxI ⟨i, hI'⟩
          · exact hxJ ⟨i, (Finset.mem_union.mp hi).resolve_left hI'⟩
        · rintro ⟨hxU, hxIJ⟩
          refine ⟨⟨hxU, fun ⟨i, hi⟩ ↦ ?_⟩, fun ⟨j, hj⟩ ↦ ?_⟩
          · have := hxIJ ⟨i, Finset.mem_union_left J hi⟩
            simpa [αγ, hi] using this
          · have hnj : j ∉ I := fun h ↦ Finset.disjoint_left.mp hdisj h hj
            have := hxIJ ⟨j, Finset.mem_union_right I hj⟩
            simpa [αγ, hnj] using this
      have hnot_good : ¬ Good IJ.card := by
        intro hg
        have hmemS : IJ.card ∈ S := by
          rw [Finset.mem_filter, Finset.mem_range]
          exact ⟨Nat.lt_succ_of_le ((Finset.card_le_univ IJ).trans_eq (Fintype.card_fin n)), hg⟩
        have hle := Finset.le_max' S IJ.card hmemS
        change IJ.card ≤ k₀ at hle
        omega
      have hlt_U : ((U ∩ aliceSubcube IJ αγ).card : ℝ) * r ^ IJ.card < (U.card : ℝ) := by
        by_contra hge
        push Not at hge
        exact hnot_good ⟨IJ, αγ, rfl, hge⟩
      have h1 : ((A.filter fun x ↦ ∀ j : J, x j.val = γ j).card : ℝ) * r ^ J.card * r ^ I.card <
          (A.card : ℝ) * r ^ I.card := by
        rw [hflt_eq]
        calc ((U ∩ aliceSubcube IJ αγ).card : ℝ) * r ^ J.card * r ^ I.card
            = ((U ∩ aliceSubcube IJ αγ).card : ℝ) * r ^ IJ.card := by
              rw [hIJ_card, pow_add]; ring
          _ < (U.card : ℝ) := hlt_U
          _ ≤ (A.card : ℝ) * r ^ I.card := by simpa [hIcard] using hIbound
      exact (lt_of_mul_lt_mul_right h1 (pow_nonneg hr0.le I.card)).le
  exact ⟨I, α, hIw, hA_ne, hME⟩

/-! ### 2. Full Range Lemma Restricted to Free Coordinates `Iᶜ` -/

/-- Partial assignment supported on `I` taking value `β i` at each `i ∈ I`. -/
@[expose] def partialOf {n : ℕ} {Λ : Type*} (I : Finset (Fin n)) (β : I → Λ) :
    PartialAssign n Λ :=
  fun i ↦ if h : i ∈ I then some (β ⟨i, h⟩) else none

/-- The support of `partialOf I β` is `I`. -/
theorem support_partialOf {n : ℕ} {Λ : Type*} (I : Finset (Fin n)) (β : I → Λ) :
    (partialOf I β).support = I := by
  ext i
  simp [PartialAssign.mem_support_iff, partialOf]

/-- Membership in `(partialOf I β).subcube` means agreement with `β` on `I`. -/
theorem mem_subcube_partialOf {n : ℕ} {Λ : Type*} {I : Finset (Fin n)} {β : I → Λ}
    {z : Fin n → Λ} :
    z ∈ (partialOf I β).subcube ↔ ∀ i : I, z i.val = β i := by
  simp only [PartialAssign.mem_subcube_iff, partialOf]
  constructor
  · intro h ⟨i, hi⟩; exact h i (β ⟨i, hi⟩) (by simp [hi])
  · intro h i a ha
    split_ifs at ha with hi
    injection ha with ha'; rw [← ha']; exact h ⟨i, hi⟩

/-- Full Range Lemma on the free coordinates `Iᶜ`: given `A ⊆ aliceSubcube I α` with blockwise
min-entropy `log r` on `Iᶜ` and `B ⊆ bobSlice I α β` with density `> ε` inside `bobSlice I α β`,
there exists `x ∈ A` hitting every output `z ∈ (partialOf I β).subcube` via some `y ∈ B`. -/
private lemma full_range_on_compl.{u} {n m : ℕ} {Λ : Type u} [Fintype Λ] [DecidableEq Λ]
    {K_FR : ℝ}
    (hFR : ∀ {N m' : ℕ} {Λ' : Type u} [Fintype Λ'] [DecidableEq Λ']
      (X : Finset (Fin N → Fin m')) (Y : Finset (Fin N → Fin m' → Λ')) {r' ε' : ℝ},
      X.Nonempty → HasBlockwiseMinEntropy X r' → 0 < ε' → ε' ≤ 1 / 2 →
      ε' * (Fintype.card Λ' : ℝ) ^ (m' * N) < (Y.card : ℝ) →
      K_FR * (Fintype.card Λ' : ℝ) * Real.log ((N : ℝ) / ε') ≤ r' →
      ∃ x ∈ X, ∀ γ : Fin N → Λ', ∃ y ∈ Y, indGadgetN x y = γ)
    (I : Finset (Fin n)) (α : I → Fin m) (β : I → Λ)
    (A : Finset (Fin n → Fin m)) (B : Finset (Fin n → Fin m → Λ))
    {r ε : ℝ} (hA_ne : A.Nonempty) (hA_sub : A ⊆ aliceSubcube I α)
    (hME : HasBlockwiseMinEntropyOn A Iᶜ r)
    (hB_sub : B ⊆ bobSlice I α β)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hB_large : ε * ((bobSlice I α β).card : ℝ) < (B.card : ℝ))
    (hr : ∀ N' : ℕ, N' ≤ n → K_FR * (Fintype.card Λ : ℝ) * Real.log ((N' : ℝ) / ε) ≤ r) :
    ∃ x ∈ A, ∀ z ∈ (partialOf I β).subcube, ∃ y ∈ B, indGadgetN x y = z := by
  classical
  let N' : ℕ := Iᶜ.card
  let e : Fin N' ≃ {i : Fin n // i ∈ Iᶜ} := (Fintype.equivFinOfCardEq (Fintype.card_coe Iᶜ)).symm
  -- Project `A` to `X ⊆ (Fin N' → Fin m)`.
  let projX : (Fin n → Fin m) → (Fin N' → Fin m) := fun x k ↦ x (e k).val
  have hprojX_inj : Set.InjOn projX (A : Set (Fin n → Fin m)) := by
    intro x₁ hx₁ x₂ hx₂ hEq
    have h1 := (Finset.mem_filter.mp (hA_sub hx₁)).2
    have h2 := (Finset.mem_filter.mp (hA_sub hx₂)).2
    funext i
    by_cases hi : i ∈ I
    · exact (h1 ⟨i, hi⟩).trans (h2 ⟨i, hi⟩).symm
    · have hi' : i ∈ Iᶜ := Finset.mem_compl.mpr hi
      have := congrFun hEq (e.symm ⟨i, hi'⟩)
      simpa [projX] using this
  let X : Finset (Fin N' → Fin m) := A.image projX
  have hX_ne : X.Nonempty := hA_ne.image projX
  have hX_card : X.card = A.card := Finset.card_image_of_injOn hprojX_inj
  have hX_ME : HasBlockwiseMinEntropy X r := by
    intro J _ γ
    let J' : Finset (Fin n) := J.image fun k ↦ (e k).val
    have hJ'_sub : J' ⊆ Iᶜ := by
      intro i hi
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
      exact (e k).property
    have hJ'_card : J'.card = J.card :=
      Finset.card_image_of_injective J fun k₁ k₂ h ↦ e.injective (Subtype.ext h)
    let γ' : J' → Fin m := fun ⟨i, hi⟩ ↦
      γ ⟨e.symm ⟨i, hJ'_sub hi⟩, by
        obtain ⟨k, hk, hkEq⟩ := Finset.mem_image.mp hi
        have hk' : e.symm ⟨i, hJ'_sub hi⟩ = k := by
          apply e.injective; apply Subtype.ext; simpa using hkEq.symm
        rwa [hk']⟩
    have hflt : (X.filter fun u ↦ ∀ k : J, u k.val = γ k).card =
        (A.filter fun x ↦ ∀ i : J', x i.val = γ' i).card := by
      rw [Finset.filter_image]
      rw [Finset.card_image_of_injOn (hprojX_inj.mono (Finset.filter_subset _ _))]
      congr 1
      ext x
      simp only [Finset.mem_filter]
      refine and_congr_right fun _ ↦ ⟨fun h ⟨i, hi⟩ ↦ ?_, fun h ⟨k, hk⟩ ↦ ?_⟩
      · have hkJ : e.symm ⟨i, hJ'_sub hi⟩ ∈ J := by
          obtain ⟨k, hk, hkEq⟩ := Finset.mem_image.mp hi
          have hk' : e.symm ⟨i, hJ'_sub hi⟩ = k := by
            apply e.injective; apply Subtype.ext; simpa using hkEq.symm
          rwa [hk']
        have := h ⟨e.symm ⟨i, hJ'_sub hi⟩, hkJ⟩
        simpa [projX, γ'] using this
      · have hiJ' : (e k).val ∈ J' := Finset.mem_image_of_mem _ hk
        have := h ⟨(e k).val, hiJ'⟩
        simpa [projX, γ'] using this
    rw [hflt, ← hJ'_card, hX_card]
    exact hME J' hJ'_sub γ'
  -- Decompose `bobSlice I α β` into `Dummy × (Fin N' → Fin m → Λ)` and average `B` over `Dummy`.
  let Dummy := (i : I) → {j : Fin m // j ≠ α i} → Λ
  let splitBob : (Fin n → Fin m → Λ) → Dummy × (Fin N' → Fin m → Λ) := fun y ↦
    (fun i j ↦ y i.val j.val, fun k j ↦ y (e k).val j)
  let joinBob : Dummy × (Fin N' → Fin m → Λ) → (Fin n → Fin m → Λ) := fun ⟨d, y'⟩ i j ↦
    if hi : i ∈ I then
      if hj : j = α ⟨i, hi⟩ then β ⟨i, hi⟩ else d ⟨i, hi⟩ ⟨j, hj⟩
    else y' (e.symm ⟨i, Finset.mem_compl.mpr hi⟩) j
  have hjoin_mem : ∀ p : Dummy × (Fin N' → Fin m → Λ), joinBob p ∈ bobSlice I α β := by
    intro ⟨d, y'⟩
    simp only [bobSlice, Finset.mem_filter, Finset.mem_univ, true_and, joinBob]
    intro ⟨i, hi⟩
    simp [hi]
  have hjoin_split : ∀ y ∈ bobSlice I α β, joinBob (splitBob y) = y := by
    intro y hy
    have hy' := (Finset.mem_filter.mp hy).2
    funext i j
    simp only [joinBob, splitBob]
    by_cases hi : i ∈ I
    · simp only [hi, ↓reduceDIte]
      by_cases hj : j = α ⟨i, hi⟩
      · subst hj; simp [hy' ⟨i, hi⟩]
      · simp [hj]
    · simp [hi]
  have hsplit_join : ∀ p : Dummy × (Fin N' → Fin m → Λ), splitBob (joinBob p) = p := by
    intro ⟨d, y'⟩
    apply Prod.ext
    · funext ⟨i, hi⟩ ⟨j, hj⟩
      simp [splitBob, joinBob, hi, hj]
    · funext k j
      have hne : (e k).val ∉ I := Finset.mem_compl.mp (e k).property
      simp [splitBob, joinBob, hne]
  have hcard_bob_eq : (bobSlice I α β).card = Fintype.card Dummy * Fintype.card Λ ^ (m * N') := by
    have h1 : (bobSlice I α β).card = Fintype.card (Dummy × (Fin N' → Fin m → Λ)) := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        ⟨fun ⟨y, hy⟩ ↦ splitBob y, fun p ↦ ⟨joinBob p, hjoin_mem p⟩,
          fun ⟨y, hy⟩ ↦ Subtype.ext (hjoin_split y hy), fun p ↦ hsplit_join p⟩
    rw [h1, Fintype.card_prod]
    congr 1
    simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul]
  let fiber : Dummy → Finset (Fin N' → Fin m → Λ) := fun d ↦
    Finset.univ.filter fun y' ↦ joinBob (d, y') ∈ B
  have hsum_fiber : ∑ d : Dummy, (fiber d).card = B.card := by
    have hbij : (Finset.univ.filter fun p : Dummy × (Fin N' → Fin m → Λ) ↦ joinBob p ∈ B).card =
        B.card := by
      refine Finset.card_bij (fun p _ ↦ joinBob p) ?_ ?_ ?_
      · intro p hp; exact (Finset.mem_filter.mp hp).2
      · intro p₁ _ p₂ _ hEq
        have := congrArg splitBob hEq
        simpa [hsplit_join] using this
      · intro y hy
        exact ⟨splitBob y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hjoin_split y (hB_sub hy)]; exact hy⟩, hjoin_split y (hB_sub hy)⟩
    rw [← hbij, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.card_filter]
  -- By averaging, some `d₀ : Dummy` has `|fiber d₀| > ε * |Λ|^(m * N')`.
  have hex_d : ∃ d₀ : Dummy, ε * (Fintype.card Λ : ℝ) ^ (m * N') < ((fiber d₀).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hsum_le : (B.card : ℝ) ≤ ε * ((bobSlice I α β).card : ℝ) := by
      rw [← hsum_fiber, Nat.cast_sum, hcard_bob_eq, Nat.cast_mul, Nat.cast_pow]
      calc ∑ d : Dummy, ((fiber d).card : ℝ)
          ≤ ∑ _d : Dummy, (ε * (Fintype.card Λ : ℝ) ^ (m * N')) :=
            Finset.sum_le_sum fun d _ ↦ hall d
        _ = (Fintype.card Dummy : ℝ) * (ε * (Fintype.card Λ : ℝ) ^ (m * N')) := by
            simp [Finset.sum_const]
        _ = ε * ((Fintype.card Dummy : ℝ) * (Fintype.card Λ : ℝ) ^ (m * N')) := by ring
    linarith
  obtain ⟨d₀, hd₀⟩ := hex_d
  have hN'_le : N' ≤ n := (Finset.card_le_univ Iᶜ).trans_eq (Fintype.card_fin n)
  obtain ⟨x', hx'X, hfull⟩ := hFR X (fiber d₀) hX_ne hX_ME hε0 hε1 hd₀ (hr N' hN'_le)
  obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hx'X
  refine ⟨x, hxA, fun z hz ↦ ?_⟩
  let γ : Fin N' → Λ := fun k ↦ z (e k).val
  obtain ⟨y', hy', hhit⟩ := hfull γ
  refine ⟨joinBob (d₀, y'), (Finset.mem_filter.mp hy').2, ?_⟩
  funext i
  by_cases hi : i ∈ I
  · have hxi : x i = α ⟨i, hi⟩ := (Finset.mem_filter.mp (hA_sub hxA)).2 ⟨i, hi⟩
    have hzi : z i = β ⟨i, hi⟩ := mem_subcube_partialOf.mp hz ⟨i, hi⟩
    simp [indGadgetN_coord, joinBob, hi, hxi, hzi]
  · have hi' : i ∈ Iᶜ := Finset.mem_compl.mpr hi
    have hEq := congrFun hhit (e.symm ⟨i, hi'⟩)
    simpa [indGadgetN_coord, joinBob, hi, projX, γ] using hEq

/-! ### 3. Compositional Subcube-DAG Builders -/

/-- Existence of a `SubcubeDAG` of width at most `w` rooted at `ρ` solving `S`. -/
@[expose] def HasSubcubeDAGFrom {n : ℕ} {Λ Z : Type*} [Fintype Λ]
    (w : ℕ) (S : QueryRel n Λ Z) (ρ : PartialAssign n Λ) : Prop :=
  ∃ (size : ℕ) (hpos : 0 < size) (assign : Fin size → PartialAssign n Λ)
    (isLeaf : Fin size → Bool) (label : Fin size → Z)
    (children : (v : Fin size) → Finset (Fin v.val)),
    assign ⟨size - 1, Nat.sub_lt hpos Nat.one_pos⟩ = ρ ∧
    (∀ v, (assign v).width ≤ w) ∧
    (∀ v, isLeaf v = false → (children v).card ≤ Fintype.card Λ) ∧
    (∀ v, isLeaf v = false →
      (assign v).subcube ⊆ ⋃ u ∈ children v,
        (assign ⟨u.val, lt_trans u.isLt v.isLt⟩).subcube) ∧
    (∀ v, isLeaf v = true → ∀ z ∈ (assign v).subcube, S z (label v))

/-- A single-node leaf subcube-DAG rooted at `ρ` with answer `z₀`. -/
theorem hasSubcubeDAGFrom_leaf {n : ℕ} {Λ Z : Type*} [Fintype Λ]
    {w : ℕ} {S : QueryRel n Λ Z} {ρ : PartialAssign n Λ}
    (hw : ρ.width ≤ w) (z₀ : Z) (hsol : ∀ x ∈ ρ.subcube, S x z₀) :
    HasSubcubeDAGFrom w S ρ := by
  refine ⟨1, Nat.one_pos, fun _ ↦ ρ, fun _ ↦ true, fun _ ↦ z₀, fun _ ↦ ∅,
    rfl, fun _ ↦ hw, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h, fun _ _ x hx ↦ hsol x hx⟩

private lemma hasSubcubeDAGFrom_forget {n : ℕ} {Λ Z : Type*} [Fintype Λ]
    (hΛ : 1 ≤ Fintype.card Λ) {w : ℕ} {S : QueryRel n Λ Z} {ρ ρ' : PartialAssign n Λ}
    (hw : ρ.width ≤ w) (hsub : ρ.subcube ⊆ ρ'.subcube) (hD' : HasSubcubeDAGFrom w S ρ') :
    HasSubcubeDAGFrom w S ρ := by
  rcases hD' with ⟨s, hs, assign, isLeaf, label, children, hroot, hwidth, hfan, hcov, hleaf⟩
  let assign' : Fin (s + 1) → PartialAssign n Λ := Fin.lastCases ρ assign
  let isLeaf' : Fin (s + 1) → Bool := Fin.lastCases false isLeaf
  let label' : Fin (s + 1) → Z := Fin.lastCases (label ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩) label
  let children' : (v : Fin (s + 1)) → Finset (Fin v.val) := fun v ↦
    if hv : v.val < s then children ⟨v.val, hv⟩
    else {⟨s - 1, by omega⟩}
  refine ⟨s + 1, Nat.succ_pos s, assign', isLeaf', label', children', ?_, ?_, ?_, ?_, ?_⟩
  · change assign' (Fin.last s) = ρ; simp [assign']
  · intro v
    refine Fin.lastCases ?_ (fun u ↦ ?_) v
    · simpa [assign'] using hw
    · simpa [assign'] using hwidth u
  · intro v
    refine Fin.lastCases ?_ (fun u ↦ ?_) v
    · intro _; simp only [children', Fin.val_last, lt_self_iff_false, ↓reduceDIte,
        Finset.card_singleton]; exact hΛ
    · intro hv
      simp only [isLeaf', Fin.lastCases_castSucc] at hv
      simp only [children', Fin.val_castSucc, u.isLt, ↓reduceDIte]
      exact hfan u hv
  · intro v
    refine Fin.lastCases ?_ (fun u ↦ ?_) v
    · intro _ z hz
      simp only [assign', Fin.lastCases_last] at hz
      simp only [Set.mem_iUnion, exists_prop]
      refine ⟨⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩, ?_, ?_⟩
      · simp [children']
      · have hlast_eq : (⟨s - 1, lt_trans (Nat.sub_lt hs Nat.one_pos) (Fin.last s).isLt⟩ :
            Fin (s + 1)) = (⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ : Fin s).castSucc := Fin.ext rfl
        rw [hlast_eq]
        simp only [assign', Fin.lastCases_castSucc, hroot]
        exact hsub hz
    · intro hv
      simp only [isLeaf', Fin.lastCases_castSucc] at hv
      simp only [assign', Fin.lastCases_castSucc]
      refine (hcov u hv).trans fun z hz ↦ ?_
      simp only [Set.mem_iUnion, exists_prop] at hz ⊢
      obtain ⟨w₀, hw₀, hzw₀⟩ := hz
      refine ⟨w₀, ?_, ?_⟩
      · simp only [children', Fin.val_castSucc, u.isLt, ↓reduceDIte]; exact hw₀
      · have hw₀_eq : (⟨w₀.val, lt_trans w₀.isLt u.castSucc.isLt⟩ : Fin (s + 1)) =
            (⟨w₀.val, lt_trans w₀.isLt u.isLt⟩ : Fin s).castSucc := Fin.ext rfl
        rw [hw₀_eq]
        simpa only [assign', Fin.lastCases_castSucc] using hzw₀
  · intro v
    refine Fin.lastCases ?_ (fun u ↦ ?_) v
    · intro hv; simp [isLeaf'] at hv
    · intro hv z hz
      simp only [isLeaf', assign', label', Fin.lastCases_castSucc] at hv hz ⊢
      exact hleaf u hv z hz

/-- Disjoint-union builder for querying a single coordinate `i₀ : Fin n` over all `a : Λ`. -/
private lemma hasSubcubeDAGFrom_query {n : ℕ} {Λ Z : Type*} [Fintype Λ]
    {w : ℕ} {S : QueryRel n Λ Z} {ρ : PartialAssign n Λ} (hw : ρ.width ≤ w)
    (i₀ : Fin n) (hΛ : Nonempty Λ)
    (hbranches : ∀ a : Λ, HasSubcubeDAGFrom w S (Function.update ρ i₀ (some a))) :
    HasSubcubeDAGFrom w S ρ := by
  classical
  let k := Fintype.card Λ
  have hkpos : 0 < k := Fintype.card_pos_iff.mpr hΛ
  let e : Fin k ≃ Λ := (Fintype.equivFin Λ).symm
  -- Choose a DAG for each branch `b : Fin k`.
  let sz : Fin k → ℕ := fun b ↦ (hbranches (e b)).choose
  have hsz_pos : ∀ b, 0 < sz b := fun b ↦ (hbranches (e b)).choose_spec.choose
  let assignB : (b : Fin k) → Fin (sz b) → PartialAssign n Λ :=
    fun b ↦ (hbranches (e b)).choose_spec.choose_spec.choose
  let isLeafB : (b : Fin k) → Fin (sz b) → Bool :=
    fun b ↦ (hbranches (e b)).choose_spec.choose_spec.choose_spec.choose
  let labelB : (b : Fin k) → Fin (sz b) → Z :=
    fun b ↦ (hbranches (e b)).choose_spec.choose_spec.choose_spec.choose_spec.choose
  let childB : (b : Fin k) → (v : Fin (sz b)) → Finset (Fin v.val) :=
    fun b ↦ (hbranches (e b)).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hspec : ∀ b,
      assignB b ⟨sz b - 1, Nat.sub_lt (hsz_pos b) Nat.one_pos⟩ = Function.update ρ i₀ (some (e b)) ∧
      (∀ v, (assignB b v).width ≤ w) ∧
      (∀ v, isLeafB b v = false → (childB b v).card ≤ Fintype.card Λ) ∧
      (∀ v, isLeafB b v = false →
        (assignB b v).subcube ⊆ ⋃ u ∈ childB b v,
          (assignB b ⟨u.val, lt_trans u.isLt v.isLt⟩).subcube) ∧
      (∀ v, isLeafB b v = true → ∀ z ∈ (assignB b v).subcube, S z (labelB b v)) :=
    fun b ↦
      (hbranches (e b)).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  -- Prefix sums `off b = ∑_{c < b} sz c`.
  let off : ℕ → ℕ := fun j ↦ ∑ c ∈ Finset.univ.filter (fun c : Fin k ↦ c.val < j), sz c
  have hoff_step : ∀ b : Fin k, off (b.val + 1) = off b.val + sz b := by
    intro b
    have hflt : (Finset.univ.filter fun c : Fin k ↦ c.val < b.val + 1) =
        insert b (Finset.univ.filter fun c : Fin k ↦ c.val < b.val) := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    dsimp only [off]
    rw [hflt, Finset.sum_insert]
    · ring
    · simp
  have hoff_mono : ∀ {a b : ℕ}, a ≤ b → off a ≤ off b := by
    intro a b hab
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Nat.zero_le _)
    intro c hc
    rw [Finset.mem_filter] at hc ⊢
    exact ⟨Finset.mem_univ _, lt_of_lt_of_le hc.2 hab⟩
  let tot : ℕ := off k
  -- Locate the unique `(b, u)` for any `idx < tot`.
  have hlocate : ∀ idx < tot, ∃ (b : Fin k) (u : Fin (sz b)), off b.val + u.val = idx := by
    intro idx hidx
    let T := Finset.univ.filter fun b : Fin k ↦ off b.val ≤ idx
    have h0 : ⟨0, hkpos⟩ ∈ T := by simp [T, off]
    let b := T.max' ⟨⟨0, hkpos⟩, h0⟩
    have hbT : b ∈ T := Finset.max'_mem T ⟨⟨0, hkpos⟩, h0⟩
    have hle : off b.val ≤ idx := (Finset.mem_filter.mp hbT).2
    have hlt : idx < off (b.val + 1) := by
      by_cases hlast : b.val + 1 = k
      · rwa [hlast]
      · have hb1 : (⟨b.val + 1, by omega⟩ : Fin k) ∉ T := by
          intro hmem
          have := Finset.le_max' T ⟨b.val + 1, by omega⟩ hmem
          change b.val + 1 ≤ b.val at this; omega
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hb1
        exact hb1
    rw [hoff_step b] at hlt
    have hlt' : idx - off b.val < sz b := Nat.sub_lt_left_of_lt_add hle hlt
    exact ⟨b, ⟨idx - off b.val, hlt'⟩, Nat.add_sub_of_le hle⟩
  have hlocate_unique : ∀ (b₁ b₂ : Fin k) (u₁ : Fin (sz b₁)) (u₂ : Fin (sz b₂)),
      off b₁.val + u₁.val = off b₂.val + u₂.val → b₁ = b₂ := by
    intro b₁ b₂ u₁ u₂ hEq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have h1 : off (b₁.val + 1) ≤ off b₂.val := hoff_mono hlt
      rw [hoff_step] at h1; omega
    · have h1 : off (b₂.val + 1) ≤ off b₁.val := hoff_mono hgt
      rw [hoff_step] at h1; omega
  let decB : (v : Fin (tot + 1)) → v.val < tot → Fin k := fun v hv ↦ (hlocate v.val hv).choose
  let decU : (v : Fin (tot + 1)) → (hv : v.val < tot) → Fin (sz (decB v hv)) :=
    fun v hv ↦ (hlocate v.val hv).choose_spec.choose
  have hdec_eq : ∀ (v : Fin (tot + 1)) (hv : v.val < tot),
      off (decB v hv).val + (decU v hv).val = v.val :=
    fun v hv ↦ (hlocate v.val hv).choose_spec.choose_spec
  have hdec_at : ∀ (b : Fin k) (u : Fin (sz b)),
      let idx : ℕ := off b.val + u.val
      have hlt : idx < tot := by
        have := hoff_mono (Nat.succ_le_of_lt b.isLt)
        rw [hoff_step] at this; omega
      let v : Fin (tot + 1) := ⟨idx, by omega⟩
      ∃ (heq : decB v hlt = b), heq ▸ decU v hlt = u := by
    intro b u idx hlt v
    have hEq := hdec_eq v hlt
    have hb : decB v hlt = b := hlocate_unique (decB v hlt) b (decU v hlt) u hEq
    refine ⟨hb, ?_⟩
    have hval_cast : ∀ {b₁ b₂ : Fin k} (h : b₁ = b₂) (u₁ : Fin (sz b₁)),
        off b₁.val + u₁.val = off b₂.val + (h ▸ u₁ : Fin (sz b₂)).val := by
      intro _ _ rfl _; rfl
    rw [hval_cast hb] at hEq
    exact Fin.ext (Nat.add_left_cancel hEq)
  have hassign_congr : ∀ {b₁ b₂ : Fin k} (h : b₁ = b₂) (u₁ : Fin (sz b₁)) (u₂ : Fin (sz b₂)),
      h ▸ u₁ = u₂ → assignB b₁ u₁ = assignB b₂ u₂ := by
    intro _ _ rfl _ _ hu; exact congrArg (assignB _) hu
  let defaultZ : Z := labelB ⟨0, hkpos⟩ ⟨0, hsz_pos ⟨0, hkpos⟩⟩
  let assign' : Fin (tot + 1) → PartialAssign n Λ := fun v ↦
    if hv : v.val < tot then assignB (decB v hv) (decU v hv) else ρ
  let isLeaf' : Fin (tot + 1) → Bool := fun v ↦
    if hv : v.val < tot then isLeafB (decB v hv) (decU v hv) else false
  let label' : Fin (tot + 1) → Z := fun v ↦
    if hv : v.val < tot then labelB (decB v hv) (decU v hv) else defaultZ
  let children' : (v : Fin (tot + 1)) → Finset (Fin v.val) := fun v ↦
    if hv : v.val < tot then
      (childB (decB v hv) (decU v hv)).image fun u ↦
        ⟨off (decB v hv).val + u.val, by have := hdec_eq v hv; have := u.isLt; omega⟩
    else
      Finset.univ.image fun b : Fin k ↦
        ⟨off b.val + (sz b - 1), by
          have := hoff_mono (Nat.succ_le_of_lt b.isLt)
          rw [hoff_step] at this
          have := hsz_pos b
          omega⟩
  refine ⟨tot + 1, Nat.succ_pos tot, assign', isLeaf', label', children', ?_, ?_, ?_, ?_, ?_⟩
  · simp [assign']
  · intro v
    by_cases hv : v.val < tot
    · simp only [assign', hv, ↓reduceDIte]; exact (hspec (decB v hv)).2.1 (decU v hv)
    · simp only [assign', hv, ↓reduceDIte]; exact hw
  · intro v hlv
    by_cases hv : v.val < tot
    · simp only [isLeaf', hv, ↓reduceDIte] at hlv
      simp only [children', hv, ↓reduceDIte]
      exact Finset.card_image_le.trans ((hspec (decB v hv)).2.2.1 (decU v hv) hlv)
    · simp only [children', hv, ↓reduceDIte]
      exact Finset.card_image_le.trans (by simp [k])
  · intro v hlv z hz
    by_cases hv : v.val < tot
    · simp only [isLeaf', hv, ↓reduceDIte] at hlv
      simp only [assign', hv, ↓reduceDIte] at hz
      have hcov := (hspec (decB v hv)).2.2.2.1 (decU v hv) hlv hz
      simp only [Set.mem_iUnion, exists_prop] at hcov ⊢
      obtain ⟨u, hu, hzu⟩ := hcov
      let b := decB v hv
      let u' : Fin (sz b) := ⟨u.val, lt_trans u.isLt (decU v hv).isLt⟩
      have hlt_u : off b.val + u.val < v.val := by
        have h1 := hdec_eq v hv; have h2 := u.isLt; dsimp only [b]; omega
      refine ⟨⟨off b.val + u.val, hlt_u⟩, ?_, ?_⟩
      · simp only [children', hv, ↓reduceDIte, Finset.mem_image]
        exact ⟨u, hu, rfl⟩
      · have hlt_tot : off b.val + u.val < tot := lt_trans hlt_u hv
        simp only [assign', hlt_tot, ↓reduceDIte]
        obtain ⟨heq, hu_eq⟩ := hdec_at b u'
        have hEqAssign : assignB (decB ⟨off b.val + u.val, lt_trans hlt_u v.isLt⟩ hlt_tot)
            (decU ⟨off b.val + u.val, lt_trans hlt_u v.isLt⟩ hlt_tot) = assignB b u' :=
          hassign_congr heq _ _ hu_eq
        rwa [hEqAssign]
    · -- Root node: `z ∈ ρ.subcube` is covered by branch `b = e.symm (z i₀)`.
      simp only [assign', hv, ↓reduceDIte] at hz
      let b : Fin k := e.symm (z i₀)
      let u' : Fin (sz b) := ⟨sz b - 1, Nat.sub_lt (hsz_pos b) Nat.one_pos⟩
      have hlt_tot : off b.val + u'.val < tot := by
        have := hoff_mono (Nat.succ_le_of_lt b.isLt)
        rw [hoff_step] at this
        have := hsz_pos b
        dsimp only [u']; omega
      have hlt_v : off b.val + u'.val < v.val := by omega
      simp only [Set.mem_iUnion, exists_prop]
      refine ⟨⟨off b.val + u'.val, hlt_v⟩, ?_, ?_⟩
      · simp only [children', hv, ↓reduceDIte, Finset.mem_image]
        exact ⟨b, Finset.mem_univ b, rfl⟩
      · simp only [assign', hlt_tot, ↓reduceDIte]
        obtain ⟨heq, hu_eq⟩ := hdec_at b u'
        have hEqAssign : assignB (decB ⟨off b.val + u'.val, lt_trans hlt_v v.isLt⟩ hlt_tot)
            (decU ⟨off b.val + u'.val, lt_trans hlt_v v.isLt⟩ hlt_tot) = assignB b u' :=
          hassign_congr heq _ _ hu_eq
        rw [hEqAssign, (hspec b).1]
        intro i a ha
        by_cases hi : i = i₀
        · subst hi
          simp only [Function.update_self, Option.some.injEq] at ha
          rw [← ha, Equiv.apply_symm_apply]
        · simp only [Function.update_of_ne hi] at ha
          exact hz i a ha
  · intro v hlv z hz
    by_cases hv : v.val < tot
    · simp only [isLeaf', assign', label', hv, ↓reduceDIte] at hlv hz ⊢
      exact (hspec (decB v hv)).2.2.2.2 (decU v hv) hlv z hz
    · simp [isLeaf', hv] at hlv

/-- Combined transition: from `ρ` (width `≤ w`) to all `ρ'` supported on `I'` (`|I'| ≤ w`)
agreeing with `ρ` on `ρ.support ∩ I'`, never exceeding width `w`. -/
theorem hasSubcubeDAGFrom_transition {n : ℕ} {Λ Z : Type*} [Fintype Λ]
    (hΛ : Nonempty Λ) {w : ℕ} {S : QueryRel n Λ Z} {ρ : PartialAssign n Λ}
    (hw : ρ.width ≤ w) (I' : Finset (Fin n)) (hI'w : I'.card ≤ w)
    (hnext : ∀ β' : I' → Λ,
      (∀ i (hi : i ∈ I'), ∀ a, ρ i = some a → β' ⟨i, hi⟩ = a) →
      HasSubcubeDAGFrom w S (partialOf I' β')) :
    HasSubcubeDAGFrom w S ρ := by
  classical
  -- Step 1: Forget `ρ.support \ I'`, landing at `ρ₀` restricted to `ρ.support ∩ I'`.
  let ρ₀ : PartialAssign n Λ := fun i ↦ if i ∈ I' then ρ i else none
  have hsub0 : ρ.subcube ⊆ ρ₀.subcube := by
    intro z hz i a ha
    dsimp only [ρ₀] at ha
    split_ifs at ha with hi
    exact hz i a ha
  refine hasSubcubeDAGFrom_forget (Fintype.card_pos_iff.mpr hΛ) hw hsub0 ?_
  -- Step 2: Induct on the number of missing coordinates `|(I' \ ρ₀.support)|`.
  have hgen : ∀ (d : ℕ) (σ : PartialAssign n Λ),
      σ.support ⊆ I' →
      (∀ i a, ρ₀ i = some a → σ i = some a) →
      (∀ i a, σ i = some a → ∀ b, ρ i = some b → a = b) →
      (I' \ σ.support).card = d →
      HasSubcubeDAGFrom w S σ := by
    intro d
    induction d with
    | zero =>
      intro σ hsubI _ hcompat hcard0
      have hsup_eq : σ.support = I' := by
        have hsd : I' \ σ.support = ∅ := Finset.card_eq_zero.mp hcard0
        exact Finset.Subset.antisymm hsubI (Finset.sdiff_eq_empty_iff_subset.mp hsd)
      let β' : I' → Λ := fun ⟨i, hi⟩ ↦
        (σ i).get (by
          have : i ∈ σ.support := hsup_eq ▸ hi
          exact (Finset.mem_filter.mp this).2)
      have hσ_eq : σ = partialOf I' β' := by
        funext i
        by_cases hi : i ∈ I'
        · simp only [partialOf, hi, ↓reduceDIte, β', Option.some_get]
        · have hns : i ∉ σ.support := fun h ↦ hi (hsubI h)
          rw [PartialAssign.notMem_support_iff] at hns
          simp [partialOf, hi, hns]
      rw [hσ_eq]
      refine hnext β' fun i hi a ha ↦ ?_
      have hget : σ i = some (β' ⟨i, hi⟩) := by
        have := congrFun hσ_eq i
        simpa [partialOf, hi] using this
      exact hcompat i (β' ⟨i, hi⟩) hget a ha
    | succ d ih =>
      intro σ hsubI hρ₀ hcompat hcard
      have hne : (I' \ σ.support).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨i₀, hi₀⟩ := hne
      rw [Finset.mem_sdiff] at hi₀
      have hσw : σ.width ≤ w := (Finset.card_le_card hsubI).trans hI'w
      have hρ_i0 : ρ i₀ = none := by
        cases hval : ρ i₀ with
        | none => rfl
        | some b =>
          exfalso
          have hσb : σ i₀ = some b := hρ₀ i₀ b (by simp [ρ₀, hi₀.1, hval])
          exact hi₀.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hσb]⟩)
      refine hasSubcubeDAGFrom_query hσw i₀ hΛ fun a ↦ ?_
      let σ' : PartialAssign n Λ := Function.update σ i₀ (some a)
      have hsup' : σ'.support = insert i₀ σ.support := by
        ext i
        simp only [PartialAssign.mem_support_iff, Finset.mem_insert, σ']
        by_cases hi : i = i₀
        · subst hi; simp
        · simp [hi]
      have hsubI' : σ'.support ⊆ I' := by
        rw [hsup']; exact Finset.insert_subset hi₀.1 hsubI
      have hρ₀' : ∀ i c, ρ₀ i = some c → σ' i = some c := by
        intro i c hc
        by_cases hi : i = i₀
        · subst hi; simp [ρ₀, hi₀.1, hρ_i0] at hc
        · rw [show σ' i = σ i from Function.update_of_ne hi _ _]
          exact hρ₀ i c hc
      have hcompat' : ∀ i c, σ' i = some c → ∀ b, ρ i = some b → c = b := by
        intro i c hc b hb
        by_cases hi : i = i₀
        · subst hi; rw [hρ_i0] at hb; cases hb
        · rw [show σ' i = σ i from Function.update_of_ne hi _ _] at hc
          exact hcompat i c hc b hb
      have hcard' : (I' \ σ'.support).card = d := by
        have heq : I' \ σ'.support = (I' \ σ.support).erase i₀ := by
          rw [hsup']
          ext i
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          tauto
        rw [heq, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr hi₀), hcard]
        omega
      exact ih σ' hsubI' hρ₀' hcompat' hcard'
  have hsub0I : ρ₀.support ⊆ I' := by
    intro i hi
    by_contra hni
    simp only [PartialAssign.mem_support_iff, ρ₀, hni, ↓reduceIte, Option.isSome_none] at hi
    cases hi
  refine hgen (I' \ ρ₀.support).card ρ₀ hsub0I (fun _ _ h ↦ h) ?_ rfl
  intro i a ha b hb
  dsimp only [ρ₀] at ha
  split_ifs at ha with hi
  rw [ha] at hb; exact Option.some.inj hb

/-! ### 4. Theorem 11 (Lifting Theorem) via Bottom-Up Error Elimination and Simulation -/

/-- Convert `HasSubcubeDAGFrom w S (fun _ ↦ none)` into a concrete `SubcubeDAG` of width `≤ w`. -/
theorem hasSubcubeDAG_of_from_none {n : ℕ} {Λ Z : Type*} [Fintype Λ]
    {w : ℕ} {S : QueryRel n Λ Z}
    (h : HasSubcubeDAGFrom w S (fun _ ↦ none)) :
    ∃ D : SubcubeDAG n Λ Z, D.Solves S ∧ D.width ≤ w := by
  rcases h with ⟨sz, hpos, assign, isLeaf, label, children, hroot, hwidth, hfan, hcov, hleaf⟩
  refine ⟨⟨sz, hpos, assign, isLeaf, label, children, hroot, hfan, hcov⟩, hleaf, ?_⟩
  exact Finset.sup_le fun v _ ↦ hwidth v

private lemma theorem_11_lifting_aux.{u, v} {K_FR : ℝ} (hK_FR_pos : 0 < K_FR)
    (hFR : ∀ {N m' : ℕ} {Λ' : Type u} [Fintype Λ'] [DecidableEq Λ']
      (X : Finset (Fin N → Fin m')) (Y : Finset (Fin N → Fin m' → Λ')) {r' ε' : ℝ},
      X.Nonempty → HasBlockwiseMinEntropy X r' → 0 < ε' → ε' ≤ 1 / 2 →
      ε' * (Fintype.card Λ' : ℝ) ^ (m' * N) < (Y.card : ℝ) →
      K_FR * (Fintype.card Λ' : ℝ) * Real.log ((N : ℝ) / ε') ≤ r' →
      ∃ x ∈ X, ∀ γ : Fin N → Λ', ∃ y ∈ Y, indGadgetN x y = γ)
    {n m : ℕ} {Λ : Type u} {Z : Type v} [Fintype Λ]
    (hΛ : Nonempty Λ) (S : QueryRel n Λ Z)
    (D : TriangleDAG (Fin n → Fin m) (Fin n → Fin m → Λ) Z)
    (hD : D.Solves (composeInd S)) :
    ((m : ℝ) / (max (28 * K_FR) 8 * (Fintype.card Λ : ℝ) * (relWidth S : ℝ) *
      Real.log ((m * n : ℕ) : ℝ))) ^ (relWidth S) ≤ (D.size : ℝ) := by
  classical
  set w : ℕ := relWidth S
  set A_const : ℝ := max (28 * K_FR) 8
  set B : ℝ := A_const / 2
  have hDpos : (1 : ℝ) ≤ (D.size : ℝ) := by exact_mod_cast D.size_pos
  by_cases hw0 : w = 0
  · rw [hw0, pow_zero]; exact hDpos
  have hw1 : 1 ≤ w := Nat.one_le_iff_ne_zero.mpr hw0
  by_cases hmn1 : m * n ≤ 1
  · have hlog0 : Real.log ((m * n : ℕ) : ℝ) = 0 := by
      have hmn_cases : m * n = 0 ∨ m * n = 1 := by omega
      rcases hmn_cases with h | h <;> simp [h]
    rw [hlog0, mul_zero, div_zero, zero_pow hw0]
    exact le_trans (by norm_num) hDpos
  have hmn2 : 2 ≤ m * n := by omega
  have hm1 : 1 ≤ m := by
    by_contra hm0; have : m = 0 := by omega
    subst this; simp at hmn2
  have hn1 : 1 ≤ n := by
    by_contra hn0; have : n = 0 := by omega
    subst this; simp at hmn2
  have hΛpos : 1 ≤ Fintype.card Λ := Fintype.card_pos_iff.mpr hΛ
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at h; linarith
  have hlog_mn_ge : (1 / 2 : ℝ) ≤ Real.log ((m * n : ℕ) : ℝ) := by
    have h2le : (2 : ℝ) ≤ ((m * n : ℕ) : ℝ) := by exact_mod_cast hmn2
    exact hlog2_ge.trans (Real.log_le_log (by norm_num) h2le)
  -- Suppose for contradiction that `D.size` is strictly smaller than the target bound.
  by_contra hsmall
  push Not at hsmall
  set r : ℝ := B * (Fintype.card Λ : ℝ) * (w : ℝ) * Real.log ((m * n : ℕ) : ℝ)
  have h2r_eq : 2 * r = A_const * (Fintype.card Λ : ℝ) * (w : ℝ) *
      Real.log ((m * n : ℕ) : ℝ) := by dsimp only [r, B]; ring
  have hB4 : (4 : ℝ) ≤ B := by
    dsimp only [B, A_const]
    have : (8 : ℝ) ≤ max (28 * K_FR) 8 := le_max_right _ _
    linarith
  have hB14 : 14 * K_FR ≤ B := by
    dsimp only [B, A_const]
    have : 28 * K_FR ≤ max (28 * K_FR) 8 := le_max_left _ _
    linarith
  have hr_ge2 : (2 : ℝ) ≤ r := by
    have h1 : (1 : ℝ) ≤ (Fintype.card Λ : ℝ) := by exact_mod_cast hΛpos
    have h2 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw1
    have h3 : (4 : ℝ) * 1 * 1 * (1 / 2 : ℝ) ≤ r := by
      dsimp only [r]
      gcongr
    linarith
  have hr_pos : 0 < r := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hsmall' : (D.size : ℝ) < ((m : ℝ) / (2 * r)) ^ w := by rwa [← h2r_eq] at hsmall
  have h2r_lt_m : 2 * r < (m : ℝ) := by
    by_contra hge
    push Not at hge
    have hle1 : (m : ℝ) / (2 * r) ≤ 1 := (div_le_one (by linarith)).mpr hge
    have hpow1 : ((m : ℝ) / (2 * r)) ^ w ≤ 1 := pow_le_one₀ (by positivity) hle1
    linarith
  have hrm : r < (m : ℝ) := by linarith
  have hD_lt_mn : (D.size : ℝ) < ((m * n : ℕ) : ℝ) ^ w := by
    have h1 : (m : ℝ) / (2 * r) ≤ (m : ℝ) :=
      div_le_self hm_pos.le (by linarith)
    have h2 : (m : ℝ) ≤ ((m * n : ℕ) : ℝ) := by
      have : m ≤ m * n := Nat.le_mul_of_pos_right m (by omega)
      exact_mod_cast this
    calc (D.size : ℝ) < ((m : ℝ) / (2 * r)) ^ w := hsmall'
      _ ≤ ((m * n : ℕ) : ℝ) ^ w := pow_le_pow_left₀ (by positivity) (h1.trans h2) w
  have hD_row_frac : (D.size : ℝ) * (r / (m : ℝ)) ^ w < 1 / 2 := by
    have hprod : ((m : ℝ) / (2 * r)) ^ w * (r / (m : ℝ)) ^ w = (1 / 2 : ℝ) ^ w := by
      rw [← mul_pow]
      congr 1
      field_simp [hm_pos.ne', hr_pos.ne']
    have hlt := mul_lt_mul_of_pos_right hsmall' (pow_pos (div_pos hr_pos hm_pos) w)
    rw [hprod] at hlt
    have hhalf : (1 / 2 : ℝ) ^ w ≤ 1 / 2 := by
      calc (1 / 2 : ℝ) ^ w ≤ (1 / 2 : ℝ) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hw1
        _ = 1 / 2 := pow_one _
    linarith
  set ε : ℝ := 1 / (4 * ((m * n : ℕ) : ℝ) ^ (3 * w))
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 4 := by
    dsimp only [ε]
    have h1 : (1 : ℝ) ≤ ((m * n : ℕ) : ℝ) ^ (3 * w) :=
      one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ m * n))
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hD_col_frac : (D.size : ℝ) * (ε * ((m * n : ℕ) : ℝ) ^ (2 * w)) < 1 / 4 := by
    have hlt :=
      mul_lt_mul_of_pos_right hD_lt_mn (by positivity : 0 < ε * ((m * n : ℕ) : ℝ) ^ (2 * w))
    refine hlt.trans_eq ?_
    dsimp only [ε]
    have hpow : ((m * n : ℕ) : ℝ) ^ w * ((m * n : ℕ) : ℝ) ^ (2 * w) =
        ((m * n : ℕ) : ℝ) ^ (3 * w) := by
      rw [← pow_add]; congr 1; omega
    have hmn_ne : ((m * n : ℕ) : ℝ) ^ (3 * w) ≠ 0 := by positivity
    calc ((m * n : ℕ) : ℝ) ^ w * (1 / (4 * ((m * n : ℕ) : ℝ) ^ (3 * w)) *
            ((m * n : ℕ) : ℝ) ^ (2 * w))
        = (((m * n : ℕ) : ℝ) ^ w * ((m * n : ℕ) : ℝ) ^ (2 * w)) /
            (4 * ((m * n : ℕ) : ℝ) ^ (3 * w)) := by ring
      _ = ((m * n : ℕ) : ℝ) ^ (3 * w) / (4 * ((m * n : ℕ) : ℝ) ^ (3 * w)) := by rw [hpow]
      _ = 1 / 4 := by field_simp [hmn_ne]
  -- Full-range entropy budget for `(r / 2, ε / 2)`.
  have hr_budget : ∀ N' : ℕ, N' ≤ n →
      K_FR * (Fintype.card Λ : ℝ) * Real.log ((N' : ℝ) / (ε / 2)) ≤ r / 2 := by
    intro N' hN'
    by_cases hN'0 : N' = 0
    · subst hN'0
      simp only [Nat.cast_zero, zero_div, Real.log_zero, mul_zero]
      linarith
    have hN'_pos : (0 : ℝ) < (N' : ℝ) := by exact_mod_cast (by omega : 0 < N')
    have hlog_le : Real.log ((N' : ℝ) / (ε / 2)) ≤ 7 * (w : ℝ) * Real.log ((m * n : ℕ) : ℝ) := by
      have harg_le : (N' : ℝ) / (ε / 2) ≤ ((m * n : ℕ) : ℝ) ^ (7 * w) := by
        have hEq : (N' : ℝ) / (ε / 2) = 8 * (N' : ℝ) * ((m * n : ℕ) : ℝ) ^ (3 * w) := by
          dsimp only [ε]; field_simp; ring
        rw [hEq]
        have h8 : (8 : ℝ) ≤ ((m * n : ℕ) : ℝ) ^ 3 := by
          have : (2 : ℝ) ^ 3 ≤ ((m * n : ℕ) : ℝ) ^ 3 :=
            pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hmn2) 3
          linarith
        have hN'mn : (N' : ℝ) ≤ ((m * n : ℕ) : ℝ) := by
          have : N' ≤ m * n := hN'.trans (Nat.le_mul_of_pos_left n hm1)
          exact_mod_cast this
        calc 8 * (N' : ℝ) * ((m * n : ℕ) : ℝ) ^ (3 * w)
            ≤ ((m * n : ℕ) : ℝ) ^ 3 * ((m * n : ℕ) : ℝ) * ((m * n : ℕ) : ℝ) ^ (3 * w) := by
              gcongr
          _ = ((m * n : ℕ) : ℝ) ^ (3 * w + 4) := by ring
          _ ≤ ((m * n : ℕ) : ℝ) ^ (7 * w) :=
              pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ m * n)) (by omega)
      calc Real.log ((N' : ℝ) / (ε / 2))
          ≤ Real.log (((m * n : ℕ) : ℝ) ^ (7 * w)) :=
            Real.log_le_log (by positivity) harg_le
        _ = ((7 * w : ℕ) : ℝ) * Real.log ((m * n : ℕ) : ℝ) := Real.log_pow _ _
        _ = 7 * (w : ℝ) * Real.log ((m * n : ℕ) : ℝ) := by push_cast; ring
    have h1 : K_FR * (Fintype.card Λ : ℝ) * Real.log ((N' : ℝ) / (ε / 2)) ≤
        K_FR * (Fintype.card Λ : ℝ) * (7 * (w : ℝ) * Real.log ((m * n : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_le (by positivity)
    refine h1.trans ?_
    have hlog_nn : 0 ≤ Real.log ((m * n : ℕ) : ℝ) := by linarith
    have hcoeff : 7 * K_FR ≤ B / 2 := by linarith
    have hfac_nn : 0 ≤ (Fintype.card Λ : ℝ) * (w : ℝ) * Real.log ((m * n : ℕ) : ℝ) := by positivity
    calc K_FR * (Fintype.card Λ : ℝ) * (7 * (w : ℝ) * Real.log ((m * n : ℕ) : ℝ))
        = (7 * K_FR) * ((Fintype.card Λ : ℝ) * (w : ℝ) * Real.log ((m * n : ℕ) : ℝ)) := by ring
      _ ≤ (B / 2) * ((Fintype.card Λ : ℝ) * (w : ℝ) * Real.log ((m * n : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoeff hfac_nn
      _ = r / 2 := by dsimp only [r]; ring
  -- Bottom-up error row & column elimination over topological indices `k = 0 .. D.size`.
  let Uset : (t : Fin D.size) → Finset (Fin n → Fin m → Λ) →
      (I : Finset (Fin n)) → (I → Fin m) → (I → Λ) → (Fin n → Fin m) →
      Finset (Fin n → Fin m → Λ) := fun t Yprev I α β x ↦
    (Yprev ∩ bobSlice I α β).filter fun y ↦ (x, y) ∈ D.region t
  let deltaXStep : (t : Fin D.size) → Finset (Fin n → Fin m) → Finset (Fin n → Fin m) :=
    fun t Xprev ↦
      Xprev.filter fun x ↦ ¬ ∃ (I : Finset (Fin n)) (α : I → Fin m) (A : Finset (Fin n → Fin m)),
        I.card < w ∧ x ∈ aliceSubcube I α ∧ A.Nonempty ∧
        A ⊆ Xprev ∩ aliceSubcube I α ∧
        (∀ x' ∈ A, D.leftVal t x' ≤ D.leftVal t x) ∧
        HasBlockwiseMinEntropyOn A Iᶜ r
  let deltaYStep : (t : Fin D.size) → Finset (Fin n → Fin m) → Finset (Fin n → Fin m → Λ) →
      Finset (Fin n → Fin m → Λ) := fun t Xprev Yprev ↦
    ((Finset.univ : Finset (Fin n)).powerset.filter fun I ↦ I.card < w).biUnion fun I ↦
      (Finset.univ : Finset (I → Fin m)).biUnion fun α ↦
        (Finset.univ : Finset (I → Λ)).biUnion fun β ↦
          (Xprev.filter fun x ↦
            ((Uset t Yprev I α β x).card : ℝ) ≤ ε * ((bobSlice I α β).card : ℝ)).biUnion
              fun x ↦ Uset t Yprev I α β x
  let errStep : ℕ → Finset (Fin n → Fin m) × Finset (Fin n → Fin m → Λ) :=
    Nat.rec (∅, ∅) fun k prev ↦
      if hk : k < D.size then
        let t : Fin D.size := ⟨k, hk⟩
        let Xprev := Finset.univ \ prev.1
        let Yprev := Finset.univ \ prev.2
        (prev.1 ∪ deltaXStep t Xprev, prev.2 ∪ deltaYStep t Xprev Yprev)
      else prev
  let errX : ℕ → Finset (Fin n → Fin m) := fun k ↦ (errStep k).1
  let errY : ℕ → Finset (Fin n → Fin m → Λ) := fun k ↦ (errStep k).2
  let aliveX : ℕ → Finset (Fin n → Fin m) := fun k ↦ Finset.univ \ errX k
  let aliveY : ℕ → Finset (Fin n → Fin m → Λ) := fun k ↦ Finset.univ \ errY k
  have herr_mono : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → errX k₁ ⊆ errX k₂ ∧ errY k₁ ⊆ errY k₂ := by
    intro k₁ k₂ hle
    induction hle with
    | refl => exact ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
    | @step k _ ih =>
      refine ⟨ih.1.trans ?_, ih.2.trans ?_⟩
      · simp only [errX, errStep]
        split_ifs
        · exact Finset.subset_union_left
        · exact Finset.Subset.rfl
      · simp only [errY, errStep]
        split_ifs
        · exact Finset.subset_union_left
        · exact Finset.Subset.rfl
  have halive_anti : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → aliveX k₂ ⊆ aliveX k₁ ∧ aliveY k₂ ⊆ aliveY k₁ :=
    fun hle ↦
      ⟨Finset.sdiff_subset_sdiff Finset.Subset.rfl (herr_mono hle).1,
       Finset.sdiff_subset_sdiff Finset.Subset.rfl (herr_mono hle).2⟩
  -- Bound `|deltaXStep t Xprev| ≤ (r / m) ^ w * m ^ n`.
  have hdeltaX_le : ∀ (t : Fin D.size) (Xprev : Finset (Fin n → Fin m)),
      ((deltaXStep t Xprev).card : ℝ) ≤ (r / (m : ℝ)) ^ w * (m : ℝ) ^ n := by
    intro t Xprev
    by_contra hgt
    push Not at hgt
    obtain ⟨I, α, hIw, hAne, hAME⟩ :=
      exists_max_dense_subcube (by omega) hr_pos hrm (deltaXStep t Xprev) hgt
    let A := deltaXStep t Xprev ∩ aliceSubcube I α
    obtain ⟨x_max, hx_max_A, hx_max_ge⟩ :=
      Finset.exists_max_image A (D.leftVal t) hAne
    have hx_delta : x_max ∈ deltaXStep t Xprev := (Finset.mem_inter.mp hx_max_A).1
    have hx_sub : x_max ∈ aliceSubcube I α := (Finset.mem_inter.mp hx_max_A).2
    have hA_sub : A ⊆ Xprev ∩ aliceSubcube I α :=
      Finset.inter_subset_inter (Finset.filter_subset _ _) Finset.Subset.rfl
    exact (Finset.mem_filter.mp hx_delta).2 ⟨I, α, A, hIw, hx_sub, hAne, hA_sub, hx_max_ge, hAME⟩
  -- Bound `|deltaYStep t Xprev Yprev| ≤ ε * (m * n)^(2 * w) * |Λ|^(m * n)`.
  have hdeltaY_le : ∀ (t : Fin D.size) (Xprev : Finset (Fin n → Fin m))
      (Yprev : Finset (Fin n → Fin m → Λ)),
      ((deltaYStep t Xprev Yprev).card : ℝ) ≤
        ε * ((m * n : ℕ) : ℝ) ^ (2 * w) * (Fintype.card Λ : ℝ) ^ (m * n) := by
    intro t Xprev Yprev
    -- For fixed `(I, α, β)`, `Uset t Yprev I α β x` is nested in `D.leftVal t x`.
    have hslice_le : ∀ (I : Finset (Fin n)) (α : I → Fin m) (β : I → Λ),
        (((Xprev.filter fun x ↦
          ((Uset t Yprev I α β x).card : ℝ) ≤ ε * ((bobSlice I α β).card : ℝ)).biUnion
            fun x ↦ Uset t Yprev I α β x).card : ℝ) ≤
          ε * ((bobSlice I α β).card : ℝ) := by
      intro I α β
      let Xbad := Xprev.filter fun x ↦
        ((Uset t Yprev I α β x).card : ℝ) ≤ ε * ((bobSlice I α β).card : ℝ)
      change ((Xbad.biUnion fun x ↦ Uset t Yprev I α β x).card : ℝ) ≤
        ε * ((bobSlice I α β).card : ℝ)
      by_cases hne : Xbad.Nonempty
      · obtain ⟨x_min, hx_min, hx_min_le⟩ := Finset.exists_min_image Xbad (D.leftVal t) hne
        have hsub : (Xbad.biUnion fun x ↦ Uset t Yprev I α β x) ⊆ Uset t Yprev I α β x_min := by
          intro y hy
          obtain ⟨x, hx, hyU⟩ := Finset.mem_biUnion.mp hy
          rw [Finset.mem_filter] at hyU ⊢
          refine ⟨hyU.1, ?_⟩
          have h1 : D.leftVal t x < D.rightVal t y := hyU.2
          have h2 : D.leftVal t x_min ≤ D.leftVal t x := hx_min_le x hx
          exact lt_of_le_of_lt h2 h1
        exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (Finset.mem_filter.mp hx_min).2
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.biUnion_empty, Finset.card_empty,
          Nat.cast_zero]
        positivity
    have hnat_bi :
        ((deltaYStep t Xprev Yprev).card : ℝ) ≤
          ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun I ↦ I.card < w),
            ∑ α : I → Fin m, ∑ β : I → Λ,
              (((Xprev.filter fun x ↦
                ((Uset t Yprev I α β x).card : ℝ) ≤ ε * ((bobSlice I α β).card : ℝ)).biUnion
                  fun x ↦ Uset t Yprev I α β x).card : ℝ) := by
      have hnat : (deltaYStep t Xprev Yprev).card ≤
          ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun I ↦ I.card < w),
            ∑ α : I → Fin m, ∑ β : I → Λ,
              ((Xprev.filter fun x ↦
                ((Uset t Yprev I α β x).card : ℝ) ≤ ε * ((bobSlice I α β).card : ℝ)).biUnion
                  fun x ↦ Uset t Yprev I α β x).card := by
        dsimp only [deltaYStep]
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun I _ ↦ ?_)
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun α _ ↦ ?_)
        exact Finset.card_biUnion_le
      exact_mod_cast hnat
    refine hnat_bi.trans ?_
    calc ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun I ↦ I.card < w),
          ∑ α : I → Fin m, ∑ β : I → Λ,
            (((Xprev.filter fun x ↦
              ((Uset t Yprev I α β x).card : ℝ) ≤ ε * ((bobSlice I α β).card : ℝ)).biUnion
                fun x ↦ Uset t Yprev I α β x).card : ℝ)
        ≤ ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun I ↦ I.card < w),
          ∑ α : I → Fin m, ∑ β : I → Λ, (ε * ((bobSlice I α β).card : ℝ)) :=
          Finset.sum_le_sum fun I _ ↦ Finset.sum_le_sum fun α _ ↦
            Finset.sum_le_sum fun β _ ↦ hslice_le I α β
      _ = ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun I ↦ I.card < w),
          ∑ _α : I → Fin m, (ε * (Fintype.card Λ : ℝ) ^ (m * n)) := by
          refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
          rw [← Finset.mul_sum, ← Nat.cast_sum, sum_card_bobSlice, Nat.cast_pow]
      _ = (∑ I ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun I ↦ I.card < w),
            (m : ℝ) ^ I.card) * (ε * (Fintype.card Λ : ℝ) ^ (m * n)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun I _ ↦ ?_
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      _ ≤ (∑ I ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun I ↦ I.card ≤ w),
            (m : ℝ) ^ I.card) * (ε * (Fintype.card Λ : ℝ) ^ (m * n)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
          intro I hI
          rw [Finset.mem_filter] at hI ⊢
          exact ⟨hI.1, le_of_lt hI.2⟩
      _ ≤ ((m * n : ℕ) : ℝ) ^ (2 * w) * (ε * (Fintype.card Λ : ℝ) ^ (m * n)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          simpa using card_partial_alice_le (n := n) (m := m) hw1 hmn2
      _ = ε * ((m * n : ℕ) : ℝ) ^ (2 * w) * (Fintype.card Λ : ℝ) ^ (m * n) := by ring
  -- Cumulative error counts across `k ≤ D.size`.
  have herr_card : ∀ k ≤ D.size,
      ((errX k).card : ℝ) ≤ (k : ℝ) * ((r / (m : ℝ)) ^ w * (m : ℝ) ^ n) ∧
      ((errY k).card : ℝ) ≤
        (k : ℝ) * (ε * ((m * n : ℕ) : ℝ) ^ (2 * w) * (Fintype.card Λ : ℝ) ^ (m * n)) := by
    intro k
    induction k with
    | zero => intro _; simp [errX, errY, errStep]
    | succ k ih =>
      intro hk
      obtain ⟨ihX, ihY⟩ := ih (Nat.le_of_succ_le hk)
      have hklt : k < D.size := Nat.lt_of_succ_le hk
      have hXstep : ((errX (k + 1)).card : ℝ) ≤ ((errX k).card : ℝ) +
          ((deltaXStep ⟨k, hklt⟩ (aliveX k)).card : ℝ) := by
        simp only [errX, errStep, hklt, ↓reduceDIte, aliveX]
        exact_mod_cast Finset.card_union_le _ _
      have hYstep : ((errY (k + 1)).card : ℝ) ≤ ((errY k).card : ℝ) +
          ((deltaYStep ⟨k, hklt⟩ (aliveX k) (aliveY k)).card : ℝ) := by
        simp only [errY, errStep, hklt, ↓reduceDIte, aliveX, aliveY]
        exact_mod_cast Finset.card_union_le _ _
      constructor
      · have h1 := hdeltaX_le ⟨k, hklt⟩ (aliveX k)
        rw [Nat.cast_add, Nat.cast_one]; linarith
      · have h1 := hdeltaY_le ⟨k, hklt⟩ (aliveX k) (aliveY k)
        rw [Nat.cast_add, Nat.cast_one]; linarith
  -- Top-down simulation invariant `ValidState`.
  let ValidState : Fin D.size → (I : Finset (Fin n)) → (I → Fin m) → (I → Λ) →
      Finset (Fin n → Fin m) → Finset (Fin n → Fin m → Λ) → Prop :=
    fun t I α β A B ↦
      I.card < w ∧
      A.Nonempty ∧
      A ⊆ aliveX t.val ∩ aliceSubcube I α ∧
      HasBlockwiseMinEntropyOn A Iᶜ r ∧
      B ⊆ aliveY t.val ∩ bobSlice I α β ∧
      ε * ((bobSlice I α β).card : ℝ) < (B.card : ℝ) ∧
      ∀ x ∈ A, ∀ y ∈ B, (x, y) ∈ D.region t
  -- Strong induction on topological index `k = t.val`: every valid state yields a width-`(w-1)`
  -- DAG.
  have hsim : ∀ (k : ℕ) (hk : k < D.size) (I : Finset (Fin n)) (α : I → Fin m) (β : I → Λ)
      (A : Finset (Fin n → Fin m)) (B : Finset (Fin n → Fin m → Λ)),
      ValidState ⟨k, hk⟩ I α β A B →
      HasSubcubeDAGFrom (w - 1) S (partialOf I β) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk I α β A B hV
      let t : Fin D.size := ⟨k, hk⟩
      rcases hV with ⟨hIw, hAne, hAsub, hAME, hBsub, hBlarge, hreg⟩
      have hIw' : (partialOf I β).width ≤ w - 1 := by
        rw [PartialAssign.width_eq_card_support, support_partialOf]; omega
      have hAsub_cube : A ⊆ aliceSubcube I α := hAsub.trans Finset.inter_subset_right
      have hBsub_slice : B ⊆ bobSlice I α β := hBsub.trans Finset.inter_subset_right
      by_cases hleaf : D.isLeaf t = true
      · -- Leaf case: Full Range Lemma yields `x* ∈ A` hitting every `z ∈ (partialOf I β).subcube`.
        have hAME_half : HasBlockwiseMinEntropyOn A Iᶜ (r / 2) := fun J hJ γ ↦ by
          calc ((A.filter fun x ↦ ∀ j : J, x j.val = γ j).card : ℝ) * (r / 2) ^ J.card
              ≤ ((A.filter fun x ↦ ∀ j : J, x j.val = γ j).card : ℝ) * r ^ J.card :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (by linarith) (by linarith) _) (Nat.cast_nonneg _)
            _ ≤ (A.card : ℝ) := hAME J hJ γ
        have hBlarge_half : (ε / 2) * ((bobSlice I α β).card : ℝ) < (B.card : ℝ) := by
          have : (ε / 2) * ((bobSlice I α β).card : ℝ) ≤ ε * ((bobSlice I α β).card : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
          linarith
        obtain ⟨x_star, hxA, hfull⟩ := full_range_on_compl hFR I α β A B hAne hAsub_cube
          hAME_half hBsub_slice (by linarith) (by linarith) hBlarge_half hr_budget
        refine hasSubcubeDAGFrom_leaf hIw' (D.label t) fun z hz ↦ ?_
        obtain ⟨y_star, hyB, hhit⟩ := hfull z hz
        have hsol := hD.2.2 t hleaf (x_star, y_star) ⟨hreg x_star hxA y_star hyB, trivial, trivial⟩
        exact hhit ▸ (composeInd_iff _ _ _ _).mp hsol
      · -- Internal node case: `D.isLeaf t = false`, split into child `t₁` and child `t₂`.
        have hleaf_f : D.isLeaf t = false := Bool.eq_false_iff.mpr hleaf
        let t₁ := D.leftChild t
        let t₂ := D.rightChild t
        let B₁ : (Fin n → Fin m) → Finset (Fin n → Fin m → Λ) := fun x ↦
          B.filter fun y ↦ (x, y) ∈ D.region t₁
        let B₂ : (Fin n → Fin m) → Finset (Fin n → Fin m → Λ) := fun x ↦
          B.filter fun y ↦ (x, y) ∈ D.region t₂
        let A₁ : Finset (Fin n → Fin m) := A.filter fun x ↦ (B.card : ℝ) / 2 ≤ ((B₁ x).card : ℝ)
        let A₂ : Finset (Fin n → Fin m) := A.filter fun x ↦ (B.card : ℝ) / 2 ≤ ((B₂ x).card : ℝ)
        have hAcov : A = A₁ ∪ A₂ := by
          ext x
          simp only [A₁, A₂, Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hxA
            have hBcov : B = B₁ x ∪ B₂ x := by
              ext y
              simp only [B₁, B₂, Finset.mem_union, Finset.mem_filter]
              constructor
              · intro hyB
                have hmem := hD.2.1 t hleaf_f ⟨hreg x hxA y hyB, trivial, trivial⟩
                exact hmem.imp (fun h ↦ ⟨hyB, h⟩) (fun h ↦ ⟨hyB, h⟩)
              · rintro (⟨hyB, _⟩ | ⟨hyB, _⟩) <;> exact hyB
            have hcard_le : (B.card : ℝ) ≤ ((B₁ x).card : ℝ) + ((B₂ x).card : ℝ) := by
              have hnat : B.card ≤ (B₁ x).card + (B₂ x).card := by
                rw [hBcov]; exact Finset.card_union_le _ _
              exact_mod_cast hnat
            by_cases h1 : (B.card : ℝ) / 2 ≤ ((B₁ x).card : ℝ)
            · exact Or.inl ⟨hxA, h1⟩
            · exact Or.inr ⟨hxA, by linarith⟩
          · rintro (⟨hxA, _⟩ | ⟨hxA, _⟩) <;> exact hxA
        -- Choose child `tc ∈ {t₁, t₂}` whose heavy half `Ac` has `|Ac| ≥ |A| / 2`.
        have hchoose : ∃ (tc : Fin D.size) (Ac : Finset (Fin n → Fin m)),
            tc.val < t.val ∧ Ac ⊆ A ∧ (A.card : ℝ) / 2 ≤ (Ac.card : ℝ) ∧
            ∀ x ∈ Ac, (B.card : ℝ) / 2 ≤ ((B.filter fun y ↦ (x, y) ∈ D.region tc).card : ℝ) := by
          have hcardA : (A.card : ℝ) ≤ (A₁.card : ℝ) + (A₂.card : ℝ) := by
            have hnat : A.card ≤ A₁.card + A₂.card := by
              rw [hAcov]; exact Finset.card_union_le _ _
            exact_mod_cast hnat
          by_cases h1 : (A.card : ℝ) / 2 ≤ (A₁.card : ℝ)
          · exact ⟨t₁, A₁, D.leftChild_lt t hleaf_f, Finset.filter_subset _ _, h1,
              fun x hx ↦ (Finset.mem_filter.mp hx).2⟩
          · exact ⟨t₂, A₂, D.rightChild_lt t hleaf_f, Finset.filter_subset _ _, by linarith,
              fun x hx ↦ (Finset.mem_filter.mp hx).2⟩
        obtain ⟨tc, Ac, htc_lt, hAc_sub, hAc_large, hAc_heavy⟩ := hchoose
        have hAc_ne : Ac.Nonempty := by
          have hpos : (0 : ℝ) < (Ac.card : ℝ) := by
            have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hAne.card_pos
            linarith
          exact Finset.card_pos.mp (Nat.cast_pos.mp hpos)
        -- `Ac` retains blockwise min-entropy `r / 2` on `Iᶜ`.
        have hAc_ME : HasBlockwiseMinEntropyOn Ac Iᶜ (r / 2) := by
          intro J hJ γ
          by_cases hJ0 : J.card = 0
          · rw [hJ0, pow_zero, mul_one]
            exact_mod_cast Finset.card_filter_le _ _
          · have hJ1 : 1 ≤ J.card := Nat.one_le_iff_ne_zero.mpr hJ0
            have hflt : (Ac.filter fun x ↦ ∀ j : J, x j.val = γ j).card ≤
                (A.filter fun x ↦ ∀ j : J, x j.val = γ j).card :=
              Finset.card_le_card (Finset.filter_subset_filter _ hAc_sub)
            have hpow : (r / 2) ^ J.card ≤ (1 / 2 : ℝ) * r ^ J.card := by
              rw [div_pow]
              have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ J.card := by
                calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
                  _ ≤ (2 : ℝ) ^ J.card := pow_le_pow_right₀ (by norm_num) hJ1
              rw [div_le_iff₀ (by positivity)]
              have : (1 / 2 : ℝ) * r ^ J.card * (2 : ℝ) ^ J.card =
                  r ^ J.card * ((2 : ℝ) ^ J.card / 2) := by ring
              rw [this]
              exact le_mul_of_one_le_right (by positivity)
                (by rw [one_le_div (by norm_num)]; exact h2pow)
            calc ((Ac.filter fun x ↦ ∀ j : J, x j.val = γ j).card : ℝ) * (r / 2) ^ J.card
                ≤ ((A.filter fun x ↦ ∀ j : J, x j.val = γ j).card : ℝ) *
                    ((1 / 2 : ℝ) * r ^ J.card) :=
                  mul_le_mul (Nat.cast_le.mpr hflt) hpow (by positivity) (Nat.cast_nonneg _)
              _ = (1 / 2 : ℝ) * (((A.filter fun x ↦ ∀ j : J, x j.val = γ j).card : ℝ) *
                    r ^ J.card) := by ring
              _ ≤ (1 / 2 : ℝ) * (A.card : ℝ) :=
                  mul_le_mul_of_nonneg_left (hAME J hJ γ) (by norm_num)
              _ ≤ (Ac.card : ℝ) := by linarith
        -- Pick `x_max ∈ Ac` maximizing `D.leftVal tc`, giving rectangle `Ac × Bc ⊆ region tc`.
        obtain ⟨x_max, hx_max_Ac, hx_max_ge⟩ := Finset.exists_max_image Ac (D.leftVal tc) hAc_ne
        let Bc : Finset (Fin n → Fin m → Λ) := B.filter fun y ↦ (x_max, y) ∈ D.region tc
        have hBc_sub : Bc ⊆ bobSlice I α β :=
          (Finset.filter_subset _ _).trans hBsub_slice
        have hBc_large : (ε / 2) * ((bobSlice I α β).card : ℝ) < (Bc.card : ℝ) := by
          have h1 := hAc_heavy x_max hx_max_Ac
          linarith
        -- Apply Full Range Lemma to `(Ac, Bc)` to obtain `x* ∈ Ac` hitting all of `(partialOf I
        -- β).subcube`.
        obtain ⟨x_star, hx_star_Ac, hfull⟩ := full_range_on_compl hFR I α β Ac Bc hAc_ne
          (hAc_sub.trans hAsub_cube) hAc_ME hBc_sub (by linarith) (by linarith) hBc_large hr_budget
        -- Since `tc.val + 1 ≤ t.val`, `x_star ∈ aliveX (tc.val + 1)`, so `x_star ∉ deltaXStep tc
        -- (aliveX tc.val)`.
        have htc_succ_le : tc.val + 1 ≤ t.val := htc_lt
        have hx_star_alive_succ : x_star ∈ aliveX (tc.val + 1) :=
          (halive_anti htc_succ_le).1 ((Finset.mem_inter.mp (hAsub (hAc_sub hx_star_Ac))).1)
        have hx_star_not_err : x_star ∉ errX (tc.val + 1) :=
          (Finset.mem_sdiff.mp hx_star_alive_succ).2
        have hx_star_alive_tc : x_star ∈ aliveX tc.val :=
          (halive_anti (Nat.le_succ tc.val)).1 hx_star_alive_succ
        have hx_star_not_deltaX : x_star ∉ deltaXStep tc (aliveX tc.val) := by
          intro hmem
          apply hx_star_not_err
          simp only [errX, errStep, tc.isLt, ↓reduceDIte, Finset.mem_union]
          exact Or.inr hmem
        have hex_next : ∃ (I' : Finset (Fin n)) (α' : I' → Fin m) (A' : Finset (Fin n → Fin m)),
            I'.card < w ∧ x_star ∈ aliceSubcube I' α' ∧ A'.Nonempty ∧
            A' ⊆ aliveX tc.val ∩ aliceSubcube I' α' ∧
            (∀ x' ∈ A', D.leftVal tc x' ≤ D.leftVal tc x_star) ∧
            HasBlockwiseMinEntropyOn A' I'ᶜ r := by
          by_contra hno
          exact hx_star_not_deltaX (Finset.mem_filter.mpr ⟨hx_star_alive_tc, hno⟩)
        obtain ⟨I', α', A', hI'w, hx_star_cube', hA'ne, hA'sub, hA'left, hA'ME⟩ := hex_next
        -- Transition from `partialOf I β` to `partialOf I' β'` for all compatible `β' : I' → Λ`.
        refine hasSubcubeDAGFrom_transition hΛ hIw' I' (by omega) fun β' hcompat ↦ ?_
        -- Construct a point `z` in `(partialOf I β).subcube ∩ (partialOf I' β').subcube`.
        let a₀ : Λ := hΛ.some
        let z : Fin n → Λ := fun i ↦
          if hi' : i ∈ I' then β' ⟨i, hi'⟩
          else if hi : i ∈ I then β ⟨i, hi⟩
          else a₀
        have hz_sub : z ∈ (partialOf I β).subcube := by
          rw [mem_subcube_partialOf]
          intro ⟨i, hi⟩
          dsimp only [z]
          by_cases hi' : i ∈ I'
          · simp only [hi', ↓reduceDIte]
            exact hcompat i hi' (β ⟨i, hi⟩) (by simp [partialOf, hi])
          · simp [hi', hi]
        obtain ⟨y_star, hy_star_Bc, hhit⟩ := hfull z hz_sub
        -- `y_star ∈ Uset tc (aliveY tc.val) I' α' β' x_star`, and `y_star ∉ deltaYStep tc ...`.
        have hy_star_B : y_star ∈ B := (Finset.mem_filter.mp hy_star_Bc).1
        have hy_star_alive_succ : y_star ∈ aliveY (tc.val + 1) :=
          (halive_anti htc_succ_le).2 ((Finset.mem_inter.mp (hBsub hy_star_B)).1)
        have hy_star_alive_tc : y_star ∈ aliveY tc.val :=
          (halive_anti (Nat.le_succ tc.val)).2 hy_star_alive_succ
        have hy_star_slice' : y_star ∈ bobSlice I' α' β' := by
          simp only [bobSlice, Finset.mem_filter, Finset.mem_univ, true_and]
          intro ⟨i, hi'⟩
          have hxi : x_star i = α' ⟨i, hi'⟩ :=
            (Finset.mem_filter.mp hx_star_cube').2 ⟨i, hi'⟩
          have hzi : z i = β' ⟨i, hi'⟩ := by simp [z, hi']
          have hEq := congrFun hhit i
          simpa only [indGadgetN_coord, hxi, hzi] using hEq
        have hxy_tc : (x_star, y_star) ∈ D.region tc := by
          have h1 : D.leftVal tc x_max < D.rightVal tc y_star :=
            (Finset.mem_filter.mp hy_star_Bc).2
          have h2 : D.leftVal tc x_star ≤ D.leftVal tc x_max := hx_max_ge x_star hx_star_Ac
          exact lt_of_le_of_lt h2 h1
        let B' := Uset tc (aliveY tc.val) I' α' β' x_star
        have hy_star_B' : y_star ∈ B' :=
          Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hy_star_alive_tc, hy_star_slice'⟩, hxy_tc⟩
        have hB'large : ε * ((bobSlice I' α' β').card : ℝ) < (B'.card : ℝ) := by
          by_contra hle
          push Not at hle
          have hy_not_err : y_star ∉ errY (tc.val + 1) :=
            (Finset.mem_sdiff.mp hy_star_alive_succ).2
          apply hy_not_err
          simp only [errY, errStep, tc.isLt, ↓reduceDIte, Finset.mem_union]
          right
          simp only [deltaYStep, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset,
            Finset.subset_univ, true_and, Finset.mem_univ]
          exact ⟨I', hI'w, α', β', x_star, ⟨hx_star_alive_tc, hle⟩, hy_star_B'⟩
        have hB'sub : B' ⊆ aliveY tc.val ∩ bobSlice I' α' β' := Finset.filter_subset _ _
        have hreg' : ∀ x' ∈ A', ∀ y' ∈ B', (x', y') ∈ D.region tc := by
          intro x' hx' y' hy'
          have h1 : D.leftVal tc x_star < D.rightVal tc y' := (Finset.mem_filter.mp hy').2
          have h2 : D.leftVal tc x' ≤ D.leftVal tc x_star := hA'left x' hx'
          exact lt_of_le_of_lt h2 h1
        exact ih tc.val htc_lt tc.isLt I' α' β' A' B'
          ⟨hI'w, hA'ne, hA'sub, hA'ME, hB'sub, hB'large, hreg'⟩
  -- Establish `ValidState` at the root `D.root` with `I = ∅`, `A = aliveX D.size`, `B = aliveY
  -- D.size`.
  let I₀ : Finset (Fin n) := ∅
  let α₀ : I₀ → Fin m := fun i ↦ False.elim (Finset.notMem_empty i.val i.property)
  let β₀ : I₀ → Λ := fun i ↦ False.elim (Finset.notMem_empty i.val i.property)
  have hroot_X : ((m : ℝ) ^ n) / 2 < ((aliveX D.size).card : ℝ) := by
    have hcard_univ : (Finset.univ : Finset (Fin n → Fin m)).card = m ^ n := by
      simp
    have hsd : ((aliveX D.size).card : ℝ) = (m : ℝ) ^ n - ((errX D.size).card : ℝ) := by
      have hsub := Finset.subset_univ (errX D.size)
      have hle := Finset.card_le_card hsub
      dsimp only [aliveX]
      rw [Finset.card_sdiff, Finset.inter_univ, Nat.cast_sub hle, hcard_univ, Nat.cast_pow]
    have herrX_lt : ((errX D.size).card : ℝ) < (1 / 2 : ℝ) * (m : ℝ) ^ n := by
      have h1 := (herr_card D.size le_rfl).1
      calc ((errX D.size).card : ℝ)
          ≤ (D.size : ℝ) * ((r / (m : ℝ)) ^ w * (m : ℝ) ^ n) := h1
        _ = ((D.size : ℝ) * (r / (m : ℝ)) ^ w) * (m : ℝ) ^ n := by ring
        _ < (1 / 2 : ℝ) * (m : ℝ) ^ n :=
            mul_lt_mul_of_pos_right hD_row_frac (pow_pos hm_pos n)
    linarith
  have hroot_Y : ε * ((bobSlice I₀ α₀ β₀).card : ℝ) < ((aliveY D.size).card : ℝ) := by
    have hcard_univ : (Finset.univ : Finset (Fin n → Fin m → Λ)).card =
        Fintype.card Λ ^ (m * n) := by
      simp [← pow_mul]
    have hbob_eq : ((bobSlice I₀ α₀ β₀).card : ℝ) = (Fintype.card Λ : ℝ) ^ (m * n) := by
      rw [card_bobSlice]; simp [I₀]
    have hsd : ((aliveY D.size).card : ℝ) =
        (Fintype.card Λ : ℝ) ^ (m * n) - ((errY D.size).card : ℝ) := by
      have hsub := Finset.subset_univ (errY D.size)
      have hle := Finset.card_le_card hsub
      dsimp only [aliveY]
      rw [Finset.card_sdiff, Finset.inter_univ, Nat.cast_sub hle, hcard_univ, Nat.cast_pow]
    have hΛ_pow_pos : (0 : ℝ) < (Fintype.card Λ : ℝ) ^ (m * n) := by positivity
    have herrY_lt : ((errY D.size).card : ℝ) < (1 / 4 : ℝ) * (Fintype.card Λ : ℝ) ^ (m * n) := by
      have h1 := (herr_card D.size le_rfl).2
      calc ((errY D.size).card : ℝ)
          ≤ (D.size : ℝ) * (ε * ((m * n : ℕ) : ℝ) ^ (2 * w) *
              (Fintype.card Λ : ℝ) ^ (m * n)) := h1
        _ = ((D.size : ℝ) * (ε * ((m * n : ℕ) : ℝ) ^ (2 * w))) *
              (Fintype.card Λ : ℝ) ^ (m * n) := by ring
        _ < (1 / 4 : ℝ) * (Fintype.card Λ : ℝ) ^ (m * n) :=
            mul_lt_mul_of_pos_right hD_col_frac hΛ_pow_pos
    rw [hbob_eq]
    nlinarith
  have hroot_ME : HasBlockwiseMinEntropyOn (aliveX D.size) I₀ᶜ r := by
    intro J _ γ
    by_cases hJ0 : J.card = 0
    · rw [hJ0, pow_zero, mul_one]
      exact_mod_cast Finset.card_filter_le _ _
    · have hJ1 : 1 ≤ J.card := Nat.one_le_iff_ne_zero.mpr hJ0
      have hsub_cube : (aliveX D.size).filter (fun x ↦ ∀ j : J, x j.val = γ j) ⊆
          aliceSubcube J γ := fun x hx ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
      have hflt_le : (((aliveX D.size).filter fun x ↦ ∀ j : J, x j.val = γ j).card : ℝ) ≤
          (m : ℝ) ^ (n - J.card) := by
        have h1 := (Finset.card_le_card hsub_cube).trans_eq (card_aliceSubcube J γ)
        exact_mod_cast h1
      have hJ_le_n : J.card ≤ n := (Finset.card_le_univ J).trans_eq (Fintype.card_fin n)
      have hrm_half : r / (m : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hm_pos (by norm_num)]; linarith
      have hpow_le : (r / (m : ℝ)) ^ J.card ≤ 1 / 2 := by
        calc (r / (m : ℝ)) ^ J.card ≤ (1 / 2 : ℝ) ^ J.card :=
              pow_le_pow_left₀ (by positivity) hrm_half _
          _ ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hJ1
          _ = 1 / 2 := pow_one _
      calc (((aliveX D.size).filter fun x ↦ ∀ j : J, x j.val = γ j).card : ℝ) * r ^ J.card
          ≤ (m : ℝ) ^ (n - J.card) * r ^ J.card :=
            mul_le_mul_of_nonneg_right hflt_le (by positivity)
        _ = (r / (m : ℝ)) ^ J.card * (m : ℝ) ^ n := by
            rw [div_pow]
            have hsplit : (m : ℝ) ^ n = (m : ℝ) ^ J.card * (m : ℝ) ^ (n - J.card) := by
              rw [← pow_add, Nat.add_sub_of_le hJ_le_n]
            rw [hsplit]; field_simp [hm_pos.ne']
        _ ≤ (1 / 2 : ℝ) * (m : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right hpow_le (by positivity)
        _ ≤ ((aliveX D.size).card : ℝ) := by linarith
  have hroot_state : ValidState D.root I₀ α₀ β₀ (aliveX D.size) (aliveY D.size) := by
    have hroot_le : D.root.val ≤ D.size := le_of_lt D.root.isLt
    have hcube0 : aliceSubcube I₀ α₀ = Finset.univ := by ext x; simp [aliceSubcube, I₀]
    have hslice0 : bobSlice I₀ α₀ β₀ = Finset.univ := by ext y; simp [bobSlice, I₀]
    refine ⟨by simp only [I₀, Finset.card_empty]; omega, ?_, ?_, hroot_ME, ?_, hroot_Y, ?_⟩
    · exact Finset.card_pos.mp (Nat.cast_pos.mp (lt_trans (by positivity) hroot_X))
    · rw [hcube0, Finset.inter_univ]; exact (halive_anti hroot_le).1
    · rw [hslice0, Finset.inter_univ]; exact (halive_anti hroot_le).2
    · intro x _ y _; exact hD.1 ⟨Set.mem_univ x, Set.mem_univ y⟩
  have hdag_from := hsim D.root.val D.root.isLt I₀ α₀ β₀ (aliveX D.size) (aliveY D.size) hroot_state
  have hp0_eq : partialOf I₀ β₀ = fun _ ↦ none := by ext i; simp [partialOf, I₀]
  rw [hp0_eq] at hdag_from
  obtain ⟨D', hD'sol, hD'w⟩ := hasSubcubeDAG_of_from_none hdag_from
  have hcontra : w ≤ w - 1 := (relWidth_le_width D' hD'sol).trans hD'w
  omega

/-- **Theorem 11 (Lifting Theorem)**: There exists a universal constant `A > 0` such that for all
`m, n ∈ ℕ`, every nonempty finite alphabet `Λ`, every query relation `S : Λ^n → Z`, and every
triangle-DAG protocol `D` solving `S ∘ Ind_m^n`,
`D.size ≥ (m / (A · |Λ| · w(S) · log(m · n))) ^ w(S)`. -/
theorem theorem_11_lifting.{u, v} :
    ∃ A : ℝ, 0 < A ∧
      ∀ {n m : ℕ} {Λ : Type u} {Z : Type v} [Fintype Λ]
        [Nonempty Λ] (S : QueryRel n Λ Z)
        (D : TriangleDAG (Fin n → Fin m) (Fin n → Fin m → Λ) Z),
        D.Solves (composeInd S) →
        ((m : ℝ) / (A * (Fintype.card Λ : ℝ) * (relWidth S : ℝ) *
          Real.log ((m * n : ℕ) : ℝ))) ^ (relWidth S) ≤ (D.size : ℝ) := by
  obtain ⟨K_FR, hK_FR_pos, hFR⟩ := lemma_16_full_range.{u}
  refine ⟨max (28 * K_FR) 8, by positivity, ?_⟩
  intro n m Λ Z _ hΛ S D hD
  exact theorem_11_lifting_aux.{u, v} hK_FR_pos hFR hΛ S D hD

end Papers.lipics_ccc_2025_36
