module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. M. Buchinskiy, M. V. Kotov, A. V.
   Treier, "On tropical knapsack-type problems", arXiv:2503.09983,
   https://arxiv.org/abs/2503.09983, DOI: https://doi.org/10.1142/S021819672650027X. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2503_09983.Encodings

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Basic

/-!
# Combinatorial Density Bounds and Negligibility for Tropical Max-Times Matrices

This module formalizes the combinatorial counting formulas and asymptotic density estimates from
Section 5 of Buchinskiy, Kotov, and Treier, *On tropical knapsack-type problems*
(`arXiv:2503.09983`), under standard Lean axioms.

## Main declarations

- **Exact stars-and-bars cardinalities**:
  `matSize2Set`, `matSize2Set_eq_empty_of_lt`, `finite_matSize2Set`, `ncard_matSize2Set`,
  `ncard_matSize2Set_mono`, `pairSumSize2Set`, `pairSumSize2Set_eq_empty_of_lt`,
  `finite_pairSumSize2Set`, `ncard_pairSumSize2Set`, `ncard_pairSumSize2Set_shift`, and
  `ncard_pairSumSize2Set_mono`.
- **Binary size inequality for tropical max-times products (Lemma 13)**:
  `size2MatMaxTimes_add_le_mulMaxTimes`.
- **High-factorization matrix slice bounds (Lemma 14)**:
  `highFactorMatSet`, `finite_highFactorMatSet`, `mul_ncard_highFactorMatSet_le`,
  `ncard_highFactorMatSet_le_of_pos`, and `ncard_highFactorMatSet_le`.
- **High-factorization instance slice bounds, negligibility, and reachability (Lemma 15)**:
  `instSize2Set`, `finite_instSize2Set`, `ncard_instSize2Set_pos`, `highFactorInstSet`,
  `finite_highFactorInstSet`, `mul_ncard_highFactorInstSet_le`,
  `ncard_highFactorInstSet_div_le_of_pos`, `ncard_highFactorInstSet_div_le`, `badGenericSet`,
  `badGenericSet_eq_iUnion`, `isNegligibleSet_badGenericSet`,
  `isGenericSet_compl_badGenericSet`, `ncard_linSolMaxTimes_le_ncard_factorPairsMaxTimes`,
  `ncard_linSolMaxTimes_le_of_notMem_badGenericSet`, `finite_rightFactorsMaxTimes`, and
  `ncard_rightFactorsMaxTimes_le_of_notMem_badGenericSet`.

## Source correspondence

- Section 5 (`\label{pattern}`,
  lines 729–918).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_09983

/-! ### Private Combinatorial Helpers: Disjoint Finite Unions and Stars-and-Bars -/

private lemma finite_biUnion_finset {α β : Type*} (s : Finset α) (t : α → Set β)
    (ht : ∀ a ∈ s, (t a).Finite) : (⋃ a ∈ s, t a).Finite :=
  s.finite_toSet.biUnion fun a ha ↦ ht a ha

private lemma ncard_biUnion_finset {α β : Type*} (s : Finset α) (t : α → Set β)
    (ht : ∀ a ∈ s, (t a).Finite)
    (hdisj : ∀ a₁ ∈ s, ∀ a₂ ∈ s, a₁ ≠ a₂ → Disjoint (t a₁) (t a₂)) :
    (⋃ a ∈ s, t a).ncard = ∑ a ∈ s, (t a).ncard := by
  classical
  let F : {a // a ∈ s} → Finset β := fun a ↦ (ht a.1 a.2).toFinset
  have hEq : (⋃ a ∈ s, t a) = ((s.attach.biUnion F : Finset β) : Set β) := by
    ext x
    simp [F]
  rw [hEq, Set.ncard_coe_finset, Finset.card_biUnion]
  · simp_rw [F, ← Set.ncard_eq_toFinset_card]
    exact Finset.sum_attach s fun a ↦ (t a).ncard
  · intro x _ y _ hne
    exact (Set.Finite.disjoint_toFinset).mpr
      (hdisj x.1 x.2 y.1 y.2 fun h ↦ hne (Subtype.ext h))

private def tupleSumSet (n S : ℕ) : Set (Fin n → ℕ) :=
  {u | ∑ r : Fin n, u r = S}

private lemma finite_tupleSumSet (n S : ℕ) : (tupleSumSet n S).Finite := by
  let f : (Fin n → Fin (S + 1)) → (Fin n → ℕ) := fun v r ↦ (v r : ℕ)
  refine (Set.toFinite (Set.range f)).subset fun u hu ↦ ?_
  rw [tupleSumSet, Set.mem_ofPred_eq] at hu
  have hle : ∀ r : Fin n, u r < S + 1 := fun r ↦ by
    have hr : u r ≤ ∑ i : Fin n, u i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
    omega
  exact ⟨fun r ↦ ⟨u r, hle r⟩, rfl⟩

private lemma ncard_tupleSumSet_succ :
    ∀ (m S : ℕ), (tupleSumSet (m + 1) S).ncard = Nat.choose (S + m) m
  | 0, S => by
    have hEq : tupleSumSet 1 S = {fun _ : Fin 1 ↦ S} := by
      ext u
      simp only [tupleSumSet, Set.mem_ofPred_eq, Fin.sum_univ_one, Set.mem_singleton_iff]
      refine ⟨fun h ↦ funext fun r ↦ ?_, fun h ↦ by rw [h]⟩
      rw [Fin.eq_zero r, h]
    rw [hEq, Set.ncard_singleton, Nat.add_zero, Nat.choose_zero_right]
  | m + 1, 0 => by
    have hEq : tupleSumSet (m + 2) 0 = {0} := by
      ext u
      simp only [tupleSumSet, Set.mem_ofPred_eq, Finset.sum_eq_zero_iff, Finset.mem_univ,
        forall_const, Set.mem_singleton_iff]
      exact ⟨fun h ↦ funext h, fun h r ↦ by rw [h]; rfl⟩
    rw [hEq, Set.ncard_singleton, Nat.zero_add, Nat.choose_self]
  | m + 1, S + 1 => by
    let A : Set (Fin (m + 2) → ℕ) := {u ∈ tupleSumSet (m + 2) (S + 1) | u 0 = 0}
    let B : Set (Fin (m + 2) → ℕ) := {u ∈ tupleSumSet (m + 2) (S + 1) | u 0 ≠ 0}
    have hfin := finite_tupleSumSet (m + 2) (S + 1)
    have hfinA : A.Finite := hfin.subset fun _ h ↦ h.1
    have hfinB : B.Finite := hfin.subset fun _ h ↦ h.1
    have hdisj : Disjoint A B := Set.disjoint_iff.mpr fun u ⟨hA, hB⟩ ↦ hB.2 hA.2
    have hunion : A ∪ B = tupleSumSet (m + 2) (S + 1) := by
      ext u
      simp only [A, B, Set.mem_union, Set.mem_sep_iff]
      by_cases h0 : u 0 = 0 <;> simp [h0]
    have hbijA : Set.BijOn (fun v : Fin (m + 1) → ℕ ↦ Fin.cons 0 v)
        (tupleSumSet (m + 1) (S + 1)) A := by
      refine ⟨fun v hv ↦ ?_, fun v₁ _ v₂ _ hEq ↦ ?_, fun u ⟨hu, hu0⟩ ↦ ?_⟩
      · rw [tupleSumSet, Set.mem_ofPred_eq] at hv
        refine ⟨?_, rfl⟩
        rw [tupleSumSet, Set.mem_ofPred_eq, Fin.sum_univ_succ]
        dsimp only
        rw [Fin.cons_zero]
        simpa [Fin.cons_succ] using hv
      · funext i
        simpa using congrFun hEq i.succ
      · refine ⟨Fin.tail u, ?_, ?_⟩
        · rw [tupleSumSet, Set.mem_ofPred_eq, Fin.sum_univ_succ, hu0, zero_add] at hu
          exact hu
        · change Fin.cons 0 (Fin.tail u) = u
          rw [← hu0]
          exact Fin.cons_self_tail u
    have hbijB : Set.BijOn
        (fun w : Fin (m + 2) → ℕ ↦ Fin.cons (w 0 + 1) (Fin.tail w))
        (tupleSumSet (m + 2) S) B := by
      refine ⟨fun w hw ↦ ?_, fun w₁ _ w₂ _ hEq ↦ ?_, fun u ⟨hu, hu0⟩ ↦ ?_⟩
      · rw [tupleSumSet, Set.mem_ofPred_eq, Fin.sum_univ_succ] at hw
        refine ⟨?_, by simp⟩
        rw [tupleSumSet, Set.mem_ofPred_eq, Fin.sum_univ_succ]
        dsimp only
        rw [Fin.cons_zero]
        have htail : (∑ i : Fin (m + 1), Fin.cons (w 0 + 1) (Fin.tail w) i.succ) =
            ∑ i : Fin (m + 1), w i.succ := rfl
        rw [htail]
        omega
      · have h0 : w₁ 0 = w₂ 0 := by
          have := congrFun hEq 0
          simp only [Fin.cons_zero] at this
          omega
        have htail : Fin.tail w₁ = Fin.tail w₂ := by
          funext i
          simpa [Fin.tail] using congrFun hEq i.succ
        rw [← Fin.cons_self_tail w₁, ← Fin.cons_self_tail w₂, h0, htail]
      · refine ⟨Fin.cons (u 0 - 1) (Fin.tail u), ?_, ?_⟩
        · rw [tupleSumSet, Set.mem_ofPred_eq, Fin.sum_univ_succ] at hu ⊢
          simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]
          omega
        · have h0 : u 0 - 1 + 1 = u 0 := by omega
          have htail : Fin.tail (Fin.cons (u 0 - 1) (Fin.tail u)) = Fin.tail u := by
            funext i; rfl
          change Fin.cons (Fin.cons (u 0 - 1) (Fin.tail u) 0 + 1)
            (Fin.tail (Fin.cons (u 0 - 1) (Fin.tail u))) = u
          rw [Fin.cons_zero, htail, h0, Fin.cons_self_tail]
    rw [← hunion, Set.ncard_union_eq hdisj hfinA hfinB, ← hbijA.ncard_eq, ← hbijB.ncard_eq,
      ncard_tupleSumSet_succ m (S + 1), ncard_tupleSumSet_succ (m + 1) S]
    rw [show S + 1 + m = S + m + 1 by omega, show S + (m + 1) = S + m + 1 by omega,
      show S + 1 + (m + 1) = S + m + 2 by omega]
    exact (Nat.choose_succ_succ (S + m + 1) m).symm

private def pnatSize2FiberEquiv (u : ℕ) : {a : ℕ+ // size2Nat (a : ℕ) = u + 1} ≃ Fin (2 ^ u) where
  toFun x := ⟨(x.1 : ℕ) - 2 ^ u, by
    have ha : 1 ≤ (x.1 : ℕ) := x.1.2
    obtain ⟨hlo, hhi⟩ := (two_pow_le_and_lt_iff_size2Nat_eq ha (Nat.succ_pos u)).mpr x.2
    rw [show u + 1 - 1 = u by omega] at hlo
    rw [pow_succ] at hhi
    omega⟩
  invFun d :=
    ⟨⟨2 ^ u + d.1, Nat.add_pos_left (Nat.two_pow_pos u) d.1⟩,
      (two_pow_le_and_lt_iff_size2Nat_eq
        (Nat.add_pos_left (Nat.two_pow_pos u) d.1) (Nat.succ_pos u)).mp
        ⟨by simp, by
          rw [pow_succ]
          have hd := d.2
          omega⟩⟩
  left_inv x := by
    have ha : 1 ≤ (x.1 : ℕ) := x.1.2
    obtain ⟨hlo, _⟩ := (two_pow_le_and_lt_iff_size2Nat_eq ha (Nat.succ_pos u)).mpr x.2
    rw [show u + 1 - 1 = u by omega] at hlo
    apply Subtype.ext
    apply PNat.eq
    change 2 ^ u + ((x.1 : ℕ) - 2 ^ u) = (x.1 : ℕ)
    omega
  right_inv d := by
    apply Fin.ext
    change (2 ^ u + d.1) - 2 ^ u = d.1
    omega

private def pnatTupleFiber {n : ℕ} (u : Fin n → ℕ) : Set (Fin n → ℕ+) :=
  {x | ∀ i : Fin n, size2Nat (x i : ℕ) = u i + 1}

private lemma finite_and_ncard_pnatTupleFiber {n : ℕ} (u : Fin n → ℕ) :
    (pnatTupleFiber u).Finite ∧ (pnatTupleFiber u).ncard = 2 ^ (∑ i : Fin n, u i) := by
  let g : ((i : Fin n) → Fin (2 ^ (u i))) → (Fin n → ℕ+) :=
    fun f i ↦ ((pnatSize2FiberEquiv (u i)).symm (f i)).1
  have hinj : Function.Injective g := fun f₁ f₂ hEq ↦ by
    funext i
    apply (pnatSize2FiberEquiv (u i)).symm.injective
    exact Subtype.ext (congrFun hEq i)
  have hrange : Set.range g = pnatTupleFiber u := by
    ext x
    simp only [Set.mem_range, pnatTupleFiber, Set.mem_ofPred_eq]
    refine ⟨fun ⟨f, hf⟩ i ↦ ?_, fun hx ↦ ?_⟩
    · rw [← hf]
      exact ((pnatSize2FiberEquiv (u i)).symm (f i)).2
    · refine ⟨fun i ↦ pnatSize2FiberEquiv (u i) ⟨x i, hx i⟩, funext fun i ↦ ?_⟩
      change ((pnatSize2FiberEquiv (u i)).symm
        (pnatSize2FiberEquiv (u i) ⟨x i, hx i⟩)).1 = x i
      rw [(pnatSize2FiberEquiv (u i)).symm_apply_apply]
  rw [← hrange]
  refine ⟨Set.toFinite _, ?_⟩
  rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_pi]
  simp [Finset.prod_pow_eq_pow_sum]

private def pnatTupleSize2SumSet (n S : ℕ) : Set (Fin n → ℕ+) :=
  {x | ∑ i : Fin n, (size2Nat (x i : ℕ) - 1) = S}

private lemma finite_and_ncard_pnatTupleSize2SumSet {n : ℕ} (hn : 1 ≤ n) (S : ℕ) :
    (pnatTupleSize2SumSet n S).Finite ∧
      (pnatTupleSize2SumSet n S).ncard = 2 ^ S * Nat.choose (S + n - 1) (n - 1) := by
  classical
  let Ufin : Finset (Fin n → ℕ) := (finite_tupleSumSet n S).toFinset
  have hEq : pnatTupleSize2SumSet n S = ⋃ u ∈ Ufin, pnatTupleFiber u := by
    ext x
    simp only [pnatTupleSize2SumSet, Set.mem_ofPred_eq, Set.mem_iUnion, pnatTupleFiber]
    refine ⟨fun hx ↦ ⟨fun i ↦ size2Nat (x i : ℕ) - 1,
        (Set.Finite.mem_toFinset _).mpr hx, fun i ↦ ?_⟩,
      fun ⟨u, hu, hxu⟩ ↦ ?_⟩
    · have hpos : 1 ≤ size2Nat (x i : ℕ) := size2Nat_pos_iff.mpr (x i).2
      dsimp only
      omega
    · have hsub : ∀ i : Fin n, size2Nat (x i : ℕ) - 1 = u i := fun i ↦ by
        rw [hxu i]; omega
      simp_rw [hsub]
      exact (Set.Finite.mem_toFinset _).mp hu
  have hdisj : ∀ u₁ ∈ Ufin, ∀ u₂ ∈ Ufin, u₁ ≠ u₂ →
      Disjoint (pnatTupleFiber u₁) (pnatTupleFiber u₂) :=
    fun u₁ _ u₂ _ hne ↦ Set.disjoint_iff.mpr fun x ⟨h₁, h₂⟩ ↦ hne <| funext fun i ↦ by
      have e₁ := h₁ i
      have e₂ := h₂ i
      omega
  rw [hEq]
  refine ⟨finite_biUnion_finset Ufin pnatTupleFiber
    (fun u _ ↦ (finite_and_ncard_pnatTupleFiber u).1), ?_⟩
  rw [ncard_biUnion_finset Ufin pnatTupleFiber
    (fun u _ ↦ (finite_and_ncard_pnatTupleFiber u).1) hdisj]
  have hinner : ∀ u ∈ Ufin, (pnatTupleFiber u).ncard = 2 ^ S := fun u hu ↦ by
    have hsum : ∑ i : Fin n, u i = S := (Set.Finite.mem_toFinset _).mp hu
    rw [(finite_and_ncard_pnatTupleFiber u).2, hsum]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm _ (2 ^ S),
    ← Set.ncard_eq_toFinset_card _ (finite_tupleSumSet n S)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [ncard_tupleSumSet_succ m S]
  simp

private def matIdxEquiv (k : ℕ) : Fin k × Fin k ≃ Fin (k ^ 2) :=
  finProdFinEquiv.trans (Fin.castOrderIso (sq k).symm).toEquiv

private def flattenMatEquiv (k : ℕ) : MaxTimesMat k ≃ (Fin (k ^ 2) → ℕ+) where
  toFun A idx := A ((matIdxEquiv k).symm idx).1 ((matIdxEquiv k).symm idx).2
  invFun f i j := f (matIdxEquiv k (i, j))
  left_inv A := by ext i j; simp
  right_inv f := by ext idx; simp

private lemma sum_size2_sub_one_flattenMat {k : ℕ} [NeZero k] (A : MaxTimesMat k) :
    (∑ idx : Fin (k ^ 2), (size2Nat (flattenMatEquiv k A idx : ℕ) - 1)) + (2 * k ^ 2 - 1) =
      size2MatMaxTimes A := by
  have happ : ∀ p : Fin k × Fin k, flattenMatEquiv k A (matIdxEquiv k p) = A p.1 p.2 :=
    fun p ↦ by
      change A ((matIdxEquiv k).symm (matIdxEquiv k p)).1
        ((matIdxEquiv k).symm (matIdxEquiv k p)).2 = A p.1 p.2
      simp
  have hsum : (∑ idx : Fin (k ^ 2), (size2Nat (flattenMatEquiv k A idx : ℕ) - 1)) =
      ∑ i : Fin k, ∑ j : Fin k, (size2Nat (A i j : ℕ) - 1) := by
    rw [← Fintype.sum_equiv (matIdxEquiv k) _ _ (fun p ↦ by rw [happ]), Fintype.sum_prod_type]
  have hadd : (∑ i : Fin k, ∑ j : Fin k, (size2Nat (A i j : ℕ) - 1)) + k ^ 2 =
      ∑ i : Fin k, ∑ j : Fin k, size2Nat (A i j : ℕ) := by
    have hones : k ^ 2 = ∑ _i : Fin k, ∑ _j : Fin k, (1 : ℕ) := by simp [sq]
    rw [hones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpos : 1 ≤ size2Nat (A i j : ℕ) := size2Nat_pos_iff.mpr (A i j).2
    omega
  have hk2 : 1 ≤ k ^ 2 := by
    have hk : 1 ≤ k := NeZero.pos k
    nlinarith
  rw [size2MatMaxTimes_def, hsum]
  omega

private def pairIdxEquiv (k : ℕ) : Fin (k ^ 2) ⊕ Fin (k ^ 2) ≃ Fin (2 * k ^ 2) :=
  finSumFinEquiv.trans (Fin.castOrderIso (two_mul (k ^ 2)).symm).toEquiv

private def flattenPairEquiv (k : ℕ) :
    (MaxTimesMat k × MaxTimesMat k) ≃ (Fin (2 * k ^ 2) → ℕ+) where
  toFun p idx :=
    match (pairIdxEquiv k).symm idx with
    | Sum.inl r => flattenMatEquiv k p.1 r
    | Sum.inr r => flattenMatEquiv k p.2 r
  invFun f :=
    ((flattenMatEquiv k).symm (fun r ↦ f (pairIdxEquiv k (Sum.inl r))),
     (flattenMatEquiv k).symm (fun r ↦ f (pairIdxEquiv k (Sum.inr r))))
  left_inv p := by ext <;> simp
  right_inv f := by
    ext idx
    dsimp only
    rcases h : (pairIdxEquiv k).symm idx with r | r
    · have h' : pairIdxEquiv k (Sum.inl r) = idx :=
        (pairIdxEquiv k).eq_symm_apply.mp h.symm
      simp [h']
    · have h' : pairIdxEquiv k (Sum.inr r) = idx :=
        (pairIdxEquiv k).eq_symm_apply.mp h.symm
      simp [h']

private lemma sum_size2_sub_one_flattenPair {k : ℕ} [NeZero k]
    (p : MaxTimesMat k × MaxTimesMat k) :
    (∑ idx : Fin (2 * k ^ 2), (size2Nat (flattenPairEquiv k p idx : ℕ) - 1)) + (4 * k ^ 2 - 2) =
      size2MatMaxTimes p.1 + size2MatMaxTimes p.2 := by
  have happL : ∀ idx : Fin (k ^ 2),
      flattenPairEquiv k p (pairIdxEquiv k (Sum.inl idx)) = flattenMatEquiv k p.1 idx :=
    fun idx ↦ by
      change (match (pairIdxEquiv k).symm (pairIdxEquiv k (Sum.inl idx)) with
        | Sum.inl r => flattenMatEquiv k p.1 r
        | Sum.inr r => flattenMatEquiv k p.2 r) = flattenMatEquiv k p.1 idx
      simp
  have happR : ∀ idx : Fin (k ^ 2),
      flattenPairEquiv k p (pairIdxEquiv k (Sum.inr idx)) = flattenMatEquiv k p.2 idx :=
    fun idx ↦ by
      change (match (pairIdxEquiv k).symm (pairIdxEquiv k (Sum.inr idx)) with
        | Sum.inl r => flattenMatEquiv k p.1 r
        | Sum.inr r => flattenMatEquiv k p.2 r) = flattenMatEquiv k p.2 idx
      simp
  have hsum : (∑ idx : Fin (2 * k ^ 2), (size2Nat (flattenPairEquiv k p idx : ℕ) - 1)) =
      (∑ idx : Fin (k ^ 2), (size2Nat (flattenMatEquiv k p.1 idx : ℕ) - 1)) +
        (∑ idx : Fin (k ^ 2), (size2Nat (flattenMatEquiv k p.2 idx : ℕ) - 1)) := by
    rw [← Fintype.sum_equiv (pairIdxEquiv k)
      (fun s ↦ size2Nat (flattenPairEquiv k p (pairIdxEquiv k s) : ℕ) - 1)
      (fun idx ↦ size2Nat (flattenPairEquiv k p idx : ℕ) - 1) (fun _ ↦ rfl),
      Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun idx _ ↦ by rw [happL]
    · refine Finset.sum_congr rfl fun idx _ ↦ by rw [happR]
  have h1 := sum_size2_sub_one_flattenMat p.1
  have h2 := sum_size2_sub_one_flattenMat p.2
  have hk2 : 1 ≤ k ^ 2 := by
    have hk : 1 ≤ k := NeZero.pos k
    nlinarith
  omega

/-! ### Section 5.1: Exact Stars-and-Bars Cardinality of $M_l$ and $N_r$ -/

/-- Set $M_l = \{A \in \mathcal{M}_{\max,\times}^k : \mathrm{size}_2(A) = l\}$ of $k \times k$
positive integer matrices of binary size $l$. -/
def matSize2Set (k l : ℕ) : Set (MaxTimesMat k) :=
  {A | size2MatMaxTimes A = l}

lemma matSize2Set_def (k l : ℕ) :
    matSize2Set k l = {A | size2MatMaxTimes A = l} := rfl

@[simp, grind =]
lemma mem_matSize2Set_iff {k l : ℕ} {A : MaxTimesMat k} :
    A ∈ matSize2Set k l ↔ size2MatMaxTimes A = l := Iff.rfl

/-- Every positive integer $k \times k$ matrix has binary size at least $2k^2 - 1$, so
`matSize2Set k l` is empty when `l < 2 * k ^ 2 - 1`. -/
theorem matSize2Set_eq_empty_of_lt {k l : ℕ} (hl : l < 2 * k ^ 2 - 1) :
    matSize2Set k l = ∅ := by
  ext A
  simp only [mem_matSize2Set_iff, Set.mem_empty_iff_false, iff_false]
  have hle := two_mul_sq_sub_one_le_size2MatMaxTimes A
  omega

/-- Finiteness of the binary-size matrix slice `matSize2Set k l`. -/
theorem finite_matSize2Set (k l : ℕ) [NeZero k] : (matSize2Set k l).Finite := by
  by_cases hl : l < 2 * k ^ 2 - 1
  · rw [matSize2Set_eq_empty_of_lt hl]
    exact Set.finite_empty
  · have hk2 : 1 ≤ k ^ 2 := by
      have hk : 1 ≤ k := NeZero.pos k
      nlinarith
    have hfin := (finite_and_ncard_pnatTupleSize2SumSet hk2 (l + 1 - 2 * k ^ 2)).1
    refine (hfin.preimage (flattenMatEquiv k).injective.injOn).subset fun A hA ↦ ?_
    rw [mem_matSize2Set_iff] at hA
    rw [Set.mem_preimage, pnatTupleSize2SumSet, Set.mem_ofPred_eq]
    have hsum := sum_size2_sub_one_flattenMat A
    omega

/-- Exact stars-and-bars cardinality of `matSize2Set k l`: for $l \ge 2k^2 - 1$,
$|M_l| = 2^{l - 2k^2 + 1} \binom{l - k^2}{k^2 - 1}$. -/
theorem ncard_matSize2Set (k l : ℕ) [NeZero k] (hl : 2 * k ^ 2 - 1 ≤ l) :
    (matSize2Set k l).ncard = 2 ^ (l + 1 - 2 * k ^ 2) * Nat.choose (l - k ^ 2) (k ^ 2 - 1) := by
  have hk2 : 1 ≤ k ^ 2 := by
    have hk : 1 ≤ k := NeZero.pos k
    nlinarith
  have hbij : Set.BijOn (flattenMatEquiv k) (matSize2Set k l)
      (pnatTupleSize2SumSet (k ^ 2) (l + 1 - 2 * k ^ 2)) := by
    refine ⟨fun A hA ↦ ?_, (flattenMatEquiv k).injective.injOn, fun x hx ↦ ?_⟩
    · rw [mem_matSize2Set_iff] at hA
      rw [pnatTupleSize2SumSet, Set.mem_ofPred_eq]
      have hsum := sum_size2_sub_one_flattenMat A
      omega
    · refine ⟨(flattenMatEquiv k).symm x, ?_, (flattenMatEquiv k).apply_symm_apply x⟩
      rw [mem_matSize2Set_iff]
      rw [pnatTupleSize2SumSet, Set.mem_ofPred_eq] at hx
      have hsum := sum_size2_sub_one_flattenMat ((flattenMatEquiv k).symm x)
      rw [(flattenMatEquiv k).apply_symm_apply] at hsum
      omega
  rw [hbij.ncard_eq, (finite_and_ncard_pnatTupleSize2SumSet hk2 (l + 1 - 2 * k ^ 2)).2]
  have hchoose : l + 1 - 2 * k ^ 2 + k ^ 2 - 1 = l - k ^ 2 := by omega
  rw [hchoose]

/-- Nonemptiness of `matSize2Set k l` for every $l \ge 2k^2 - 1$. -/
theorem nonempty_matSize2Set {k l : ℕ} [NeZero k] (hl : 2 * k ^ 2 - 1 ≤ l) :
    (matSize2Set k l).Nonempty := by
  rw [← Set.ncard_pos (finite_matSize2Set k l), ncard_matSize2Set k l hl]
  have hk2 : 1 ≤ k ^ 2 := by
    have hk : 1 ≤ k := NeZero.pos k
    nlinarith
  exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.choose_pos (by omega))

/-- Monotonicity of `|M_l|` with respect to `l`. -/
theorem ncard_matSize2Set_mono {k l₁ l₂ : ℕ} [NeZero k] (h : l₁ ≤ l₂) :
    (matSize2Set k l₁).ncard ≤ (matSize2Set k l₂).ncard := by
  by_cases hl₁ : l₁ < 2 * k ^ 2 - 1
  · rw [matSize2Set_eq_empty_of_lt hl₁, Set.ncard_empty]
    exact Nat.zero_le _
  · push Not at hl₁
    rw [ncard_matSize2Set k l₁ hl₁, ncard_matSize2Set k l₂ (hl₁.trans h)]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.choose_le_choose (k ^ 2 - 1) (by omega))

/-- Set $N_r = \{(X, Y) \in (\mathcal{M}_{\max,\times}^k)^2 :
\mathrm{size}_2(X) + \mathrm{size}_2(Y) = r\}$ of matrix pairs with binary-size sum $r$. -/
def pairSumSize2Set (k r : ℕ) : Set (MaxTimesMat k × MaxTimesMat k) :=
  {p | size2MatMaxTimes p.1 + size2MatMaxTimes p.2 = r}

lemma pairSumSize2Set_def (k r : ℕ) :
    pairSumSize2Set k r = {p | size2MatMaxTimes p.1 + size2MatMaxTimes p.2 = r} := rfl

@[simp, grind =]
lemma mem_pairSumSize2Set_iff {k r : ℕ} {p : MaxTimesMat k × MaxTimesMat k} :
    p ∈ pairSumSize2Set k r ↔ size2MatMaxTimes p.1 + size2MatMaxTimes p.2 = r := Iff.rfl

/-- Every pair `(X, Y)` of $k \times k$ positive integer matrices has binary-size sum at least
$4k^2 - 2$, so `pairSumSize2Set k r` is empty when `r < 4 * k ^ 2 - 2`. -/
theorem pairSumSize2Set_eq_empty_of_lt {k r : ℕ} (hr : r < 4 * k ^ 2 - 2) :
    pairSumSize2Set k r = ∅ := by
  ext p
  simp only [mem_pairSumSize2Set_iff, Set.mem_empty_iff_false, iff_false]
  rcases eq_or_ne k 0 with rfl | hk0
  · omega
  · have hk2 : 1 ≤ k ^ 2 := by
      have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
      nlinarith
    have h1 := two_mul_sq_sub_one_le_size2MatMaxTimes p.1
    have h2 := two_mul_sq_sub_one_le_size2MatMaxTimes p.2
    omega

/-- Finiteness of the matrix-pair binary-size sum slice `pairSumSize2Set k r`. -/
theorem finite_pairSumSize2Set (k r : ℕ) [NeZero k] : (pairSumSize2Set k r).Finite := by
  by_cases hr : r < 4 * k ^ 2 - 2
  · rw [pairSumSize2Set_eq_empty_of_lt hr]
    exact Set.finite_empty
  · have hk2 : 1 ≤ 2 * k ^ 2 := by
      have hk : 1 ≤ k := NeZero.pos k
      nlinarith
    have hfin := (finite_and_ncard_pnatTupleSize2SumSet hk2 (r + 2 - 4 * k ^ 2)).1
    refine (hfin.preimage (flattenPairEquiv k).injective.injOn).subset fun p hp ↦ ?_
    rw [mem_pairSumSize2Set_iff] at hp
    rw [Set.mem_preimage, pnatTupleSize2SumSet, Set.mem_ofPred_eq]
    have hsum := sum_size2_sub_one_flattenPair p
    omega

/-- Exact stars-and-bars cardinality of `pairSumSize2Set k r`: for $r \ge 4k^2 - 2$,
$|N_r| = 2^{r - 4k^2 + 2} \binom{r - 2k^2 + 1}{2k^2 - 1}$. -/
theorem ncard_pairSumSize2Set (k r : ℕ) [NeZero k] (hr : 4 * k ^ 2 - 2 ≤ r) :
    (pairSumSize2Set k r).ncard =
      2 ^ (r + 2 - 4 * k ^ 2) * Nat.choose (r + 1 - 2 * k ^ 2) (2 * k ^ 2 - 1) := by
  have hk2 : 1 ≤ k ^ 2 := by
    have hk : 1 ≤ k := NeZero.pos k
    nlinarith
  have h2k2 : 1 ≤ 2 * k ^ 2 := by omega
  have hbij : Set.BijOn (flattenPairEquiv k) (pairSumSize2Set k r)
      (pnatTupleSize2SumSet (2 * k ^ 2) (r + 2 - 4 * k ^ 2)) := by
    refine ⟨fun p hp ↦ ?_, (flattenPairEquiv k).injective.injOn, fun x hx ↦ ?_⟩
    · rw [mem_pairSumSize2Set_iff] at hp
      rw [pnatTupleSize2SumSet, Set.mem_ofPred_eq]
      have hsum := sum_size2_sub_one_flattenPair p
      omega
    · refine ⟨(flattenPairEquiv k).symm x, ?_, (flattenPairEquiv k).apply_symm_apply x⟩
      rw [mem_pairSumSize2Set_iff]
      rw [pnatTupleSize2SumSet, Set.mem_ofPred_eq] at hx
      have hsum := sum_size2_sub_one_flattenPair ((flattenPairEquiv k).symm x)
      rw [(flattenPairEquiv k).apply_symm_apply] at hsum
      omega
  rw [hbij.ncard_eq, (finite_and_ncard_pnatTupleSize2SumSet h2k2 (r + 2 - 4 * k ^ 2)).2]
  have hchoose : r + 2 - 4 * k ^ 2 + 2 * k ^ 2 - 1 = r + 1 - 2 * k ^ 2 := by omega
  rw [hchoose]

/-- Specialized stars-and-bars cardinality of $N_{l + 2k^2 - 1}$: for $l \ge 2k^2 - 1$,
$|N_{l + 2k^2 - 1}| = 2^{l - 2k^2 + 1} \binom{l}{2k^2 - 1}$. -/
theorem ncard_pairSumSize2Set_shift (k l : ℕ) [NeZero k] (hl : 2 * k ^ 2 - 1 ≤ l) :
    (pairSumSize2Set k (l + 2 * k ^ 2 - 1)).ncard =
      2 ^ (l + 1 - 2 * k ^ 2) * Nat.choose l (2 * k ^ 2 - 1) := by
  have hk2 : 1 ≤ k ^ 2 := by
    have hk : 1 ≤ k := NeZero.pos k
    nlinarith
  rw [ncard_pairSumSize2Set k (l + 2 * k ^ 2 - 1) (by omega)]
  have hexp : l + 2 * k ^ 2 - 1 + 2 - 4 * k ^ 2 = l + 1 - 2 * k ^ 2 := by omega
  have hup : l + 2 * k ^ 2 - 1 + 1 - 2 * k ^ 2 = l := by omega
  rw [hexp, hup]

/-- Monotonicity of `|N_r|` with respect to `r`. -/
theorem ncard_pairSumSize2Set_mono {k r₁ r₂ : ℕ} [NeZero k] (h : r₁ ≤ r₂) :
    (pairSumSize2Set k r₁).ncard ≤ (pairSumSize2Set k r₂).ncard := by
  by_cases hr₁ : r₁ < 4 * k ^ 2 - 2
  · rw [pairSumSize2Set_eq_empty_of_lt hr₁, Set.ncard_empty]
    exact Nat.zero_le _
  · push Not at hr₁
    rw [ncard_pairSumSize2Set k r₁ hr₁, ncard_pairSumSize2Set k r₂ (hr₁.trans h)]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.choose_le_choose (2 * k ^ 2 - 1) (by omega))

/-! ### Section 5.2: Product Binary-Size Bound — Lemma 13 -/

/-- Binary-size lower bound for tropical max-times matrix multiplication: for any $k \times k$
positive integer matrices $X$ and $Y$,
$\mathrm{size}_2(X) + \mathrm{size}_2(Y) \le \mathrm{size}_2(X \otimes Y) + 2k^2 - 1$. -/
theorem size2MatMaxTimes_add_le_mulMaxTimes {k : ℕ} [NeZero k] (X Y : MaxTimesMat k) :
    size2MatMaxTimes X + size2MatMaxTimes Y ≤
      size2MatMaxTimes (mulMaxTimes X Y) + 2 * k ^ 2 - 1 := by
  let A := mulMaxTimes X Y
  have hentry : ∀ i j l : Fin k,
      size2Nat (X i l : ℕ) + size2Nat (Y l j : ℕ) ≤ size2Nat (A i j : ℕ) + 1 := fun i j l ↦ by
    have hprod : (X i l : ℕ) * (Y l j : ℕ) ≤ (A i j : ℕ) := by
      rw [coe_mulMaxTimes_apply]
      exact Finset.le_sup' (fun l' : Fin k ↦ (X i l' : ℕ) * (Y l' j : ℕ)) (Finset.mem_univ l)
    have hmono : size2Nat ((X i l * Y l j : ℕ+) : ℕ) ≤ size2Nat (A i j : ℕ) :=
      size2Nat_mono hprod
    have hlo := size2Nat_add_sub_one_le_mul (X i l) (Y l j)
    omega
  have hsum_cyc :
      (∑ i : Fin k, ∑ j : Fin k, size2Nat (X i (i + j) : ℕ)) +
        (∑ i : Fin k, ∑ j : Fin k, size2Nat (Y (i + j) j : ℕ)) ≤
        (∑ i : Fin k, ∑ j : Fin k, size2Nat (A i j : ℕ)) + k ^ 2 := by
    have h1 : (∑ i : Fin k, ∑ j : Fin k,
          (size2Nat (X i (i + j) : ℕ) + size2Nat (Y (i + j) j : ℕ))) ≤
        ∑ i : Fin k, ∑ j : Fin k, (size2Nat (A i j : ℕ) + 1) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j (i + j)
    have hL : (∑ i : Fin k, ∑ j : Fin k,
          (size2Nat (X i (i + j) : ℕ) + size2Nat (Y (i + j) j : ℕ))) =
        (∑ i : Fin k, ∑ j : Fin k, size2Nat (X i (i + j) : ℕ)) +
          (∑ i : Fin k, ∑ j : Fin k, size2Nat (Y (i + j) j : ℕ)) := by
      simp_rw [Finset.sum_add_distrib]
    have hR : (∑ i : Fin k, ∑ j : Fin k, (size2Nat (A i j : ℕ) + 1)) =
        (∑ i : Fin k, ∑ j : Fin k, size2Nat (A i j : ℕ)) + k ^ 2 := by
      simp_rw [Finset.sum_add_distrib]
      have hones : (∑ _i : Fin k, ∑ _j : Fin k, (1 : ℕ)) = k ^ 2 := by simp [sq]
      rw [hones]
    omega
  have hX : (∑ i : Fin k, ∑ j : Fin k, size2Nat (X i (i + j) : ℕ)) =
      ∑ i : Fin k, ∑ j : Fin k, size2Nat (X i j : ℕ) :=
    Finset.sum_congr rfl fun i _ ↦
      Fintype.sum_equiv (Equiv.addLeft i)
        (fun j ↦ size2Nat (X i (i + j) : ℕ))
        (fun l ↦ size2Nat (X i l : ℕ)) (fun _ ↦ rfl)
  have hY : (∑ i : Fin k, ∑ j : Fin k, size2Nat (Y (i + j) j : ℕ)) =
      ∑ i : Fin k, ∑ j : Fin k, size2Nat (Y i j : ℕ) := by
    rw [Finset.sum_comm]
    have hinner : (∑ j : Fin k, ∑ i : Fin k, size2Nat (Y (i + j) j : ℕ)) =
        ∑ j : Fin k, ∑ l : Fin k, size2Nat (Y l j : ℕ) :=
      Finset.sum_congr rfl fun j _ ↦
        Fintype.sum_equiv (Equiv.addRight j)
          (fun i ↦ size2Nat (Y (i + j) j : ℕ))
          (fun l ↦ size2Nat (Y l j : ℕ)) (fun _ ↦ rfl)
    rw [hinner, Finset.sum_comm]
  have hk2 : 1 ≤ k ^ 2 := by
    have hk : 1 ≤ k := NeZero.pos k
    nlinarith
  rw [hX, hY] at hsum_cyc
  rw [size2MatMaxTimes_def X, size2MatMaxTimes_def Y, size2MatMaxTimes_def A]
  omega

/-! ### Section 5.3: High-Factorization Matrix Slice Bounds — Lemma 14 -/

/-- Subset $S_{l, B} = \{A \in M_l : |\mathrm{V}(X \otimes Y = A)| > B\}$ of matrices of binary
size $l$ admitting strictly more than $B$ max-times factorizations. -/
def highFactorMatSet (k l B : ℕ) [NeZero k] : Set (MaxTimesMat k) :=
  {A ∈ matSize2Set k l | B < (factorPairsMaxTimes A).ncard}

lemma highFactorMatSet_def (k l B : ℕ) [NeZero k] :
    highFactorMatSet k l B = {A ∈ matSize2Set k l | B < (factorPairsMaxTimes A).ncard} := rfl

@[simp, grind =]
lemma mem_highFactorMatSet_iff {k l B : ℕ} [NeZero k] {A : MaxTimesMat k} :
    A ∈ highFactorMatSet k l B ↔ A ∈ matSize2Set k l ∧ B < (factorPairsMaxTimes A).ncard :=
  Iff.rfl

/-- Finiteness of `highFactorMatSet k l B`. -/
theorem finite_highFactorMatSet (k l B : ℕ) [NeZero k] : (highFactorMatSet k l B).Finite :=
  (finite_matSize2Set k l).subset fun _ h ↦ h.1

private lemma choose_two_mul_sq_sub_one_le (k l : ℕ) [NeZero k] :
    Nat.choose l (2 * k ^ 2 - 1) ≤ l ^ (k ^ 2) * Nat.choose (l - k ^ 2) (k ^ 2 - 1) := by
  have hk2 : 1 ≤ k ^ 2 := by
    have hk : 1 ≤ k := NeZero.pos k
    nlinarith
  have hkm : k ^ 2 ≤ 2 * k ^ 2 - 1 := by omega
  have hsub : 2 * k ^ 2 - 1 - k ^ 2 = k ^ 2 - 1 := by omega
  have hsplit := Nat.descFactorial_mul_descFactorial (n := l) hkm
  rw [hsub, mul_comm] at hsplit
  have hfact_le : Nat.factorial (k ^ 2 - 1) ≤ Nat.factorial (2 * k ^ 2 - 1) :=
    Nat.factorial_le (by omega)
  have hchain : Nat.factorial (2 * k ^ 2 - 1) * Nat.choose l (2 * k ^ 2 - 1) ≤
      Nat.factorial (2 * k ^ 2 - 1) * (l ^ (k ^ 2) * Nat.choose (l - k ^ 2) (k ^ 2 - 1)) :=
    calc Nat.factorial (2 * k ^ 2 - 1) * Nat.choose l (2 * k ^ 2 - 1)
      _ = l.descFactorial (2 * k ^ 2 - 1) :=
        (Nat.descFactorial_eq_factorial_mul_choose l (2 * k ^ 2 - 1)).symm
      _ = l.descFactorial (k ^ 2) * (l - k ^ 2).descFactorial (k ^ 2 - 1) := hsplit.symm
      _ = l.descFactorial (k ^ 2) *
            (Nat.factorial (k ^ 2 - 1) * Nat.choose (l - k ^ 2) (k ^ 2 - 1)) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose (l - k ^ 2) (k ^ 2 - 1)]
      _ ≤ l ^ (k ^ 2) *
            (Nat.factorial (2 * k ^ 2 - 1) * Nat.choose (l - k ^ 2) (k ^ 2 - 1)) :=
        Nat.mul_le_mul (Nat.descFactorial_le_pow l (k ^ 2))
          (Nat.mul_le_mul_right _ hfact_le)
      _ = Nat.factorial (2 * k ^ 2 - 1) * (l ^ (k ^ 2) * Nat.choose (l - k ^ 2) (k ^ 2 - 1)) := by
        ring
  exact Nat.le_of_mul_le_mul_left hchain (Nat.factorial_pos _)

/-- Cleared-denominator upper bound on `|S_{l, B}|`: for every $l \le m$ and $B \in \mathbb{N}$,
$B \cdot |S_{l, B}| \le m^{k^2 + 1} \cdot |M_l|$. -/
theorem mul_ncard_highFactorMatSet_le {k l m B : ℕ} [NeZero k] (hlm : l ≤ m) :
    B * (highFactorMatSet k l B).ncard ≤ m ^ (k ^ 2 + 1) * (matSize2Set k l).ncard := by
  by_cases hl : l < 2 * k ^ 2 - 1
  · have hempM := matSize2Set_eq_empty_of_lt hl
    have hempS : highFactorMatSet k l B = ∅ :=
      Set.eq_empty_of_subset (fun _ h ↦ h.1) hempM
    rw [hempM, hempS, Set.ncard_empty, mul_zero, mul_zero]
  · push Not at hl
    classical
    let Sfin : Finset (MaxTimesMat k) := (finite_highFactorMatSet k l B).toFinset
    let K : Set (MaxTimesMat k × MaxTimesMat k) := ⋃ A ∈ Sfin, factorPairsMaxTimes A
    let L : Set (MaxTimesMat k × MaxTimesMat k) :=
      ⋃ r ∈ Finset.Icc (4 * k ^ 2 - 2) (l + 2 * k ^ 2 - 1), pairSumSize2Set k r
    have hdisjK : ∀ A₁ ∈ Sfin, ∀ A₂ ∈ Sfin, A₁ ≠ A₂ →
        Disjoint (factorPairsMaxTimes A₁) (factorPairsMaxTimes A₂) :=
      fun A₁ _ A₂ _ hne ↦ Set.disjoint_iff.mpr fun p ⟨h₁, h₂⟩ ↦ by
        rw [mem_factorPairsMaxTimes_iff] at h₁ h₂
        exact hne (h₁.symm.trans h₂)
    have hcardK : K.ncard = ∑ A ∈ Sfin, (factorPairsMaxTimes A).ncard :=
      ncard_biUnion_finset Sfin factorPairsMaxTimes
        (fun A _ ↦ finite_factorPairsMaxTimes A) hdisjK
    have hBS : B * (highFactorMatSet k l B).ncard ≤ K.ncard := by
      rw [Set.ncard_eq_toFinset_card _ (finite_highFactorMatSet k l B), hcardK]
      calc B * Sfin.card
        _ = ∑ _A ∈ Sfin, B := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ A ∈ Sfin, (factorPairsMaxTimes A).ncard := by
          refine Finset.sum_le_sum fun A hA ↦ ?_
          have hmem : A ∈ highFactorMatSet k l B := (Set.Finite.mem_toFinset _).mp hA
          exact hmem.2.le
    have hfinL : L.Finite :=
      finite_biUnion_finset (Finset.Icc (4 * k ^ 2 - 2) (l + 2 * k ^ 2 - 1))
        (pairSumSize2Set k) (fun r _ ↦ finite_pairSumSize2Set k r)
    have hKL : K ⊆ L := by
      intro p hp
      simp only [K, Set.mem_iUnion] at hp
      rcases hp with ⟨A, hA, hpA⟩
      have hmemS : A ∈ highFactorMatSet k l B := (Set.Finite.mem_toFinset _).mp hA
      have hlA : size2MatMaxTimes A = l := hmemS.1
      rw [mem_factorPairsMaxTimes_iff] at hpA
      have hle_sum : size2MatMaxTimes p.1 + size2MatMaxTimes p.2 ≤ l + 2 * k ^ 2 - 1 := by
        have h13 := size2MatMaxTimes_add_le_mulMaxTimes p.1 p.2
        rw [hpA, hlA] at h13
        exact h13
      have hk2 : 1 ≤ k ^ 2 := by
        have hk : 1 ≤ k := NeZero.pos k
        nlinarith
      have hlo1 := two_mul_sq_sub_one_le_size2MatMaxTimes p.1
      have hlo2 := two_mul_sq_sub_one_le_size2MatMaxTimes p.2
      have hmemIcc : size2MatMaxTimes p.1 + size2MatMaxTimes p.2 ∈
          Finset.Icc (4 * k ^ 2 - 2) (l + 2 * k ^ 2 - 1) :=
        Finset.mem_Icc.mpr ⟨by omega, hle_sum⟩
      exact Set.mem_biUnion hmemIcc rfl
    have hdisjL : ∀ r₁ ∈ Finset.Icc (4 * k ^ 2 - 2) (l + 2 * k ^ 2 - 1),
        ∀ r₂ ∈ Finset.Icc (4 * k ^ 2 - 2) (l + 2 * k ^ 2 - 1), r₁ ≠ r₂ →
        Disjoint (pairSumSize2Set k r₁) (pairSumSize2Set k r₂) :=
      fun r₁ _ r₂ _ hne ↦ Set.disjoint_iff.mpr fun p ⟨h₁, h₂⟩ ↦ hne (h₁.symm.trans h₂)
    have hcardL : L.ncard ≤ m * (pairSumSize2Set k (l + 2 * k ^ 2 - 1)).ncard := by
      rw [ncard_biUnion_finset (Finset.Icc (4 * k ^ 2 - 2) (l + 2 * k ^ 2 - 1))
        (pairSumSize2Set k) (fun r _ ↦ finite_pairSumSize2Set k r) hdisjL]
      have hsum_le : (∑ r ∈ Finset.Icc (4 * k ^ 2 - 2) (l + 2 * k ^ 2 - 1),
            (pairSumSize2Set k r).ncard) ≤
          (Finset.Icc (4 * k ^ 2 - 2) (l + 2 * k ^ 2 - 1)).card *
            (pairSumSize2Set k (l + 2 * k ^ 2 - 1)).ncard := by
        calc (∑ r ∈ Finset.Icc (4 * k ^ 2 - 2) (l + 2 * k ^ 2 - 1),
              (pairSumSize2Set k r).ncard)
          _ ≤ ∑ _r ∈ Finset.Icc (4 * k ^ 2 - 2) (l + 2 * k ^ 2 - 1),
              (pairSumSize2Set k (l + 2 * k ^ 2 - 1)).ncard :=
            Finset.sum_le_sum fun r hr ↦
              ncard_pairSumSize2Set_mono (Finset.mem_Icc.mp hr).2
          _ = (Finset.Icc (4 * k ^ 2 - 2) (l + 2 * k ^ 2 - 1)).card *
              (pairSumSize2Set k (l + 2 * k ^ 2 - 1)).ncard := by
            rw [Finset.sum_const, smul_eq_mul]
      have hk2 : 1 ≤ k ^ 2 := by
        have hk : 1 ≤ k := NeZero.pos k
        nlinarith
      have hcnt : (Finset.Icc (4 * k ^ 2 - 2) (l + 2 * k ^ 2 - 1)).card ≤ m := by
        rw [Nat.card_Icc]
        omega
      exact hsum_le.trans (Nat.mul_le_mul_right _ hcnt)
    have hN_le : (pairSumSize2Set k (l + 2 * k ^ 2 - 1)).ncard ≤
        m ^ (k ^ 2) * (matSize2Set k l).ncard := by
      rw [ncard_pairSumSize2Set_shift k l hl, ncard_matSize2Set k l hl]
      calc 2 ^ (l + 1 - 2 * k ^ 2) * Nat.choose l (2 * k ^ 2 - 1)
        _ ≤ 2 ^ (l + 1 - 2 * k ^ 2) * (l ^ (k ^ 2) * Nat.choose (l - k ^ 2) (k ^ 2 - 1)) :=
          Nat.mul_le_mul_left _ (choose_two_mul_sq_sub_one_le k l)
        _ = l ^ (k ^ 2) * (2 ^ (l + 1 - 2 * k ^ 2) * Nat.choose (l - k ^ 2) (k ^ 2 - 1)) := by
          ring
        _ ≤ m ^ (k ^ 2) * (2 ^ (l + 1 - 2 * k ^ 2) * Nat.choose (l - k ^ 2) (k ^ 2 - 1)) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hlm (k ^ 2))
    calc B * (highFactorMatSet k l B).ncard
      _ ≤ K.ncard := hBS
      _ ≤ L.ncard := Set.ncard_le_ncard hKL hfinL
      _ ≤ m * (pairSumSize2Set k (l + 2 * k ^ 2 - 1)).ncard := hcardL
      _ ≤ m * (m ^ (k ^ 2) * (matSize2Set k l).ncard) := Nat.mul_le_mul_left m hN_le
      _ = m ^ (k ^ 2 + 1) * (matSize2Set k l).ncard := by rw [← mul_assoc, ← pow_succ']

/-- Real-valued upper bound on `|S_{l, B}|` for any positive threshold $B > 0$ and $l \le m$:
$|S_{l, B}| \le \frac{m^{k^2 + 1}}{B} \cdot |M_l|$. -/
theorem ncard_highFactorMatSet_le_of_pos {k l m B : ℕ} [NeZero k]
    (hlm : l ≤ m) (hB : 0 < B) :
    ((highFactorMatSet k l B).ncard : ℝ) ≤
      ((m : ℝ) ^ (k ^ 2 + 1) / (B : ℝ)) * ((matSize2Set k l).ncard : ℝ) := by
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hmul : (B : ℝ) * ((highFactorMatSet k l B).ncard : ℝ) ≤
      (m : ℝ) ^ (k ^ 2 + 1) * ((matSize2Set k l).ncard : ℝ) := by
    exact_mod_cast mul_ncard_highFactorMatSet_le (k := k) (B := B) hlm
  rw [div_mul_eq_mul_div, le_div_iff₀ hBpos]
  linarith

/-- Polynomial-threshold upper bound on `|S_{l, P(m)}|` for $l \le m$ and $P(m) > 0$:
$|S_{l, P(m)}| \le \frac{m^{k^2 + 1}}{P(m)} \cdot |M_l|$. -/
theorem ncard_highFactorMatSet_le {k l m : ℕ} [NeZero k] (P : Polynomial ℕ)
    (hlm : l ≤ m) (hP : 0 < P.eval m) :
    ((highFactorMatSet k l (P.eval m)).ncard : ℝ) ≤
      ((m : ℝ) ^ (k ^ 2 + 1) / ((P.eval m : ℕ) : ℝ)) * ((matSize2Set k l).ncard : ℝ) :=
  ncard_highFactorMatSet_le_of_pos hlm hP

/-! ### Section 5.4: Instance Slice Bounds & Negligibility — Lemma 15 -/

/-- Binary-size slice $U_m = \{I : \mathrm{size}_2(I) = m\}$ of max-times tropical
knapsack/subset-sum instances. -/
def instSize2Set (k m : ℕ) : Set (TropInst (MaxTimesMat k)) :=
  {I | size2InstMaxTimes I = m}

lemma instSize2Set_def (k m : ℕ) :
    instSize2Set k m = {I | size2InstMaxTimes I = m} := rfl

@[simp, grind =]
lemma mem_instSize2Set_iff {k m : ℕ} {I : TropInst (MaxTimesMat k)} :
    I ∈ instSize2Set k m ↔ size2InstMaxTimes I = m := Iff.rfl

/-- Every max-times instance has binary size at least $2k^2 - 1$, so `instSize2Set k m` is empty
when `m < 2 * k ^ 2 - 1`. -/
theorem instSize2Set_eq_empty_of_lt {k m : ℕ} (hm : m < 2 * k ^ 2 - 1) :
    instSize2Set k m = ∅ := by
  ext I
  simp only [mem_instSize2Set_iff, Set.mem_empty_iff_false, iff_false]
  have hle := two_mul_sq_sub_one_le_size2InstMaxTimes I
  omega

private lemma size2StratificationMaxTimes_stratum (k r : ℕ) [NeZero k] :
    (size2StratificationMaxTimes k).stratum r = instSize2Set k (r + (2 * k ^ 2 - 1)) := rfl

private lemma instSize2Set_eq_stratum {k m : ℕ} [NeZero k] (hm : 2 * k ^ 2 - 1 ≤ m) :
    instSize2Set k m = (size2StratificationMaxTimes k).stratum (m - (2 * k ^ 2 - 1)) := by
  rw [size2StratificationMaxTimes_stratum, Nat.sub_add_cancel hm]

/-- Finiteness of the binary-size instance slice `instSize2Set k m`. -/
theorem finite_instSize2Set (k m : ℕ) [NeZero k] : (instSize2Set k m).Finite := by
  by_cases hm : m < 2 * k ^ 2 - 1
  · rw [instSize2Set_eq_empty_of_lt hm]
    exact Set.finite_empty
  · push Not at hm
    rw [instSize2Set_eq_stratum hm]
    exact (size2StratificationMaxTimes k).finite _

/-- Nonemptiness of `instSize2Set k m` for every $m \ge 2k^2 - 1$. -/
theorem nonempty_instSize2Set {k m : ℕ} [NeZero k] (hm : 2 * k ^ 2 - 1 ≤ m) :
    (instSize2Set k m).Nonempty := by
  rw [instSize2Set_eq_stratum hm]
  exact (size2StratificationMaxTimes k).nonempty _

/-- Positive cardinality of `instSize2Set k m` for every $m \ge 2k^2 - 1$. -/
theorem ncard_instSize2Set_pos {k m : ℕ} [NeZero k] (hm : 2 * k ^ 2 - 1 ≤ m) :
    0 < (instSize2Set k m).ncard := by
  rw [instSize2Set_eq_stratum hm]
  exact (size2StratificationMaxTimes k).ncard_pos _

/-- Subset $R_{m, B} = \{I \in U_m : |\mathrm{V}(X \otimes Y = C)| > B\}$ of instances of binary
size $m$ whose target matrix $C$ admits strictly more than $B$ max-times factorizations. -/
def highFactorInstSet (k m B : ℕ) [NeZero k] : Set (TropInst (MaxTimesMat k)) :=
  {I ∈ instSize2Set k m | B < (factorPairsMaxTimes I.target).ncard}

lemma highFactorInstSet_def (k m B : ℕ) [NeZero k] :
    highFactorInstSet k m B = {I ∈ instSize2Set k m | B < (factorPairsMaxTimes I.target).ncard} :=
  rfl

@[simp, grind =]
lemma mem_highFactorInstSet_iff {k m B : ℕ} [NeZero k] {I : TropInst (MaxTimesMat k)} :
    I ∈ highFactorInstSet k m B ↔
      I ∈ instSize2Set k m ∧ B < (factorPairsMaxTimes I.target).ncard := Iff.rfl

/-- Finiteness of `highFactorInstSet k m B`. -/
theorem finite_highFactorInstSet (k m B : ℕ) [NeZero k] : (highFactorInstSet k m B).Finite :=
  (finite_instSize2Set k m).subset fun _ h ↦ h.1

private def weightListSize2Set (k s : ℕ) : Set (List (MaxTimesMat k)) :=
  {ws | (ws.map size2MatMaxTimes).sum + ws.length = s}

private def tropInstProdEquiv (M : Type*) : TropInst M ≃ List M × M where
  toFun I := (I.weights, I.target)
  invFun p := ⟨p.1, p.2⟩
  left_inv I := by cases I; rfl
  right_inv p := by cases p; rfl

private lemma ncard_inst_targetSlice_eq (k m l : ℕ) (hlm : l ≤ m)
    (T : Set (MaxTimesMat k)) :
    {I ∈ instSize2Set k m | I.target ∈ T ∧ size2MatMaxTimes I.target = l}.ncard =
      (weightListSize2Set k (m - l)).ncard * (T ∩ matSize2Set k l).ncard := by
  have hbij : Set.BijOn (tropInstProdEquiv (MaxTimesMat k))
      {I ∈ instSize2Set k m | I.target ∈ T ∧ size2MatMaxTimes I.target = l}
      (weightListSize2Set k (m - l) ×ˢ (T ∩ matSize2Set k l)) := by
    refine ⟨fun I ⟨hmI, hT, hlI⟩ ↦ ?_, (tropInstProdEquiv _).injective.injOn,
      fun ⟨ws, C⟩ ⟨hws, hCT, hlC⟩ ↦ ?_⟩
    · rw [mem_instSize2Set_iff, size2InstMaxTimes_def] at hmI
      refine ⟨?_, hT, hlI⟩
      rw [weightListSize2Set, Set.mem_ofPred_eq]
      change (I.weights.map size2MatMaxTimes).sum + I.weights.length = m - l
      omega
    · refine ⟨⟨ws, C⟩, ⟨?_, hCT, hlC⟩, rfl⟩
      rw [mem_instSize2Set_iff, size2InstMaxTimes_def]
      rw [weightListSize2Set, Set.mem_ofPred_eq] at hws
      rw [mem_matSize2Set_iff] at hlC
      dsimp only at hws hlC ⊢
      omega
  rw [hbij.ncard_eq, Set.ncard_prod]

/-- Cleared-denominator upper bound on `|R_{m, B}|`: for every $m, B \in \mathbb{N}$,
$B \cdot |R_{m, B}| \le m^{k^2 + 1} \cdot |U_m|$. -/
theorem mul_ncard_highFactorInstSet_le {k m B : ℕ} [NeZero k] :
    B * (highFactorInstSet k m B).ncard ≤ m ^ (k ^ 2 + 1) * (instSize2Set k m).ncard := by
  by_cases hm : m < 2 * k ^ 2 - 1
  · have hempU := instSize2Set_eq_empty_of_lt hm
    have hempR : highFactorInstSet k m B = ∅ :=
      Set.eq_empty_of_subset (fun _ h ↦ h.1) hempU
    rw [hempU, hempR, Set.ncard_empty, mul_zero, mul_zero]
  · push Not at hm
    let Uslice : ℕ → Set (TropInst (MaxTimesMat k)) :=
      fun l ↦ {I ∈ instSize2Set k m | I.target ∈ Set.univ ∧ size2MatMaxTimes I.target = l}
    let Rslice : ℕ → Set (TropInst (MaxTimesMat k)) :=
      fun l ↦ {I ∈ instSize2Set k m |
        I.target ∈ highFactorMatSet k l B ∧ size2MatMaxTimes I.target = l}
    have hUeq : instSize2Set k m = ⋃ l ∈ Finset.Icc (2 * k ^ 2 - 1) m, Uslice l := by
      ext I
      simp only [Uslice, Set.mem_iUnion, Finset.mem_Icc, Set.mem_sep_iff, Set.mem_univ, true_and]
      refine ⟨fun hI ↦ ?_, fun ⟨_, _, hI, _⟩ ↦ hI⟩
      have hlo := two_mul_sq_sub_one_le_size2MatMaxTimes I.target
      have hhi : size2MatMaxTimes I.target ≤ m := by
        rw [mem_instSize2Set_iff, size2InstMaxTimes_def] at hI
        omega
      exact ⟨size2MatMaxTimes I.target, ⟨hlo, hhi⟩, hI, rfl⟩
    have hReq : highFactorInstSet k m B = ⋃ l ∈ Finset.Icc (2 * k ^ 2 - 1) m, Rslice l := by
      ext I
      simp only [Rslice, mem_highFactorInstSet_iff, mem_highFactorMatSet_iff, mem_matSize2Set_iff,
        Set.mem_iUnion, Finset.mem_Icc, Set.mem_sep_iff]
      refine ⟨fun ⟨hI, hB⟩ ↦ ?_, fun ⟨_, _, hI, ⟨_, hB⟩, _⟩ ↦ ⟨hI, hB⟩⟩
      have hlo := two_mul_sq_sub_one_le_size2MatMaxTimes I.target
      have hhi : size2MatMaxTimes I.target ≤ m := by
        rw [mem_instSize2Set_iff, size2InstMaxTimes_def] at hI
        omega
      exact ⟨size2MatMaxTimes I.target, ⟨hlo, hhi⟩, hI, ⟨rfl, hB⟩, rfl⟩
    have hUcard : (instSize2Set k m).ncard =
        ∑ l ∈ Finset.Icc (2 * k ^ 2 - 1) m,
          (weightListSize2Set k (m - l)).ncard * (matSize2Set k l).ncard := by
      conv_lhs => rw [hUeq]
      rw [ncard_biUnion_finset (Finset.Icc (2 * k ^ 2 - 1) m) Uslice
        (fun l _ ↦ (finite_instSize2Set k m).subset fun _ h ↦ h.1)
        (fun l₁ _ l₂ _ hne ↦ Set.disjoint_iff.mpr fun I ⟨h₁, h₂⟩ ↦ hne (h₁.2.2.symm.trans h₂.2.2))]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [ncard_inst_targetSlice_eq k m l (Finset.mem_Icc.mp hl).2 Set.univ, Set.univ_inter]
    have hRcard : (highFactorInstSet k m B).ncard =
        ∑ l ∈ Finset.Icc (2 * k ^ 2 - 1) m,
          (weightListSize2Set k (m - l)).ncard * (highFactorMatSet k l B).ncard := by
      conv_lhs => rw [hReq]
      rw [ncard_biUnion_finset (Finset.Icc (2 * k ^ 2 - 1) m) Rslice
        (fun l _ ↦ (finite_instSize2Set k m).subset fun _ h ↦ h.1)
        (fun l₁ _ l₂ _ hne ↦ Set.disjoint_iff.mpr fun I ⟨h₁, h₂⟩ ↦ hne (h₁.2.2.symm.trans h₂.2.2))]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hinter : highFactorMatSet k l B ∩ matSize2Set k l = highFactorMatSet k l B :=
        Set.inter_eq_self_of_subset_left fun _ h ↦ h.1
      rw [ncard_inst_targetSlice_eq k m l (Finset.mem_Icc.mp hl).2 (highFactorMatSet k l B), hinter]
    rw [hRcard, hUcard, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl ↦ ?_
    have h14 := mul_ncard_highFactorMatSet_le (k := k) (B := B) (Finset.mem_Icc.mp hl).2
    calc B * ((weightListSize2Set k (m - l)).ncard * (highFactorMatSet k l B).ncard)
      _ = (weightListSize2Set k (m - l)).ncard * (B * (highFactorMatSet k l B).ncard) := by ring
      _ ≤ (weightListSize2Set k (m - l)).ncard *
            (m ^ (k ^ 2 + 1) * (matSize2Set k l).ncard) := Nat.mul_le_mul_left _ h14
      _ = m ^ (k ^ 2 + 1) *
            ((weightListSize2Set k (m - l)).ncard * (matSize2Set k l).ncard) := by ring

/-- Density ratio upper bound for `highFactorInstSet k m B` when $m \ge 2k^2 - 1$ and $B > 0$:
$|R_{m, B}| / |U_m| \le m^{k^2 + 1} / B$. -/
theorem ncard_highFactorInstSet_div_le_of_pos {k m B : ℕ} [NeZero k]
    (hm : 2 * k ^ 2 - 1 ≤ m) (hB : 0 < B) :
    ((highFactorInstSet k m B).ncard : ℝ) / ((instSize2Set k m).ncard : ℝ) ≤
      (m : ℝ) ^ (k ^ 2 + 1) / (B : ℝ) := by
  have hUpos : (0 : ℝ) < ((instSize2Set k m).ncard : ℝ) :=
    Nat.cast_pos.mpr (ncard_instSize2Set_pos hm)
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  rw [div_le_div_iff₀ hUpos hBpos]
  have hmul : (B : ℝ) * ((highFactorInstSet k m B).ncard : ℝ) ≤
      (m : ℝ) ^ (k ^ 2 + 1) * ((instSize2Set k m).ncard : ℝ) := by
    exact_mod_cast mul_ncard_highFactorInstSet_le (k := k) (m := m) (B := B)
  linarith

/-- Polynomial-threshold density ratio bound on `|R_{m, P(m)}| / |U_m|` for $m \ge 2k^2 - 1$ and
$P(m) > 0$: $|R_{m, P(m)}| / |U_m| \le m^{k^2 + 1} / P(m)$. -/
theorem ncard_highFactorInstSet_div_le {k m : ℕ} [NeZero k] (P : Polynomial ℕ)
    (hm : 2 * k ^ 2 - 1 ≤ m) (hP : 0 < P.eval m) :
    ((highFactorInstSet k m (P.eval m)).ncard : ℝ) / ((instSize2Set k m).ncard : ℝ) ≤
      (m : ℝ) ^ (k ^ 2 + 1) / ((P.eval m : ℕ) : ℝ) :=
  ncard_highFactorInstSet_div_le_of_pos hm hP

/-! ### Section 5.5: Negligibility of the Bad Set $R$ and Reachable Solution Set Bounds -/

/-- Exceptional high-factorization set
$R = \{I : |\mathrm{V}(X \otimes Y = C)| > \mathrm{size}_2(I)^{k^2 + 2}\}$ on which the truncated
memoized algorithms may return ``don't know''. -/
def badGenericSet (k : ℕ) [NeZero k] : Set (TropInst (MaxTimesMat k)) :=
  {I | (size2InstMaxTimes I) ^ (k ^ 2 + 2) < (factorPairsMaxTimes I.target).ncard}

lemma badGenericSet_def (k : ℕ) [NeZero k] :
    badGenericSet k =
      {I | (size2InstMaxTimes I) ^ (k ^ 2 + 2) < (factorPairsMaxTimes I.target).ncard} := rfl

@[simp, grind =]
lemma mem_badGenericSet_iff {k : ℕ} [NeZero k] {I : TropInst (MaxTimesMat k)} :
    I ∈ badGenericSet k ↔
      (size2InstMaxTimes I) ^ (k ^ 2 + 2) < (factorPairsMaxTimes I.target).ncard := Iff.rfl

/-- Stratified union presentation $R = \bigcup_{m \in \mathbb{N}} R_{m, m^{k^2 + 2}}$. -/
theorem badGenericSet_eq_iUnion (k : ℕ) [NeZero k] :
    badGenericSet k = ⋃ m : ℕ, highFactorInstSet k m (m ^ (k ^ 2 + 2)) := by
  ext I
  simp only [mem_badGenericSet_iff, Set.mem_iUnion, mem_highFactorInstSet_iff, mem_instSize2Set_iff]
  exact ⟨fun h ↦ ⟨size2InstMaxTimes I, rfl, h⟩, fun ⟨_, hm, h⟩ ↦ hm ▸ h⟩

/-- The bad set $R$ has asymptotic density $0$ with respect to the binary-size stratification of
`TropInst (MaxTimesMat k)`. -/
theorem isNegligibleSet_badGenericSet (k : ℕ) [NeZero k] :
    IsNegligibleSet (size2StratificationMaxTimes k) (badGenericSet k) := by
  rw [isNegligibleSet_iff, hasAsymptoticDensity_iff]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (fun r ↦ by positivity) fun r ↦ ?_
  let m := r + (2 * k ^ 2 - 1)
  have hm_eq : r + (2 * k ^ 2 - 1) = m := rfl
  have hk2 : 1 ≤ k ^ 2 := by
    have hk : 1 ≤ k := NeZero.pos k
    nlinarith
  have hm : 2 * k ^ 2 - 1 ≤ m := by omega
  have hm_ge : r + 1 ≤ m := by omega
  have hm_pos : 0 < m := by omega
  have hinter : badGenericSet k ∩ (size2StratificationMaxTimes k).stratum r =
      highFactorInstSet k m (m ^ (k ^ 2 + 2)) := by
    rw [size2StratificationMaxTimes_stratum, hm_eq]
    ext I
    simp only [Set.mem_inter_iff, mem_badGenericSet_iff, mem_instSize2Set_iff,
      mem_highFactorInstSet_iff]
    refine ⟨fun ⟨hB, hmI⟩ ↦ ⟨hmI, ?_⟩, fun ⟨hmI, hB⟩ ↦ ⟨?_, hmI⟩⟩
    · rwa [← hmI]
    · rwa [hmI]
  rw [hinter, size2StratificationMaxTimes_stratum, hm_eq]
  let P : Polynomial ℕ := Polynomial.X ^ (k ^ 2 + 2)
  have hPeval : P.eval m = m ^ (k ^ 2 + 2) := by simp [P]
  have hPpos : 0 < P.eval m := by rw [hPeval]; exact Nat.pow_pos hm_pos
  have hbound := ncard_highFactorInstSet_div_le (k := k) P hm hPpos
  rw [hPeval] at hbound
  have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hpow_pos : (0 : ℝ) < (m : ℝ) ^ (k ^ 2 + 1) := pow_pos hmR_pos _
  have hsimp : (m : ℝ) ^ (k ^ 2 + 1) / ((m ^ (k ^ 2 + 2) : ℕ) : ℝ) = 1 / (m : ℝ) := by
    rw [Nat.cast_pow, show k ^ 2 + 2 = (k ^ 2 + 1) + 1 by ring, pow_succ (m : ℝ) (k ^ 2 + 1),
      ← div_div, div_self hpow_pos.ne']
  have hinv : 1 / (m : ℝ) ≤ 1 / ((r : ℝ) + 1) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact_mod_cast hm_ge
  exact hbound.trans (hsimp.le.trans hinv)

/-- The complement $U \setminus R$ of the bad set is generic (asymptotic density $1$) with respect
to `size2StratificationMaxTimes k`. -/
theorem isGenericSet_compl_badGenericSet (k : ℕ) [NeZero k] :
    IsGenericSet (size2StratificationMaxTimes k) (badGenericSet k)ᶜ := by
  rw [isGenericSet_iff_isNegligibleSet_compl, compl_compl]
  exact isNegligibleSet_badGenericSet k

/-- For any right-factor target $Y$ of $C$ (either $Y = C$ or $P \otimes Y = C$) and any matrix
$W$, the one-sided linear solution set $\mathrm{V}(W \otimes X = Y)$ injects into
$\mathrm{V}(X_1 \otimes X_2 = C)$ and therefore has cardinality at most
$|\mathrm{V}(X_1 \otimes X_2 = C)|$. -/
theorem ncard_linSolMaxTimes_le_ncard_factorPairsMaxTimes {k : ℕ} [NeZero k]
    {C Y : MaxTimesMat k} (hY : Y = C ∨ ∃ P : MaxTimesMat k, mulMaxTimes P Y = C)
    (W : MaxTimesMat k) :
    (linSolMaxTimes W Y).ncard ≤ (factorPairsMaxTimes C).ncard := by
  rcases hY with rfl | ⟨P, hPY⟩
  · refine Set.ncard_le_ncard_of_injOn (fun X ↦ (W, X)) (fun X hX ↦ ?_)
      (fun X₁ _ X₂ _ hEq ↦ (Prod.mk.inj hEq).2) (finite_factorPairsMaxTimes Y)
    rw [mem_linSolMaxTimes_iff] at hX
    rw [mem_factorPairsMaxTimes_iff]
    exact hX
  · refine Set.ncard_le_ncard_of_injOn (fun X ↦ (mulMaxTimes P W, X)) (fun X hX ↦ ?_)
      (fun X₁ _ X₂ _ hEq ↦ (Prod.mk.inj hEq).2) (finite_factorPairsMaxTimes C)
    rw [mem_linSolMaxTimes_iff] at hX
    rw [mem_factorPairsMaxTimes_iff, mulMaxTimes_assoc, hX, hPY]

/-- Outside `badGenericSet k`, every reachable intermediate right-hand side $Y$ (satisfying
$Y = C$ or $P \otimes Y = C$ for $C = I.\mathrm{target}$) and every coefficient matrix $W$ admit at
most $\mathrm{size}_2(I)^{k^2 + 2}$ solutions to $W \otimes X = Y$. -/
theorem ncard_linSolMaxTimes_le_of_notMem_badGenericSet {k : ℕ} [NeZero k]
    {I : TropInst (MaxTimesMat k)} (hI : I ∉ badGenericSet k)
    {Y : MaxTimesMat k} (hY : Y = I.target ∨ ∃ P : MaxTimesMat k, mulMaxTimes P Y = I.target)
    (W : MaxTimesMat k) :
    (linSolMaxTimes W Y).ncard ≤ (size2InstMaxTimes I) ^ (k ^ 2 + 2) := by
  rw [mem_badGenericSet_iff, not_lt] at hI
  exact (ncard_linSolMaxTimes_le_ncard_factorPairsMaxTimes hY W).trans hI

/-- Finiteness of the set of right factors $\{Y : \exists P,\, P \otimes Y = C\}$ of a matrix $C$
in `MaxTimesMat k`. -/
theorem finite_rightFactorsMaxTimes {k : ℕ} [NeZero k] (C : MaxTimesMat k) :
    {Y : MaxTimesMat k | ∃ P : MaxTimesMat k, mulMaxTimes P Y = C}.Finite := by
  refine ((finite_factorPairsMaxTimes C).image Prod.snd).subset fun Y hY ↦ ?_
  rcases hY with ⟨P, hPY⟩
  exact ⟨(P, Y), hPY, rfl⟩

/-- Outside `badGenericSet k`, the number of right factors $Y$ of $I.\mathrm{target}$ (satisfying
$P \otimes Y = I.\mathrm{target}$ for some $P$) is at most $\mathrm{size}_2(I)^{k^2 + 2}$. -/
theorem ncard_rightFactorsMaxTimes_le_of_notMem_badGenericSet {k : ℕ} [NeZero k]
    {I : TropInst (MaxTimesMat k)} (hI : I ∉ badGenericSet k) :
    {Y : MaxTimesMat k | ∃ P : MaxTimesMat k, mulMaxTimes P Y = I.target}.ncard ≤
      (size2InstMaxTimes I) ^ (k ^ 2 + 2) := by
  rw [mem_badGenericSet_iff, not_lt] at hI
  have hsub : {Y : MaxTimesMat k | ∃ P : MaxTimesMat k, mulMaxTimes P Y = I.target} ⊆
      Prod.snd '' factorPairsMaxTimes I.target := fun Y ⟨P, hPY⟩ ↦ ⟨(P, Y), hPY, rfl⟩
  have hfin := (finite_factorPairsMaxTimes I.target).image Prod.snd
  exact (Set.ncard_le_ncard hsub hfin).trans
    ((Set.ncard_image_le (finite_factorPairsMaxTimes I.target)).trans hI)

end Papers.arxiv_2503_09983
