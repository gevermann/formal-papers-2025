module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katzper Michno, "On Boolean PCSPs with
   Polynomial Threshold Polymorphisms", arXiv:2509.26248, https://arxiv.org/abs/2509.26248.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26248.Defs
public import CslibFrontier.Computability.PolyTime.CSP.ToCNF
import Papers.arxiv_2509_26248.BLPAffineRelaxation
import Papers.arxiv_2509_26248.EllipsoidPolyTime
import Papers.arxiv_2509_26248.IntLinearSolve
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The BLP + Affine IP Algorithm for Symmetric Polymorphisms (Theorem 1.16)

This module formalizes **Theorem 1.16** (`s.introduction.tex:210-212`, Brakensiek–Guruswami–
Wrochna–Živný 2020, Theorem 2) unconditionally under standard Lean axioms: if a finite PCSP
template `(A, B)` admits symmetric polymorphisms of arbitrarily large arities, then `PCSP(A, B)`
is solvable in polynomial time (`PCSP T ∈ PromiseP (encCSP encRel encNat)`).

The executable BLP + Affine IP relaxation and its multi-tape Turing machine polynomial-time
certificate live in `BLPAffineRelaxation.lean`; this module proves the algebraic feasibility
equivalence of the Affine IP system on a support list together with Completeness and Soundness
(rounding via symmetric polymorphisms).

## Main results

* `theorem_blpAffine_symmetric_polyTime`: **Theorem 1.16** (BGWZ20 Theorem 2).
-/

public section

namespace Papers.arxiv_2509_26248

open Finset Function Cslib Cslib.Logic.PL Cslib.Complexity Cslib.LinearAlgebra
open Turing.MultiTapeTM ComputableInPolyTime
open scoped BigOperators IntTable

private theorem exists_perm_comp_eq_of_card_fiber_eq {A : Type*} [DecidableEq A] {L : ℕ}
    (x y : Fin L → A)
    (hcard : ∀ a : A, (Finset.univ.filter fun ℓ ↦ x ℓ = a).card =
      (Finset.univ.filter fun ℓ ↦ y ℓ = a).card) :
    ∃ σ : Equiv.Perm (Fin L), y ∘ σ = x := by
  classical
  let e : ∀ a : A, {ℓ : Fin L // x ℓ = a} ≃ {ℓ : Fin L // y ℓ = a} := fun a ↦
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact hcard a)
  let σ : Equiv.Perm (Fin L) :=
    { toFun := fun ℓ ↦ (e (x ℓ) ⟨ℓ, rfl⟩).1
      invFun := fun ℓ ↦ ((e (y ℓ)).symm ⟨ℓ, rfl⟩).1
      left_inv := fun ℓ ↦ by
        dsimp only
        have hy : y (e (x ℓ) ⟨ℓ, rfl⟩).1 = x ℓ := (e (x ℓ) ⟨ℓ, rfl⟩).2
        have hsub : ∀ {a b : A} (hab : a = b) (p : {j : Fin L // y j = a}),
            ((e a).symm p).1 = ((e b).symm ⟨p.1, hab ▸ p.2⟩).1 := by
          rintro a _ rfl p; rfl
        rw [hsub hy]
        exact congrArg Subtype.val ((e (x ℓ)).symm_apply_apply ⟨ℓ, rfl⟩)
      right_inv := fun ℓ ↦ by
        dsimp only
        have hx : x ((e (y ℓ)).symm ⟨ℓ, rfl⟩).1 = y ℓ := ((e (y ℓ)).symm ⟨ℓ, rfl⟩).2
        have hsub : ∀ {a b : A} (hab : a = b) (p : {j : Fin L // x j = a}),
            (e a p).1 = (e b ⟨p.1, hab ▸ p.2⟩).1 := by
          rintro a _ rfl p; rfl
        rw [hsub hx]
        exact congrArg Subtype.val ((e (y ℓ)).apply_symm_apply ⟨ℓ, rfl⟩) }
  exact ⟨σ, funext fun ℓ ↦ (e (x ℓ) ⟨ℓ, rfl⟩).2⟩

private lemma length_flatMap_replicate {α : Type*} (l : List α) (c : α → ℕ) :
    (l.flatMap fun k ↦ List.replicate (c k) k).length = (l.map c).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, ih]

private lemma count_flatMap_replicate {α : Type*} [DecidableEq α] (l : List α) (hl : l.Nodup)
    (c : α → ℕ) (k : α) :
    (l.flatMap fun j ↦ List.replicate (c j) j).count k = if k ∈ l then c k else 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.1 hl
    rw [List.flatMap_cons, List.count_append, ih ht, List.count_replicate]
    by_cases hka : k = a
    · subst hka; simp [ha]
    · have hne : (a == k) = false := beq_eq_false_iff_ne.2 (Ne.symm hka)
      simp [hne, hka]

private lemma card_filter_getElem_eq_count {α : Type*} [DecidableEq α] (l : List α) (k : α) :
    (Finset.univ.filter fun i : Fin l.length ↦ l[i.1] = k).card = l.count k := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.count_cons, Fin.univ_succ, Finset.cons_eq_insert, Finset.filter_insert,
      Finset.filter_map]
    have hcard_map :
        ((Finset.univ : Finset (Fin t.length)).filter
          ((fun i : Fin (t.length + 1) ↦ (a :: t)[i.1] = k) ∘ Fin.succEmb t.length)).card =
          t.count k := by
      rw [← ih]; congr 1
    by_cases hka : a = k
    · subst hka
      simp only [Fin.val_zero, List.getElem_cons_zero, ↓reduceIte, beq_self_eq_true]
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_map]
      exact congrArg (· + 1) hcard_map
    · have hne : (a == k) = false := beq_eq_false_iff_ne.2 hka
      simp only [Fin.val_zero, List.getElem_cons_zero, hka, ↓reduceIte, hne,
        Bool.false_eq_true, Nat.add_zero]
      rw [Finset.card_map]
      exact hcard_map

private theorem exists_vec_of_sum_eq {K L : ℕ} (c : Fin K → ℕ) (hsum : ∑ k : Fin K, c k = L) :
    ∃ v : Fin L → Fin K, ∀ k : Fin K, (Finset.univ.filter fun ℓ ↦ v ℓ = k).card = c k := by
  let lst : List (Fin K) := (List.finRange K).flatMap fun k ↦ List.replicate (c k) k
  have hlen : lst.length = L := by
    rw [length_flatMap_replicate, ← hsum, Fin.sum_univ_def]
  refine ⟨fun ℓ ↦ lst[ℓ.1]'(hlen.symm ▸ ℓ.2), fun k ↦ ?_⟩
  have hcard_eq : (Finset.univ.filter fun ℓ : Fin L ↦ lst[ℓ.1]'(hlen.symm ▸ ℓ.2) = k).card =
      (Finset.univ.filter fun i : Fin lst.length ↦ lst[i.1] = k).card :=
    Finset.card_bij (fun ℓ _ ↦ ⟨ℓ.1, hlen.symm ▸ ℓ.2⟩)
      (fun ℓ hℓ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hℓ).2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun i hi ↦ ⟨⟨i.1, hlen ▸ i.2⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩, Fin.ext rfl⟩)
  rw [hcard_eq, card_filter_getElem_eq_count,
    count_flatMap_replicate (List.finRange K) (List.nodup_finRange K) c k]
  simp

private theorem blpAffineSystem_feas_iff {Rel : Type} [DecidableEq Rel] {arity : Rel → ℕ}
    {dA maxTup : ℕ} {allRels : List Rel} (hall : ∀ r : Rel, r ∈ allRels)
    {validTuples : (r : Rel) → List (Fin (arity r) → Fin dA)}
    (hvalid_le : ∀ r : Rel, (validTuples r).length ≤ maxTup)
    {F : CSP Rel ℕ} (hwf : F.WellFormed arity) {supp : List ℕ}
    (hnd : supp.Nodup) (hlt : ∀ k ∈ supp, k < (F.flatMap (·.scope)).length * dA +
      F.length * maxTup) :
    let vars := F.flatMap (·.scope)
    let V := vars.length
    let numVars := V * dA + F.length * maxTup
    intLinearFeasible (blpAffineSystem dA maxTup allRels validTuples (F, supp)) = true ↔
      ∃ zFull : ℕ → ℤ,
        (∀ col < numVars, col ∉ supp → zFull col = 0) ∧
        (∀ u < V, ∑ a ∈ Finset.range dA, zFull (u * dA + a) = 1) ∧
        (∀ (ci : ℕ) (hci : ci < F.length),
          let c := F[ci]'hci
          (∑ ti ∈ Finset.range (validTuples c.rel).length,
            zFull (V * dA + ci * maxTup + ti) = 1) ∧
          (∀ (j : Fin (arity c.rel)) (a : Fin dA),
            let u := blpFirstIdx vars (c.scope.getD j.1 0)
            ∑ ti ∈ (blpMatchTis validTuples c.rel j a).toFinset,
              zFull (V * dA + ci * maxTup + ti) = zFull (u * dA + a.1))) := by
  dsimp only
  set vars := F.flatMap (·.scope)
  set V := vars.length
  set numVars := V * dA + F.length * maxTup
  have hu_lt : ∀ (ci : ℕ) (hci : ci < F.length) (j : Fin (arity (F[ci]'hci).rel)),
      blpFirstIdx vars ((F[ci]'hci).scope.getD j.1 0) < V := by
    intro ci hci j
    have hclen : (F[ci]'hci).scope.length = arity (F[ci]'hci).rel :=
      hwf _ (List.getElem_mem hci)
    have hjlt : j.1 < (F[ci]'hci).scope.length := hclen.symm ▸ j.2
    have hmem : (F[ci]'hci).scope.getD j.1 0 ∈ vars := by
      rw [List.getD_eq_getElem _ 0 hjlt]
      exact List.mem_flatMap.2 ⟨F[ci]'hci, List.getElem_mem hci, List.getElem_mem hjlt⟩
    exact (blpFirstIdx_spec hmem).1
  have hvar_sumZ : ∀ (u : ℕ) (_ : u < V) (zFull : ℕ → ℤ),
      ∑ col ∈ Finset.range numVars, varSimplexAffCoeff dA u col * zFull col =
        ∑ a ∈ Finset.range dA, zFull (u * dA + a) := by
    intro u hu zFull
    apply Int.cast_injective (α := ℚ)
    push_cast
    have hQ := sum_varSimplexCoeff hu (by omega : V * dA ≤ numVars)
      (fun col ↦ if col < numVars then (zFull col : ℚ) else 0)
    rw [Finset.sum_range_succ] at hQ
    simp only [lt_irrefl, ↓reduceIte, mul_zero, add_zero, sub_zero] at hQ
    calc ∑ col ∈ Finset.range numVars, (varSimplexAffCoeff dA u col : ℚ) * (zFull col : ℚ)
        = ∑ col ∈ Finset.range numVars, (varSimplexCoeff dA numVars u col : ℚ) *
            (if col < numVars then (zFull col : ℚ) else 0) :=
          Finset.sum_congr rfl fun col hcol ↦ by
            have hlt' : col < numVars := Finset.mem_range.1 hcol
            simp only [hlt', ↓reduceIte, varSimplexAffCoeff_eq_varSimplexCoeff hlt'.ne]
      _ = ∑ a ∈ Finset.range dA,
            if u * dA + a < numVars then (zFull (u * dA + a) : ℚ) else 0 := hQ
      _ = ∑ a ∈ Finset.range dA, (zFull (u * dA + a) : ℚ) :=
          Finset.sum_congr rfl fun a ha ↦ by
            have ha' := Finset.mem_range.1 ha
            have h1 : (u + 1) * dA ≤ V * dA := Nat.mul_le_mul_right dA (by omega)
            rw [Nat.add_mul, one_mul] at h1
            have hlt' : u * dA + a < numVars := by omega
            simp only [hlt', ↓reduceIte]
  have hcon_sumZ : ∀ (ci : ℕ) (hci : ci < F.length) (lenR : ℕ) (_ : lenR ≤ maxTup)
      (zFull : ℕ → ℤ),
      ∑ col ∈ Finset.range numVars, constrSimplexAffCoeff dA maxTup V ci lenR col * zFull col =
        ∑ ti ∈ Finset.range lenR, zFull (V * dA + ci * maxTup + ti) := by
    intro ci hci lenR hlenR zFull
    apply Int.cast_injective (α := ℚ)
    push_cast
    have hQ := sum_constrSimplexCoeff hci hlenR (rfl : numVars = V * dA + F.length * maxTup)
      (fun col ↦ if col < numVars then (zFull col : ℚ) else 0)
    rw [Finset.sum_range_succ] at hQ
    simp only [lt_irrefl, ↓reduceIte, mul_zero, add_zero, sub_zero] at hQ
    calc ∑ col ∈ Finset.range numVars,
          (constrSimplexAffCoeff dA maxTup V ci lenR col : ℚ) * (zFull col : ℚ)
        = ∑ col ∈ Finset.range numVars,
            (constrSimplexCoeff dA maxTup V numVars ci lenR col : ℚ) *
              (if col < numVars then (zFull col : ℚ) else 0) :=
          Finset.sum_congr rfl fun col hcol ↦ by
            have hlt' : col < numVars := Finset.mem_range.1 hcol
            simp only [hlt', ↓reduceIte, constrSimplexAffCoeff_eq_constrSimplexCoeff hlt'.ne]
      _ = ∑ ti ∈ Finset.range lenR,
            if V * dA + ci * maxTup + ti < numVars then
              (zFull (V * dA + ci * maxTup + ti) : ℚ) else 0 := hQ
      _ = ∑ ti ∈ Finset.range lenR, (zFull (V * dA + ci * maxTup + ti) : ℚ) :=
          Finset.sum_congr rfl fun ti hti ↦ by
            have hti' := Finset.mem_range.1 hti
            have hci1 : (ci + 1) * maxTup ≤ F.length * maxTup :=
              Nat.mul_le_mul_right maxTup (by omega)
            rw [Nat.add_mul, one_mul] at hci1
            have hlt' : V * dA + ci * maxTup + ti < numVars := by omega
            simp only [hlt', ↓reduceIte]
  have hmarg_sumZ : ∀ (ci : ℕ) (hci : ci < F.length) (u a : ℕ) (_ : u < V) (_ : a < dA)
      (mTis : List ℕ) (_ : ∀ ti ∈ mTis, ti < maxTup) (zFull : ℕ → ℤ),
      ∑ col ∈ Finset.range numVars, marginalCoeff dA maxTup V ci u mTis a col * zFull col =
        (∑ ti ∈ mTis.toFinset, zFull (V * dA + ci * maxTup + ti)) - zFull (u * dA + a) := by
    intro ci hci u a hu ha mTis hmlt zFull
    apply Int.cast_injective (α := ℚ)
    push_cast
    have hQ := sum_marginalCoeff hu ha hci (rfl : numVars = V * dA + F.length * maxTup) hmlt
      (fun col ↦ if col < numVars then (zFull col : ℚ) else 0)
    rw [Finset.sum_range_succ] at hQ
    simp only [lt_irrefl, ↓reduceIte, mul_zero, add_zero] at hQ
    have hux_lt : u * dA + a < numVars := by
      have : (u + 1) * dA ≤ V * dA := Nat.mul_le_mul_right dA (by omega)
      rw [Nat.add_mul, one_mul] at this; omega
    have hti_lt : ∀ ti ∈ mTis.toFinset, V * dA + ci * maxTup + ti < numVars := by
      intro ti hti
      have := hmlt ti (List.mem_toFinset.1 hti)
      have hci1 : (ci + 1) * maxTup ≤ F.length * maxTup :=
        Nat.mul_le_mul_right maxTup (by omega)
      rw [Nat.add_mul, one_mul] at hci1; omega
    calc ∑ col ∈ Finset.range numVars,
          (marginalCoeff dA maxTup V ci u mTis a col : ℚ) * (zFull col : ℚ)
        = ∑ col ∈ Finset.range numVars,
            (marginalCoeff dA maxTup V ci u mTis a col : ℚ) *
              (if col < numVars then (zFull col : ℚ) else 0) :=
          Finset.sum_congr rfl fun col hcol ↦ by simp [Finset.mem_range.1 hcol]
      _ = _ := hQ
      _ = (∑ ti ∈ mTis.toFinset, (zFull (V * dA + ci * maxTup + ti) : ℚ)) -
            (zFull (u * dA + a) : ℚ) := by
          simp only [hux_lt, ↓reduceIte]
          congr 1
          refine Finset.sum_congr rfl fun ti hti ↦ by simp [hti_lt ti hti]
  rw [intLinearFeasible_blpAffineSystem_iff]
  have hrows_iff : ∀ (z : Fin supp.length → ℤ),
      let zFull : ℕ → ℤ := fun col ↦
        if h : ∃ k : Fin supp.length, supp[k.1] = col then z (Classical.choose h) else 0
      (∀ p ∈ blpAffineRows dA maxTup allRels validTuples (F, supp),
        ∑ k : Fin supp.length, p.1.getD k.1 0 * z k = p.2) ↔
      ((∀ u < V, ∑ a ∈ Finset.range dA, zFull (u * dA + a) = 1) ∧
       (∀ (ci : ℕ) (hci : ci < F.length),
         let c := F[ci]'hci
         (∑ ti ∈ Finset.range (validTuples c.rel).length,
           zFull (V * dA + ci * maxTup + ti) = 1) ∧
         (∀ (j : Fin (arity c.rel)) (a : Fin dA),
           let u := blpFirstIdx vars (c.scope.getD j.1 0)
           ∑ ti ∈ (blpMatchTis validTuples c.rel j a).toFinset,
             zFull (V * dA + ci * maxTup + ti) = zFull (u * dA + a.1)))) := by
    intro z zFull
    have hmap_sum : ∀ f : ℕ → ℤ,
        ∑ k : Fin supp.length, (supp.map f).getD k.1 0 * z k =
          ∑ col ∈ Finset.range numVars, f col * zFull col := fun f ↦ by
      have h1 : ∑ k : Fin supp.length, (supp.map f).getD k.1 0 * z k =
          ∑ k : Fin supp.length, f supp[k.1] * z k :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [List.getD_eq_getElem _ 0 (by simp [k.2]), List.getElem_map]
      rw [h1]
      exact sum_supp_eq_sum_range hnd hlt f z
    simp_rw [mem_blpAffineRows_iff]
    constructor
    · intro h
      refine ⟨fun u hu ↦ ?_, fun ci hci ↦ ⟨?_, fun j a ↦ ?_⟩⟩
      · have h1 := h _ (Or.inl ⟨u, hu, rfl⟩)
        rw [hmap_sum, hvar_sumZ u hu zFull] at h1
        exact h1
      · have h1 := h _ (Or.inr ⟨ci, hci,
          (mem_blpConstrAffRows_iff hall validTuples vars supp (F[ci]'hci) ci _).2 (Or.inl rfl)⟩)
        rw [hmap_sum, hcon_sumZ ci hci _ (hvalid_le (F[ci]'hci).rel) zFull] at h1
        exact h1
      · have h2 := h _ (Or.inr ⟨ci, hci,
          (mem_blpConstrAffRows_iff hall validTuples vars supp (F[ci]'hci) ci _).2
            (Or.inr ⟨j, a, rfl⟩)⟩)
        have hmlt : ∀ ti ∈ blpMatchTis validTuples (F[ci]'hci).rel j a, ti < maxTup := fun ti hti ↦
          lt_of_lt_of_le (blpMatchTis_mem_iff validTuples _ j a ti |>.1 hti).1 (hvalid_le _)
        rw [hmap_sum, hmarg_sumZ ci hci _ a.1 (hu_lt ci hci j) a.2 _ hmlt zFull,
          sub_eq_zero] at h2
        exact h2
    · rintro ⟨hvar, hcon⟩ p (⟨u, hu, rfl⟩ | ⟨ci, hci, hp⟩)
      · rw [hmap_sum, hvar_sumZ u hu zFull]; exact hvar u hu
      · rcases (mem_blpConstrAffRows_iff hall validTuples vars supp (F[ci]'hci) ci p).1 hp with
          rfl | ⟨j, a, rfl⟩
        · rw [hmap_sum, hcon_sumZ ci hci _ (hvalid_le (F[ci]'hci).rel) zFull]
          exact (hcon ci hci).1
        · have hmlt : ∀ ti ∈ blpMatchTis validTuples (F[ci]'hci).rel j a, ti < maxTup :=
          fun ti hti ↦
            lt_of_lt_of_le (blpMatchTis_mem_iff validTuples _ j a ti |>.1 hti).1 (hvalid_le _)
          rw [hmap_sum, hmarg_sumZ ci hci _ a.1 (hu_lt ci hci j) a.2 _ hmlt zFull,
            (hcon ci hci).2 j a, sub_self]
  constructor
  · rintro ⟨z, hz⟩
    let zFull : ℕ → ℤ := fun col ↦
      if h : ∃ k : Fin supp.length, supp[k.1] = col then z (Classical.choose h) else 0
    have hvan : ∀ col < numVars, col ∉ supp → zFull col = 0 := fun col _ hnot ↦ by
      have hnex : ¬ ∃ k : Fin supp.length, supp[k.1] = col := by
        rintro ⟨k, hk⟩; exact hnot (hk ▸ List.getElem_mem k.2)
      simp [zFull, hnex]
    exact ⟨zFull, hvan, (hrows_iff z).1 hz⟩
  · rintro ⟨zFull, hvan, hvar, hcon⟩
    let z : Fin supp.length → ℤ := fun k ↦ zFull supp[k.1]
    have hzFull_eq : ∀ col < numVars,
        (if h : ∃ k : Fin supp.length, supp[k.1] = col then z (Classical.choose h) else 0) =
          zFull col := fun col hcol ↦ by
      by_cases hex : ∃ k : Fin supp.length, supp[k.1] = col
      · simp only [hex, ↓reduceDIte, z]
        rw [Classical.choose_spec hex]
      · simp only [hex, ↓reduceDIte]
        have hnot : col ∉ supp := fun hmem ↦ by
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hmem
          exact hex ⟨⟨k, hk⟩, rfl⟩
        exact (hvan col hcol hnot).symm
    refine ⟨z, (hrows_iff z).2 ⟨fun u hu ↦ ?_, fun ci hci ↦ ⟨?_, fun j a ↦ ?_⟩⟩⟩
    · rw [← hvar u hu]
      refine Finset.sum_congr rfl fun a ha ↦ hzFull_eq _ ?_
      have ha' := Finset.mem_range.1 ha
      have : (u + 1) * dA ≤ V * dA := Nat.mul_le_mul_right dA (by omega)
      rw [Nat.add_mul, one_mul] at this; omega
    · rw [← (hcon ci hci).1]
      refine Finset.sum_congr rfl fun ti hti ↦ hzFull_eq _ ?_
      have hti' := lt_of_lt_of_le (Finset.mem_range.1 hti) (hvalid_le (F[ci]'hci).rel)
      have hci1 : (ci + 1) * maxTup ≤ F.length * maxTup :=
        Nat.mul_le_mul_right maxTup (by omega)
      rw [Nat.add_mul, one_mul] at hci1; omega
    · dsimp only
      have hu := hu_lt ci hci j
      have hux_lt : blpFirstIdx vars ((F[ci]'hci).scope.getD j.1 0) * dA + a.1 < numVars := by
        have : (blpFirstIdx vars ((F[ci]'hci).scope.getD j.1 0) + 1) * dA ≤ V * dA :=
          Nat.mul_le_mul_right dA (by omega)
        rw [Nat.add_mul, one_mul] at this; omega
      rw [hzFull_eq _ hux_lt, ← (hcon ci hci).2 j a]
      refine Finset.sum_congr rfl fun ti hti ↦ hzFull_eq _ ?_
      have hti' := lt_of_lt_of_le
        ((blpMatchTis_mem_iff validTuples (F[ci]'hci).rel j a ti).1
          (List.mem_toFinset.1 hti)).1
        (hvalid_le (F[ci]'hci).rel)
      have hci1 : (ci + 1) * maxTup ≤ F.length * maxTup :=
        Nat.mul_le_mul_right maxTup (by omega)
      rw [Nat.add_mul, one_mul] at hci1; omega

/-- Completeness of `blpAffineDecider`: every yes-instance of `PCSP T` is accepted. -/
private theorem blpAffine_complete {Rel : Type} [DecidableEq Rel] {arity : Rel → ℕ}
    {A B : Type} (T : PCSPTemplate Rel arity A B)
    (dA maxTup : ℕ) (hdA_pos : 0 < dA) (hmaxTup_pos : 0 < maxTup) (eA : A ≃ Fin dA)
    (allRels : List Rel) (hallRels : ∀ r : Rel, r ∈ allRels)
    (validTuples : (r : Rel) → List (Fin (arity r) → Fin dA))
    (hvalid_mem : ∀ r t, t ∈ validTuples r ↔ (fun j ↦ eA.symm (t j)) ∈ T.left.rel r)
    (hvalid_le_maxTup : ∀ r : Rel, (validTuples r).length ≤ maxTup)
    (F : CSP Rel ℕ) (hF : F ∈ (PCSP T).yes) :
    blpAffineDecider dA maxTup allRels validTuples F = true := by
  rw [mem_pcsp_yes_iff, cspHasHom_iff] at hF
  obtain ⟨hwf, φ, hφ⟩ := hF
  set vars := F.flatMap (·.scope)
  set V := vars.length
  set numVars := V * dA + F.length * maxTup
  have htiStar_ex : ∀ (ci : ℕ) (hci : ci < F.length),
      ∃ ti : ℕ, ∃ hti : ti < (validTuples (F[ci]'hci).rel).length,
        (validTuples (F[ci]'hci).rel)[ti]'hti =
          fun j : Fin (arity (F[ci]'hci).rel) ↦
            eA (φ ((F[ci]'hci).scope[j.1]'((hwf _ (List.getElem_mem hci)).symm ▸ j.2))) := by
    intro ci hci
    let c := F[ci]'hci
    have hclen : c.scope.length = arity c.rel := hwf c (List.getElem_mem hci)
    let t : Fin (arity c.rel) → Fin dA :=
      fun j ↦ eA (φ (c.scope[j.1]'(hclen.symm ▸ j.2)))
    have ht_mem : t ∈ validTuples c.rel := by
      rw [hvalid_mem]
      have hteq : (fun j : Fin (arity c.rel) ↦ eA.symm (t j)) =
          fun j : Fin (arity c.rel) ↦ φ (c.scope[j.1]'(hclen.symm ▸ j.2)) := by
        funext j; simp [t]
      rw [hteq]
      exact hφ c (List.getElem_mem hci) hclen
    obtain ⟨ti, hti, hget⟩ := List.getElem_of_mem ht_mem
    exact ⟨ti, hti, hget⟩
  let tiStar (ci : ℕ) (hci : ci < F.length) : ℕ := Classical.choose (htiStar_ex ci hci)
  have htiStar_lt : ∀ (ci : ℕ) (hci : ci < F.length),
      tiStar ci hci < (validTuples (F[ci]'hci).rel).length :=
    fun ci hci ↦ (Classical.choose_spec (htiStar_ex ci hci)).1
  have htiStar_eq : ∀ (ci : ℕ) (hci : ci < F.length),
      (validTuples (F[ci]'hci).rel)[tiStar ci hci]'(htiStar_lt ci hci) =
        fun j : Fin (arity (F[ci]'hci).rel) ↦
          eA (φ ((F[ci]'hci).scope[j.1]'((hwf _ (List.getElem_mem hci)).symm ▸ j.2))) :=
    fun ci hci ↦ (Classical.choose_spec (htiStar_ex ci hci)).2
  let w01 : ℕ → ℤ := fun col ↦
    if col < V * dA then
      if (eA (φ (vars.getD (col / dA) 0))).1 = col % dA then 1 else 0
    else if col < numVars then
      let off := col - V * dA
      let ci := off / maxTup
      let ti := off % maxTup
      if hci : ci < F.length then if ti = tiStar ci hci then 1 else 0 else 0
    else if col = numVars then 1
    else 0
  have hw01_nn : ∀ col, 0 ≤ w01 col := fun col ↦ by dsimp only [w01]; split_ifs <;> norm_num
  have hw01_x : ∀ (u a : ℕ), u < V → a < dA →
      w01 (u * dA + a) = if (eA (φ (vars.getD u 0))).1 = a then 1 else 0 := by
    intro u a hu ha
    have hlt : u * dA + a < V * dA := by
      have : (u + 1) * dA ≤ V * dA := Nat.mul_le_mul_right dA (by omega)
      rw [Nat.add_mul, one_mul] at this; omega
    have hdiv : (u * dA + a) / dA = u := by
      rw [mul_comm u dA, Nat.mul_add_div hdA_pos, Nat.div_eq_of_lt ha, add_zero]
    have hmod : (u * dA + a) % dA = a := by
      rw [mul_comm u dA, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
    simp only [w01, hlt, ↓reduceIte, hdiv, hmod]
  have hw01_y : ∀ (ci : ℕ) (hci : ci < F.length) (ti : ℕ), ti < maxTup →
      w01 (V * dA + ci * maxTup + ti) = if ti = tiStar ci hci then 1 else 0 := by
    intro ci hci ti hti
    have hge : ¬ V * dA + ci * maxTup + ti < V * dA := by omega
    have hlt : V * dA + ci * maxTup + ti < numVars := by
      have hci1 : (ci + 1) * maxTup ≤ F.length * maxTup :=
        Nat.mul_le_mul_right maxTup (by omega)
      rw [Nat.add_mul, one_mul] at hci1; omega
    have hoff : V * dA + ci * maxTup + ti - V * dA = ci * maxTup + ti := by omega
    have hdiv : (ci * maxTup + ti) / maxTup = ci := by
      rw [mul_comm ci maxTup, Nat.mul_add_div hmaxTup_pos, Nat.div_eq_of_lt hti, add_zero]
    have hmod : (ci * maxTup + ti) % maxTup = ti := by
      rw [mul_comm ci maxTup, Nat.mul_add_mod, Nat.mod_eq_of_lt hti]
    simp only [w01, hge, hlt, ↓reduceIte, hoff, hdiv, hmod, hci, ↓reduceDIte]
  have hw01_scale : w01 numVars = 1 := by
    have h1 : ¬ numVars < V * dA := by omega
    simp [w01, h1]
  have hw01_var : ∀ u < V, ∑ a ∈ Finset.range dA, w01 (u * dA + a) = 1 := by
    intro u hu
    have hsum : ∑ a ∈ Finset.range dA, w01 (u * dA + a) =
        ∑ a ∈ Finset.range dA, if (eA (φ (vars.getD u 0))).1 = a then (1 : ℤ) else 0 :=
      Finset.sum_congr rfl fun a ha ↦ hw01_x u a hu (Finset.mem_range.1 ha)
    rw [hsum, Finset.sum_ite_eq]
    have hmem := Finset.mem_range.2 (eA (φ (vars.getD u 0))).2
    simp only [hmem, ↓reduceIte]
  have hw01_con : ∀ (ci : ℕ) (hci : ci < F.length),
      ∑ ti ∈ Finset.range (validTuples (F[ci]'hci).rel).length,
        w01 (V * dA + ci * maxTup + ti) = 1 := by
    intro ci hci
    have hsum : ∑ ti ∈ Finset.range (validTuples (F[ci]'hci).rel).length,
          w01 (V * dA + ci * maxTup + ti) =
        ∑ ti ∈ Finset.range (validTuples (F[ci]'hci).rel).length,
          if ti = tiStar ci hci then (1 : ℤ) else 0 :=
      Finset.sum_congr rfl fun ti hti ↦
        hw01_y ci hci ti (lt_of_lt_of_le (Finset.mem_range.1 hti) (hvalid_le_maxTup _))
    rw [hsum, Finset.sum_ite_eq']
    have hmem := Finset.mem_range.2 (htiStar_lt ci hci)
    simp only [hmem, ↓reduceIte]
  have hw01_marg : ∀ (ci : ℕ) (hci : ci < F.length) (j : Fin (arity (F[ci]'hci).rel))
      (a : Fin dA),
      let u := blpFirstIdx vars ((F[ci]'hci).scope.getD j.1 0)
      ∑ ti ∈ (blpMatchTis validTuples (F[ci]'hci).rel j a).toFinset,
        w01 (V * dA + ci * maxTup + ti) = w01 (u * dA + a.1) := by
    intro ci hci j a u
    have hclen : (F[ci]'hci).scope.length = arity (F[ci]'hci).rel := hwf _ (List.getElem_mem hci)
    have hjlt : j.1 < (F[ci]'hci).scope.length := hclen.symm ▸ j.2
    have hvmem : (F[ci]'hci).scope.getD j.1 0 ∈ vars := by
      rw [List.getD_eq_getElem _ 0 hjlt]
      exact List.mem_flatMap.2 ⟨F[ci]'hci, List.getElem_mem hci, List.getElem_mem hjlt⟩
    obtain ⟨hu_lt, hu_get⟩ := blpFirstIdx_spec hvmem
    rw [List.getD_eq_getElem _ 0 hjlt] at hu_get
    have hsum : ∑ ti ∈ (blpMatchTis validTuples (F[ci]'hci).rel j a).toFinset,
          w01 (V * dA + ci * maxTup + ti) =
        ∑ ti ∈ (blpMatchTis validTuples (F[ci]'hci).rel j a).toFinset,
          if ti = tiStar ci hci then (1 : ℤ) else 0 :=
      Finset.sum_congr rfl fun ti hti ↦
        hw01_y ci hci ti (lt_of_lt_of_le
          ((blpMatchTis_mem_iff validTuples _ j a ti).1 (List.mem_toFinset.1 hti)).1
          (hvalid_le_maxTup _))
    rw [hsum, Finset.sum_ite_eq', hw01_x u a.1 hu_lt a.2]
    simp only [u, List.getD_eq_getElem _ 0 hjlt, hu_get]
    have hiff : tiStar ci hci ∈ (blpMatchTis validTuples (F[ci]'hci).rel j a).toFinset ↔
        (eA (φ ((F[ci]'hci).scope[j.1]'hjlt))).1 = a.1 := by
      rw [List.mem_toFinset, blpMatchTis_mem_iff]
      constructor
      · rintro ⟨_, hget⟩
        have h1 := congrFun (htiStar_eq ci hci) j
        rw [hget] at h1
        exact congrArg Fin.val h1.symm
      · intro hval
        refine ⟨htiStar_lt ci hci, ?_⟩
        rw [htiStar_eq ci hci]
        exact Fin.ext hval
    by_cases hcond : (eA (φ ((F[ci]'hci).scope[j.1]'hjlt))).1 = a.1
    · have hl := hiff.2 hcond
      simp only [hl, hcond, ↓reduceIte]
    · have hl : tiStar ci hci ∉ (blpMatchTis validTuples (F[ci]'hci).rel j a).toFinset :=
        fun h ↦ hcond (hiff.1 h)
      simp only [hl, hcond, ↓reduceIte]
  have hw01_hom : ∀ ineq ∈ blpBaseHom dA maxTup allRels validTuples F,
      ∑ j ∈ Finset.range ineq.coeffs.length, (ineq.coeffs.getD j 0 : ℚ) * (w01 j : ℚ) ≤
        ineq.bound := by
    refine (blpBaseHom_sat_iff hallRels hvalid_le_maxTup hwf (fun col ↦ (w01 col : ℚ))).2
      ⟨fun col _ ↦ ?_, fun u hu ↦ ?_,
        fun ci hci ↦ ⟨?_, fun ti hge hlt ↦ ?_, fun j a ↦ ?_⟩⟩
    · exact_mod_cast hw01_nn col
    · rw [hw01_scale]; exact_mod_cast hw01_var u hu
    · rw [hw01_scale]; exact_mod_cast hw01_con ci hci
    · have hne : ti ≠ tiStar ci hci := by have := htiStar_lt ci hci; omega
      rw [hw01_y ci hci ti hlt]; simp [hne]
    · exact_mod_cast hw01_marg ci hci j a
  have hscale_true :
      lpFeasibleDecider (blpBaseHom dA maxTup allRels validTuples F ++
        [unitNegIneq (numVars + 1) numVars (-1)]) = true := by
    rw [lpFeasibleDecider_spec]
    refine ⟨fun col ↦ (w01 col : ℚ), fun ineq hineq ↦ ?_⟩
    rcases List.mem_append.1 hineq with h1 | h2
    · exact hw01_hom ineq h1
    · rw [List.mem_singleton] at h2; subst h2
      rw [sum_unitNegIneq_iff (by omega : numVars < numVars + 1), hw01_scale]; norm_num
  set supp := (List.range numVars).filter fun idx ↦
    lpFeasibleDecider (blpBaseHom dA maxTup allRels validTuples F ++
      [unitNegIneq (numVars + 1) idx (-1)])
  have hw01_supp : ∀ col < numVars, col ∉ supp → w01 col = 0 := by
    intro col hcol hnot
    by_contra hne
    have hge1 : (1 : ℚ) ≤ (w01 col : ℚ) := by
      have hpos : 0 < w01 col := lt_of_le_of_ne (hw01_nn col) (Ne.symm hne)
      exact_mod_cast hpos
    have hfeas : lpFeasibleDecider (blpBaseHom dA maxTup allRels validTuples F ++
        [unitNegIneq (numVars + 1) col (-1)]) = true := by
      rw [lpFeasibleDecider_spec]
      refine ⟨fun j ↦ (w01 j : ℚ), fun ineq hineq ↦ ?_⟩
      rcases List.mem_append.1 hineq with h1 | h2
      · exact hw01_hom ineq h1
      · rw [List.mem_singleton] at h2; subst h2
        rw [sum_unitNegIneq_iff (by omega : col < numVars + 1)]
        simpa using hge1
    exact hnot (List.mem_filter.2 ⟨List.mem_range.2 hcol, hfeas⟩)
  have hsupp_nd : supp.Nodup := (List.nodup_range).filter _
  have hsupp_lt : ∀ k ∈ supp, k < numVars := fun k hk ↦
    List.mem_range.1 (List.mem_filter.1 hk).1
  have hilp_true : intLinearFeasible
      (blpAffineSystem dA maxTup allRels validTuples (F, supp)) = true :=
    (blpAffineSystem_feas_iff hallRels hvalid_le_maxTup hwf hsupp_nd hsupp_lt).2
      ⟨w01, hw01_supp, hw01_var, fun ci hci ↦ ⟨hw01_con ci hci, hw01_marg ci hci⟩⟩
  exact (blpAffineDecider_eq_true_iff dA maxTup allRels validTuples F).2
    ⟨(blpWellFormed_iff hallRels F).2 hwf, hscale_true, hilp_true⟩

/-- Relative-interior rational BLP solution `wStar` supported precisely on `supp`. -/
private theorem blpAffine_relativeInterior {Rel : Type} [DecidableEq Rel] {arity : Rel → ℕ}
    (dA maxTup : ℕ) (hdA_pos : 0 < dA) (hmaxTup_pos : 0 < maxTup)
    (allRels : List Rel) (hallRels : ∀ r : Rel, r ∈ allRels)
    (validTuples : (r : Rel) → List (Fin (arity r) → Fin dA))
    (hvalid_le_maxTup : ∀ r : Rel, (validTuples r).length ≤ maxTup)
    (F : CSP Rel ℕ) (hwf : F.WellFormed arity)
    (hsc : lpFeasibleDecider (blpBaseHom dA maxTup allRels validTuples F ++
      [unitNegIneq ((F.flatMap (·.scope)).length * dA + F.length * maxTup + 1)
        ((F.flatMap (·.scope)).length * dA + F.length * maxTup) (-1)]) = true) :
    let vars := F.flatMap (·.scope)
    let V := vars.length
    let numVars := V * dA + F.length * maxTup
    let supp := (List.range numVars).filter fun idx ↦
      lpFeasibleDecider (blpBaseHom dA maxTup allRels validTuples F ++
        [unitNegIneq (numVars + 1) idx (-1)])
    ∃ wStar : ℕ → ℚ,
      wStar numVars = 1 ∧
      (∀ col ≤ numVars, 0 ≤ wStar col) ∧
      (∀ u < V, ∑ a ∈ Finset.range dA, wStar (u * dA + a) = 1) ∧
      (∀ (ci : ℕ) (hci : ci < F.length),
        let c := F[ci]'hci
        (∑ ti ∈ Finset.range (validTuples c.rel).length,
          wStar (V * dA + ci * maxTup + ti) = 1) ∧
        (∀ (j : Fin (arity c.rel)) (a : Fin dA),
          let u := blpFirstIdx vars (c.scope.getD j.1 0)
          ∑ ti ∈ (blpMatchTis validTuples c.rel j a).toFinset,
            wStar (V * dA + ci * maxTup + ti) = wStar (u * dA + a.1))) ∧
      (∀ idx ∈ supp, 0 < wStar idx) ∧
      (∀ idx < numVars, idx ∉ supp → wStar idx = 0) := by
  dsimp only
  set vars := F.flatMap (·.scope)
  set V := vars.length
  set numVars := V * dA + F.length * maxTup
  set supp := (List.range numVars).filter fun idx ↦
    lpFeasibleDecider (blpBaseHom dA maxTup allRels validTuples F ++
      [unitNegIneq (numVars + 1) idx (-1)])
  have hsupp_lt : ∀ k ∈ supp, k < numVars := fun k hk ↦
    List.mem_range.1 (List.mem_filter.1 hk).1
  have hBase_ex : ∃ w : ℕ → ℚ, w numVars = 1 ∧
      ∀ ineq ∈ blpBaseHom dA maxTup allRels validTuples F,
        ∑ j ∈ Finset.range ineq.coeffs.length, (ineq.coeffs.getD j 0 : ℚ) * w j ≤
          ineq.bound := by
    obtain ⟨w₀, hw₀⟩ := (lpFeasibleDecider_spec _).1 hsc
    have hw₀_hom : ∀ ineq ∈ blpBaseHom dA maxTup allRels validTuples F,
        ∑ j ∈ Finset.range ineq.coeffs.length, (ineq.coeffs.getD j 0 : ℚ) * w₀ j ≤
          ineq.bound := fun ineq hi ↦ hw₀ ineq (List.mem_append_left _ hi)
    have hw₀_sc : (1 : ℚ) ≤ w₀ numVars := by
      have h1 := hw₀ (unitNegIneq (numVars + 1) numVars (-1))
        (List.mem_append_right _ (List.mem_singleton_self _))
      simpa using (sum_unitNegIneq_iff (by omega : numVars < numVars + 1) (x := w₀)).1 h1
    have hpos : (0 : ℚ) < w₀ numVars := by linarith
    refine ⟨fun j ↦ w₀ j / w₀ numVars, div_self hpos.ne', ?_⟩
    obtain ⟨hnn, hvar, hcon⟩ := (blpBaseHom_sat_iff hallRels hvalid_le_maxTup hwf w₀).1 hw₀_hom
    refine (blpBaseHom_sat_iff hallRels hvalid_le_maxTup hwf (fun j ↦ w₀ j / w₀ numVars)).2
      ⟨fun col hcol ↦ div_nonneg (hnn col hcol) hpos.le,
       fun u hu ↦ by rw [← Finset.sum_div, hvar u hu],
       fun ci hci ↦ ⟨by rw [← Finset.sum_div, (hcon ci hci).1],
         fun ti hge hlt ↦ div_nonpos_of_nonpos_of_nonneg ((hcon ci hci).2.1 ti hge hlt) hpos.le,
         fun j a ↦ by rw [← Finset.sum_div, (hcon ci hci).2.2 j a]⟩⟩
  have hIdx_ex : ∀ idx ∈ supp, ∃ w : ℕ → ℚ, w numVars = 1 ∧ 0 < w idx ∧
      ∀ ineq ∈ blpBaseHom dA maxTup allRels validTuples F,
        ∑ j ∈ Finset.range ineq.coeffs.length, (ineq.coeffs.getD j 0 : ℚ) * w j ≤
          ineq.bound := by
    intro idx hidx
    have hidx_lt : idx < numVars := hsupp_lt idx hidx
    have hfeas := (List.mem_filter.1 hidx).2
    obtain ⟨w₀, hw₀⟩ := (lpFeasibleDecider_spec _).1 hfeas
    have hw₀_hom : ∀ ineq ∈ blpBaseHom dA maxTup allRels validTuples F,
        ∑ j ∈ Finset.range ineq.coeffs.length, (ineq.coeffs.getD j 0 : ℚ) * w₀ j ≤
          ineq.bound := fun ineq hi ↦ hw₀ ineq (List.mem_append_left _ hi)
    have hw₀_idx : (1 : ℚ) ≤ w₀ idx := by
      have h1 := hw₀ (unitNegIneq (numVars + 1) idx (-1))
        (List.mem_append_right _ (List.mem_singleton_self _))
      simpa using (sum_unitNegIneq_iff (by omega : idx < numVars + 1) (x := w₀)).1 h1
    obtain ⟨hnn, hvar, hcon⟩ := (blpBaseHom_sat_iff hallRels hvalid_le_maxTup hwf w₀).1 hw₀_hom
    have hsc_pos : (0 : ℚ) < w₀ numVars := by
      by_cases hxv : idx < V * dA
      · let u := idx / dA
        let a := idx % dA
        have hu : u < V := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have ha : a < dA := Nat.mod_lt _ hdA_pos
        have hidx_eq : u * dA + a = idx := by
          simpa [u, a, mul_comm] using Nat.div_add_mod idx dA
        have hle : w₀ idx ≤ ∑ a' ∈ Finset.range dA, w₀ (u * dA + a') := by
          rw [← hidx_eq]
          refine Finset.single_le_sum (fun a' ha' ↦ hnn _ ?_) (Finset.mem_range.2 ha)
          have ha'' := Finset.mem_range.1 ha'
          have h1 : (u + 1) * dA ≤ V * dA := Nat.mul_le_mul_right dA (by omega)
          rw [Nat.add_mul, one_mul] at h1
          change u * dA + a' ≤ V * dA + F.length * maxTup; omega
        rw [hvar u hu] at hle; linarith
      · let off := idx - V * dA
        let ci := off / maxTup
        let ti := off % maxTup
        have hoff_lt : off < maxTup * F.length := by
          rw [mul_comm]; dsimp only [off, numVars] at hidx_lt ⊢; omega
        have hci : ci < F.length := Nat.div_lt_of_lt_mul hoff_lt
        have hti : ti < maxTup := Nat.mod_lt _ hmaxTup_pos
        have hidx_eq : V * dA + ci * maxTup + ti = idx := by
          have hdm : ci * maxTup + ti = off := by
            simpa [ci, ti, mul_comm] using Nat.div_add_mod off maxTup
          omega
        by_cases htilen : ti < (validTuples (F[ci]'hci).rel).length
        · have hle : w₀ idx ≤ ∑ ti' ∈ Finset.range (validTuples (F[ci]'hci).rel).length,
              w₀ (V * dA + ci * maxTup + ti') := by
            rw [← hidx_eq]
            refine Finset.single_le_sum (fun ti' hti' ↦ hnn _ ?_) (Finset.mem_range.2 htilen)
            have hti'' := lt_of_lt_of_le (Finset.mem_range.1 hti') (hvalid_le_maxTup _)
            have hci1 : (ci + 1) * maxTup ≤ F.length * maxTup :=
              Nat.mul_le_mul_right maxTup (by omega)
            rw [Nat.add_mul, one_mul] at hci1
            change V * dA + ci * maxTup + ti' ≤ V * dA + F.length * maxTup; omega
          rw [(hcon ci hci).1] at hle; linarith
        · have hle0 := (hcon ci hci).2.1 ti (not_lt.1 htilen) hti
          rw [hidx_eq] at hle0; linarith
    refine ⟨fun j ↦ w₀ j / w₀ numVars, div_self hsc_pos.ne',
      div_pos (by linarith) hsc_pos, ?_⟩
    refine (blpBaseHom_sat_iff hallRels hvalid_le_maxTup hwf (fun j ↦ w₀ j / w₀ numVars)).2
      ⟨fun col hcol ↦ div_nonneg (hnn col hcol) hsc_pos.le,
       fun u hu ↦ by rw [← Finset.sum_div, hvar u hu],
       fun ci hci ↦ ⟨by rw [← Finset.sum_div, (hcon ci hci).1],
         fun ti hge hlt ↦ div_nonpos_of_nonpos_of_nonneg ((hcon ci hci).2.1 ti hge hlt) hsc_pos.le,
         fun j a ↦ by rw [← Finset.sum_div, (hcon ci hci).2.2 j a]⟩⟩
  obtain ⟨wBase, hwBase_sc, hwBase_hom⟩ := hBase_ex
  let wIdx (k : Fin supp.length) : ℕ → ℚ :=
    Classical.choose (hIdx_ex supp[k.1] (List.getElem_mem k.2))
  have hwIdx_sc : ∀ k : Fin supp.length, wIdx k numVars = 1 := fun k ↦
    (Classical.choose_spec (hIdx_ex supp[k.1] (List.getElem_mem k.2))).1
  have hwIdx_pos : ∀ k : Fin supp.length, 0 < wIdx k supp[k.1] := fun k ↦
    (Classical.choose_spec (hIdx_ex supp[k.1] (List.getElem_mem k.2))).2.1
  have hwIdx_hom : ∀ (k : Fin supp.length) (ineq : LinearInequality),
      ineq ∈ blpBaseHom dA maxTup allRels validTuples F →
      ∑ j ∈ Finset.range ineq.coeffs.length, (ineq.coeffs.getD j 0 : ℚ) * wIdx k j ≤
        ineq.bound := fun k ↦
    (Classical.choose_spec (hIdx_ex supp[k.1] (List.getElem_mem k.2))).2.2
  let denomQ : ℚ := (supp.length + 1 : ℕ)
  have hdenomQ_pos : (0 : ℚ) < denomQ := by positivity
  let wStar : ℕ → ℚ := fun j ↦ (wBase j + ∑ k : Fin supp.length, wIdx k j) / denomQ
  have hwStar_sc : wStar numVars = 1 := by
    simp only [wStar, hwBase_sc, hwIdx_sc, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, denomQ]
    push_cast
    rw [add_comm (1 : ℚ), div_self (by positivity)]
  obtain ⟨hnn0, hvar0, hcon0⟩ :=
    (blpBaseHom_sat_iff hallRels hvalid_le_maxTup hwf wBase).1 hwBase_hom
  have hall_k : ∀ k : Fin supp.length, _ := fun k ↦
    (blpBaseHom_sat_iff hallRels hvalid_le_maxTup hwf (wIdx k)).1 (hwIdx_hom k)
  have hwStar_nn : ∀ col ≤ numVars, 0 ≤ wStar col := fun col hcol ↦
    div_nonneg (add_nonneg (hnn0 col hcol)
      (Finset.sum_nonneg fun k _ ↦ (hall_k k).1 col hcol)) hdenomQ_pos.le
  have hwStar_var : ∀ u < V, ∑ a ∈ Finset.range dA, wStar (u * dA + a) = wStar numVars := by
    intro u hu
    simp only [wStar, ← Finset.sum_div, Finset.sum_add_distrib]
    rw [Finset.sum_comm, hvar0 u hu]
    congr 1; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ (hall_k k).2.1 u hu
  have hwStar_con : ∀ (ci : ℕ) (hci : ci < F.length),
      let c := F[ci]'hci
      (∑ ti ∈ Finset.range (validTuples c.rel).length,
        wStar (V * dA + ci * maxTup + ti) = wStar numVars) ∧
      (∀ ti, (validTuples c.rel).length ≤ ti → ti < maxTup →
        wStar (V * dA + ci * maxTup + ti) ≤ 0) ∧
      (∀ (j : Fin (arity c.rel)) (a : Fin dA),
        let u := blpFirstIdx vars (c.scope.getD j.1 0)
        ∑ ti ∈ (blpMatchTis validTuples c.rel j a).toFinset,
          wStar (V * dA + ci * maxTup + ti) = wStar (u * dA + a.1)) := by
    intro ci hci
    refine ⟨?_, ?_, ?_⟩
    · simp only [wStar, ← Finset.sum_div, Finset.sum_add_distrib]
      rw [Finset.sum_comm, (hcon0 ci hci).1]
      congr 1; congr 1
      exact Finset.sum_congr rfl fun k _ ↦ ((hall_k k).2.2 ci hci).1
    · intro ti hge hlt
      exact div_nonpos_of_nonpos_of_nonneg (add_nonpos ((hcon0 ci hci).2.1 ti hge hlt)
        (Finset.sum_nonpos fun k _ ↦ ((hall_k k).2.2 ci hci).2.1 ti hge hlt)) hdenomQ_pos.le
    · intro j a
      simp only [wStar, ← Finset.sum_div, Finset.sum_add_distrib]
      rw [Finset.sum_comm, (hcon0 ci hci).2.2 j a]
      congr 1; congr 1
      exact Finset.sum_congr rfl fun k _ ↦ ((hall_k k).2.2 ci hci).2.2 j a
  have hwStar_pos : ∀ idx ∈ supp, 0 < wStar idx := by
    intro idx hidx
    obtain ⟨k₀, hk₀, rfl⟩ := List.getElem_of_mem hidx
    have hnn0' := hnn0 supp[k₀] (le_of_lt (hsupp_lt _ hidx))
    have hnnk : ∀ k : Fin supp.length, 0 ≤ wIdx k supp[k₀] := fun k ↦
      (hall_k k).1 supp[k₀] (le_of_lt (hsupp_lt _ hidx))
    have hsum_pos : 0 < ∑ k : Fin supp.length, wIdx k supp[k₀] :=
      lt_of_lt_of_le (hwIdx_pos ⟨k₀, hk₀⟩)
        (Finset.single_le_sum (fun k _ ↦ hnnk k) (Finset.mem_univ (⟨k₀, hk₀⟩ : Fin supp.length)))
    exact div_pos (by linarith) hdenomQ_pos
  have hwStar_zero : ∀ idx < numVars, idx ∉ supp → wStar idx = 0 := by
    intro idx hidx hnot
    have hnn := hwStar_nn idx (le_of_lt hidx)
    rcases hnn.eq_or_lt with h0 | hpos
    · exact h0.symm
    · exfalso
      have hfeas : lpFeasibleDecider (blpBaseHom dA maxTup allRels validTuples F ++
          [unitNegIneq (numVars + 1) idx (-1)]) = true := by
        rw [lpFeasibleDecider_spec]
        refine ⟨fun j ↦ wStar j / wStar idx, fun ineq hineq ↦ ?_⟩
        rcases List.mem_append.1 hineq with h1 | h2
        · have hscaled : ∀ c ∈ blpBaseHom dA maxTup allRels validTuples F,
              ∑ j ∈ Finset.range c.coeffs.length,
                (c.coeffs.getD j 0 : ℚ) * (wStar j / wStar idx) ≤ c.bound := by
            refine (blpBaseHom_sat_iff hallRels hvalid_le_maxTup hwf
                (fun j ↦ wStar j / wStar idx)).2
              ⟨fun col hcol ↦ div_nonneg (hwStar_nn col hcol) hpos.le,
               fun u hu ↦ by rw [← Finset.sum_div, hwStar_var u hu],
               fun ci hci ↦ ⟨by rw [← Finset.sum_div, (hwStar_con ci hci).1],
                 fun ti hge hlt ↦ div_nonpos_of_nonpos_of_nonneg
                   ((hwStar_con ci hci).2.1 ti hge hlt) hpos.le,
                 fun j a ↦ by rw [← Finset.sum_div, (hwStar_con ci hci).2.2 j a]⟩⟩
          exact hscaled ineq h1
        · rw [List.mem_singleton] at h2; subst h2
          rw [sum_unitNegIneq_iff (by omega : idx < numVars + 1), div_self hpos.ne']
          norm_num
      exact hnot (List.mem_filter.2 ⟨List.mem_range.2 hidx, hfeas⟩)
  refine ⟨wStar, hwStar_sc, hwStar_nn, fun u hu ↦ ?_,
    fun ci hci ↦ And.intro (by rw [(hwStar_con ci hci).1, hwStar_sc]) (hwStar_con ci hci).2.2,
    hwStar_pos, hwStar_zero⟩
  rw [hwStar_var u hu, hwStar_sc]

/-- Soundness of `blpAffineDecider`: if `T` admits arbitrarily large symmetric polymorphisms,
then every accepted well-formed instance admits a homomorphism to `T.right`. -/
private theorem blpAffine_sound {Rel : Type} [DecidableEq Rel] {arity : Rel → ℕ}
    {A B : Type} (T : PCSPTemplate Rel arity A B)
    (hsym : ∀ L₀ : ℕ, ∃ L ≥ L₀, ∃ f ∈ (Pol T.left T.right).ops L, IsSymmetricFun f)
    (hAne : Nonempty A) (dA maxTup : ℕ) (hdA_pos : 0 < dA) (hmaxTup_pos : 0 < maxTup)
    (eA : A ≃ Fin dA) (allRels : List Rel) (hallRels : ∀ r : Rel, r ∈ allRels)
    (validTuples : (r : Rel) → List (Fin (arity r) → Fin dA))
    (hvalid_mem : ∀ r t, t ∈ validTuples r ↔ (fun j ↦ eA.symm (t j)) ∈ T.left.rel r)
    (hvalid_le_maxTup : ∀ r : Rel, (validTuples r).length ≤ maxTup)
    (F : CSP Rel ℕ) (hF : F ∈ (PCSP T).no) :
    blpAffineDecider dA maxTup allRels validTuples F = false := by
  classical
  rw [mem_pcsp_no_iff] at hF
  by_contra hne
  have hdec : blpAffineDecider dA maxTup allRels validTuples F = true :=
    Bool.eq_true_of_not_eq_false hne
  obtain ⟨hwfB, hsc, hilp⟩ :=
    (blpAffineDecider_eq_true_iff dA maxTup allRels validTuples F).1 hdec
  have hwf : F.WellFormed arity := (blpWellFormed_iff hallRels F).1 hwfB
  have hnoHom : ¬ CSPHasHom T.right F := hF.resolve_left (not_not.2 hwf)
  set vars := F.flatMap (·.scope)
  set V := vars.length
  set numVars := V * dA + F.length * maxTup
  set supp := (List.range numVars).filter fun idx ↦
    lpFeasibleDecider (blpBaseHom dA maxTup allRels validTuples F ++
      [unitNegIneq (numVars + 1) idx (-1)])
  have hsupp_nd : supp.Nodup := (List.nodup_range).filter _
  have hsupp_lt : ∀ k ∈ supp, k < numVars := fun k hk ↦
    List.mem_range.1 (List.mem_filter.1 hk).1
  obtain ⟨wStar, _, hwStar_nn, hwStar_var, hwStar_con, hwStar_pos, hwStar_zero⟩ :=
    blpAffine_relativeInterior dA maxTup hdA_pos hmaxTup_pos allRels hallRels validTuples
      hvalid_le_maxTup F hwf hsc
  obtain ⟨zFull, hzFull_van, hzFull_var, hzFull_con⟩ :=
    (blpAffineSystem_feas_iff hallRels hvalid_le_maxTup hwf hsupp_nd hsupp_lt).1 hilp
  let D : ℕ := ∏ col ∈ Finset.range numVars, (wStar col).den
  have hD_pos : 0 < D := Finset.prod_pos fun col _ ↦ (wStar col).den_pos
  let W : ℕ → ℕ := fun col ↦ ((wStar col).num * ((D / (wStar col).den : ℕ) : ℤ)).toNat
  have hW_cast : ∀ col < numVars, (W col : ℚ) = (D : ℚ) * wStar col := by
    intro col hcol
    have hdvd : (wStar col).den ∣ D :=
      Finset.dvd_prod_of_mem (fun j ↦ (wStar j).den) (Finset.mem_range.2 hcol)
    have hnum_nn : 0 ≤ (wStar col).num := Rat.num_nonneg.2 (hwStar_nn col (le_of_lt hcol))
    have hprod_nn : 0 ≤ (wStar col).num * ((D / (wStar col).den : ℕ) : ℤ) :=
      mul_nonneg hnum_nn (Nat.cast_nonneg _)
    have htoNat : ((W col : ℕ) : ℤ) = (wStar col).num * ((D / (wStar col).den : ℕ) : ℤ) :=
      Int.toNat_of_nonneg hprod_nn
    have hDQ : (D : ℚ) = ((wStar col).den : ℚ) * ((D / (wStar col).den : ℕ) : ℚ) := by
      exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
    have hnumQ : ((wStar col).num : ℚ) = wStar col * ((wStar col).den : ℚ) :=
      (Rat.mul_den_eq_num (wStar col)).symm
    calc (W col : ℚ) = (((W col : ℕ) : ℤ) : ℚ) := by norm_cast
      _ = ((wStar col).num : ℚ) * ((D / (wStar col).den : ℕ) : ℚ) := by
          rw [htoNat]; push_cast; rfl
      _ = (D : ℚ) * wStar col := by rw [hnumQ, hDQ]; ring
  have hW_pos : ∀ idx ∈ supp, 1 ≤ W idx := by
    intro idx hidx
    have hQ : (0 : ℚ) < (W idx : ℚ) := by
      rw [hW_cast idx (hsupp_lt idx hidx)]
      exact mul_pos (Nat.cast_pos.2 hD_pos) (hwStar_pos idx hidx)
    exact Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hQ)
  have hW_zero : ∀ idx < numVars, idx ∉ supp → W idx = 0 := by
    intro idx hidx hnot
    have hQ : (W idx : ℚ) = 0 := by
      rw [hW_cast idx hidx, hwStar_zero idx hidx hnot, mul_zero]
    exact_mod_cast hQ
  let Bmax : ℕ := ∑ col ∈ Finset.range numVars, (zFull col).natAbs
  have hzFull_le : ∀ col < numVars, |(zFull col : ℤ)| ≤ (Bmax : ℤ) := fun col hcol ↦ by
    have h1 : (zFull col).natAbs ≤ Bmax :=
      Finset.single_le_sum (f := fun j ↦ (zFull j).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.2 hcol)
    rw [Int.abs_eq_natAbs]; exact_mod_cast h1
  obtain ⟨L, hL_ge, f, hfPol, hfsym⟩ := hsym (D * (D * Bmax + 1))
  let q : ℕ := L / D
  let r : ℕ := L % D
  have hqD_r : q * D + r = L := by simpa [q, r, mul_comm] using Nat.div_add_mod L D
  have hr_lt : r < D := Nat.mod_lt L hD_pos
  have hq_ge : D * Bmax + 1 ≤ q := by
    have h1 : (D * (D * Bmax + 1)) / D ≤ L / D := Nat.div_le_div_right hL_ge
    rwa [Nat.mul_div_cancel_left _ hD_pos] at h1
  let m : ℕ → ℕ := fun col ↦ ((q : ℤ) * (W col : ℤ) + (r : ℤ) * zFull col).toNat
  have hm_cast : ∀ col < numVars,
      (m col : ℤ) = (q : ℤ) * (W col : ℤ) + (r : ℤ) * zFull col := by
    intro col hcol
    refine Int.toNat_of_nonneg ?_
    by_cases hmem : col ∈ supp
    · have hW1 : (1 : ℤ) ≤ (W col : ℤ) := by exact_mod_cast hW_pos col hmem
      have hq1 : (D : ℤ) * (Bmax : ℤ) + 1 ≤ (q : ℤ) := by exact_mod_cast hq_ge
      have hr1 : (r : ℤ) ≤ (D : ℤ) := by exact_mod_cast hr_lt.le
      have hz1 : -(Bmax : ℤ) ≤ zFull col := (abs_le.1 (hzFull_le col hcol)).1
      nlinarith
    · rw [hW_zero col hcol hmem, hzFull_van col hcol hmem]; simp
  have hm_var : ∀ u < V, ∑ a ∈ Finset.range dA, m (u * dA + a) = L := by
    intro u hu
    have hWsum : ∑ a ∈ Finset.range dA, W (u * dA + a) = D := by
      have hQ : ((∑ a ∈ Finset.range dA, W (u * dA + a) : ℕ) : ℚ) = (D : ℚ) := by
        push_cast
        have hcongr : ∑ a ∈ Finset.range dA, (W (u * dA + a) : ℚ) =
            ∑ a ∈ Finset.range dA, (D : ℚ) * wStar (u * dA + a) :=
          Finset.sum_congr rfl fun a ha ↦ hW_cast _ (by
            have ha' := Finset.mem_range.1 ha
            have : (u + 1) * dA ≤ V * dA := Nat.mul_le_mul_right dA (by omega)
            rw [Nat.add_mul, one_mul] at this; omega)
        rw [hcongr, ← Finset.mul_sum, hwStar_var u hu, mul_one]
      exact_mod_cast hQ
    have hZ : ((∑ a ∈ Finset.range dA, m (u * dA + a) : ℕ) : ℤ) = (L : ℤ) := by
      push_cast
      have hcongr : ∑ a ∈ Finset.range dA, (m (u * dA + a) : ℤ) =
          ∑ a ∈ Finset.range dA, ((q : ℤ) * (W (u * dA + a) : ℤ) +
            (r : ℤ) * zFull (u * dA + a)) :=
        Finset.sum_congr rfl fun a ha ↦ hm_cast _ (by
          have ha' := Finset.mem_range.1 ha
          have : (u + 1) * dA ≤ V * dA := Nat.mul_le_mul_right dA (by omega)
          rw [Nat.add_mul, one_mul] at this; omega)
      rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hzFull_var u hu, mul_one]
      have hWZ : ∑ a ∈ Finset.range dA, (W (u * dA + a) : ℤ) = (D : ℤ) := by exact_mod_cast hWsum
      rw [hWZ]; exact_mod_cast hqD_r
    exact_mod_cast hZ
  have hm_con : ∀ (ci : ℕ) (hci : ci < F.length),
      ∑ ti ∈ Finset.range (validTuples (F[ci]'hci).rel).length,
        m (V * dA + ci * maxTup + ti) = L := by
    intro ci hci
    have hWsum : ∑ ti ∈ Finset.range (validTuples (F[ci]'hci).rel).length,
        W (V * dA + ci * maxTup + ti) = D := by
      have hQ : ((∑ ti ∈ Finset.range (validTuples (F[ci]'hci).rel).length,
          W (V * dA + ci * maxTup + ti) : ℕ) : ℚ) = (D : ℚ) := by
        push_cast
        have hcongr : ∑ ti ∈ Finset.range (validTuples (F[ci]'hci).rel).length,
              (W (V * dA + ci * maxTup + ti) : ℚ) =
            ∑ ti ∈ Finset.range (validTuples (F[ci]'hci).rel).length,
              (D : ℚ) * wStar (V * dA + ci * maxTup + ti) :=
          Finset.sum_congr rfl fun ti hti ↦ hW_cast _ (by
            have hti' := lt_of_lt_of_le (Finset.mem_range.1 hti) (hvalid_le_maxTup _)
            have hci1 : (ci + 1) * maxTup ≤ F.length * maxTup :=
              Nat.mul_le_mul_right maxTup (by omega)
            rw [Nat.add_mul, one_mul] at hci1; omega)
        rw [hcongr, ← Finset.mul_sum, (hwStar_con ci hci).1, mul_one]
      exact_mod_cast hQ
    have hZ : ((∑ ti ∈ Finset.range (validTuples (F[ci]'hci).rel).length,
        m (V * dA + ci * maxTup + ti) : ℕ) : ℤ) = (L : ℤ) := by
      push_cast
      have hcongr : ∑ ti ∈ Finset.range (validTuples (F[ci]'hci).rel).length,
            (m (V * dA + ci * maxTup + ti) : ℤ) =
          ∑ ti ∈ Finset.range (validTuples (F[ci]'hci).rel).length,
            ((q : ℤ) * (W (V * dA + ci * maxTup + ti) : ℤ) +
              (r : ℤ) * zFull (V * dA + ci * maxTup + ti)) :=
        Finset.sum_congr rfl fun ti hti ↦ hm_cast _ (by
          have hti' := lt_of_lt_of_le (Finset.mem_range.1 hti) (hvalid_le_maxTup _)
          have hci1 : (ci + 1) * maxTup ≤ F.length * maxTup :=
            Nat.mul_le_mul_right maxTup (by omega)
          rw [Nat.add_mul, one_mul] at hci1; omega)
      rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        (hzFull_con ci hci).1, mul_one]
      have hWZ : ∑ ti ∈ Finset.range (validTuples (F[ci]'hci).rel).length,
          (W (V * dA + ci * maxTup + ti) : ℤ) = (D : ℤ) := by exact_mod_cast hWsum
      rw [hWZ]; exact_mod_cast hqD_r
    exact_mod_cast hZ
  have hm_marg : ∀ (ci : ℕ) (hci : ci < F.length) (j : Fin (arity (F[ci]'hci).rel))
      (a : Fin dA),
      let u := blpFirstIdx vars ((F[ci]'hci).scope.getD j.1 0)
      ∑ ti ∈ (blpMatchTis validTuples (F[ci]'hci).rel j a).toFinset,
        m (V * dA + ci * maxTup + ti) = m (u * dA + a.1) := by
    intro ci hci j a u
    have hclen : (F[ci]'hci).scope.length = arity (F[ci]'hci).rel := hwf _ (List.getElem_mem hci)
    have hjlt : j.1 < (F[ci]'hci).scope.length := hclen.symm ▸ j.2
    have hvmem : (F[ci]'hci).scope.getD j.1 0 ∈ vars := by
      rw [List.getD_eq_getElem _ 0 hjlt]
      exact List.mem_flatMap.2 ⟨F[ci]'hci, List.getElem_mem hci, List.getElem_mem hjlt⟩
    have hu_lt : u < V := (blpFirstIdx_spec hvmem).1
    have hux_lt : u * dA + a.1 < numVars := by
      have : (u + 1) * dA ≤ V * dA := Nat.mul_le_mul_right dA (by omega)
      rw [Nat.add_mul, one_mul] at this; omega
    have hti_lt : ∀ ti ∈ (blpMatchTis validTuples (F[ci]'hci).rel j a).toFinset,
        V * dA + ci * maxTup + ti < numVars := by
      intro ti hti
      have h1 := lt_of_lt_of_le
        ((blpMatchTis_mem_iff validTuples _ j a ti).1 (List.mem_toFinset.1 hti)).1
        (hvalid_le_maxTup _)
      have hci1 : (ci + 1) * maxTup ≤ F.length * maxTup :=
        Nat.mul_le_mul_right maxTup (by omega)
      rw [Nat.add_mul, one_mul] at hci1; omega
    have hWmarg : ∑ ti ∈ (blpMatchTis validTuples (F[ci]'hci).rel j a).toFinset,
        W (V * dA + ci * maxTup + ti) = W (u * dA + a.1) := by
      have hQ : ((∑ ti ∈ (blpMatchTis validTuples (F[ci]'hci).rel j a).toFinset,
          W (V * dA + ci * maxTup + ti) : ℕ) : ℚ) = (W (u * dA + a.1) : ℚ) := by
        push_cast
        have hcongr : ∑ ti ∈ (blpMatchTis validTuples (F[ci]'hci).rel j a).toFinset,
              (W (V * dA + ci * maxTup + ti) : ℚ) =
            ∑ ti ∈ (blpMatchTis validTuples (F[ci]'hci).rel j a).toFinset,
              (D : ℚ) * wStar (V * dA + ci * maxTup + ti) :=
          Finset.sum_congr rfl fun ti hti ↦ hW_cast _ (hti_lt ti hti)
        rw [hcongr, ← Finset.mul_sum, (hwStar_con ci hci).2 j a, ← hW_cast _ hux_lt]
      exact_mod_cast hQ
    have hZ : ((∑ ti ∈ (blpMatchTis validTuples (F[ci]'hci).rel j a).toFinset,
        m (V * dA + ci * maxTup + ti) : ℕ) : ℤ) = (m (u * dA + a.1) : ℤ) := by
      push_cast
      have hcongr : ∑ ti ∈ (blpMatchTis validTuples (F[ci]'hci).rel j a).toFinset,
            (m (V * dA + ci * maxTup + ti) : ℤ) =
          ∑ ti ∈ (blpMatchTis validTuples (F[ci]'hci).rel j a).toFinset,
            ((q : ℤ) * (W (V * dA + ci * maxTup + ti) : ℤ) +
              (r : ℤ) * zFull (V * dA + ci * maxTup + ti)) :=
        Finset.sum_congr rfl fun ti hti ↦ hm_cast _ (hti_lt ti hti)
      rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        (hzFull_con ci hci).2 j a, hm_cast _ hux_lt]
      have hWZ : ∑ ti ∈ (blpMatchTis validTuples (F[ci]'hci).rel j a).toFinset,
          (W (V * dA + ci * maxTup + ti) : ℤ) = (W (u * dA + a.1) : ℤ) := by
        exact_mod_cast hWmarg
      rw [hWZ]
    exact_mod_cast hZ
  have hvVec_ex : ∀ u : Fin V, ∃ v : Fin L → Fin dA,
      ∀ a : Fin dA, (Finset.univ.filter fun ℓ ↦ v ℓ = a).card = m (u.1 * dA + a.1) :=
    fun u ↦ exists_vec_of_sum_eq (fun a : Fin dA ↦ m (u.1 * dA + a.1))
      (by rw [Fin.sum_univ_eq_sum_range (fun a ↦ m (u.1 * dA + a))]; exact hm_var u.1 u.2)
  let vVec (u : Fin V) : Fin L → Fin dA := Classical.choose (hvVec_ex u)
  have hvVec_card : ∀ (u : Fin V) (a : Fin dA),
      (Finset.univ.filter fun ℓ ↦ vVec u ℓ = a).card = m (u.1 * dA + a.1) :=
    fun u ↦ Classical.choose_spec (hvVec_ex u)
  obtain ⟨hHom⟩ := T.hom
  obtain ⟨a₀⟩ := hAne
  let φ : ℕ → B := fun v ↦
    if hv : v ∈ vars then f (fun ℓ ↦ eA.symm (vVec ⟨blpFirstIdx vars v,
      (blpFirstIdx_spec hv).1⟩ ℓ))
    else hHom.toFun a₀
  apply hnoHom
  rw [cspHasHom_iff]
  refine ⟨φ, fun c hc hclen ↦ ?_⟩
  obtain ⟨ci, hci, rfl⟩ := List.getElem_of_mem hc
  let K := (validTuples (F[ci]'hci).rel).length
  obtain ⟨tVec, htVec⟩ := exists_vec_of_sum_eq (L := L)
    (fun ti : Fin K ↦ m (V * dA + ci * maxTup + ti.1))
    (by rw [Fin.sum_univ_eq_sum_range (fun ti ↦ m (V * dA + ci * maxTup + ti))]
        exact hm_con ci hci)
  let Mat : Fin L → Fin (arity (F[ci]'hci).rel) → A :=
    fun ℓ j ↦ eA.symm ((validTuples (F[ci]'hci).rel)[(tVec ℓ).1] j)
  have hMat_mem : ∀ ℓ : Fin L, Mat ℓ ∈ T.left.rel (F[ci]'hci).rel := fun ℓ ↦
    (hvalid_mem _ _).1 (List.getElem_mem (tVec ℓ).2)
  have hpol_mem : (fun j : Fin (arity (F[ci]'hci).rel) ↦ f (fun ℓ ↦ Mat ℓ j)) ∈
      T.right.rel (F[ci]'hci).rel :=
    (isRelPolymorphism_iff.1 (mem_pol_iff.1 hfPol).2) (F[ci]'hci).rel Mat hMat_mem
  have hcol_eq : (fun j : Fin (arity (F[ci]'hci).rel) ↦ f (fun ℓ ↦ Mat ℓ j)) =
      fun j : Fin (arity (F[ci]'hci).rel) ↦
        φ ((F[ci]'hci).scope[j.1]'(hclen.symm ▸ j.2)) := by
    funext j
    have hjlt : j.1 < (F[ci]'hci).scope.length := hclen.symm ▸ j.2
    have hvmem : (F[ci]'hci).scope[j.1]'hjlt ∈ vars :=
      List.mem_flatMap.2 ⟨F[ci]'hci, List.getElem_mem hci, List.getElem_mem hjlt⟩
    have hgetD : (F[ci]'hci).scope.getD j.1 0 = (F[ci]'hci).scope[j.1]'hjlt :=
      List.getD_eq_getElem _ 0 hjlt
    let u : Fin V := ⟨blpFirstIdx vars ((F[ci]'hci).scope[j.1]'hjlt), (blpFirstIdx_spec hvmem).1⟩
    dsimp only [φ]
    simp only [hvmem, ↓reduceDIte]
    have hfib : ∀ b : A,
        (Finset.univ.filter fun ℓ : Fin L ↦ Mat ℓ j = b).card =
        (Finset.univ.filter fun ℓ : Fin L ↦ eA.symm (vVec u ℓ) = b).card := by
      intro b
      let a : Fin dA := eA b
      have hba : eA.symm a = b := eA.symm_apply_apply b
      rw [← hba]
      have hR_card :
          (Finset.univ.filter fun ℓ : Fin L ↦ eA.symm (vVec u ℓ) = eA.symm a).card =
          m (u.1 * dA + a.1) := by
        have hfil : (Finset.univ.filter fun ℓ : Fin L ↦ eA.symm (vVec u ℓ) = eA.symm a) =
            Finset.univ.filter fun ℓ : Fin L ↦ vVec u ℓ = a := by
          ext ℓ; simp [eA.symm.injective.eq_iff]
        rw [hfil, hvVec_card u a]
      have hL_card : (Finset.univ.filter fun ℓ : Fin L ↦ Mat ℓ j = eA.symm a).card =
          ∑ ti ∈ (blpMatchTis validTuples (F[ci]'hci).rel j a).toFinset,
            m (V * dA + ci * maxTup + ti) := by
        have hfil : (Finset.univ.filter fun ℓ : Fin L ↦ Mat ℓ j = eA.symm a) =
            (Finset.univ.filter fun ti : Fin K ↦
              (validTuples (F[ci]'hci).rel)[ti.1] j = a).biUnion
              (fun ti ↦ Finset.univ.filter fun ℓ : Fin L ↦ tVec ℓ = ti) := by
          ext ℓ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Mat, eA.symm.injective.eq_iff]
          exact ⟨fun h ↦ ⟨tVec ℓ, h, rfl⟩, by rintro ⟨ti, hti, rfl⟩; exact hti⟩
        rw [hfil, Finset.card_biUnion (fun t₁ _ t₂ _ hne ↦
          Finset.disjoint_left.2 fun ℓ h1 h2 ↦
            hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2))]
        simp_rw [htVec]
        refine Finset.sum_bij (fun ti _ ↦ ti.1) ?_ ?_ ?_ fun _ _ ↦ rfl
        · intro ti hti
          rw [List.mem_toFinset, blpMatchTis_mem_iff]
          exact ⟨ti.2, (Finset.mem_filter.1 hti).2⟩
        · intro t₁ _ t₂ _ h; exact Fin.ext h
        · intro ti hti
          rw [List.mem_toFinset, blpMatchTis_mem_iff] at hti
          obtain ⟨htilt, hget⟩ := hti
          exact ⟨⟨ti, htilt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hget⟩, rfl⟩
      rw [hL_card, hR_card]
      simpa only [u, hgetD] using hm_marg ci hci j a
    obtain ⟨σ, hσ⟩ := exists_perm_comp_eq_of_card_fiber_eq
      (fun ℓ ↦ Mat ℓ j) (fun ℓ ↦ eA.symm (vVec u ℓ)) hfib
    rw [← hσ]
    exact isSymmetricFun_iff.1 hfsym σ (fun ℓ ↦ eA.symm (vVec u ℓ))
  rwa [← hcol_eq]

/-- **Theorem 1.16** (`s.introduction.tex:210-212`, Brakensiek–Guruswami–Wrochna–Živný 2020,
Theorem 2): if a finite PCSP template `(A, B)` has symmetric polymorphisms of arbitrarily large
arities, then `PCSP(A, B)` is solvable in polynomial time (`PCSP T ∈ PromiseP`). -/
theorem theorem_blpAffine_symmetric_polyTime {Rel : Type} [Finite Rel] {arity : Rel → ℕ}
    (encRel : Rel ↪ List Bool) {A B : Type} [Finite A] [Finite B]
    (T : PCSPTemplate Rel arity A B)
    (hsym : ∀ L₀ : ℕ, ∃ L ≥ L₀, ∃ f ∈ (Pol T.left T.right).ops L, IsSymmetricFun f) :
    PCSP T ∈ PromiseP (encCSP encRel encNat) := by
  classical
  have : Fintype Rel := Fintype.ofFinite Rel
  have : Fintype A := Fintype.ofFinite A
  have : Fintype B := Fintype.ofFinite B
  rw [mem_PromiseP_iff]
  by_cases hAne : Nonempty A
  · let dA : ℕ := Fintype.card A
    have hdA_pos : 0 < dA := Fintype.card_pos
    let eA : A ≃ Fin dA := Fintype.equivFin A
    let allRels : List Rel := (Finset.univ : Finset Rel).toList
    have hallRels : ∀ r : Rel, r ∈ allRels := fun r ↦ Finset.mem_toList.2 (Finset.mem_univ r)
    let validTuples (r : Rel) : List (Fin (arity r) → Fin dA) :=
      ((Finset.univ : Finset (Fin (arity r) → Fin dA)).filter
        fun t ↦ (fun j ↦ eA.symm (t j)) ∈ T.left.rel r).toList
    have hvalid_mem : ∀ r t, t ∈ validTuples r ↔ (fun j ↦ eA.symm (t j)) ∈ T.left.rel r := by
      intro r t; simp [validTuples]
    let maxTup : ℕ := max 1 ((allRels.map fun r ↦ (validTuples r).length).foldl max 0)
    have hmaxTup_pos : 0 < maxTup := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    have hfoldl_max : ∀ (l : List ℕ) (acc : ℕ), acc ≤ l.foldl max acc ∧
        ∀ x ∈ l, x ≤ l.foldl max acc := by
      intro l
      induction l with
      | nil => intro acc; exact ⟨le_rfl, fun _ h ↦ nomatch h⟩
      | cons a t ih =>
        intro acc
        have h := ih (max acc a)
        refine ⟨(le_max_left acc a).trans h.1, fun x hx ↦ ?_⟩
        rcases List.mem_cons.1 hx with rfl | hxt
        · exact (le_max_right acc x).trans h.1
        · exact h.2 x hxt
    have hvalid_le_maxTup : ∀ r : Rel, (validTuples r).length ≤ maxTup := fun r ↦
      le_trans ((hfoldl_max _ 0).2 _ (List.mem_map.2 ⟨r, hallRels r, rfl⟩)) (le_max_right _ _)
    exact ⟨blpAffineDecider dA maxTup allRels validTuples,
      computableInPolyTime_blpAffineDecider encRel dA maxTup allRels validTuples,
      blpAffine_complete T dA maxTup hdA_pos hmaxTup_pos eA allRels hallRels validTuples
        hvalid_mem hvalid_le_maxTup,
      blpAffine_sound T hsym hAne dA maxTup hdA_pos hmaxTup_pos eA allRels hallRels validTuples
        hvalid_mem hvalid_le_maxTup⟩
  · -- When `A` is empty, `CSPHasHom T.left F` is impossible (since `0 : ℕ` has no image in `A`),
    -- so `(PCSP T).yes = ∅` and the constant `false` decider solves `PCSP T` in polynomial time.
    refine ⟨fun _ ↦ false, const false, fun F hF ↦ ?_, fun _ _ ↦ rfl⟩
    exfalso
    rw [mem_pcsp_yes_iff, cspHasHom_iff] at hF
    obtain ⟨_, φ, _⟩ := hF
    exact hAne ⟨φ 0⟩

end Papers.arxiv_2509_26248
