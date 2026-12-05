module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gary Greaves, Huu An Phan, "Characteristic
   polynomials of $\{\pm 1\}$-matrices modulo a power of $2$", arXiv:2511.08333 (v1),
   https://arxiv.org/abs/2511.08333. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2511_08333.Basic
public import Papers.arxiv_2511_08333.CoefficientLink
public import Papers.arxiv_2511_08333.Defs
public import Papers.arxiv_2511_08333.PowerSums

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# General Unit-Diagonal $\{\pm 1\}$-Matrices (`U_n`): Upper Bound and Theorem 1.2

Formalization of Section 3.1 of `arXiv:2511.08333v1` under standard Lean axioms: the upper bound
for $|\mathcal{C}_e(\mathsf{U}_n)|$ (`\label{lem:Uub}`) and the exact characterization of
$\mathcal{C}_e(\mathsf{U}_n)$ for all sufficiently large $n$ (`\label{thm:m1}`).

## Main declarations

- `Papers.«arxiv-2511.08333».card_charpolyModSet_unitDiag_le`: Lemma 3.1 (`\label{lem:Uub}`).
- `Papers.«arxiv-2511.08333».charpolyModSet_unitDiag_eq`: Theorem 1.2 (`\label{thm:m1}`).

## Source correspondence

- `paper.tex` (`arXiv:2511.08333v1`):
  - `L127-134`, `L379-443`: Lemma 3.1 (`\label{lem:Uub}`) and Theorem 1.2 (`\label{thm:m1}`).

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2511_08333

open Polynomial Matrix Finset BigOperators

/-! ### Section 3.1: Lemma 3.1 (`\label{lem:Uub}`) and Theorem 1.2 (`\label{thm:m1}`) -/

private lemma card_charpolyResidueTuple_image_le (e n : ℕ) :
    (charpolyModFinset e (unitDiagPmOneFinset n)).card ≤ 2 ^ e.choose 2 := by
  let S : Finset (Icc 2 e → ZMod (2 ^ e)) :=
    Fintype.piFinset fun i : Icc 2 e ↦ (Finset.range (2 ^ (e + 1 - (i : ℕ)))).image
      fun q : ℕ ↦ ((2 ^ ((i : ℕ) - 1) * (q : ℤ) : ℤ) : ZMod (2 ^ e))
  have hsub : charpolyModFinset e (unitDiagPmOneFinset n) ⊆ S := by
    intro t ht; rw [mem_charpolyModFinset] at ht; rcases ht with ⟨M, hM, rfl⟩
    rw [mem_unitDiagPmOneFinset] at hM; rw [Fintype.mem_piFinset]; intro i
    have hi := mem_Icc.mp i.2
    rcases two_pow_dvd_polyTopCoeff_charpoly_unitDiag hM (by omega : 1 ≤ (i : ℕ)) with ⟨r, hr⟩
    have hpos : (0 : ℤ) < 2 ^ (e + 1 - (i : ℕ)) := by positivity
    let q : ℕ := Int.toNat (r % (2 ^ (e + 1 - (i : ℕ)) : ℤ))
    have hq_eq : (q : ℤ) = r % (2 : ℤ) ^ (e + 1 - (i : ℕ)) :=
      Int.toNat_of_nonneg (Int.emod_nonneg r hpos.ne')
    refine mem_image.mpr
      ⟨q, mem_range.mpr (by exact_mod_cast hq_eq.symm ▸ Int.emod_lt_of_pos r hpos), ?_⟩
    rw [charpolyResidueTuple_apply, hr, ZMod.intCast_eq_intCast_iff_dvd_sub]
    rcases Int.ModEq.dvd (by rw [hq_eq]; exact Int.mod_modEq r _ :
        (q : ℤ) ≡ r [ZMOD (2 : ℤ) ^ (e + 1 - (i : ℕ))]).symm with ⟨t', ht'⟩
    have hpow : (2 : ℤ) ^ e = (2 : ℤ) ^ ((i : ℕ) - 1) * (2 : ℤ) ^ (e + 1 - (i : ℕ)) := by
      rw [← pow_add]; congr 1; omega
    exact ⟨-t', by
      calc (2 : ℤ) ^ ((i : ℕ) - 1) * r - (2 : ℤ) ^ ((i : ℕ) - 1) * (q : ℤ)
          = -((2 : ℤ) ^ ((i : ℕ) - 1) * ((q : ℤ) - r)) := by ring
        _ = (2 : ℤ) ^ e * (-t') := by rw [ht', ← mul_assoc, ← hpow]; ring⟩
  have hcardS : S.card ≤ ∏ i : Icc 2 e, 2 ^ (e + 1 - (i : ℕ)) := by
    dsimp [S]; rw [Fintype.card_piFinset]
    exact Finset.prod_le_prod
      (fun i _ ↦ (Finset.card_image_le).trans (by rw [Finset.card_range]))
  have hprod : (∏ i : Icc 2 e, 2 ^ (e + 1 - (i : ℕ))) = 2 ^ e.choose 2 := by
    rw [Finset.prod_coe_sort (Icc 2 e) (fun i ↦ 2 ^ (e + 1 - i)), Finset.prod_pow_eq_pow_sum]
    congr 1; rcases le_or_gt e 1 with he | he
    · rw [show Icc 2 e = ∅ by ext i; simp only [mem_Icc, notMem_empty, iff_false]; omega,
        sum_empty]; interval_cases e <;> simp
    · have hsum_bij : ∑ i ∈ Icc 2 e, (e + 1 - i) = ∑ j ∈ range e, j := by
        rw [show range e = insert 0 (Icc 1 (e - 1)) by
          ext j; simp only [mem_range, mem_insert, mem_Icc]; omega, sum_insert (by simp), zero_add]
        exact sum_bij (fun i _ ↦ e + 1 - i)
          (fun i hi ↦ by rw [mem_Icc] at hi; exact mem_Icc.mpr ⟨by omega, by omega⟩)
          (fun i₁ hi₁ i₂ hi₂ heq ↦ by rw [mem_Icc] at hi₁ hi₂; omega)
          (fun j hj ↦ by rw [mem_Icc] at hj; exact ⟨e + 1 - j, mem_Icc.mpr ⟨by omega, by omega⟩,
            by omega⟩)
          (fun _ _ ↦ rfl)
      rw [hsum_bij, Finset.sum_range_id, Nat.choose_two_right]
  exact (Finset.card_le_card hsub).trans (hcardS.trans hprod.le)

/-- Lemma 3.1 (`\label{lem:Uub}`, `paper.tex:379-386`): `|C_e(U_n)| ≤ 2^(e.choose 2)`. -/
theorem card_charpolyModSet_unitDiag_le (e n : ℕ) :
    (charpolyModSet e (unitDiagPmOneMatrices n)).ncard ≤ 2 ^ e.choose 2 := by
  rw [ncard_charpolyModSet_unitDiag]; exact card_charpolyResidueTuple_image_le e n

private lemma isLoopless_directedPathDigraph (m : ℕ) :
    (directedPathDigraph m).IsLoopless := by
  rw [Digraph.isLoopless_iff]; intro i hadj; rw [directedPathDigraph_adj] at hadj; omega

private lemma charpoly_directedPathDigraph (m : ℕ) :
    ((directedPathDigraph m).adjMatrix ℤ).charpoly = X ^ m := by
  have hup : ((directedPathDigraph m).adjMatrix ℤ).IsUpperTriangular := by
    intro i j hij
    classical
    rw [Digraph.adjMatrix_apply, directedPathDigraph_adj]
    split_ifs with h
    · exfalso; have hlt : (j : ℕ) < (i : ℕ) := hij; omega
    · rfl
  rw [Matrix.charpoly_of_isUpperTriangular _ hup]
  have hdiag : ∀ i : Fin m, (directedPathDigraph m).adjMatrix ℤ i i = 0 := fun i ↦
    Digraph.adjMatrix_apply_of_not_adj ((isLoopless_directedPathDigraph m).not_adj_self i)
  simp [hdiag]

private lemma adjMatrix_directedPathDigraph_pow (m k : ℕ) (i j : Fin m) :
    ((directedPathDigraph m).adjMatrix ℤ ^ k) i j = if (j : ℕ) = (i : ℕ) + k then 1 else 0 := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Nat.add_zero, Fin.ext_iff]
    by_cases hij : (j : ℕ) = (i : ℕ) <;> simp [hij, Ne.symm]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    classical
    have hterm : ∀ x : Fin m, ((directedPathDigraph m).adjMatrix ℤ ^ k) i x *
        (directedPathDigraph m).adjMatrix ℤ x j =
        if (x : ℕ) = (i : ℕ) + k ∧ (j : ℕ) = (x : ℕ) + 1 then 1 else 0 := fun x ↦ by
      rw [ih i x, Digraph.adjMatrix_apply, directedPathDigraph_adj]; split_ifs <;> simp_all
    simp_rw [hterm]
    by_cases hjk : (j : ℕ) = (i : ℕ) + (k + 1)
    · rw [sum_eq_single ⟨(i : ℕ) + k, by omega⟩]
      · simp [hjk, add_assoc]
      · intro x _ hxne; split_ifs with hx <;> [exact absurd (Fin.ext hx.1) hxne; rfl]
      · intro hnot; exact absurd (mem_univ _) hnot
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjk)]
      exact sum_eq_zero fun x _ ↦ by split_ifs with hx <;> [omega; rfl]

private lemma walkSum_directedPathDigraph (m k : ℕ) :
    walkSum ((directedPathDigraph m).adjMatrix ℤ) k = if k ≤ m then (m - k : ℤ) else 0 := by
  rw [walkSum_eq_sum]; simp_rw [adjMatrix_directedPathDigraph_pow]
  by_cases hkm : k ≤ m
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkm h)]
    have hrow : ∀ i : Fin m,
        (∑ j : Fin m, (if (j : ℕ) = (i : ℕ) + k then (1 : ℤ) else 0)) =
          if (i : ℕ) + k < m then 1 else 0 := fun i ↦ by
      by_cases hi : (i : ℕ) + k < m
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h), sum_eq_single ⟨(i : ℕ) + k, hi⟩]
        · simp
        · intro j _ hjne; split_ifs with hj <;> [exact absurd (Fin.ext hj) hjne; rfl]
        · intro hnot; exact absurd (mem_univ _) hnot
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
        exact sum_eq_zero fun j _ ↦ by split_ifs with hj <;> [omega; rfl]
    simp_rw [hrow]
    have hfilt : (Finset.univ.filter fun i : Fin m ↦ (i : ℕ) + k < m) =
        (Finset.range (m - k)).attach.image
          fun x ↦ ⟨x.1, by have := x.2; rw [mem_range] at this; omega⟩ := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists,
        mem_range]
      exact ⟨fun hi ↦ ⟨i.1, by omega, Fin.ext rfl⟩, fun ⟨x, hx, h⟩ ↦ by subst h; dsimp; omega⟩
    have hcard : (Finset.univ.filter fun i : Fin m ↦ (i : ℕ) + k < m).card = m - k := by
      rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (Fin.mk.inj h)),
        Finset.card_attach, Finset.card_range]
    rw [show (∑ i : Fin m, if (i : ℕ) + k < m then (1 : ℤ) else 0) =
        ((Finset.univ.filter fun i : Fin m ↦ (i : ℕ) + k < m).card : ℤ) by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]; simp, hcard]; omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkm)]
    exact sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ by split_ifs with h <;> [omega; rfl]

private lemma adjMatrix_sum {U W : Type*} (D₁ : Digraph U) (D₂ : Digraph W) :
    (D₁.sum D₂).adjMatrix ℤ = Matrix.fromBlocks (D₁.adjMatrix ℤ) 0 0 (D₂.adjMatrix ℤ) := by
  classical
  ext (u₁ | w₁) (u₂ | w₂) <;> simp [Digraph.adjMatrix_apply]

private lemma charpoly_adjMatrix_digraph_sum {U W : Type*} [Fintype U] [DecidableEq U]
    [Fintype W] [DecidableEq W] (D₁ : Digraph U) (D₂ : Digraph W) :
    ((D₁.sum D₂).adjMatrix ℤ).charpoly =
      (D₁.adjMatrix ℤ).charpoly * (D₂.adjMatrix ℤ).charpoly := by
  rw [adjMatrix_sum, Matrix.charpoly_fromBlocks_zero₁₂]

private lemma walkSum_adjMatrix_digraph_sum {U W : Type*} [Fintype U] [DecidableEq U]
    [Fintype W] [DecidableEq W] (D₁ : Digraph U) (D₂ : Digraph W) (k : ℕ) :
    walkSum ((D₁.sum D₂).adjMatrix ℤ) k =
      walkSum (D₁.adjMatrix ℤ) k + walkSum (D₂.adjMatrix ℤ) k := by
  rw [adjMatrix_sum, walkSum_fromBlocks_diag]

private lemma isLoopless_digraph_sum {U W : Type*} {D₁ : Digraph U} {D₂ : Digraph W}
    (h₁ : D₁.IsLoopless) (h₂ : D₂.IsLoopless) : (D₁.sum D₂).IsLoopless := by
  rw [Digraph.isLoopless_iff] at h₁ h₂ ⊢; rintro (u | w) <;> simp [h₁, h₂]

private lemma isLoopless_disjointCopies {ι V : Type*} {D : Digraph V} (hD : D.IsLoopless) :
    (Digraph.disjointCopies ι D).IsLoopless := by
  rw [Digraph.isLoopless_iff] at hD ⊢; rintro ⟨i, v⟩; simp [hD v]

private lemma adjMatrix_disjointCopies_pow {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] (D : Digraph V) (k : ℕ) (p q : ι × V) :
    ((Digraph.disjointCopies ι D).adjMatrix ℤ ^ k) p q =
      if p.1 = q.1 then ((D.adjMatrix ℤ ^ k) p.2 q.2) else 0 := by
  induction k generalizing p q with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    by_cases h1 : p.1 = q.1
    · by_cases h2 : p.2 = q.2
      · simp [Prod.ext h1 h2]
      · simp [h1, h2, show p ≠ q from fun h ↦ h2 (congrArg Prod.snd h)]
    · simp [h1, show p ≠ q from fun h ↦ h1 (congrArg Prod.fst h)]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    classical
    have hterm : ∀ r : ι × V, ((Digraph.disjointCopies ι D).adjMatrix ℤ ^ k) p r *
        (Digraph.disjointCopies ι D).adjMatrix ℤ r q =
        if p.1 = r.1 ∧ r.1 = q.1 then
          ((D.adjMatrix ℤ ^ k) p.2 r.2) * D.adjMatrix ℤ r.2 q.2 else 0 := fun r ↦ by
      rw [ih p r, Digraph.adjMatrix_apply, Digraph.disjointCopies_adj, Digraph.adjMatrix_apply]
      split_ifs <;> simp_all
    simp_rw [hterm]
    by_cases hpq : p.1 = q.1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpq h), pow_succ, Matrix.mul_apply,
        Fintype.sum_prod_type, sum_eq_single p.1]
      · exact sum_congr rfl fun v _ ↦ by simp [hpq]
      · intro i _ hine; exact sum_eq_zero fun v _ ↦ by simp [hine.symm]
      · intro hnot; exact absurd (mem_univ p.1) hnot
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpq)]
      exact sum_eq_zero fun r _ ↦ by split_ifs with hr <;> [exact absurd (hr.1.trans hr.2) hpq; rfl]

private lemma walkSum_disjointCopies {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] (D : Digraph V) (k : ℕ) :
    walkSum ((Digraph.disjointCopies ι D).adjMatrix ℤ) k =
      (Fintype.card ι : ℤ) * walkSum (D.adjMatrix ℤ) k := by
  rw [walkSum_eq_sum, walkSum_eq_sum]; simp_rw [adjMatrix_disjointCopies_pow, Fintype.sum_prod_type]
  have hinner : ∀ (i : ι) (u : V),
      (∑ j : ι, ∑ v : V, if i = j then (D.adjMatrix ℤ ^ k) u v else 0) =
        ∑ v : V, (D.adjMatrix ℤ ^ k) u v := fun i u ↦ by
    rw [sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · intro hnot; exact absurd (mem_univ i) hnot
  simp_rw [hinner]; rw [sum_const, card_univ, nsmul_eq_mul]

private lemma charpoly_of_isEmpty {V : Type*} [Fintype V] [DecidableEq V] [IsEmpty V]
    (M : Matrix V V ℤ) : M.charpoly = 1 :=
  Matrix.det_isEmpty

private lemma charpoly_disjointCopies_fin {V : Type*} [Fintype V] [DecidableEq V]
    (m : ℕ) (D : Digraph V) :
    ((Digraph.disjointCopies (Fin m) D).adjMatrix ℤ).charpoly =
      (D.adjMatrix ℤ).charpoly ^ m := by
  induction m with
  | zero => rw [pow_zero]; exact charpoly_of_isEmpty _
  | succ m ih =>
    let e : (Fin m × V) ⊕ V ≃ Fin (m + 1) × V :=
      (Equiv.sumCongr (Equiv.refl _) (Equiv.uniqueProd V PUnit).symm).trans
        ((Equiv.sumProdDistrib (Fin m) PUnit V).symm.trans
          (Equiv.prodCongr
            ((Equiv.optionEquivSumPUnit.{0} (Fin m)).symm.trans (finSuccEquiv m).symm)
            (Equiv.refl V)))
    have hmat : Matrix.reindex e e (((Digraph.disjointCopies (Fin m) D).sum D).adjMatrix ℤ) =
        (Digraph.disjointCopies (Fin (m + 1)) D).adjMatrix ℤ := by
      classical
      ext ⟨⟨_ | i, hi⟩, u⟩ ⟨⟨_ | j, hj⟩, v⟩
      · change (((Digraph.disjointCopies (Fin m) D).sum D).adjMatrix ℤ) (Sum.inr u) (Sum.inr v) = _
        simp [Digraph.adjMatrix_apply, Digraph.sum_adj_inr_inr]
      · change (((Digraph.disjointCopies (Fin m) D).sum D).adjMatrix ℤ) (Sum.inr u)
            (Sum.inl (⟨j, Nat.succ_lt_succ_iff.mp hj⟩, v)) = _
        simp [Digraph.adjMatrix_apply, Digraph.sum_adj_inr_inl]
      · change (((Digraph.disjointCopies (Fin m) D).sum D).adjMatrix ℤ)
            (Sum.inl (⟨i, Nat.succ_lt_succ_iff.mp hi⟩, u)) (Sum.inr v) = _
        simp [Digraph.adjMatrix_apply, Digraph.sum_adj_inl_inr]
      · change (((Digraph.disjointCopies (Fin m) D).sum D).adjMatrix ℤ)
            (Sum.inl (⟨i, Nat.succ_lt_succ_iff.mp hi⟩, u))
            (Sum.inl (⟨j, Nat.succ_lt_succ_iff.mp hj⟩, v)) = _
        simp [Digraph.adjMatrix_apply, Digraph.sum_adj_inl_inl, Fin.ext_iff]
    rw [← hmat, Matrix.charpoly_reindex, charpoly_adjMatrix_digraph_sum, ih, pow_succ]

private lemma charpoly_disjointCopies {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] (D : Digraph V) :
    ((Digraph.disjointCopies ι D).adjMatrix ℤ).charpoly =
      (D.adjMatrix ℤ).charpoly ^ Fintype.card ι := by
  let e : Fin (Fintype.card ι) × V ≃ ι × V :=
    Equiv.prodCongr (Fintype.equivFin ι).symm (Equiv.refl V)
  have hmat : Matrix.reindex e e
      ((Digraph.disjointCopies (Fin (Fintype.card ι)) D).adjMatrix ℤ) =
      (Digraph.disjointCopies ι D).adjMatrix ℤ := by
    classical
    ext ⟨i, u⟩ ⟨j, v⟩; simp [Matrix.reindex_apply, e, Digraph.adjMatrix_apply]
  rw [← hmat, Matrix.charpoly_reindex, charpoly_disjointCopies_fin]

private noncomputable def gammaBlock (e f : ℕ) :=
  (Digraph.disjointCopies (Fin (2 ^ e - 1)) (directedPathDigraph (f - 1))).sum
    (directedPathDigraph (f - 1 + 2 ^ e))

private lemma card_gammaBlock {e f : ℕ} (hf : 1 ≤ f) :
    Fintype.card (Fin (2 ^ e - 1) × Fin (f - 1) ⊕ Fin (f - 1 + 2 ^ e)) = 2 ^ e * f := by
  have h2e : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by norm_num)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; zify [h2e, hf]; ring

private lemma isLoopless_gammaBlock (e f : ℕ) : (gammaBlock e f).IsLoopless :=
  isLoopless_digraph_sum (isLoopless_disjointCopies (isLoopless_directedPathDigraph _))
    (isLoopless_directedPathDigraph _)

private lemma charpoly_gammaBlock {e f : ℕ} (hf : 1 ≤ f) :
    ((gammaBlock e f).adjMatrix ℤ).charpoly = X ^ (2 ^ e * f) := by
  rw [gammaBlock, charpoly_adjMatrix_digraph_sum, charpoly_disjointCopies,
    charpoly_directedPathDigraph, charpoly_directedPathDigraph, Fintype.card_fin, ← pow_mul,
    ← pow_add]
  congr 1; have h2e : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by norm_num); zify [h2e, hf]; ring

private lemma walkSum_gammaBlock_mod {e f k : ℕ} (hf : 1 ≤ f) (hk : k ≤ e) :
    ((walkSum ((gammaBlock e f).adjMatrix ℤ) k : ℤ) : ZMod (2 ^ e)) =
      if k < f then 0 else (((f : ℤ) - (k : ℤ) - 1 : ℤ) : ZMod (2 ^ e)) := by
  rw [gammaBlock, walkSum_adjMatrix_digraph_sum, walkSum_disjointCopies, Fintype.card_fin,
    walkSum_directedPathDigraph, walkSum_directedPathDigraph]
  have hk_lt_pow : k < 2 ^ e := lt_of_le_of_lt hk Nat.lt_two_pow_self
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : k ≤ f - 1 + 2 ^ e) h)]
  by_cases hkf : k < f
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : k ≤ f - 1) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hkf h)]
    have heq : ((2 ^ e - 1 : ℕ) : ℤ) * ((f - 1 : ℕ) - (k : ℤ)) +
        (((f - 1 + 2 ^ e : ℕ) : ℤ) - (k : ℤ)) = (2 : ℤ) ^ e * ((f : ℤ) - (k : ℤ)) := by
      have h2e : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by norm_num); push_cast [h2e, hf]; ring
    rw [heq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast dvd_mul_right ((2 : ℤ) ^ e) ((f : ℤ) - (k : ℤ))
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : ¬ k ≤ f - 1)), mul_zero, zero_add,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hkf), ZMod.intCast_eq_intCast_iff_dvd_sub]
    exact ⟨-1, by push_cast [hf]; ring⟩

private lemma exists_multipliers_system {e : ℕ} (he : 2 ≤ e) (c : Icc 2 e → ZMod (2 ^ e)) :
    ∃ d : Fin (e - 1) → ℕ, (∀ j : Fin (e - 1), d j ∈ Icc 1 (2 ^ e)) ∧
      ∀ i : Icc 2 e, ∑ j : Fin (e - 1),
        (if (j : ℕ) + 1 < (i : ℕ) then
          ((d j : ℤ) * ((j : ℕ) + 1 - (i : ℕ) : ℤ) : ZMod (2 ^ e)) else 0) =
        (-1 : ZMod (2 ^ e)) ^ (i : ℕ) * c i := by
  have hstep : ∀ r : ℕ, r ≤ e - 1 → ∃ d : Fin r → ℕ, (∀ j : Fin r, d j ∈ Icc 1 (2 ^ e)) ∧
      ∀ (i : Icc 2 (r + 1)) (hir : (i : ℕ) ≤ e), ∑ j : Fin r,
        (if (j : ℕ) + 1 < (i : ℕ) then
          ((d j : ℤ) * ((j : ℕ) + 1 - (i : ℕ) : ℤ) : ZMod (2 ^ e)) else 0) =
        (-1 : ZMod (2 ^ e)) ^ (i : ℕ) * c ⟨i.1, mem_Icc.mpr ⟨(mem_Icc.mp i.2).1, hir⟩⟩ := by
    intro r; induction r with
    | zero =>
      intro _; exact ⟨Fin.elim0, fun j ↦ j.elim0, fun i _ ↦ by
        exfalso; have := mem_Icc.mp i.2; omega⟩
    | succ r ih =>
      intro hr; obtain ⟨d, hd_mem, hd_eq⟩ := ih (by omega)
      let S : ZMod (2 ^ e) := ∑ j : Fin r,
        (((d j : ℤ) * ((j : ℕ) + 1 - ((r + 2 : ℕ) : ℤ)) : ℤ) : ZMod (2 ^ e))
      let target : ZMod (2 ^ e) :=
        S - (-1 : ZMod (2 ^ e)) ^ (r + 2) * c ⟨r + 2, mem_Icc.mpr ⟨by omega, by omega⟩⟩
      let m : ℕ := if target.val = 0 then 2 ^ e else target.val
      have hpos : 0 < 2 ^ e := Nat.two_pow_pos e; have : NeZero (2 ^ e) := ⟨hpos.ne'⟩
      have hm_mem : m ∈ Icc 1 (2 ^ e) := by
        have hlt := ZMod.val_lt target; by_cases hz : target.val = 0
        · simp only [m, hz, ↓reduceIte, mem_Icc]; exact ⟨hpos, le_rfl⟩
        · simp only [m, hz, ↓reduceIte, mem_Icc]; exact ⟨Nat.pos_of_ne_zero hz, hlt.le⟩
      have hm_cast : ((m : ℤ) : ZMod (2 ^ e)) = target := by
        by_cases hz : target.val = 0
        · simp only [m, hz, ↓reduceIte]
          rw [show target = 0 by rw [← ZMod.natCast_zmod_val target, hz, Nat.cast_zero]]
          norm_cast; simp
        · simp only [m, hz, ↓reduceIte, Int.cast_natCast, ZMod.natCast_zmod_val]
      let d' : Fin (r + 1) → ℕ := Fin.snoc d m
      refine ⟨d',
        fun j ↦ Fin.lastCases (by simpa [d'] using hm_mem) (fun k ↦ by simpa [d'] using hd_mem k) j,
        fun i hir ↦ ?_⟩
      have hi := mem_Icc.mp i.2; rw [Fin.sum_univ_castSucc]
      by_cases hi_eq : (i : ℕ) = r + 2
      · have hlast : (if (Fin.last r : ℕ) + 1 < (i : ℕ) then
            ((d' (Fin.last r) : ℤ) * ((Fin.last r : ℕ) + 1 - (i : ℕ) : ℤ) : ZMod (2 ^ e))
            else 0) = -target := by
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by simp [hi_eq]) h),
            show d' (Fin.last r) = m from Fin.snoc_last (α := fun _ ↦ ℕ) m d]
          simp only [Fin.val_last, hi_eq]; push_cast [hm_cast]; ring
        have hinit : ∑ k : Fin r, (if (k.castSucc : ℕ) + 1 < (i : ℕ) then
            ((d' k.castSucc : ℤ) * ((k.castSucc : ℕ) + 1 - (i : ℕ) : ℤ) : ZMod (2 ^ e))
            else 0) = S := by
          refine sum_congr rfl fun k _ ↦ ?_
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by have := k.isLt; simp; omega) h),
            show d' k.castSucc = d k from Fin.snoc_castSucc (α := fun _ ↦ ℕ) m d k, hi_eq]; simp
        rw [hinit, hlast, show c ⟨i.1, mem_Icc.mpr ⟨hi.1, hir⟩⟩ =
          c ⟨r + 2, mem_Icc.mpr ⟨by omega, by omega⟩⟩ from congrArg c (Subtype.ext hi_eq)]
        simp only [target]; rw [hi_eq]; ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by simp; omega)), add_zero]
        convert hd_eq ⟨i.1, mem_Icc.mpr ⟨hi.1, by omega⟩⟩ hir using 1
        exact sum_congr rfl fun k _ ↦ by
          simp only [Fin.val_castSucc,
            show d' k.castSucc = d k from Fin.snoc_castSucc (α := fun _ ↦ ℕ) m d k]
  obtain ⟨d, hd_mem, hd_eq⟩ := hstep (e - 1) (le_refl _); refine ⟨d, hd_mem, fun i ↦ ?_⟩
  have hi := mem_Icc.mp i.2
  simpa [show e - 1 + 1 = e by omega] using hd_eq ⟨i.1, mem_Icc.mpr ⟨hi.1, by omega⟩⟩ hi.2

private def blocksVertex (e : ℕ) (d : ℕ → ℕ) : ℕ → Type
  | 0 => Fin 0
  | r + 1 => blocksVertex e d r ⊕ Fin (d r) × (Fin (2 ^ e - 1) × Fin r ⊕ Fin (r + 2 ^ e))

private instance instFintypeBlocksVertex (e : ℕ) (d : ℕ → ℕ) :
    ∀ r : ℕ, Fintype (blocksVertex e d r)
  | 0 => inferInstanceAs (Fintype (Fin 0))
  | r + 1 => by
    let _ := instFintypeBlocksVertex e d r; exact inferInstanceAs (Fintype (blocksVertex e d r ⊕ _))

private instance instDecidableEqBlocksVertex (e : ℕ) (d : ℕ → ℕ) :
    ∀ r : ℕ, DecidableEq (blocksVertex e d r)
  | 0 => inferInstanceAs (DecidableEq (Fin 0))
  | r + 1 => by
    let _ := instDecidableEqBlocksVertex e d r
    exact inferInstanceAs (DecidableEq (blocksVertex e d r ⊕ _))

private noncomputable def blocksDigraph (e : ℕ) (d : ℕ → ℕ) : ∀ r : ℕ, Digraph (blocksVertex e d r)
  | 0 => directedPathDigraph 0
  | r + 1 =>
    (blocksDigraph e d r).sum (Digraph.disjointCopies (Fin (d r)) (gammaBlock e (r + 1)))

private lemma blocksDigraph_isLoopless (e : ℕ) (d : ℕ → ℕ) :
    ∀ r : ℕ, (blocksDigraph e d r).IsLoopless
  | 0 => isLoopless_directedPathDigraph 0
  | r + 1 => isLoopless_digraph_sum (blocksDigraph_isLoopless e d r)
    (isLoopless_disjointCopies (isLoopless_gammaBlock e (r + 1)))

private lemma blocksDigraph_card (e : ℕ) (d : ℕ → ℕ) (r : ℕ) :
    Fintype.card (blocksVertex e d r) = ∑ j ∈ range r, 2 ^ e * (j + 1) * d j := by
  induction r with
  | zero => change Fintype.card (Fin 0) = 0; simp
  | succ r ih =>
    have hsum : Fintype.card (blocksVertex e d (r + 1)) = Fintype.card (blocksVertex e d r) +
        Fintype.card (Fin (d r) × (Fin (2 ^ e - 1) × Fin r ⊕ Fin (r + 2 ^ e))) := by
      let _ := instFintypeBlocksVertex e d r; exact Fintype.card_sum
    have hgam : Fintype.card (Fin (2 ^ e - 1) × Fin r ⊕ Fin (r + 2 ^ e)) = 2 ^ e * (r + 1) := by
      simpa using card_gammaBlock (e := e) (f := r + 1) (by omega)
    rw [hsum, ih, Fintype.card_prod, Fintype.card_fin, hgam, sum_range_succ]; ring

private lemma blocksDigraph_charpoly (e : ℕ) (d : ℕ → ℕ) (r : ℕ) :
    ((blocksDigraph e d r).adjMatrix ℤ).charpoly =
      X ^ (∑ j ∈ range r, 2 ^ e * (j + 1) * d j) := by
  induction r with
  | zero =>
    let _ : IsEmpty (blocksVertex e d 0) := inferInstanceAs (IsEmpty (Fin 0))
    exact charpoly_of_isEmpty _
  | succ r ih =>
    let _ := instFintypeBlocksVertex e d r; let _ := instDecidableEqBlocksVertex e d r
    change (((blocksDigraph e d r).sum
      (Digraph.disjointCopies (Fin (d r)) (gammaBlock e (r + 1)))).adjMatrix ℤ).charpoly = _
    rw [charpoly_adjMatrix_digraph_sum, ih, charpoly_disjointCopies, Fintype.card_fin,
      charpoly_gammaBlock (by omega : 1 ≤ r + 1), ← pow_mul, ← pow_add, sum_range_succ]

private lemma blocksDigraph_walkSum (e : ℕ) (d : ℕ → ℕ) (k r : ℕ) :
    walkSum ((blocksDigraph e d r).adjMatrix ℤ) k =
      ∑ j ∈ range r, (d j : ℤ) * walkSum ((gammaBlock e (j + 1)).adjMatrix ℤ) k := by
  induction r with
  | zero =>
    let _ : IsEmpty (blocksVertex e d 0) := inferInstanceAs (IsEmpty (Fin 0))
    rw [range_zero, sum_empty, walkSum_eq_sum]; exact sum_eq_zero fun i _ ↦ isEmptyElim i
  | succ r ih =>
    let _ := instFintypeBlocksVertex e d r; let _ := instDecidableEqBlocksVertex e d r
    change walkSum (((blocksDigraph e d r).sum
      (Digraph.disjointCopies (Fin (d r)) (gammaBlock e (r + 1)))).adjMatrix ℤ) k = _
    rw [walkSum_adjMatrix_digraph_sum, ih, walkSum_disjointCopies, Fintype.card_fin,
      sum_range_succ]

/-- Theorem 1.2 (`\label{thm:m1}`, `paper.tex:127-134`, `399-443`): for each `e : ℕ` and
all sufficiently large `n`, `C_e(U_n)` consists of all tuples `(t_2, ..., t_e) ∈ (ZMod (2^e))^{e-1}`
such that `2^(i - 1) ∣ a_i` for some integer lift `a_i` of `t_i`. -/
theorem charpolyModSet_unitDiag_eq (e : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N < n →
      charpolyModSet e (unitDiagPmOneMatrices n) =
        {t : Icc 2 e → ZMod (2 ^ e) |
          ∀ i : Icc 2 e, ∃ a : ℤ, (2 : ℤ) ^ ((i : ℕ) - 1) ∣ a ∧ (a : ZMod (2 ^ e)) = t i} := by
  refine ⟨2 ^ (2 * e) * (e + 1).choose 2, fun n hn ↦ ?_⟩; ext t; constructor
  · intro ht; rw [mem_charpolyModSet] at ht; rcases ht with ⟨M, hM, rfl⟩; intro i
    have hi := mem_Icc.mp i.2
    exact ⟨polyTopCoeff M.charpoly (i : ℕ),
      two_pow_dvd_polyTopCoeff_charpoly_unitDiag hM (by omega),
      (charpolyResidueTuple_apply e M i).symm⟩
  · intro ht; rcases le_or_gt e 1 with he | he
    · have hJU : allOnesMatrix (Fin n) ∈ unitDiagPmOneMatrices n := by
        rw [mem_unitDiagPmOneMatrices, isUnitDiagPmOneMatrix_iff]
        exact ⟨fun _ ↦ by simp, fun _ _ ↦ Or.inl (by simp)⟩
      exact mem_charpolyModSet.mpr ⟨_, hJU, by ext i; exfalso; have := mem_Icc.mp i.2; omega⟩
    · choose c hc_dvd hc_cast using fun i : Icc 2 e ↦ ht i
      let q : Icc 2 e → ZMod (2 ^ e) := fun i ↦ (((hc_dvd i).choose : ℤ) : ZMod (2 ^ e))
      obtain ⟨d, hd_mem, hd_eq⟩ := exists_multipliers_system he q
      let d' : ℕ → ℕ := fun j ↦ if h : j < e - 1 then d ⟨j, h⟩ else 0
      have hd'_eq : ∀ j : Fin (e - 1), d' j.1 = d j := fun j ↦ by simp [d', j.isLt]
      let S_size : ℕ := ∑ j ∈ range (e - 1), 2 ^ e * (j + 1) * d' j
      have hS_le : S_size ≤ 2 ^ (2 * e) * (e + 1).choose 2 := by
        have hsum_bound : S_size ≤ ∑ j ∈ range (e - 1), 2 ^ e * (j + 1) * 2 ^ e :=
          sum_le_sum fun j hj ↦ by
            rw [mem_range] at hj
            exact Nat.mul_le_mul_left _ ((hd'_eq ⟨j, hj⟩ ▸ (mem_Icc.mp (hd_mem ⟨j, hj⟩))).2)
        have hsum_eq :
            ∑ j ∈ range (e - 1), 2 ^ e * (j + 1) * 2 ^ e = 2 ^ (2 * e) * (e * (e - 1) / 2) := by
          rw [show ∑ j ∈ range (e - 1), 2 ^ e * (j + 1) * 2 ^ e =
              2 ^ (2 * e) * ∑ j ∈ range (e - 1), (j + 1) by
            rw [Finset.mul_sum]; exact sum_congr rfl fun j _ ↦ by rw [two_mul, pow_add]; ring]
          congr 1; rw [show ∑ j ∈ range (e - 1), (j + 1) = ∑ j ∈ range e, j by
            conv_rhs => rw [show e = (e - 1) + 1 by omega, Finset.sum_range_succ']; simp,
            Finset.sum_range_id]
        have hchoose_ge : e * (e - 1) / 2 ≤ (e + 1).choose 2 := by
          rw [Nat.choose_two_right]
          exact Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
        exact hsum_bound.trans (hsum_eq.le.trans (Nat.mul_le_mul_left _ hchoose_ge))
      have hS_le_n : S_size ≤ n := hS_le.trans hn.le; let m : ℕ := n - S_size
      let B := blocksDigraph e d' (e - 1)
      let Γ := B.sum (Digraph.disjointCopies (Fin m) (directedPathDigraph 1))
      have hΓ_loop : Γ.IsLoopless := isLoopless_digraph_sum (blocksDigraph_isLoopless e d' (e - 1))
        (isLoopless_disjointCopies (isLoopless_directedPathDigraph 1))
      have hΓ_card : Fintype.card (blocksVertex e d' (e - 1) ⊕ Fin m × Fin 1) = n := by
        rw [Fintype.card_sum, blocksDigraph_card, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, mul_one]; change S_size + (n - S_size) = n; omega
      have hΓ_char : (Γ.adjMatrix ℤ).charpoly = X ^ n := by
        simp only [Γ, charpoly_adjMatrix_digraph_sum, charpoly_disjointCopies,
          charpoly_directedPathDigraph, Fintype.card_fin, pow_one]
        rw [show B = blocksDigraph e d' (e - 1) from rfl, blocksDigraph_charpoly, ← pow_add]
        congr 1; change S_size + (n - S_size) = n; omega
      have hΓ_coeff_zero : ∀ j : ℕ, 1 ≤ j → polyTopCoeff (Γ.adjMatrix ℤ).charpoly j = 0 := by
        intro j hj; rw [hΓ_char]; have hdeg : (X ^ n : ℤ[X]).natDegree = n := natDegree_X_pow n
        by_cases hjn : j ≤ n
        · rw [polyTopCoeff_of_le (by rw [hdeg]; exact hjn), hdeg, coeff_X_pow]
          exact ite_eq_right_iff.mpr (fun h ↦ by omega)
        · exact polyTopCoeff_of_gt (by rw [hdeg]; omega)
      convert charpolyResidue_of_loopless_digraph_mem_charpolyModSet hΓ_loop hΓ_card e using 1
      ext i; have hi := mem_Icc.mp i.2
      rw [polyTopCoeff_charpoly_pmOneMatrixOfDigraph Γ (by omega : 1 ≤ (i : ℕ)),
        hΓ_coeff_zero (i : ℕ) (by omega), mul_zero, zero_add]
      have hsum_single : ∑ r ∈ Icc 1 (i : ℕ), polyTopCoeff (Γ.adjMatrix ℤ).charpoly ((i : ℕ) - r) *
          walkSum (Γ.adjMatrix ℤ) (r - 1) = walkSum (Γ.adjMatrix ℤ) ((i : ℕ) - 1) := by
        rw [sum_eq_single (i : ℕ)]
        · rw [Nat.sub_self, polyTopCoeff_monic_zero (Matrix.charpoly_monic _), one_mul]
        · intro r hr _; rw [mem_Icc] at hr; rw [hΓ_coeff_zero ((i : ℕ) - r) (by omega), zero_mul]
        · intro hnot; exact absurd (mem_Icc.mpr ⟨by omega, le_rfl⟩) hnot
      have hwalk_pad : walkSum
          ((Digraph.disjointCopies (Fin m) (directedPathDigraph 1)).adjMatrix ℤ)
          ((i : ℕ) - 1) = 0 := by
        rw [walkSum_disjointCopies, walkSum_directedPathDigraph]
        by_cases hi1 : (i : ℕ) - 1 ≤ 1
        · rw [show (i : ℕ) = 2 by omega, ite_eq_left_iff.mpr (fun h ↦ absurd (le_refl 1) h)]; simp
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi1), mul_zero]
      have hwalk_Γ : ((walkSum (Γ.adjMatrix ℤ) ((i : ℕ) - 1) : ℤ) : ZMod (2 ^ e)) =
          ∑ j : Fin (e - 1), (if (j : ℕ) + 1 < (i : ℕ) then
            ((d j : ℤ) * ((j : ℕ) + 1 - (i : ℕ) : ℤ) : ZMod (2 ^ e)) else 0) := by
        change ((walkSum ((B.sum (Digraph.disjointCopies (Fin m)
          (directedPathDigraph 1))).adjMatrix ℤ) ((i : ℕ) - 1) : ℤ) : ZMod (2 ^ e)) = _
        rw [walkSum_adjMatrix_digraph_sum, hwalk_pad, add_zero,
          blocksDigraph_walkSum e d' ((i : ℕ) - 1) (e - 1)]; push_cast
        rw [← Fin.sum_univ_eq_sum_range (n := e - 1) (fun j ↦ ((d' j : ZMod (2 ^ e)) *
          ((walkSum ((gammaBlock e (j + 1)).adjMatrix ℤ) ((i : ℕ) - 1) : ℤ) : ZMod (2 ^ e))))]
        refine sum_congr rfl fun j _ ↦ ?_; have hj := j.isLt
        rw [hd'_eq j, walkSum_gammaBlock_mod (by omega : 1 ≤ (j : ℕ) + 1)
          (by omega : (i : ℕ) - 1 ≤ e)]
        by_cases hlt : (j : ℕ) + 1 < (i : ℕ)
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]; push_cast
          congr 1; rw [Nat.cast_sub (by omega : 1 ≤ (i : ℕ)), Nat.cast_one]; ring
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt),
            ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : (i : ℕ) - 1 < (j : ℕ) + 1) h),
            mul_zero]
      rw [hsum_single]
      have hmain : (((-1 : ℤ) ^ (i : ℕ) * (2 : ℤ) ^ ((i : ℕ) - 1) *
          walkSum (Γ.adjMatrix ℤ) ((i : ℕ) - 1) : ℤ) : ZMod (2 ^ e)) = t i := by
        push_cast; rw [hwalk_Γ, hd_eq i]
        have hsq : (-1 : ZMod (2 ^ e)) ^ (i : ℕ) * (-1 : ZMod (2 ^ e)) ^ (i : ℕ) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
        have hfac : (-1 : ZMod (2 ^ e)) ^ (i : ℕ) * (2 : ZMod (2 ^ e)) ^ ((i : ℕ) - 1) *
            ((-1 : ZMod (2 ^ e)) ^ (i : ℕ) * q i) =
            (2 : ZMod (2 ^ e)) ^ ((i : ℕ) - 1) * q i := by
          calc (-1 : ZMod (2 ^ e)) ^ (i : ℕ) * (2 : ZMod (2 ^ e)) ^ ((i : ℕ) - 1) *
                ((-1 : ZMod (2 ^ e)) ^ (i : ℕ) * q i)
              = ((-1 : ZMod (2 ^ e)) ^ (i : ℕ) * (-1 : ZMod (2 ^ e)) ^ (i : ℕ)) *
                  ((2 : ZMod (2 ^ e)) ^ ((i : ℕ) - 1) * q i) := by ring
            _ = _ := by rw [hsq, one_mul]
        rw [hfac, show (2 : ZMod (2 ^ e)) ^ ((i : ℕ) - 1) * q i = (c i : ZMod (2 ^ e)) by
          dsimp [q]; rw [← Int.cast_ofNat (R := ZMod (2 ^ e)) 2, ← Int.cast_pow,
            ← Int.cast_mul, ← (hc_dvd i).choose_spec], hc_cast i]
      exact hmain.symm

end Papers.arxiv_2511_08333
