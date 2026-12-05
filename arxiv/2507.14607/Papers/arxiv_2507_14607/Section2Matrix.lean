module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tingzeng Wu, Wenwei Zhang, and Hong-Jian Lai
   (arXiv metadata lists Tingzeng Wu), "Two identities of hook immanantal polynomials of (di)graphs
   and their applications" (arXiv metadata title: "On the edge reconstruction of the second
   immanantal polynomials of undirected graph and digraph"), arXiv:2507.14607v1,
   https://arxiv.org/abs/2507.14607. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.SymmetricGroup.MerrisWatkins
public import Papers.arxiv_2507_14607.Defs

import Mathlib.Algebra.Polynomial.Derivative

/-!
# Matrix Hook Immanant Identities and Euler-ODE Polynomial Reconstruction

This module proves the foundational matrix identities for determinants and hook immanants
under single-entry zeroing, the Merris–Watkins expansion, the derivative formula for hook
immanantal polynomials, and the Euler-type linear differential equation lemmas used to
reconstruct polynomials from their derivatives and linear combinations, using only standard
Lean axioms.

## Main results

- `lemma_2_1`: determinant sum identity over all single-entry zeroings `zeroEntry B i j`.
- `lemma_2_2`: Merris–Watkins recurrence expressing `B.hookImmanant k` via permanents and
  determinants of complementary principal submatrices.
- `lemma_2_3`: hook immanant sum identity over all single-entry zeroings.
- `lemma_2_4_of_subset` and `lemma_2_4`: refined hook immanant sum identities restricted to
  supersets of the support `{(i, j) | B i j ≠ 0}`.
- `deleteRowCol_charmatrix`: commutation of `deleteRowCol` with `Matrix.charmatrix`.
- `lemma_2_5`: derivative formula for `B.hookImmanantPoly k` in terms of single-index deleted
  principal submatrices.
- `coeff_euler_ode`, `eval_zero_of_euler_ode`, `coeff_of_euler_ode_of_gt`, and
  `poly_eq_of_euler_ode_of_gt`: coefficient and uniqueness lemmas for the Euler-type ODE
  `(m - n) • P + X * P' = Q`.
-/

namespace Papers.arxiv_2507_14607

open Polynomial
open scoped Matrix

public section

/-! ### Single-Entry Zeroing Identities for Immanants and Determinants -/

section ZeroEntryIdentities

private theorem prod_zeroEntry_eq_ite {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (B : Matrix ι ι R) (σ : Equiv.Perm ι) (i j : ι) :
    (∏ r : ι, zeroEntry B i j (σ r) r) = if σ j = i then 0 else ∏ r : ι, B (σ r) r := by
  split_ifs with h
  · refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [h, zeroEntry_apply_same]
  · refine Finset.prod_congr rfl fun r _ ↦ ?_
    apply zeroEntry_apply_ne
    by_cases hr : r = j
    · subst hr; exact Or.inl h
    · exact Or.inr hr

private theorem sum_immanant_zeroEntry {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (χ : Equiv.Perm ι → R) (B : Matrix ι ι R) :
    ((Fintype.card ι : R) ^ 2 - (Fintype.card ι : R)) * Matrix.immanant χ B =
      ∑ i : ι, ∑ j : ι, Matrix.immanant χ (zeroEntry B i j) := by
  simp_rw [Matrix.immanant_eq_sum]
  rw [Finset.sum_comm]
  conv_rhs =>
    arg 2
    ext j
    rw [Finset.sum_comm]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hinner :
      (∑ j : ι, ∑ i : ι, ∏ r : ι, zeroEntry B i j (σ r) r) =
        ((Fintype.card ι : R) ^ 2 - (Fintype.card ι : R)) * ∏ r : ι, B (σ r) r := by
    set c : R := ∏ r : ι, B (σ r) r
    have hstep : ∀ j : ι,
        (∑ i : ι, ∏ r : ι, zeroEntry B i j (σ r) r) = ((Fintype.card ι : R) - 1) * c := by
      intro j
      have hrewrite : ∀ i : ι,
          (∏ r : ι, zeroEntry B i j (σ r) r) = c - if i = σ j then c else 0 := by
        intro i
        rw [prod_zeroEntry_eq_ite]
        by_cases hi : i = σ j
        · subst hi; simp [c]
        · have hi' : σ j ≠ i := Ne.symm hi
          simp [hi, hi', c]
      simp_rw [hrewrite]
      simp [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      ring
    simp_rw [hstep, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [show (∑ x : ι, ∑ y : ι, χ σ * ∏ r : ι, zeroEntry B y x (σ r) r) =
      χ σ * ∑ x : ι, ∑ y : ι, ∏ r : ι, zeroEntry B y x (σ r) r by
    simp_rw [Finset.mul_sum]]
  rw [hinner]
  ring

private theorem zeroEntry_reindex {ι κ R : Type*} [DecidableEq ι] [DecidableEq κ] [Zero R]
    (e : ι ≃ κ) (B : Matrix ι ι R) (i j : ι) :
    (zeroEntry B i j).reindex e e = zeroEntry (B.reindex e e) (e i) (e j) := by
  ext s t
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, zeroEntry_apply]
  have hs : e.symm s = i ↔ s = e i := e.symm_apply_eq
  have ht : e.symm t = j ↔ t = e j := e.symm_apply_eq
  simp [hs, ht]

/-- The sum of determinants over all single-entry zeroings of an `n × n` matrix `B` equals
`(n^2 - n) * det B`. -/
theorem lemma_2_1 {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (B : Matrix ι ι R) :
    ((Fintype.card ι : R) ^ 2 - (Fintype.card ι : R)) * B.det =
      ∑ i : ι, ∑ j : ι, (zeroEntry B i j).det := by
  simpa [Matrix.immanant_sign_eq_det] using
    sum_immanant_zeroEntry (fun σ : Equiv.Perm ι ↦ (Equiv.Perm.sign σ : R)) B

/-- Merris–Watkins expansion expressing the `k`-th hook immanant of `B` via permanents and
determinants of complementary principal submatrices of sizes `k - 1` and `n - k + 1`. -/
theorem lemma_2_2 {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card ι) (B : Matrix ι ι R) :
    B.hookImmanant k =
      (∑ s ∈ (Finset.univ : Finset ι).powersetCard (k - 1),
        (principalSubmatrix B s).permanent * (complPrincipalSubmatrix B s).det) -
        B.hookImmanant (k - 1) := by
  have h := Matrix.hookImmanant_add_pred_eq_sum_permanent_mul_det B hk2 hkn
  simp_rw [principalSubmatrix_def, complPrincipalSubmatrix_def]
  exact eq_sub_of_add_eq h

/-- The sum of `k`-th hook immanants over all single-entry zeroings of an `n × n` matrix `B`
equals `(n^2 - n) * B.hookImmanant k`. -/
theorem lemma_2_3 {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (k : ℕ) (B : Matrix ι ι R) :
    ((Fintype.card ι : R) ^ 2 - (Fintype.card ι : R)) * B.hookImmanant k =
      ∑ i : ι, ∑ j : ι, (zeroEntry B i j).hookImmanant k := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let B' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) R := B.reindex e e
  have hfin := sum_immanant_zeroEntry
    (fun σ : Equiv.Perm (Fin (Fintype.card ι)) ↦
      (Nat.Partition.hookChar (Fintype.card ι) k σ : R)) B'
  simp only [Fintype.card_fin, ← Matrix.hookImmanant_fin_eq_immanant_hookChar] at hfin
  rw [← Matrix.hookImmanant_reindex e k B]
  change ((Fintype.card ι : R) ^ 2 - (Fintype.card ι : R)) * B'.hookImmanant k = _
  rw [hfin, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← zeroEntry_reindex e B i j, Matrix.hookImmanant_reindex]

/-- If `S` contains every nonzero entry position of `B`, then summing `k`-th hook immanants of
`zeroEntry B p.1 p.2` over `p ∈ S` yields `(|S| - n) * B.hookImmanant k`. -/
theorem lemma_2_4_of_subset {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (k : ℕ) (B : Matrix ι ι R) (S : Finset (ι × ι))
    (hS : ∀ p : ι × ι, B p.1 p.2 ≠ 0 → p ∈ S) :
    ((S.card : R) - (Fintype.card ι : R)) * B.hookImmanant k =
      ∑ p ∈ S, (zeroEntry B p.1 p.2).hookImmanant k := by
  have h23 := lemma_2_3 k B
  have hprod :
      (∑ i : ι, ∑ j : ι, (zeroEntry B i j).hookImmanant k) =
        ∑ p : ι × ι, (zeroEntry B p.1 p.2).hookImmanant k :=
    (Fintype.sum_prod_type (fun p : ι × ι ↦ (zeroEntry B p.1 p.2).hookImmanant k)).symm
  rw [hprod, ← Finset.sum_add_sum_compl S] at h23
  have hcompl :
      (∑ p ∈ Sᶜ, (zeroEntry B p.1 p.2).hookImmanant k) =
        (Sᶜ.card : R) * B.hookImmanant k := by
    have hterm : ∀ p ∈ Sᶜ, (zeroEntry B p.1 p.2).hookImmanant k = B.hookImmanant k := by
      intro p hp
      have hp' : p ∉ S := Finset.mem_compl.mp hp
      have hzero : B p.1 p.2 = 0 := by
        by_contra hne
        exact hp' (hS p hne)
      rw [zeroEntry_eq_self_of_eq_zero hzero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  rw [hcompl] at h23
  have hcard_nat : S.card + Sᶜ.card = Fintype.card ι * Fintype.card ι := by
    rw [Finset.card_add_card_compl, Fintype.card_prod]
  have hcard : (S.card : R) + (Sᶜ.card : R) = (Fintype.card ι : R) ^ 2 := by
    have hcast : ((S.card + Sᶜ.card : ℕ) : R) = ((Fintype.card ι * Fintype.card ι : ℕ) : R) :=
      congrArg (Nat.cast : ℕ → R) hcard_nat
    push_cast at hcast
    simpa [sq] using hcast
  have hsub :
      ((S.card : R) - (Fintype.card ι : R)) * B.hookImmanant k =
        ((Fintype.card ι : R) ^ 2 - (Fintype.card ι : R)) * B.hookImmanant k -
          (Sᶜ.card : R) * B.hookImmanant k := by
    rw [← hcard]
    ring
  rw [hsub, h23, add_sub_cancel_right]

/-- Summing `k`-th hook immanants of `zeroEntry B p.1 p.2` over the support
`{(i, j) | B i j ≠ 0}` yields `(|support| - n) * B.hookImmanant k`. -/
theorem lemma_2_4 {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [DecidableEq R]
    (k : ℕ) (B : Matrix ι ι R) :
    (((Finset.univ.filter fun p : ι × ι ↦ B p.1 p.2 ≠ 0).card : R) - (Fintype.card ι : R)) *
        B.hookImmanant k =
      ∑ p ∈ Finset.univ.filter fun p : ι × ι ↦ B p.1 p.2 ≠ 0,
        (zeroEntry B p.1 p.2).hookImmanant k := by
  exact lemma_2_4_of_subset k B (Finset.univ.filter fun p : ι × ι ↦ B p.1 p.2 ≠ 0)
    fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩

end ZeroEntryIdentities

/-! ### Derivative Formula for Hook Immanantal Polynomials -/

section DerivativeIdentity

/-- Deleting row `i` and column `i` commutes with forming the characteristic matrix `xI - B`. -/
theorem deleteRowCol_charmatrix {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (B : Matrix ι ι R) (i : ι) :
    deleteRowCol B.charmatrix i = (deleteRowCol B i).charmatrix := by
  ext x y
  simp only [deleteRowCol_apply, Matrix.charmatrix_apply]
  by_cases h : x = y
  · subst h; simp
  · have hval : x.1 ≠ y.1 := fun hv ↦ h (Subtype.ext hv)
    simp [h, hval]

private theorem charmatrix_entry_derivative {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (B : Matrix ι ι R) (a b : ι) :
    (B.charmatrix a b).derivative = if a = b then 1 else 0 := by
  rw [Matrix.charmatrix_apply]
  split_ifs with h
  · simp [h]
  · simp [h]

private theorem derivative_finset_prod {ι R : Type*} [DecidableEq ι] [CommSemiring R]
    (s : Finset ι) (f : ι → R[X]) :
    (∏ j ∈ s, f j).derivative = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * (f i).derivative := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, mul_comm (f a).derivative, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert (by simp [ha]), mul_assoc]

private def fixPermEquiv {m : ℕ} (i : Fin (m + 1)) (e : Fin m ≃ {x : Fin (m + 1) // x ≠ i}) :
    Equiv.Perm (Fin m) ≃ {σ : Equiv.Perm (Fin (m + 1)) // σ i = i} where
  toFun τ :=
    ⟨{ toFun := fun x ↦ if hx : x = i then i else (e (τ (e.symm ⟨x, hx⟩))).1
       invFun := fun x ↦ if hx : x = i then i else (e (τ.symm (e.symm ⟨x, hx⟩))).1
       left_inv := fun x ↦ by
         by_cases hx : x = i
         · simp [hx]
         · have hne : (e (τ (e.symm ⟨x, hx⟩))).1 ≠ i := (e (τ (e.symm ⟨x, hx⟩))).2
           simp [hx, hne]
       right_inv := fun x ↦ by
         by_cases hx : x = i
         · simp [hx]
         · have hne : (e (τ.symm (e.symm ⟨x, hx⟩))).1 ≠ i := (e (τ.symm (e.symm ⟨x, hx⟩))).2
           simp [hx, hne] },
     by simp⟩
  invFun σ :=
    e.trans
      ⟨fun x ↦ ⟨σ.1 x.1, fun h ↦ x.2 (σ.1.injective (h.trans σ.2.symm))⟩,
       fun x ↦ ⟨σ.1.symm x.1, fun h ↦ x.2 (by
         simpa [h, σ.2] using (σ.1.apply_symm_apply x.1).symm)⟩,
       fun x ↦ Subtype.ext (σ.1.symm_apply_apply x.1),
       fun x ↦ Subtype.ext (σ.1.apply_symm_apply x.1)⟩ |>.trans e.symm
  left_inv τ := by
    ext j
    have hne : (e j).1 ≠ i := (e j).2
    simp [hne]
  right_inv σ := by
    apply Subtype.ext
    ext x
    by_cases hx : x = i
    · subst hx; simp [σ.2]
    · simp [hx]

private theorem fixPermEquiv_apply_of_eq {m : ℕ} (i : Fin (m + 1))
    (e : Fin m ≃ {x : Fin (m + 1) // x ≠ i}) (τ : Equiv.Perm (Fin m)) :
    (fixPermEquiv i e τ).1 i = i :=
  (fixPermEquiv i e τ).2

private theorem fixPermEquiv_apply_e {m : ℕ} (i : Fin (m + 1))
    (e : Fin m ≃ {x : Fin (m + 1) // x ≠ i}) (τ : Equiv.Perm (Fin m)) (j : Fin m) :
    (fixPermEquiv i e τ).1 (e j).1 = (e (τ j)).1 := by
  have hne : (e j).1 ≠ i := (e j).2
  change (if hx : (e j).1 = i then i else (e (τ (e.symm ⟨(e j).1, hx⟩))).1) = (e (τ j)).1
  simp [hne]

private theorem hookImmanantPoly_derivative_fin {n : ℕ} {R : Type*} [CommRing R]
    {k : ℕ} (hk1 : 1 ≤ k) (B : Matrix (Fin n) (Fin n) R) :
    (B.hookImmanantPoly k).derivative =
      ∑ i : Fin n,
        ((deleteRowCol B i).hookImmanantPoly k + (deleteRowCol B i).hookImmanantPoly (k - 1)) := by
  cases n with
  | zero =>
    have hk0 : k ≠ 0 := by omega
    rw [Matrix.hookImmanantPoly_isEmpty]
    simp [hk0]
  | succ m =>
    rw [Matrix.hookImmanantPoly_def, Matrix.hookImmanant_fin_eq_sum_hookChar]
    rw [map_sum]
    have hterm_deriv : ∀ σ : Equiv.Perm (Fin (m + 1)),
        (((Nat.Partition.hookChar (m + 1) k σ : R[X]) *
            ∏ j : Fin (m + 1), B.charmatrix (σ j) j)).derivative =
          ∑ i : Fin (m + 1),
            if σ i = i then
              (Nat.Partition.hookChar (m + 1) k σ : R[X]) *
                ∏ j ∈ Finset.univ.erase i, B.charmatrix (σ j) j
            else 0 := by
      intro σ
      rw [show (Nat.Partition.hookChar (m + 1) k σ : R[X]) =
          Polynomial.C (Nat.Partition.hookChar (m + 1) k σ : R) by simp]
      rw [Polynomial.derivative_C_mul, derivative_finset_prod, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [charmatrix_entry_derivative]
      split_ifs with hσi
      · simp
      · simp
    simp_rw [hterm_deriv]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let ef : Fin m ≃ {x : Fin (m + 1) // x ≠ i} := (finSuccAboveOrderIso i).toEquiv
    let Bi : Matrix (Fin m) (Fin m) R := (deleteRowCol B i).reindex ef.symm ef.symm
    have hBi_k : (deleteRowCol B i).hookImmanantPoly k = Bi.hookImmanantPoly k :=
      (Matrix.hookImmanantPoly_reindex ef.symm k (deleteRowCol B i)).symm
    have hBi_km1 : (deleteRowCol B i).hookImmanantPoly (k - 1) = Bi.hookImmanantPoly (k - 1) :=
      (Matrix.hookImmanantPoly_reindex ef.symm (k - 1) (deleteRowCol B i)).symm
    rw [hBi_k, hBi_km1, Matrix.hookImmanantPoly_def, Matrix.hookImmanantPoly_def,
      Matrix.hookImmanant_fin_eq_sum_hookChar, Matrix.hookImmanant_fin_eq_sum_hookChar,
      ← Finset.sum_add_distrib]
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun τ _ ↦ (fixPermEquiv i ef τ).1) ?_ ?_ ?_ ?_
    · intro τ _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (fixPermEquiv i ef τ).2⟩
    · intro τ₁ _ τ₂ _ h
      exact (fixPermEquiv i ef).injective (Subtype.ext h)
    · intro σ hσ
      have hfix : σ i = i := (Finset.mem_filter.mp hσ).2
      refine ⟨(fixPermEquiv i ef).symm ⟨σ, hfix⟩, Finset.mem_univ _, ?_⟩
      exact congrArg Subtype.val ((fixPermEquiv i ef).apply_symm_apply ⟨σ, hfix⟩)
    · intro τ _
      rw [← add_mul]
      have hstep : ∀ j : Fin m,
          (ef (τ j) : Fin (m + 1)) = (fixPermEquiv i ef τ).1 (ef j) :=
        fun j ↦ (fixPermEquiv_apply_e i ef τ j).symm
      have hchar := Nat.Partition.hookChar_one_rimHook hk1
        (fixPermEquiv_apply_of_eq i ef τ) ef hstep
      have hchar_cast :
          (Nat.Partition.hookChar m k τ : R[X]) +
              (Nat.Partition.hookChar m (k - 1) τ : R[X]) =
            (Nat.Partition.hookChar (m + 1) k (fixPermEquiv i ef τ).1 : R[X]) := by
        rw [← Int.cast_add, ← hchar]
      rw [hchar_cast]
      congr 1
      refine Finset.prod_bij (fun j _ ↦ (ef j).1) ?_ ?_ ?_ ?_
      · intro j _
        exact Finset.mem_erase.mpr ⟨(ef j).2, Finset.mem_univ _⟩
      · intro j₁ _ j₂ _ h
        exact ef.injective (Subtype.ext h)
      · intro x hx
        have hxi : x ≠ i := (Finset.mem_erase.mp hx).1
        refine ⟨ef.symm ⟨x, hxi⟩, Finset.mem_univ _, ?_⟩
        simp
      · intro j _
        rw [fixPermEquiv_apply_e]
        simp only [Matrix.charmatrix_apply]
        by_cases hj : τ j = j
        · simp [hj, Bi, deleteRowCol_apply]
        · have hj' : (ef (τ j)).1 ≠ (ef j).1 := fun h ↦ hj (ef.injective (Subtype.ext h))
          simp [hj, hj', Bi, deleteRowCol_apply]

/-- The derivative of the `k`-th hook immanantal polynomial of `B` equals the sum over all
indices `i` of the `k`-th and `(k - 1)`-th hook immanantal polynomials of `deleteRowCol B i`. -/
theorem lemma_2_5 {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {k : ℕ} (hk1 : 1 ≤ k) (B : Matrix ι ι R) :
    (B.hookImmanantPoly k).derivative =
      ∑ i : ι,
        ((deleteRowCol B i).hookImmanantPoly k + (deleteRowCol B i).hookImmanantPoly (k - 1)) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  rw [← Matrix.hookImmanantPoly_reindex e k B, hookImmanantPoly_derivative_fin hk1,
    ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let ei : {x : ι // x ≠ i} ≃ {y : Fin (Fintype.card ι) // y ≠ e i} :=
    Equiv.subtypeEquiv e fun x ↦ by simp
  have hsub : (deleteRowCol B i).reindex ei ei = deleteRowCol (B.reindex e e) (e i) := by
    ext x y
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, deleteRowCol_apply, ei]
  rw [← hsub, Matrix.hookImmanantPoly_reindex, Matrix.hookImmanantPoly_reindex]

end DerivativeIdentity

/-! ### Euler-Type ODE Polynomial Reconstruction Lemmas -/

section EulerODE

/-- Coefficient formula for the Euler-type differential operator
`P ↦ (m - n) • P + X * P'`. -/
theorem coeff_euler_ode {R : Type*} [CommRing R] (m n : ℕ) (P : Polynomial R) (j : ℕ) :
    (((m : R) - (n : R)) • P + Polynomial.X * P.derivative).coeff j =
      ((m : R) - (n : R) + (j : R)) * P.coeff j := by
  rw [Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  cases j with
  | zero =>
    simp
  | succ j' =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    push_cast
    ring

/-- The constant term of a polynomial `P` over a field `K` is uniquely determined by
`(m - n) • P + X * P' = Q` whenever `(m : K) ≠ (n : K)`. -/
theorem eval_zero_of_euler_ode {K : Type*} [Field K] {m n : ℕ} {P Q : Polynomial K}
    (hmn : (m : K) ≠ (n : K))
    (h : ((m : K) - (n : K)) • P + Polynomial.X * P.derivative = Q) :
    P.eval 0 = Q.eval 0 / ((m : K) - (n : K)) := by
  have h0 := congrArg (Polynomial.eval 0) h
  simp only [Polynomial.eval_add, Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_mul,
    Polynomial.eval_X, zero_mul, add_zero] at h0
  have hne : (m : K) - (n : K) ≠ 0 := sub_ne_zero.mpr hmn
  rw [eq_div_iff hne, mul_comm]
  exact h0

/-- Every coefficient of a polynomial `P` over a characteristic-zero field `K` is uniquely
determined by `(m - n) • P + X * P' = Q` whenever `n < m`. -/
theorem coeff_of_euler_ode_of_gt {K : Type*} [Field K] [CharZero K] {m n : ℕ} (hgt : n < m)
    {P Q : Polynomial K}
    (h : ((m : K) - (n : K)) • P + Polynomial.X * P.derivative = Q) (j : ℕ) :
    P.coeff j = Q.coeff j / ((m : K) - (n : K) + (j : K)) := by
  have hj := congrArg (fun p : Polynomial K ↦ p.coeff j) h
  rw [coeff_euler_ode] at hj
  have hne : (m : K) - (n : K) + (j : K) ≠ 0 := by
    have hnat : ((m + j : ℕ) : K) ≠ (n : K) := Nat.cast_injective.ne (by omega)
    have heq : (m : K) - (n : K) + (j : K) = ((m + j : ℕ) : K) - (n : K) := by
      push_cast; ring
    rw [heq]
    exact sub_ne_zero.mpr hnat
  rw [eq_div_iff hne, mul_comm]
  exact hj

/-- Two polynomials over a characteristic-zero integral domain `R` with equal Euler-type
operator images `(m - n) • P + X * P'` are equal whenever `n < m`. -/
theorem poly_eq_of_euler_ode_of_gt {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {m n : ℕ} (hgt : n < m) {P₁ P₂ : Polynomial R}
    (h : ((m : R) - (n : R)) • P₁ + Polynomial.X * P₁.derivative =
      ((m : R) - (n : R)) • P₂ + Polynomial.X * P₂.derivative) :
    P₁ = P₂ := by
  ext j
  have hj := congrArg (fun p : Polynomial R ↦ p.coeff j) h
  rw [coeff_euler_ode, coeff_euler_ode] at hj
  have hne : (m : R) - (n : R) + (j : R) ≠ 0 := by
    have hnat : ((m + j : ℕ) : R) ≠ (n : R) := Nat.cast_injective.ne (by omega)
    have heq : (m : R) - (n : R) + (j : R) = ((m + j : ℕ) : R) - (n : R) := by
      push_cast; ring
    rw [heq]
    exact sub_ne_zero.mpr hnat
  exact mul_left_cancel₀ hne hj

end EulerODE

end

end Papers.arxiv_2507_14607
