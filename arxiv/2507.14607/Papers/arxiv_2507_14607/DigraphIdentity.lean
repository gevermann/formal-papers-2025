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

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2507_14607.Section2Matrix

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Digraph Hook Immanantal Polynomial Identities and Arc Reconstruction

This module proves the Euler-type differential identity relating the `k`-th hook immanantal
polynomial of a finite loopless digraph to the sum of the `k`-th hook immanantal polynomials of
its single-arc-deleted subdigraphs for general linear combinations `β • D_in + γ • A` and in
particular for the adjacency, Laplacian, and signless Laplacian matrices, inside
`namespace Papers.arxiv_2507_14607`, using only standard Lean axioms.

From this identity we deduce the constant-term and coefficient reconstruction formulas, the sharp
arc-reconstruction theorems (valid when `n < m` or `m = 0`), a non-vacuity witness, and concrete
complex counterexamples on 4 vertices with 2 arcs refuting the literal `m ≠ n` claim across all
three combinatorial matrices and all hook indices `1 ≤ k ≤ 4`.

## Main results

- **Digraph identities**: `theorem_1_general`, `theorem_1`, `theorem_1_deck`.
- **Reconstruction formulas and sharp reconstruction**: `theorem_3_eval_zero`, `theorem_3_coeff`,
  `theorem_3`, `corollary_2_1`, `corollary_2_1_permanent`, `corollary_2_2`,
  `corollary_2_2_charpoly`.
- **Non-vacuity and counterexamples**: `theorem_3_nonvacuous`, `theorem_3_counterexample`,
  `corollary_2_1_counterexample`, `corollary_2_2_counterexample`.
-/

namespace Papers.arxiv_2507_14607

open Polynomial
open scoped Matrix

public section

/-! ### Digraph Hook Immanantal Polynomial Identities -/

section DigraphIdentities

private theorem zeroEntry_charmatrix_comb_eq_deleteArc {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] {D : Digraph V} (hD : D.IsLoopless) (β γ : R) {u v : V} (huv : D.Adj u v) :
    let M : Matrix V V R := β • D.inDegMatrix R + γ • D.adjMatrix R
    let Me : Matrix V V R :=
      β • (D.deleteArc u v).inDegMatrix R + γ • (D.deleteArc u v).adjMatrix R
    zeroEntry M.charmatrix u v = Me.charmatrix + Matrix.single v v (C (-β)) := by
  intro M Me
  have hne : u ≠ v := hD.ne_of_adj huv
  have hM_eq : M = Me + Matrix.single v v β + Matrix.single u v γ := by
    have hin := Digraph.inDegMatrix_deleteArc (D := D) R huv
    have hadj := Digraph.adjMatrix_deleteArc (D := D) R huv
    ext s t
    have hin_st := congr_fun (congr_fun hin s) t
    have hadj_st := congr_fun (congr_fun hadj s) t
    simp only [M, Me, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply] at *
    rw [hin_st, hadj_st]
    split_ifs <;> ring
  ext s t
  rw [zeroEntry_apply, Matrix.add_apply]
  by_cases hst_uv : s = u ∧ t = v
  · rcases hst_uv with ⟨hs, ht⟩
    subst hs; subst ht
    have hMe_uv : Me s t = 0 := by
      have hin0 : (D.deleteArc s t).inDegMatrix R s t = 0 :=
        Digraph.inDegMatrix_apply_ne _ R hne
      have hadj0 : (D.deleteArc s t).adjMatrix R s t = 0 :=
        Digraph.adjMatrix_apply_of_not_adj (by simp [Digraph.deleteArc_adj])
      simp [Me, hin0, hadj0]
    simp [hne, hMe_uv, Ne.symm hne]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hst_uv h).elim]
    have hM_st := congr_fun (congr_fun hM_eq s) t
    have hsingle_uv : Matrix.single u v γ s t = 0 := by
      rw [Matrix.single_apply]
      exact ite_eq_right_iff.mpr fun h ↦ (hst_uv ⟨h.1.symm, h.2.symm⟩).elim
    simp only [Matrix.add_apply, hsingle_uv, add_zero] at hM_st
    by_cases hst_vv : s = v ∧ t = v
    · rcases hst_vv with ⟨hs, ht⟩
      subst hs; subst ht
      simp only [Matrix.single_apply, and_self, ↓reduceIte] at hM_st ⊢
      simp [hM_st]
      ring
    · have hsingle_vv : Matrix.single v v β s t = 0 := by
        rw [Matrix.single_apply]
        exact ite_eq_right_iff.mpr fun h ↦ (hst_vv ⟨h.1.symm, h.2.symm⟩).elim
      have hsingle_vvC : Matrix.single v v (C (-β)) s t = 0 := by
        rw [Matrix.single_apply]
        exact ite_eq_right_iff.mpr fun h ↦ (hst_vv ⟨h.1.symm, h.2.symm⟩).elim
      rw [hsingle_vv, add_zero] at hM_st
      rw [hsingle_vvC, add_zero, Matrix.charmatrix_apply, Matrix.charmatrix_apply, hM_st]

private theorem deleteRowCol_comb_deleteArc {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (D : Digraph V) (β γ : R) (u v : V) :
    deleteRowCol (β • (D.deleteArc u v).inDegMatrix R + γ • (D.deleteArc u v).adjMatrix R) v =
      deleteRowCol (β • D.inDegMatrix R + γ • D.adjMatrix R) v := by
  ext x y
  have hin := congr_fun
    (congr_fun (Digraph.inDegMatrix_deleteArc_submatrix_same D R u v) x) y
  have hadj := congr_fun
    (congr_fun (Digraph.adjMatrix_deleteArc_submatrix_same D R u v) x) y
  simp only [deleteRowCol_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.submatrix_apply] at hin hadj ⊢
  rw [hin, hadj]

private theorem sum_arcs_inDegree_mul {V R : Type*} [Fintype V] [CommRing R]
    (D : Digraph V) (β : R) (P : V → R[X]) :
    (∑ e ∈ D.interedges Finset.univ Finset.univ, C β * P e.2) =
      ∑ v : V, C (β * (D.inDegree v : R)) * P v := by
  classical
  have hfilter : D.interedges Finset.univ Finset.univ =
      Finset.univ.filter fun e : V × V ↦ D.Adj e.1 e.2 := by
    ext ⟨u, v⟩
    simp [Digraph.mem_interedges_iff]
  rw [hfilter, Finset.sum_filter, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  dsimp only
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hdeg : (Finset.univ.filter fun a : V ↦ D.Adj a v).card = D.inDegree v :=
    (Digraph.inDegree_eq_card_filter D v).symm
  rw [hdeg, map_mul, map_natCast]
  ring

/-- General Euler-type hook immanantal polynomial identity for any linear combination
`β • D_in + γ • A` of the in-degree and adjacency matrices of a finite loopless digraph. -/
theorem theorem_1_general {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    {D : Digraph V} (hD : D.IsLoopless) (β γ : R) {k : ℕ} (hk1 : 1 ≤ k) :
    ((D.arcCount : R) - (Fintype.card V : R)) •
          (β • D.inDegMatrix R + γ • D.adjMatrix R).hookImmanantPoly k +
        Polynomial.X *
          ((β • D.inDegMatrix R + γ • D.adjMatrix R).hookImmanantPoly k).derivative =
      ∑ e ∈ D.interedges Finset.univ Finset.univ,
        (β • (D.deleteArc e.1 e.2).inDegMatrix R +
          γ • (D.deleteArc e.1 e.2).adjMatrix R).hookImmanantPoly k := by
  by_cases hkn : k ≤ Fintype.card V
  · set M : Matrix V V R := β • D.inDegMatrix R + γ • D.adjMatrix R
    set B : Matrix V V R[X] := M.charmatrix
    set diag : Finset (V × V) := Finset.univ.image fun v : V ↦ (v, v)
    set arcs : Finset (V × V) := D.interedges Finset.univ Finset.univ
    set S : Finset (V × V) := diag ∪ arcs
    have hdisj : Disjoint diag arcs := by
      rw [Finset.disjoint_left]
      intro p hp_diag hp_arcs
      rcases Finset.mem_image.mp hp_diag with ⟨v, _, rfl⟩
      have hvv : D.Adj v v := (Digraph.mem_interedges_iff.mp hp_arcs).2.2
      exact hD.not_adj_self v hvv
    have hdiag_card : diag.card = Fintype.card V := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_univ]
    have harcs_card : arcs.card = D.arcCount := D.card_interedges_univ
    have hS_card : S.card = Fintype.card V + D.arcCount := by
      rw [Finset.card_union_of_disjoint hdisj, hdiag_card, harcs_card]
    have hS_sub : ∀ p : V × V, B p.1 p.2 ≠ 0 → p ∈ S := by
      intro p hp_ne
      by_contra hp_not
      have hp_not_diag : p ∉ diag := fun h ↦ hp_not (Finset.mem_union_left arcs h)
      have hp_not_arcs : p ∉ arcs := fun h ↦ hp_not (Finset.mem_union_right diag h)
      have hne : p.1 ≠ p.2 := by
        intro heq
        apply hp_not_diag
        refine Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _, ?_⟩
        exact Prod.ext rfl heq
      have hnadj : ¬ D.Adj p.1 p.2 := by
        intro hadj
        exact hp_not_arcs (Digraph.mem_interedges_iff.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
          hadj⟩)
      have hM0 : M p.1 p.2 = 0 := by
        simp [M, Digraph.inDegMatrix_apply_ne D R hne, Digraph.adjMatrix_apply_of_not_adj hnadj]
      apply hp_ne
      simp [B, hne, hM0]
    have h24 := lemma_2_4_of_subset k B S hS_sub
    have hcard_cast :
        (S.card : R[X]) - (Fintype.card V : R[X]) = (D.arcCount : R[X]) := by
      rw [hS_card, Nat.cast_add, add_sub_cancel_left]
    rw [hcard_cast, ← Matrix.hookImmanantPoly_def, Finset.sum_union hdisj] at h24
    set P : V → R[X] := fun i ↦
      (deleteRowCol M i).hookImmanantPoly k + (deleteRowCol M i).hookImmanantPoly (k - 1)
    have hdiag_sum :
        (∑ p ∈ diag, (zeroEntry B p.1 p.2).hookImmanant k) =
          (Fintype.card V : R[X]) * M.hookImmanantPoly k -
            Polynomial.X * (M.hookImmanantPoly k).derivative +
            ∑ i : V, C (β * (D.inDegree i : R)) * P i := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)]
      have hterm : ∀ i : V,
          (zeroEntry B i i).hookImmanant k =
            M.hookImmanantPoly k - Polynomial.X * P i + C (β * (D.inDegree i : R)) * P i := by
        intro i
        rw [zeroEntry_eq_add_single_neg, Matrix.hookImmanant_add_single_diag B i (-B i i) hk1 hkn]
        have hBii : B i i = Polynomial.X - C (β * (D.inDegree i : R)) := by
          have hMii : M i i = β * (D.inDegree i : R) := by
            simp [M, Digraph.inDegMatrix_apply_eq,
              Digraph.adjMatrix_apply_of_not_adj (hD.not_adj_self i)]
          simp [B, hMii]
        have hsub : ∀ m : ℕ,
            (B.submatrix (Subtype.val : {x : V // x ≠ i} → V) Subtype.val).hookImmanant m =
              (deleteRowCol M i).hookImmanantPoly m := fun m ↦ by
          rw [← deleteRowCol_def, deleteRowCol_charmatrix, Matrix.hookImmanantPoly_def]
        rw [← Matrix.hookImmanantPoly_def, hsub k, hsub (k - 1), hBii]
        change M.hookImmanantPoly k + (-(Polynomial.X - C (β * (D.inDegree i : R)))) * P i = _
        ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, lemma_2_5 hk1 M]
      rfl
    have harcs_sum :
        (∑ e ∈ arcs, (zeroEntry B e.1 e.2).hookImmanant k) =
          (∑ e ∈ arcs,
            (β • (D.deleteArc e.1 e.2).inDegMatrix R +
              γ • (D.deleteArc e.1 e.2).adjMatrix R).hookImmanantPoly k) -
            ∑ v : V, C (β * (D.inDegree v : R)) * P v := by
      have hterm : ∀ e ∈ arcs,
          (zeroEntry B e.1 e.2).hookImmanant k =
            (β • (D.deleteArc e.1 e.2).inDegMatrix R +
              γ • (D.deleteArc e.1 e.2).adjMatrix R).hookImmanantPoly k -
              C β * P e.2 := by
        intro e he
        have huv : D.Adj e.1 e.2 := (Digraph.mem_interedges_iff.mp he).2.2
        set Me : Matrix V V R :=
          β • (D.deleteArc e.1 e.2).inDegMatrix R + γ • (D.deleteArc e.1 e.2).adjMatrix R
        have hze := zeroEntry_charmatrix_comb_eq_deleteArc hD β γ huv
        rw [hze, Matrix.hookImmanant_add_single_diag Me.charmatrix e.2 (C (-β)) hk1 hkn]
        have hsub : ∀ m : ℕ,
            (Me.charmatrix.submatrix (Subtype.val : {x : V // x ≠ e.2} → V)
                Subtype.val).hookImmanant m =
              (deleteRowCol M e.2).hookImmanantPoly m := fun m ↦ by
          rw [← deleteRowCol_def, deleteRowCol_charmatrix, deleteRowCol_comb_deleteArc,
            Matrix.hookImmanantPoly_def]
        rw [← Matrix.hookImmanantPoly_def, hsub k, hsub (k - 1), map_neg]
        change Me.hookImmanantPoly k + (-C β) * P e.2 = Me.hookImmanantPoly k - C β * P e.2
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, sum_arcs_inDegree_mul]
    rw [hdiag_sum, harcs_sum] at h24
    have hsmul :
        ((D.arcCount : R) - (Fintype.card V : R)) • M.hookImmanantPoly k =
          ((D.arcCount : R[X]) - (Fintype.card V : R[X])) * M.hookImmanantPoly k := by
      rw [Polynomial.smul_eq_C_mul, map_sub, map_natCast, map_natCast]
    rw [hsmul]
    linear_combination h24
  · have hklt : Fintype.card V < k := by omega
    rw [Matrix.hookImmanantPoly_of_card_lt hklt]
    have hrhs :
        (∑ e ∈ D.interedges Finset.univ Finset.univ,
          (β • (D.deleteArc e.1 e.2).inDegMatrix R +
            γ • (D.deleteArc e.1 e.2).adjMatrix R).hookImmanantPoly k) = 0 := by
      refine Finset.sum_eq_zero fun e _ ↦ Matrix.hookImmanantPoly_of_card_lt hklt _
    rw [hrhs]
    simp

/-- Euler-type hook immanantal polynomial identity for the adjacency, Laplacian, and signless
Laplacian matrices of a finite loopless digraph. -/
theorem theorem_1 {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    {D : Digraph V} (hD : D.IsLoopless) (kind : CombMatrixKind) {k : ℕ} (hk1 : 1 ≤ k) :
    ((D.arcCount : R) - (Fintype.card V : R)) • digraphHookPoly kind k D R +
        Polynomial.X * (digraphHookPoly kind k D R).derivative =
      ∑ e ∈ D.interedges Finset.univ Finset.univ,
        digraphHookPoly kind k (D.deleteArc e.1 e.2) R := by
  cases kind with
  | adj =>
    have h := theorem_1_general (R := R) hD 0 1 hk1
    simpa [digraphHookPoly_adj] using h
  | lap =>
    have h := theorem_1_general (R := R) hD 1 (-1) hk1
    have hrew : ∀ E : Digraph V,
        (1 : R) • E.inDegMatrix R + (-1 : R) • E.adjMatrix R = E.lapMatrix R := fun E ↦ by
      rw [one_smul, neg_one_smul, ← sub_eq_add_neg, Digraph.lapMatrix_def]
    simp_rw [hrew] at h
    simpa [digraphHookPoly_lap] using h
  | signlessLap =>
    have h := theorem_1_general (R := R) hD 1 1 hk1
    have hrew : ∀ E : Digraph V,
        (1 : R) • E.inDegMatrix R + (1 : R) • E.adjMatrix R = E.signlessLapMatrix R := fun E ↦ by
      rw [one_smul, one_smul, Digraph.signlessLapMatrix_def]
    simp_rw [hrew] at h
    simpa [digraphHookPoly_signlessLap] using h

/-- Deck-sum formulation of the digraph hook immanantal polynomial identity. -/
theorem theorem_1_deck {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    {D : Digraph V} (hD : D.IsLoopless) (kind : CombMatrixKind) {k : ℕ} (hk1 : 1 ≤ k) :
    ((D.arcCount : R) - (Fintype.card V : R)) • digraphHookPoly kind k D R +
        Polynomial.X * (digraphHookPoly kind k D R).derivative =
      (digraphPolyDeck kind k D R).sum := by
  rw [digraphPolyDeck_sum]
  exact theorem_1 hD kind hk1

end DigraphIdentities

/-! ### Constant-Term Formula and Sharp Arc-Reconstruction Theorems -/

section Reconstruction

/-- Explicit constant-term reconstruction formula for the `k`-th hook immanantal polynomial of a
finite loopless digraph over a field `K` whenever `(m : K) ≠ (n : K)`. -/
theorem theorem_3_eval_zero {V K : Type*} [Fintype V] [DecidableEq V] [Field K]
    {D : Digraph V} (hD : D.IsLoopless) (kind : CombMatrixKind) {k : ℕ} (hk1 : 1 ≤ k)
    (hmn : (D.arcCount : K) ≠ (Fintype.card V : K)) :
    (digraphHookPoly kind k D K).eval 0 =
      (digraphPolyDeck kind k D K).sum.eval 0 / ((D.arcCount : K) - (Fintype.card V : K)) :=
  eval_zero_of_euler_ode hmn (theorem_1_deck hD kind hk1)

/-- Explicit coefficient-by-coefficient reconstruction formula for the `k`-th hook immanantal
polynomial of a finite loopless digraph over a characteristic-zero field `K` when `n < m`. -/
theorem theorem_3_coeff {V K : Type*} [Fintype V] [DecidableEq V] [Field K] [CharZero K]
    {D : Digraph V} (hD : D.IsLoopless) (kind : CombMatrixKind) {k : ℕ} (hk1 : 1 ≤ k)
    (hgt : Fintype.card V < D.arcCount) (j : ℕ) :
    (digraphHookPoly kind k D K).coeff j =
      (digraphPolyDeck kind k D K).sum.coeff j /
        ((D.arcCount : K) - (Fintype.card V : K) + (j : K)) :=
  coeff_of_euler_ode_of_gt hgt (theorem_1_deck hD kind hk1) j

/-- Sharp arc-reconstruction of the `k`-th hook immanantal polynomial over a characteristic-zero
integral domain for loopless digraphs satisfying `n < m` or `m = 0`. -/
theorem theorem_3 {V W R : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [CommRing R] [IsDomain R] [CharZero R]
    {D₁ : Digraph V} {D₂ : Digraph W}
    (hcard : Fintype.card V = Fintype.card W)
    (hD₁ : D₁.IsLoopless) (hD₂ : D₂.IsLoopless)
    (kind : CombMatrixKind) {k : ℕ} (hk1 : 1 ≤ k)
    (hdeck : digraphPolyDeck kind k D₁ R = digraphPolyDeck kind k D₂ R)
    (hm : Fintype.card V < D₁.arcCount ∨ D₁.arcCount = 0) :
    digraphHookPoly kind k D₁ R = digraphHookPoly kind k D₂ R := by
  have harc : D₁.arcCount = D₂.arcCount := by
    have h := congrArg Multiset.card hdeck
    simpa [digraphPolyDeck_card] using h
  rcases hm with hgt | hzero
  · have h1 := theorem_1_deck (R := R) hD₁ kind hk1
    have h2 := theorem_1_deck (R := R) hD₂ kind hk1
    rw [← harc, ← hcard] at h2
    exact poly_eq_of_euler_ode_of_gt hgt (h1.trans ((congrArg Multiset.sum hdeck).trans h2.symm))
  · have h1_bot : D₁ = ⊥ := Digraph.arcCount_eq_zero_iff.mp hzero
    have h2_bot : D₂ = ⊥ := Digraph.arcCount_eq_zero_iff.mp (harc.symm.trans hzero)
    let φ : D₁.Iso D₂ :=
      { toEquiv := Fintype.equivOfCardEq hcard
        map_rel_iff' := by
          intro a b
          simp [h1_bot, h2_bot] }
    exact digraphHookPoly_iso φ kind k

/-- Sharp arc-reconstruction of the `n`-th hook immanantal (permanental) polynomial for loopless
digraphs with `1 ≤ n` and either `n < m` or `m = 0`. -/
theorem corollary_2_1 {V W R : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [CommRing R] [IsDomain R] [CharZero R]
    {D₁ : Digraph V} {D₂ : Digraph W}
    (hcard : Fintype.card V = Fintype.card W) (hV : 1 ≤ Fintype.card V)
    (hD₁ : D₁.IsLoopless) (hD₂ : D₂.IsLoopless) (kind : CombMatrixKind)
    (hdeck : digraphPolyDeck kind (Fintype.card V) D₁ R =
      digraphPolyDeck kind (Fintype.card W) D₂ R)
    (hm : Fintype.card V < D₁.arcCount ∨ D₁.arcCount = 0) :
    digraphHookPoly kind (Fintype.card V) D₁ R =
      digraphHookPoly kind (Fintype.card W) D₂ R := by
  rw [← hcard] at hdeck ⊢
  exact theorem_3 hcard hD₁ hD₂ kind hV hdeck hm

/-- Permanental-polynomial restatement of sharp `n`-th hook immanantal arc reconstruction. -/
theorem corollary_2_1_permanent {V W R : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] [CommRing R] [IsDomain R] [CharZero R]
    {D₁ : Digraph V} {D₂ : Digraph W}
    (hcard : Fintype.card V = Fintype.card W) (hV : 1 ≤ Fintype.card V)
    (hD₁ : D₁.IsLoopless) (hD₂ : D₂.IsLoopless) (kind : CombMatrixKind)
    (hdeck : digraphPolyDeck kind (Fintype.card V) D₁ R =
      digraphPolyDeck kind (Fintype.card W) D₂ R)
    (hm : Fintype.card V < D₁.arcCount ∨ D₁.arcCount = 0) :
    (digraphCombMatrix kind D₁ R).charmatrix.permanent =
      (digraphCombMatrix kind D₂ R).charmatrix.permanent := by
  rw [← Matrix.hookImmanantPoly_card_eq_permanent, ← Matrix.hookImmanantPoly_card_eq_permanent,
    ← digraphHookPoly_def, ← digraphHookPoly_def]
  exact corollary_2_1 hcard hV hD₁ hD₂ kind hdeck hm

/-- Sharp arc-reconstruction of the `1`-st hook immanantal (characteristic) polynomial for
loopless digraphs satisfying `n < m` or `m = 0`. -/
theorem corollary_2_2 {V W R : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [CommRing R] [IsDomain R] [CharZero R]
    {D₁ : Digraph V} {D₂ : Digraph W}
    (hcard : Fintype.card V = Fintype.card W)
    (hD₁ : D₁.IsLoopless) (hD₂ : D₂.IsLoopless) (kind : CombMatrixKind)
    (hdeck : digraphPolyDeck kind 1 D₁ R = digraphPolyDeck kind 1 D₂ R)
    (hm : Fintype.card V < D₁.arcCount ∨ D₁.arcCount = 0) :
    digraphHookPoly kind 1 D₁ R = digraphHookPoly kind 1 D₂ R :=
  theorem_3 hcard hD₁ hD₂ kind le_rfl hdeck hm

/-- Characteristic-polynomial restatement of sharp `1`-st hook immanantal arc reconstruction. -/
theorem corollary_2_2_charpoly {V W R : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] [CommRing R] [IsDomain R] [CharZero R]
    {D₁ : Digraph V} {D₂ : Digraph W}
    (hcard : Fintype.card V = Fintype.card W) (hV : 1 ≤ Fintype.card V)
    (hD₁ : D₁.IsLoopless) (hD₂ : D₂.IsLoopless) (kind : CombMatrixKind)
    (hdeck : digraphPolyDeck kind 1 D₁ R = digraphPolyDeck kind 1 D₂ R)
    (hm : Fintype.card V < D₁.arcCount ∨ D₁.arcCount = 0) :
    (digraphCombMatrix kind D₁ R).charpoly = (digraphCombMatrix kind D₂ R).charpoly := by
  have hW : 1 ≤ Fintype.card W := hcard ▸ hV
  rw [← Matrix.hookImmanantPoly_one_eq_charpoly hV, ← Matrix.hookImmanantPoly_one_eq_charpoly hW,
    ← digraphHookPoly_def, ← digraphHookPoly_def]
  exact corollary_2_2 hcard hD₁ hD₂ kind hdeck hm

end Reconstruction

/-! ### Non-Vacuity Witness and Counterexamples to `m ≠ n` Reconstruction -/

section Counterexample

private def nonvacuousDigraph : Digraph (Fin 3) :=
  ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)⟩

private local instance instDecidableRelNonvacuousDigraph :
    DecidableRel nonvacuousDigraph.Adj := fun _ _ ↦ by
  dsimp [nonvacuousDigraph]
  infer_instance

/-- Non-vacuity witness showing that the sharp arc-reconstruction hypotheses (`D.IsLoopless` and
`n < m`) are jointly satisfiable on a 3-vertex digraph with 4 arcs. -/
theorem theorem_3_nonvacuous :
    ∃ D : Digraph (Fin 3), D.IsLoopless ∧ Fintype.card (Fin 3) < D.arcCount := by
  refine ⟨nonvacuousDigraph, ?_, ?_⟩
  · rw [Digraph.isLoopless_iff]
    decide
  · have harc : nonvacuousDigraph.arcCount = 4 := by
      rw [Digraph.arcCount_eq_card_filter]
      decide
    rw [harc, Fintype.card_fin]
    decide

private def singleArcFour : Digraph (Fin 4) :=
  ⟨fun u v ↦ u = 0 ∧ v = 1⟩

private def counterDigraph₁ : Digraph (Fin 4) :=
  ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2)⟩

private def counterDigraph₂ : Digraph (Fin 4) :=
  ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)⟩

private local instance instDecidableRelCounterDigraph₁ :
    DecidableRel counterDigraph₁.Adj := fun _ _ ↦ by
  dsimp [counterDigraph₁]
  infer_instance

private local instance instDecidableRelCounterDigraph₂ :
    DecidableRel counterDigraph₂.Adj := fun _ _ ↦ by
  dsimp [counterDigraph₂]
  infer_instance

private theorem counterDigraph₁_isLoopless : counterDigraph₁.IsLoopless := by
  rw [Digraph.isLoopless_iff]
  decide

private theorem counterDigraph₂_isLoopless : counterDigraph₂.IsLoopless := by
  rw [Digraph.isLoopless_iff]
  decide

private theorem counterDigraph₁_arcCount : counterDigraph₁.arcCount = 2 := by
  rw [Digraph.arcCount_eq_card_filter]
  decide

private theorem counterDigraph₂_arcCount : counterDigraph₂.arcCount = 2 := by
  rw [Digraph.arcCount_eq_card_filter]
  decide

private theorem counterDigraph₁_interedges :
    counterDigraph₁.interedges Finset.univ Finset.univ = {((0 : Fin 4), 1), (0, 2)} := by
  ext ⟨u, v⟩
  rw [Digraph.mem_interedges_iff]
  fin_cases u <;> fin_cases v <;> simp [counterDigraph₁]

private theorem counterDigraph₂_interedges :
    counterDigraph₂.interedges Finset.univ Finset.univ = {((0 : Fin 4), 1), (1, 0)} := by
  ext ⟨u, v⟩
  rw [Digraph.mem_interedges_iff]
  fin_cases u <;> fin_cases v <;> simp [counterDigraph₂]

private def counterIso₁₁ : (counterDigraph₁.deleteArc 0 1).Iso singleArcFour where
  toEquiv := Equiv.swap (1 : Fin 4) 2
  map_rel_iff' := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [Digraph.deleteArc_adj, counterDigraph₁, singleArcFour, Equiv.swap_apply_def]

private def counterIso₁₂ : (counterDigraph₁.deleteArc 0 2).Iso singleArcFour where
  toEquiv := Equiv.refl (Fin 4)
  map_rel_iff' := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [Digraph.deleteArc_adj, counterDigraph₁, singleArcFour]

private def counterIso₂₁ : (counterDigraph₂.deleteArc 0 1).Iso singleArcFour where
  toEquiv := Equiv.swap (0 : Fin 4) 1
  map_rel_iff' := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [Digraph.deleteArc_adj, counterDigraph₂, singleArcFour, Equiv.swap_apply_def]

private def counterIso₂₂ : (counterDigraph₂.deleteArc 1 0).Iso singleArcFour where
  toEquiv := Equiv.refl (Fin 4)
  map_rel_iff' := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [Digraph.deleteArc_adj, counterDigraph₂, singleArcFour]

private theorem counterDigraph_deck_eq (kind : CombMatrixKind) (k : ℕ) :
    digraphPolyDeck kind k counterDigraph₁ ℂ = digraphPolyDeck kind k counterDigraph₂ ℂ := by
  rw [digraphPolyDeck_def, digraphPolyDeck_def, counterDigraph₁_interedges,
    counterDigraph₂_interedges]
  rw [Finset.insert_val_of_notMem (by decide), Finset.singleton_val,
    Finset.insert_val_of_notMem (by decide), Finset.singleton_val]
  simp only [Multiset.map_cons, Multiset.map_singleton]
  rw [digraphHookPoly_iso counterIso₁₁, digraphHookPoly_iso counterIso₁₂,
    digraphHookPoly_iso counterIso₂₁, digraphHookPoly_iso counterIso₂₂]

private theorem perm_fin_exists_lt_of_ne_one {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) :
    ∃ j : Fin n, j < σ j := by
  by_contra h
  push Not at h
  have hle : ∀ j ∈ (Finset.univ : Finset (Fin n)), (σ j).val ≤ j.val := fun j _ ↦ h j
  have hsum : (∑ j : Fin n, (σ j).val) = ∑ j : Fin n, j.val :=
    Equiv.sum_comp σ fun j : Fin n ↦ j.val
  have heq := (Finset.sum_eq_sum_iff_of_le hle).mp hsum
  apply hσ
  ext j
  exact heq j (Finset.mem_univ j)

private theorem counterDigraph₁_charmatrix_lower_zero (kind : CombMatrixKind) {i j : Fin 4}
    (hij : j < i) : (digraphCombMatrix kind counterDigraph₁ ℂ).charmatrix i j = 0 := by
  have hne : i ≠ j := ne_of_gt hij
  have hnadj : ¬ counterDigraph₁.Adj i j := by
    fin_cases i <;> fin_cases j <;> simp_all [counterDigraph₁]
  cases kind with
  | adj =>
    simp [hne, hnadj]
  | lap =>
    simp [hne, Digraph.lapMatrix_apply_ne, hnadj]
  | signlessLap =>
    simp [hne, Digraph.signlessLapMatrix_apply_ne, hnadj]

private theorem counterDigraph₁_hookPoly_eq (kind : CombMatrixKind) (k : ℕ) :
    digraphHookPoly kind k counterDigraph₁ ℂ =
      (Nat.Partition.hookChar 4 k 1 : ℂ[X]) *
        ∏ j : Fin 4, (digraphCombMatrix kind counterDigraph₁ ℂ).charmatrix j j := by
  rw [digraphHookPoly_def, Matrix.hookImmanantPoly_def, Matrix.hookImmanant_fin_eq_sum_hookChar]
  refine Finset.sum_eq_single (1 : Equiv.Perm (Fin 4)) ?_ (fun h ↦ (h (Finset.mem_univ _)).elim)
  intro σ _ hσ1
  obtain ⟨j, hj⟩ := perm_fin_exists_lt_of_ne_one hσ1
  have hprod :
      (∏ i : Fin 4, (digraphCombMatrix kind counterDigraph₁ ℂ).charmatrix (σ i) i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (counterDigraph₁_charmatrix_lower_zero kind hj)
  rw [hprod, mul_zero]

private theorem counterDigraph₂_charmatrix_zero_of_ne (kind : CombMatrixKind) {i j : Fin 4}
    (hne : i ≠ j) (h01 : ¬ (i = 0 ∧ j = 1)) (h10 : ¬ (i = 1 ∧ j = 0)) :
    (digraphCombMatrix kind counterDigraph₂ ℂ).charmatrix i j = 0 := by
  have hnadj : ¬ counterDigraph₂.Adj i j := by
    intro h
    rcases h with h | h
    · exact h01 h
    · exact h10 h
  cases kind with
  | adj =>
    simp [hne, hnadj]
  | lap =>
    simp [hne, Digraph.lapMatrix_apply_ne, hnadj]
  | signlessLap =>
    simp [hne, Digraph.signlessLapMatrix_apply_ne, hnadj]

private theorem counterDigraph₂_perm_support {σ : Equiv.Perm (Fin 4)} (h1 : σ ≠ 1)
    (hswap : σ ≠ Equiv.swap (0 : Fin 4) 1) :
    ∃ j : Fin 4, σ j ≠ j ∧ ¬ (σ j = 0 ∧ j = 1) ∧ ¬ (σ j = 1 ∧ j = 0) := by
  by_contra h
  have h2 : σ 2 = 2 := by
    by_contra hne
    exact h ⟨2, hne, by simp, by simp⟩
  have h3 : σ 3 = 3 := by
    by_contra hne
    exact h ⟨3, hne, by simp, by simp⟩
  by_cases h0 : σ 0 = 0
  · have h1_eq : σ 1 = 1 := by
      by_contra hne
      refine h ⟨1, hne, ?_, by simp⟩
      intro h10
      exact (by decide : (1 : Fin 4) ≠ 0) (σ.injective (h10.1.trans h0.symm))
    apply h1
    ext j
    fin_cases j <;> simp [h0, h1_eq, h2, h3]
  · have h01 : σ 0 = 1 := by
      by_contra hne1
      exact h ⟨0, h0, by simp, fun ⟨h1', _⟩ ↦ hne1 h1'⟩
    have h10 : σ 1 = 0 := by
      by_contra hne0
      have hne1 : σ 1 ≠ 1 := fun h11 ↦
        (by decide : (1 : Fin 4) ≠ 0) (σ.injective (h11.trans h01.symm))
      exact h ⟨1, hne1, fun ⟨h0', _⟩ ↦ hne0 h0', by simp⟩
    apply hswap
    ext j
    fin_cases j <;> simp [h01, h10, h2, h3, Equiv.swap_apply_def]

private theorem counterDigraph₁_inDegree (v : Fin 4) :
    counterDigraph₁.inDegree v = if v = 1 ∨ v = 2 then 1 else 0 := by
  rw [Digraph.inDegree_eq_card_filter]
  fin_cases v <;> decide

private theorem counterDigraph₂_inDegree (v : Fin 4) :
    counterDigraph₂.inDegree v = if v = 0 ∨ v = 1 then 1 else 0 := by
  rw [Digraph.inDegree_eq_card_filter]
  fin_cases v <;> decide

private theorem counterDigraph_diag_prod_eq (kind : CombMatrixKind) :
    (∏ j : Fin 4, (digraphCombMatrix kind counterDigraph₁ ℂ).charmatrix j j) =
      ∏ j : Fin 4, (digraphCombMatrix kind counterDigraph₂ ℂ).charmatrix j j := by
  have h1_not : ∀ j : Fin 4, ¬ counterDigraph₁.Adj j j := counterDigraph₁_isLoopless.not_adj_self
  have h2_not : ∀ j : Fin 4, ¬ counterDigraph₂.Adj j j := counterDigraph₂_isLoopless.not_adj_self
  simp only [Fin.prod_univ_four]
  cases kind with
  | adj =>
    simp [h1_not, h2_not]
  | lap =>
    simp [Digraph.lapMatrix_apply_eq, h1_not, h2_not, counterDigraph₁_inDegree,
      counterDigraph₂_inDegree]
    ring
  | signlessLap =>
    simp [Digraph.signlessLapMatrix_apply_eq, h1_not, h2_not, counterDigraph₁_inDegree,
      counterDigraph₂_inDegree]
    ring

private theorem counterDigraph₂_swap_prod_eq (kind : CombMatrixKind) :
    (∏ j : Fin 4,
        (digraphCombMatrix kind counterDigraph₂ ℂ).charmatrix
          (Equiv.swap (0 : Fin 4) 1 j) j) = Polynomial.X ^ 2 := by
  simp only [Fin.prod_univ_four, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 1),
    Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 1)]
  have hadj01 : counterDigraph₂.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  have hadj10 : counterDigraph₂.Adj 1 0 := Or.inr ⟨rfl, rfl⟩
  have h2_not : ∀ j : Fin 4, ¬ counterDigraph₂.Adj j j := counterDigraph₂_isLoopless.not_adj_self
  cases kind with
  | adj =>
    simp [hadj01, hadj10, h2_not]
    ring
  | lap =>
    simp [Digraph.lapMatrix_apply_ne, Digraph.lapMatrix_apply_eq, hadj01, hadj10, h2_not,
      counterDigraph₂_inDegree]
    ring
  | signlessLap =>
    simp [Digraph.signlessLapMatrix_apply_ne, Digraph.signlessLapMatrix_apply_eq, hadj01, hadj10,
      h2_not, counterDigraph₂_inDegree]
    ring

private theorem counterDigraph₂_hookPoly_sub (kind : CombMatrixKind) (k : ℕ) :
    digraphHookPoly kind k counterDigraph₂ ℂ - digraphHookPoly kind k counterDigraph₁ ℂ =
      (Nat.Partition.hookChar 4 k (Equiv.swap (0 : Fin 4) 1) : ℂ[X]) * Polynomial.X ^ 2 := by
  have h2 :
      digraphHookPoly kind k counterDigraph₂ ℂ =
        (Nat.Partition.hookChar 4 k 1 : ℂ[X]) *
            (∏ j : Fin 4, (digraphCombMatrix kind counterDigraph₂ ℂ).charmatrix j j) +
          (Nat.Partition.hookChar 4 k (Equiv.swap (0 : Fin 4) 1) : ℂ[X]) * Polynomial.X ^ 2 := by
    rw [digraphHookPoly_def, Matrix.hookImmanantPoly_def, Matrix.hookImmanant_fin_eq_sum_hookChar]
    let T : Finset (Equiv.Perm (Fin 4)) := {1, Equiv.swap (0 : Fin 4) 1}
    have hsub :
        (∑ σ : Equiv.Perm (Fin 4),
          (Nat.Partition.hookChar 4 k σ : ℂ[X]) *
            ∏ j : Fin 4, (digraphCombMatrix kind counterDigraph₂ ℂ).charmatrix (σ j) j) =
        ∑ σ ∈ T,
          (Nat.Partition.hookChar 4 k σ : ℂ[X]) *
            ∏ j : Fin 4, (digraphCombMatrix kind counterDigraph₂ ℂ).charmatrix (σ j) j := by
      refine (Finset.sum_subset (Finset.subset_univ T) ?_).symm
      intro σ _ hσT
      have h1 : σ ≠ 1 := fun h ↦ hσT (by simp [T, h])
      have hswap : σ ≠ Equiv.swap (0 : Fin 4) 1 := fun h ↦ hσT (by simp [T, h])
      obtain ⟨j, hne, h01, h10⟩ := counterDigraph₂_perm_support h1 hswap
      have hprod :
          (∏ i : Fin 4, (digraphCombMatrix kind counterDigraph₂ ℂ).charmatrix (σ i) i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j)
          (counterDigraph₂_charmatrix_zero_of_ne kind hne h01 h10)
      rw [hprod, mul_zero]
    rw [hsub]
    have hne_perm : (1 : Equiv.Perm (Fin 4)) ≠ Equiv.swap (0 : Fin 4) 1 := by
      intro h
      have h0 := congrArg (fun τ : Equiv.Perm (Fin 4) ↦ τ 0) h
      simp at h0
    rw [Finset.sum_pair hne_perm, counterDigraph₂_swap_prod_eq]
    simp
  rw [h2, counterDigraph₁_hookPoly_eq, counterDigraph_diag_prod_eq]
  ring

private theorem hookChar_four_three_swap :
    Nat.Partition.hookChar 4 3 (Equiv.swap (0 : Fin 4) 1) = 1 := by
  let e : Fin 2 ≃ {x : Fin 4 // x ≠ 0 ∧ x ≠ 1} :=
    { toFun := fun j ↦ ⟨⟨j.val + 2, by omega⟩,
        fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
        fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
      invFun := fun ⟨x, h1, h2⟩ ↦ ⟨x.val - 2, by
        have h1' : x.val ≠ 0 := fun h ↦ h1 (Fin.ext h)
        have h2' : x.val ≠ 1 := fun h ↦ h2 (Fin.ext h)
        omega⟩
      left_inv := fun j ↦ Fin.ext (by simp)
      right_inv := fun ⟨x, h1, h2⟩ ↦ Subtype.ext (Fin.ext (by
        have h1' : x.val ≠ 0 := fun h ↦ h1 (Fin.ext h)
        have h2' : x.val ≠ 1 := fun h ↦ h2 (Fin.ext h)
        dsimp only; omega)) }
  have h := Nat.Partition.hookChar_two_rimHook (n := 2) (k := 3) (by decide)
    (by decide : (0 : Fin 4) ≠ 1)
    (Equiv.swap_apply_left 0 1) (Equiv.swap_apply_right 0 1) e (σ' := 1) (fun j ↦ by
      fin_cases j <;> simp [e, Equiv.swap_apply_of_ne_of_ne])
  simpa [Nat.Partition.hookChar_one (by decide : 1 ≤ 1) (by decide : 1 ≤ 2),
    Nat.Partition.hookChar_of_lt (by decide : 2 < 3)] using h

private theorem hookChar_four_swap_ne_zero {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    Nat.Partition.hookChar 4 k (Equiv.swap (0 : Fin 4) 1) ≠ 0 := by
  obtain rfl | rfl | rfl | rfl : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  · rw [Nat.Partition.hookChar_one_arg (by decide), Equiv.Perm.sign_swap (by decide)]
    decide
  · rw [Nat.Partition.hookChar_four_two_swap]
    decide
  · rw [hookChar_four_three_swap]
    decide
  · rw [Nat.Partition.hookChar_self]
    decide

/-- Counterexample refuting arc reconstruction under the literal hypothesis `m ≠ n`: two loopless
digraphs on `Fin 4` with `2 ≠ 4` arcs have identical single-arc-deleted hook immanantal polynomial
decks for every combinatorial matrix `M ∈ {A, L, Q}` and every `k`, yet distinct `k`-th hook
immanantal polynomials for all `M ∈ {A, L, Q}` and all `1 ≤ k ≤ 4`. -/
theorem theorem_3_counterexample :
    ∃ D₁ D₂ : Digraph (Fin 4),
      D₁.IsLoopless ∧ D₂.IsLoopless ∧
      D₁.arcCount = 2 ∧ D₂.arcCount = 2 ∧
      D₁.arcCount ≠ Fintype.card (Fin 4) ∧
      (∀ kind : CombMatrixKind, ∀ k : ℕ,
        digraphPolyDeck kind k D₁ ℂ = digraphPolyDeck kind k D₂ ℂ) ∧
      (∀ kind : CombMatrixKind, ∀ k : ℕ, 1 ≤ k → k ≤ 4 →
        digraphHookPoly kind k D₁ ℂ ≠ digraphHookPoly kind k D₂ ℂ) := by
  refine ⟨counterDigraph₁, counterDigraph₂, counterDigraph₁_isLoopless, counterDigraph₂_isLoopless,
    counterDigraph₁_arcCount, counterDigraph₂_arcCount, ?_, counterDigraph_deck_eq, ?_⟩
  · rw [counterDigraph₁_arcCount, Fintype.card_fin]
    decide
  · intro kind k hk1 hk4 heq
    have hdiff := counterDigraph₂_hookPoly_sub kind k
    rw [heq, sub_self] at hdiff
    have hcoeff := congrArg (fun p : ℂ[X] ↦ p.coeff 2) hdiff.symm
    rw [show (Nat.Partition.hookChar 4 k (Equiv.swap (0 : Fin 4) 1) : ℂ[X]) =
        Polynomial.C (Nat.Partition.hookChar 4 k (Equiv.swap (0 : Fin 4) 1) : ℂ) by simp] at hcoeff
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one,
      Polynomial.coeff_zero, Int.cast_eq_zero] at hcoeff
    exact hookChar_four_swap_ne_zero hk1 hk4 hcoeff

/-- Counterexample refuting permanental-polynomial (`k = n`) arc reconstruction under the literal
hypothesis `m ≠ n`, valid simultaneously for all `M ∈ {A, L, Q}`. -/
theorem corollary_2_1_counterexample :
    ∃ D₁ D₂ : Digraph (Fin 4),
      D₁.IsLoopless ∧ D₂.IsLoopless ∧
      D₁.arcCount = 2 ∧ D₂.arcCount = 2 ∧
      D₁.arcCount ≠ Fintype.card (Fin 4) ∧
      (∀ kind : CombMatrixKind,
        digraphPolyDeck kind (Fintype.card (Fin 4)) D₁ ℂ =
          digraphPolyDeck kind (Fintype.card (Fin 4)) D₂ ℂ) ∧
      (∀ kind : CombMatrixKind,
        digraphHookPoly kind (Fintype.card (Fin 4)) D₁ ℂ ≠
          digraphHookPoly kind (Fintype.card (Fin 4)) D₂ ℂ) := by
  obtain ⟨D₁, D₂, hL₁, hL₂, hA₁, hA₂, hne, hdeck, hpoly⟩ := theorem_3_counterexample
  exact ⟨D₁, D₂, hL₁, hL₂, hA₁, hA₂, hne,
    fun kind ↦ hdeck kind (Fintype.card (Fin 4)),
    fun kind ↦ hpoly kind (Fintype.card (Fin 4)) (by decide) (by decide)⟩

/-- Counterexample refuting characteristic-polynomial (`k = 1`) arc reconstruction under the
literal hypothesis `m ≠ n`, valid simultaneously for all `M ∈ {A, L, Q}`. -/
theorem corollary_2_2_counterexample :
    ∃ D₁ D₂ : Digraph (Fin 4),
      D₁.IsLoopless ∧ D₂.IsLoopless ∧
      D₁.arcCount = 2 ∧ D₂.arcCount = 2 ∧
      D₁.arcCount ≠ Fintype.card (Fin 4) ∧
      (∀ kind : CombMatrixKind,
        digraphPolyDeck kind 1 D₁ ℂ = digraphPolyDeck kind 1 D₂ ℂ) ∧
      (∀ kind : CombMatrixKind,
        digraphHookPoly kind 1 D₁ ℂ ≠ digraphHookPoly kind 1 D₂ ℂ) := by
  obtain ⟨D₁, D₂, hL₁, hL₂, hA₁, hA₂, hne, hdeck, hpoly⟩ := theorem_3_counterexample
  exact ⟨D₁, D₂, hL₁, hL₂, hA₁, hA₂, hne,
    fun kind ↦ hdeck kind 1,
    fun kind ↦ hpoly kind 1 (by decide) (by decide)⟩

end Counterexample

end

end Papers.arxiv_2507_14607
