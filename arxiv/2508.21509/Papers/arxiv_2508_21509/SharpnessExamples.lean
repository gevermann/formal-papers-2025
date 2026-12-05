module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Partha Rana, Sriparna Bandopadhyay,
   "Irreducible Combinatorially Symmetric Sign Patterns Requiring a Unique Inertia",
   arXiv:2508.21509, https://arxiv.org/abs/2508.21509. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21509.GraphDefs

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Sym.Sym2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2508_21509.ForbiddenWitnesses
import Papers.arxiv_2508_21509.Perturbation
import Papers.arxiv_2508_21509.TreePatterns

/-!
# Sharpness Counterexamples and Concrete Inertia/Consistency Examples

This module formalizes the nine sharpness examples and counterexamples of `arXiv:2508.21509`,
certifying both the structural hypotheses and the spectral/inertia/consistency conclusions
(as well as joint non-vacuity of Hall–Li–Wang Theorem 4.5 and Corollary `c2.2`):

1. `patternLoop2` (Example L348–352): loops break Theorem `l3.3ne`.
2. `patternCycle3Skew` (Example `example2.6`, L354–386): non-tree zero-diagonal patterns break
   Theorem `l3.3ne` despite having all distinct eigenvalues.
3. `patternStar4` (Example L393–397): `K_{1,3}` star breaks the converse of Theorem `l3.3ne`
   and witnesses Hall–Li–Wang Theorem 4.5.
4. `patternCycle4SameSign` (Example `xxeg2.2`, L423–478): 4-cycle with all length-4 composite
   cycles positive breaks the converse of Lemma `xnl1`.
5. `patternTridiag4NonZero` (Example L490–499): sign-nonsingular irreducible tridiagonal pattern
   breaks the converse of Theorem `l3.1n`.
6. `patternStar5` (Example L504–508): `K_{1,4}` odd-order star breaks Theorem `l3.1n` for
   general odd-order trees.
7. `patternTreeX1` (Example `X.1`, L741–843): 6-vertex tree with constant eigenvalue frequency
   `(2, 4)`, so its edge-negated pattern `P_-` requires a unique inertia despite having more than
   one odd maximal signed path.
8. `patternCycle4Unique` (Example `eg0.6`, L1249–1302): 4-cycle with constant inertia `(1, 1, 2)`.
9. `patternCycle4AllPos` (Example `egxx0.6`, L1304–1353): all-positive 4-cycle with realizations
   of inertias `(1, 1, 2)` and `(2, 2, 0)`.

## Source correspondence

Corresponds to Examples L348–352, `\label{example2.6}` (L354–386), L393–397, `\label{xxeg2.2}`
(L423–478), L490–499, L504–508, Fig. `\label{X.1}` (L741–843), `\label{eg0.6}` (L1249–1302),
and `\label{egxx0.6}` (L1304–1353) of `arXiv:2508.21509`.

## Formalization Notes

In Example Fig. `\label{X.1}` (L796, L817, L820), the coefficient `E_4` of `x^2` in `Ch_B(x)` is
printed with final term `-eb` rather than `-ed` (whereas L829 uses the correct term `ed`).
The exact coefficient is `E_4 = -ac + ad - bd - ea - ed`, for which `E_2 < 0 → E_4 < 0` holds
directly (`E_4 ≥ 0` implies both `d > c + e` and `a > b`, contradicting `E_2 < 0`), and all
conclusions of Example Fig. `\label{X.1}` remain valid.
-/

public section

namespace Papers.arxiv_2508_21509

open Matrix Polynomial

/-! ### 0. Shared Private Algebraic, Spectral, and Graph Helpers -/

section Helpers

private lemma complexEigs_of_factor2 {B : Matrix (Fin 2) (Fin 2) ℝ} {z₁ z₂ : ℂ}
    (h : B.charpoly.map (algebraMap ℝ ℂ) = (X - C z₁) * (X - C z₂)) :
    complexEigs B = z₁ ::ₘ z₂ ::ₘ 0 := by
  rw [complexEigs_def, h, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
    (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; rfl

private lemma complexEigs_of_factor3 {B : Matrix (Fin 3) (Fin 3) ℝ} {z₁ z₂ z₃ : ℂ}
    (h : B.charpoly.map (algebraMap ℝ ℂ) = (X - C z₁) * (X - C z₂) * (X - C z₃)) :
    complexEigs B = z₁ ::ₘ z₂ ::ₘ z₃ ::ₘ 0 := by
  have h12 : (X - C z₁) * (X - C z₂) ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
  rw [complexEigs_def, h, Polynomial.roots_mul (mul_ne_zero h12 (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.roots_mul h12,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; rfl

private lemma complexEigs_of_factor4 {B : Matrix (Fin 4) (Fin 4) ℝ} {z₁ z₂ z₃ z₄ : ℂ}
    (h : B.charpoly.map (algebraMap ℝ ℂ) =
      (X - C z₁) * (X - C z₂) * (X - C z₃) * (X - C z₄)) :
    complexEigs B = z₁ ::ₘ z₂ ::ₘ z₃ ::ₘ z₄ ::ₘ 0 := by
  have h12 : (X - C z₁) * (X - C z₂) ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
  have h123 : (X - C z₁) * (X - C z₂) * (X - C z₃) ≠ 0 :=
    mul_ne_zero h12 (Polynomial.X_sub_C_ne_zero _)
  rw [complexEigs_def, h, Polynomial.roots_mul (mul_ne_zero h123 (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.roots_mul h123, Polynomial.roots_mul h12,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; rfl

private lemma not_requiresUniqueInertia_of_pair {ι : Type*} [Fintype ι]
    {P : Matrix ι ι SignType} {B₁ B₂ : Matrix ι ι ℝ}
    (h₁ : B₁ ∈ qualitativeClass P) (h₂ : B₂ ∈ qualitativeClass P)
    (hne : inertia B₁ ≠ inertia B₂) : ¬ RequiresUniqueInertia P :=
  fun hreq ↦ hne (requiresUniqueInertia_iff.1 hreq B₁ h₁ B₂ h₂)

private lemma charpoly_fin_two (B : Matrix (Fin 2) (Fin 2) ℝ) :
    B.charpoly = X ^ 2 - C (B 0 0 + B 1 1) * X + C (B 0 0 * B 1 1 - B 0 1 * B 1 0) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne B 0 1 (by decide),
    Matrix.charmatrix_apply_ne B 1 0 (by decide), map_add, map_sub, map_mul]; ring

private lemma charpoly_fin_three_zeroDiag (B : Matrix (Fin 3) (Fin 3) ℝ)
    (h0 : B 0 0 = 0) (h1 : B 1 1 = 0) (h2 : B 2 2 = 0) :
    B.charpoly = X ^ 3 - C (B 0 1 * B 1 0 + B 0 2 * B 2 0 + B 1 2 * B 2 1) * X -
      C (B 0 1 * B 1 2 * B 2 0 + B 0 2 * B 2 1 * B 1 0) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply_eq, h0, h1, h2, map_zero, sub_zero,
    Matrix.charmatrix_apply_ne B 0 1 (by decide), Matrix.charmatrix_apply_ne B 0 2 (by decide),
    Matrix.charmatrix_apply_ne B 1 0 (by decide), Matrix.charmatrix_apply_ne B 1 2 (by decide),
    Matrix.charmatrix_apply_ne B 2 0 (by decide), Matrix.charmatrix_apply_ne B 2 1 (by decide),
    map_add, map_mul]; ring

private lemma charpoly_cycle4 (B : Matrix (Fin 4) (Fin 4) ℝ)
    (h00 : B 0 0 = 0) (h02 : B 0 2 = 0) (h11 : B 1 1 = 0) (h13 : B 1 3 = 0)
    (h20 : B 2 0 = 0) (h22 : B 2 2 = 0) (h31 : B 3 1 = 0) (h33 : B 3 3 = 0) :
    B.charpoly =
      X ^ 4 - C (B 0 1 * B 1 0 + B 0 3 * B 3 0 + B 1 2 * B 2 1 + B 2 3 * B 3 2) * X ^ 2 +
        C (B 0 1 * B 1 0 * B 2 3 * B 3 2 + B 0 3 * B 3 0 * B 1 2 * B 2 1 -
          B 0 1 * B 1 2 * B 2 3 * B 3 0 - B 0 3 * B 3 2 * B 2 1 * B 1 0) := by
  have hM : B.charmatrix =
      !![X, -C (B 0 1), 0, -C (B 0 3);
         -C (B 1 0), X, -C (B 1 2), 0;
         0, -C (B 2 1), X, -C (B 2 3);
         -C (B 3 0), 0, -C (B 3 2), X] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.charmatrix, RingHom.mapMatrix_apply, h00, h02, h11, h13, h20, h22, h31, h33]
  rw [Matrix.charpoly, hM, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.submatrix_apply, Matrix.det_fin_three, Fin.succAbove, Fin.isValue,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    map_add, map_sub, map_mul]
  norm_num [Fin.lt_def]; ring

private lemma isTree_of_connected_and_edgeFinset_card {n : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : G.edgeFinset.card + 1 = n) : G.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_fin]
  exact hcard

end Helpers

/-! ### 1. Example L348–352: Loops Break Theorem `l3.3ne` -/

section ExampleLoop2

/-- The `2 × 2` all-positive sign pattern (a single edge with loops at both vertices). -/
def patternLoop2 : Matrix (Fin 2) (Fin 2) SignType := !![1, 1; 1, 1]

/-- `patternLoop2` is a tree sign pattern (`underlyingGraph` is `K₂`). -/
theorem isTreePattern_patternLoop2 : IsTreePattern patternLoop2 := by
  classical
  refine isTreePattern_iff.2 ⟨isCombinatoriallySymmetric_iff.2 fun i j ↦ by
    fin_cases i <;> fin_cases j <;> decide, ?_⟩
  let G := underlyingGraph patternLoop2
  refine isTree_of_connected_and_edgeFinset_card ?_ ?_
  · refine SimpleGraph.Connected.mk fun u v ↦ ?_
    fin_cases u <;> fin_cases v
    · exact ⟨.nil⟩
    · exact ⟨.cons ((underlyingGraph_adj_iff _ _ _).2 (by decide)) .nil⟩
    · exact ⟨.cons ((underlyingGraph_adj_iff _ _ _).2 (by decide)) .nil⟩
    · exact ⟨.nil⟩
  · have hedge : G.edgeFinset = ({s(0, 1)} : Finset (Sym2 (Fin 2))) := by
      ext e; induction e using Sym2.ind with
      | _ u v =>
        simp only [G, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          underlyingGraph_adj_iff, Finset.mem_singleton]
        fin_cases u <;> fin_cases v <;> decide
    rw [hedge]; decide

/-- `patternLoop2` does not have a zero diagonal. -/
theorem not_hasZeroDiag_patternLoop2 : ¬ HasZeroDiag patternLoop2 := by
  intro h; have h0 := hasZeroDiag_iff.1 h 0; revert h0; decide

/-- `patternLoop2` does not allow repeated eigenvalues with zero real part (every `A ∈ Q(P)` has
strictly positive trace). -/
theorem not_allowsRepeatedZeroReEig_patternLoop2 : ¬ AllowsRepeatedZeroReEig patternLoop2 := by
  rw [allowsRepeatedZeroReEig_iff]
  rintro ⟨A, hA, z, hzre, hcnt⟩
  have h00 : 0 < A 0 0 := (pos_iff_of_mem_qualitativeClass hA 0 0).2 (by decide)
  have h11 : 0 < A 1 1 := (pos_iff_of_mem_qualitativeClass hA 1 1).2 (by decide)
  set p : ℂ[X] := A.charpoly.map (algebraMap ℝ ℂ)
  have hpm : p.Monic := (Matrix.charpoly_monic A).map (algebraMap ℝ ℂ)
  have hpd : p.natDegree = 2 := by
    rw [(Matrix.charpoly_monic A).natDegree_map (algebraMap ℝ ℂ),
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hdvd : (X - C z) ^ 2 ∣ p := by
    rw [complexEigs_def, Polynomial.count_roots] at hcnt
    exact (Polynomial.le_rootMultiplicity_iff hpm.ne_zero).1 hcnt
  obtain ⟨q, hq⟩ := hdvd
  have hqm : q.Monic := ((Polynomial.monic_X_sub_C z).pow 2).of_mul_monic_left (hq ▸ hpm)
  have hqd : q.natDegree = 0 := by
    have hdeg := congrArg Polynomial.natDegree hq
    rw [hpd, Polynomial.natDegree_mul ((Polynomial.monic_X_sub_C z).pow 2).ne_zero hqm.ne_zero,
      Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C] at hdeg; omega
  rw [Polynomial.eq_one_of_monic_natDegree_zero hqm hqd, mul_one] at hq
  have hp_form : p = X ^ 2 - C ((A 0 0 + A 1 1 : ℝ) : ℂ) * X +
      C ((A 0 0 * A 1 1 - A 0 1 * A 1 0 : ℝ) : ℂ) := by
    dsimp only [p]; rw [charpoly_fin_two A]
    simp [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C]
  have hcoeff := congrArg (fun f : ℂ[X] ↦ f.coeff 1) (hp_form.symm.trans hq)
  rw [show (X - C z) ^ 2 = X ^ 2 - C (2 * z) * X + C (z ^ 2) by
    simp only [map_mul, map_ofNat, map_pow]; ring] at hcoeff
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C, OfNat.one_ne_ofNat,
    ↓reduceIte, mul_one, one_ne_zero, zero_sub, add_zero] at hcoeff
  have hsum : ((A 0 0 + A 1 1 : ℝ) : ℂ) = 2 * z := by linear_combination -hcoeff
  have hre := congrArg Complex.re hsum
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    sub_zero, hzre, mul_zero] at hre
  linarith

/-- `patternLoop2` does not require a unique inertia: realizations with inertias `(1, 0, 1)` and
`(2, 0, 0)` both belong to `Q(patternLoop2)`. -/
theorem not_requiresUniqueInertia_patternLoop2 : ¬ RequiresUniqueInertia patternLoop2 := by
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]
  let A₂ : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
  have hA₁ : A₁ ∈ qualitativeClass patternLoop2 :=
    mem_qualitativeClass_iff.2 fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [A₁, patternLoop2]
  have hA₂ : A₂ ∈ qualitativeClass patternLoop2 :=
    mem_qualitativeClass_iff.2 fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [A₂, patternLoop2]
  have he₁ : complexEigs A₁ = (2 : ℂ) ::ₘ (0 : ℂ) ::ₘ 0 := by
    refine complexEigs_of_factor2 ?_
    rw [charpoly_fin_two A₁]
    simp only [A₁, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, Complex.coe_algebraMap]
    norm_num; simp only [map_ofNat]; ring
  have he₂ : complexEigs A₂ = (3 : ℂ) ::ₘ (1 : ℂ) ::ₘ 0 := by
    refine complexEigs_of_factor2 ?_
    rw [charpoly_fin_two A₂]
    simp only [A₂, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, Complex.coe_algebraMap]
    norm_num; simp only [map_ofNat]; ring
  have hi₁ : inertia A₁ = (1, 0, 1) := by
    simp only [inertia_def, eigPosCount_def, eigNegCount_def, eigZeroReCount_def, he₁,
      Multiset.countP_cons, Multiset.countP_zero]; norm_num
  have hi₂ : inertia A₂ = (2, 0, 0) := by
    simp only [inertia_def, eigPosCount_def, eigNegCount_def, eigZeroReCount_def, he₂,
      Multiset.countP_cons, Multiset.countP_zero]; norm_num
  exact not_requiresUniqueInertia_of_pair hA₁ hA₂ (by rw [hi₁, hi₂]; decide)

end ExampleLoop2

/-! ### 2. Example `example2.6` (L354–386): Non-Tree `0`-Diagonal Breaks Theorem `l3.3ne` -/

section ExampleCycle3Skew

/-- The `3 × 3` skew-symmetric zero-diagonal cycle sign pattern of Example `example2.6`. -/
def patternCycle3Skew : Matrix (Fin 3) (Fin 3) SignType := !![0, 1, -1; -1, 0, 1; 1, -1, 0]

/-- `patternCycle3Skew` has a zero diagonal. -/
theorem hasZeroDiag_patternCycle3Skew : HasZeroDiag patternCycle3Skew :=
  hasZeroDiag_iff.2 fun i ↦ by fin_cases i <;> decide

/-- `patternCycle3Skew` is combinatorially symmetric. -/
theorem isCombinatoriallySymmetric_patternCycle3Skew :
    IsCombinatoriallySymmetric patternCycle3Skew :=
  isCombinatoriallySymmetric_iff.2 fun i j ↦ by fin_cases i <;> fin_cases j <;> decide

/-- `patternCycle3Skew` is not a tree sign pattern (`0 - 1 - 2 - 0` is a 3-cycle). -/
theorem not_isTreePattern_patternCycle3Skew : ¬ IsTreePattern patternCycle3Skew := by
  intro htree
  let G := underlyingGraph patternCycle3Skew
  have h01 : G.Adj 0 1 := (underlyingGraph_adj_iff _ _ _).2 (by decide)
  have h12 : G.Adj 1 2 := (underlyingGraph_adj_iff _ _ _).2 (by decide)
  have h20 : G.Adj 2 0 := (underlyingGraph_adj_iff _ _ _).2 (by decide)
  let c : G.Walk 0 0 := .cons h01 (.cons h12 (.cons h20 .nil))
  have hc : c.IsCycle := ⟨⟨by rw [SimpleGraph.Walk.isTrail_def]; simp [c, SimpleGraph.Walk.edges],
    by simp [c]⟩, by simp [c]⟩
  exact (isTreePattern_iff.1 htree).2.isAcyclic c hc

/-- Every realization `B ∈ Q(patternCycle3Skew)` has all distinct complex eigenvalues
(`B.charpoly = X^3 + c X + d` with `c > 0`, which has no repeated root over `ℂ`). -/
theorem distinct_complexEigs_patternCycle3Skew :
    ∀ B ∈ qualitativeClass patternCycle3Skew, ∀ z : ℂ, (complexEigs B).count z ≤ 1 := by
  intro B hB z
  have h00 : B 0 0 = 0 := (eq_zero_iff_of_mem_qualitativeClass hB 0 0).2 (by decide)
  have h11 : B 1 1 = 0 := (eq_zero_iff_of_mem_qualitativeClass hB 1 1).2 (by decide)
  have h22 : B 2 2 = 0 := (eq_zero_iff_of_mem_qualitativeClass hB 2 2).2 (by decide)
  have h01 : 0 < B 0 1 := (pos_iff_of_mem_qualitativeClass hB 0 1).2 (by decide)
  have h02 : B 0 2 < 0 := (neg_iff_of_mem_qualitativeClass hB 0 2).2 (by decide)
  have h10 : B 1 0 < 0 := (neg_iff_of_mem_qualitativeClass hB 1 0).2 (by decide)
  have h12 : 0 < B 1 2 := (pos_iff_of_mem_qualitativeClass hB 1 2).2 (by decide)
  have h20 : 0 < B 2 0 := (pos_iff_of_mem_qualitativeClass hB 2 0).2 (by decide)
  have h21 : B 2 1 < 0 := (neg_iff_of_mem_qualitativeClass hB 2 1).2 (by decide)
  set c : ℝ := -(B 0 1 * B 1 0 + B 0 2 * B 2 0 + B 1 2 * B 2 1)
  set d : ℝ := -(B 0 1 * B 1 2 * B 2 0 + B 0 2 * B 2 1 * B 1 0)
  have hc_pos : 0 < c := by dsimp [c]; nlinarith
  set p : ℂ[X] := B.charpoly.map (algebraMap ℝ ℂ)
  have hp_eq : p = X ^ 3 + C (c : ℂ) * X + C (d : ℂ) := by
    dsimp only [p]; rw [charpoly_fin_three_zeroDiag B h00 h11 h22]
    have hc' : -(B 0 1 * B 1 0 + B 0 2 * B 2 0 + B 1 2 * B 2 1) = c := rfl
    have hd' : -(B 0 1 * B 1 2 * B 2 0 + B 0 2 * B 2 1 * B 1 0) = d := rfl
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, Complex.coe_algebraMap]
    rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_mul, ← map_neg, ← map_neg, ← Complex.ofReal_neg,
      ← Complex.ofReal_neg, hc', hd']
  have hpm : p.Monic := (Matrix.charpoly_monic B).map (algebraMap ℝ ℂ)
  by_contra hgt; push Not at hgt
  rw [complexEigs_def, Polynomial.count_roots] at hgt
  obtain ⟨q, hq⟩ := (Polynomial.le_rootMultiplicity_iff hpm.ne_zero).1 hgt
  have hev0 : p.eval z = 0 := by rw [hq]; simp
  have hdev0 : (Polynomial.derivative p).eval z = 0 := by
    rw [hq]; simp [Polynomial.derivative_mul, Polynomial.derivative_pow]
  have heq1 : z ^ 3 + (c : ℂ) * z + (d : ℂ) = 0 := by rw [hp_eq] at hev0; simpa using hev0
  have heq2 : 3 * z ^ 2 + (c : ℂ) = 0 := by
    rw [hp_eq] at hdev0
    simpa [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow,
      Polynomial.derivative_X, Polynomial.derivative_C] using hdev0
  have hlin : (2 * c : ℝ) * z + (3 * d : ℝ) = 0 := by
    push_cast; linear_combination 3 * heq1 - z * heq2
  have him : z.im = 0 := by
    have h1 := congrArg Complex.im hlin
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_im, zero_mul, add_zero] at h1
    nlinarith
  have hre2 := congrArg Complex.re heq2
  simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, sq,
    Complex.ofReal_re, Complex.zero_re, zero_mul, sub_zero, him, mul_zero] at hre2
  nlinarith [sq_nonneg z.re]

/-- `patternCycle3Skew` does not allow repeated eigenvalues with zero real part. -/
theorem not_allowsRepeatedZeroReEig_patternCycle3Skew :
    ¬ AllowsRepeatedZeroReEig patternCycle3Skew := by
  rw [allowsRepeatedZeroReEig_iff]
  rintro ⟨B, hB, z, -, hcnt⟩
  exact absurd (distinct_complexEigs_patternCycle3Skew B hB z) (by omega)

/-- `patternCycle3Skew` does not require a unique inertia: realizations with inertias `(0, 0, 3)`
and `(1, 2, 0)` both belong to `Q(patternCycle3Skew)`. -/
theorem not_requiresUniqueInertia_patternCycle3Skew :
    ¬ RequiresUniqueInertia patternCycle3Skew := by
  let B₁ : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, -1; -1, 0, 1; 1, -1, 0]
  let B₂ : Matrix (Fin 3) (Fin 3) ℝ := !![0, 2, -1; -1, 0, 1; 1, -1, 0]
  have hB₁ : B₁ ∈ qualitativeClass patternCycle3Skew :=
    mem_qualitativeClass_iff.2 fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [B₁, patternCycle3Skew]
  have hB₂ : B₂ ∈ qualitativeClass patternCycle3Skew :=
    mem_qualitativeClass_iff.2 fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [B₂, patternCycle3Skew]
  have he₁ : complexEigs B₁ =
      (0 : ℂ) ::ₘ ((Real.sqrt 3 : ℂ) * Complex.I) ::ₘ -((Real.sqrt 3 : ℂ) * Complex.I) ::ₘ 0 := by
    refine complexEigs_of_factor3 ?_
    rw [charpoly_fin_three_zeroDiag B₁ rfl rfl rfl]
    have hCsq : (C ((Real.sqrt 3 : ℂ) * Complex.I)) ^ 2 = -C (3 : ℂ) := by
      rw [← map_pow, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    simp only [B₁, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Polynomial.map_sub,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      Complex.coe_algebraMap]
    calc X ^ 3 - C (((1 : ℝ) * -1 + -1 * 1 + 1 * -1 : ℝ) : ℂ) * X -
          C (((1 : ℝ) * 1 * 1 + -1 * -1 * -1 : ℝ) : ℂ)
        = X * (X ^ 2 + C (3 : ℂ)) := by norm_num; simp only [map_ofNat]; ring
      _ = X * (X ^ 2 - (C ((Real.sqrt 3 : ℂ) * Complex.I)) ^ 2) := by rw [hCsq]; ring
      _ = (X - C 0) * (X - C ((Real.sqrt 3 : ℂ) * Complex.I)) *
            (X - C (-((Real.sqrt 3 : ℂ) * Complex.I))) := by simp only [map_zero, map_neg]; ring
  have hi₁ : inertia B₁ = (0, 0, 3) := by
    simp only [inertia_def, eigPosCount_def, eigNegCount_def, eigZeroReCount_def, he₁,
      Multiset.countP_cons, Multiset.countP_zero]; norm_num
  set q : ℝ[X] := X ^ 3 + C 4 * X - C 1
  have hB₂_char : B₂.charpoly = q := by
    rw [charpoly_fin_three_zeroDiag B₂ rfl rfl rfl]
    simp only [q, B₂, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; norm_num
  have hq0 : q.eval 0 < 0 := by simp [q]
  have hq1 : 0 < q.eval 1 := by simp [q]
  obtain ⟨r, ⟨hr0, _⟩, hr_root⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1)
    q.continuous.continuousOn ⟨hq0, hq1⟩
  have hreq : r ^ 3 + 4 * r - 1 = 0 := by simpa [q] using hr_root
  let d : ℝ := Real.sqrt (3 * r ^ 2 + 16)
  have hd_sq : d ^ 2 = 3 * r ^ 2 + 16 := Real.sq_sqrt (by positivity)
  let w₁ : ℂ := ⟨-r / 2, d / 2⟩
  let w₂ : ℂ := ⟨-r / 2, -d / 2⟩
  have hw_sum : w₁ + w₂ = (-r : ℂ) := Complex.ext (by simp [w₁, w₂]) (by simp [w₁, w₂]; ring)
  have hw_mul : w₁ * w₂ = ((r ^ 2 + 4 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, w₁, w₂]; nlinarith
    · simp only [Complex.mul_im, Complex.ofReal_im, w₁, w₂]; ring
  have he₂ : complexEigs B₂ = (r : ℂ) ::ₘ w₁ ::ₘ w₂ ::ₘ 0 := by
    refine complexEigs_of_factor3 ?_
    rw [hB₂_char]
    have hq_fac : q = (X - C r) * (X ^ 2 + C r * X + C (r ^ 2 + 4)) := by
      have h1 : (1 : ℝ) = r * (r ^ 2 + 4) := by linarith
      dsimp only [q]; rw [h1]; simp only [map_add, map_mul, map_pow]; ring
    have hquad : (X ^ 2 + C r * X + C (r ^ 2 + 4)).map (algebraMap ℝ ℂ) =
        (X - C w₁) * (X - C w₂) := by
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_C, Complex.coe_algebraMap]
      rw [← hw_mul, show C (r : ℂ) = -C (w₁ + w₂) by rw [hw_sum, map_neg, neg_neg], map_add,
        map_mul]; ring
    rw [hq_fac, Polynomial.map_mul, hquad]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Complex.coe_algebraMap]; ring
  have hi₂ : inertia B₂ = (1, 2, 0) := by
    simp only [inertia_def, eigPosCount_def, eigNegCount_def, eigZeroReCount_def, he₂,
      Multiset.countP_cons, Multiset.countP_zero, Complex.ofReal_re, w₁, w₂]
    have hneg : -r / 2 < 0 := by linarith
    simp [hr0, hneg, not_lt_of_gt hr0, not_lt_of_gt hneg, ne_of_gt hr0, ne_of_lt hneg]
  exact not_requiresUniqueInertia_of_pair hB₁ hB₂ (by rw [hi₁, hi₂]; decide)

end ExampleCycle3Skew

/-! ### 3. Examples L393–397 (`K_{1,3}`) and L504–508 (`K_{1,4}`): Symmetric Stars -/

section ExampleStars

private lemma star_props {n : ℕ} {P : Matrix (Fin (n + 2)) (Fin (n + 2)) SignType}
    (hP : ∀ i j : Fin (n + 2),
      P i j = if (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0) then 1 else 0) :
    IsSymmetricPattern P ∧ HasZeroDiag P ∧ IsTreePattern P ∧
      maxCompositeCycleLen P = 2 ∧ RequiresUniqueInertia P ∧
      (∀ B ∈ qualitativeClass P, B.rank = 2 ∧ eigZeroCount B = n ∧ inertia B = (1, 1, n)) := by
  have hsym : IsSymmetricPattern P := isSymmetricPattern_iff.2 fun i j ↦ by
    rw [hP j i, hP i j]; by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]
  have hzd : HasZeroDiag P := hasZeroDiag_iff.2 fun i ↦ by rw [hP i i]; simp
  have hadj_iff : ∀ u v : Fin (n + 2),
      (underlyingGraph P).Adj u v ↔ (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) := fun u v ↦ by
    rw [hsym.isCombinatoriallySymmetric.underlyingGraph_adj_iff, hP u v]
    constructor
    · rintro ⟨_, hne⟩
      split_ifs at hne with h
      · exact h
      · exact absurd rfl hne
    · rintro (⟨rfl, hv⟩ | ⟨rfl, hu⟩)
      · exact ⟨hv.symm, by simp [hv]⟩
      · exact ⟨hu, by simp [hu]⟩
  have hT : (underlyingGraph P).IsTree := by
    let G := underlyingGraph P
    have hconn : G.Connected := SimpleGraph.Connected.mk fun u v ↦ by
      have hto0 : ∀ x : Fin (n + 2), G.Reachable x 0 := fun x ↦ by
        by_cases hx : x = 0
        · subst hx; exact SimpleGraph.Reachable.refl 0
        · exact ⟨.cons ((hadj_iff x 0).2 (Or.inr ⟨rfl, hx⟩)) .nil⟩
      exact (hto0 u).trans (hto0 v).symm
    have hacyc : G.IsAcyclic := by
      intro u c hc
      have hlen : 3 ≤ c.length := hc.three_le_length
      match c with
      | .nil => simp at hlen
      | .cons _ .nil => simp at hlen
      | .cons _ (.cons _ .nil) => simp at hlen
      | .cons h1 (.cons h2 (.cons h3 p)) =>
        rename_i v1 v2 v3
        have hnodup : (v1 :: v2 :: v3 :: p.support.tail).Nodup := by
          simpa [SimpleGraph.Walk.support_cons] using hc.support_nodup
        have h1' := (hadj_iff u v1).1 h1
        have h2' := (hadj_iff v1 v2).1 h2
        have h3' := (hadj_iff v2 v3).1 h3
        rcases h1' with ⟨rfl, hv1⟩ | ⟨hv1, _⟩
        · have hv2 : v2 = 0 := by
            rcases h2' with ⟨h, _⟩ | ⟨h, _⟩
            · exact absurd h hv1
            · exact h
          have hv3 : v3 ≠ 0 := by
            rcases h3' with ⟨_, h⟩ | ⟨_, h⟩
            · exact h
            · exact absurd hv2 h
          have h0mem : (0 : Fin (n + 2)) ∈ p.support.tail := by
            cases p with
            | nil => exact absurd rfl hv3
            | cons _ q => simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
                          exact q.end_mem_support
          exact (List.nodup_cons.1 (List.nodup_cons.1 hnodup).2).1
            (List.mem_cons_of_mem v3 (hv2 ▸ h0mem))
        · subst hv1
          have hv2 : v2 ≠ 0 := by
            rcases h2' with ⟨_, h⟩ | ⟨_, h⟩
            · exact h
            · exact absurd rfl h
          have hv3 : v3 = 0 := by
            rcases h3' with ⟨h, _⟩ | ⟨h, _⟩
            · exact absurd h hv2
            · exact h
          exact (List.nodup_cons.1 hnodup).1 (List.mem_cons_of_mem v2 (hv3 ▸ List.mem_cons_self))
    exact ⟨hconn, hacyc⟩
  have ht : IsTreePattern P := isTreePattern_iff.2 ⟨hsym.isCombinatoriallySymmetric, hT⟩
  have hmax : maxCompositeCycleLen P = 2 := by
    apply le_antisymm
    · rw [maxCompositeCycleLen_le_iff]; intro S σ hcyc
      have hmap0 : ∀ x : S, x.1 ≠ 0 → (σ x).1 = 0 := fun x hx ↦ by
        have hne := isCompositeCycle_iff.1 hcyc x; rw [hP x.1 (σ x).1] at hne
        split_ifs at hne with h
        · rcases h with ⟨h0, _⟩ | ⟨h0, _⟩
          · exact absurd h0 hx
          · exact h0
        · exact absurd rfl hne
      have hcard_nz : (S.filter (· ≠ (0 : Fin (n + 2)))).card ≤ 1 := by
        rw [Finset.card_le_one]; intro a ha b hb
        have heq : σ ⟨a, (Finset.mem_filter.1 ha).1⟩ = σ ⟨b, (Finset.mem_filter.1 hb).1⟩ :=
          Subtype.ext ((hmap0 _ (Finset.mem_filter.1 ha).2).trans
            (hmap0 _ (Finset.mem_filter.1 hb).2).symm)
        exact congrArg Subtype.val (σ.injective heq)
      have hsplit := Finset.card_filter_add_card_filter_not (s := S) (p := (· ≠ (0 : Fin (n + 2))))
      have hcard_z : (S.filter (fun x ↦ ¬ x ≠ (0 : Fin (n + 2)))).card ≤ 1 := by
        rw [Finset.card_le_one]; intro a ha b hb
        have ha0 : a = 0 := by simpa using (Finset.mem_filter.1 ha).2
        have hb0 : b = 0 := by simpa using (Finset.mem_filter.1 hb).2
        exact ha0.trans hb0.symm
      omega
    · let S : Finset (Fin (n + 2)) := {0, 1}
      have h01 : (0 : Fin (n + 2)) ≠ 1 := fun h ↦ by have := congrArg Fin.val h; simp at this
      let σ : Equiv.Perm S := Equiv.swap ⟨0, Finset.mem_insert_self 0 {1}⟩
        ⟨1, Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)⟩
      have hcyc : IsCompositeCycle P S σ := isCompositeCycle_iff.2 fun x ↦ by
        rcases Finset.mem_insert.1 x.2 with hx | hx
        · rw [show x = ⟨0, Finset.mem_insert_self 0 {1}⟩ from Subtype.ext hx,
            Equiv.swap_apply_left, hP 0 1]; simp [h01.symm]
        · rw [show x = ⟨1, Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)⟩ from
            Subtype.ext (Finset.mem_singleton.1 hx), Equiv.swap_apply_right, hP 1 0]
          simp [h01.symm]
      have hle := card_le_maxCompositeCycleLen hcyc
      rw [Finset.card_pair h01] at hle; exact hle
  have hall_sign : ∀ (S : Finset (Fin (n + 2))) (σ : Equiv.Perm S),
      IsCompositeCycle P S σ → S.card = 2 → compositeCycleSign P S σ = -1 := by
    intro S σ hcyc hcard
    rw [compositeCycleSign_def]
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hcard
    let x : ({a, b} : Finset (Fin (n + 2))) := ⟨a, Finset.mem_insert_self a {b}⟩
    let y : ({a, b} : Finset (Fin (n + 2))) :=
      ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩
    have hxy : x ≠ y := fun h ↦ hab (congrArg Subtype.val h)
    have hnofix : ∀ z : ({a, b} : Finset (Fin (n + 2))), σ z ≠ z := fun z hz ↦ by
      have hne := isCompositeCycle_iff.1 hcyc z
      rw [hz, hasZeroDiag_iff.1 hzd z.1] at hne; exact hne rfl
    have hσ_eq : σ = Equiv.swap x y := by
      ext z
      have hz : z = x ∨ z = y := by
        rcases Finset.mem_insert.1 z.2 with h | h
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Subtype.ext (Finset.mem_singleton.1 h))
      have hσz : σ z = x ∨ σ z = y := by
        rcases Finset.mem_insert.1 (σ z).2 with h | h
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Subtype.ext (Finset.mem_singleton.1 h))
      rcases hz with rfl | rfl <;> rcases hσz with h | h
      · exact absurd h (hnofix x)
      · rw [h, Equiv.swap_apply_left]
      · rw [h, Equiv.swap_apply_right]
      · exact absurd h (hnofix y)
    have hsign_σ : Equiv.Perm.sign σ = -1 := by rw [hσ_eq, Equiv.Perm.sign_swap hxy]
    have hprod_one : ∏ z : ({a, b} : Finset (Fin (n + 2))), P z.1 (σ z).1 = 1 :=
      Finset.prod_eq_one fun z _ ↦ by
        have hne := isCompositeCycle_iff.1 hcyc z
        rw [hP z.1 (σ z).1] at hne ⊢
        split_ifs at hne ⊢
        · rfl
        · exact absurd rfl hne
    rw [hsign_σ, hprod_one]; decide
  have hHLW :=
    symmetricTree_requiresUniqueInertia_iff hsym hT (by omega : 1 ≤ maxCompositeCycleLen P)
  have hreq : RequiresUniqueInertia P := hHLW.1.2 fun S₁ S₂ σ₁ σ₂ h₁ h₂ hc₁ hc₂ ↦ by
    rw [hall_sign S₁ σ₁ h₁ (hc₁.trans hmax), hall_sign S₂ σ₂ h₂ (hc₂.trans hmax)]
  refine ⟨hsym, hzd, ht, hmax, hreq, fun B hB ↦ ?_⟩
  have hrank : B.rank = 2 := by rw [hHLW.2 hreq B hB, hmax]
  obtain ⟨-, hzre, hrank_eq⟩ := symmetricTree_spectral_and_rank hsym hT hB
  rw [Fintype.card_fin] at hrank_eq
  have hz_le : eigZeroCount B ≤ n + 2 := by
    have := eigZeroCount_add_eigPureImagNonzeroCount B
    have := eigPosCount_add_eigNegCount_add_eigZeroReCount B
    rw [Fintype.card_fin] at this; omega
  have hzc : eigZeroCount B = n := by omega
  have hpos_neg : eigPosCount B = eigNegCount B :=
    eigPosCount_eq_eigNegCount_of_neg_symm (ht.count_neg_complexEigs hzd hB)
  have htot := eigPosCount_add_eigNegCount_add_eigZeroReCount B
  rw [Fintype.card_fin] at htot
  refine ⟨hrank, hzc, ?_⟩
  simp only [inertia_def, Prod.mk.injEq]; exact ⟨by omega, by omega, by omega⟩

/-- The `4 × 4` symmetric star sign pattern `K_{1,3}` (Example L393–397). -/
def patternStar4 : Matrix (Fin 4) (Fin 4) SignType :=
  !![0, 1, 1, 1; 1, 0, 0, 0; 1, 0, 0, 0; 1, 0, 0, 0]

private lemma patternStar4_spec (i j : Fin 4) :
    patternStar4 i j = if (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0) then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> decide

/-- `patternStar4` is symmetric. -/
theorem isSymmetricPattern_patternStar4 : IsSymmetricPattern patternStar4 :=
  (star_props patternStar4_spec).1
/-- `patternStar4` has a zero diagonal. -/
theorem hasZeroDiag_patternStar4 : HasZeroDiag patternStar4 :=
  (star_props patternStar4_spec).2.1
/-- `patternStar4` is a tree sign pattern. -/
theorem isTreePattern_patternStar4 : IsTreePattern patternStar4 :=
  (star_props patternStar4_spec).2.2.1
/-- The maximum composite cycle length of `patternStar4` is `2`. -/
theorem maxCompositeCycleLen_patternStar4 : maxCompositeCycleLen patternStar4 = 2 :=
  (star_props patternStar4_spec).2.2.2.1
/-- `patternStar4` requires a unique inertia (via Hall–Li–Wang Theorem 4.5). -/
theorem requiresUniqueInertia_patternStar4 : RequiresUniqueInertia patternStar4 :=
  (star_props patternStar4_spec).2.2.2.2.1
/-- Every realization `B ∈ Q(patternStar4)` has inertia `(1, 1, 2)`. -/
theorem inertia_patternStar4 : ∀ B ∈ qualitativeClass patternStar4, inertia B = (1, 1, 2) :=
  fun B hB ↦ ((star_props patternStar4_spec).2.2.2.2.2 B hB).2.2
/-- `patternStar4` allows repeated zero eigenvalues (every realization has `eigZeroCount = 2`). -/
theorem allowsRepeatedZeroEig_patternStar4 : AllowsRepeatedZeroEig patternStar4 :=
  allowsRepeatedZeroEig_iff.2 ⟨canonicalRealization patternStar4, canonicalRealization_mem _, by
    have := ((star_props patternStar4_spec).2.2.2.2.2 _ (canonicalRealization_mem _)).2.1; omega⟩
/-- `patternStar4` allows repeated zero-real-part eigenvalues (breaking the converse of
Theorem `l3.3ne`). -/
theorem allowsRepeatedZeroReEig_patternStar4 : AllowsRepeatedZeroReEig patternStar4 := by
  obtain ⟨B, hB, hz⟩ := allowsRepeatedZeroEig_iff.1 allowsRepeatedZeroEig_patternStar4
  exact allowsRepeatedZeroReEig_iff.2 ⟨B, hB, 0, Complex.zero_re, by rwa [← eigZeroCount_def]⟩

/-- The `5 × 5` symmetric star sign pattern `K_{1,4}` (Example L504–508). -/
def patternStar5 : Matrix (Fin 5) (Fin 5) SignType :=
  !![0, 1, 1, 1, 1; 1, 0, 0, 0, 0; 1, 0, 0, 0, 0; 1, 0, 0, 0, 0; 1, 0, 0, 0, 0]

private lemma patternStar5_spec (i j : Fin 5) :
    patternStar5 i j = if (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0) then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> decide

/-- `patternStar5` is symmetric. -/
theorem isSymmetricPattern_patternStar5 : IsSymmetricPattern patternStar5 :=
  (star_props patternStar5_spec).1
/-- `patternStar5` has a zero diagonal. -/
theorem hasZeroDiag_patternStar5 : HasZeroDiag patternStar5 :=
  (star_props patternStar5_spec).2.1
/-- `patternStar5` is a tree sign pattern. -/
theorem isTreePattern_patternStar5 : IsTreePattern patternStar5 :=
  (star_props patternStar5_spec).2.2.1
/-- The maximum composite cycle length of `patternStar5` is `2`. -/
theorem maxCompositeCycleLen_patternStar5 : maxCompositeCycleLen patternStar5 = 2 :=
  (star_props patternStar5_spec).2.2.2.1
/-- `patternStar5` requires a unique inertia despite having odd order and repeated zero
eigenvalues (breaking Theorem `l3.1n` for general odd-order trees). -/
theorem requiresUniqueInertia_patternStar5 : RequiresUniqueInertia patternStar5 :=
  (star_props patternStar5_spec).2.2.2.2.1
/-- Every realization `B ∈ Q(patternStar5)` has inertia `(1, 1, 3)`. -/
theorem inertia_patternStar5 : ∀ B ∈ qualitativeClass patternStar5, inertia B = (1, 1, 3) :=
  fun B hB ↦ ((star_props patternStar5_spec).2.2.2.2.2 B hB).2.2
/-- `patternStar5` allows repeated zero eigenvalues (every realization has `eigZeroCount = 3`). -/
theorem allowsRepeatedZeroEig_patternStar5 : AllowsRepeatedZeroEig patternStar5 :=
  allowsRepeatedZeroEig_iff.2 ⟨canonicalRealization patternStar5, canonicalRealization_mem _, by
    have := ((star_props patternStar5_spec).2.2.2.2.2 _ (canonicalRealization_mem _)).2.1; omega⟩

end ExampleStars

/-! ### 4. Example `xxeg2.2` (L423–478): Converse of Lemma `xnl1` Fails -/

section ExampleCycle4SameSign

/-- The `4 × 4` cycle sign pattern of Example `xxeg2.2` whose length-`4` composite cycles all have
positive sign. -/
def patternCycle4SameSign : Matrix (Fin 4) (Fin 4) SignType :=
  !![0, 1, 0, 1; -1, 0, 1, 0; 0, 1, 0, -1; 1, 0, 1, 0]

/-- `patternCycle4SameSign` has a zero diagonal. -/
theorem hasZeroDiag_patternCycle4SameSign : HasZeroDiag patternCycle4SameSign :=
  hasZeroDiag_iff.2 fun i ↦ by fin_cases i <;> decide

/-- `patternCycle4SameSign` is combinatorially symmetric. -/
theorem isCombinatoriallySymmetric_patternCycle4SameSign :
    IsCombinatoriallySymmetric patternCycle4SameSign :=
  isCombinatoriallySymmetric_iff.2 fun i j ↦ by fin_cases i <;> fin_cases j <;> decide

/-- The maximum composite cycle length of `patternCycle4SameSign` is `4`. -/
theorem maxCompositeCycleLen_patternCycle4SameSign :
    maxCompositeCycleLen patternCycle4SameSign = 4 := by
  apply le_antisymm
  · exact (maxCompositeCycleLen_le_card patternCycle4SameSign).trans (by simp)
  · let σ : Equiv.Perm (Finset.univ : Finset (Fin 4)) :=
      Equiv.swap ⟨0, Finset.mem_univ _⟩ ⟨1, Finset.mem_univ _⟩ *
        Equiv.swap ⟨2, Finset.mem_univ _⟩ ⟨3, Finset.mem_univ _⟩
    have hcyc : IsCompositeCycle patternCycle4SameSign Finset.univ σ :=
      isCompositeCycle_iff.2 fun ⟨i, _⟩ ↦ by
        fin_cases i <;> simp [σ, Equiv.swap_apply_def, patternCycle4SameSign]
    simpa using card_le_maxCompositeCycleLen hcyc

private lemma eval_inertia_of_eigs4 {B : Matrix (Fin 4) (Fin 4) ℝ} {z₁ z₂ z₃ z₄ : ℂ}
    (h : B.charpoly.map (algebraMap ℝ ℂ) =
      (X - C z₁) * (X - C z₂) * (X - C z₃) * (X - C z₄)) :
    complexEigs B = z₁ ::ₘ z₂ ::ₘ z₃ ::ₘ z₄ ::ₘ 0 :=
  complexEigs_of_factor4 h

/-- Every composite cycle of length `4` in `patternCycle4SameSign` has sign `+1`. -/
theorem compositeCycleSign_patternCycle4SameSign :
    ∀ (S : Finset (Fin 4)) (σ : Equiv.Perm S),
      IsCompositeCycle patternCycle4SameSign S σ → S.card = 4 →
      compositeCycleSign patternCycle4SameSign S σ = 1 := by
  intro S σ hcyc hcard
  have hS : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hcard)
  subst hS
  let e : (Finset.univ : Finset (Fin 4)) ≃ Fin 4 :=
    { toFun := Subtype.val, invFun := fun i ↦ ⟨i, Finset.mem_univ i⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let τ : Equiv.Perm (Fin 4) := e.symm.trans (σ.trans e)
  have hτ_cyc : ∀ i : Fin 4, patternCycle4SameSign i (τ i) ≠ 0 := fun i ↦
    isCompositeCycle_iff.1 hcyc ⟨i, Finset.mem_univ i⟩
  have hsign_eq : Equiv.Perm.sign σ = Equiv.Perm.sign τ :=
    (Equiv.Perm.sign_permCongr e σ).symm
  have hprod_eq : (∏ x : (Finset.univ : Finset (Fin 4)), patternCycle4SameSign x.1 (σ x).1) =
      ∏ i : Fin 4, patternCycle4SameSign i (τ i) := by
    rw [← Equiv.prod_comp e.symm]; rfl
  rw [compositeCycleSign_def, hsign_eq, hprod_eq]
  have hτ0 : τ 0 = 1 ∨ τ 0 = 3 := by
    have h := hτ_cyc 0; generalize τ 0 = j at h ⊢; fin_cases j <;> simp_all [patternCycle4SameSign]
  have hτ1 : τ 1 = 0 ∨ τ 1 = 2 := by
    have h := hτ_cyc 1; generalize τ 1 = j at h ⊢; fin_cases j <;> simp_all [patternCycle4SameSign]
  have hτ2 : τ 2 = 1 ∨ τ 2 = 3 := by
    have h := hτ_cyc 2; generalize τ 2 = j at h ⊢; fin_cases j <;> simp_all [patternCycle4SameSign]
  have hτ3 : τ 3 = 0 ∨ τ 3 = 2 := by
    have h := hτ_cyc 3; generalize τ 3 = j at h ⊢; fin_cases j <;> simp_all [patternCycle4SameSign]
  have hperm_eq : ∀ ρ : Equiv.Perm (Fin 4),
      τ 0 = ρ 0 → τ 1 = ρ 1 → τ 2 = ρ 2 → τ 3 = ρ 3 → τ = ρ := fun ρ h0 h1 h2 h3 ↦ by
    ext i; fin_cases i
    · exact congrArg Fin.val h0
    · exact congrArg Fin.val h1
    · exact congrArg Fin.val h2
    · exact congrArg Fin.val h3
  rcases hτ0 with h0 | h0 <;> rcases hτ2 with h2 | h2
  · exact absurd (τ.injective (h0.trans h2.symm)) (by decide)
  · rcases hτ1 with h1 | h1 <;> rcases hτ3 with h3 | h3
    · exact absurd (τ.injective (h1.trans h3.symm)) (by decide)
    · have hτ : τ = Equiv.swap 0 1 * Equiv.swap 2 3 :=
        hperm_eq _ h0 h1 h2 h3
      rw [hτ, map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1),
        Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3), Fin.prod_univ_four]; decide
    · have hτ : τ = Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 :=
        hperm_eq _ h0 h1 h2 h3
      rw [hτ, map_mul, map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1),
        Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2),
        Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3), Fin.prod_univ_four]; decide
    · exact absurd (τ.injective (h1.trans h3.symm)) (by decide)
  · rcases hτ1 with h1 | h1 <;> rcases hτ3 with h3 | h3
    · exact absurd (τ.injective (h1.trans h3.symm)) (by decide)
    · have hτ : τ = Equiv.swap 0 3 * Equiv.swap 3 2 * Equiv.swap 2 1 :=
        hperm_eq _ h0 h1 h2 h3
      rw [hτ, map_mul, map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 3),
        Equiv.Perm.sign_swap (by decide : (3 : Fin 4) ≠ 2),
        Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 1), Fin.prod_univ_four]; decide
    · have hτ : τ = Equiv.swap 0 3 * Equiv.swap 1 2 :=
        hperm_eq _ h0 h1 h2 h3
      rw [hτ, map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 3),
        Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2), Fin.prod_univ_four]; decide
    · exact absurd (τ.injective (h1.trans h3.symm)) (by decide)
  · exact absurd (τ.injective (h0.trans h2.symm)) (by decide)

/-- `patternCycle4SameSign` does not require a unique inertia: realizations with inertias
`(2, 2, 0)` and `(0, 0, 4)` both belong to `Q(patternCycle4SameSign)`. -/
theorem not_requiresUniqueInertia_patternCycle4SameSign :
    ¬ RequiresUniqueInertia patternCycle4SameSign := by
  let B₁ : Matrix (Fin 4) (Fin 4) ℝ := !![0, 1, 0, 1; -1, 0, 1, 0; 0, 1, 0, -1; 1, 0, 1, 0]
  let B₂ : Matrix (Fin 4) (Fin 4) ℝ := !![0, 11, 0, 1; -1, 0, 1, 0; 0, 1, 0, -1; 1, 0, 1, 0]
  have hB₁ : B₁ ∈ qualitativeClass patternCycle4SameSign := mem_qualitativeClass_iff.2 fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [B₁, patternCycle4SameSign]
  have hB₂ : B₂ ∈ qualitativeClass patternCycle4SameSign := mem_qualitativeClass_iff.2 fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [B₂, patternCycle4SameSign]
  have hI2 : (C Complex.I : ℂ[X]) ^ 2 = -1 := by rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have he₁ : complexEigs B₁ =
      (1 + Complex.I) ::ₘ (1 - Complex.I) ::ₘ (-1 - Complex.I) ::ₘ (-1 + Complex.I) ::ₘ 0 := by
    refine eval_inertia_of_eigs4 ?_
    rw [charpoly_cycle4 B₁ rfl rfl rfl rfl rfl rfl rfl rfl]
    have hfac1 : (X - C (1 + Complex.I)) * (X - C (1 - Complex.I)) = X ^ 2 - 2 * X + 2 := by
      simp only [map_add, map_sub, map_one]; linear_combination -hI2
    have hfac2 : (X - C (-1 - Complex.I)) * (X - C (-1 + Complex.I)) = X ^ 2 + 2 * X + 2 := by
      simp only [map_add, map_sub, map_neg, map_one]; linear_combination -hI2
    have hchar : (X ^ 4 - C ((1 : ℝ) * -1 + 1 * 1 + 1 * 1 + -1 * 1) * X ^ 2 +
        C ((1 : ℝ) * -1 * -1 * 1 + 1 * 1 * 1 * 1 - 1 * 1 * -1 * 1 - 1 * 1 * 1 * -1)).map
          (algebraMap ℝ ℂ) = X ^ 4 + 4 := by
      simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C, Complex.coe_algebraMap]; norm_num [map_ofNat]
    rw [show B₁ 0 1 = 1 from rfl, show B₁ 1 0 = -1 from rfl, show B₁ 0 3 = 1 from rfl,
      show B₁ 3 0 = 1 from rfl, show B₁ 1 2 = 1 from rfl, show B₁ 2 1 = 1 from rfl,
      show B₁ 2 3 = -1 from rfl, show B₁ 3 2 = 1 from rfl, hchar,
      mul_assoc ((X - C (1 + Complex.I)) * (X - C (1 - Complex.I))), hfac1, hfac2]; ring
  have hi₁ : inertia B₁ = (2, 2, 0) := by
    simp only [inertia_def, eigPosCount_def, eigNegCount_def, eigZeroReCount_def, he₁,
      Multiset.countP_cons, Multiset.countP_zero]; norm_num
  have he₂ : complexEigs B₂ =
      (2 * Complex.I) ::ₘ (-(2 * Complex.I)) ::ₘ
        ((Real.sqrt 6 : ℂ) * Complex.I) ::ₘ -((Real.sqrt 6 : ℂ) * Complex.I) ::ₘ 0 := by
    refine eval_inertia_of_eigs4 ?_
    rw [charpoly_cycle4 B₂ rfl rfl rfl rfl rfl rfl rfl rfl]
    have hs6 : (C (Real.sqrt 6 : ℂ)) ^ 2 = 6 := by
      rw [← map_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
      norm_num [map_ofNat]
    have hfac1 : (X - C (2 * Complex.I)) * (X - C (-(2 * Complex.I))) = X ^ 2 + 4 := by
      simp only [map_neg, map_mul, map_ofNat]; linear_combination -4 * hI2
    have hfac2 : (X - C ((Real.sqrt 6 : ℂ) * Complex.I)) *
        (X - C (-((Real.sqrt 6 : ℂ) * Complex.I))) = X ^ 2 + 6 := by
      simp only [map_neg, map_mul]; linear_combination -C (Real.sqrt 6 : ℂ) ^ 2 * hI2 + hs6
    have hchar : (X ^ 4 - C ((11 : ℝ) * -1 + 1 * 1 + 1 * 1 + -1 * 1) * X ^ 2 +
        C ((11 : ℝ) * -1 * -1 * 1 + 1 * 1 * 1 * 1 - 11 * 1 * -1 * 1 - 1 * 1 * 1 * -1)).map
          (algebraMap ℝ ℂ) = X ^ 4 + 10 * X ^ 2 + 24 := by
      simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C, Complex.coe_algebraMap]; norm_num [map_ofNat]
    rw [show B₂ 0 1 = 11 from rfl, show B₂ 1 0 = -1 from rfl, show B₂ 0 3 = 1 from rfl,
      show B₂ 3 0 = 1 from rfl, show B₂ 1 2 = 1 from rfl, show B₂ 2 1 = 1 from rfl,
      show B₂ 2 3 = -1 from rfl, show B₂ 3 2 = 1 from rfl, hchar,
      mul_assoc ((X - C (2 * Complex.I)) * (X - C (-(2 * Complex.I)))), hfac1, hfac2]; ring
  have hi₂ : inertia B₂ = (0, 0, 4) := by
    simp only [inertia_def, eigPosCount_def, eigNegCount_def, eigZeroReCount_def, he₂,
      Multiset.countP_cons, Multiset.countP_zero]; norm_num
  exact not_requiresUniqueInertia_of_pair hB₁ hB₂ (by rw [hi₁, hi₂]; decide)

end ExampleCycle4SameSign

/-! ### 5. Example L490–499: Converse of Theorem `l3.1n` Fails -/

section ExampleTridiag4NonZero

/-- The `4 × 4` sign-nonsingular irreducible tridiagonal sign pattern of Example L490–499. -/
def patternTridiag4NonZero : Matrix (Fin 4) (Fin 4) SignType :=
  !![0, -1, 0, 0; 1, 0, 1, 0; 0, 1, 0, -1; 0, 0, 1, 0]

/-- `patternTridiag4NonZero` is irreducible tridiagonal. -/
theorem isIrreducibleTridiagonal_patternTridiag4NonZero :
    IsIrreducibleTridiagonal patternTridiag4NonZero :=
  isIrreducibleTridiagonal_iff.2 ⟨fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [patternTridiag4NonZero],
    fun i hi ↦ by
      match i with
      | 0 => exact ⟨by simp [patternTridiag4NonZero], by simp [patternTridiag4NonZero]⟩
      | 1 => exact ⟨by simp [patternTridiag4NonZero], by simp [patternTridiag4NonZero]⟩
      | 2 => exact ⟨by simp [patternTridiag4NonZero], by simp [patternTridiag4NonZero]⟩
      | _ + 3 => omega⟩

/-- `patternTridiag4NonZero` has a zero diagonal. -/
theorem hasZeroDiag_patternTridiag4NonZero : HasZeroDiag patternTridiag4NonZero :=
  hasZeroDiag_iff.2 fun i ↦ by fin_cases i <;> decide

private lemma eval_zero_charpoly_fin4 (B : Matrix (Fin 4) (Fin 4) ℝ) :
    B.charpoly.eval 0 = B.det := by
  rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  have hmat : (Polynomial.evalRingHom (0 : ℝ)).mapMatrix B.charmatrix = -B := by
    ext i j; by_cases h : i = j
    · subst h; simp [Matrix.charmatrix_apply_eq]
    · simp [Matrix.charmatrix_apply_ne B i j h]
  rw [hmat, Matrix.det_neg, Fintype.card_fin]; norm_num

/-- `patternTridiag4NonZero` is sign nonsingular (`det B = (B 0 1 * B 1 0) * (B 2 3 * B 3 2) > 0`
for every `B ∈ Q(patternTridiag4NonZero)`). -/
theorem isSignNonsingular_patternTridiag4NonZero : IsSignNonsingular patternTridiag4NonZero := by
  rw [isSignNonsingular_iff]
  intro B hB
  have htrid : B.IsTridiagonal := fun i j hij ↦
    (eq_zero_iff_of_mem_qualitativeClass hB i j).2
      ((isIrreducibleTridiagonal_iff.1 isIrreducibleTridiagonal_patternTridiag4NonZero).1 i j hij)
  have hzd : ∀ i : Fin 4, B i i = 0 := fun i ↦
    (eq_zero_iff_of_mem_qualitativeClass hB i i).2
      (hasZeroDiag_iff.1 hasZeroDiag_patternTridiag4NonZero i)
  let w : ℕ → ℝ := fun k ↦
    if hk : k + 1 < 4 then B ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ *
      B ⟨k + 1, hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩ else 0
  have hchar : B.charpoly = tridiagCharpolyRec w 4 :=
    charpoly_eq_tridiagCharpolyRec htrid hzd w fun k hk ↦ by simp [w, hk]
  have hdet : B.det = w 0 * w 2 := by
    rw [← eval_zero_charpoly_fin4 B, hchar, tridiagCharpolyRec_four]
    simp only [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C]; ring
  have h01 : B 0 1 < 0 := (neg_iff_of_mem_qualitativeClass hB 0 1).2 (by decide)
  have h10 : 0 < B 1 0 := (pos_iff_of_mem_qualitativeClass hB 1 0).2 (by decide)
  have h23 : B 2 3 < 0 := (neg_iff_of_mem_qualitativeClass hB 2 3).2 (by decide)
  have h32 : 0 < B 3 2 := (pos_iff_of_mem_qualitativeClass hB 3 2).2 (by decide)
  have hw0 : w 0 < 0 := by dsimp [w]; nlinarith
  have hw2 : w 2 < 0 := by dsimp [w]; nlinarith
  rw [hdet]; exact ne_of_gt (mul_pos_of_neg_of_neg hw0 hw2)

/-- `patternTridiag4NonZero` does not allow repeated zero eigenvalues (it allows no zero
eigenvalues at all). -/
theorem not_allowsRepeatedZeroEig_patternTridiag4NonZero :
    ¬ AllowsRepeatedZeroEig patternTridiag4NonZero := by
  rw [allowsRepeatedZeroEig_iff]
  rintro ⟨B, hB, hz⟩
  have hdet_ne : B.det ≠ 0 := isSignNonsingular_iff.1 isSignNonsingular_patternTridiag4NonZero B hB
  have h0_mem : (0 : ℂ) ∈ complexEigs B := Multiset.count_pos.1 (by rw [← eigZeroCount_def]; omega)
  rw [complexEigs_def, Polynomial.mem_roots
    ((Matrix.charpoly_monic B).map (algebraMap ℝ ℂ)).ne_zero, Polynomial.IsRoot.def,
    ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map,
    Polynomial.coeff_zero_eq_eval_zero, eval_zero_charpoly_fin4] at h0_mem
  exact hdet_ne (Complex.ofReal_eq_zero.1 h0_mem)

/-- `patternTridiag4NonZero` does not require a unique inertia: realizations with inertias
`(2, 2, 0)` and `(0, 0, 4)` both belong to `Q(patternTridiag4NonZero)`. -/
theorem not_requiresUniqueInertia_patternTridiag4NonZero :
    ¬ RequiresUniqueInertia patternTridiag4NonZero := by
  let B₁ : Matrix (Fin 4) (Fin 4) ℝ := !![0, -1, 0, 0; 1, 0, 1, 0; 0, 4, 0, -1; 0, 0, 1, 0]
  let B₂ : Matrix (Fin 4) (Fin 4) ℝ := !![0, -1, 0, 0; 8, 0, 1, 0; 0, 2, 0, -1; 0, 0, 2, 0]
  have hB₁ : B₁ ∈ qualitativeClass patternTridiag4NonZero :=
    mem_qualitativeClass_iff.2 fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [B₁, patternTridiag4NonZero]
  have hB₂ : B₂ ∈ qualitativeClass patternTridiag4NonZero :=
    mem_qualitativeClass_iff.2 fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [B₂, patternTridiag4NonZero]
  have he₁ : complexEigs B₁ = (1 : ℂ) ::ₘ (1 : ℂ) ::ₘ (-1 : ℂ) ::ₘ (-1 : ℂ) ::ₘ 0 := by
    refine complexEigs_of_factor4 ?_
    have htrid : B₁.IsTridiagonal := fun i j hij ↦
      (eq_zero_iff_of_mem_qualitativeClass hB₁ i j).2
        ((isIrreducibleTridiagonal_iff.1 isIrreducibleTridiagonal_patternTridiag4NonZero).1 i j hij)
    have hchar := charpoly_eq_tridiagCharpolyRec htrid (fun i ↦ by fin_cases i <;> rfl)
      (fun k ↦ match k with | 0 => -1 | 1 => 4 | 2 => -1 | _ => 0)
      (fun k hk ↦ by
        match k, hk with
        | 0, _ => norm_num [B₁]
        | 1, _ => norm_num [B₁]
        | 2, _ => norm_num [B₁]
        | _ + 3, hk => omega)
    rw [hchar, tridiagCharpolyRec_four]
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.C_comp, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, Complex.coe_algebraMap]
    norm_num [map_ofNat]; ring
  have hi₁ : inertia B₁ = (2, 2, 0) := by
    simp only [inertia_def, eigPosCount_def, eigNegCount_def, eigZeroReCount_def, he₁,
      Multiset.countP_cons, Multiset.countP_zero]; norm_num
  have he₂ : complexEigs B₂ =
      (2 * Complex.I) ::ₘ (2 * Complex.I) ::ₘ (-(2 * Complex.I)) ::ₘ (-(2 * Complex.I)) ::ₘ 0 := by
    refine complexEigs_of_factor4 ?_
    have htrid : B₂.IsTridiagonal := fun i j hij ↦
      (eq_zero_iff_of_mem_qualitativeClass hB₂ i j).2
        ((isIrreducibleTridiagonal_iff.1 isIrreducibleTridiagonal_patternTridiag4NonZero).1 i j hij)
    have hchar := charpoly_eq_tridiagCharpolyRec htrid (fun i ↦ by fin_cases i <;> rfl)
      (fun k ↦ match k with | 0 => -8 | 1 => 2 | 2 => -2 | _ => 0)
      (fun k hk ↦ by
        match k, hk with
        | 0, _ => norm_num [B₂]
        | 1, _ => norm_num [B₂]
        | 2, _ => norm_num [B₂]
        | _ + 3, hk => omega)
    have hI2 : (C Complex.I : ℂ[X]) ^ 2 = -1 := by rw [← map_pow, Complex.I_sq, map_neg, map_one]
    have hfac : (X - C (2 * Complex.I)) * (X - C (-(2 * Complex.I))) = X ^ 2 + 4 := by
      simp only [map_neg, map_mul, map_ofNat]; linear_combination -4 * hI2
    have hsub : (X ^ 2 + C (-((-8 + 2 + -2 : ℝ))) * X + C ((-8 : ℝ) * -2)).comp (X ^ 2) =
        (X ^ 2 + 4) ^ 2 := by
      simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp,
        Polynomial.C_comp]; norm_num [map_ofNat]; ring
    have hmap : B₂.charpoly.map (algebraMap ℝ ℂ) =
        ((X ^ 2 + 4 : ℝ[X]) ^ 2).map (algebraMap ℝ ℂ) := by
      rw [hchar, tridiagCharpolyRec_four]; exact congrArg (Polynomial.map (algebraMap ℝ ℂ)) hsub
    rw [hmap, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_ofNat, ← hfac]; ring
  have hi₂ : inertia B₂ = (0, 0, 4) := by
    simp only [inertia_def, eigPosCount_def, eigNegCount_def, eigZeroReCount_def, he₂,
      Multiset.countP_cons, Multiset.countP_zero]; norm_num
  exact not_requiresUniqueInertia_of_pair hB₁ hB₂ (by rw [hi₁, hi₂]; decide)

end ExampleTridiag4NonZero

/-! ### 6. Example `X.1` (L741–843): 6-Vertex Tree Whose Negated Pattern Requires Unique Inertia -/

section ExampleTreeX1

/-- The `6 × 6` tree sign pattern of Example Fig. `X.1` (L741–843). -/
def patternTreeX1 : Matrix (Fin 6) (Fin 6) SignType :=
  !![0, -1, 0, 0, 0, 0;
     1, 0, 1, 0, 0, 0;
     0, 1, 0, 1, 0, 1;
     0, 0, 1, 0, -1, 0;
     0, 0, 0, 1, 0, 0;
     0, 0, 1, 0, 0, 0]

/-- `patternTreeX1` has a zero diagonal. -/
theorem hasZeroDiag_patternTreeX1 : HasZeroDiag patternTreeX1 :=
  hasZeroDiag_iff.2 fun i ↦ by fin_cases i <;> decide

/-- `patternTreeX1` is a tree sign pattern. -/
theorem isTreePattern_patternTreeX1 : IsTreePattern patternTreeX1 := by
  classical
  refine isTreePattern_iff.2 ⟨isCombinatoriallySymmetric_iff.2 fun i j ↦ by
    fin_cases i <;> fin_cases j <;> decide, ?_⟩
  let G := underlyingGraph patternTreeX1
  refine isTree_of_connected_and_edgeFinset_card ?_ ?_
  · refine SimpleGraph.Connected.mk fun u v ↦ ?_
    have h01 : G.Adj 0 1 := (underlyingGraph_adj_iff _ _ _).2 (by decide)
    have h12 : G.Adj 1 2 := (underlyingGraph_adj_iff _ _ _).2 (by decide)
    have h32 : G.Adj 3 2 := (underlyingGraph_adj_iff _ _ _).2 (by decide)
    have h43 : G.Adj 4 3 := (underlyingGraph_adj_iff _ _ _).2 (by decide)
    have h52 : G.Adj 5 2 := (underlyingGraph_adj_iff _ _ _).2 (by decide)
    have hto2 : ∀ x : Fin 6, G.Reachable x 2 := fun x ↦ by
      fin_cases x
      · exact ⟨.cons h01 (.cons h12 .nil)⟩
      · exact ⟨.cons h12 .nil⟩
      · exact SimpleGraph.Reachable.refl 2
      · exact ⟨.cons h32 .nil⟩
      · exact ⟨.cons h43 (.cons h32 .nil)⟩
      · exact ⟨.cons h52 .nil⟩
    exact (hto2 u).trans (hto2 v).symm
  · have hedge : G.edgeFinset =
        ({s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(2, 5)} : Finset (Sym2 (Fin 6))) := by
      ext e; induction e using Sym2.ind with
      | _ u v =>
        simp only [G, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          underlyingGraph_adj_iff, Finset.mem_insert, Finset.mem_singleton]
        fin_cases u <;> fin_cases v <;> decide
    rw [hedge]; decide

private lemma charpoly_patternTreeX1 {B : Matrix (Fin 6) (Fin 6) ℝ}
    (hB : B ∈ qualitativeClass patternTreeX1) :
    let a : ℝ := -(B 0 1 * B 1 0)
    let b : ℝ := B 1 2 * B 2 1
    let c : ℝ := B 2 3 * B 3 2
    let d : ℝ := -(B 3 4 * B 4 3)
    let e : ℝ := B 2 5 * B 5 2
    B.charpoly =
      (X ^ 3 + C (a - b - c + d - e) * X ^ 2 +
        C (-a * c + a * d - b * d - e * a - e * d) * X + C (-e * a * d)).comp (X ^ 2) := by
  intro a b c d e
  have hzero : ∀ i j : Fin 6, patternTreeX1 i j = 0 → B i j = 0 := fun i j hij ↦
    (eq_zero_iff_of_mem_qualitativeClass hB i j).2 hij
  rw [Matrix.charpoly, Matrix.det_succ_row B.charmatrix 5]
  have hsum5 : ∑ j : Fin 6, (-1 : ℝ[X]) ^ ((5 : Fin 6).val + j.val) * B.charmatrix 5 j *
        (B.charmatrix.submatrix (5 : Fin 6).succAbove j.succAbove).det =
      (-1 : ℝ[X]) ^ (5 + 2) * B.charmatrix 5 2 *
        (B.charmatrix.submatrix (5 : Fin 6).succAbove (2 : Fin 6).succAbove).det +
      (-1 : ℝ[X]) ^ (5 + 5) * B.charmatrix 5 5 *
        (B.charmatrix.submatrix (5 : Fin 6).succAbove (5 : Fin 6).succAbove).det := by
    rw [Fin.sum_univ_six]
    have hc0 : B.charmatrix 5 0 = 0 := by
      rw [Matrix.charmatrix_apply_ne B 5 0 (by decide), hzero 5 0 (by decide), map_zero, neg_zero]
    have hc1 : B.charmatrix 5 1 = 0 := by
      rw [Matrix.charmatrix_apply_ne B 5 1 (by decide), hzero 5 1 (by decide), map_zero, neg_zero]
    have hc3 : B.charmatrix 5 3 = 0 := by
      rw [Matrix.charmatrix_apply_ne B 5 3 (by decide), hzero 5 3 (by decide), map_zero, neg_zero]
    have hc4 : B.charmatrix 5 4 = 0 := by
      rw [Matrix.charmatrix_apply_ne B 5 4 (by decide), hzero 5 4 (by decide), map_zero, neg_zero]
    rw [hc0, hc1, hc3, hc4]; simp
  rw [hsum5]
  have hsub5 : B.charmatrix.submatrix (5 : Fin 6).succAbove (5 : Fin 6).succAbove =
      (B.submatrix Fin.castSucc Fin.castSucc).charmatrix := by
    ext i j
    have hs : ∀ k : Fin 5, (5 : Fin 6).succAbove k = k.castSucc := fun k ↦ by
      fin_cases k <;> decide
    simp only [Matrix.submatrix_apply, hs]
    by_cases h : i = j
    · subst h; simp [Matrix.charmatrix_apply_eq]
    · have h' : i.castSucc ≠ j.castSucc := fun heq ↦ h (Fin.castSucc_inj.mp heq)
      simp [Matrix.charmatrix_apply_ne _ _ _ h, Matrix.charmatrix_apply_ne _ _ _ h']
  have hdet5 : (B.charmatrix.submatrix (5 : Fin 6).succAbove (5 : Fin 6).succAbove).det =
      tridiagCharpolyRec
        (fun k ↦ match k with | 0 => -a | 1 => b | 2 => c | 3 => -d | _ => 0) 5 := by
    rw [hsub5]
    exact charpoly_eq_tridiagCharpolyRec
      (fun i j hij ↦ hzero i.castSucc j.castSucc
        (by fin_cases i <;> fin_cases j <;> simp_all [patternTreeX1]))
      (fun i ↦ hzero i.castSucc i.castSucc (by fin_cases i <;> decide))
      (fun k ↦ match k with | 0 => -a | 1 => b | 2 => c | 3 => -d | _ => 0)
      (fun k hk ↦ by
        match k, hk with
        | 0, _ => simp [a]
        | 1, _ => simp [b]
        | 2, _ => simp [c]
        | 3, _ => simp [d]
        | _ + 4, hk => omega)
  set M5 : Matrix (Fin 5) (Fin 5) ℝ[X] :=
    B.charmatrix.submatrix (5 : Fin 6).succAbove (2 : Fin 6).succAbove
  have hM5 : M5.det = (-1 : ℝ[X]) ^ (2 + 4) * (-C (B 2 5)) *
      ((X ^ 2 + C a) * (X ^ 2 + C d)) := by
    rw [Matrix.det_succ_column M5 4, Fin.sum_univ_five]
    have hm_zero : ∀ r : Fin 5, r ≠ 2 → M5 r 4 = 0 := fun r hr ↦ by
      fin_cases r
      · exact (by change B.charmatrix 0 5 = 0; rw [Matrix.charmatrix_apply_ne B 0 5 (by decide),
          hzero 0 5 (by decide), map_zero, neg_zero])
      · exact (by change B.charmatrix 1 5 = 0; rw [Matrix.charmatrix_apply_ne B 1 5 (by decide),
          hzero 1 5 (by decide), map_zero, neg_zero])
      · exact absurd rfl hr
      · exact (by change B.charmatrix 3 5 = 0; rw [Matrix.charmatrix_apply_ne B 3 5 (by decide),
          hzero 3 5 (by decide), map_zero, neg_zero])
      · exact (by change B.charmatrix 4 5 = 0; rw [Matrix.charmatrix_apply_ne B 4 5 (by decide),
          hzero 4 5 (by decide), map_zero, neg_zero])
    have hm2 : M5 2 4 = -C (B 2 5) := Matrix.charmatrix_apply_ne B 2 5 (by decide)
    have hM4 : (M5.submatrix (2 : Fin 5).succAbove (4 : Fin 5).succAbove).det =
        (X ^ 2 + C a) * (X ^ 2 + C d) := by
      set M4 : Matrix (Fin 4) (Fin 4) ℝ[X] :=
        M5.submatrix (2 : Fin 5).succAbove (4 : Fin 5).succAbove
      have hM4_val : M4 =
          !![X, -C (B 0 1), 0, 0;
             -C (B 1 0), X, 0, 0;
             0, 0, X, -C (B 3 4);
             0, 0, -C (B 4 3), X] := by
        have hidx : ∀ (i : Fin 4),
            (5 : Fin 6).succAbove ((2 : Fin 5).succAbove i) = ![0, 1, 3, 4] i ∧
            (2 : Fin 6).succAbove ((4 : Fin 5).succAbove i) = ![0, 1, 3, 4] i := fun i ↦ by
          fin_cases i <;> decide
        ext i j
        have hlhs : M4 i j = B.charmatrix ((5 : Fin 6).succAbove ((2 : Fin 5).succAbove i))
            ((2 : Fin 6).succAbove ((4 : Fin 5).succAbove j)) := rfl
        rw [hlhs, (hidx i).1, (hidx j).2]
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.charmatrix, RingHom.mapMatrix_apply, hzero, patternTreeX1]
      rw [hM4_val, Matrix.det_succ_row_zero, Fin.sum_univ_four]
      simp only [Matrix.submatrix_apply, Matrix.det_fin_three, Fin.succAbove, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      have ha' : -(B 0 1 * B 1 0) = a := rfl
      have hd' : -(B 3 4 * B 4 3) = d := rfl
      simp only [← ha', ← hd', map_neg, map_mul]; norm_num [Fin.lt_def]; ring
    simp only [hm_zero 0 (by decide), hm_zero 1 (by decide), hm_zero 3 (by decide),
      hm_zero 4 (by decide), hm2, mul_zero, zero_mul, add_zero, zero_add]
    rw [hM4]; rfl
  have hc52 : B.charmatrix 5 2 = -C (B 5 2) := Matrix.charmatrix_apply_ne B 5 2 (by decide)
  have hc55 : B.charmatrix 5 5 = X := by
    rw [Matrix.charmatrix_apply_eq, hzero 5 5 (by decide), map_zero, sub_zero]
  rw [hdet5, hM5, hc52, hc55]
  let w : ℕ → ℝ := fun k ↦ match k with | 0 => -a | 1 => b | 2 => c | 3 => -d | _ => 0
  have hrec2 : tridiagCharpolyRec w 2 = X ^ 2 + C a := by
    rw [tridiagCharpolyRec_succ_succ, tridiagCharpolyRec_one, tridiagCharpolyRec_zero]
    simp only [w, map_neg]; ring
  have hrec3 : tridiagCharpolyRec w 3 = X * (X ^ 2 + C a) - C b * X := by
    rw [tridiagCharpolyRec_succ_succ, hrec2, tridiagCharpolyRec_one]; rfl
  have hrec4 : tridiagCharpolyRec w 4 =
      X * (X * (X ^ 2 + C a) - C b * X) - C c * (X ^ 2 + C a) := by
    rw [tridiagCharpolyRec_succ_succ, hrec3, hrec2]; rfl
  have hrec5 : tridiagCharpolyRec w 5 =
      X ^ 5 + C (a - b - c + d) * X ^ 3 + C (-a * c + a * d - b * d) * X := by
    rw [tridiagCharpolyRec_succ_succ, hrec4, hrec3]
    change X * (X * (X * (X ^ 2 + C a) - C b * X) - C c * (X ^ 2 + C a)) -
        C (-d) * (X * (X ^ 2 + C a) - C b * X) = _
    simp only [map_add, map_sub, map_mul, map_neg]; ring
  change _ = _
  rw [hrec5]
  have heC : C (B 5 2) * C (B 2 5) = C e := by rw [← map_mul, mul_comm]
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.C_comp]
  simp only [map_add, map_sub, map_mul, map_neg]
  linear_combination -((X ^ 2 + C a) * (X ^ 2 + C d)) * heC

private lemma complex_quad_roots {u v : ℝ} :
    ∃ w₁ w₂ : ℂ,
      (X ^ 2 + C u * X + C v).map (algebraMap ℝ ℂ) = (X - C w₁) * (X - C w₂) := by
  by_cases hdisc : 0 ≤ u ^ 2 - 4 * v
  · let s : ℝ := Real.sqrt (u ^ 2 - 4 * v)
    have hs : s ^ 2 = u ^ 2 - 4 * v := Real.sq_sqrt hdisc
    let x₁ : ℝ := (-u + s) / 2
    let x₂ : ℝ := (-u - s) / 2
    refine ⟨(x₁ : ℂ), (x₂ : ℂ), ?_⟩
    have hreal : X ^ 2 + C u * X + C v = (X - C x₁) * (X - C x₂) := by
      have hu : u = -(x₁ + x₂) := by dsimp [x₁, x₂]; ring
      have hv : v = x₁ * x₂ := by dsimp [x₁, x₂]; nlinarith
      rw [hu, hv, map_neg, map_add, map_mul]; ring
    rw [hreal, Polynomial.map_mul]
    simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  · push Not at hdisc
    let s : ℝ := Real.sqrt (4 * v - u ^ 2)
    have hs : s ^ 2 = 4 * v - u ^ 2 := Real.sq_sqrt (by linarith)
    let w₁ : ℂ := ⟨-u / 2, s / 2⟩
    let w₂ : ℂ := ⟨-u / 2, -s / 2⟩
    have hsum : w₁ + w₂ = (-u : ℂ) := Complex.ext (by simp [w₁, w₂]) (by simp [w₁, w₂]; ring)
    have hmul : w₁ * w₂ = (v : ℂ) := by
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.ofReal_re, w₁, w₂]; nlinarith
      · simp only [Complex.mul_im, Complex.ofReal_im, w₁, w₂]; ring
    refine ⟨w₁, w₂, ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, Complex.coe_algebraMap]
    rw [← hmul, show C (u : ℂ) = -C (w₁ + w₂) by rw [hsum, map_neg, neg_neg], map_add, map_mul]
    ring

private lemma exists_complex_sq_root (z : ℂ) : ∃ s : ℂ, s ^ 2 = z := by
  let ρ : ℝ := Real.sqrt (z.re ^ 2 + z.im ^ 2)
  have hρ_sq : ρ ^ 2 = z.re ^ 2 + z.im ^ 2 := Real.sq_sqrt (by positivity)
  have hρ_ge : |z.re| ≤ ρ := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hplus : 0 ≤ (ρ + z.re) / 2 := by linarith [neg_abs_le z.re]
  have hminus : 0 ≤ (ρ - z.re) / 2 := by linarith [le_abs_self z.re]
  refine ⟨⟨Real.sqrt ((ρ + z.re) / 2),
      (if 0 ≤ z.im then 1 else -1) * Real.sqrt ((ρ - z.re) / 2)⟩, Complex.ext ?_ ?_⟩
  · simp only [sq, Complex.mul_re]
    have hu := Real.mul_self_sqrt hplus
    have hv := Real.mul_self_sqrt hminus
    split_ifs <;> nlinarith
  · simp only [sq, Complex.mul_im]
    have hprod : Real.sqrt ((ρ + z.re) / 2) * Real.sqrt ((ρ - z.re) / 2) = |z.im| / 2 := by
      rw [← Real.sqrt_mul hplus, show (ρ + z.re) / 2 * ((ρ - z.re) / 2) = (z.im / 2) ^ 2 by
        nlinarith, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    split_ifs with him
    · rw [abs_of_nonneg him] at hprod; nlinarith
    · rw [abs_of_neg (lt_of_not_ge him)] at hprod; nlinarith

private lemma cubic_pos_root_factor {E₂ E₄ E₆ : ℝ}
    (hE₆ : E₆ < 0) (himp : E₂ < 0 → E₄ < 0) :
    ∃ y₁ u v : ℝ, 0 < y₁ ∧ 0 < u ∧ 0 < v ∧
      X ^ 3 + C E₂ * X ^ 2 + C E₄ * X + C E₆ =
        (X - C y₁) * (X ^ 2 + C u * X + C v) := by
  set q : ℝ[X] := X ^ 3 + C E₂ * X ^ 2 + C E₄ * X + C E₆
  have hq0 : q.eval 0 < 0 := by simpa [q] using hE₆
  let R : ℝ := 1 + |E₂| + |E₄| + |E₆|
  have hR_ge : 1 ≤ R := by dsimp [R]; linarith [abs_nonneg E₂, abs_nonneg E₄, abs_nonneg E₆]
  have hR_pos : 0 < R := by linarith
  have hqR : 0 < q.eval R := by
    have h1 : -(|E₂| * R ^ 2) ≤ E₂ * R ^ 2 := by nlinarith [neg_abs_le E₂, sq_nonneg R]
    have h2 : -(|E₄| * R ^ 2) ≤ E₄ * R := by
      have h4 := neg_abs_le E₄
      have hR4 : |E₄| * R ≤ |E₄| * R ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg E₄)
      nlinarith
    have h3 : -(|E₆| * R ^ 2) ≤ E₆ := by
      have h6 := neg_abs_le E₆
      have hR6 : |E₆| ≤ |E₆| * R ^ 2 := le_mul_of_one_le_right (abs_nonneg E₆) (by nlinarith)
      linarith
    have hlead : 0 < (R - |E₂| - |E₄| - |E₆|) * R ^ 2 :=
      mul_pos (by dsimp [R]; linarith) (sq_pos_of_pos hR_pos)
    have hev : q.eval R = R ^ 3 + E₂ * R ^ 2 + E₄ * R + E₆ := by simp [q]
    rw [hev]
    linarith [show (R - |E₂| - |E₄| - |E₆|) * R ^ 2 =
      R ^ 3 - |E₂| * R ^ 2 - |E₄| * R ^ 2 - |E₆| * R ^ 2 by ring]
  obtain ⟨y₁, ⟨hy₁, _⟩, hy₁_root⟩ :=
    intermediate_value_Ioo hR_pos.le q.continuous.continuousOn ⟨hq0, hqR⟩
  have hy₁_eq : y₁ ^ 3 + E₂ * y₁ ^ 2 + E₄ * y₁ + E₆ = 0 := by simpa [q] using hy₁_root
  let u : ℝ := y₁ + E₂
  let v : ℝ := -E₆ / y₁
  have hv_pos : 0 < v := div_pos (neg_pos.2 hE₆) hy₁
  have hu_pos : 0 < u := by
    by_cases hE₂ : 0 ≤ E₂
    · dsimp [u]; linarith
    · have hE₄ : E₄ < 0 := himp (lt_of_not_ge hE₂)
      have hprod : 0 < y₁ ^ 2 * u := by
        have hEq : y₁ ^ 2 * u = -E₄ * y₁ - E₆ := by dsimp [u]; linarith
        rw [hEq]
        exact add_pos (mul_pos (neg_pos.2 hE₄) hy₁) (neg_pos.2 hE₆)
      exact pos_of_mul_pos_right hprod (sq_nonneg y₁)
  refine ⟨y₁, u, v, hy₁, hu_pos, hv_pos, ?_⟩
  have hy₁v : y₁ * v = -E₆ := mul_div_cancel₀ _ (ne_of_gt hy₁)
  have hvu : v - u * y₁ = E₄ := by
    have : y₁ * (v - u * y₁) = y₁ * E₄ := by
      calc y₁ * (v - u * y₁) = y₁ * v - u * y₁ ^ 2 := by ring
        _ = -E₆ - (y₁ + E₂) * y₁ ^ 2 := by rw [hy₁v]
        _ = y₁ * E₄ := by linarith
    exact mul_left_cancel₀ (ne_of_gt hy₁) this
  have huE₂ : u - y₁ = E₂ := by dsimp [u]; ring
  dsimp only [q]
  rw [← huE₂, ← hvu, show E₆ = -(y₁ * v) by linarith]
  simp only [map_sub, map_neg, map_mul]; ring

/-- Every realization `B ∈ Q(patternTreeX1)` has eigenvalue frequency `(2, 4)` (exact proof of
Example Fig. `X.1`, L796–840). -/
theorem eigenvalueFrequency_patternTreeX1 :
    ∀ B ∈ qualitativeClass patternTreeX1, eigenvalueFrequency B = (2, 4) := by
  intro B hB
  set a : ℝ := -(B 0 1 * B 1 0)
  set b : ℝ := B 1 2 * B 2 1
  set c : ℝ := B 2 3 * B 3 2
  set d : ℝ := -(B 3 4 * B 4 3)
  set e : ℝ := B 2 5 * B 5 2
  have ha : 0 < a := by
    have h1 := (neg_iff_of_mem_qualitativeClass hB 0 1).2 (by decide)
    have h2 := (pos_iff_of_mem_qualitativeClass hB 1 0).2 (by decide)
    dsimp [a]; nlinarith
  have hb : 0 < b := mul_pos ((pos_iff_of_mem_qualitativeClass hB 1 2).2 (by decide))
    ((pos_iff_of_mem_qualitativeClass hB 2 1).2 (by decide))
  have hc : 0 < c := mul_pos ((pos_iff_of_mem_qualitativeClass hB 2 3).2 (by decide))
    ((pos_iff_of_mem_qualitativeClass hB 3 2).2 (by decide))
  have hd : 0 < d := by
    have h1 := (neg_iff_of_mem_qualitativeClass hB 3 4).2 (by decide)
    have h2 := (pos_iff_of_mem_qualitativeClass hB 4 3).2 (by decide)
    dsimp [d]; nlinarith
  have he : 0 < e := mul_pos ((pos_iff_of_mem_qualitativeClass hB 2 5).2 (by decide))
    ((pos_iff_of_mem_qualitativeClass hB 5 2).2 (by decide))
  set E₂ : ℝ := a - b - c + d - e
  set E₄ : ℝ := -a * c + a * d - b * d - e * a - e * d
  set E₆ : ℝ := -e * a * d
  have hE₆ : E₆ < 0 := by dsimp [E₆]; nlinarith [mul_pos (mul_pos he ha) hd]
  have hE₂_imp : E₂ < 0 → E₄ < 0 := by
    intro hE₂; by_contra hE₄; push Not at hE₄
    have hd_gt : c + e < d := by
      have h1 : a * (c + e) < a * d := by
        dsimp [E₄] at hE₄; nlinarith [mul_pos hb hd, mul_pos he hd]
      nlinarith
    have ha_gt : b < a := by
      have h1 : b * d < a * d := by
        dsimp [E₄] at hE₄; nlinarith [mul_pos ha hc, mul_pos he ha, mul_pos he hd]
      nlinarith
    dsimp [E₂] at hE₂; linarith
  obtain ⟨y₁, u, v, hy₁, hu_pos, hv_pos, hq_fac⟩ := cubic_pos_root_factor hE₆ hE₂_imp
  obtain ⟨w₁, w₂, hquad⟩ := complex_quad_roots (u := u) (v := v)
  obtain ⟨s₁, hs₁⟩ := exists_complex_sq_root w₁
  obtain ⟨s₂, hs₂⟩ := exists_complex_sq_root w₂
  have hnot_real : ∀ {w s : ℂ}, s ^ 2 = w → w ^ 2 + (u : ℂ) * w + (v : ℂ) = 0 → s.im ≠ 0 := by
    intro w s hsw hw hsim
    have hw_eq : w = ((s.re ^ 2 : ℝ) : ℂ) := by
      rw [← hsw]; exact Complex.ext (by simp [sq, hsim]) (by simp [sq, hsim])
    rw [hw_eq] at hw
    have hre := congrArg Complex.re hw
    simp only [Complex.add_re, Complex.mul_re, sq, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re, mul_zero, sub_zero] at hre
    nlinarith [sq_nonneg s.re, sq_nonneg (s.re * s.re)]
  have hs₁_im : s₁.im ≠ 0 := hnot_real hs₁ (by simpa using congrArg (Polynomial.eval w₁) hquad)
  have hs₂_im : s₂.im ≠ 0 := hnot_real hs₂ (by simpa using congrArg (Polynomial.eval w₂) hquad)
  let r : ℝ := Real.sqrt y₁
  have hr_sq : (r : ℂ) ^ 2 = (y₁ : ℂ) := by rw [← Complex.ofReal_pow, Real.sq_sqrt hy₁.le]
  have hchar_map : B.charpoly.map (algebraMap ℝ ℂ) =
      ((X - C (r : ℂ)) * (X - C (-(r : ℂ)))) *
        ((X - C s₁) * (X - C (-s₁))) *
        ((X - C s₂) * (X - C (-s₂))) := by
    rw [charpoly_patternTreeX1 hB]
    have hq_comp : ((X ^ 3 + C E₂ * X ^ 2 + C E₄ * X + C E₆).comp (X ^ 2)).map (algebraMap ℝ ℂ) =
        (((X - C y₁) * (X ^ 2 + C u * X + C v)).comp (X ^ 2)).map (algebraMap ℝ ℂ) := by
      rw [hq_fac]
    change (((X ^ 3 + C E₂ * X ^ 2 + C E₄ * X + C E₆).comp (X ^ 2))).map (algebraMap ℝ ℂ) = _
    rw [hq_comp, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
      hquad, Polynomial.mul_comp, Polynomial.mul_comp]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Complex.coe_algebraMap,
      Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    have hlin : ∀ z t : ℂ, t ^ 2 = z → X ^ 2 - C z = (X - C t) * (X - C (-t)) := fun z t ht ↦ by
      rw [← ht, map_pow, map_neg]; ring
    rw [hlin (y₁ : ℂ) (r : ℂ) hr_sq, hlin w₁ s₁ hs₁, hlin w₂ s₂ hs₂]; ring
  have heigs : complexEigs B =
      (r : ℂ) ::ₘ (-(r : ℂ)) ::ₘ s₁ ::ₘ (-s₁) ::ₘ s₂ ::ₘ (-s₂) ::ₘ 0 := by
    have hne : ∀ z : ℂ, (X - C z) * (X - C (-z)) ≠ 0 := fun z ↦
      mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
    rw [complexEigs_def, hchar_map,
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (hne _) (hne _)) (hne _)),
      Polynomial.roots_mul (mul_ne_zero (hne _) (hne _)),
      Polynomial.roots_mul (hne _), Polynomial.roots_mul (hne _), Polynomial.roots_mul (hne _),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; rfl
  have hreal_cnt : eigRealCount B = 2 := by
    simp only [eigRealCount_def, heigs, Multiset.countP_cons, Multiset.countP_zero,
      Complex.ofReal_im, Complex.neg_im, neg_eq_zero, hs₁_im, hs₂_im, ↓reduceIte]
  have htot := eigRealCount_add_eigNonrealCount B
  rw [Fintype.card_fin, hreal_cnt] at htot
  rw [eigenvalueFrequency_def, hreal_cnt]
  exact Prod.ext rfl (by omega)

/-- `patternTreeX1` is consistent (constant eigenvalue frequency `(2, 4)`). -/
theorem isConsistent_patternTreeX1 : IsConsistent patternTreeX1 :=
  isConsistent_iff.2 fun A hA B hB ↦ (eigenvalueFrequency_patternTreeX1 A hA).trans
    (eigenvalueFrequency_patternTreeX1 B hB).symm

/-- By Corollary `c2.2` (`requiresUniqueInertia_negEdge_iff_isConsistent`), the edge-negated
pattern `negUpperPattern patternTreeX1` (`P_-`) requires a unique inertia. -/
theorem requiresUniqueInertia_negUpperPattern_patternTreeX1 :
    RequiresUniqueInertia (negUpperPattern patternTreeX1) :=
  (requiresUniqueInertia_negEdge_iff_isConsistent isTreePattern_patternTreeX1
    (isNegEdgePattern_negUpperPattern
      (isTreePattern_iff.1 isTreePattern_patternTreeX1).1 hasZeroDiag_patternTreeX1)).2
    isConsistent_patternTreeX1

end ExampleTreeX1

/-! ### 7. Example `eg0.6` (L1249–1302): 4-Cycle Requiring Unique Inertia `(1, 1, 2)` -/

section ExampleCycle4Unique

/-- The `4 × 4` cycle sign pattern of Example `eg0.6` (two negative edges, two positive edges). -/
def patternCycle4Unique : Matrix (Fin 4) (Fin 4) SignType :=
  !![0, -1, 0, 1; 1, 0, -1, 0; 0, 1, 0, 1; 1, 0, 1, 0]

/-- `patternCycle4Unique` has a zero diagonal. -/
theorem hasZeroDiag_patternCycle4Unique : HasZeroDiag patternCycle4Unique :=
  hasZeroDiag_iff.2 fun i ↦ by fin_cases i <;> decide

/-- `patternCycle4Unique` is combinatorially symmetric. -/
theorem isCombinatoriallySymmetric_patternCycle4Unique :
    IsCombinatoriallySymmetric patternCycle4Unique :=
  isCombinatoriallySymmetric_iff.2 fun i j ↦ by fin_cases i <;> fin_cases j <;> decide

/-- Every realization `B ∈ Q(patternCycle4Unique)` has inertia `(1, 1, 2)`. -/
theorem inertia_patternCycle4Unique :
    ∀ B ∈ qualitativeClass patternCycle4Unique, inertia B = (1, 1, 2) := by
  intro B hB
  have hzero : ∀ i j : Fin 4, patternCycle4Unique i j = 0 → B i j = 0 := fun i j hij ↦
    (eq_zero_iff_of_mem_qualitativeClass hB i j).2 hij
  set a : ℝ := -B 0 1; set b : ℝ := B 0 3; set c : ℝ := B 1 0; set d : ℝ := -B 1 2
  set e : ℝ := B 2 1; set f : ℝ := B 2 3; set g : ℝ := B 3 0; set h : ℝ := B 3 2
  have ha : 0 < a := neg_pos.2 ((neg_iff_of_mem_qualitativeClass hB 0 1).2 (by decide))
  have hb : 0 < b := (pos_iff_of_mem_qualitativeClass hB 0 3).2 (by decide)
  have hc : 0 < c := (pos_iff_of_mem_qualitativeClass hB 1 0).2 (by decide)
  have hd : 0 < d := neg_pos.2 ((neg_iff_of_mem_qualitativeClass hB 1 2).2 (by decide))
  have he : 0 < e := (pos_iff_of_mem_qualitativeClass hB 2 1).2 (by decide)
  have hf : 0 < f := (pos_iff_of_mem_qualitativeClass hB 2 3).2 (by decide)
  have hg : 0 < g := (pos_iff_of_mem_qualitativeClass hB 3 0).2 (by decide)
  have hh : 0 < h := (pos_iff_of_mem_qualitativeClass hB 3 2).2 (by decide)
  set p : ℝ := a * c - b * g + e * d - f * h
  set q₀ : ℝ := a * c * f * h + a * d * f * g + e * b * c * h + e * b * d * g
  have hq₀ : 0 < q₀ := by
    dsimp [q₀]; positivity
  have hchar : B.charpoly = (X ^ 2 + C p * X - C q₀).comp (X ^ 2) := by
    rw [charpoly_cycle4 B (hzero 0 0 (by decide)) (hzero 0 2 (by decide))
      (hzero 1 1 (by decide)) (hzero 1 3 (by decide)) (hzero 2 0 (by decide))
      (hzero 2 2 (by decide)) (hzero 3 1 (by decide)) (hzero 3 3 (by decide)),
      show B 0 1 = -a by dsimp [a]; ring, show B 1 2 = -d by dsimp [d]; ring]
    simp only [p, q₀, b, c, e, f, g, h, Polynomial.sub_comp, Polynomial.add_comp,
      Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_comp,
      map_add, map_sub, map_mul, map_neg]; ring
  let Δ : ℝ := Real.sqrt (p ^ 2 + 4 * q₀)
  have hΔ_sq : Δ ^ 2 = p ^ 2 + 4 * q₀ := Real.sq_sqrt (by nlinarith [sq_nonneg p])
  have hΔ_gt : |p| < Δ := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg p) (by linarith)
  let r₁ : ℝ := (-p + Δ) / 2
  let r₂ : ℝ := (-p - Δ) / 2
  have hr₁ : 0 < r₁ := by dsimp [r₁]; linarith [le_abs_self p]
  have hr₂ : r₂ < 0 := by dsimp [r₂]; linarith [neg_abs_le p]
  have hfac : (X ^ 2 + C p * X - C q₀).map (algebraMap ℝ ℂ) =
      ∏ i : Fin 2, (X - C (![(r₁ : ℂ), (r₂ : ℂ)] i)) := by
    have hreal : X ^ 2 + C p * X - C q₀ = (X - C r₁) * (X - C r₂) := by
      have hmul : r₁ * r₂ = -q₀ := by dsimp [r₁, r₂]; nlinarith
      have hsum : r₁ + r₂ = -p := by dsimp [r₁, r₂]; ring
      rw [show q₀ = -(r₁ * r₂) by linarith, show p = -(r₁ + r₂) by linarith]
      simp only [map_neg, map_add, map_mul]; ring
    rw [hreal, Polynomial.map_mul, Fin.prod_univ_two]
    simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have hinj : Function.Injective (![(r₁ : ℂ), (r₂ : ℂ)] : Fin 2 → ℂ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · linarith
    · linarith
  have hne : ∀ i : Fin 2, ![(r₁ : ℂ), (r₂ : ℂ)] i ≠ 0 := fun i ↦ by
    fin_cases i
    · exact Complex.ofReal_ne_zero.2 (ne_of_gt hr₁)
    · exact Complex.ofReal_ne_zero.2 (ne_of_lt hr₂)
  have hbridge := (inertia_and_distinct_of_charpoly_comp_sq (k := 2) hchar hfac hinj hne).2
  have hcard : (Finset.univ.filter fun i : Fin 2 ↦
      (![(r₁ : ℂ), (r₂ : ℂ)] i).im = 0 ∧ (![(r₁ : ℂ), (r₂ : ℂ)] i).re < 0).card = 1 := by
    have hfilt : (Finset.univ.filter fun i : Fin 2 ↦
        (![(r₁ : ℂ), (r₂ : ℂ)] i).im = 0 ∧ (![(r₁ : ℂ), (r₂ : ℂ)] i).re < 0) = {1} := by
      ext i; fin_cases i <;> simp [not_lt_of_gt hr₁, hr₂]
    rw [hfilt]; decide
  rw [hcard] at hbridge; exact hbridge

/-- `patternCycle4Unique` requires a unique inertia. -/
theorem requiresUniqueInertia_patternCycle4Unique : RequiresUniqueInertia patternCycle4Unique :=
  requiresUniqueInertia_iff.2 fun A hA B hB ↦
    (inertia_patternCycle4Unique A hA).trans (inertia_patternCycle4Unique B hB).symm

end ExampleCycle4Unique

/-! ### 8. Example `egxx0.6` (L1304–1353): All-Positive 4-Cycle Not Requiring Unique Inertia -/

section ExampleCycle4AllPos

/-- The `4 × 4` all-positive cycle sign pattern of Example `egxx0.6`. -/
def patternCycle4AllPos : Matrix (Fin 4) (Fin 4) SignType :=
  !![0, 1, 0, 1; 1, 0, 1, 0; 0, 1, 0, 1; 1, 0, 1, 0]

/-- `patternCycle4AllPos` has a zero diagonal. -/
theorem hasZeroDiag_patternCycle4AllPos : HasZeroDiag patternCycle4AllPos :=
  hasZeroDiag_iff.2 fun i ↦ by fin_cases i <;> decide

/-- `patternCycle4AllPos` is symmetric. -/
theorem isSymmetricPattern_patternCycle4AllPos : IsSymmetricPattern patternCycle4AllPos :=
  isSymmetricPattern_iff.2 fun i j ↦ by fin_cases i <;> fin_cases j <;> decide

/-- `patternCycle4AllPos` does not require a unique inertia: realizations with inertias
`(1, 1, 2)` and `(2, 2, 0)` both belong to `Q(patternCycle4AllPos)`. -/
theorem not_requiresUniqueInertia_patternCycle4AllPos :
    ¬ RequiresUniqueInertia patternCycle4AllPos := by
  let B₁ : Matrix (Fin 4) (Fin 4) ℝ := !![0, 1, 0, 1; 1, 0, 1, 0; 0, 1, 0, 1; 1, 0, 1, 0]
  let B₂ : Matrix (Fin 4) (Fin 4) ℝ := !![0, 2, 0, 1; 2, 0, 1, 0; 0, 1, 0, 2; 1, 0, 2, 0]
  have hB₁ : B₁ ∈ qualitativeClass patternCycle4AllPos := mem_qualitativeClass_iff.2 fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [B₁, patternCycle4AllPos]
  have hB₂ : B₂ ∈ qualitativeClass patternCycle4AllPos := mem_qualitativeClass_iff.2 fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [B₂, patternCycle4AllPos]
  have he₁ : complexEigs B₁ = (0 : ℂ) ::ₘ (0 : ℂ) ::ₘ (2 : ℂ) ::ₘ (-2 : ℂ) ::ₘ 0 := by
    refine complexEigs_of_factor4 ?_
    rw [charpoly_cycle4 B₁ rfl rfl rfl rfl rfl rfl rfl rfl]
    simp only [B₁, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, Complex.coe_algebraMap, map_zero, map_neg, map_ofNat]
    norm_num [map_ofNat]; ring
  have hi₁ : inertia B₁ = (1, 1, 2) := by
    simp only [inertia_def, eigPosCount_def, eigNegCount_def, eigZeroReCount_def, he₁,
      Multiset.countP_cons, Multiset.countP_zero]; norm_num
  have he₂ : complexEigs B₂ = (3 : ℂ) ::ₘ (-3 : ℂ) ::ₘ (1 : ℂ) ::ₘ (-1 : ℂ) ::ₘ 0 := by
    refine complexEigs_of_factor4 ?_
    rw [charpoly_cycle4 B₂ rfl rfl rfl rfl rfl rfl rfl rfl]
    simp only [B₂, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, Complex.coe_algebraMap, map_neg, map_one, map_ofNat]
    norm_num [map_ofNat]; ring
  have hi₂ : inertia B₂ = (2, 2, 0) := by
    simp only [inertia_def, eigPosCount_def, eigNegCount_def, eigZeroReCount_def, he₂,
      Multiset.countP_cons, Multiset.countP_zero]; norm_num
  exact not_requiresUniqueInertia_of_pair hB₁ hB₂ (by rw [hi₁, hi₂]; decide)

end ExampleCycle4AllPos

end Papers.arxiv_2508_21509
