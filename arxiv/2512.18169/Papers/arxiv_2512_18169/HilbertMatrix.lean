module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenichi Takemura, "Alternating Power
   Difference and Matrix Symmetry: Closed-Form Formulas for the First Appearance Degree $m_1$",
   arXiv:2512.18169 (v1), https://arxiv.org/abs/2512.18169. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18169.HilbertInverse
public import Papers.arxiv_2512_18169.PowerLattices
public import Papers.arxiv_2512_18169.UniversalMatrixApd

import Mathlib.LinearAlgebra.Lagrange
import Papers.arxiv_2512_18169.IdentityAndCirculant

/-!
# Hilbert Matrix APD Formulas and Harmonic Relation

This module formalizes Sections 8.2 and 8.4--8.6 of Kenichi Takemura, *Alternating Power
Difference and Matrix Symmetry: Closed-Form Formulas for the First Appearance Degree $m_1$*
(`arXiv:2512.18169v1`), identifying the $n$-th order Hilbert matrix $H_n$ with the $1$-shifted
$(-1)$-th power lattice $A_{1, -1}$ and proving unconditionally all three conjectured closed-form
formulas for $H_n$ under standard Lean axioms, including the Harmonic Relation
$\mathrm{APD}_{n-1}(H_n) = \det(H_n) \cdot n \cdot \mathrm{APD}_{n-1}(I_n)$, as well as verifying
the exact rational tables for $1 \le n \le 7$ and $2 \le n \le 7$ (using Cauchy's determinant
formula from `Papers.arxiv_2512_18169.HilbertInverse`).

## Main declarations

* `Papers.arxiv_2512_18169.hilbertMatrix_apply_eq_shifted_inv`,
  `Papers.arxiv_2512_18169.hilbertMatrix_eq_zpowRowShiftedPowerLattice`: entrywise and matrix
  identification $H_n = A_{1, -1}$ with the $1$-shifted $(-1)$-th power lattice.
* `Papers.arxiv_2512_18169.matrixApd_pred_hilbertMatrix`: exact evaluation
  $\mathrm{APD}_{n-1}(H_n) = \det(H_n) \cdot n \cdot n!$ for all $n \ge 1$.
* `Papers.arxiv_2512_18169.matrixFirstAppearanceDegree_hilbertMatrix`: proof that
  $m_1(H_n) = n - 1$ for all $n \ge 2$.
* `Papers.arxiv_2512_18169.matrixApd_pred_hilbertMatrix_eq_mul_one`: Harmonic Relation
  $\mathrm{APD}_{n-1}(H_n) = \det(H_n) \cdot n \cdot \mathrm{APD}_{n-1}(I_n)$ for all $n \ge 1$.
* `Papers.arxiv_2512_18169.table_hilbert_det`,
  `Papers.arxiv_2512_18169.table_hilbert_det_printed_ne`,
  `Papers.arxiv_2512_18169.table_hilbert_apd`: exact rational verification for $n \le 7$.

## Source correspondence

* Section 8.2 (Definition 6, $H_n = A_{1, -1}$): `hilbertMatrix_apply_eq_shifted_inv`,
  `hilbertMatrix_eq_zpowRowShiftedPowerLattice`.
* Section 8.3.1 (Table 5 `\label{tab:hilbert-det-values}`): `table_hilbert_det`,
  `table_hilbert_det_printed_ne`.
* Sections 8.4--8.6 (Conjectures 7--9 `\label{conj:hilbert-identity-unified}`, Table 6
  `\label{tab:hilbert-apd-verification}`): `matrixApd_pred_hilbertMatrix`,
  `matrixFirstAppearanceDegree_hilbertMatrix`, `matrixApd_pred_hilbertMatrix_eq_mul_one`,
  `table_hilbert_apd`.

## Formalization notes

* In Table 5 (`\label{tab:hilbert-det-values}`, `main.tex:534--536`, `arXiv:2512.18169v1`), the
  rows $n = 5, 6, 7$ print denominators $2{,}679{,}261{,}248{,}000$,
  $18{,}659{,}174{,}577{,}488{,}960{,}000$, and
  $2{,}338{,}902{,}891{,}334{,}648{,}719{,}872{,}000{,}000$ (consistent with floating-point
  rounding on ill-conditioned Hilbert matrices), whereas Cauchy's exact formula gives
  $266{,}716{,}800{,}000$,
  $186{,}313{,}420{,}339{,}200{,}000$, and
  $2{,}067{,}909{,}047{,}925{,}770{,}649{,}600{,}000$ (OEIS A005249), matching the exact rational
  APD Table 6 via $\mathrm{APD}_{n-1}(H_n) =
  \det(H_n) \cdot n \cdot n!$. Both the exact rational values (`table_hilbert_det`) and the
  non-equality with the three printed figures (`table_hilbert_det_printed_ne`) are proved below.
-/

public section

namespace Papers.arxiv_2512_18169

open Finset Matrix Polynomial

/-! ### 1. Shifted-lattice interpretation $H_n = A_{1, -1}$ (Section 8.2) -/

/-- Interpretation of the $n$-th order Hilbert matrix $H_n$ as the $1$-shifted $(-1)$-th power
lattice with $(i, j)$-entry $(j + (i - 1) \cdot 1)^{-1}$ in 1-based indexing. -/
theorem hilbertMatrix_apply_eq_shifted_inv (K : Type*) [Field K] (n : ℕ) (i j : Fin n) :
    Matrix.hilbertMatrix K n i j = (((j.1 + 1 + i.1 * 1 : ℕ) : K))⁻¹ := by
  rw [Matrix.hilbertMatrix_apply]
  congr 1
  push_cast
  ring

/-- Matrix identity $H_n = A_{1, -1}$ identifying the $n$-th order Hilbert matrix over any field
$K$ with the $1$-shifted $(-1)$-th power lattice `zpowRowShiftedPowerLattice K n 1 (-1)`. -/
theorem hilbertMatrix_eq_zpowRowShiftedPowerLattice (K : Type*) [Field K] (n : ℕ) :
    Matrix.hilbertMatrix K n = zpowRowShiftedPowerLattice K n 1 (-1) := by
  ext i j
  rw [Matrix.hilbertMatrix_apply, zpowRowShiftedPowerLattice_apply, _root_.zpow_neg_one]
  congr 1
  push_cast
  ring

/-! ### 2. Closed-form Hilbert APD formulas and Harmonic Relation (Sections 8.4--8.6) -/

private def hilbertNode (n : ℕ) (i : Fin n) : ℚ := -((i.1 + 1 : ℕ) : ℚ)

private lemma hilbertNode_injOn (n : ℕ) :
    Set.InjOn (hilbertNode n) (Finset.univ : Finset (Fin n)) := by
  intro a _ b _ h
  dsimp only [hilbertNode] at h
  have h1 : ((a.1 + 1 : ℕ) : ℚ) = ((b.1 + 1 : ℕ) : ℚ) := neg_inj.mp h
  have h2 : a.1 + 1 = b.1 + 1 := Nat.cast_injective h1
  exact Fin.ext (by omega)

private lemma natCast_ne_hilbertNode {n : ℕ} (m : ℕ) (i : Fin n) :
    (m : ℚ) ≠ hilbertNode n i := by
  dsimp only [hilbertNode]
  have hpos : (0 : ℚ) < ((i.1 + 1 : ℕ) : ℚ) := by positivity
  have hnonneg : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
  linarith

private lemma coeff_pred_nodal_univ {m : ℕ} (hm : 1 ≤ m) (v : Fin m → ℚ) :
    (Lagrange.nodal Finset.univ v).coeff (m - 1) = -∑ k : Fin m, v k := by
  induction m with
  | zero => omega
  | succ d ih =>
    rcases d with _ | d
    · rw [Lagrange.nodal_eq, Fin.prod_univ_one, Fin.sum_univ_one]
      simp
    · rw [Nat.add_sub_cancel, Lagrange.nodal_eq, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc,
        neg_add]
      let G : ℚ[X] := Lagrange.nodal Finset.univ (fun i : Fin (d + 1) ↦ v i.castSucc)
      have hG_deg : G.natDegree = d + 1 := by simp [G, Lagrange.natDegree_nodal]
      have hG_lead : G.coeff (d + 1) = 1 := hG_deg ▸ (Lagrange.nodal_monic).coeff_natDegree
      have hih : G.coeff d = -∑ i : Fin (d + 1), v i.castSucc := by
        simpa [G] using ih (by omega) (fun i : Fin (d + 1) ↦ v i.castSucc)
      change (G * (Polynomial.X - Polynomial.C (v (Fin.last (d + 1))))).coeff (d + 1) = _
      rw [mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C,
        hih, hG_lead, one_mul, sub_eq_add_neg]

private lemma exists_hilbert_row_ones_weights {n : ℕ} (hn : 1 ≤ n) :
    ∃ w : Fin n → ℚ,
      (∀ m : Fin n, ∑ i : Fin n, w i * Matrix.hilbertMatrix ℚ n i m = 1) ∧
        ∑ i : Fin n, w i = (n : ℚ) ^ 2 := by
  let P_pos : ℚ[X] := Lagrange.nodal Finset.univ (hilbertNode n)
  let P_neg : ℚ[X] := Lagrange.nodal Finset.univ (fun k : Fin n ↦ (k.1 : ℚ))
  let D : ℚ[X] := P_pos - P_neg
  have hpos_deg : P_pos.natDegree = n := by simp [P_pos, Lagrange.natDegree_nodal]
  have hneg_deg : P_neg.natDegree = n := by simp [P_neg, Lagrange.natDegree_nodal]
  have hD_deg : D.degree < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin, Polynomial.degree_lt_iff_coeff_zero]
    intro d hd
    dsimp only [D]
    rw [Polynomial.coeff_sub]
    rcases eq_or_lt_of_le hd with rfl | hlt
    · have hc1 : P_pos.coeff n = 1 := hpos_deg ▸ (Lagrange.nodal_monic).coeff_natDegree
      have hc2 : P_neg.coeff n = 1 := hneg_deg ▸ (Lagrange.nodal_monic).coeff_natDegree
      rw [hc1, hc2, sub_self]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hpos_deg.symm ▸ hlt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (hneg_deg.symm ▸ hlt), sub_self]
  let w : Fin n → ℚ :=
    fun i ↦ D.eval (hilbertNode n i) * Lagrange.nodalWeight Finset.univ (hilbertNode n) i
  refine ⟨w, ?_, ?_⟩
  · intro m
    have hinterp :
        D.eval (m.1 : ℚ) =
          P_pos.eval (m.1 : ℚ) *
            ∑ i : Fin n,
              Lagrange.nodalWeight Finset.univ (hilbertNode n) i *
                ((m.1 : ℚ) - hilbertNode n i)⁻¹ * D.eval (hilbertNode n i) := by
      conv_lhs => rw [Lagrange.eq_interpolate (hilbertNode_injOn n) hD_deg]
      exact Lagrange.eval_interpolate_not_at_node _ fun i _ ↦ natCast_ne_hilbertNode m.1 i
    have hP_neg_m : P_neg.eval (m.1 : ℚ) = 0 := by
      dsimp only [P_neg]
      rw [Lagrange.eval_nodal]
      exact Finset.prod_eq_zero (Finset.mem_univ m) (sub_self _)
    have hP_pos_ne : P_pos.eval (m.1 : ℚ) ≠ 0 :=
      Lagrange.eval_nodal_not_at_node fun i _ ↦ natCast_ne_hilbertNode m.1 i
    have hD_m : D.eval (m.1 : ℚ) = P_pos.eval (m.1 : ℚ) := by simp [D, hP_neg_m]
    have hH_entry : ∀ i : Fin n,
        ((m.1 : ℚ) - hilbertNode n i)⁻¹ = Matrix.hilbertMatrix ℚ n i m := fun i ↦ by
      rw [Matrix.hilbertMatrix_apply]; congr 1; dsimp only [hilbertNode]; push_cast; ring
    rw [hD_m] at hinterp
    simp_rw [hH_entry] at hinterp
    apply mul_left_cancel₀ hP_pos_ne
    rw [mul_one]
    exact (congr_arg (P_pos.eval (m.1 : ℚ) * ·)
      (Finset.sum_congr rfl fun i _ ↦ by dsimp only [w]; ring)).trans hinterp.symm
  · have hcoeff := Lagrange.coeff_eq_sum (hilbertNode_injOn n) hD_deg
    rw [Finset.card_univ, Fintype.card_fin] at hcoeff
    have hw_sum :
        (∑ i : Fin n,
          D.eval (hilbertNode n i) / ∏ j ∈ Finset.univ.erase i,
            (hilbertNode n i - hilbertNode n j)) =
        ∑ i : Fin n, w i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [w]
      rw [Lagrange.nodalWeight_eq_eval_nodal_erase_inv, Lagrange.eval_nodal, div_eq_mul_inv]
    have hD_coeff : D.coeff (n - 1) = (n : ℚ) ^ 2 := by
      dsimp only [D, P_pos, P_neg]
      rw [Polynomial.coeff_sub, coeff_pred_nodal_univ hn, coeff_pred_nodal_univ hn,
        sub_neg_eq_add, neg_add_eq_sub, ← Finset.sum_sub_distrib]
      have hterm :
          (∑ x : Fin n, ((x.1 : ℚ) - hilbertNode n x)) =
            2 * (∑ x : Fin n, (x.1 : ℚ)) + (n : ℚ) := by
        have h1 : (∑ x : Fin n, ((x.1 : ℚ) - hilbertNode n x)) =
            ∑ x : Fin n, (2 * (x.1 : ℚ) + 1) :=
          Finset.sum_congr rfl fun x _ ↦ by dsimp only [hilbertNode]; push_cast; ring
        rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hsum_x : (∑ x : Fin n, (x.1 : ℚ)) = (triangular (n - 1) : ℚ) := by
        exact_mod_cast sum_univ_fin_eq_triangular n
      have htri : (2 : ℚ) * (triangular (n - 1) : ℚ) = ((n - 1 : ℕ) : ℚ) * (n : ℚ) := by
        have hnat := two_mul_triangular (n - 1)
        have hsub : n - 1 + 1 = n := by omega
        rw [hsub] at hnat
        exact_mod_cast hnat
      rw [hterm, hsum_x, htri, Nat.cast_sub hn]
      ring
    rw [← hw_sum, ← hcoeff, hD_coeff]

/-- For all $n \ge 1$ and any field $K$ of characteristic zero, the $(n-1)$-th Alternating Power
Difference of the $n$-th order Hilbert matrix satisfies
$\mathrm{APD}_{n-1}(H_n) = \det(H_n) \cdot n \cdot n!$. -/
theorem matrixApd_pred_hilbertMatrix {n : ℕ} {K : Type*} [Field K] [CharZero K] (hn : 1 ≤ n) :
    matrixApd (n - 1) (Matrix.hilbertMatrix K n) =
      (Matrix.hilbertMatrix K n).det * (n : K) * (n.factorial : K) := by
  rcases exists_hilbert_row_ones_weights hn with ⟨w, hw_row, hw_sum⟩
  let wK : Fin n → K := fun i ↦ (w i : K)
  have hones : (1 : Fin n → K) = ∑ k : Fin n, wK k • Matrix.hilbertMatrix K n k := by
    ext m
    simp only [Pi.one_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, wK]
    have hm := congr_arg (Rat.castHom K) (hw_row m)
    simpa [Matrix.hilbertMatrix_apply] using hm.symm
  have hdet_u : ∀ u : Fin n,
      ((Matrix.hilbertMatrix K n).updateRow u 1).det =
        wK u * (Matrix.hilbertMatrix K n).det := by
    intro u
    rw [hones, Matrix.det_updateRow_sum]
    rfl
  rw [matrixApd_pred_eq_factorial_mul_sum_det hn]
  simp_rw [hdet_u]
  rw [← Finset.sum_mul]
  have hwK_sum : ∑ u : Fin n, wK u = (n : K) ^ 2 := by
    have hs := congr_arg (Rat.castHom K) hw_sum
    simpa [wK] using hs
  have hfac : (n : K) * ((n - 1).factorial : K) = (n.factorial : K) := by
    exact_mod_cast Nat.mul_factorial_pred (Nat.ne_of_gt hn)
  rw [hwK_sum]
  calc
    ((n - 1).factorial : K) * ((n : K) ^ 2 * (Matrix.hilbertMatrix K n).det)
      = (Matrix.hilbertMatrix K n).det * (n : K) * ((n : K) * ((n - 1).factorial : K)) := by ring
    _ = (Matrix.hilbertMatrix K n).det * (n : K) * (n.factorial : K) := by rw [hfac]

/-- For all $n \ge 2$ and any field $K$ of characteristic zero, the first appearance degree of the
$n$-th order Hilbert matrix is $m_1(H_n) = n - 1$. -/
theorem matrixFirstAppearanceDegree_hilbertMatrix {n : ℕ} {K : Type*} [Field K] [CharZero K]
    (hn : 2 ≤ n) :
    matrixFirstAppearanceDegree (Matrix.hilbertMatrix K n) = ((n - 1 : ℕ) : WithTop ℕ) := by
  rw [matrixFirstAppearanceDegree_eq_coe_iff]
  refine ⟨by omega, ?_, fun k _ hkm ↦ matrixApd_eq_zero_of_lt (by omega) _⟩
  rw [matrixApd_pred_hilbertMatrix (by omega)]
  exact mul_ne_zero
    (mul_ne_zero (Matrix.det_hilbertMatrix_ne_zero n) (Nat.cast_ne_zero.mpr (by omega)))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

/-- **Harmonic Relation of APD**: for all $n \ge 1$ and any field $K$ of characteristic zero,
$\mathrm{APD}_{n-1}(H_n) = \det(H_n) \cdot n \cdot \mathrm{APD}_{n-1}(I_n)$. -/
theorem matrixApd_pred_hilbertMatrix_eq_mul_one {n : ℕ} {K : Type*} [Field K] [CharZero K]
    (hn : 1 ≤ n) :
    matrixApd (n - 1) (Matrix.hilbertMatrix K n) =
      (Matrix.hilbertMatrix K n).det * (n : K) *
        matrixApd (n - 1) (1 : Matrix (Fin n) (Fin n) K) := by
  rw [matrixApd_pred_hilbertMatrix hn, matrixApd_pred_one hn]

/-! ### 3. Exact rational verification tables for $n \le 7$ -/

/-- Exact rational verification of $\det(H_n)$ and $(\det(H_n))^{-1}$ for $1 \le n \le 7$. -/
theorem table_hilbert_det :
    (Matrix.hilbertMatrix ℚ 1).det = 1 ∧
    ((Matrix.hilbertMatrix ℚ 1).det)⁻¹ = 1 ∧
    (Matrix.hilbertMatrix ℚ 2).det = 1 / 12 ∧
    ((Matrix.hilbertMatrix ℚ 2).det)⁻¹ = 12 ∧
    (Matrix.hilbertMatrix ℚ 3).det = 1 / 2160 ∧
    ((Matrix.hilbertMatrix ℚ 3).det)⁻¹ = 2160 ∧
    (Matrix.hilbertMatrix ℚ 4).det = 1 / 6048000 ∧
    ((Matrix.hilbertMatrix ℚ 4).det)⁻¹ = 6048000 ∧
    (Matrix.hilbertMatrix ℚ 5).det = 1 / 266716800000 ∧
    ((Matrix.hilbertMatrix ℚ 5).det)⁻¹ = 266716800000 ∧
    (Matrix.hilbertMatrix ℚ 6).det = 1 / 186313420339200000 ∧
    ((Matrix.hilbertMatrix ℚ 6).det)⁻¹ = 186313420339200000 ∧
    (Matrix.hilbertMatrix ℚ 7).det = 1 / 2067909047925770649600000 ∧
    ((Matrix.hilbertMatrix ℚ 7).det)⁻¹ = 2067909047925770649600000 := by
  have h1 : (Matrix.hilbertMatrix ℚ 1).det = 1 := by
    rw [Matrix.det_hilbertMatrix, Fin.prod_univ_one]
    norm_num [Nat.factorial]
  have h2 : (Matrix.hilbertMatrix ℚ 2).det = 1 / 12 := Matrix.det_hilbertMatrix_rat_two
  have h3 : (Matrix.hilbertMatrix ℚ 3).det = 1 / 2160 := by
    rw [Matrix.det_hilbertMatrix, Fin.prod_univ_three]
    norm_num [Nat.factorial]
  have h4 : (Matrix.hilbertMatrix ℚ 4).det = 1 / 6048000 := by
    rw [Matrix.det_hilbertMatrix, Fin.prod_univ_four]
    norm_num [Nat.factorial]
  have h5 : (Matrix.hilbertMatrix ℚ 5).det = 1 / 266716800000 := by
    rw [Matrix.det_hilbertMatrix, Fin.prod_univ_five]
    norm_num [Nat.factorial]
  have h6 : (Matrix.hilbertMatrix ℚ 6).det = 1 / 186313420339200000 := by
    rw [Matrix.det_hilbertMatrix, Fin.prod_univ_six]
    norm_num [Nat.factorial]
  have h7 : (Matrix.hilbertMatrix ℚ 7).det = 1 / 2067909047925770649600000 := by
    rw [Matrix.det_hilbertMatrix, Fin.prod_univ_seven]
    norm_num [Nat.factorial]
  rw [h1, h2, h3, h4, h5, h6, h7]
  norm_num

/-- Verification over `ℚ` that the three floating-point-rounded denominators printed for
$n = 5, 6, 7$ in Table 5 (`main.tex:534--536`, `arXiv:2512.18169v1`) differ from the exact
rational reciprocals $(\det(H_n))^{-1}$. -/
theorem table_hilbert_det_printed_ne :
    ((Matrix.hilbertMatrix ℚ 5).det)⁻¹ ≠ 2679261248000 ∧
    ((Matrix.hilbertMatrix ℚ 6).det)⁻¹ ≠ 18659174577488960000 ∧
    ((Matrix.hilbertMatrix ℚ 7).det)⁻¹ ≠ 2338902891334648719872000000 := by
  have h := table_hilbert_det
  rw [h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2]
  norm_num

/-- Exact rational verification of $m_1(H_n) = n - 1$ and $\mathrm{APD}_{n-1}(H_n)$ for
$2 \le n \le 7$. -/
theorem table_hilbert_apd :
    (∀ n, 2 ≤ n → n ≤ 7 →
      matrixFirstAppearanceDegree (Matrix.hilbertMatrix ℚ n) = ((n - 1 : ℕ) : WithTop ℕ)) ∧
    matrixApd 1 (Matrix.hilbertMatrix ℚ 2) = 1 / 3 ∧
    matrixApd 2 (Matrix.hilbertMatrix ℚ 3) = 1 / 120 ∧
    matrixApd 3 (Matrix.hilbertMatrix ℚ 4) = 1 / 63000 ∧
    matrixApd 4 (Matrix.hilbertMatrix ℚ 5) = 1 / 444528000 ∧
    matrixApd 5 (Matrix.hilbertMatrix ℚ 6) = 1 / 43128106560000 ∧
    matrixApd 6 (Matrix.hilbertMatrix ℚ 7) = 1 / 58614202038712320000 := by
  have hd := table_hilbert_det
  refine ⟨fun n hn _ ↦ matrixFirstAppearanceDegree_hilbertMatrix hn, ?_⟩
  rw [show (1 : ℕ) = 2 - 1 from rfl, show (2 : ℕ) = 3 - 1 from rfl,
    show (3 : ℕ) = 4 - 1 from rfl, show (4 : ℕ) = 5 - 1 from rfl,
    show (5 : ℕ) = 6 - 1 from rfl, show (6 : ℕ) = 7 - 1 from rfl,
    matrixApd_pred_hilbertMatrix (by decide : 1 ≤ 2),
    matrixApd_pred_hilbertMatrix (by decide : 1 ≤ 3),
    matrixApd_pred_hilbertMatrix (by decide : 1 ≤ 4),
    matrixApd_pred_hilbertMatrix (by decide : 1 ≤ 5),
    matrixApd_pred_hilbertMatrix (by decide : 1 ≤ 6),
    matrixApd_pred_hilbertMatrix (by decide : 1 ≤ 7),
    hd.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.1,
    hd.2.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.2.2.1]
  norm_num [Nat.factorial]

end Papers.arxiv_2512_18169
