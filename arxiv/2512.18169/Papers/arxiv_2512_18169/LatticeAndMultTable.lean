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

public import Papers.arxiv_2512_18169.PowerLattices
public import Papers.arxiv_2512_18169.UniversalMatrixApd

import PaperLib.LinearAlgebra.Determinant.Cauchy
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Closed-Form APD Formulas for Row-Shifted Power Lattices

This module formalizes Sections 7.4 and 7.5 of Kenichi Takemura, *Alternating Power Difference and
Matrix Symmetry: Closed-Form Formulas for the First Appearance Degree $m_1$*
(`arXiv:2512.18169v1`), proving the perfect-symmetry theorem and multiset Prouhet--Tarry--Escott
(PTE) property for the row-shifted $1$-st power lattice $A_{d,1}$, developing the multinomial
alternating power sum engine for $\sum_i i \cdot \sigma(i)$, and proving unconditionally the
closed-form formulas for the first appearance degree $m_1(A_{d,2})$ and first appearance value
$\mathrm{APD}_{T_{n-1}}(A_{d,2})$ of the $n$-th order $d$-shifted $2$-nd power lattice under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_18169.matrixPermFunc_rowShiftedPowerLattice_one`,
  `Papers.arxiv_2512_18169.matrixApd_rowShiftedPowerLattice_one`,
  `Papers.arxiv_2512_18169.matrixFirstAppearanceDegree_rowShiftedPowerLattice_one`,
  `Papers.arxiv_2512_18169.isMultisetPteSolution_rowShiftedPowerLattice_one`:
  invariance $f(\sigma) = T_n + d T_{n-1}$, $\mathrm{APD}_m = 0$, $m_1 = \infty$, and the
  resulting multiset PTE solution property at $r = 1$.
* `Papers.arxiv_2512_18169.linearIndexPerm`,
  `Papers.arxiv_2512_18169.apd_linearIndexPerm_lt`,
  `Papers.arxiv_2512_18169.apd_linearIndexPerm_triangular`: alternating power sums of
  $\sigma \mapsto \sum_i i \cdot \sigma(i)$.
* `Papers.arxiv_2512_18169.matrixApd_lt_triangular_rowShiftedPowerLattice_two`,
  `Papers.arxiv_2512_18169.matrixApd_triangular_rowShiftedPowerLattice_two`,
  `Papers.arxiv_2512_18169.matrixApd_triangular_rowShiftedPowerLattice_two_eq_prod_Icc`,
  `Papers.arxiv_2512_18169.matrixApd_triangular_naturalSquare_two`,
  `Papers.arxiv_2512_18169.matrixApd_triangular_skewDiagonal_two`,
  `Papers.arxiv_2512_18169.matrixFirstAppearanceDegree_rowShiftedPowerLattice_two`:
  proof that $m_1(A_{d,2}) = T_{n-1}$ and
  $\mathrm{APD}_{T_{n-1}}(A_{d,2}) = (2d)^{T_{n-1}} V_{\mathrm{Core}}(n)$ for $n \ge 2, d \ge 1$.

## Source correspondence

* Section 7.4 (Proposition 1): `matrixPermFunc_rowShiftedPowerLattice_one`,
  `matrixApd_rowShiftedPowerLattice_one`,
  `matrixFirstAppearanceDegree_rowShiftedPowerLattice_one`,
  `isMultisetPteSolution_rowShiftedPowerLattice_one`.
* Section 7.5 (`\label{conj:degree-d2}`, Special Cases 1 & 2):
  `matrixApd_lt_triangular_rowShiftedPowerLattice_two`,
  `matrixApd_triangular_rowShiftedPowerLattice_two`,
  `matrixApd_triangular_rowShiftedPowerLattice_two_eq_prod_Icc`,
  `matrixApd_triangular_naturalSquare_two`, `matrixApd_triangular_skewDiagonal_two`,
  `matrixFirstAppearanceDegree_rowShiftedPowerLattice_two`.
-/

public section

namespace Papers.arxiv_2512_18169

open Equiv Finset Matrix

/-! ### 1. Perfect symmetry of the 1st power lattice ($r = 1$) -/

/-- For any $n$ and $d$, the permutation sum of the $1$-st power row-shifted lattice is constant
equal to $T_n + d \cdot T_{n-1}$. -/
theorem matrixPermFunc_rowShiftedPowerLattice_one {n d : ℕ} {R : Type*} [CommRing R]
    (σ : Equiv.Perm (Fin n)) :
    matrixPermFunc (rowShiftedPowerLattice R n d 1) σ =
      ((triangular n + d * triangular (n - 1) : ℕ) : R) := by
  simp only [matrixPermFunc_eq_sum, rowShiftedPowerLattice_apply, pow_one]
  have hnat :
      ∑ i : Fin n, ((σ i).1 + 1 + i.1 * d) = triangular n + d * triangular (n - 1) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, ← Finset.sum_mul]
    rw [Equiv.sum_comp σ (fun i : Fin n ↦ i.1), sum_univ_fin_eq_triangular, mul_comm _ d]
    rcases n with _ | m
    · simp
    · simp only [Nat.add_sub_cancel, triangular_succ]
  rw [← Nat.cast_sum, hnat]

/-- For $n \ge 2$ and all $m$, the $m$-th Alternating Power Difference of the $1$-st power
row-shifted lattice vanishes: $\mathrm{APD}_m(A_{d,1}) = 0$. -/
theorem matrixApd_rowShiftedPowerLattice_one {n d : ℕ} {R : Type*} [CommRing R] (hn : 2 ≤ n)
    (m : ℕ) :
    matrixApd m (rowShiftedPowerLattice R n d 1) = 0 := by
  have hfun : matrixPermFunc (rowShiftedPowerLattice R n d 1) =
      fun _ ↦ ((triangular n + d * triangular (n - 1) : ℕ) : R) := by
    ext σ
    exact matrixPermFunc_rowShiftedPowerLattice_one σ
  rw [matrixApd_def, hfun]
  exact apd_const hn m _

/-- For $n \ge 2$, the first appearance degree of the $1$-st power row-shifted lattice is
infinite: $m_1(A_{d,1}) = \infty$. -/
theorem matrixFirstAppearanceDegree_rowShiftedPowerLattice_one {n d : ℕ} {R : Type*} [CommRing R]
    (hn : 2 ≤ n) :
    matrixFirstAppearanceDegree (rowShiftedPowerLattice R n d 1) = ⊤ := by
  rw [matrixFirstAppearanceDegree_eq_top_iff]
  exact fun m _ ↦ matrixApd_rowShiftedPowerLattice_one hn m

/-- For $n \ge 2$ and any degree bound $m_0$, the even- and odd-permutation multisets of
$f_{A_{d,1}}$ form a multiset Prouhet--Tarry--Escott solution of degree $m_0$. -/
theorem isMultisetPteSolution_rowShiftedPowerLattice_one {n d : ℕ} {R : Type*} [CommRing R]
    (hn : 2 ≤ n) (m₀ : ℕ) :
    IsMultisetPteSolution m₀
      ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ Perm.sign σ = 1)).val.map
        (matrixPermFunc (rowShiftedPowerLattice R n d 1)))
      ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ Perm.sign σ ≠ 1)).val.map
        (matrixPermFunc (rowShiftedPowerLattice R n d 1))) :=
  (isMultisetPteSolution_even_odd_iff_apd_eq_zero hn m₀ _).mpr
    fun m _ _ ↦ matrixApd_rowShiftedPowerLattice_one hn m

/-! ### 2. Alternating power sums of $\sum_i i \cdot \sigma(i)$ -/

/-- The core bilinear permutation statistic $\sigma \mapsto \sum_{i=0}^{n-1} i \cdot \sigma(i)$
underlying both $A_{d,2}$ and $M_n$. -/
def linearIndexPerm {n : ℕ} (R : Type*) [CommRing R] (σ : Equiv.Perm (Fin n)) : R :=
  ∑ i : Fin n, (i.1 : R) * ((σ i).1 : R)

/-- Unapplied definitional unfolding of `linearIndexPerm`. -/
theorem linearIndexPerm_def {n : ℕ} (R : Type*) [CommRing R] :
    linearIndexPerm R (n := n) = fun σ ↦ ∑ i : Fin n, (i.1 : R) * ((σ i).1 : R) := by rfl

@[simp, grind =]
theorem linearIndexPerm_apply {n : ℕ} (R : Type*) [CommRing R] (σ : Equiv.Perm (Fin n)) :
    linearIndexPerm R σ = ∑ i : Fin n, (i.1 : R) * ((σ i).1 : R) := by rfl

private lemma exists_min_succAbove_sub_one {n : ℕ} (e : Fin (n + 1) → ℕ)
    (hinj : Function.Injective e) :
    ∃ i₀ : Fin (n + 1),
      (∀ k : Fin n, 1 ≤ e (i₀.succAbove k)) ∧
      Function.Injective (fun k : Fin n ↦ e (i₀.succAbove k) - 1) ∧
      ∑ i : Fin (n + 1), e i =
        e i₀ + (∑ k : Fin n, (e (i₀.succAbove k) - 1)) + n := by
  let S : Finset ℕ := Finset.univ.image e
  have hne : S.Nonempty := Finset.univ_nonempty.image e
  rcases Finset.mem_image.mp (Finset.min'_mem S hne) with ⟨i₀, _, hi₀⟩
  have hge_one : ∀ k : Fin n, 1 ≤ e (i₀.succAbove k) := by
    intro k
    have hmem : e (i₀.succAbove k) ∈ S := Finset.mem_image_of_mem e (Finset.mem_univ _)
    have hle : S.min' hne ≤ e (i₀.succAbove k) := Finset.min'_le S _ hmem
    have hne_eq : e (i₀.succAbove k) ≠ S.min' hne := by
      intro heq
      rw [← hi₀] at heq
      exact Fin.succAbove_ne i₀ k (hinj heq)
    omega
  refine ⟨i₀, hge_one, ?_, ?_⟩
  · intro k₁ k₂ h
    dsimp only at h
    have h1 := hge_one k₁
    have h2 := hge_one k₂
    exact i₀.succAbove_right_injective (hinj (by omega))
  · have hsplit := Fin.sum_univ_succAbove e i₀
    have h1 : ∑ k : Fin n, (e (i₀.succAbove k) - 1 + 1) = ∑ k : Fin n, e (i₀.succAbove k) :=
      Finset.sum_congr rfl fun k _ ↦ Nat.sub_add_cancel (hge_one k)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at h1
    omega

private lemma sum_ge_triangular_of_injective {n : ℕ} (e : Fin n → ℕ)
    (hinj : Function.Injective e) :
    triangular (n - 1) ≤ ∑ i : Fin n, e i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases exists_min_succAbove_sub_one e hinj with ⟨i₀, _, hinj_sub, hsum⟩
    have hih := ih (fun k : Fin n ↦ e (i₀.succAbove k) - 1) hinj_sub
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel, triangular_succ] at hih ⊢
      omega

private lemma eq_perm_of_injective_sum_eq_triangular {n : ℕ} (e : Fin n → ℕ)
    (hinj : Function.Injective e) (hsum : ∑ i : Fin n, e i = triangular (n - 1)) :
    ∃ τ : Equiv.Perm (Fin n), ∀ i : Fin n, e i = (τ i).1 := by
  induction n with
  | zero => exact ⟨1, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    rcases exists_min_succAbove_sub_one e hinj with ⟨i₀, hge_one, hinj_sub, hsplit⟩
    have hih_ge := sum_ge_triangular_of_injective _ hinj_sub
    have htri_eq : triangular n = n + triangular (n - 1) := by
      rcases n with _ | n
      · simp
      · simp only [Nat.add_sub_cancel, triangular_succ]
        omega
    simp only [Nat.add_sub_cancel] at hsum
    have he_i0 : e i₀ = 0 := by omega
    have hsub_sum : ∑ k : Fin n, (e (i₀.succAbove k) - 1) = triangular (n - 1) := by omega
    rcases ih _ hinj_sub hsub_sum with ⟨τ', hτ'⟩
    have hlt_all : ∀ i : Fin (n + 1), e i < n + 1 := by
      intro i
      by_cases hi : i = i₀
      · subst hi
        omega
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
        have hk := hτ' k
        have h1 := hge_one k
        have hlt := (τ' k).2
        omega
    let f : Fin (n + 1) → Fin (n + 1) := fun i ↦ ⟨e i, hlt_all i⟩
    have hfinj : Function.Injective f := fun i j h ↦ hinj (congr_arg Fin.val h)
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), fun _ ↦ rfl⟩

private lemma sum_sign_mul_prod_pow_eq_zero_of_not_injective {n : ℕ} {R : Type*} [CommRing R]
    (e : Fin n → ℕ) (hnot : ¬ Function.Injective e) :
    ∑ σ : Equiv.Perm (Fin n),
      (Perm.sign σ : R) * ∏ i : Fin n, (((σ i).1 : R) ^ e i) = 0 := by
  classical
  simp only [Function.Injective, not_forall] at hnot
  rcases hnot with ⟨a, b, heq, hab⟩
  let τ : Equiv.Perm (Fin n) := Equiv.swap a b
  have hτ_sign : Perm.sign τ = -1 := Perm.sign_swap hab
  have he_tau : ∀ i : Fin n, e (τ i) = e i := by
    intro i
    by_cases hia : i = a
    · subst hia
      simp [τ, heq]
    · by_cases hib : i = b
      · subst hib
        simp [τ, heq]
      · simp [τ, Equiv.swap_apply_of_ne_of_ne hia hib]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun σ : Equiv.Perm (Fin n) ↦ Perm.sign σ = 1)]
  have hbij :
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ Perm.sign σ ≠ 1),
        (Perm.sign σ : R) * ∏ i : Fin n, (((σ i).1 : R) ^ e i) =
      -(∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ Perm.sign σ = 1),
        (Perm.sign σ : R) * ∏ i : Fin n, (((σ i).1 : R) ^ e i)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun σ _ ↦ σ * τ) ?_ ?_ ?_ ?_
    · intro σ hσ
      rw [Finset.mem_filter] at hσ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [map_mul, hτ_sign]
      rcases Int.units_eq_one_or (Perm.sign σ) with h1 | hm1
      · exact absurd h1 hσ.2
      · simp [hm1]
    · intro σ₁ _ σ₂ _ h
      exact mul_right_cancel h
    · intro σ hσ
      rw [Finset.mem_filter] at hσ
      refine ⟨σ * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [map_mul, hσ.2, hτ_sign]
        decide
      · simp [τ, mul_assoc]
    · intro σ _
      have hprod :
          ∏ i : Fin n, ((((σ * τ) i).1 : R) ^ e i) =
            ∏ i : Fin n, (((σ i).1 : R) ^ e i) := by
        have hstep :
            ∏ i : Fin n, ((((σ * τ) i).1 : R) ^ e i) =
              ∏ i : Fin n, (((σ (τ i)).1 : R) ^ e (τ i)) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [Perm.mul_apply, he_tau i]
        rw [hstep]
        exact Equiv.prod_comp τ (fun i : Fin n ↦ ((σ i).1 : R) ^ e i)
      rw [map_mul, hτ_sign, Units.val_mul, Units.val_neg, Units.val_one, Int.cast_mul,
        Int.cast_neg, Int.cast_one, hprod]
      ring
  rw [hbij, add_neg_cancel]

private lemma sum_sign_mul_multinomial_prod {n : ℕ} {R : Type*} [CommRing R] (e : Fin n → ℕ) :
    ∑ σ : Equiv.Perm (Fin n),
      (Perm.sign σ : R) *
        ((Nat.multinomial Finset.univ e : R) *
          ∏ i : Fin n, ((i.1 : R) * ((σ i).1 : R)) ^ e i) =
    (Nat.multinomial Finset.univ e : R) * (∏ i : Fin n, ((i.1 : R) ^ e i)) *
      ∑ σ : Equiv.Perm (Fin n), (Perm.sign σ : R) * ∏ i : Fin n, (((σ i).1 : R) ^ e i) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp_rw [mul_pow, Finset.prod_mul_distrib]
  ring

/-- For all $m < T_{n-1}$, the $m$-th Alternating Power Difference of `linearIndexPerm`
vanishes. -/
theorem apd_linearIndexPerm_lt {n m : ℕ} {R : Type*} [CommRing R]
    (hm : m < triangular (n - 1)) :
    apd m (linearIndexPerm R (n := n)) = 0 := by
  rw [apd_def]
  simp_rw [linearIndexPerm_apply,
    Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin n)), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  have hsum_e : ∑ i : Fin n, e i = m := (Finset.mem_piAntidiag.mp he).1
  have hnot_inj : ¬ Function.Injective e := by
    intro hinj
    have hge := sum_ge_triangular_of_injective e hinj
    omega
  rw [sum_sign_mul_multinomial_prod,
    sum_sign_mul_prod_pow_eq_zero_of_not_injective e hnot_inj, mul_zero]

/-- At degree $m = T_{n-1}$, the Alternating Power Difference of `linearIndexPerm` equals
$T_{n-1}! \cdot \prod_{k=1}^{n-1} k!$. -/
theorem apd_linearIndexPerm_triangular (n : ℕ) (R : Type*) [CommRing R] :
    apd (triangular (n - 1)) (linearIndexPerm R (n := n)) =
      ((triangular (n - 1)).factorial : R) * (Nat.superFactorial (n - 1) : R) := by
  classical
  let m := triangular (n - 1)
  rw [apd_def]
  simp_rw [linearIndexPerm_apply,
    Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin n)), Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.piAntidiag Finset.univ m) Function.Injective]
  have hnoninj :
      ∑ e ∈ (Finset.piAntidiag Finset.univ m).filter (fun e : Fin n → ℕ ↦ ¬ Function.Injective e),
        ∑ σ : Equiv.Perm (Fin n),
          (Perm.sign σ : R) *
            ((Nat.multinomial Finset.univ e : R) *
              ∏ i : Fin n, ((i.1 : R) * ((σ i).1 : R)) ^ e i) = 0 := by
    refine Finset.sum_eq_zero fun e he ↦ ?_
    rw [Finset.mem_filter] at he
    rw [sum_sign_mul_multinomial_prod,
      sum_sign_mul_prod_pow_eq_zero_of_not_injective e he.2, mul_zero]
  rw [hnoninj, add_zero]
  have hbij_perm :
      ∑ e ∈ (Finset.piAntidiag Finset.univ m).filter Function.Injective,
        ∑ σ : Equiv.Perm (Fin n),
          (Perm.sign σ : R) *
            ((Nat.multinomial Finset.univ e : R) *
              ∏ i : Fin n, ((i.1 : R) * ((σ i).1 : R)) ^ e i) =
      ∑ τ : Equiv.Perm (Fin n),
        ∑ σ : Equiv.Perm (Fin n),
          (Perm.sign σ : R) *
            ((Nat.multinomial Finset.univ (fun i : Fin n ↦ (τ i).1) : R) *
              ∏ i : Fin n, ((i.1 : R) * ((σ i).1 : R)) ^ (τ i).1) := by
    symm
    refine Finset.sum_bij (fun (τ : Equiv.Perm (Fin n)) _ ↦ fun i : Fin n ↦ (τ i).1)
      ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro τ _
      refine Finset.mem_filter.mpr ⟨Finset.mem_piAntidiag.mpr ⟨?_, fun i _ ↦ Finset.mem_univ i⟩,
        fun i j h ↦ τ.injective (Fin.ext h)⟩
      rw [Equiv.sum_comp τ (fun i : Fin n ↦ i.1), sum_univ_fin_eq_triangular]
    · intro τ₁ _ τ₂ _ h
      ext i
      exact congr_fun h i
    · intro e he
      rw [Finset.mem_filter, Finset.mem_piAntidiag] at he
      rcases eq_perm_of_injective_sum_eq_triangular e he.2 he.1.1 with ⟨τ, hτ⟩
      refine ⟨τ, Finset.mem_univ τ, ?_⟩
      ext i
      exact (hτ i).symm
  rw [hbij_perm]
  have hdet_vand :
      (Matrix.vandermonde fun i : Fin n ↦ (i.1 : R)).det =
        (Nat.superFactorial (n - 1) : R) := by
    rw [Matrix.det_vandermonde_natCast]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel]
      have hnat : ∏ i : Fin (n + 1), i.1.factorial = n.superFactorial := by
        rw [Fin.prod_univ_eq_prod_range, Nat.prod_range_succ_factorial]
      rw [← Nat.cast_prod, hnat]
  have hdet_apply :
      ∀ f : Fin n → R,
        (Matrix.vandermonde f).det =
          ∑ π : Equiv.Perm (Fin n), (Perm.sign π : R) * ∏ j : Fin n, f (π j) ^ j.1 := by
    intro f
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    simp only [Units.smul_def, zsmul_eq_mul, Matrix.vandermonde_apply]
  have hinner_τ :
      ∀ τ : Equiv.Perm (Fin n),
        ∑ σ : Equiv.Perm (Fin n),
          (Perm.sign σ : R) *
            ((Nat.multinomial Finset.univ (fun i : Fin n ↦ (τ i).1) : R) *
              ∏ i : Fin n, ((i.1 : R) * ((σ i).1 : R)) ^ (τ i).1) =
        (m.factorial : R) * ((Perm.sign τ : R) * ∏ i : Fin n, ((i.1 : R) ^ (τ i).1)) := by
    intro τ
    rw [sum_sign_mul_multinomial_prod]
    have hsum_σ :
        ∑ σ : Equiv.Perm (Fin n),
          (Perm.sign σ : R) * ∏ i : Fin n, (((σ i).1 : R) ^ (τ i).1) =
        (Perm.sign τ : R) * (Nat.superFactorial (n - 1) : R) := by
      have hreidx :
          ∑ σ : Equiv.Perm (Fin n),
            (Perm.sign σ : R) * ∏ i : Fin n, (((σ i).1 : R) ^ (τ i).1) =
          ∑ σ' : Equiv.Perm (Fin n),
            (Perm.sign (σ' * τ) : R) * ∏ i : Fin n, ((((σ' * τ) i).1 : R) ^ (τ i).1) := by
        symm
        exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun _ ↦ rfl
      rw [hreidx]
      have hterm :
          ∀ σ' : Equiv.Perm (Fin n),
            (Perm.sign (σ' * τ) : R) * ∏ i : Fin n, ((((σ' * τ) i).1 : R) ^ (τ i).1) =
            (Perm.sign τ : R) *
              ((Perm.sign σ' : R) * ∏ j : Fin n, (((σ' j).1 : R) ^ j.1)) := by
        intro σ'
        have hprod_j :
            ∏ i : Fin n, (((σ' (τ i)).1 : R) ^ (τ i).1) =
              ∏ j : Fin n, (((σ' j).1 : R) ^ j.1) :=
          Equiv.prod_comp τ (fun j : Fin n ↦ ((σ' j).1 : R) ^ j.1)
        simp only [Equiv.Perm.mul_apply, map_mul, Units.val_mul, Int.cast_mul, hprod_j]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      rw [← hdet_apply (fun i : Fin n ↦ (i.1 : R)), hdet_vand]
    have hspec := Nat.multinomial_spec Finset.univ (fun i : Fin n ↦ (τ i).1)
    have hsum_tau : ∑ i : Fin n, (τ i).1 = m := by
      rw [Equiv.sum_comp τ (fun i : Fin n ↦ i.1), sum_univ_fin_eq_triangular]
    have hprod_fac : ∏ i : Fin n, ((τ i).1).factorial = Nat.superFactorial (n - 1) := by
      rw [Equiv.prod_comp τ (fun i : Fin n ↦ (i.1).factorial)]
      rcases n with _ | n
      · simp
      · simp [Fin.prod_univ_eq_prod_range]
    rw [hsum_tau, hprod_fac] at hspec
    have hmult_R :
        (Nat.multinomial Finset.univ (fun i : Fin n ↦ (τ i).1) : R) *
          (Nat.superFactorial (n - 1) : R) = (m.factorial : R) := by
      rw [mul_comm, ← Nat.cast_mul]
      exact congr_arg Nat.cast hspec
    rw [hsum_σ]
    calc
      (Nat.multinomial Finset.univ (fun i : Fin n ↦ (τ i).1) : R) *
          (∏ i : Fin n, ((i.1 : R) ^ (τ i).1)) *
          ((Perm.sign τ : R) * (Nat.superFactorial (n - 1) : R))
        = ((Nat.multinomial Finset.univ (fun i : Fin n ↦ (τ i).1) : R) *
            (Nat.superFactorial (n - 1) : R)) *
            ((Perm.sign τ : R) * ∏ i : Fin n, ((i.1 : R) ^ (τ i).1)) := by ring
      _ = (m.factorial : R) * ((Perm.sign τ : R) * ∏ i : Fin n, ((i.1 : R) ^ (τ i).1)) := by
            rw [hmult_R]
  simp_rw [hinner_τ]
  rw [← Finset.mul_sum]
  have hdet_apply2 :
      (Matrix.vandermonde fun i : Fin n ↦ (i.1 : R)).det =
        ∑ τ : Equiv.Perm (Fin n),
          (Perm.sign τ : R) * ∏ i : Fin n, ((i.1 : R) ^ (τ i).1) := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp only [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply, Matrix.vandermonde_apply]
  rw [← hdet_apply2, hdet_vand]

/-! ### 3. Closed-form APD formulas for the row-shifted 2nd power lattice $A_{d,2}$ -/

private lemma matrixPermFunc_rowShiftedPowerLattice_two_eq {n d : ℕ} {R : Type*} [CommRing R]
    (σ : Equiv.Perm (Fin n)) :
    matrixPermFunc (rowShiftedPowerLattice R n d 2) σ =
      ((∑ i : Fin n, (i.1 + 1) ^ 2 + d ^ 2 * ∑ i : Fin n, i.1 ^ 2 +
          2 * d * triangular (n - 1) : ℕ) : R) +
        (2 * (d : R)) * linearIndexPerm R σ := by
  simp only [matrixPermFunc_eq_sum, rowShiftedPowerLattice_apply, linearIndexPerm_apply]
  have hterm : ∀ i : Fin n,
      ((((σ i).1 + 1 + i.1 * d) ^ 2 : ℕ) : R) =
        (((σ i).1 + 1) ^ 2 : ℕ) + ((d ^ 2 * i.1 ^ 2 : ℕ) : R) +
          ((2 * d * i.1 : ℕ) : R) + (2 * (d : R)) * ((i.1 : R) * ((σ i).1 : R)) := by
    intro i
    push_cast
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hperm_sq :
      ∑ i : Fin n, ((((σ i).1 + 1) ^ 2 : ℕ) : R) =
        ∑ i : Fin n, (((i.1 + 1) ^ 2 : ℕ) : R) :=
    Equiv.sum_comp σ (fun i : Fin n ↦ (((i.1 + 1) ^ 2 : ℕ) : R))
  rw [hperm_sq]
  push_cast
  have htri : (∑ i : Fin n, (i.1 : R)) = (triangular (n - 1) : R) := by
    rw [← Nat.cast_sum, sum_univ_fin_eq_triangular]
  have hsum_mid : (∑ i : Fin n, (2 : R) * (d : R) * (i.1 : R)) =
      2 * (d : R) * ∑ i : Fin n, (i.1 : R) := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
  have hsum_d2 : (∑ i : Fin n, (d : R) ^ 2 * (i.1 : R) ^ 2) =
      (d : R) ^ 2 * ∑ i : Fin n, (i.1 : R) ^ 2 := by
    rw [← Finset.mul_sum]
  rw [hsum_d2, hsum_mid, htri]

/-- Vanishing of $\mathrm{APD}_m(A_{d,2})$ for all $m < T_{n-1}$. -/
theorem matrixApd_lt_triangular_rowShiftedPowerLattice_two {n d m : ℕ} {R : Type*} [CommRing R]
    (hn : 2 ≤ n) (hmtri : m < triangular (n - 1)) :
    matrixApd m (rowShiftedPowerLattice R n d 2) = 0 := by
  have hfun : matrixPermFunc (rowShiftedPowerLattice R n d 2) =
      fun σ ↦
        ((∑ i : Fin n, (i.1 + 1) ^ 2 + d ^ 2 * ∑ i : Fin n, i.1 ^ 2 +
            2 * d * triangular (n - 1) : ℕ) : R) +
          (2 * (d : R)) * linearIndexPerm R σ := by
    ext σ
    exact matrixPermFunc_rowShiftedPowerLattice_two_eq σ
  rw [matrixApd_def, hfun, apd_const_add_mul_of_vanish hn _ _
    (fun k _ hkm ↦ apd_linearIndexPerm_lt (lt_trans hkm hmtri)),
    apd_linearIndexPerm_lt hmtri, mul_zero]

/-- **Unified closed-form formula for the $d$-shifted $2$-nd power lattice**: for all $n \ge 2$
and $d \in \mathbb{N}$,
$\mathrm{APD}_{T_{n-1}}(A_{d,2}) = (2d)^{T_{n-1}} \cdot V_{\mathrm{Core}}(n)$. -/
theorem matrixApd_triangular_rowShiftedPowerLattice_two {n d : ℕ} {R : Type*} [CommRing R]
    (hn : 2 ≤ n) :
    matrixApd (triangular (n - 1)) (rowShiftedPowerLattice R n d 2) =
      (2 * (d : R)) ^ triangular (n - 1) * (coreApdValue n : R) := by
  have hfun : matrixPermFunc (rowShiftedPowerLattice R n d 2) =
      fun σ ↦
        ((∑ i : Fin n, (i.1 + 1) ^ 2 + d ^ 2 * ∑ i : Fin n, i.1 ^ 2 +
            2 * d * triangular (n - 1) : ℕ) : R) +
          (2 * (d : R)) * linearIndexPerm R σ := by
    ext σ
    exact matrixPermFunc_rowShiftedPowerLattice_two_eq σ
  rw [matrixApd_def, hfun, apd_const_add_mul_of_vanish hn _ _
    (fun k _ hkm ↦ apd_linearIndexPerm_lt hkm),
    apd_linearIndexPerm_triangular, coreApdValue_def]
  push_cast
  ring

/-- Expanded product-of-factorials form of the unified formula for $A_{d,2}$:
$\mathrm{APD}_{T_{n-1}}(A_{d,2}) = (2d)^{T_{n-1}} \cdot T_{n-1}! \cdot \prod_{k=1}^{n-1} k!$. -/
theorem matrixApd_triangular_rowShiftedPowerLattice_two_eq_prod_Icc {n d : ℕ} {R : Type*}
    [CommRing R] (hn : 2 ≤ n) :
    matrixApd (triangular (n - 1)) (rowShiftedPowerLattice R n d 2) =
      (2 * (d : R)) ^ triangular (n - 1) * ((triangular (n - 1)).factorial : R) *
        ∏ k ∈ Finset.Icc 1 (n - 1), (k.factorial : R) := by
  rw [matrixApd_triangular_rowShiftedPowerLattice_two hn, coreApdValue_eq_prod_Icc]
  push_cast
  ring

/-- Special case $d = n$ (squared natural square):
$\mathrm{APD}_{T_{n-1}}(A_{n,2}) = (2n)^{T_{n-1}} \cdot T_{n-1}! \cdot \prod_{k=1}^{n-1} k!$. -/
theorem matrixApd_triangular_naturalSquare_two {n : ℕ} {R : Type*} [CommRing R] (hn : 2 ≤ n) :
    matrixApd (triangular (n - 1)) (rowShiftedPowerLattice R n n 2) =
      (2 * (n : R)) ^ triangular (n - 1) * ((triangular (n - 1)).factorial : R) *
        ∏ k ∈ Finset.Icc 1 (n - 1), (k.factorial : R) :=
  matrixApd_triangular_rowShiftedPowerLattice_two_eq_prod_Icc hn

/-- Special case $d = 1$ (squared skew-diagonal lattice):
$\mathrm{APD}_{T_{n-1}}(A_{1,2}) = 2^{T_{n-1}} \cdot T_{n-1}! \cdot \prod_{k=1}^{n-1} k!$. -/
theorem matrixApd_triangular_skewDiagonal_two {n : ℕ} {R : Type*} [CommRing R] (hn : 2 ≤ n) :
    matrixApd (triangular (n - 1)) (rowShiftedPowerLattice R n 1 2) =
      2 ^ triangular (n - 1) * ((triangular (n - 1)).factorial : R) *
        ∏ k ∈ Finset.Icc 1 (n - 1), (k.factorial : R) := by
  simpa using matrixApd_triangular_rowShiftedPowerLattice_two_eq_prod_Icc (d := 1) (R := R) hn

/-- For all $n \ge 2$ and $d \ge 1$ over a characteristic-zero commutative ring, the first
appearance degree of the $n$-th order row-shifted $2$-nd power lattice $A_{d,2}$ is
$m_1(A_{d,2}) = T_{n-1}$. -/
theorem matrixFirstAppearanceDegree_rowShiftedPowerLattice_two {n d : ℕ} {R : Type*}
    [CommRing R] [CharZero R] (hn : 2 ≤ n) (hd : 1 ≤ d) :
    matrixFirstAppearanceDegree (rowShiftedPowerLattice R n d 2) =
      (triangular (n - 1) : WithTop ℕ) := by
  have htri_pos : 1 ≤ triangular (n - 1) := by
    have h := two_mul_triangular (n - 1)
    have h1 : 1 ≤ n - 1 := by omega
    have h2 : 2 ≤ n - 1 + 1 := by omega
    have hmul := Nat.mul_le_mul h1 h2
    omega
  rw [matrixFirstAppearanceDegree_eq_coe_iff]
  refine ⟨htri_pos, ?_, fun k _ hkm ↦
    matrixApd_lt_triangular_rowShiftedPowerLattice_two hn hkm⟩
  rw [matrixApd_triangular_rowShiftedPowerLattice_two hn]
  have hnat : (2 * (d : R)) ^ triangular (n - 1) * (coreApdValue n : R) =
      (((2 * d) ^ triangular (n - 1) * coreApdValue n : ℕ) : R) := by
    push_cast
    ring
  rw [hnat]
  refine Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (pow_ne_zero _ (by omega)) ?_)
  rw [coreApdValue_def]
  exact Nat.mul_ne_zero (Nat.factorial_ne_zero _) (by
    rw [superFactorial_eq_prod_Icc]
    exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ Nat.factorial_ne_zero k)

end Papers.arxiv_2512_18169
