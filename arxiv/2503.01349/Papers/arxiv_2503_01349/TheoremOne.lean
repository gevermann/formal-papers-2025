module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kurt Girstmair, "Hecke's inverse cotangent
   numbers", arXiv:2503.01349, https://arxiv.org/abs/2503.01349, DOI:
   https://doi.org/10.1007/s00605-026-02178-2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_01349.InverseRootMatrices

import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum

/-!
# Inverse Cotangent Formula (Theorem 1) and Prime Specialization

This module formalizes equation `(3.26)`, Theorem 1 (`\label{t1}`) expressing
$\widehat{\mathrm{ct}}_1^{(r)}$ as a rational linear combination of $\widehat{s}_j$ or
$\widehat{c}_j$ via $\widehat{B}^{(r)}$, the Galois-action transition to general
$\widehat{\mathrm{ct}}_k^{(r)}$, and the prime-modulus simplifications (`3.30`) of
Kurt Girstmair's *"Hecke's inverse cotangent numbers"* (`arXiv:2503.01349`).

## Main declarations

* `Papers.«arxiv-2503.01349».invCotangentMatrix_eq_transpose_mul_invSinRootMatrix`,
  `Papers.«arxiv-2503.01349».invCotangentMatrix_eq_transpose_mul_invCosRootMatrix`: equation
  `(3.26)`.
* `Papers.«arxiv-2503.01349».invCotangentNum_one_eq_sum_invSinRoot`,
  `Papers.«arxiv-2503.01349».invCotangentNum_one_eq_sum_invCosRoot`,
  `Papers.«arxiv-2503.01349».invCotangentNum_one_eq_sum_sinRoot_expanded`,
  `Papers.«arxiv-2503.01349».invCotangentNum_one_eq_sum_cosRoot_expanded`: Theorem 1 (`t1`) and
  its root-of-unity basis expansion.
* `Papers.«arxiv-2503.01349».invCotangentNum_eq_sum_sinRoot_of_one`,
  `Papers.«arxiv-2503.01349».invCotangentNum_eq_sum_cosRoot_of_one`: general-$k$ formulas via
  Galois action.
* `Papers.«arxiv-2503.01349».invSinRoot_prime`, `Papers.«arxiv-2503.01349».invCosRoot_prime`:
  prime specialization (`3.30`).

## Source correspondence

* `main.tex` (`arXiv:2503.01349`):
  - Eq. `(3.26)`: `invCotangentMatrix_eq_transpose_mul_invSinRootMatrix`,
    `invCotangentMatrix_eq_transpose_mul_invCosRootMatrix`.
  - Theorem 1 (`\label{t1}`, `main.tex:568–591`): `invCotangentNum_one_eq_sum_invSinRoot`,
    `invCotangentNum_one_eq_sum_invCosRoot`, `invCotangentNum_one_eq_sum_sinRoot_expanded`,
    `invCotangentNum_one_eq_sum_cosRoot_expanded`, `invCotangentNum_eq_sum_sinRoot_of_one`,
    `invCotangentNum_eq_sum_cosRoot_of_one`.
  - Eq. `(3.30)`: `invSinRoot_prime`, `invCosRoot_prime`.
-/

@[expose] public section

open Complex Filter Finset IntermediateField Matrix
open scoped Topology ArithmeticFunction.Moebius Cyclotomic Real

namespace Papers.arxiv_2503_01349

private lemma invBernoulliMatrix_mul_bernoulliMatrix {n r : ℕ} (hn : 3 ≤ n) (hsq : Squarefree n)
    (hr : 1 ≤ r) :
    invBernoulliMatrix n r * bernoulliMatrix n r = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_bernoulliMatrix hn hsq hr))

/-- For square-free $n \ge 3$ and odd $r$,
$\widehat{\mathrm{Ct}}^{(r)} = (\widehat{B}^{(r)})^T \cdot S^{-1}$. -/
theorem invCotangentMatrix_eq_transpose_mul_invSinRootMatrix {n r : ℕ} (hn : 3 ≤ n)
    (hsq : Squarefree n) (hodd : Odd r) :
    invCotangentMatrix n r =
      ((invBernoulliMatrix n r).map (algebraMap ℚ ℂ)).transpose * invSinRootMatrix n := by
  have hr : 1 ≤ r := hodd.pos
  have hB_inv := invBernoulliMatrix_mul_bernoulliMatrix hn hsq hr
  have hBT_inv :
      ((bernoulliMatrix n r).map (algebraMap ℚ ℂ)).transpose *
        ((invBernoulliMatrix n r).map (algebraMap ℚ ℂ)).transpose = 1 := by
    rw [← Matrix.transpose_mul, ← Matrix.map_mul, hB_inv,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.transpose_one]
  have hright : cotangentMatrix n r *
      (((invBernoulliMatrix n r).map (algebraMap ℚ ℂ)).transpose * invSinRootMatrix n) = 1 := by
    rw [cotangentMatrix_eq_sinRootMatrix_mul_transpose hn hsq hodd, Matrix.mul_assoc,
      ← Matrix.mul_assoc ((bernoulliMatrix n r).map (algebraMap ℚ ℂ)).transpose, hBT_inv,
      Matrix.one_mul, sinRootMatrix_mul_invSinRootMatrix hn hsq]
  rw [invCotangentMatrix_eq_inv hn hr, Matrix.inv_eq_right_inv hright]

/-- For square-free $n \ge 3$ and even $r \ge 2$,
$\widehat{\mathrm{Ct}}^{(r)} = (\widehat{B}^{(r)})^T \cdot C^{-1}$. -/
theorem invCotangentMatrix_eq_transpose_mul_invCosRootMatrix {n r : ℕ} (hn : 3 ≤ n)
    (hsq : Squarefree n) (hr : 1 ≤ r) (heven : Even r) :
    invCotangentMatrix n r =
      ((invBernoulliMatrix n r).map (algebraMap ℚ ℂ)).transpose * invCosRootMatrix n := by
  have hB_inv := invBernoulliMatrix_mul_bernoulliMatrix hn hsq hr
  have hBT_inv :
      ((bernoulliMatrix n r).map (algebraMap ℚ ℂ)).transpose *
        ((invBernoulliMatrix n r).map (algebraMap ℚ ℂ)).transpose = 1 := by
    rw [← Matrix.transpose_mul, ← Matrix.map_mul, hB_inv,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.transpose_one]
  have hright : cotangentMatrix n r *
      (((invBernoulliMatrix n r).map (algebraMap ℚ ℂ)).transpose * invCosRootMatrix n) = 1 := by
    rw [cotangentMatrix_eq_cosRootMatrix_mul_transpose hn hsq hr heven, Matrix.mul_assoc,
      ← Matrix.mul_assoc ((bernoulliMatrix n r).map (algebraMap ℚ ℂ)).transpose, hBT_inv,
      Matrix.one_mul, cosRootMatrix_mul_invCosRootMatrix hn hsq]
  rw [invCotangentMatrix_eq_inv hn hr, Matrix.inv_eq_right_inv hright]

/-- For `3 ≤ n`, `invMod n 1 = 1`. -/
theorem invMod_one_eq_one {n : ℕ} (hn : 3 ≤ n) : invMod n 1 = 1 := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  have hmod := mul_invMod_modEq (n := n) (j := 1) isCoprime_one_left
  rw [one_mul, ← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, Int.cast_one] at hmod
  have hlt : invMod n 1 < n := by
    by_contra hge
    have heq_n : invMod n 1 = n := by have := (invMod_mem_Icc (n := n) 1).2; omega
    rw [heq_n, ZMod.natCast_self] at hmod
    exact zero_ne_one' (ZMod n) hmod
  have hmod' : ((invMod n 1 : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by simp [hmod]
  rw [ZMod.natCast_eq_natCast_iff] at hmod'
  exact Nat.ModEq.eq_of_lt_of_lt hmod' hlt (by omega)

/-- For square-free $n \ge 3$ and odd $r$,
$\widehat{\mathrm{ct}}_1^{(r)} = \sum_{j \in \mathcal{R}} \widehat{B}_{j, 1}^{(r)}
\widehat{s}_j$. -/
theorem invCotangentNum_one_eq_sum_invSinRoot {n r : ℕ} (hn : 3 ≤ n) (hsq : Squarefree n)
    (hodd : Odd r) :
    invCotangentNum n r 1 =
      ∑ j ∈ (halfResidues n).attach,
        ((invBernoulliMatrix n r j ⟨1, one_mem_halfResidues hn⟩ : ℚ) : ℂ) *
          invSinRoot n (j.1 : ℤ) := by
  have h1 : 1 ∈ halfResidues n := one_mem_halfResidues hn
  have hentry := congrFun (congrFun
    (invCotangentMatrix_eq_transpose_mul_invSinRootMatrix hn hsq hodd) ⟨1, h1⟩) ⟨1, h1⟩
  rw [invCotangentMatrix_apply hn ⟨1, h1⟩ ⟨1, h1⟩] at hentry
  dsimp only at hentry
  simp only [Nat.cast_one, invMod_one_eq_one hn, mul_one] at hentry
  rw [Matrix.mul_apply] at hentry
  rw [hentry, Finset.attach_eq_univ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hrep_j : modRep n ((j.1 : ℤ) * (invMod n 1 : ℤ)) = j.1 := by
    rw [invMod_one_eq_one hn, Nat.cast_one, mul_one]
    have : NeZero n := ⟨by omega⟩
    exact modRep_unit_eq_self hn _ j (by simp [val_halfResiduesUnit])
  simp only [Matrix.transpose_apply, Matrix.map_apply, eq_ratCast, invSinRootMatrix_def,
    Matrix.of_apply, Nat.cast_one, hrep_j]

/-- For square-free $n \ge 3$ and even $r \ge 2$,
$\widehat{\mathrm{ct}}_1^{(r)} = \sum_{j \in \mathcal{R}} \widehat{B}_{j, 1}^{(r)}
\widehat{c}_j$. -/
theorem invCotangentNum_one_eq_sum_invCosRoot {n r : ℕ} (hn : 3 ≤ n) (hsq : Squarefree n)
    (hr : 1 ≤ r) (heven : Even r) :
    invCotangentNum n r 1 =
      ∑ j ∈ (halfResidues n).attach,
        ((invBernoulliMatrix n r j ⟨1, one_mem_halfResidues hn⟩ : ℚ) : ℂ) *
          invCosRoot n (j.1 : ℤ) := by
  have h1 : 1 ∈ halfResidues n := one_mem_halfResidues hn
  have hentry := congrFun (congrFun
    (invCotangentMatrix_eq_transpose_mul_invCosRootMatrix hn hsq hr heven) ⟨1, h1⟩) ⟨1, h1⟩
  rw [invCotangentMatrix_apply hn ⟨1, h1⟩ ⟨1, h1⟩] at hentry
  dsimp only at hentry
  simp only [Nat.cast_one, invMod_one_eq_one hn, mul_one] at hentry
  rw [Matrix.mul_apply] at hentry
  rw [hentry, Finset.attach_eq_univ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hrep_j : modRep n ((j.1 : ℤ) * (invMod n 1 : ℤ)) = j.1 := by
    rw [invMod_one_eq_one hn, Nat.cast_one, mul_one]
    have : NeZero n := ⟨by omega⟩
    exact modRep_unit_eq_self hn _ j (by simp [val_halfResiduesUnit])
  simp only [Matrix.transpose_apply, Matrix.map_apply, eq_ratCast, invCosRootMatrix_def,
    Matrix.of_apply, Nat.cast_one, hrep_j]

/-- Coefficient expansion in the sine root basis $s_l$ ($l \in \mathcal{R}$): for
square-free $n \ge 3$ and odd $r$,
$\widehat{\mathrm{ct}}_1^{(r)} = \sum_{l \in \mathcal{R}} b_l s_l$ with
$b_l = -\frac{1}{n} \sum_{j \in \mathcal{R}} \widehat{B}_{j, 1}^{(r)}
(\lambda(j l) - \lambda(-j l))$. -/
theorem invCotangentNum_one_eq_sum_sinRoot_expanded {n r : ℕ} (hn : 3 ≤ n) (hsq : Squarefree n)
    (hodd : Odd r) :
    invCotangentNum n r 1 =
      ∑ l ∈ halfResidues n,
        ((-1 / (n : ℚ) * ∑ j ∈ (halfResidues n).attach,
          invBernoulliMatrix n r j ⟨1, one_mem_halfResidues hn⟩ *
            ((divCongrCount n ((j.1 : ℤ) * (l : ℤ)) : ℚ) -
              (divCongrCount n (-(j.1 : ℤ) * (l : ℤ)) : ℚ))) : ℂ) *
          sinRoot n (l : ℤ) := by
  rw [invCotangentNum_one_eq_sum_invSinRoot hn hsq hodd]
  simp_rw [invSinRoot_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  push_cast
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Coefficient expansion in the cosine root basis $c_l$ ($l \in \mathcal{R}$): for
square-free $n \ge 3$ and even $r \ge 2$,
$\widehat{\mathrm{ct}}_1^{(r)} = \sum_{l \in \mathcal{R}} b_l c_l$ with
$b_l = \frac{1}{n} \sum_{j \in \mathcal{R}} \widehat{B}_{j, 1}^{(r)}
(\lambda(j l) + \lambda(-j l) + \rho_n)$. -/
theorem invCotangentNum_one_eq_sum_cosRoot_expanded {n r : ℕ} (hn : 3 ≤ n) (hsq : Squarefree n)
    (hr : 1 ≤ r) (heven : Even r) :
    invCotangentNum n r 1 =
      ∑ l ∈ halfResidues n,
        ((1 / (n : ℚ) * ∑ j ∈ (halfResidues n).attach,
          invBernoulliMatrix n r j ⟨1, one_mem_halfResidues hn⟩ *
            ((divCongrCount n ((j.1 : ℤ) * (l : ℤ)) : ℚ) +
              (divCongrCount n (-(j.1 : ℤ) * (l : ℤ)) : ℚ) + rhoParity n)) : ℂ) *
          cosRoot n (l : ℤ) := by
  rw [invCotangentNum_one_eq_sum_invCosRoot hn hsq hr heven]
  simp_rw [invCosRoot_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  push_cast
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Galois transport from $k = 1$ to coprime $k$ (sine case): if
$\widehat{\mathrm{ct}}_1^{(r)} = \sum_{j \in \mathcal{R}} b_j s_j$, then
$\widehat{\mathrm{ct}}_k^{(r)} = \sum_{j \in \mathcal{R}} b_j s_{j k^*}$. -/
theorem invCotangentNum_eq_sum_sinRoot_of_one {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r)
    {b : ℕ → ℚ}
    (h1 : invCotangentNum n r 1 = ∑ j ∈ halfResidues n, (b j : ℂ) * sinRoot n (j : ℤ))
    {k : ℤ} (hk : IsCoprime k n) :
    invCotangentNum n r k =
      ∑ j ∈ halfResidues n, (b j : ℂ) * sinRoot n ((j : ℤ) * (invMod n k : ℤ)) := by
  have : NeZero n := ⟨by omega⟩
  have hcop_invk : IsCoprime (invMod n k : ℤ) n :=
    isCoprime_of_mul_modEq_one (mul_invMod_modEq hk)
  have h1_mem : (⟨invCotangentNum n r 1,
      invCotangentNum_mem_cycField hn hr isCoprime_one_left⟩ : cycField n) =
      ∑ j : halfResidues n, algebraMap ℚ (cycField n) (b j.1) *
        ⟨sinRoot n (j.1 : ℤ), sinRoot_mem_cycField n (j.1 : ℤ)⟩ := by
    apply Subtype.ext
    change invCotangentNum n r 1 =
      ((∑ j : halfResidues n, algebraMap ℚ (cycField n) (b j.1) *
        ⟨sinRoot n (j.1 : ℤ), sinRoot_mem_cycField n (j.1 : ℤ)⟩ : cycField n) : ℂ)
    have hq (q : ℚ) : ((algebraMap ℚ (cycField n) q : cycField n) : ℂ) = (q : ℂ) := rfl
    simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, hq]
    rw [Finset.sum_coe_sort (halfResidues n) (fun j ↦ (b j : ℂ) * sinRoot n (j : ℤ))]
    exact h1
  have hgal := congrArg (fun x : cycField n ↦ (galAut n hcop_invk x : ℂ)) h1_mem
  have hq (q : ℚ) : ((algebraMap ℚ (cycField n) q : cycField n) : ℂ) = (q : ℂ) := rfl
  rw [galAut_invCotangentNum hn hr hcop_invk isCoprime_one_left, one_mul] at hgal
  simp only [map_sum, IntermediateField.coe_sum, map_mul, IntermediateField.coe_mul,
    AlgEquiv.commutes, hq, galAut_sinRoot] at hgal
  have hmod : (invMod n (invMod n k : ℤ) : ℤ) ≡ k [ZMOD n] := by
    have hmul := mul_invMod_modEq hcop_invk
    have hmul' := mul_invMod_modEq hk
    calc (invMod n (invMod n k : ℤ) : ℤ)
        ≡ (k * (invMod n k : ℤ)) * (invMod n (invMod n k : ℤ) : ℤ) [ZMOD n] := by
          simpa using (hmul'.symm.mul_right (invMod n (invMod n k : ℤ) : ℤ))
      _ = k * ((invMod n k : ℤ) * (invMod n (invMod n k : ℤ) : ℤ)) := by ring
      _ ≡ k * 1 [ZMOD n] := hmul.mul_left k
      _ = k := mul_one k
  rw [← invCotangentNum_congr n r hmod, hgal, Finset.sum_coe_sort (halfResidues n)
    (fun j ↦ (b j : ℂ) * sinRoot n ((invMod n k : ℤ) * (j : ℤ)))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm (invMod n k : ℤ)]

/-- Galois transport from $k = 1$ to coprime $k$ (cosine case): if
$\widehat{\mathrm{ct}}_1^{(r)} = \sum_{j \in \mathcal{R}} b_j c_j$, then
$\widehat{\mathrm{ct}}_k^{(r)} = \sum_{j \in \mathcal{R}} b_j c_{j k^*}$. -/
theorem invCotangentNum_eq_sum_cosRoot_of_one {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r)
    {b : ℕ → ℚ}
    (h1 : invCotangentNum n r 1 = ∑ j ∈ halfResidues n, (b j : ℂ) * cosRoot n (j : ℤ))
    {k : ℤ} (hk : IsCoprime k n) :
    invCotangentNum n r k =
      ∑ j ∈ halfResidues n, (b j : ℂ) * cosRoot n ((j : ℤ) * (invMod n k : ℤ)) := by
  have : NeZero n := ⟨by omega⟩
  have hcop_invk : IsCoprime (invMod n k : ℤ) n :=
    isCoprime_of_mul_modEq_one (mul_invMod_modEq hk)
  have h1_mem : (⟨invCotangentNum n r 1,
      invCotangentNum_mem_cycField hn hr isCoprime_one_left⟩ : cycField n) =
      ∑ j : halfResidues n, algebraMap ℚ (cycField n) (b j.1) *
        ⟨cosRoot n (j.1 : ℤ), cosRoot_mem_cycField n (j.1 : ℤ)⟩ := by
    apply Subtype.ext
    change invCotangentNum n r 1 =
      ((∑ j : halfResidues n, algebraMap ℚ (cycField n) (b j.1) *
        ⟨cosRoot n (j.1 : ℤ), cosRoot_mem_cycField n (j.1 : ℤ)⟩ : cycField n) : ℂ)
    have hq (q : ℚ) : ((algebraMap ℚ (cycField n) q : cycField n) : ℂ) = (q : ℂ) := rfl
    simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, hq]
    rw [Finset.sum_coe_sort (halfResidues n) (fun j ↦ (b j : ℂ) * cosRoot n (j : ℤ))]
    exact h1
  have hgal := congrArg (fun x : cycField n ↦ (galAut n hcop_invk x : ℂ)) h1_mem
  have hq (q : ℚ) : ((algebraMap ℚ (cycField n) q : cycField n) : ℂ) = (q : ℂ) := rfl
  rw [galAut_invCotangentNum hn hr hcop_invk isCoprime_one_left, one_mul] at hgal
  simp only [map_sum, IntermediateField.coe_sum, map_mul, IntermediateField.coe_mul,
    AlgEquiv.commutes, hq, galAut_cosRoot] at hgal
  have hmod : (invMod n (invMod n k : ℤ) : ℤ) ≡ k [ZMOD n] := by
    have hmul := mul_invMod_modEq hcop_invk
    have hmul' := mul_invMod_modEq hk
    calc (invMod n (invMod n k : ℤ) : ℤ)
        ≡ (k * (invMod n k : ℤ)) * (invMod n (invMod n k : ℤ) : ℤ) [ZMOD n] := by
          simpa using (hmul'.symm.mul_right (invMod n (invMod n k : ℤ) : ℤ))
      _ = k * ((invMod n k : ℤ) * (invMod n (invMod n k : ℤ) : ℤ)) := by ring
      _ ≡ k * 1 [ZMOD n] := hmul.mul_left k
      _ = k := mul_one k
  rw [← invCotangentNum_congr n r hmod, hgal, Finset.sum_coe_sort (halfResidues n)
    (fun j ↦ (b j : ℂ) * cosRoot n ((invMod n k : ℤ) * (j : ℤ)))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm (invMod n k : ℤ)]

private lemma divCongrCount_prime_iff {p : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 ≤ p)
    {j : ℤ} (hj : IsCoprime j p) (l : halfResidues p) :
    divCongrCount p (j * (l.1 : ℤ)) =
      (if l = halfAbs hp3 (unitOfIsCoprime p hj)⁻¹ ∧
        halfResiduesUnit p (halfAbs hp3 (unitOfIsCoprime p hj)⁻¹) =
          (unitOfIsCoprime p hj)⁻¹ then 1 else 0) ∧
    divCongrCount p (-j * (l.1 : ℤ)) =
      (if l = halfAbs hp3 (unitOfIsCoprime p hj)⁻¹ ∧
        halfResiduesUnit p (halfAbs hp3 (unitOfIsCoprime p hj)⁻¹) =
          -(unitOfIsCoprime p hj)⁻¹ then 1 else 0) := by
  let uj : (ZMod p)ˣ := unitOfIsCoprime p hj
  let m₀ : halfResidues p := halfAbs hp3 uj⁻¹
  change divCongrCount p (j * (l.1 : ℤ)) =
      (if l = m₀ ∧ halfResiduesUnit p m₀ = uj⁻¹ then 1 else 0) ∧
    divCongrCount p (-j * (l.1 : ℤ)) =
      (if l = m₀ ∧ halfResiduesUnit p m₀ = -uj⁻¹ then 1 else 0)
  have hdivp : p.divisors.filter (fun q : ℕ ↦ 3 ≤ q) = {p} := by
    ext q
    rw [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_prime hp, Finset.mem_singleton]
    refine ⟨fun ⟨⟨hq1, _⟩, hq3⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨⟨Or.inr rfl, hp.ne_zero⟩, hp3⟩⟩
    rcases hq1 with rfl | rfl
    · omega
    · rfl
  have hfilter (x : ℤ) :
      divCongrCount p x = if x ≡ 1 [ZMOD (p : ℤ)] then 1 else 0 := by
    rw [divCongrCount_def]
    have hf : p.divisors.filter (fun q : ℕ ↦ 3 ≤ q ∧ x ≡ 1 [ZMOD (q : ℤ)]) =
        (p.divisors.filter (fun q : ℕ ↦ 3 ≤ q)).filter (fun q : ℕ ↦ x ≡ 1 [ZMOD (q : ℤ)]) := by
      ext q; simp only [Finset.mem_filter]; tauto
    rw [hf, hdivp, Finset.filter_singleton]
    split_ifs <;> simp
  rw [hfilter, hfilter]
  have h1 : (j * (l.1 : ℤ) ≡ 1 [ZMOD (p : ℤ)]) ↔ halfResiduesUnit p l = uj⁻¹ := by
    rw [← ZMod.intCast_eq_intCast_iff, Units.ext_iff, val_halfResiduesUnit,
      ← ZMod.inv_coe_unit, Int.cast_mul, Int.cast_natCast, Int.cast_one,
      ← val_unitOfIsCoprime p hj]
    change ((uj : ZMod p) * (l.1 : ZMod p) = 1) ↔ (l.1 : ZMod p) = (uj : ZMod p)⁻¹
    constructor
    · intro h
      have h' := congrArg ((uj : ZMod p)⁻¹ * ·) h
      rwa [← mul_assoc, ZMod.inv_mul_of_unit _ uj.isUnit, one_mul, mul_one] at h'
    · intro h; rw [h, ZMod.mul_inv_of_unit _ uj.isUnit]
  have h2 : (-j * (l.1 : ℤ) ≡ 1 [ZMOD (p : ℤ)]) ↔ halfResiduesUnit p l = -uj⁻¹ := by
    rw [← ZMod.intCast_eq_intCast_iff, Units.ext_iff, Units.val_neg, val_halfResiduesUnit,
      ← ZMod.inv_coe_unit, Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_one,
      ← val_unitOfIsCoprime p hj]
    change (-(uj : ZMod p) * (l.1 : ZMod p) = 1) ↔ (l.1 : ZMod p) = -(uj : ZMod p)⁻¹
    constructor
    · intro h
      have h' := congrArg ((-(uj : ZMod p)⁻¹) * ·) h
      rw [neg_mul, neg_mul, mul_neg, neg_neg, ← mul_assoc, ZMod.inv_mul_of_unit _ uj.isUnit,
        one_mul, mul_one] at h'
      exact h'
    · intro h; rw [h, neg_mul_neg, ZMod.mul_inv_of_unit _ uj.isUnit]
  refine ⟨?_, ?_⟩
  · by_cases hl : j * (l.1 : ℤ) ≡ 1 [ZMOD (p : ℤ)]
    · have hlu := h1.mp hl
      have hlm : l = m₀ := (halfAbs_eq_of_pm hp3 l (Or.inl hlu)).symm
      rw [ite_eq_left hl, ite_eq_left ⟨hlm, hlm ▸ hlu⟩]
    · rw [ite_eq_right hl, ite_eq_right (fun ⟨hlm, hm⟩ ↦ hl (h1.mpr (hlm ▸ hm)))]
  · by_cases hl : -j * (l.1 : ℤ) ≡ 1 [ZMOD (p : ℤ)]
    · have hlu := h2.mp hl
      have hlm : l = m₀ := (halfAbs_eq_of_pm hp3 l (Or.inr hlu)).symm
      rw [ite_eq_left hl, ite_eq_left ⟨hlm, hlm ▸ hlu⟩]
    · rw [ite_eq_right hl, ite_eq_right (fun ⟨hlm, hm⟩ ↦ hl (h2.mpr (hlm ▸ hm)))]

/-- For prime $p \ge 3$ and $\gcd(j, p) = 1$, $\widehat{s}_j = -s_{j^*} / p$. -/
theorem invSinRoot_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {j : ℤ} (hj : IsCoprime j p) :
    invSinRoot p j = -sinRoot p (invMod p j : ℤ) / (p : ℂ) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp0 : 0 < p := hp.pos
  let uj : (ZMod p)ˣ := unitOfIsCoprime p hj
  let m₀ : halfResidues p := halfAbs hp3 uj⁻¹
  have hcount_iff := fun l ↦ divCongrCount_prime_iff hp hp3 hj l
  rw [invSinRoot_def, ← Finset.sum_coe_sort (halfResidues p),
    Finset.sum_eq_single m₀ (fun l _ hne ↦ by
      rw [(hcount_iff l).1, (hcount_iff l).2, ite_eq_right (fun h ↦ hne h.1),
        ite_eq_right (fun h ↦ hne h.1)]
      simp) (fun hm ↦ absurd (Finset.mem_univ m₀) hm)]
  rw [(hcount_iff m₀).1, (hcount_iff m₀).2]
  rcases halfAbs_unit_pm hp3 uj⁻¹ with hplus | hminus
  · have hne : ¬ (m₀ = m₀ ∧ halfResiduesUnit p m₀ = -uj⁻¹) := fun ⟨_, hm⟩ ↦ by
      rw [hplus] at hm
      have : (2 : ZMod p) = 0 := by
        have hv := congrArg Units.val hm
        have hv' := congrArg (· * (uj : ZMod p)) hv
        simp at hv'
        linear_combination hv'
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp this
      have := Nat.le_of_dvd (by decide) hdvd
      omega
    rw [ite_eq_left ⟨rfl, hplus⟩, ite_eq_right hne]
    have hs_eq : sinRoot p (m₀.1 : ℤ) = sinRoot p (invMod p j : ℤ) := by
      refine sinRoot_congr hp0 ?_
      rw [← ZMod.intCast_eq_intCast_iff]
      simp only [Int.cast_natCast, natCast_invMod_zmod]
      have hv := congrArg Units.val hplus
      simpa [uj, val_halfResiduesUnit, ← ZMod.inv_coe_unit] using hv
    rw [hs_eq]; push_cast; ring
  · have hne : ¬ (m₀ = m₀ ∧ halfResiduesUnit p m₀ = uj⁻¹) := fun ⟨_, hm⟩ ↦ by
      rw [hminus] at hm
      have : (2 : ZMod p) = 0 := by
        have hv := congrArg Units.val hm
        have hv' := congrArg (· * (uj : ZMod p)) hv
        simp at hv'
        linear_combination -hv'
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp this
      have := Nat.le_of_dvd (by decide) hdvd
      omega
    rw [ite_eq_right hne, ite_eq_left ⟨rfl, hminus⟩]
    have hs_eq : sinRoot p (m₀.1 : ℤ) = -sinRoot p (invMod p j : ℤ) := by
      rw [← sinRoot_neg]
      refine sinRoot_congr hp0 ?_
      rw [← ZMod.intCast_eq_intCast_iff]
      simp only [Int.cast_natCast, Int.cast_neg, natCast_invMod_zmod]
      have hv := congrArg Units.val hminus
      simpa [uj, val_halfResiduesUnit, ← ZMod.inv_coe_unit] using hv
    rw [hs_eq]; push_cast; ring

/-- For prime $p \ge 3$ and $\gcd(j, p) = 1$, $\widehat{c}_j = (c_{j^*} - 2) / p$. -/
theorem invCosRoot_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {j : ℤ} (hj : IsCoprime j p) :
    invCosRoot p j = (cosRoot p (invMod p j : ℤ) - 2) / (p : ℂ) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp0 : 0 < p := hp.pos
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  let uj : (ZMod p)ˣ := unitOfIsCoprime p hj
  let m₀ : halfResidues p := halfAbs hp3 uj⁻¹
  have hcount_iff := fun l ↦ divCongrCount_prime_iff hp hp3 hj l
  have hsum_cos : ∑ l ∈ halfResidues p, cosRoot p (l : ℤ) = -1 := by
    have hr1 := ZMod.ramanujanSum_eq_sum_units (N := p) 1
    rw [ZMod.ramanujanSum_one, ArithmeticFunction.moebius_apply_prime hp] at hr1
    rw [sum_units_eq_sum_halfResidues hp3] at hr1
    have hterm_eq : ∀ l : halfResidues p,
        ZMod.stdAddChar (1 * ((halfResiduesUnit p l : (ZMod p)ˣ) : ZMod p)) +
          ZMod.stdAddChar (1 * ((-halfResiduesUnit p l : (ZMod p)ˣ) : ZMod p)) =
        cosRoot p (l.1 : ℤ) := by
      intro l
      rw [one_mul, one_mul, ← zetaCyc_zpow_val_eq_stdAddChar, ← zetaCyc_zpow_val_eq_stdAddChar]
      have hz1 : (zetaCyc p) ^ (((halfResiduesUnit p l : (ZMod p)ˣ) : ZMod p).val : ℤ) =
          (zetaCyc p) ^ (l.1 : ℤ) := by
        rw [val_halfResiduesUnit, ZMod.val_natCast_of_lt (pos_and_lt_of_mem_halfResidues hp3 l.2).2]
      have hz2 : (zetaCyc p) ^ (((-halfResiduesUnit p l : (ZMod p)ˣ) : ZMod p).val : ℤ) =
          (zetaCyc p) ^ (-(l.1 : ℤ)) := by
        refine zetaCyc_zpow_congr hp0 ?_
        rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val, Units.val_neg,
          val_halfResiduesUnit, Int.cast_neg, Int.cast_natCast]
      rw [hz1, hz2, cosRoot_def]
    simp_rw [hterm_eq] at hr1
    rw [← Finset.sum_coe_sort (halfResidues p) (fun l ↦ cosRoot p (l : ℤ))]
    simpa using hr1.symm
  rw [invCosRoot_def]
  have hsplit :
      (∑ l ∈ halfResidues p,
        (((divCongrCount p (j * (l : ℤ)) : ℚ) +
          (divCongrCount p (-j * (l : ℤ)) : ℚ) + rhoParity p) : ℂ) * cosRoot p (l : ℤ)) =
      (∑ l ∈ halfResidues p,
        (((divCongrCount p (j * (l : ℤ)) : ℚ) +
          (divCongrCount p (-j * (l : ℤ)) : ℚ)) : ℂ) * cosRoot p (l : ℤ)) +
      (rhoParity p : ℂ) * ∑ l ∈ halfResidues p, cosRoot p (l : ℤ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    push_cast; ring
  rw [hsplit, hsum_cos, rhoParity_def, ite_eq_left hp_odd, ← Finset.sum_coe_sort (halfResidues p),
    Finset.sum_eq_single m₀ (fun l _ hne ↦ by
      rw [(hcount_iff l).1, (hcount_iff l).2, ite_eq_right (fun h ↦ hne h.1),
        ite_eq_right (fun h ↦ hne h.1)]
      simp) (fun hm ↦ absurd (Finset.mem_univ m₀) hm)]
  rw [(hcount_iff m₀).1, (hcount_iff m₀).2]
  have hc_eq : cosRoot p (m₀.1 : ℤ) = cosRoot p (invMod p j : ℤ) := by
    rcases halfAbs_unit_pm hp3 uj⁻¹ with hplus | hminus
    · refine cosRoot_congr hp0 ?_
      rw [← ZMod.intCast_eq_intCast_iff]
      simp only [Int.cast_natCast, natCast_invMod_zmod]
      have hv := congrArg Units.val hplus
      simpa [uj, val_halfResiduesUnit, ← ZMod.inv_coe_unit] using hv
    · rw [← cosRoot_neg]
      refine cosRoot_congr hp0 ?_
      rw [← ZMod.intCast_eq_intCast_iff]
      simp only [Int.cast_neg, Int.cast_natCast, natCast_invMod_zmod]
      have hv := congrArg Units.val hminus
      simpa [uj, val_halfResiduesUnit, ← ZMod.inv_coe_unit, neg_eq_iff_eq_neg] using hv
  rcases halfAbs_unit_pm hp3 uj⁻¹ with hplus | hminus
  · have hne : ¬ (m₀ = m₀ ∧ halfResiduesUnit p m₀ = -uj⁻¹) := fun ⟨_, hm⟩ ↦ by
      rw [hplus] at hm
      have : (2 : ZMod p) = 0 := by
        have hv := congrArg Units.val hm
        have hv' := congrArg (· * (uj : ZMod p)) hv
        simp at hv'
        linear_combination hv'
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp this
      have := Nat.le_of_dvd (by decide) hdvd; omega
    rw [ite_eq_left ⟨rfl, hplus⟩, ite_eq_right hne, hc_eq]
    push_cast; ring
  · have hne : ¬ (m₀ = m₀ ∧ halfResiduesUnit p m₀ = uj⁻¹) := fun ⟨_, hm⟩ ↦ by
      rw [hminus] at hm
      have : (2 : ZMod p) = 0 := by
        have hv := congrArg Units.val hm
        have hv' := congrArg (· * (uj : ZMod p)) hv
        simp at hv'
        linear_combination -hv'
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp this
      have := Nat.le_of_dvd (by decide) hdvd; omega
    rw [ite_eq_right hne, ite_eq_left ⟨rfl, hminus⟩, hc_eq]
    push_cast; ring


end Papers.arxiv_2503_01349
