module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaonan Dong, Tanvi Wadhawan, "A Note on
   the Constants in Inverse Trace Inequalities for Polynomials Orthogonal to Lower-Order
   Subspaces", arXiv:2512.14570, https://arxiv.org/abs/2512.14570, DOI:
   https://doi.org/10.1007/s10915-026-03422-5. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_14570.Defs

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Inverse Trace Inequality on a 1D Interval

This module formalizes the one-dimensional inverse trace inequality for polynomials orthogonal to
lower-order subspaces on a finite interval $[a, b]$, together with its orthonormal Legendre basis
expansion, rank-one face mass matrix, spectral radius, affine scaling, right-endpoint symmetry,
and sharpness.

## Main declarations

- `legendreBasis`, `legendreCoeff`: $L^2([-1, 1])$-orthonormal Legendre basis $\{\psi_k\}_{k \ge 0}$
  and expansion coefficients.
- `legendreBasis_expansion`, `l2ProjIcc_ref_eq_sum`, `sub_l2ProjIcc_ref_eq_sum`,
  `integral_sq_sub_l2ProjIcc_ref`: Legendre expansion, exact $L^2$-projection formula, and
  Parseval identity on $[-1, 1]$.
- `intervalFaceMatrix`, `intervalSpectralRadius`, `sum_sq_legendreBasis_neg_one`,
  `interval_inverse_trace_ref`: rank-one face mass matrix $L_{ij} = \psi_i(-1)\psi_j(-1)$,
  spectral radius $\rho(L) = \frac{(p - n)(p + n + 2)}{2}$, and reference-interval bound.
- `interval_inverse_trace_inequality`, `interval_inverse_trace_inequality_right`,
  `interval_inverse_trace_sharp`: the inverse trace inequality on an arbitrary interval $[a, b]$
  at both endpoints and exact attainment of the constant.

## Source correspondence

- `Inverse_estimate.tex`: 1D interval specialization of Theorem 1.1 (corresponding to the
  commented-out 1D section in `Inverse_estimate.tex`).
-/

public section

namespace Papers.arxiv_2512_14570

open MeasureTheory Polynomial

/-! ### Orthonormal Legendre basis on $[-1, 1]$ -/

/-- The $k$-th $L^2([-1, 1])$-orthonormal Legendre polynomial
$\psi_k(x) = \sqrt{\frac{2k + 1}{2}} P_k^{(0, 0)}(x)$. -/
noncomputable def legendreBasis (k : ℕ) : ℝ → ℝ :=
  fun x ↦ (weightedJacobiPoly 0 k).eval x

/-- Unfolding identity for `legendreBasis`. -/
theorem legendreBasis_def (k : ℕ) :
    legendreBasis k = fun x ↦ (weightedJacobiPoly 0 k).eval x := by
  unfold legendreBasis; rfl

/-- Pointwise evaluation of `legendreBasis`. -/
@[simp]
theorem legendreBasis_apply (k : ℕ) (x : ℝ) :
    legendreBasis k x = (weightedJacobiPoly 0 k).eval x := by
  rw [legendreBasis_def]

/-- Each orthonormal Legendre basis function $\psi_k$ belongs to $\mathbb{P}_k(\mathbb{R})$. -/
theorem legendreBasis_mem_polySubspace1D (k : ℕ) :
    legendreBasis k ∈ polySubspace1D k := by
  rw [polySubspace1D_ofNat, Polynomial.mem_polyFunSubmodule_real_iff]
  refine ⟨weightedJacobiPoly 0 k, ?_, fun x ↦ legendreBasis_apply k x⟩
  rw [Polynomial.mem_degreeLE]
  exact Polynomial.degree_le_natDegree.trans
    (WithBot.coe_le_coe.mpr (natDegree_weightedJacobiPoly_le 0 k))

/-- Endpoint value $\psi_k(-1) = (-1)^k \sqrt{(2k + 1) / 2}$. -/
theorem legendreBasis_eval_neg_one (k : ℕ) :
    legendreBasis k (-1) = (-1 : ℝ) ^ k * Real.sqrt (((2 * k + 1 : ℕ) : ℝ) / 2) := by
  rw [legendreBasis_apply, eval_neg_one_weightedJacobiPoly]

/-- Endpoint value $\psi_k(1) = \sqrt{(2k + 1) / 2}$. -/
theorem legendreBasis_eval_one (k : ℕ) :
    legendreBasis k 1 = Real.sqrt (((2 * k + 1 : ℕ) : ℝ) / 2) := by
  rw [legendreBasis_apply, weightedJacobiPoly_def, eval_mul, eval_C, eval_one_jacobiPoly,
    Nat.cast_zero, zero_add, Ring.choose_natCast, Nat.choose_self, Nat.cast_one, mul_one]

/-- $L^2([-1, 1])$-orthonormality of the Legendre basis:
$\int_{-1}^1 \psi_k(x) \psi_l(x)\, dx = \delta_{kl}$. -/
theorem integral_legendreBasis_mul (k l : ℕ) :
    ∫ x in Set.Icc (-1 : ℝ) 1, legendreBasis k x * legendreBasis l x =
      if k = l then 1 else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  simpa [legendreBasis_apply] using integral_weightedJacobiPoly_mul 0 k l

/-! ### Spanning, Legendre expansion, and $L^2([-1, 1])$-projection -/

/-- The $k$-th Legendre expansion coefficient $\xi_k = \int_{-1}^1 \xi(x)\psi_k(x)\, dx$. -/
noncomputable def legendreCoeff (ξ : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ x in Set.Icc (-1 : ℝ) 1, ξ x * legendreBasis k x

/-- Unfolding identity for `legendreCoeff`. -/
theorem legendreCoeff_def (ξ : ℝ → ℝ) (k : ℕ) :
    legendreCoeff ξ k = ∫ x in Set.Icc (-1 : ℝ) 1, ξ x * legendreBasis k x := by
  unfold legendreCoeff; rfl

private lemma continuous_legendreBasis (k : ℕ) : Continuous (legendreBasis k) :=
  continuous_of_mem_polySubspace1D (legendreBasis_mem_polySubspace1D k)

private lemma continuous_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_Icc {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ x in Set.Icc (-1 : ℝ) 1, ∑ i ∈ s, f i x =
      ∑ i ∈ s, ∫ x in Set.Icc (-1 : ℝ) 1, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Continuous (fun x ↦ ∑ i ∈ s, f i x) :=
      continuous_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [MeasureTheory.integral_add (hfa.continuousOn.integrableOn_compact isCompact_Icc)
      (hfs.continuousOn.integrableOn_compact isCompact_Icc),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_sum_legendreBasis_mul {ι : Type*} (s : Finset ι) (c : ι → ℝ) (f : ι → ℕ)
    (l : ℕ) :
    ∫ x in Set.Icc (-1 : ℝ) 1, (∑ k ∈ s, c k * legendreBasis (f k) x) * legendreBasis l x =
      ∑ k ∈ s, c k * (if f k = l then 1 else 0) := by
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finset_sum_Icc]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [MeasureTheory.integral_const_mul, integral_legendreBasis_mul]
  · intro k _
    exact continuous_const.mul ((continuous_legendreBasis (f k)).mul (continuous_legendreBasis l))

/-- The orthonormal Legendre polynomials $\{\psi_0, \dots, \psi_p\}$ are linearly independent in
$\mathbb{P}_p(\mathbb{R})$. -/
theorem linearIndependent_legendreBasis (p : ℕ) :
    LinearIndependent ℝ (fun k : Fin (p + 1) ↦
      (⟨legendreBasis k,
        polySubspace1D_mono (by omega) (legendreBasis_mem_polySubspace1D k)⟩ :
        polySubspace1D p)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc l
  have hfun : ∀ x : ℝ, ∑ k : Fin (p + 1), c k * legendreBasis k x = 0 := by
    intro x
    have hval := congrFun (congrArg Subtype.val hc) x
    simpa [Submodule.coe_sum, Finset.sum_apply, smul_eq_mul] using hval
  have hint :
      ∫ x in Set.Icc (-1 : ℝ) 1,
        (∑ k : Fin (p + 1), c k * legendreBasis k x) * legendreBasis l x = 0 := by
    simp_rw [hfun, zero_mul, integral_zero]
  rw [integral_sum_legendreBasis_mul] at hint
  have hcollapse :
      ∑ k : Fin (p + 1), c k * (if (k : ℕ) = (l : ℕ) then (1 : ℝ) else 0) = c l := by
    rw [Finset.sum_eq_single l]
    · simp
    · intro k _ hkl
      have hne : (k : ℕ) ≠ (l : ℕ) := fun h ↦ hkl (Fin.ext h)
      simp [hne]
    · intro hl; exact (hl (Finset.mem_univ l)).elim
  rwa [hcollapse] at hint

/-- Every polynomial $\xi \in \mathbb{P}_p(\mathbb{R})$ expands uniquely in the orthonormal
Legendre basis as $\xi(x) = \sum_{k=0}^p \xi_k \psi_k(x)$. -/
theorem legendreBasis_expansion {p : ℕ} {ξ : ℝ → ℝ} (hξ : ξ ∈ polySubspace1D p) :
    ξ = fun x ↦ ∑ k ∈ Finset.range (p + 1), legendreCoeff ξ k * legendreBasis k x := by
  let v : Fin (p + 1) → polySubspace1D p := fun k ↦
    ⟨legendreBasis k, polySubspace1D_mono (by omega) (legendreBasis_mem_polySubspace1D k)⟩
  have hli : LinearIndependent ℝ v := linearIndependent_legendreBasis p
  have hfinrank : Module.finrank ℝ (polySubspace1D p) = p + 1 := by
    rw [polySubspace1D_ofNat, Module.finrank_polyFunSubmodule, Module.finrank_self, add_comm,
      Nat.choose_succ_self_right]
  have hcard : Fintype.card (Fin (p + 1)) = Module.finrank ℝ (polySubspace1D p) := by
    rw [Fintype.card_fin, hfinrank]
  let b := basisOfLinearIndependentOfCardEqFinrank hli hcard
  let c : Fin (p + 1) → ℝ := fun k ↦ b.repr ⟨ξ, hξ⟩ k
  have hexp_fin : ξ = fun x ↦ ∑ k : Fin (p + 1), c k * legendreBasis k x := by
    have hsum := b.sum_repr ⟨ξ, hξ⟩
    funext x
    have hx := congrFun (congrArg Subtype.val hsum) x
    simpa [b, c, v, Submodule.coe_sum, Finset.sum_apply, smul_eq_mul] using hx.symm
  have hcoeff : ∀ l : Fin (p + 1), legendreCoeff ξ l = c l := by
    intro l
    rw [legendreCoeff_def, hexp_fin]
    change ∫ x in Set.Icc (-1 : ℝ) 1,
      (∑ k : Fin (p + 1), c k * legendreBasis k x) * legendreBasis l x = c l
    rw [integral_sum_legendreBasis_mul]
    rw [Finset.sum_eq_single l]
    · simp
    · intro k _ hkl
      have hne : (k : ℕ) ≠ (l : ℕ) := fun h ↦ hkl (Fin.ext h)
      simp [hne]
    · intro hl; exact (hl (Finset.mem_univ l)).elim
  funext x
  conv_lhs => rw [hexp_fin]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hcoeff k]

private lemma sum_legendre_mem_polySubspace1D (c : ℕ → ℝ) {n : ℤ} (hn : -1 ≤ n) :
    (fun x ↦ ∑ k ∈ Finset.range (n + 1).toNat, c k * legendreBasis k x) ∈ polySubspace1D n := by
  by_cases h0 : 0 ≤ n
  · have hsum : (fun x ↦ ∑ k ∈ Finset.range (n + 1).toNat, c k * legendreBasis k x) =
        ∑ k ∈ Finset.range (n + 1).toNat, c k • legendreBasis k := by
      funext x; simp [Finset.sum_apply, smul_eq_mul]
    rw [hsum]
    refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ (c k) ?_
    rw [Finset.mem_range] at hk
    have hkn : (k : ℤ) ≤ n := by omega
    exact polySubspace1D_mono hkn (legendreBasis_mem_polySubspace1D k)
  · have hn1 : n = -1 := by omega
    subst hn1
    simp [polySubspace1D_neg_one]
    rfl

private lemma range_split_Icc (p : ℕ) {n : ℤ} (hnp : n ≤ p) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range (p + 1), f k =
      ∑ k ∈ Finset.range (n + 1).toNat, f k +
        ∑ k ∈ Finset.Icc (n + 1).toNat p, f k := by
  set m : ℕ := (n + 1).toNat
  have hmp : m ≤ p + 1 := by omega
  have hdisj : Disjoint (Finset.range m) (Finset.Icc m p) :=
    Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Icc] at hk1 hk2; omega
  rw [← Finset.sum_union hdisj]
  congr 1
  ext k
  simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
  omega

/-- Exact Legendre-series formula for the $L^2([-1, 1])$-projection $\Pi_{[-1, 1]}^n \xi$ of a
polynomial $\xi \in \mathbb{P}_p(\mathbb{R})$. -/
theorem l2ProjIcc_ref_eq_sum {p : ℕ} {n : ℤ} (hn : -1 ≤ n) (hnp : n ≤ p)
    {ξ : ℝ → ℝ} (hξ : ξ ∈ polySubspace1D p) :
    l2ProjIcc (-1) 1 n ξ =
      fun x ↦ ∑ k ∈ Finset.range (n + 1).toNat, legendreCoeff ξ k * legendreBasis k x := by
  symm
  refine eq_l2ProjIcc_of_ortho (by norm_num : (-1 : ℝ) < 1) n
    (continuous_of_mem_polySubspace1D hξ).continuousOn
    (sum_legendre_mem_polySubspace1D (legendreCoeff ξ) hn) fun q hq ↦ ?_
  have hsub : ∀ x : ℝ,
      ξ x - ∑ k ∈ Finset.range (n + 1).toNat, legendreCoeff ξ k * legendreBasis k x =
        ∑ k ∈ Finset.Icc (n + 1).toNat p, legendreCoeff ξ k * legendreBasis k x := by
    intro x
    have hexp := congrFun (legendreBasis_expansion hξ) x
    rw [hexp, range_split_Icc p hnp (fun k ↦ legendreCoeff ξ k * legendreBasis k x)]
    ring
  simp_rw [hsub]
  by_cases h0 : 0 ≤ n
  · set m : ℕ := n.toNat
    have hm_eq : (m : ℤ) = n := Int.toNat_of_nonneg h0
    have hm_succ : (n + 1).toNat = m + 1 := by omega
    have hq_nat : q ∈ polySubspace1D m := by rwa [hm_eq]
    have hq_exp := legendreBasis_expansion hq_nat
    have hrew : ∀ x : ℝ,
        (∑ k ∈ Finset.Icc (n + 1).toNat p, legendreCoeff ξ k * legendreBasis k x) * q x =
          ∑ l ∈ Finset.range (m + 1), legendreCoeff q l *
            ((∑ k ∈ Finset.Icc (n + 1).toNat p, legendreCoeff ξ k * legendreBasis k x) *
              legendreBasis l x) := by
      intro x
      rw [congrFun hq_exp x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    simp_rw [hrew]
    rw [integral_finset_sum_Icc]
    · refine Finset.sum_eq_zero fun l hl ↦ ?_
      rw [MeasureTheory.integral_const_mul, integral_sum_legendreBasis_mul]
      have hinner :
          ∑ k ∈ Finset.Icc (n + 1).toNat p,
            legendreCoeff ξ k * (if k = l then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        simp only [Finset.mem_Icc] at hk
        simp only [Finset.mem_range] at hl
        have hne : k ≠ l := by omega
        simp [hne]
      rw [hinner, mul_zero]
    · intro l _
      refine continuous_const.mul ((continuous_finset_sum_real _ fun k _ ↦ ?_).mul
        (continuous_legendreBasis l))
      exact continuous_const.mul (continuous_legendreBasis k)
  · have hn1 : n = -1 := by omega
    subst hn1
    rw [polySubspace1D_neg_one, Submodule.mem_bot] at hq
    simp [hq]

/-- Exact Legendre-series formula for the projection error $\theta = \xi - \Pi_{[-1, 1]}^n \xi$. -/
theorem sub_l2ProjIcc_ref_eq_sum {p : ℕ} {n : ℤ} (hn : -1 ≤ n) (hnp : n ≤ p)
    {ξ : ℝ → ℝ} (hξ : ξ ∈ polySubspace1D p) :
    ξ - l2ProjIcc (-1) 1 n ξ =
      fun x ↦ ∑ k ∈ Finset.Icc (n + 1).toNat p, legendreCoeff ξ k * legendreBasis k x := by
  funext x
  rw [Pi.sub_apply, congrFun (legendreBasis_expansion hξ) x,
    congrFun (l2ProjIcc_ref_eq_sum hn hnp hξ) x,
    range_split_Icc p hnp (fun k ↦ legendreCoeff ξ k * legendreBasis k x)]
  ring

/-- Parseval identity on $[-1, 1]$ for the projection error $\theta = \xi - \Pi_{[-1, 1]}^n \xi$:
$\|\theta\|_{L^2([-1, 1])}^2 = \sum_{k=n+1}^p \xi_k^2$. -/
theorem integral_sq_sub_l2ProjIcc_ref {p : ℕ} {n : ℤ} (hn : -1 ≤ n) (hnp : n ≤ p)
    {ξ : ℝ → ℝ} (hξ : ξ ∈ polySubspace1D p) :
    ∫ x in Set.Icc (-1 : ℝ) 1, (ξ x - l2ProjIcc (-1) 1 n ξ x) ^ 2 =
      ∑ k ∈ Finset.Icc (n + 1).toNat p, (legendreCoeff ξ k) ^ 2 := by
  set s := Finset.Icc (n + 1).toNat p
  have hsub : ∀ x : ℝ,
      (ξ x - l2ProjIcc (-1) 1 n ξ x) ^ 2 =
        ∑ l ∈ s, legendreCoeff ξ l *
          ((∑ k ∈ s, legendreCoeff ξ k * legendreBasis k x) * legendreBasis l x) := by
    intro x
    have hx := congrFun (sub_l2ProjIcc_ref_eq_sum hn hnp hξ) x
    rw [Pi.sub_apply] at hx
    rw [hx, sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [hsub]
  rw [integral_finset_sum_Icc]
  · refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [MeasureTheory.integral_const_mul, integral_sum_legendreBasis_mul]
    rw [Finset.sum_eq_single l]
    · simp [sq]
    · intro k _ hkl; simp [hkl]
    · intro hnl; exact (hnl hl).elim
  · intro l _
    refine continuous_const.mul ((continuous_finset_sum_real _ fun k _ ↦ ?_).mul
      (continuous_legendreBasis l))
    exact continuous_const.mul (continuous_legendreBasis k)

/-! ### Face mass matrix $L$ and spectral radius on $[-1, 1]$ -/

/-- The $(i, j)$ entry of the rank-one 1D face mass matrix
$L_{ij} = \psi_i(-1)\psi_j(-1)$. -/
noncomputable def intervalFaceMatrix (i j : ℕ) : ℝ :=
  legendreBasis i (-1) * legendreBasis j (-1)

/-- Unfolding identity for `intervalFaceMatrix`. -/
theorem intervalFaceMatrix_def (i j : ℕ) :
    intervalFaceMatrix i j = legendreBasis i (-1) * legendreBasis j (-1) := by
  unfold intervalFaceMatrix; rfl

/-- Explicit closed form for the face mass matrix entries:
$L_{ij} = (-1)^{i + j} \sqrt{\frac{(2i + 1)(2j + 1)}{4}}$. -/
theorem intervalFaceMatrix_eq (i j : ℕ) :
    intervalFaceMatrix i j =
      (-1 : ℝ) ^ (i + j) *
        Real.sqrt (((2 * i + 1 : ℕ) : ℝ) * ((2 * j + 1 : ℕ) : ℝ) / 4) := by
  rw [intervalFaceMatrix_def, legendreBasis_eval_neg_one, legendreBasis_eval_neg_one]
  have hsqrt :
      Real.sqrt (((2 * i + 1 : ℕ) : ℝ) / 2) * Real.sqrt (((2 * j + 1 : ℕ) : ℝ) / 2) =
        Real.sqrt (((2 * i + 1 : ℕ) : ℝ) * ((2 * j + 1 : ℕ) : ℝ) / 4) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; ring
  calc (-1 : ℝ) ^ i * Real.sqrt (((2 * i + 1 : ℕ) : ℝ) / 2) *
        ((-1 : ℝ) ^ j * Real.sqrt (((2 * j + 1 : ℕ) : ℝ) / 2))
      = ((-1 : ℝ) ^ i * (-1 : ℝ) ^ j) *
          (Real.sqrt (((2 * i + 1 : ℕ) : ℝ) / 2) *
            Real.sqrt (((2 * j + 1 : ℕ) : ℝ) / 2)) := by ring
    _ = (-1 : ℝ) ^ (i + j) *
          Real.sqrt (((2 * i + 1 : ℕ) : ℝ) * ((2 * j + 1 : ℕ) : ℝ) / 4) := by
        rw [← pow_add, hsqrt]

/-- Quadratic form identity $|\theta(-1)|^2 = \Theta^\top L \Theta$ for
$\theta = \xi - \Pi_{[-1, 1]}^n \xi$. -/
theorem sq_abs_sub_l2ProjIcc_ref_neg_one {p : ℕ} {n : ℤ} (hn : -1 ≤ n) (hnp : n ≤ p)
    {ξ : ℝ → ℝ} (hξ : ξ ∈ polySubspace1D p) :
    |ξ (-1) - l2ProjIcc (-1) 1 n ξ (-1)| ^ 2 =
      ∑ i ∈ Finset.Icc (n + 1).toNat p, ∑ j ∈ Finset.Icc (n + 1).toNat p,
        legendreCoeff ξ i * intervalFaceMatrix i j * legendreCoeff ξ j := by
  have hx := congrFun (sub_l2ProjIcc_ref_eq_sum hn hnp hξ) (-1)
  rw [Pi.sub_apply] at hx
  rw [sq_abs, hx]
  simp_rw [intervalFaceMatrix_def]
  exact (rankOne_quadForm_eq_sq (Finset.Icc (n + 1).toNat p)
    (fun k ↦ legendreBasis k (-1)) (legendreCoeff ξ)).symm

/-- Spectral radius of the rank-one 1D face mass matrix:
$\rho(L) = \frac{(p - n)(p + n + 2)}{2}$. -/
noncomputable def intervalSpectralRadius (p : ℕ) (n : ℤ) : ℝ :=
  ((p : ℝ) - n) * ((p : ℝ) + n + 2) / 2

/-- Unfolding identity for `intervalSpectralRadius`. -/
theorem intervalSpectralRadius_def (p : ℕ) (n : ℤ) :
    intervalSpectralRadius p n = ((p : ℝ) - n) * ((p : ℝ) + n + 2) / 2 := by
  unfold intervalSpectralRadius; rfl

/-- Exact trace/eigenvalue sum for the rank-one face mass matrix:
$\sum_{k=n+1}^p \psi_k(-1)^2 = \rho(L) = \frac{(p - n)(p + n + 2)}{2}$. -/
theorem sum_sq_legendreBasis_neg_one (p : ℕ) {n : ℤ} (hn : -1 ≤ n) (hnp : n ≤ p) :
    ∑ k ∈ Finset.Icc (n + 1).toNat p, (legendreBasis k (-1)) ^ 2 =
      intervalSpectralRadius p n := by
  have hterm : ∀ k : ℕ, (legendreBasis k (-1)) ^ 2 = (2 * (k : ℝ) + (1 : ℕ)) / 2 := by
    intro k
    rw [legendreBasis_eval_neg_one, mul_pow, ← pow_mul, mul_comm k 2, pow_mul,
      neg_one_sq, one_pow, one_mul, Real.sq_sqrt (by positivity)]
    push_cast; ring
  simp_rw [hterm]
  rw [← Finset.sum_div, sum_linear_weights 1 p hn hnp, intervalSpectralRadius_def]
  push_cast; ring

/-- Reference-interval inverse trace inequality on $\hat{T} = [-1, 1]$:
$|\theta(-1)|^2 \le \frac{(p - n)(p + n + 2)}{2} \|\theta\|_{L^2([-1, 1])}^2$. -/
theorem interval_inverse_trace_ref (p : ℕ) {n : ℤ} (hn : -1 ≤ n) (hnp : n ≤ p)
    {ξ : ℝ → ℝ} (hξ : ξ ∈ polySubspace1D p) :
    |ξ (-1) - l2ProjIcc (-1) 1 n ξ (-1)| ^ 2 ≤
      ((p : ℝ) - n) * ((p : ℝ) + n + 2) / 2 *
        ∫ x in Set.Icc (-1 : ℝ) 1, (ξ x - l2ProjIcc (-1) 1 n ξ x) ^ 2 := by
  rw [sq_abs_sub_l2ProjIcc_ref_neg_one hn hnp hξ, integral_sq_sub_l2ProjIcc_ref hn hnp hξ,
    ← intervalSpectralRadius_def, ← sum_sq_legendreBasis_neg_one p hn hnp]
  simp_rw [intervalFaceMatrix_def]
  exact rankOne_quadForm_le (Finset.Icc (n + 1).toNat p)
    (fun k ↦ legendreBasis k (-1)) (legendreCoeff ξ)

/-! ### Affine scaling to $[a, b]$ and Theorem 3.1 -/

private lemma comp_affine_mem_polySubspace1D (c d : ℝ) {n : ℤ} {f : ℝ → ℝ}
    (hf : f ∈ polySubspace1D n) :
    (fun x ↦ f (c + d * x)) ∈ polySubspace1D n := by
  rw [polySubspace1D_def] at hf ⊢
  split_ifs at hf ⊢ with hn
  · rw [Polynomial.mem_polyFunSubmodule_real_iff] at hf ⊢
    rcases hf with ⟨P, hP, hfP⟩
    refine ⟨P.comp (C c + C d * X), ?_, fun x ↦ ?_⟩
    · rw [Polynomial.mem_degreeLE] at hP ⊢
      have hlin : (C c + C d * X).natDegree ≤ 1 := by compute_degree!
      have hPnat : P.natDegree ≤ n.toNat := Polynomial.natDegree_le_of_degree_le hP
      exact Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr
        (natDegree_comp_le.trans ((Nat.mul_le_mul hPnat hlin).trans (mul_one _).le)))
    · rw [hfP, eval_comp, eval_add, eval_C, eval_mul, eval_C, eval_X]
  · rw [Submodule.mem_bot] at hf ⊢
    funext x; simp [hf]

private lemma setIntegral_Icc_eq_affine_ref {a b : ℝ} (hab : a < b) (g : ℝ → ℝ) :
    ∫ x in Set.Icc a b, g x =
      ((b - a) / 2) * ∫ t in Set.Icc (-1 : ℝ) 1, g ((a + b) / 2 + ((b - a) / 2) * t) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab.le,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hc : (b - a) / 2 ≠ 0 := by linarith
  have hsub := intervalIntegral.integral_comp_mul_add g (a := (-1 : ℝ)) (b := 1)
    (c := (b - a) / 2) (d := (a + b) / 2) hc
  have h1 : (b - a) / 2 * (-1 : ℝ) + (a + b) / 2 = a := by ring
  have h2 : (b - a) / 2 * (1 : ℝ) + (a + b) / 2 = b := by ring
  rw [h1, h2, smul_eq_mul] at hsub
  have hcomm :
      ∫ t in (-1 : ℝ)..1, g ((a + b) / 2 + (b - a) / 2 * t) =
        ∫ t in (-1 : ℝ)..1, g ((b - a) / 2 * t + (a + b) / 2) := by
    congr 1; funext t; rw [add_comm]
  rw [hcomm, hsub, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

private lemma l2ProjIcc_comp_affine_ref {a b : ℝ} (hab : a < b) (n : ℤ)
    {ξ : ℝ → ℝ} (hξ : ContinuousOn ξ (Set.Icc a b)) :
    (fun t ↦ l2ProjIcc a b n ξ ((a + b) / 2 + ((b - a) / 2) * t)) =
      l2ProjIcc (-1) 1 n (fun t ↦ ξ ((a + b) / 2 + ((b - a) / 2) * t)) := by
  let φ : ℝ → ℝ := fun t ↦ (a + b) / 2 + ((b - a) / 2) * t
  have hφ_cont : Continuous φ := continuous_const.add (continuous_const.mul continuous_id)
  have hφ_maps : Set.MapsTo φ (Set.Icc (-1 : ℝ) 1) (Set.Icc a b) := fun t ⟨ht1, ht2⟩ ↦
    ⟨by dsimp [φ]; nlinarith, by dsimp [φ]; nlinarith⟩
  refine eq_l2ProjIcc_of_ortho (by norm_num : (-1 : ℝ) < 1) n
    (hξ.comp hφ_cont.continuousOn hφ_maps)
    (comp_affine_mem_polySubspace1D ((a + b) / 2) ((b - a) / 2) (l2ProjIcc_mem a b n ξ))
    fun q hq ↦ ?_
  let q_push : ℝ → ℝ := fun x ↦ q (-(a + b) / (b - a) + (2 / (b - a)) * x)
  have hq_push : q_push ∈ polySubspace1D n :=
    comp_affine_mem_polySubspace1D (-(a + b) / (b - a)) (2 / (b - a)) hq
  have hortho := l2ProjIcc_ortho hab n hξ hq_push
  rw [setIntegral_Icc_eq_affine_ref hab] at hortho
  have hba : (b - a) ≠ 0 := by linarith
  have hq_inv : ∀ t : ℝ, q_push ((a + b) / 2 + (b - a) / 2 * t) = q t := fun t ↦ by
    dsimp [q_push]
    congr 1; field_simp [hba]; ring
  simp_rw [hq_inv] at hortho
  exact (mul_eq_zero.mp hortho).resolve_left (by linarith)

/-- **Inverse trace inequality on a finite interval**:
for $T = [a, b]$ with $a < b$, integers $-1 \le n \le p$, and any $\xi \in \mathbb{P}_p(T)$
with $\theta := \xi - \Pi_T^n \xi$,
$|\theta(a)|^2 \le \frac{(p - n)(p + n + 2)}{|b - a|} \|\theta\|_{L^2(T)}^2$. -/
theorem interval_inverse_trace_inequality {a b : ℝ} (hab : a < b) (p : ℕ) {n : ℤ}
    (hn : -1 ≤ n) (hnp : n ≤ p) {ξ : ℝ → ℝ} (hξ : ξ ∈ polySubspace1D p) :
    |ξ a - l2ProjIcc a b n ξ a| ^ 2 ≤
      ((p : ℝ) - n) * ((p : ℝ) + n + 2) / |b - a| *
        ∫ x in Set.Icc a b, (ξ x - l2ProjIcc a b n ξ x) ^ 2 := by
  let ξ_hat : ℝ → ℝ := fun t ↦ ξ ((a + b) / 2 + ((b - a) / 2) * t)
  have hξ_hat : ξ_hat ∈ polySubspace1D p :=
    comp_affine_mem_polySubspace1D ((a + b) / 2) ((b - a) / 2) hξ
  have hproj := l2ProjIcc_comp_affine_ref hab n (continuous_of_mem_polySubspace1D hξ).continuousOn
  have href := interval_inverse_trace_ref p hn hnp hξ_hat
  have hat_neg_one : ξ_hat (-1) = ξ a := by dsimp [ξ_hat]; congr 1; ring
  have hproj_neg_one : l2ProjIcc (-1) 1 n ξ_hat (-1) = l2ProjIcc a b n ξ a := by
    have h := congrFun hproj.symm (-1)
    rw [h]; congr 1; ring
  have hint :
      ∫ x in Set.Icc a b, (ξ x - l2ProjIcc a b n ξ x) ^ 2 =
        ((b - a) / 2) *
          ∫ t in Set.Icc (-1 : ℝ) 1, (ξ_hat t - l2ProjIcc (-1) 1 n ξ_hat t) ^ 2 := by
    rw [setIntegral_Icc_eq_affine_ref hab]
    congr 1; congr 1; funext t
    rw [congrFun hproj t]
  rw [hat_neg_one, hproj_neg_one] at href
  rw [hint, abs_of_pos (sub_pos.mpr hab)]
  have hba : b - a ≠ 0 := by linarith
  calc |ξ a - l2ProjIcc a b n ξ a| ^ 2
      ≤ ((p : ℝ) - n) * ((p : ℝ) + n + 2) / 2 *
          ∫ t in Set.Icc (-1 : ℝ) 1, (ξ_hat t - l2ProjIcc (-1) 1 n ξ_hat t) ^ 2 := href
    _ = ((p : ℝ) - n) * ((p : ℝ) + n + 2) / (b - a) *
          ((b - a) / 2 *
            ∫ t in Set.Icc (-1 : ℝ) 1, (ξ_hat t - l2ProjIcc (-1) 1 n ξ_hat t) ^ 2) := by
        field_simp [hba]

private lemma setIntegral_Icc_reflect {a b : ℝ} (hab : a < b) (g : ℝ → ℝ) :
    ∫ x in Set.Icc a b, g (a + b - x) = ∫ x in Set.Icc a b, g x := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab.le, ← intervalIntegral.integral_of_le hab.le]
  simp [intervalIntegral.integral_comp_sub_left]

private lemma l2ProjIcc_reflect {a b : ℝ} (hab : a < b) (n : ℤ)
    {ξ : ℝ → ℝ} (hξ : ContinuousOn ξ (Set.Icc a b)) :
    (fun x ↦ l2ProjIcc a b n ξ (a + b - x)) = l2ProjIcc a b n (fun x ↦ ξ (a + b - x)) := by
  have hrefl_cont : Continuous (fun x : ℝ ↦ a + b - x) := continuous_const.sub continuous_id
  have hrefl_maps : Set.MapsTo (fun x : ℝ ↦ a + b - x) (Set.Icc a b) (Set.Icc a b) :=
    fun x ⟨hx1, hx2⟩ ↦ ⟨by linarith, by linarith⟩
  have hcont_refl : ContinuousOn (fun x ↦ ξ (a + b - x)) (Set.Icc a b) :=
    hξ.comp hrefl_cont.continuousOn hrefl_maps
  have hmem : (fun x ↦ l2ProjIcc a b n ξ (a + b - x)) ∈ polySubspace1D n := by
    have h := comp_affine_mem_polySubspace1D (a + b) (-1) (l2ProjIcc_mem a b n ξ)
    convert h using 1; funext x; congr 1; ring
  refine eq_l2ProjIcc_of_ortho hab n hcont_refl hmem fun q hq ↦ ?_
  have hq_refl : (fun x ↦ q (a + b - x)) ∈ polySubspace1D n := by
    have h := comp_affine_mem_polySubspace1D (a + b) (-1) hq
    convert h using 1; funext x; congr 1; ring
  have hortho := l2ProjIcc_ortho hab n hξ hq_refl
  rw [← setIntegral_Icc_reflect hab] at hortho
  convert hortho using 2; funext x
  have hinv : a + b - (a + b - x) = x := by ring
  rw [hinv]

/-- Right-endpoint inverse trace inequality on $[a, b]$, obtained by reflection symmetry
$x \mapsto a + b - x$. -/
theorem interval_inverse_trace_inequality_right {a b : ℝ} (hab : a < b) (p : ℕ) {n : ℤ}
    (hn : -1 ≤ n) (hnp : n ≤ p) {ξ : ℝ → ℝ} (hξ : ξ ∈ polySubspace1D p) :
    |ξ b - l2ProjIcc a b n ξ b| ^ 2 ≤
      ((p : ℝ) - n) * ((p : ℝ) + n + 2) / |b - a| *
        ∫ x in Set.Icc a b, (ξ x - l2ProjIcc a b n ξ x) ^ 2 := by
  let ψ : ℝ → ℝ := fun x ↦ ξ (a + b - x)
  have hψ : ψ ∈ polySubspace1D p := by
    have h := comp_affine_mem_polySubspace1D (a + b) (-1) hξ
    convert h using 1; funext x; dsimp [ψ]; congr 1; ring
  have hproj := l2ProjIcc_reflect hab n (continuous_of_mem_polySubspace1D hξ).continuousOn
  have hineq := interval_inverse_trace_inequality hab p hn hnp hψ
  have hψa : ψ a = ξ b := by dsimp [ψ]; ring_nf
  have hproja : l2ProjIcc a b n ψ a = l2ProjIcc a b n ξ b := by
    have h := congrFun hproj.symm a
    rw [h]; ring_nf
  have hint :
      ∫ x in Set.Icc a b, (ψ x - l2ProjIcc a b n ψ x) ^ 2 =
        ∫ x in Set.Icc a b, (ξ x - l2ProjIcc a b n ξ x) ^ 2 := by
    have hrew : ∀ x : ℝ,
        (ψ x - l2ProjIcc a b n ψ x) ^ 2 =
          (ξ (a + b - x) - l2ProjIcc a b n ξ (a + b - x)) ^ 2 := fun x ↦ by
      dsimp [ψ]; rw [← congrFun hproj x]
    simp_rw [hrew]
    exact setIntegral_Icc_reflect hab (fun x ↦ (ξ x - l2ProjIcc a b n ξ x) ^ 2)
  rwa [hψa, hproja, hint] at hineq

/-- Sharpness of the 1D inverse trace inequality: whenever $a < b$ and $-1 \le n < p$, there
exists $\xi \in \mathbb{P}_p([a, b])$ with strictly positive projection-error $L^2$-norm attaining
exact equality in `interval_inverse_trace_inequality`. -/
theorem interval_inverse_trace_sharp {a b : ℝ} (hab : a < b) (p : ℕ) {n : ℤ}
    (hn : -1 ≤ n) (hnp : n < p) :
    ∃ ξ ∈ polySubspace1D p,
      0 < ∫ x in Set.Icc a b, (ξ x - l2ProjIcc a b n ξ x) ^ 2 ∧
      |ξ a - l2ProjIcc a b n ξ a| ^ 2 =
        ((p : ℝ) - n) * ((p : ℝ) + n + 2) / |b - a| *
          ∫ x in Set.Icc a b, (ξ x - l2ProjIcc a b n ξ x) ^ 2 := by
  set s := Finset.Icc (n + 1).toNat p
  let ξ_hat : ℝ → ℝ := fun t ↦ ∑ k ∈ s, legendreBasis k (-1) * legendreBasis k t
  have hξ_hat : ξ_hat ∈ polySubspace1D p := by
    have hsum : ξ_hat = ∑ k ∈ s, legendreBasis k (-1) • legendreBasis k := by
      funext t; simp [ξ_hat, Finset.sum_apply, smul_eq_mul]
    rw [hsum]
    refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ ?_
    simp only [s, Finset.mem_Icc] at hk
    exact polySubspace1D_mono (by omega) (legendreBasis_mem_polySubspace1D k)
  have hcoeff_hat : ∀ l : ℕ,
      legendreCoeff ξ_hat l = if l ∈ s then legendreBasis l (-1) else 0 := by
    intro l
    rw [legendreCoeff_def]
    change ∫ x in Set.Icc (-1 : ℝ) 1,
      (∑ k ∈ s, legendreBasis k (-1) * legendreBasis k x) * legendreBasis l x = _
    rw [integral_sum_legendreBasis_mul]
    by_cases hl : l ∈ s
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hl).elim, Finset.sum_eq_single l]
      · simp
      · intro k _ hkl; simp [hkl]
      · intro hnl; exact (hnl hl).elim
    · rw [ite_eq_right_iff.mpr fun h ↦ (hl h).elim]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hne : k ≠ l := fun h ↦ hl (h ▸ hk)
      simp [hne]
  have hproj_hat : l2ProjIcc (-1) 1 n ξ_hat = 0 := by
    rw [l2ProjIcc_ref_eq_sum hn hnp.le hξ_hat]
    funext t
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    simp only [Finset.mem_range] at hk
    have hnot : k ∉ s := by simp only [s, Finset.mem_Icc]; omega
    rw [hcoeff_hat k, ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, zero_mul]
  have hρ_pos : 0 < intervalSpectralRadius p n := by
    rw [intervalSpectralRadius_def]
    have h1 : (0 : ℝ) < (p : ℝ) - n := by exact_mod_cast (show (0 : ℤ) < (p : ℤ) - n by omega)
    have h2 : (0 : ℝ) < (p : ℝ) + n + 2 := by
      exact_mod_cast (show (0 : ℤ) < (p : ℤ) + n + 2 by omega)
    positivity
  have hval_hat : ξ_hat (-1) = intervalSpectralRadius p n := by
    dsimp [ξ_hat]
    simp_rw [← sq]
    exact sum_sq_legendreBasis_neg_one p hn hnp.le
  have hint_hat :
      ∫ t in Set.Icc (-1 : ℝ) 1, (ξ_hat t - l2ProjIcc (-1) 1 n ξ_hat t) ^ 2 =
        intervalSpectralRadius p n := by
    rw [integral_sq_sub_l2ProjIcc_ref hn hnp.le hξ_hat]
    have hrew : ∑ k ∈ s, (legendreCoeff ξ_hat k) ^ 2 = ∑ k ∈ s, (legendreBasis k (-1)) ^ 2 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hcoeff_hat k, ite_eq_left_iff.mpr fun h ↦ (h hk).elim]
    rw [hrew]
    exact sum_sq_legendreBasis_neg_one p hn hnp.le
  let ξ : ℝ → ℝ := fun x ↦ ξ_hat (-(a + b) / (b - a) + (2 / (b - a)) * x)
  have hξ : ξ ∈ polySubspace1D p :=
    comp_affine_mem_polySubspace1D (-(a + b) / (b - a)) (2 / (b - a)) hξ_hat
  have hba : b - a ≠ 0 := by linarith
  have hξ_comp : (fun t ↦ ξ ((a + b) / 2 + ((b - a) / 2) * t)) = ξ_hat := by
    funext t; dsimp [ξ]; congr 1; field_simp [hba]; ring
  have hproj_comp :=
    l2ProjIcc_comp_affine_ref hab n (continuous_of_mem_polySubspace1D hξ).continuousOn
  rw [hξ_comp] at hproj_comp
  have hξa : ξ a = ξ_hat (-1) := by dsimp [ξ]; congr 1; field_simp [hba]; ring
  have hproja : l2ProjIcc a b n ξ a = 0 := by
    have h := congrFun hproj_comp (-1)
    have ha : (a + b) / 2 + (b - a) / 2 * (-1 : ℝ) = a := by ring
    rw [ha, hproj_hat] at h
    exact h
  have hint :
      ∫ x in Set.Icc a b, (ξ x - l2ProjIcc a b n ξ x) ^ 2 =
        ((b - a) / 2) * intervalSpectralRadius p n := by
    rw [setIntegral_Icc_eq_affine_ref hab]
    have hrew : ∀ t : ℝ,
        (ξ ((a + b) / 2 + (b - a) / 2 * t) -
          l2ProjIcc a b n ξ ((a + b) / 2 + (b - a) / 2 * t)) ^ 2 =
            (ξ_hat t - l2ProjIcc (-1) 1 n ξ_hat t) ^ 2 := fun t ↦ by
      rw [congrFun hξ_comp t, congrFun hproj_comp t]
    simp_rw [hrew, hint_hat]
  refine ⟨ξ, hξ, ?_, ?_⟩
  · rw [hint]
    exact mul_pos (by linarith) hρ_pos
  · rw [hξa, hproja, sub_zero, hval_hat, hint, abs_of_pos (sub_pos.mpr hab),
      abs_of_pos hρ_pos, intervalSpectralRadius_def]
    field_simp [hba]

end Papers.arxiv_2512_14570
