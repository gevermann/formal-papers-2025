module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Burer, Karthik Natarajan, Rick
   Willemsen, "On the Semidefinite Representability of Continuous Quadratic Submodular
   Minimization With Applications to Pricing and Moment Problems", arXiv:2504.03996v3,
   https://arxiv.org/abs/2504.03996. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Real.Star
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Topology.Defs.Filter
public import TauCeti.Order.Lattice.Submodular

/-!
# Core Definitions for Quadratic Submodular Minimization Over the Box

This module defines quadratic objective functions, submodular and DR-submodular matrices,
the unit box `[0, 1]^n` and general boxes `[l, u]`, the quadratic submodular minimization
problem over the box (QSMB), its semidefinite relaxation with RLT upper-bound constraints,
Schur-complement characterizations of the bordered moment matrix, compactness of the SDP
feasible set, and the base cases `n = 0` and `n = 1`.

## Main declarations

- `Papers.arxiv_2504_03996.quadFun`: Quadratic form `xᵀ Q x + cᵀ x + κ`.
- `Papers.arxiv_2504_03996.frobInner`: Frobenius inner product `trace(Aᵀ B)` of matrices.
- `Papers.arxiv_2504_03996.IsSubmodularMatrix`: Off-diagonal nonpositivity `Q i j ≤ 0` (`i ≠ j`).
- `Papers.arxiv_2504_03996.isSubmodular_quadFun_iff`: Equivalence between `TauCeti.IsSubmodular`
  for a symmetric quadratic function and `IsSubmodularMatrix Q`.
- `Papers.arxiv_2504_03996.unitBox`: The unit hypercube `[0, 1]^n` in `Fin n → ℝ`.
- `Papers.arxiv_2504_03996.qsmbOptVal`: Optimal value of QSMB over `[0, 1]^n`.
- `Papers.arxiv_2504_03996.RLTUpperBound`: Matrix inequality `X ≤ x eᵀ` (`X i j ≤ x i`).
- `Papers.arxiv_2504_03996.borderedMatrix`: Bordered block matrix `[[1, xᵀ], [x, X]]`.
- `Papers.arxiv_2504_03996.qsmbSDPFeasible`: Feasible set of the RLT-strengthened SDP relaxation.
- `Papers.arxiv_2504_03996.qsmbSDPOptVal`: Optimal value of the SDP relaxation.
- `Papers.arxiv_2504_03996.qsmb_sdp_tight_one`: Tightness of the SDP relaxation for `n = 1`.

## Source correspondence

- `main1.tex`: Section 1 (`\label{sec:Intro}`, Eq. `\label{equ:qpb}`)
  and Section 2.1–2.2 (`\label{sec:tight}`, Eq. `\label{equ:sdp}`).
-/

@[expose] public section

namespace Papers.arxiv_2504_03996

open scoped Matrix BigOperators

section QuadraticForms

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Quadratic objective `xᵀ Q x + cᵀ x + κ` parameterized by `(Q, c, κ)`. -/
def quadFun (Q : Matrix n n ℝ) (c : n → ℝ) (κ : ℝ) (x : n → ℝ) : ℝ :=
  x ⬝ᵥ (Q *ᵥ x) + c ⬝ᵥ x + κ

theorem quadFun_def (Q : Matrix n n ℝ) (c : n → ℝ) (κ : ℝ) (x : n → ℝ) :
    quadFun Q c κ x = x ⬝ᵥ (Q *ᵥ x) + c ⬝ᵥ x + κ :=
  rfl

@[simp]
theorem quadFun_zero (Q : Matrix n n ℝ) (c : n → ℝ) (κ : ℝ) :
    quadFun Q c κ 0 = κ := by
  simp [quadFun]

theorem quadFun_apply_sum (Q : Matrix n n ℝ) (c : n → ℝ) (κ : ℝ) (x : n → ℝ) :
    quadFun Q c κ x = (∑ i, ∑ j, Q i j * x i * x j) + (∑ i, c i * x i) + κ := by
  simp only [quadFun, dotProduct, Matrix.mulVec]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Frobenius matrix inner product `A • B = trace(Aᵀ B)`. -/
def frobInner (A B : Matrix m n ℝ) : ℝ :=
  Matrix.trace (Aᵀ * B)

theorem frobInner_def (A B : Matrix m n ℝ) :
    frobInner A B = Matrix.trace (Aᵀ * B) :=
  rfl

theorem frobInner_eq_sum (A B : Matrix m n ℝ) :
    frobInner A B = ∑ i, ∑ j, A i j * B i j := by
  simp only [frobInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

theorem frobInner_comm (A B : Matrix m n ℝ) :
    frobInner A B = frobInner B A := by
  simp only [frobInner_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

theorem frobInner_symm_left {A : Matrix n n ℝ} (hA : A.IsSymm) (B : Matrix n n ℝ) :
    frobInner A B = Matrix.trace (A * B) := by
  rw [frobInner_def, hA.eq]

theorem frobInner_vecMulVec (A : Matrix n n ℝ) (x y : n → ℝ) :
    frobInner A (Matrix.vecMulVec x y) = x ⬝ᵥ (A *ᵥ y) := by
  simp only [frobInner_eq_sum, Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Objective `Q • X + cᵀ x + κ` of the semidefinite relaxation. -/
def sdpObj (Q : Matrix n n ℝ) (c : n → ℝ) (κ : ℝ) (p : (n → ℝ) × Matrix n n ℝ) : ℝ :=
  frobInner Q p.2 + c ⬝ᵥ p.1 + κ

theorem sdpObj_def (Q : Matrix n n ℝ) (c : n → ℝ) (κ : ℝ) (p : (n → ℝ) × Matrix n n ℝ) :
    sdpObj Q c κ p = frobInner Q p.2 + c ⬝ᵥ p.1 + κ :=
  rfl

@[simp]
theorem sdpObj_mk (Q : Matrix n n ℝ) (c : n → ℝ) (κ : ℝ) (x : n → ℝ) (X : Matrix n n ℝ) :
    sdpObj Q c κ (x, X) = frobInner Q X + c ⬝ᵥ x + κ :=
  rfl

theorem sdpObj_vecMulVec (Q : Matrix n n ℝ) (c : n → ℝ) (κ : ℝ) (x : n → ℝ) :
    sdpObj Q c κ (x, Matrix.vecMulVec x x) = quadFun Q c κ x := by
  rw [sdpObj_mk, frobInner_vecMulVec, quadFun_def]

theorem continuous_quadFun (Q : Matrix n n ℝ) (c : n → ℝ) (κ : ℝ) :
    Continuous (quadFun Q c κ) := by
  have h : quadFun Q c κ = fun x ↦ (∑ i, ∑ j, Q i j * x i * x j) + (∑ i, c i * x i) + κ :=
    funext (quadFun_apply_sum Q c κ)
  rw [h]
  fun_prop

theorem continuous_sdpObj (Q : Matrix n n ℝ) (c : n → ℝ) (κ : ℝ) :
    Continuous (sdpObj Q c κ) := by
  have h : sdpObj Q c κ = fun p ↦ (∑ i, ∑ j, Q i j * p.2 i j) + (∑ i, c i * p.1 i) + κ := by
    ext p
    simp [sdpObj, frobInner_eq_sum, dotProduct]
  rw [h]
  fun_prop

end QuadraticForms

section SubmodularMatrices

/-- A matrix `Q` is submodular when all its off-diagonal entries are nonpositive. -/
def IsSubmodularMatrix {n : Type*} (Q : Matrix n n ℝ) : Prop :=
  ∀ i j, i ≠ j → Q i j ≤ 0

/-- A matrix `Q` is DR-submodular when all its entries (including diagonal) are nonpositive. -/
def IsDRSubmodularMatrix {n : Type*} (Q : Matrix n n ℝ) : Prop :=
  ∀ i j, Q i j ≤ 0

@[simp]
theorem isSubmodularMatrix_iff {n : Type*} (Q : Matrix n n ℝ) :
    IsSubmodularMatrix Q ↔ ∀ i j, i ≠ j → Q i j ≤ 0 :=
  Iff.rfl

theorem IsDRSubmodularMatrix.isSubmodularMatrix {n : Type*} {Q : Matrix n n ℝ}
    (hQ : IsDRSubmodularMatrix Q) : IsSubmodularMatrix Q :=
  fun i j _ ↦ hQ i j

theorem IsSubmodularMatrix.add {n : Type*} {Q₁ Q₂ : Matrix n n ℝ}
    (h₁ : IsSubmodularMatrix Q₁) (h₂ : IsSubmodularMatrix Q₂) :
    IsSubmodularMatrix (Q₁ + Q₂) :=
  fun i j hij ↦ add_nonpos (h₁ i j hij) (h₂ i j hij)

theorem IsSubmodularMatrix.smul {n : Type*} {Q : Matrix n n ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hQ : IsSubmodularMatrix Q) : IsSubmodularMatrix (r • Q) :=
  fun i j hij ↦ mul_nonpos_of_nonneg_of_nonpos hr (hQ i j hij)

theorem IsSubmodularMatrix.submatrix {m n : Type*} {Q : Matrix n n ℝ}
    (hQ : IsSubmodularMatrix Q) {f : m → n} (hf : Function.Injective f) :
    IsSubmodularMatrix (Q.submatrix f f) :=
  fun i j hij ↦ hQ (f i) (f j) (hf.ne hij)

theorem IsSubmodularMatrix.diag_add {n : Type*} [DecidableEq n] {Q : Matrix n n ℝ}
    (hQ : IsSubmodularMatrix Q) (d : n → ℝ) :
    IsSubmodularMatrix (Q + Matrix.diagonal d) := by
  intro i j hij
  simp [Matrix.diagonal_apply_ne _ hij, hQ i j hij]

private lemma sup_mul_sup_add_inf_mul_inf_sub (a b c d : ℝ) :
    max a b * max c d + min a b * min c d - (a * c + b * d) =
      max 0 ((a - b) * (d - c)) := by
  rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd
  · simp only [max_eq_right hab, min_eq_left hab, max_eq_right hcd, min_eq_left hcd]
    have hprod : (a - b) * (d - c) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hab)
      (sub_nonneg.mpr hcd)
    rw [max_eq_left hprod]
    ring
  · simp only [max_eq_right hab, min_eq_left hab, max_eq_left hcd, min_eq_right hcd]
    have hprod : 0 ≤ (a - b) * (d - c) := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hab)
      (sub_nonpos.mpr hcd)
    rw [max_eq_right hprod]
    ring
  · simp only [max_eq_left hab, min_eq_right hab, max_eq_right hcd, min_eq_left hcd]
    have hprod : 0 ≤ (a - b) * (d - c) := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd)
    rw [max_eq_right hprod]
    ring
  · simp only [max_eq_left hab, min_eq_right hab, max_eq_left hcd, min_eq_right hcd]
    have hprod : (a - b) * (d - c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab)
      (sub_nonpos.mpr hcd)
    rw [max_eq_left hprod]
    ring

/-- Every quadratic function with a submodular matrix is lattice-submodular on `n → ℝ`. -/
theorem isSubmodular_quadFun_of_isSubmodularMatrix {n : Type*} [Fintype n]
    {Q : Matrix n n ℝ} (hsub : IsSubmodularMatrix Q) (c : n → ℝ) (κ : ℝ) :
    TauCeti.IsSubmodular (quadFun Q c κ) := by
  rw [TauCeti.isSubmodular_def]
  intro x y
  have hlin : (∑ i, c i * max (x i) (y i)) + (∑ i, c i * min (x i) (y i)) =
      (∑ i, c i * x i) + (∑ i, c i * y i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases le_total (x i) (y i) with h | h <;>
      simp [max_eq_right h, min_eq_left h, max_eq_left h, min_eq_right h, add_comm]
  have hquad : (∑ i, ∑ j, Q i j * max (x i) (y i) * max (x j) (y j)) +
      (∑ i, ∑ j, Q i j * min (x i) (y i) * min (x j) (y j)) ≤
      (∑ i, ∑ j, Q i j * x i * x j) + (∑ i, ∑ j, Q i j * y i * y j) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      rcases le_total (x i) (y i) with h | h <;>
        simp [max_eq_right h, min_eq_left h, max_eq_left h, min_eq_right h, add_comm]
    · have hQij : Q i j ≤ 0 := hsub i j hij
      have hterm := sup_mul_sup_add_inf_mul_inf_sub (x i) (y i) (x j) (y j)
      have hnonneg : 0 ≤ max (x i) (y i) * max (x j) (y j) + min (x i) (y i) * min (x j) (y j) -
          (x i * x j + y i * y j) := by
        rw [hterm]
        exact le_max_left 0 _
      have hmul := mul_nonpos_of_nonpos_of_nonneg hQij hnonneg
      linarith
  simp only [quadFun_apply_sum, Pi.sup_apply, Pi.inf_apply]
  linarith

/-- For a symmetric matrix `Q`, lattice-submodularity of `quadFun Q c κ` implies `Q` is a
submodular matrix. -/
theorem isSubmodularMatrix_of_isSubmodular_quadFun {n : Type*} [Fintype n]
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) {c : n → ℝ} {κ : ℝ}
    (hsub : TauCeti.IsSubmodular (quadFun Q c κ)) :
    IsSubmodularMatrix Q := by
  classical
  intro i j hij
  rw [TauCeti.isSubmodular_def] at hsub
  let ei : n → ℝ := Pi.single i 1
  let ej : n → ℝ := Pi.single j 1
  have h := hsub ei ej
  have hsup : ei ⊔ ej = ei + ej := by
    ext k
    by_cases hki : k = i
    · subst hki; simp [ei, ej, hij]
    · by_cases hkj : k = j
      · subst hkj; simp [ei, ej, Ne.symm hij]
      · simp [ei, ej, hki, hkj]
  have hinf : ei ⊓ ej = 0 := by
    ext k
    by_cases hki : k = i
    · subst hki; simp [ei, ej, hij]
    · by_cases hkj : k = j
      · subst hkj; simp [ei, ej, Ne.symm hij]
      · simp [ei, ej, hki, hkj]
  change quadFun Q c κ (ei ⊔ ej) + quadFun Q c κ (ei ⊓ ej) ≤
    quadFun Q c κ ei + quadFun Q c κ ej at h
  rw [hsup, hinf] at h
  simp only [quadFun_apply_sum, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
    add_zero, zero_add] at h
  have hs1 : ∀ (a : n),
      (∑ k, ∑ l, Q k l * (Pi.single a (1 : ℝ) : n → ℝ) k * (Pi.single a (1 : ℝ) : n → ℝ) l) =
        Q a a := by
    intro a
    simp [Pi.single_apply]
  have hs2 : (∑ k, ∑ l, Q k l * (ei k + ej k) * (ei l + ej l)) =
      Q i i + Q i j + Q j i + Q j j := by
    simp [ei, ej, Pi.single_apply, mul_add, Finset.sum_add_distrib]
    ring
  have hclin : (∑ k, c k * (ei k + ej k)) = c i + c j := by
    simp [ei, ej, Pi.single_apply, mul_add, Finset.sum_add_distrib]
  change (∑ k, ∑ l, Q k l * (ei k + ej k) * (ei l + ej l)) +
    (∑ k, c k * (ei k + ej k)) + κ + κ ≤
    ((∑ k, ∑ l, Q k l * ei k * ei l) + (∑ k, c k * ei k) + κ) +
    ((∑ k, ∑ l, Q k l * ej k * ej l) + (∑ k, c k * ej k) + κ) at h
  rw [hs1 i, hs1 j, hs2, hclin] at h
  have hci : (∑ k, c k * ei k) = c i := by
    simp [ei, Pi.single_apply]
  have hcj : (∑ k, c k * ej k) = c j := by
    simp [ej, Pi.single_apply]
  rw [hci, hcj] at h
  have hsym : Q j i = Q i j := congrFun (congrFun hQ i) j
  linarith

/-- Characterization of quadratic submodularity on `n → ℝ` for symmetric matrices. -/
theorem isSubmodular_quadFun_iff {n : Type*} [Fintype n]
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (c : n → ℝ) (κ : ℝ) :
    TauCeti.IsSubmodular (quadFun Q c κ) ↔ IsSubmodularMatrix Q :=
  ⟨isSubmodularMatrix_of_isSubmodular_quadFun hQ,
    fun h ↦ isSubmodular_quadFun_of_isSubmodularMatrix h c κ⟩

end SubmodularMatrices

section BoxGeometry

/-- The unit hypercube `[0, 1]^n` in `Fin n → ℝ`. -/
def unitBox (n : ℕ) : Set (Fin n → ℝ) :=
  Set.Icc 0 1

@[simp]
theorem mem_unitBox_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ unitBox n ↔ ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
  simp only [unitBox, Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply]
  exact forall_and.symm

theorem nonempty_unitBox (n : ℕ) : (unitBox n).Nonempty :=
  ⟨0, mem_unitBox_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩

theorem convex_unitBox (n : ℕ) : Convex ℝ (unitBox n) :=
  convex_Icc 0 1

theorem isCompact_unitBox (n : ℕ) : IsCompact (unitBox n) :=
  isCompact_Icc

theorem isBounded_unitBox (n : ℕ) : Bornology.IsBounded (unitBox n) :=
  (isCompact_unitBox n).isBounded

theorem half_mem_unitBox (n : ℕ) : (fun _ : Fin n ↦ (1 / 2 : ℝ)) ∈ unitBox n :=
  mem_unitBox_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩

/-- Affine transformation mapping `[0, 1]^n` onto `[l, u]` via `x ↦ l + Diag(u - l) x`. -/
def boxAffineMap {n : Type*} (l u x : n → ℝ) : n → ℝ :=
  fun i ↦ l i + (u i - l i) * x i

/-- Scaled quadratic matrix `Diag(u - l) Q Diag(u - l)` under box normalization `[l, u] → [0, 1]^n`.
-/
def boxScaledMatrix {n : Type*} (l u : n → ℝ) (Q : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ (u i - l i) * Q i j * (u j - l j)

/-- Scaled linear term `Diag(u - l) (c + (Q + Qᵀ) l)` under box normalization `[l, u] → [0, 1]^n`.
-/
def boxScaledVec {n : Type*} [Fintype n] (l u : n → ℝ) (Q : Matrix n n ℝ) (c : n → ℝ) : n → ℝ :=
  fun i ↦ (u i - l i) * (c i + ((Q + Qᵀ) *ᵥ l) i)

theorem boxAffineMap_apply {n : Type*} (l u x : n → ℝ) (i : n) :
    boxAffineMap l u x i = l i + (u i - l i) * x i :=
  rfl

theorem boxScaledMatrix_apply {n : Type*} (l u : n → ℝ) (Q : Matrix n n ℝ) (i j : n) :
    boxScaledMatrix l u Q i j = (u i - l i) * Q i j * (u j - l j) :=
  rfl

theorem boxScaledVec_apply {n : Type*} [Fintype n] (l u : n → ℝ) (Q : Matrix n n ℝ)
    (c : n → ℝ) (i : n) :
    boxScaledVec l u Q c i = (u i - l i) * (c i + ((Q + Qᵀ) *ᵥ l) i) :=
  rfl

theorem boxAffineMap_mem_Icc {n : Type*} {l u x : n → ℝ} (hlu : l ≤ u)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    boxAffineMap l u x ∈ Set.Icc l u := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have h1 : 0 ≤ (u i - l i) * x i := mul_nonneg (sub_nonneg.mpr (hlu i)) (hx i).1
    dsimp [boxAffineMap]; linarith
  · have h1 : (u i - l i) * x i ≤ (u i - l i) * 1 :=
      mul_le_mul_of_nonneg_left (hx i).2 (sub_nonneg.mpr (hlu i))
    dsimp [boxAffineMap]; linarith

theorem exists_boxAffineMap_eq {n : Type*} {l u y : n → ℝ} (hy : y ∈ Set.Icc l u) :
    ∃ x : n → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ boxAffineMap l u x = y := by
  classical
  refine ⟨fun i ↦ if u i = l i then 0 else (y i - l i) / (u i - l i), fun i ↦ ?_, funext fun i ↦ ?_⟩
  · dsimp only
    split_ifs with h
    · exact ⟨le_rfl, zero_le_one⟩
    · have hpos : 0 < u i - l i :=
        sub_pos.mpr (lt_of_le_of_ne (hy.1 i |>.trans (hy.2 i)) (Ne.symm h))
      refine ⟨div_nonneg (sub_nonneg.mpr (hy.1 i)) hpos.le, ?_⟩
      rw [div_le_one hpos]
      linarith [hy.2 i]
  · dsimp [boxAffineMap]
    split_ifs with h
    · have hyl : y i = l i := le_antisymm (h ▸ hy.2 i) (hy.1 i)
      simp [h, hyl]
    · have hne : u i - l i ≠ 0 := sub_ne_zero.mpr h
      rw [mul_div_cancel₀ _ hne]
      ring

theorem isSymm_boxScaledMatrix {n : Type*} {l u : n → ℝ} {Q : Matrix n n ℝ} (hQ : Q.IsSymm) :
    (boxScaledMatrix l u Q).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, boxScaledMatrix, Matrix.of_apply]
  have hQij : Q j i = Q i j := congrFun (congrFun hQ i) j
  rw [hQij]
  ring

theorem isSubmodularMatrix_boxScaledMatrix {n : Type*} {l u : n → ℝ} (hlu : l ≤ u)
    {Q : Matrix n n ℝ} (hQ : IsSubmodularMatrix Q) :
    IsSubmodularMatrix (boxScaledMatrix l u Q) := by
  intro i j hij
  simp only [boxScaledMatrix, Matrix.of_apply]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hlu i)) (hQ i j hij))
    (sub_nonneg.mpr (hlu j))

theorem quadFun_comp_boxAffineMap {n : Type*} [Fintype n] (l u : n → ℝ) (Q : Matrix n n ℝ)
    (c : n → ℝ) (κ : ℝ) (x : n → ℝ) :
    quadFun Q c κ (boxAffineMap l u x) =
      quadFun (boxScaledMatrix l u Q) (boxScaledVec l u Q c) (quadFun Q c κ l) x := by
  simp only [quadFun_apply_sum, boxAffineMap, boxScaledMatrix, boxScaledVec, Matrix.of_apply,
    Matrix.mulVec, Matrix.add_apply, Matrix.transpose_apply, dotProduct]
  have h1 : (∑ i, ∑ j, Q i j * (l i + (u i - l i) * x i) * (l j + (u j - l j) * x j)) =
      (∑ i, ∑ j, (u i - l i) * Q i j * (u j - l j) * x i * x j) +
      (∑ i, (u i - l i) * (∑ j, (Q i j + Q j i) * l j) * x i) +
      (∑ i, ∑ j, Q i j * l i * l j) := by
    have hswap : (∑ i, ∑ j, Q i j * l i * ((u j - l j) * x j)) =
        (∑ i, ∑ j, Q j i * l j * ((u i - l i) * x i)) :=
      Finset.sum_comm
    have hexp : (∑ i, ∑ j, Q i j * (l i + (u i - l i) * x i) * (l j + (u j - l j) * x j)) =
        (∑ i, ∑ j, (u i - l i) * Q i j * (u j - l j) * x i * x j) +
        (∑ i, ∑ j, Q i j * ((u i - l i) * x i) * l j) +
        (∑ i, ∑ j, Q i j * l i * ((u j - l j) * x j)) +
        (∑ i, ∑ j, Q i j * l i * l j) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hexp, hswap]
    have hmid : (∑ i, ∑ j, Q i j * ((u i - l i) * x i) * l j) +
        (∑ i, ∑ j, Q j i * l j * ((u i - l i) * x i)) =
        (∑ i, (u i - l i) * (∑ j, (Q i j + Q j i) * l j) * x i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  have h2 : (∑ i, c i * (l i + (u i - l i) * x i)) =
      (∑ i, (u i - l i) * c i * x i) + (∑ i, c i * l i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have h3 : (∑ i, (u i - l i) * (c i + ∑ j, (Q i j + Q j i) * l j) * x i) =
      (∑ i, (u i - l i) * c i * x i) +
      (∑ i, (u i - l i) * (∑ j, (Q i j + Q j i) * l j) * x i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

end BoxGeometry

section QSMBAndSDP

/-- Optimal value `inf { xᵀ Q x + cᵀ x + κ : x ∈ [0, 1]^n }` of QSMB. -/
noncomputable def qsmbOptVal {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (κ : ℝ) : ℝ :=
  sInf (quadFun Q c κ '' unitBox n)

/-- Predicate asserting that `x` is an optimal solution of QSMB for `(Q, c, κ)`. -/
def IsQSMBOptimal {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (κ : ℝ)
    (x : Fin n → ℝ) : Prop :=
  x ∈ unitBox n ∧ ∀ y ∈ unitBox n, quadFun Q c κ x ≤ quadFun Q c κ y

theorem qsmbOptVal_le_of_mem {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (κ : ℝ)
    {x : Fin n → ℝ} (hx : x ∈ unitBox n) :
    qsmbOptVal Q c κ ≤ quadFun Q c κ x := by
  refine csInf_le ?_ ⟨x, hx, rfl⟩
  exact ((isCompact_unitBox n).image (continuous_quadFun Q c κ)).bddBelow

theorem exists_isQSMBOptimal {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (κ : ℝ) :
    ∃ x, IsQSMBOptimal Q c κ x := by
  obtain ⟨x, hx, hmin⟩ := (isCompact_unitBox n).exists_isMinOn (nonempty_unitBox n)
    (continuous_quadFun Q c κ).continuousOn
  exact ⟨x, hx, fun y hy ↦ hmin hy⟩

theorem IsQSMBOptimal.qsmbOptVal_eq {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {c : Fin n → ℝ} {κ : ℝ}
    {x : Fin n → ℝ} (hx : IsQSMBOptimal Q c κ x) :
    qsmbOptVal Q c κ = quadFun Q c κ x := by
  refine le_antisymm (qsmbOptVal_le_of_mem Q c κ hx.1) ?_
  refine le_csInf ((nonempty_unitBox n).image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hx.2 y hy

/-- RLT upper-bound inequalities `X ≤ x eᵀ`, i.e., `X i j ≤ x i` for all `i, j`. -/
def RLTUpperBound {n : Type*} (x : n → ℝ) (X : Matrix n n ℝ) : Prop :=
  ∀ i j, X i j ≤ x i

/-- Bordered matrix `[[1, xᵀ], [x, X]]` on `Unit ⊕ n`. -/
def borderedMatrix {n : Type*} (x : n → ℝ) (X : Matrix n n ℝ) :
    Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ :=
  Matrix.fromBlocks 1 (Matrix.replicateRow Unit x) (Matrix.replicateCol Unit x) X

@[simp]
theorem borderedMatrix_apply₁₁ {n : Type*} (x : n → ℝ) (X : Matrix n n ℝ) (u v : Unit) :
    borderedMatrix x X (Sum.inl u) (Sum.inl v) = 1 := by
  simp [borderedMatrix]

@[simp]
theorem borderedMatrix_apply₁₂ {n : Type*} (x : n → ℝ) (X : Matrix n n ℝ) (u : Unit) (j : n) :
    borderedMatrix x X (Sum.inl u) (Sum.inr j) = x j := by
  simp [borderedMatrix]

@[simp]
theorem borderedMatrix_apply₂₁ {n : Type*} (x : n → ℝ) (X : Matrix n n ℝ) (i : n) (v : Unit) :
    borderedMatrix x X (Sum.inr i) (Sum.inl v) = x i := by
  simp [borderedMatrix]

@[simp]
theorem borderedMatrix_apply₂₂ {n : Type*} (x : n → ℝ) (X : Matrix n n ℝ) (i j : n) :
    borderedMatrix x X (Sum.inr i) (Sum.inr j) = X i j := by
  simp [borderedMatrix]

theorem isSymm_borderedMatrix_iff {n : Type*} {x : n → ℝ} {X : Matrix n n ℝ} :
    (borderedMatrix x X).IsSymm ↔ X.IsSymm := by
  constructor
  · intro h
    ext i j
    exact congrFun (congrFun h (Sum.inr i)) (Sum.inr j)
  · intro h
    ext a b
    rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | j
    · rfl
    · simp [borderedMatrix]
    · simp [borderedMatrix]
    · exact congrFun (congrFun h i) j

private lemma borderedMatrix_quadForm {n : Type*} [Fintype n]
    (x : n → ℝ) (X : Matrix n n ℝ) (t : ℝ) (v : n → ℝ) :
    star (Sum.elim (fun _ ↦ t) v) ⬝ᵥ (borderedMatrix x X *ᵥ Sum.elim (fun _ ↦ t) v) =
      (t + x ⬝ᵥ v) ^ 2 + star v ⬝ᵥ ((X - Matrix.vecMulVec x x) *ᵥ v) := by
  let s : ℝ := ∑ j, x j * v j
  have hs : x ⬝ᵥ v = s := rfl
  have hlhs : star (Sum.elim (fun _ ↦ t) v) ⬝ᵥ (borderedMatrix x X *ᵥ Sum.elim (fun _ ↦ t) v) =
      t * (t + s) + t * s + ∑ i, ∑ j, v i * (X i j * v j) := by
    simp only [star_trivial, borderedMatrix, dotProduct, Fintype.sum_sum_type,
      Fintype.univ_punit, Finset.sum_singleton, Sum.elim_inl, Sum.elim_inr, Matrix.mulVec,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq, Matrix.replicateRow_apply,
      Matrix.replicateCol_apply, one_mul]
    simp only [mul_add, Finset.sum_add_distrib]
    have h1 : (∑ i, v i * (x i * t)) = t * s := by
      simp only [s, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [h1]
    simp_rw [Finset.mul_sum]
    have h2 : (∑ i, t * (x i * v i)) = t * s := by
      simp only [s, Finset.mul_sum]
    rw [h2]
    ring
  have hrhs : star v ⬝ᵥ ((X - Matrix.vecMulVec x x) *ᵥ v) =
      (∑ i, ∑ j, v i * (X i j * v j)) - s * s := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.vecMulVec_apply,
      sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    have h2 : (∑ i, ∑ j, v i * (x i * x j * v j)) = s * s := by
      have h3 : ∀ i, (∑ j, v i * (x i * x j * v j)) = (x i * v i) * s := by
        intro i
        simp only [s, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      simp_rw [h3, ← Finset.sum_mul]
      rfl
    rw [h2]
  rw [hlhs, hrhs, hs]
  ring

/-- Schur-complement equivalence: `[[1, xᵀ], [x, X]] ⪰ 0` iff `X - x xᵀ ⪰ 0`. -/
theorem borderedMatrix_posSemidef_iff_sub_vecMulVec {n : Type*} [Finite n]
    {x : n → ℝ} {X : Matrix n n ℝ} :
    (borderedMatrix x X).PosSemidef ↔ (X - Matrix.vecMulVec x x).PosSemidef := by
  classical
  let := Fintype.ofFinite n
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨hsym, hquad⟩
    have hX : X.IsSymm := isSymm_borderedMatrix_iff.mp hsym
    refine ⟨?_, fun v ↦ ?_⟩
    · ext i j
      simp [Matrix.conjTranspose_apply, hX.apply i j, Matrix.vecMulVec_apply, mul_comm]
    · let z : Unit ⊕ n → ℝ := Sum.elim (fun _ ↦ -(x ⬝ᵥ v)) v
      have hz := hquad z
      have hcalc : star z ⬝ᵥ (borderedMatrix x X *ᵥ z) =
          star v ⬝ᵥ ((X - Matrix.vecMulVec x x) *ᵥ v) := by
        dsimp [z]
        rw [borderedMatrix_quadForm]
        ring
      linarith
  · rintro ⟨hsym, hquad⟩
    have hX : X.IsSymm := by
      ext i j
      simp only [Matrix.transpose_apply]
      have h1 : (X - Matrix.vecMulVec x x)ᴴ i j = (X - Matrix.vecMulVec x x) i j :=
        congrFun (congrFun hsym i) j
      simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.sub_apply,
        Matrix.vecMulVec_apply] at h1
      linarith [mul_comm (x j) (x i)]
    refine ⟨isSymm_borderedMatrix_iff.mpr hX, fun z ↦ ?_⟩
    let t : ℝ := z (Sum.inl ())
    let v : n → ℝ := fun i ↦ z (Sum.inr i)
    have hv := hquad v
    have hz : z = Sum.elim (fun _ ↦ t) v := by
      ext a; rcases a with ⟨⟩ | i <;> rfl
    rw [hz, borderedMatrix_quadForm]
    exact add_nonneg (sq_nonneg _) hv

/-- Feasible set `{(x, X) : X ≤ x eᵀ, [[1, xᵀ], [x, X]] ⪰ 0}` of the SDP relaxation (Eq. 2). -/
def qsmbSDPFeasible (n : ℕ) : Set ((Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) :=
  {p | RLTUpperBound p.1 p.2 ∧ (borderedMatrix p.1 p.2).PosSemidef}

/-- Optimal value of the RLT-strengthened SDP relaxation of QSMB. -/
noncomputable def qsmbSDPOptVal {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (κ : ℝ) : ℝ :=
  sInf (sdpObj Q c κ '' qsmbSDPFeasible n)

/-- Predicate asserting that `(x, X)` is an optimal solution of the SDP relaxation. -/
def IsQSMBSDPOptimal {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (κ : ℝ)
    (p : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) : Prop :=
  p ∈ qsmbSDPFeasible n ∧ ∀ q ∈ qsmbSDPFeasible n, sdpObj Q c κ p ≤ sdpObj Q c κ q

theorem vecMulVec_mem_qsmbSDPFeasible {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ unitBox n) :
    (x, Matrix.vecMulVec x x) ∈ qsmbSDPFeasible n := by
  rw [mem_unitBox_iff] at hx
  refine ⟨fun i j ↦ ?_, ?_⟩
  · simp only [Matrix.vecMulVec_apply]
    calc x i * x j ≤ x i * 1 := mul_le_mul_of_nonneg_left (hx j).2 (hx i).1
      _ = x i := mul_one _
  · rw [borderedMatrix_posSemidef_iff_sub_vecMulVec, sub_self]
    exact Matrix.PosSemidef.zero

theorem nonempty_qsmbSDPFeasible (n : ℕ) : (qsmbSDPFeasible n).Nonempty := by
  have h0 : (0 : Fin n → ℝ) ∈ unitBox n := mem_unitBox_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩
  refine ⟨(0, 0), ?_⟩
  simpa [Matrix.vecMulVec_zero] using vecMulVec_mem_qsmbSDPFeasible h0

theorem qsmbSDPFeasible_mem_unitBox {n : ℕ} {p : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ}
    (hp : p ∈ qsmbSDPFeasible n) :
    p.1 ∈ unitBox n := by
  have hschur := borderedMatrix_posSemidef_iff_sub_vecMulVec.mp hp.2
  rw [mem_unitBox_iff]
  intro i
  have hdiag : 0 ≤ (p.2 - Matrix.vecMulVec p.1 p.1) i i := hschur.diag_nonneg
  simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, sub_nonneg] at hdiag
  have hrlt : p.2 i i ≤ p.1 i := hp.1 i i
  have hsq : p.1 i ^ 2 ≤ p.1 i := by nlinarith
  exact ⟨by nlinarith [sq_nonneg (p.1 i)], by nlinarith [sq_nonneg (p.1 i - 1)]⟩

theorem qsmbSDPFeasible_entry_bounds {n : ℕ} {p : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ}
    (hp : p ∈ qsmbSDPFeasible n) (i j : Fin n) :
    0 ≤ p.2 i i ∧ p.2 i i ≤ 1 ∧ |p.2 i j| ≤ 1 := by
  have hx := mem_unitBox_iff.mp (qsmbSDPFeasible_mem_unitBox hp)
  have hschur := borderedMatrix_posSemidef_iff_sub_vecMulVec.mp hp.2
  have hdiag_i : 0 ≤ p.2 i i := by
    have h := hschur.diag_nonneg (i := i)
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, sub_nonneg] at h
    nlinarith [sq_nonneg (p.1 i)]
  have hdiag_j : 0 ≤ p.2 j j := by
    have h := hschur.diag_nonneg (i := j)
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, sub_nonneg] at h
    nlinarith [sq_nonneg (p.1 j)]
  have hi1 : p.2 i i ≤ 1 := le_trans (hp.1 i i) (hx i).2
  have hj1 : p.2 j j ≤ 1 := le_trans (hp.1 j j) (hx j).2
  have hsymX : p.2.IsSymm := isSymm_borderedMatrix_iff.mp hp.2.isHermitian
  have hquad2 : ∀ (a b : ℝ), i ≠ j →
      0 ≤ a ^ 2 * p.2 i i + 2 * a * b * p.2 i j + b ^ 2 * p.2 j j := by
    intro a b hij
    let v : Fin n → ℝ := fun k ↦ if k = i then a else if k = j then b else 0
    have hq := hp.2.dotProduct_mulVec_nonneg (Sum.elim (fun _ ↦ 0) v)
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
      Fintype.univ_punit, Finset.sum_singleton, Sum.elim_inl, Sum.elim_inr,
      borderedMatrix, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
      mul_zero, zero_mul, zero_add] at hq
    have hsum_inner : ∀ k, (∑ l, p.2 k l * v l) = p.2 k i * a + p.2 k j * b := by
      intro k
      rw [Fintype.sum_eq_add i j hij]
      · simp [v, Ne.symm hij]
      · intro l ⟨hli, hlj⟩; simp [v, hli, hlj]
    simp_rw [hsum_inner] at hq
    rw [Fintype.sum_eq_add i j hij] at hq
    · have hsym : p.2 j i = p.2 i j := congrFun (congrFun hsymX i) j
      simp only [v, ite_true, hij, Ne.symm hij, ite_false] at hq
      rw [hsym] at hq
      nlinarith
    · intro k ⟨hki, hkj⟩; simp [v, hki, hkj]
  have h2x2 : 0 ≤ p.2 i i * p.2 j j - p.2 i j ^ 2 := by
    by_cases hij : i = j
    · subst hij; ring_nf; linarith
    · rcases eq_or_lt_of_le hdiag_j with hj0 | hjpos
      · have hq := hquad2 (p.2 i j) (-(p.2 i i + 1)) hij
        rw [← hj0] at hq ⊢
        nlinarith [sq_nonneg (p.2 i j)]
      · have hq := hquad2 (p.2 j j) (-p.2 i j) hij
        nlinarith
  refine ⟨hdiag_i, hi1, ?_⟩
  rw [abs_le]
  have hsq1 : p.2 i j ^ 2 ≤ 1 := by nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

theorem isCompact_qsmbSDPFeasible (n : ℕ) : IsCompact (qsmbSDPFeasible n) := by
  have hsub : qsmbSDPFeasible n ⊆ Set.Icc (0 : Fin n → ℝ) 1 ×ˢ
      Set.pi Set.univ fun _ : Fin n ↦ Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1 := by
    intro p hp
    have hx := mem_unitBox_iff.mp (qsmbSDPFeasible_mem_unitBox hp)
    refine ⟨⟨fun i ↦ (hx i).1, fun i ↦ (hx i).2⟩, fun i _ j _ ↦ ?_⟩
    exact abs_le.mp (qsmbSDPFeasible_entry_bounds hp i j).2.2
  refine (isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
    isCompact_Icc)).of_isClosed_subset ?_ hsub
  have h1 : IsClosed {p : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ | RLTUpperBound p.1 p.2} := by
    have heq : {p : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ | RLTUpperBound p.1 p.2} =
        ⋂ i, ⋂ j, {p | p.2 i j ≤ p.1 i} := by
      ext p; simp [RLTUpperBound]
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_le (by fun_prop) (by fun_prop)
  have h2 : IsClosed {p : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ |
      (borderedMatrix p.1 p.2).PosSemidef} := by
    have heq : {p : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ |
        (borderedMatrix p.1 p.2).PosSemidef} =
        {p | (borderedMatrix p.1 p.2).IsHermitian} ∩
          ⋂ z : Unit ⊕ Fin n → ℝ, {p | 0 ≤ star z ⬝ᵥ (borderedMatrix p.1 p.2 *ᵥ z)} := by
      ext p
      simp only [Set.mem_ofPred_eq, Matrix.posSemidef_iff_dotProduct_mulVec, Set.mem_inter_iff,
        Set.mem_iInter]
    rw [heq]
    refine IsClosed.inter ?_ (isClosed_iInter fun z ↦ isClosed_le continuous_const ?_)
    · have hher : {p : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ |
          (borderedMatrix p.1 p.2).IsHermitian} =
          ⋂ a, ⋂ b, {p | borderedMatrix p.1 p.2 b a = borderedMatrix p.1 p.2 a b} := by
        ext p
        simp only [Set.mem_ofPred_eq, Matrix.IsHermitian, Set.mem_iInter]
        exact ⟨fun h a b ↦ congrFun (congrFun h a) b, fun h ↦ Matrix.ext fun a b ↦ h a b⟩
      rw [hher]
      refine isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ isClosed_eq ?_ ?_
      all_goals
        rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | j <;>
          simp only [borderedMatrix, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq,
            Matrix.replicateRow_apply, Matrix.replicateCol_apply] <;>
          fun_prop
    · have hcont : Continuous (fun p : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦
          star z ⬝ᵥ (borderedMatrix p.1 p.2 *ᵥ z)) := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
          Fintype.univ_punit, Finset.sum_singleton, borderedMatrix, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.one_apply_eq, Matrix.replicateRow_apply, Matrix.replicateCol_apply]
        fun_prop
      exact hcont
  exact h1.inter h2

theorem qsmbSDPOptVal_le_qsmbOptVal {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (κ : ℝ) :
    qsmbSDPOptVal Q c κ ≤ qsmbOptVal Q c κ := by
  obtain ⟨x, hx⟩ := exists_isQSMBOptimal Q c κ
  rw [hx.qsmbOptVal_eq, ← sdpObj_vecMulVec]
  refine csInf_le ?_ ⟨(x, Matrix.vecMulVec x x), vecMulVec_mem_qsmbSDPFeasible hx.1, rfl⟩
  exact ((isCompact_qsmbSDPFeasible n).image (continuous_sdpObj Q c κ)).bddBelow

theorem exists_isQSMBSDPOptimal {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (κ : ℝ) :
    ∃ p, IsQSMBSDPOptimal Q c κ p := by
  obtain ⟨p, hp, hmin⟩ := (isCompact_qsmbSDPFeasible n).exists_isMinOn
    (nonempty_qsmbSDPFeasible n) (continuous_sdpObj Q c κ).continuousOn
  exact ⟨p, hp, fun q hq ↦ hmin hq⟩

theorem IsQSMBSDPOptimal.qsmbSDPOptVal_eq {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {c : Fin n → ℝ}
    {κ : ℝ} {p : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ} (hp : IsQSMBSDPOptimal Q c κ p) :
    qsmbSDPOptVal Q c κ = sdpObj Q c κ p := by
  refine le_antisymm ?_ ?_
  · refine csInf_le ?_ ⟨p, hp.1, rfl⟩
    exact ((isCompact_qsmbSDPFeasible n).image (continuous_sdpObj Q c κ)).bddBelow
  · refine le_csInf ((nonempty_qsmbSDPFeasible n).image _) ?_
    rintro _ ⟨q, hq, rfl⟩
    exact hp.2 q hq

/-- Base case `n = 0`: the SDP relaxation of QSMB is trivially tight. -/
theorem qsmb_sdp_tight_zero (Q : Matrix (Fin 0) (Fin 0) ℝ) (c : Fin 0 → ℝ) (κ : ℝ) :
    qsmbSDPOptVal Q c κ = qsmbOptVal Q c κ := by
  refine le_antisymm (qsmbSDPOptVal_le_qsmbOptVal Q c κ) ?_
  obtain ⟨p, hp⟩ := exists_isQSMBSDPOptimal Q c κ
  rw [hp.qsmbSDPOptVal_eq]
  have h1 : p.1 = 0 := Subsingleton.elim _ _
  have h2 : p.2 = Matrix.vecMulVec 0 0 := Subsingleton.elim _ _
  have hsdp : sdpObj Q c κ p = quadFun Q c κ 0 := by
    rw [← sdpObj_vecMulVec]
    exact congrArg (sdpObj Q c κ) (Prod.ext h1 h2)
  rw [hsdp]
  have h0 : (0 : Fin 0 → ℝ) ∈ unitBox 0 := mem_unitBox_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩
  exact qsmbOptVal_le_of_mem Q c κ h0

/-- Base case `n = 1`: the SDP relaxation is tight for any `(Q, c, κ)`. -/
theorem qsmb_sdp_tight_one (Q : Matrix (Fin 1) (Fin 1) ℝ) (c : Fin 1 → ℝ) (κ : ℝ) :
    qsmbSDPOptVal Q c κ = qsmbOptVal Q c κ := by
  refine le_antisymm (qsmbSDPOptVal_le_qsmbOptVal Q c κ) ?_
  obtain ⟨p, hp⟩ := exists_isQSMBSDPOptimal Q c κ
  rw [hp.qsmbSDPOptVal_eq]
  have hx0 : 0 ≤ p.1 0 ∧ p.1 0 ≤ 1 := (mem_unitBox_iff.mp (qsmbSDPFeasible_mem_unitBox hp.1)) 0
  have hschur := borderedMatrix_posSemidef_iff_sub_vecMulVec.mp hp.1.2
  have hlow : p.1 0 ^ 2 ≤ p.2 0 0 := by
    have h := hschur.diag_nonneg (i := 0)
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, sub_nonneg] at h
    linarith [sq (p.1 0)]
  have hhigh : p.2 0 0 ≤ p.1 0 := hp.1.1 0 0
  have hsdp_eq : sdpObj Q c κ p = Q 0 0 * p.2 0 0 + c 0 * p.1 0 + κ := by
    simp [sdpObj, frobInner_eq_sum, dotProduct]
  have hqsmb_eq : ∀ y : Fin 1 → ℝ, quadFun Q c κ y = Q 0 0 * (y 0) ^ 2 + c 0 * y 0 + κ := by
    intro y
    simp [quadFun_apply_sum]; ring
  rw [hsdp_eq]
  by_cases hQ : 0 ≤ Q 0 0
  · have hle : qsmbOptVal Q c κ ≤ quadFun Q c κ p.1 :=
      qsmbOptVal_le_of_mem Q c κ (qsmbSDPFeasible_mem_unitBox hp.1)
    rw [hqsmb_eq] at hle
    nlinarith
  · push Not at hQ
    have hlin : (Q 0 0 + c 0) * p.1 0 + κ ≤ Q 0 0 * p.2 0 0 + c 0 * p.1 0 + κ := by nlinarith
    have h0mem : (0 : Fin 1 → ℝ) ∈ unitBox 1 := mem_unitBox_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩
    have h1mem : (1 : Fin 1 → ℝ) ∈ unitBox 1 := mem_unitBox_iff.mpr fun _ ↦ ⟨zero_le_one, le_rfl⟩
    have hv0 := qsmbOptVal_le_of_mem Q c κ h0mem
    have hv1 := qsmbOptVal_le_of_mem Q c κ h1mem
    rw [hqsmb_eq] at hv0 hv1
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero, zero_add, Pi.one_apply, one_pow, mul_one] at hv0 hv1
    by_cases hslope : 0 ≤ Q 0 0 + c 0
    · nlinarith
    · push Not at hslope
      nlinarith

end QSMBAndSDP

end Papers.arxiv_2504_03996

end
