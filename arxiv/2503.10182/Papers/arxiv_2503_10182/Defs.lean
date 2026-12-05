module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Shkolnikov, Peter Petrov, "$PSL_2$
   tropicalization and lines on surfaces", arXiv:2503.10182, https://arxiv.org/abs/2503.10182.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.RingTheory.LaurentSeries.Puiseux.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.Rpow
import TauCeti.RingTheory.LaurentSeries.Puiseux.AlgClosure

/-!
# Foundations for $PSL_2$ Tropicalization

This module defines the ambient projective spaces $\mathbb{C}P^3$ and $\mathbb{K}P^3$ over
$\mathbb{C}$ and the field $\mathbb{K}$ of complex Puiseux series, the quadric $Q$, the open locus
$PSL_2$, the real structure fixing $PSU(2) \cong \mathbb{R}P^3$, hyperbolic $3$-space
$\mathbb{H}^3$, and the explicit $2 \times 2$ polar decomposition. All proofs use only standard
Lean axioms.
-/

namespace Papers.arxiv_2503_10182

open Matrix
open scoped ComplexConjugate LinearAlgebra.Projectivization MatrixOrder ComplexOrder

public section

/-! ### Ambient Spaces and Quadric -/

/-- The space of $2 \times 2$ matrices over a scalar type `R`. -/
abbrev Mat2 (R : Type*) := Matrix (Fin 2) (Fin 2) R

/-- The complex projective $3$-space $\mathbb{P}(\mathrm{Mat}_2(\mathbb{C}))$. -/
abbrev CP3 := ℙ ℂ (Mat2 ℂ)

/-- The field $\mathbb{K}$ of Puiseux series with complex coefficients. -/
noncomputable abbrev PuiseuxC := TauCeti.puiseuxField ℂ

/-- The projective $3$-space $\mathbb{P}(\mathrm{Mat}_2(\mathbb{K}))$ over Puiseux series. -/
noncomputable abbrev KP3 := ℙ PuiseuxC (Mat2 PuiseuxC)

/-- The quadric surface $Q(K) = \{ [B]_{K^*} \mid \det B = 0 \}$ in
$\mathbb{P}(\mathrm{Mat}_2(K))$. -/
def quadric (K : Type*) [Field K] : Set (ℙ K (Mat2 K)) :=
  { x | x.rep.det = 0 }

/-- Definitional unfolding of `quadric`. -/
theorem quadric_def (K : Type*) [Field K] :
    quadric K = { x : ℙ K (Mat2 K) | x.rep.det = 0 } := by
  unfold quadric; rfl

/-- Membership in `quadric K` via the chosen representative. -/
theorem mem_quadric_iff {K : Type*} [Field K] (x : ℙ K (Mat2 K)) :
    x ∈ quadric K ↔ x.rep.det = 0 := by
  unfold quadric; rfl

/-- Membership in `quadric K` for a projective class `Projectivization.mk K A hA`. -/
@[simp]
theorem mem_quadric_mk_iff {K : Type*} [Field K] {A : Mat2 K} (hA : A ≠ 0) :
    Projectivization.mk K A hA ∈ quadric K ↔ A.det = 0 := by
  rw [mem_quadric_iff]
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K A hA
  rw [← hc, Units.smul_def, Matrix.det_smul, Fintype.card_fin]
  simp [Units.ne_zero]

/-- The complex quadric surface $Q(\mathbb{C}) \subset \mathbb{C}P^3$. -/
abbrev QuadricC := { x : CP3 // x ∈ quadric ℂ }

/-- The open locus $PSL_2(K) = \mathbb{P}(\mathrm{Mat}_2(K)) \setminus Q(K)$. -/
def psl2Set (K : Type*) [Field K] : Set (ℙ K (Mat2 K)) :=
  (quadric K)ᶜ

/-- Definitional unfolding of `psl2Set`. -/
theorem psl2Set_def (K : Type*) [Field K] :
    psl2Set K = (quadric K)ᶜ := by
  unfold psl2Set; rfl

/-- Membership in `psl2Set K` via the chosen representative. -/
theorem mem_psl2Set_iff {K : Type*} [Field K] (x : ℙ K (Mat2 K)) :
    x ∈ psl2Set K ↔ x.rep.det ≠ 0 := by
  rw [psl2Set_def, Set.mem_compl_iff, mem_quadric_iff]

/-- Membership in `psl2Set K` for a projective class `Projectivization.mk K A hA`. -/
@[simp]
theorem mem_psl2Set_mk_iff {K : Type*} [Field K] {A : Mat2 K} (hA : A ≠ 0) :
    Projectivization.mk K A hA ∈ psl2Set K ↔ A.det ≠ 0 := by
  rw [psl2Set_def, Set.mem_compl_iff, mem_quadric_mk_iff]

/-- The complex algebraic group $PSL_2(\mathbb{C}) = \mathbb{C}P^3 \setminus Q(\mathbb{C})$. -/
abbrev PSL2C := { x : CP3 // x ∈ psl2Set ℂ }

/-- A matrix with determinant $1$ is nonzero. -/
theorem ne_zero_of_det_one {K : Type*} [Field K] {A : Mat2 K} (hA : A.det = 1) : A ≠ 0 := by
  intro h
  rw [h, Matrix.det_zero] at hA
  exact zero_ne_one hA

/-- Over an algebraically closed field, every point of `psl2Set K` has a determinant-$1$
representative. -/
theorem exists_rep_det_one {K : Type*} [Field K] [IsAlgClosed K] {x : ℙ K (Mat2 K)}
    (hx : x ∈ psl2Set K) :
    ∃ (A : Mat2 K) (hA : A ≠ 0), A.det = 1 ∧ Projectivization.mk K A hA = x := by
  have hdet : x.rep.det ≠ 0 := (mem_psl2Set_iff x).mp hx
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq x.rep.det (by norm_num : 0 < 2)
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hs
    exact hdet hs.symm
  let A : Mat2 K := s⁻¹ • x.rep
  have hAdet : A.det = 1 := by
    simp only [A, Matrix.det_smul, Fintype.card_fin]
    rw [← hs, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hs0)]
  refine ⟨A, ne_zero_of_det_one hAdet, hAdet, ?_⟩
  rw [Projectivization.mk_eq_mk_iff' K A x.rep (ne_zero_of_det_one hAdet) x.rep_ne_zero |>.2
    ⟨s⁻¹, rfl⟩]
  exact Projectivization.mk_rep x

/-- Two determinant-$1$ representatives of the same projective point differ by a sign. -/
theorem eq_or_eq_neg_of_mk_eq_of_det_one {K : Type*} [Field K] {A B : Mat2 K}
    (hA : A ≠ 0) (hB : B ≠ 0) (hdA : A.det = 1) (hdB : B.det = 1)
    (hmk : Projectivization.mk K A hA = Projectivization.mk K B hB) :
    A = B ∨ A = -B := by
  rw [Projectivization.mk_eq_mk_iff] at hmk
  obtain ⟨c, hc⟩ := hmk
  have hc2 : (c : K) ^ 2 = 1 := by
    have := congrArg Matrix.det hc
    rw [Units.smul_def, Matrix.det_smul, Fintype.card_fin, hdA, hdB, mul_one] at this
    exact this
  rcases sq_eq_one_iff.mp hc2 with h1 | h1
  · left; rw [← hc, Units.smul_def, h1, one_smul]
  · right; rw [← hc, Units.smul_def, h1, neg_one_smul]

/-! ### Real Structure and $PSU(2) \cong \mathbb{R}P^3$ -/

/-- The anti-linear involution $B \mapsto (B^{\mathrm{adj}})^*$ on $\mathrm{Mat}_2(\mathbb{C})$. -/
def realInvolutionMat (B : Mat2 ℂ) : Mat2 ℂ :=
  B.adjugateᴴ

/-- Definitional unfolding of `realInvolutionMat`. -/
theorem realInvolutionMat_def (B : Mat2 ℂ) :
    realInvolutionMat B = B.adjugateᴴ := by
  unfold realInvolutionMat; rfl

/-- Explicit entrywise matrix form of `realInvolutionMat`. -/
theorem realInvolutionMat_eq_of_entries (B : Mat2 ℂ) :
    realInvolutionMat B = !![star (B 1 1), -star (B 1 0); -star (B 0 1), star (B 0 0)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [realInvolutionMat_def, Matrix.adjugate_fin_two, Matrix.conjTranspose_apply]

/-- `realInvolutionMat` applied twice is the identity. -/
@[simp]
theorem realInvolutionMat_realInvolutionMat (B : Mat2 ℂ) :
    realInvolutionMat (realInvolutionMat B) = B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [realInvolutionMat_eq_of_entries]

/-- `realInvolutionMat` is an involution. -/
theorem realInvolutionMat_involutive : Function.Involutive realInvolutionMat :=
  realInvolutionMat_realInvolutionMat

/-- `realInvolutionMat` preserves zero. -/
@[simp]
theorem realInvolutionMat_zero : realInvolutionMat 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [realInvolutionMat_eq_of_entries]

/-- `realInvolutionMat` is additive. -/
@[simp]
theorem realInvolutionMat_add (A B : Mat2 ℂ) :
    realInvolutionMat (A + B) = realInvolutionMat A + realInvolutionMat B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [realInvolutionMat_eq_of_entries, add_comm]

/-- `realInvolutionMat` is conjugate-linear with respect to complex scalars. -/
@[simp]
theorem realInvolutionMat_smul (c : ℂ) (B : Mat2 ℂ) :
    realInvolutionMat (c • B) = star c • realInvolutionMat B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [realInvolutionMat_eq_of_entries]

/-- `realInvolutionMat` is $\mathbb{R}$-linear. -/
@[simp]
theorem realInvolutionMat_real_smul (r : ℝ) (B : Mat2 ℂ) :
    realInvolutionMat (r • B) = r • realInvolutionMat B := by
  have h : r • B = (r : ℂ) • B := by ext i j; simp [Complex.real_smul]
  rw [h, realInvolutionMat_smul, Complex.star_def, Complex.conj_ofReal]
  ext i j; simp [Complex.real_smul]

/-- `realInvolutionMat` commutes with negation. -/
@[simp]
theorem realInvolutionMat_neg (B : Mat2 ℂ) :
    realInvolutionMat (-B) = -realInvolutionMat B := by
  simpa using realInvolutionMat_smul (-1 : ℂ) B

/-- `realInvolutionMat` is multiplicative on $\mathrm{Mat}_2(\mathbb{C})$. -/
@[simp]
theorem realInvolutionMat_mul (A B : Mat2 ℂ) :
    realInvolutionMat (A * B) = realInvolutionMat A * realInvolutionMat B := by
  simp [realInvolutionMat_def, Matrix.adjugate_mul_distrib, Matrix.conjTranspose_mul]

/-- The determinant of `realInvolutionMat B` is the complex conjugate of `B.det`. -/
@[simp]
theorem det_realInvolutionMat (B : Mat2 ℂ) :
    (realInvolutionMat B).det = star B.det := by
  simp [realInvolutionMat_eq_of_entries, Matrix.det_fin_two]
  ring

/-- `realInvolutionMat B = 0` iff `B = 0`. -/
@[simp]
theorem realInvolutionMat_eq_zero_iff (B : Mat2 ℂ) :
    realInvolutionMat B = 0 ↔ B = 0 := by
  constructor
  · intro h
    have h1 := congrArg realInvolutionMat h
    simpa [realInvolutionMat_realInvolutionMat] using h1
  · rintro rfl; exact realInvolutionMat_zero

/-- The anti-holomorphic involution
$[B]_{\mathbb{C}^*} \mapsto [(B^{\mathrm{adj}})^*]_{\mathbb{C}^*}$ on $\mathbb{C}P^3$. -/
noncomputable def realInvolution (x : CP3) : CP3 :=
  Projectivization.mk ℂ (realInvolutionMat x.rep)
    (by rw [ne_eq, realInvolutionMat_eq_zero_iff]; exact x.rep_ne_zero)

/-- Action of `realInvolution` on a projective class. -/
@[simp]
theorem realInvolution_mk {B : Mat2 ℂ} (hB : B ≠ 0) :
    realInvolution (Projectivization.mk ℂ B hB) =
      Projectivization.mk ℂ (realInvolutionMat B)
        (by rw [ne_eq, realInvolutionMat_eq_zero_iff]; exact hB) := by
  unfold realInvolution
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ B hB
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 (star (c : ℂ)) (by simp [Units.ne_zero]), ?_⟩
  rw [← hc, Units.smul_def, Units.smul_def, realInvolutionMat_smul]
  rfl

/-- `realInvolution` applied twice is the identity. -/
@[simp]
theorem realInvolution_realInvolution (x : CP3) :
    realInvolution (realInvolution x) = x := by
  rw [← Projectivization.mk_rep x, realInvolution_mk, realInvolution_mk]
  simp only [realInvolutionMat_realInvolutionMat, Projectivization.mk_rep]

/-- `realInvolution` is an involution on $\mathbb{C}P^3$. -/
theorem realInvolution_involutive : Function.Involutive realInvolution :=
  realInvolution_realInvolution

/-- The complex quadric is invariant under `realInvolution`. -/
@[simp]
theorem realInvolution_mem_quadric_iff (x : CP3) :
    realInvolution x ∈ quadric ℂ ↔ x ∈ quadric ℂ := by
  rw [← Projectivization.mk_rep x, realInvolution_mk, mem_quadric_mk_iff, mem_quadric_mk_iff,
    det_realInvolutionMat, star_eq_zero]

/-- The real $4$-dimensional subspace of matrices fixed by `realInvolutionMat` (quaternions). -/
def QuaternionSubspace : Submodule ℝ (Mat2 ℂ) where
  carrier := { B | realInvolutionMat B = B }
  add_mem' {A B} hA hB := by
    change realInvolutionMat (A + B) = A + B
    rw [realInvolutionMat_add, hA, hB]
  zero_mem' := realInvolutionMat_zero
  smul_mem' r {B} hB := by
    change realInvolutionMat (r • B) = r • B
    rw [realInvolutionMat_real_smul, hB]

/-- Membership characterization of `QuaternionSubspace`. -/
@[simp]
theorem mem_quaternionSubspace_iff (B : Mat2 ℂ) :
    B ∈ QuaternionSubspace ↔ realInvolutionMat B = B := by
  unfold QuaternionSubspace; rfl

/-- Explicit entrywise characterization of `QuaternionSubspace`. -/
theorem mem_quaternionSubspace_entries_iff (B : Mat2 ℂ) :
    B ∈ QuaternionSubspace ↔ B 1 1 = star (B 0 0) ∧ B 1 0 = -star (B 0 1) := by
  rw [mem_quaternionSubspace_iff]
  constructor
  · intro h
    have h11 := congrFun (congrFun h 1) 1
    have h10 := congrFun (congrFun h 1) 0
    simp [realInvolutionMat_eq_of_entries] at h11 h10
    exact ⟨h11.symm, h10.symm⟩
  · rintro ⟨h11, h10⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [realInvolutionMat_eq_of_entries, h11, h10]

/-- Determinant formula on `QuaternionSubspace`. -/
theorem det_of_mem_quaternionSubspace {B : Mat2 ℂ} (hB : B ∈ QuaternionSubspace) :
    B.det = ((‖B 0 0‖ ^ 2 + ‖B 0 1‖ ^ 2 : ℝ) : ℂ) := by
  rcases (mem_quaternionSubspace_entries_iff B).mp hB with ⟨h11, h10⟩
  rw [Matrix.det_fin_two, h11, h10, mul_neg, sub_neg_eq_add]
  have hmul : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hmul, hmul, Complex.ofReal_add]

/-- A nonzero matrix in `QuaternionSubspace` has strictly positive real determinant. -/
theorem det_re_pos_of_mem_quaternionSubspace {B : Mat2 ℂ} (hB : B ∈ QuaternionSubspace)
    (hne : B ≠ 0) : 0 < B.det.re := by
  rw [det_of_mem_quaternionSubspace hB, Complex.ofReal_re]
  rcases (mem_quaternionSubspace_entries_iff B).mp hB with ⟨h11, h10⟩
  by_contra hle
  push Not at hle
  have h00 : ‖B 0 0‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖B 0 0‖, sq_nonneg ‖B 0 1‖]
  have h01 : ‖B 0 1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖B 0 0‖, sq_nonneg ‖B 0 1‖]
  have hz00 : B 0 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h00)
  have hz01 : B 0 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h01)
  apply hne
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h11, h10, hz00, hz01]

/-- A nonzero matrix in `QuaternionSubspace` has nonzero determinant. -/
theorem det_ne_zero_of_mem_quaternionSubspace {B : Mat2 ℂ} (hB : B ∈ QuaternionSubspace)
    (hne : B ≠ 0) : B.det ≠ 0 := by
  intro h0
  have := det_re_pos_of_mem_quaternionSubspace hB hne
  rw [h0, Complex.zero_re] at this
  exact lt_irrefl 0 this

/-- Explicit $\mathbb{R}$-linear equivalence between `QuaternionSubspace` and `Fin 4 → ℝ`. -/
def quaternionSubspaceEquivFin4 : QuaternionSubspace ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun B := ![(B.1 0 0).re, (B.1 0 0).im, (B.1 0 1).re, (B.1 0 1).im]
  map_add' A B := by ext i; fin_cases i <;> simp
  map_smul' r B := by ext i; fin_cases i <;> simp [Complex.real_smul]
  invFun v := ⟨!![⟨v 0, v 1⟩, ⟨v 2, v 3⟩; -star ⟨v 2, v 3⟩, star ⟨v 0, v 1⟩], by
    rw [mem_quaternionSubspace_entries_iff]; simp⟩
  left_inv B := by
    ext i j
    rcases (mem_quaternionSubspace_entries_iff B.1).mp B.2 with ⟨h11, h10⟩
    fin_cases i <;> fin_cases j <;> simp [h11, h10, Complex.eta]
  right_inv v := by ext i; fin_cases i <;> simp

/-- `QuaternionSubspace` has real dimension $4$. -/
theorem finrank_quaternionSubspace : Module.finrank ℝ QuaternionSubspace = 4 := by
  rw [quaternionSubspaceEquivFin4.finrank_eq, Module.finrank_fin_fun]

/-- The projective unitary group $PSU(2)$ as the real projectivization of `QuaternionSubspace`. -/
abbrev PSU2 := ℙ ℝ QuaternionSubspace

/-- The canonical embedding $PSU(2) \hookrightarrow \mathbb{C}P^3$. -/
noncomputable def psu2ToCP3 (u : PSU2) : CP3 :=
  Projectivization.mk ℂ u.rep.1 (by intro h; exact u.rep_ne_zero (Subtype.ext h))

/-- Action of `psu2ToCP3` on a real projective class in `QuaternionSubspace`. -/
@[simp]
theorem psu2ToCP3_mk {B : QuaternionSubspace} (hB : B ≠ 0) :
    psu2ToCP3 (Projectivization.mk ℝ B hB) =
      Projectivization.mk ℂ B.1 (fun h => hB (Subtype.ext h)) := by
  unfold psu2ToCP3
  obtain ⟨r, hr⟩ := Projectivization.exists_smul_eq_mk_rep ℝ B hB
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 ((r : ℝ) : ℂ) (Complex.ofReal_ne_zero.mpr r.ne_zero), ?_⟩
  have h1 : (Projectivization.mk ℝ B hB).rep.1 = (r : ℝ) • B.1 := congrArg Subtype.val hr.symm
  rw [h1]
  ext i j
  simp [Units.smul_def, Complex.real_smul]

/-- `psu2ToCP3` is injective. -/
theorem psu2ToCP3_injective : Function.Injective psu2ToCP3 := by
  intro u v huv
  rw [← Projectivization.mk_rep u, ← Projectivization.mk_rep v, psu2ToCP3_mk, psu2ToCP3_mk,
    Projectivization.mk_eq_mk_iff] at huv
  obtain ⟨c, hc⟩ := huv
  have hfix : star (c : ℂ) • v.rep.1 = (c : ℂ) • v.rep.1 := by
    have h1 := congrArg realInvolutionMat hc
    rw [Units.smul_def, realInvolutionMat_smul, u.rep.2, v.rep.2] at h1
    rw [h1, ← hc, Units.smul_def]
  have hcs : star (c : ℂ) = (c : ℂ) := by
    have hsub : (star (c : ℂ) - (c : ℂ)) • v.rep.1 = 0 := by
      rw [sub_smul, hfix, sub_self]
    have hne : v.rep.1 ≠ 0 := fun h => v.rep_ne_zero (Subtype.ext h)
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hne)
  have him : (c : ℂ).im = 0 := by
    have := congrArg Complex.im hcs
    simp at this
    linarith
  have hc_real : ((c : ℂ).re : ℂ) = (c : ℂ) := Complex.ext rfl (by simp [him])
  have hre0 : (c : ℂ).re ≠ 0 := by
    intro h0; apply c.ne_zero; rw [← hc_real, h0, Complex.ofReal_zero]
  rw [← Projectivization.mk_rep u, ← Projectivization.mk_rep v, Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 (c : ℂ).re hre0, Subtype.ext ?_⟩
  rw [← hc, Units.smul_def]
  ext i j; simp [Units.smul_def, Complex.real_smul, hc_real]

/-- `PSU2` is disjoint from the complex quadric. -/
theorem psu2ToCP3_mem_psl2Set (u : PSU2) : psu2ToCP3 u ∈ psl2Set ℂ := by
  rw [← Projectivization.mk_rep u, psu2ToCP3_mk, mem_psl2Set_mk_iff]
  exact det_ne_zero_of_mem_quaternionSubspace u.rep.2 (fun h => u.rep_ne_zero (Subtype.ext h))

/-- The image of `psu2ToCP3` is precisely the fixed-point locus of `realInvolution`. -/
theorem range_psu2ToCP3 : Set.range psu2ToCP3 = { x : CP3 | realInvolution x = x } := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    rw [Set.mem_ofPred_eq, ← Projectivization.mk_rep u, psu2ToCP3_mk, realInvolution_mk]
    have hu : realInvolutionMat u.rep.1 = u.rep.1 := (mem_quaternionSubspace_iff u.rep.1).mp u.rep.2
    simp only [hu]
  · intro hx
    rw [Set.mem_ofPred_eq] at hx
    have hx' : realInvolution (Projectivization.mk ℂ x.rep x.rep_ne_zero) =
        Projectivization.mk ℂ x.rep x.rep_ne_zero := by
      simpa [Projectivization.mk_rep] using hx
    rw [realInvolution_mk, Projectivization.mk_eq_mk_iff] at hx'
    obtain ⟨c, hc⟩ := hx'
    have hnorm : star (c : ℂ) * (c : ℂ) = 1 := by
      have h1 := congrArg realInvolutionMat hc
      rw [Units.smul_def, realInvolutionMat_smul, realInvolutionMat_realInvolutionMat] at h1
      rw [← hc, Units.smul_def, smul_smul] at h1
      have hsub : (star (c : ℂ) * (c : ℂ) - 1) • x.rep = 0 := by
        rw [sub_smul, one_smul, h1, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right x.rep_ne_zero)
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (c : ℂ) (by norm_num : 0 < 2)
    have hw0 : w ≠ 0 := by
      intro h0; rw [h0, zero_pow (by norm_num)] at hw; exact c.ne_zero hw.symm
    have hwnorm : star w * w = 1 := by
      have hnc2 : ‖(c : ℂ)‖ ^ 2 = 1 := by
        apply Complex.ofReal_injective
        simpa [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow] using hnorm
      have hnc : ‖(c : ℂ)‖ = 1 := by nlinarith [norm_nonneg (c : ℂ)]
      have h2 : ‖w‖ ^ 2 = 1 := by rw [← norm_pow, hw, hnc]
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, h2, Complex.ofReal_one]
    have hfix : realInvolutionMat (w • x.rep) = w • x.rep := by
      rw [realInvolutionMat_smul, ← hc, Units.smul_def, smul_smul, ← hw, sq, ← mul_assoc,
        hwnorm, one_mul]
    have hne : (⟨w • x.rep, hfix⟩ : QuaternionSubspace) ≠ 0 := by
      intro h0
      exact x.rep_ne_zero ((smul_eq_zero.mp (congrArg Subtype.val h0)).resolve_left hw0)
    refine ⟨Projectivization.mk ℝ ⟨w • x.rep, hfix⟩ hne, ?_⟩
    rw [psu2ToCP3_mk]
    have hmk : Projectivization.mk ℂ (w • x.rep) (fun h => hne (Subtype.ext h)) =
        Projectivization.mk ℂ x.rep x.rep_ne_zero := by
      rw [Projectivization.mk_eq_mk_iff]
      exact ⟨Units.mk0 w hw0, rfl⟩
    rw [hmk, Projectivization.mk_rep]

/-- Every matrix in $SU(2)$ belongs to `QuaternionSubspace`. -/
theorem mem_quaternionSubspace_of_mem_su2 (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    (U : Mat2 ℂ) ∈ QuaternionSubspace := by
  have hunit : (U : Mat2 ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    Matrix.specialUnitaryGroup_le_unitaryGroup U.2
  have hdet : (U : Mat2 ℂ).det = 1 := U.2.2
  have hmul : (U : Mat2 ℂ) * (U : Mat2 ℂ)ᴴ = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using hunit
  have hadj : (U : Mat2 ℂ).adjugate = (U : Mat2 ℂ)ᴴ := by
    calc (U : Mat2 ℂ).adjugate
        = (U : Mat2 ℂ).adjugate * 1 := (Matrix.mul_one _).symm
      _ = (U : Mat2 ℂ).adjugate * ((U : Mat2 ℂ) * (U : Mat2 ℂ)ᴴ) := by rw [hmul]
      _ = ((U : Mat2 ℂ).adjugate * (U : Mat2 ℂ)) * (U : Mat2 ℂ)ᴴ := (Matrix.mul_assoc _ _ _).symm
      _ = (U : Mat2 ℂ)ᴴ := by rw [Matrix.adjugate_mul, hdet, one_smul, Matrix.one_mul]
  rw [mem_quaternionSubspace_iff, realInvolutionMat_def, hadj, Matrix.conjTranspose_conjTranspose]

/-- Any matrix in `QuaternionSubspace` of determinant $1$ belongs to $SU(2)$. -/
theorem mem_su2_of_mem_quaternionSubspace_of_det_one {U : Mat2 ℂ} (hU : U ∈ QuaternionSubspace)
    (hdet : U.det = 1) : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have hadj : Uᴴ = U.adjugate := by
    have h1 := congrArg Matrix.conjTranspose ((mem_quaternionSubspace_iff U).mp hU)
    simpa [realInvolutionMat_def] using h1.symm
  refine ⟨?_, hdet⟩
  change U ∈ Matrix.unitaryGroup (Fin 2) ℂ
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hadj, Matrix.mul_adjugate, hdet,
    one_smul]

/-- The quotient map $SU(2) \to PSU(2)$. -/
noncomputable def su2ToPSU2 (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) : PSU2 :=
  Projectivization.mk ℝ ⟨U.1, mem_quaternionSubspace_of_mem_su2 U⟩
    (fun h => ne_zero_of_det_one U.2.2 (congrArg Subtype.val h))

/-- `su2ToPSU2` followed by `psu2ToCP3` sends $U \in SU(2)$ to $[U]_{\mathbb{C}^*}$. -/
@[simp]
theorem psu2ToCP3_su2ToPSU2 (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    psu2ToCP3 (su2ToPSU2 U) = Projectivization.mk ℂ U.1 (ne_zero_of_det_one U.2.2) := by
  unfold su2ToPSU2
  rw [psu2ToCP3_mk]

/-- The map $SU(2) \to PSU(2)$ is surjective. -/
theorem su2ToPSU2_surjective : Function.Surjective su2ToPSU2 := by
  intro u
  have hne : u.rep.1 ≠ 0 := fun h => u.rep_ne_zero (Subtype.ext h)
  have hpos : 0 < u.rep.1.det.re := det_re_pos_of_mem_quaternionSubspace u.rep.2 hne
  let r : ℝ := Real.sqrt u.rep.1.det.re
  have hrpos : 0 < r := Real.sqrt_pos.mpr hpos
  let U : Mat2 ℂ := r⁻¹ • u.rep.1
  have hUmem : U ∈ QuaternionSubspace := QuaternionSubspace.smul_mem r⁻¹ u.rep.2
  have hUdet : U.det = 1 := by
    have hU' : U = ((r⁻¹ : ℝ) : ℂ) • u.rep.1 := by ext i j; simp [U, Complex.real_smul]
    rw [hU', Matrix.det_smul, Fintype.card_fin, det_of_mem_quaternionSubspace u.rep.2]
    have hdetre : u.rep.1.det.re = ‖u.rep.1 0 0‖ ^ 2 + ‖u.rep.1 0 1‖ ^ 2 := by
      rw [det_of_mem_quaternionSubspace u.rep.2, Complex.ofReal_re]
    rw [← hdetre, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
  refine ⟨⟨U, mem_su2_of_mem_quaternionSubspace_of_det_one hUmem hUdet⟩, ?_⟩
  unfold su2ToPSU2
  rw [← Projectivization.mk_rep u, Projectivization.mk_eq_mk_iff]
  exact ⟨Units.mk0 r⁻¹ (inv_ne_zero hrpos.ne'), Subtype.ext rfl⟩

/-- Two elements of $SU(2)$ have the same image in $PSU(2)$ iff they are equal up to sign. -/
theorem su2ToPSU2_eq_iff (U V : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    su2ToPSU2 U = su2ToPSU2 V ↔ (U : Mat2 ℂ) = V ∨ (U : Mat2 ℂ) = -(V : Mat2 ℂ) := by
  constructor
  · intro h
    have hcp := congrArg psu2ToCP3 h
    rw [psu2ToCP3_su2ToPSU2, psu2ToCP3_su2ToPSU2] at hcp
    exact eq_or_eq_neg_of_mk_eq_of_det_one _ _ U.2.2 V.2.2 hcp
  · rintro (h | h)
    · exact congrArg su2ToPSU2 (Subtype.ext h)
    · unfold su2ToPSU2
      rw [Projectivization.mk_eq_mk_iff]
      exact ⟨-1, Subtype.ext (by simp [h])⟩

/-! ### Hyperbolic $3$-Space $\mathbb{H}^3$ and Polar Decomposition -/

/-- Squared Frobenius norm $\sum_{i,j} \|A_{ij}\|^2$ of a $2 \times 2$ complex matrix. -/
noncomputable def frobNormSq (A : Mat2 ℂ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, ‖A i j‖ ^ 2

/-- Definitional unfolding of `frobNormSq`. -/
theorem frobNormSq_def (A : Mat2 ℂ) :
    frobNormSq A = ∑ i : Fin 2, ∑ j : Fin 2, ‖A i j‖ ^ 2 := by
  unfold frobNormSq; rfl

/-- `frobNormSq A` is the trace of `A * Aᴴ` (viewed in `ℂ`). -/
theorem trace_mul_conjTranspose_eq_frobNormSq (A : Mat2 ℂ) :
    (A * Aᴴ).trace = (frobNormSq A : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    frobNormSq_def, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- `frobNormSq A` is nonnegative. -/
theorem frobNormSq_nonneg (A : Mat2 ℂ) : 0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `frobNormSq A = 0` iff `A = 0`. -/
@[simp]
theorem frobNormSq_eq_zero_iff (A : Mat2 ℂ) : frobNormSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    rw [frobNormSq_def, Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h
    ext i j
    have hi := h i (Finset.mem_univ i)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at hi
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hi j (Finset.mem_univ j)))
  · rintro rfl; simp [frobNormSq_def]

/-- For nonzero $A$, `0 < frobNormSq A`. -/
theorem frobNormSq_pos {A : Mat2 ℂ} (hA : A ≠ 0) : 0 < frobNormSq A :=
  lt_of_le_of_ne (frobNormSq_nonneg A) (Ne.symm ((frobNormSq_eq_zero_iff A).not.mpr hA))

/-- For nonzero $A$, `0 < (A * Aᴴ).trace.re`. -/
theorem trace_mul_conjTranspose_re_pos {A : Mat2 ℂ} (hA : A ≠ 0) :
    0 < (A * Aᴴ).trace.re := by
  rw [trace_mul_conjTranspose_eq_frobNormSq, Complex.ofReal_re]
  exact frobNormSq_pos hA

/-- `frobNormSq` scales quadratically under complex scalar multiplication. -/
@[simp]
theorem frobNormSq_smul (c : ℂ) (A : Mat2 ℂ) :
    frobNormSq (c • A) = ‖c‖ ^ 2 * frobNormSq A := by
  simp [frobNormSq_def, mul_pow]
  ring

/-- `frobNormSq` is invariant under `realInvolutionMat`. -/
@[simp]
theorem frobNormSq_realInvolutionMat (A : Mat2 ℂ) :
    frobNormSq (realInvolutionMat A) = frobNormSq A := by
  simp [frobNormSq_def, realInvolutionMat_eq_of_entries, Fin.sum_univ_two]
  ring

/-- The Hermitian-matrix model of hyperbolic $3$-space:
$\mathbb{H}^3 = \{ P \in \mathrm{Mat}_2(\mathbb{C}) \mid P > 0, \det P = 1 \}$. -/
def Hyp3 : Set (Mat2 ℂ) :=
  { P | P.PosDef ∧ P.det = 1 }

/-- Definitional unfolding of `Hyp3`. -/
theorem hyp3_def : Hyp3 = { P : Mat2 ℂ | P.PosDef ∧ P.det = 1 } := by
  unfold Hyp3; rfl

/-- Membership in `Hyp3`. -/
@[simp]
theorem mem_hyp3_iff (P : Mat2 ℂ) : P ∈ Hyp3 ↔ P.PosDef ∧ P.det = 1 := by
  unfold Hyp3; rfl

/-- If $\det A = 1$, then $A A^*$ is positive definite. -/
theorem mul_conjTranspose_posDef_of_det_one {A : Mat2 ℂ} (hA : A.det = 1) :
    (A * Aᴴ).PosDef := by
  have hinj : Function.Injective Aᴴ.mulVec := by
    have hdet' : IsUnit Aᴴ.det := by rw [Matrix.det_conjTranspose, hA, star_one]; exact isUnit_one
    intro x y hxy
    have h1 := congrArg Aᴴ⁻¹.mulVec hxy
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet'] using h1
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_mul_conjTranspose_self A, fun x hx => ?_⟩
  have hv : Aᴴ *ᵥ x ≠ 0 := by
    intro h0; exact hx (hinj (by simpa using h0))
  have hval : star x ⬝ᵥ (A * Aᴴ) *ᵥ x = ∑ i : Fin 2, ((‖(Aᴴ *ᵥ x) i‖ ^ 2 : ℝ) : ℂ) := by
    calc star x ⬝ᵥ (A * Aᴴ) *ᵥ x
        = (star x ᵥ* A) ⬝ᵥ (Aᴴ *ᵥ x) := by
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      _ = star (Aᴴ *ᵥ x) ⬝ᵥ (Aᴴ *ᵥ x) := by
            congr 1; ext i
            simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
      _ = ∑ i : Fin 2, ((‖(Aᴴ *ᵥ x) i‖ ^ 2 : ℝ) : ℂ) := by
            simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
              Complex.ofReal_pow]
  rw [hval, ← Complex.ofReal_sum]
  rw [Complex.lt_def]
  refine ⟨?_, by simp only [Complex.zero_im, Complex.ofReal_im]⟩
  simp only [Complex.zero_re, Complex.ofReal_re]
  exact Finset.sum_pos' (fun i _ => sq_nonneg _) <| by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    exact ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩

/-- The Hermitian factor $P = (A A^*)^{1/2}$ in the polar decomposition of $A$. -/
noncomputable def polarHerm (A : Mat2 ℂ) : Mat2 ℂ := (A * Aᴴ) ^ ((1 / 2 : ℝ))

/-- Definitional unfolding of `polarHerm`. -/
theorem polarHerm_def (A : Mat2 ℂ) : polarHerm A = (A * Aᴴ) ^ ((1 / 2 : ℝ)) := by
  unfold polarHerm; rfl

/-- Closed-form $2 \times 2$ formula for `polarHerm A` when $\det A = 1$. -/
theorem polarHerm_eq_of_det_one {A : Mat2 ℂ} (hA : A.det = 1) :
    polarHerm A = ((Real.sqrt ((A * Aᴴ).trace.re + 2) : ℂ)⁻¹) • (1 + A * Aᴴ) := by
  let M : Mat2 ℂ := A * Aᴴ
  have hMpd : M.PosDef := mul_conjTranspose_posDef_of_det_one hA
  have hMdet : M.det = 1 := by simp [M, Matrix.det_mul, hA]
  have htr_pos : 0 < M.trace.re := trace_mul_conjTranspose_re_pos (ne_zero_of_det_one hA)
  have htr_eq : M.trace = (M.trace.re : ℂ) := by
    rw [trace_mul_conjTranspose_eq_frobNormSq, Complex.ofReal_re]
  let s : ℝ := Real.sqrt (M.trace.re + 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  let Q : Mat2 ℂ := ((s : ℂ)⁻¹) • (1 + M)
  have hQpd : Q.PosDef := by
    have hsmul : Q = s⁻¹ • (1 + M) := by ext i j; simp [Q, Complex.real_smul]
    rw [hsmul]; exact (Matrix.PosDef.one.add hMpd).smul (inv_pos.mpr hs_pos)
  have hdet_entry : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by simpa [Matrix.det_fin_two] using hMdet
  have hMsq : M * M = M.trace • M - 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.diag]
    · linear_combination -hdet_entry
    · ring
    · ring
    · linear_combination -hdet_entry
  have hs2 : ((s : ℂ)⁻¹) * ((s : ℂ)⁻¹) = (M.trace + 2)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, ← sq, Real.sq_sqrt (by linarith),
      Complex.ofReal_add, Complex.ofReal_ofNat, ← htr_eq]
  have htr2_ne : M.trace + 2 ≠ 0 := by
    rw [htr_eq, ← Complex.ofReal_ofNat, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hQsq : Q * Q = M := by
    calc Q * Q
        = (((s : ℂ)⁻¹) * ((s : ℂ)⁻¹)) • ((1 + M) * (1 + M)) := by
            simp only [Q, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = (M.trace + 2)⁻¹ • (1 + (2 : ℂ) • M + M * M) := by
            rw [hs2]; congr 1
            simp only [add_mul, mul_add, one_mul, mul_one, two_smul]; abel
      _ = (M.trace + 2)⁻¹ • ((M.trace + 2) • M) := by
            rw [hMsq]; congr 1; rw [add_smul]; abel
      _ = M := by rw [smul_smul, inv_mul_cancel₀ htr2_ne, one_smul]
  rw [polarHerm_def, ← CFC.sqrt_eq_rpow]
  exact CFC.sqrt_unique hQsq hQpd.posSemidef.nonneg

/-- For $\det A = 1$, `polarHerm A` lies in $\mathbb{H}^3$. -/
theorem polarHerm_mem_hyp3 {A : Mat2 ℂ} (hA : A.det = 1) : polarHerm A ∈ Hyp3 := by
  have hMpd : (A * Aᴴ).PosDef := mul_conjTranspose_posDef_of_det_one hA
  have hMdet : (A * Aᴴ).det = 1 := by simp [Matrix.det_mul, hA]
  have htr_pos : 0 < (A * Aᴴ).trace.re := trace_mul_conjTranspose_re_pos (ne_zero_of_det_one hA)
  have hs_pos : 0 < Real.sqrt ((A * Aᴴ).trace.re + 2) := Real.sqrt_pos.mpr (by linarith)
  rw [mem_hyp3_iff]
  refine ⟨?_, ?_⟩
  · rw [polarHerm_eq_of_det_one hA]
    have hsmul : ((Real.sqrt ((A * Aᴴ).trace.re + 2) : ℂ)⁻¹) • (1 + A * Aᴴ) =
        (Real.sqrt ((A * Aᴴ).trace.re + 2))⁻¹ • (1 + A * Aᴴ) := by
      ext i j; simp [Complex.real_smul, mul_add]
    rw [hsmul]; exact (Matrix.PosDef.one.add hMpd).smul (inv_pos.mpr hs_pos)
  · rw [polarHerm_def, hMpd.posSemidef.det_rpow, hMdet]; simp

/-- For $\det A = 1$, `(polarHerm A) * (polarHerm A) = A * Aᴴ`. -/
theorem polarHerm_sq {A : Mat2 ℂ} (hA : A.det = 1) :
    polarHerm A * polarHerm A = A * Aᴴ := by
  rw [polarHerm_def, ← CFC.sqrt_eq_rpow]
  exact CFC.sqrt_mul_sqrt_self (A * Aᴴ) (mul_conjTranspose_posDef_of_det_one hA).posSemidef.nonneg

/-- The unitary factor $U = P^{-1} A$ in the polar decomposition of $A$. -/
noncomputable def polarUnit (A : Mat2 ℂ) : Mat2 ℂ := (polarHerm A)⁻¹ * A

/-- Definitional unfolding of `polarUnit`. -/
theorem polarUnit_def (A : Mat2 ℂ) : polarUnit A = (polarHerm A)⁻¹ * A := by
  unfold polarUnit; rfl

/-- For $\det A = 1$, the polar decomposition recovers `A = polarHerm A * polarUnit A`. -/
theorem polarHerm_mul_polarUnit {A : Mat2 ℂ} (hA : A.det = 1) :
    polarHerm A * polarUnit A = A := by
  have hdet : IsUnit (polarHerm A).det := by
    rw [((mem_hyp3_iff _).mp (polarHerm_mem_hyp3 hA)).2]; exact isUnit_one
  rw [polarUnit_def, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

/-- Closed-form $2 \times 2$ formula for `polarUnit A` when $\det A = 1$. -/
theorem polarUnit_eq_of_det_one {A : Mat2 ℂ} (hA : A.det = 1) :
    polarUnit A = ((Real.sqrt ((A * Aᴴ).trace.re + 2) : ℂ)⁻¹) • (A + realInvolutionMat A) := by
  have hPdet : (polarHerm A).det = 1 := ((mem_hyp3_iff _).mp (polarHerm_mem_hyp3 hA)).2
  have hPinv : (polarHerm A)⁻¹ = (polarHerm A).adjugate := by
    rw [Matrix.inv_def, hPdet, Ring.inverse_one, one_smul]
  have hadj_add : ∀ X Y : Mat2 ℂ, (X + Y).adjugate = X.adjugate + Y.adjugate := by
    intro X Y; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, add_comm]
  have hadj_mul : (A * Aᴴ).adjugate * A = realInvolutionMat A := by
    rw [Matrix.adjugate_mul_distrib, Matrix.mul_assoc, Matrix.adjugate_mul, hA, one_smul,
      Matrix.mul_one, ← Matrix.adjugate_conjTranspose, realInvolutionMat_def]
  rw [polarUnit_def, hPinv, polarHerm_eq_of_det_one hA, Matrix.adjugate_smul, Fintype.card_fin,
    show 2 - 1 = 1 by rfl, pow_one, hadj_add, Matrix.adjugate_one, Matrix.smul_mul,
    Matrix.add_mul, Matrix.one_mul, hadj_mul]

/-- For $\det A = 1$, `polarUnit A` belongs to $SU(2)$. -/
theorem polarUnit_mem_su2 {A : Mat2 ℂ} (hA : A.det = 1) :
    polarUnit A ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  apply mem_su2_of_mem_quaternionSubspace_of_det_one
  · rw [mem_quaternionSubspace_iff, polarUnit_eq_of_det_one hA, realInvolutionMat_smul,
      realInvolutionMat_add, realInvolutionMat_realInvolutionMat]
    congr 1
    · simp
    · exact add_comm _ _
  · have hPdet : (polarHerm A).det = 1 := ((mem_hyp3_iff _).mp (polarHerm_mem_hyp3 hA)).2
    rw [polarUnit_def, Matrix.det_mul, Matrix.det_nonsing_inv, hPdet, Ring.inverse_one, hA,
      one_mul]

end

end Papers.arxiv_2503_10182
