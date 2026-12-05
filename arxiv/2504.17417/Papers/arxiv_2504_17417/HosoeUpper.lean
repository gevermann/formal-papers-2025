module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Peruzzo, Giacomo Baggio, Francesco
   Ticozzi, "Obtaining Structural Network Controllability with Higher-Order Local Dynamics",
   arXiv:2504.17417 (v1), https://arxiv.org/abs/2504.17417. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17417.Defs

import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Upper Bound of Hosoe's Generic Controllability Dimension Theorem

This module proves the unconditional upper bound of Hosoe's theorem (`d_c ≤ max |Z|`) from Section
III.A of Marco Peruzzo, Giacomo Baggio, and Francesco Ticozzi, *"Obtaining Structural Network
Controllability with Higher-Order Local Dynamics"* (`arXiv:2504.17417`), without requiring
input-accessibility.

## Main declarations

- `Papers.arxiv_2504_17417.StructuredSystem.controllabilityRank_le_maxDisjointCoverSize`:
  every admissible realization `(A, B)` has controllability rank at most `sys.maxDisjointCoverSize`.
- `Papers.arxiv_2504_17417.StructuredSystem.genericControllabilityDim_le_maxDisjointCoverSize`:
  `sys.genericControllabilityDim ≤ sys.maxDisjointCoverSize`.

## Source correspondence

- Section III.A, Theorem 1 (`\label{thm:gen_dim}`, lines 181–183), upper-bound direction:
  `StructuredSystem.controllabilityRank_le_maxDisjointCoverSize`,
  `StructuredSystem.genericControllabilityDim_le_maxDisjointCoverSize`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_17417

open scoped Matrix
open Polynomial

/-! ### 1. Upper Bound of Hosoe's Theorem (Unconditional) -/

section UpperBound

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff ℝ k) f s

private lemma fromCols_charmatrix_mul_fromBlocks_eq {n m : ℕ}
    (P Pinv M : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin n) (Fin m) ℝ)
    (hPPinv : P * Pinv = 1) :
    (P.map Polynomial.C) *
      Matrix.fromCols M.charmatrix (-(G.map Polynomial.C)) *
        Matrix.fromBlocks (Pinv.map Polynomial.C) 0 0 (1 : Matrix (Fin m) (Fin m) ℝ[X]) =
      Matrix.fromCols (Matrix.charmatrix (P * M * Pinv)) (-((P * G).map Polynomial.C)) := by
  have hC (N : Matrix (Fin n) (Fin n) ℝ) : Polynomial.C.mapMatrix N = N.map Polynomial.C := rfl
  have hPPinvC : P.map Polynomial.C * Pinv.map Polynomial.C = 1 := by
    rw [← Matrix.map_mul, hPPinv]
    exact Matrix.ext fun i j ↦ by simp [Matrix.one_apply, apply_ite Polynomial.C]
  have h1 : P.map Polynomial.C * M.charmatrix * Pinv.map Polynomial.C =
      (P * M * Pinv).charmatrix := by
    simp only [Matrix.charmatrix, Matrix.mul_sub, Matrix.sub_mul]
    have hsc1 : P.map Polynomial.C * Matrix.scalar (Fin n) (X : ℝ[X]) =
        Matrix.scalar (Fin n) (X : ℝ[X]) * P.map Polynomial.C :=
      (Matrix.scalar_comm (X : ℝ[X]) Polynomial.commute_X (P.map Polynomial.C)).symm
    have hmul : P.map Polynomial.C * Polynomial.C.mapMatrix M * Pinv.map Polynomial.C =
        Polynomial.C.mapMatrix (P * M * Pinv) := by
      rw [hC M, hC (P * M * Pinv), ← Matrix.map_mul, ← Matrix.map_mul]
    rw [hsc1, Matrix.mul_assoc (Matrix.scalar (Fin n) (X : ℝ[X])), hPPinvC, Matrix.mul_one, hmul]
  rw [Matrix.mul_fromCols, Matrix.fromCols_mul_fromBlocks]
  congr 1
  · rw [Matrix.mul_zero, add_zero, h1]
  · rw [Matrix.mul_zero, zero_add, Matrix.mul_one, Matrix.mul_neg, ← Matrix.map_mul]

private lemma exists_det_submatrix_coeff_zero_ne_zero {r m : ℕ}
    (A : Matrix (Fin r) (Fin r) ℝ) (B : Matrix (Fin r) (Fin m) ℝ)
    (hctrl : Matrix.IsControllable A B) :
    ∃ f : Fin r → Fin r ⊕ Fin m, Function.Injective f ∧
      ((Matrix.fromCols A.charmatrix (-(B.map Polynomial.C))).submatrix id f).det.coeff 0 ≠ 0 := by
  classical
  let M₀ : Matrix (Fin r) (Fin r ⊕ Fin m) ℝ := Matrix.fromCols (-A) (-B)
  have hinjT : Function.Injective M₀ᵀ.mulVec := by
    change Function.Injective M₀ᵀ.mulVecLin
    rw [injective_iff_map_eq_zero]
    intro v hv
    let φ := algebraMap ℝ ℂ
    have hAvℂ : (Aᵀ.map φ) *ᵥ (φ ∘ v) = (0 : ℂ) • (φ ∘ v) := by
      ext i
      have hi := congrFun hv (Sum.inl i)
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M₀, Matrix.transpose_apply,
        Matrix.fromCols_apply_inl, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib,
        Pi.zero_apply, neg_eq_zero] at hi
      simpa [Matrix.mulVec, dotProduct, φ] using congrArg φ hi
    have hBvℂ : (Bᵀ.map φ) *ᵥ (φ ∘ v) = 0 := by
      ext s
      have hs := congrFun hv (Sum.inr s)
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M₀, Matrix.transpose_apply,
        Matrix.fromCols_apply_inr, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib,
        Pi.zero_apply, neg_eq_zero] at hs
      simpa [Matrix.mulVec, dotProduct, φ] using congrArg φ hs
    have hv0ℂ : φ ∘ v = 0 := by
      by_contra hne
      exact Matrix.isControllable_real_iff_pbh.mp hctrl 0 (φ ∘ v) hne hAvℂ hBvℂ
    exact funext fun i ↦ (algebraMap ℝ ℂ).injective (congrFun hv0ℂ i)
  obtain ⟨f, hf⟩ := Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp
    (Matrix.mulVec_injective_iff.mp hinjT)
  refine ⟨f, f.injective, ?_⟩
  let ev0 : ℝ[X] →+* ℝ := Polynomial.evalRingHom 0
  have hmat : ((Matrix.fromCols A.charmatrix (-(B.map Polynomial.C))).submatrix id f).map ev0 =
      M₀.submatrix id f := by
    ext i j
    cases hfj : f j with
    | inl k => by_cases hik : i = k <;> simp [ev0, M₀, hfj, hik]
    | inr s => simp [ev0, M₀, hfj]
  rw [Polynomial.coeff_zero_eq_eval_zero]
  change ev0 _ ≠ 0
  rw [RingHom.map_det ev0 _]
  change (((Matrix.fromCols A.charmatrix (-(B.map Polynomial.C))).submatrix id f).map ev0).det ≠ 0
  rw [hmat]; exact hf

private lemma fromBlocks_zero_pow_eq {a b : ℕ} (M₁ : Matrix (Fin a) (Fin a) ℝ)
    (M₂ : Matrix (Fin a) (Fin b) ℝ) (M₃ : Matrix (Fin b) (Fin b) ℝ) (t : ℕ) :
    ∃ X : Matrix (Fin a) (Fin b) ℝ,
      (Matrix.fromBlocks M₁ M₂ 0 M₃) ^ t = Matrix.fromBlocks (M₁ ^ t) X 0 (M₃ ^ t) := by
  induction t with
  | zero => exact ⟨0, by simp [Matrix.fromBlocks_one]⟩
  | succ t ih =>
    obtain ⟨X, hX⟩ := ih
    exact ⟨X * M₃ + M₁ ^ t * M₂, by simp [pow_succ, hX, Matrix.fromBlocks_multiply, add_comm]⟩

private lemma isControllable_sub_of_kalman {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    let r := Matrix.observabilityRank Aᵀ Bᵀ
    let e := Matrix.kalmanBlockEquiv (by simpa using Matrix.observabilityRank_le Aᵀ Bᵀ)
    ∀ (P : Matrix (Fin n) (Fin n) ℝ) (M₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ)
      (M₂ : Matrix (Fin (n - r)) (Fin r) ℝ) (M₃ : Matrix (Fin r) (Fin r) ℝ)
      (G₁ : Matrix (Fin m) (Fin r) ℝ),
      IsUnit P.det →
      (P * Aᵀ * P⁻¹).submatrix e e = Matrix.fromBlocks M₁ M₂ 0 M₃ →
      (Bᵀ * P⁻¹).submatrix id e = Matrix.fromCols 0 G₁ →
      Matrix.IsControllable M₃ᵀ G₁ᵀ := by
  intro r e P M₁ M₂ M₃ G₁ hPdet hM hG
  rw [Matrix.isControllable_iff_isObservable_transpose_field,
    Matrix.isObservable_iff_forall_eq_zero]
  let Q : Matrix (Fin (n - r) ⊕ Fin r) (Fin n) ℝ := P.submatrix e id
  let Qinv : Matrix (Fin n) (Fin (n - r) ⊕ Fin r) ℝ := P⁻¹.submatrix id e
  have hQQinv : Q * Qinv = 1 := by
    ext i j
    have h1 : (Q * Qinv) i j = (P * P⁻¹) (e i) (e j) := by simp [Q, Qinv, Matrix.mul_apply]
    simp [h1, Matrix.mul_nonsing_inv P hPdet, Matrix.one_apply]
  have hQinvQ : Qinv * Q = 1 := by
    ext i j
    change ∑ k : Fin (n - r) ⊕ Fin r, P⁻¹ i (e k) * P (e k) j = _
    rw [Equiv.sum_comp e (fun k ↦ P⁻¹ i k * P k j), ← Matrix.mul_apply,
      Matrix.nonsing_inv_mul P hPdet]
  let Mtilde : Matrix (Fin (n - r) ⊕ Fin r) (Fin (n - r) ⊕ Fin r) ℝ :=
    Matrix.fromBlocks M₁ M₂ 0 M₃
  let Gtilde : Matrix (Fin m) (Fin (n - r) ⊕ Fin r) ℝ := Matrix.fromCols 0 G₁
  have hGMpow (t : ℕ) : Gtilde * Mtilde ^ t = Matrix.fromCols 0 (G₁ * M₃ ^ t) := by
    obtain ⟨X, hX⟩ := fromBlocks_zero_pow_eq M₁ M₂ M₃ t
    rw [hX]; ext s (i | j) <;> simp [Gtilde, Matrix.mul_apply, Fintype.sum_sum_type]
  have hconjPow (t : ℕ) : Mtilde ^ t = Q * Aᵀ ^ t * Qinv := by
    induction t with
    | zero => simp [hQQinv]
    | succ t ih =>
      have hM1 : Mtilde = Q * Aᵀ * Qinv := by
        dsimp only [Mtilde]; rw [← hM]; ext i j; simp [Q, Qinv, Matrix.mul_apply]
      rw [pow_succ, ih, hM1, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.mul_assoc (Q * Aᵀ ^ t) Qinv Q, hQinvQ, Matrix.mul_one, Matrix.mul_assoc Q,
        ← pow_succ]
  have hGpow (t : ℕ) : Gtilde * Mtilde ^ t * Q = Bᵀ * Aᵀ ^ t := by
    have hG1 : Gtilde = Bᵀ * Qinv := by
      dsimp only [Gtilde]; rw [← hG]; ext i j; simp [Qinv, Matrix.mul_apply]
    rw [hconjPow, hG1]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Qinv Q, hQinvQ, Matrix.one_mul, Matrix.mul_one]
  let U0 : Submodule ℝ (Fin (n - r) ⊕ Fin r → ℝ) :=
    LinearMap.ker (Matrix.fromCols (0 : Matrix (Fin r) (Fin (n - r)) ℝ) 1).mulVecLin
  have hU0_mem_iff (y : Fin (n - r) ⊕ Fin r → ℝ) : y ∈ U0 ↔ ∀ j, y (Sum.inr j) = 0 := by
    simp [U0, LinearMap.mem_ker, funext_iff]
  have hU0_le : U0 ≤ Matrix.unobservableSubmodule Mtilde Gtilde := by
    intro y hy; rw [Matrix.mem_unobservableSubmodule_iff]; intro t
    rw [hGMpow t]; ext s
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, (hU0_mem_iff y).mp hy]
  have hU0_finrank : Module.finrank ℝ U0 = n - r := by
    let incl : (Fin (n - r) → ℝ) →ₗ[ℝ] (Fin (n - r) ⊕ Fin r → ℝ) :=
      { toFun := fun z ↦ Sum.elim z 0
        map_add' := fun _ _ ↦ by ext x; cases x <;> simp
        map_smul' := fun _ _ ↦ by ext x; cases x <;> simp }
    have hrange : LinearMap.range incl = U0 := by
      ext y; rw [LinearMap.mem_range, hU0_mem_iff]
      refine ⟨fun ⟨z, hz⟩ j ↦ by simp [← hz, incl], fun hy ↦ ⟨fun i ↦ y (Sum.inl i), ?_⟩⟩
      ext (i | j) <;> simp [incl, hy]
    rw [← hrange, LinearMap.finrank_range_of_inj (fun _ _ h ↦ by
      ext i; exact congrFun h (Sum.inl i)), Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  let eQ : (Fin n → ℝ) ≃ₗ[ℝ] (Fin (n - r) ⊕ Fin r → ℝ) :=
    LinearEquiv.ofLinearMap Q.mulVecLin Qinv.mulVecLin
      (LinearMap.ext fun y ↦ by simp [Matrix.mulVec_mulVec, hQQinv])
      (LinearMap.ext fun y ↦ by simp [Matrix.mulVec_mulVec, hQinvQ])
  have hUnobs_eq :
      Matrix.unobservableSubmodule Mtilde Gtilde =
        (Matrix.unobservableSubmodule Aᵀ Bᵀ).map (eQ : (Fin n → ℝ) →ₗ[ℝ] _) := by
    ext y; constructor
    · intro hy; rw [Matrix.mem_unobservableSubmodule_iff] at hy
      refine ⟨Qinv *ᵥ y, Matrix.mem_unobservableSubmodule_iff.mpr fun t ↦ ?_,
        by simp [eQ, Matrix.mulVec_mulVec, hQQinv]⟩
      rw [← hGpow t, Matrix.mulVec_mulVec, Matrix.mul_assoc (Gtilde * Mtilde ^ t) Q Qinv, hQQinv,
        Matrix.mul_one]
      exact hy t
    · rintro ⟨v, hv, rfl⟩
      rw [SetLike.mem_coe, Matrix.mem_unobservableSubmodule_iff] at hv
      exact Matrix.mem_unobservableSubmodule_iff.mpr fun t ↦ by
        change (Gtilde * Mtilde ^ t) *ᵥ (Q *ᵥ v) = 0
        rw [Matrix.mulVec_mulVec, hGpow t]; exact hv t
  have hU0_eq : U0 = Matrix.unobservableSubmodule Mtilde Gtilde := by
    refine Submodule.eq_of_le_of_finrank_eq hU0_le (hU0_finrank.trans ?_)
    rw [hUnobs_eq, LinearEquiv.finrank_map_eq]
    simpa [r] using (Matrix.finrank_unobservableSubmodule_eq_sub Aᵀ Bᵀ).symm
  intro x hx
  have hy_mem : Sum.elim (0 : Fin (n - r) → ℝ) x ∈ Matrix.unobservableSubmodule Mtilde Gtilde := by
    rw [Matrix.mem_unobservableSubmodule_iff]; intro t; rw [hGMpow t]; ext s
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using congrFun (hx t) s
  rw [← hU0_eq, hU0_mem_iff] at hy_mem
  exact _root_.funext hy_mem

private lemma exists_injective_col_det_coeff_ne_zero {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] (P : Matrix V W ℝ[X]) (R : Matrix W V ℝ) (k : ℕ)
    (hk : (P * R.map Polynomial.C).det.coeff k ≠ 0) :
    ∃ g : V → W, Function.Injective g ∧ (P.submatrix id g).det.coeff k ≠ 0 := by
  classical
  let M : Matrix V V ℝ[X] := P * R.map Polynomial.C
  have hrow : Mᵀ = fun j ↦ ∑ w : W, Polynomial.C (R w j) • (fun i ↦ P i w) :=
    _root_.funext fun j ↦ _root_.funext fun i ↦ by
      simp [M, Matrix.mul_apply, Finset.sum_apply, mul_comm]
  let D : (V → ℝ[X]) [⋀^V]→ₗ[ℝ[X]] ℝ[X] := Matrix.detRowAlternating
  have hdet : M.det = ∑ f : V → W,
      Polynomial.C (∏ j : V, R (f j) j) * (P.submatrix id f).det := by
    rw [← Matrix.det_transpose M]; change D.toMultilinearMap Mᵀ = _
    rw [hrow, MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [D.toMultilinearMap.map_smul_univ, smul_eq_mul, map_prod,
      ← Matrix.det_transpose (P.submatrix id f)]
    rfl
  rw [hdet, coeff_finset_sum] at hk
  obtain ⟨f, _, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  rw [Polynomial.coeff_C_mul] at hf
  have hdet_coeff : (P.submatrix id f).det.coeff k ≠ 0 := right_ne_zero_of_mul hf
  refine ⟨f, fun j₁ j₂ heq ↦ ?_, hdet_coeff⟩
  by_contra hne
  exact hdet_coeff (by
    rw [Matrix.det_zero_of_column_eq hne (fun i ↦ by simp [heq]), Polynomial.coeff_zero])

private lemma exists_finset_inj_adj_of_det_coeff_ne_zero {V U P : Type*}
    [Fintype V] [DecidableEq V] (sys : StructuredSystem V U P)
    {A : Matrix V V ℝ} {B : Matrix V U ℝ} (hAB : sys.IsRealization A B)
    {g : V → V ⊕ U} (hg : Function.Injective g) {k : ℕ}
    (hk : ((Matrix.fromCols A.charmatrix (-(B.map Polynomial.C))).submatrix id g).det.coeff k ≠ 0) :
    ∃ (Z : Finset V) (ψ : V → V ⊕ U),
      Function.Injective ψ ∧ Fintype.card V - k ≤ Z.card ∧
      (∀ i ∈ Z, sys.systemDigraph.Adj (ψ i) (.inl i)) ∧
      (∀ i ∈ Z, ∀ j : V, ψ i = .inl j → j ∈ Z) := by
  classical
  let P_V := Matrix.fromCols A.charmatrix (-(B.map Polynomial.C))
  change (P_V.submatrix id g).det.coeff k ≠ 0 at hk
  rw [Matrix.det_apply', coeff_finset_sum] at hk
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  let ψ : V → V ⊕ U := g ∘ σ.symm
  have hprod_coeff : (∏ i : V, P_V i (ψ i)).coeff k ≠ 0 := by
    have hreidx : ∏ i : V, P_V (σ i) (g i) = ∏ i : V, P_V i (ψ i) :=
      (Equiv.prod_comp σ.symm (fun i ↦ P_V (σ i) (g i))).symm.trans
        (Finset.prod_congr rfl fun i _ ↦ by simp [ψ])
    have hsign : ((Equiv.Perm.sign σ : ℤ) : ℝ[X]) =
        Polynomial.C ((Equiv.Perm.sign σ : ℤ) : ℝ) := by norm_cast
    change (((Equiv.Perm.sign σ : ℤ) : ℝ[X]) * ∏ i : V, P_V (σ i) (g i)).coeff k ≠ 0 at hσ
    rw [hreidx, hsign, Polynomial.coeff_C_mul] at hσ
    exact right_ne_zero_of_mul hσ
  let S₀ : Finset V := Finset.univ.filter fun i ↦ ψ i = .inl i
  have hsplit : ∏ i : V, P_V i (ψ i) =
      (∏ i ∈ S₀, (Polynomial.X - Polynomial.C (A i i))) *
        (∏ i ∈ Finset.univ \ S₀, P_V i (ψ i)) := by
    rw [← Finset.prod_sdiff (Finset.filter_subset (fun i ↦ ψ i = .inl i)
      (Finset.univ : Finset V)), mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun i hi ↦ by simp [P_V, (Finset.mem_filter.mp hi).2]
  have hdiag_exp : ∏ i ∈ S₀, (Polynomial.X - Polynomial.C (A i i)) =
      ∑ F ∈ S₀.powerset,
        Polynomial.C (∏ i ∈ S₀ \ F, (-A i i)) * Polynomial.X ^ F.card := by
    have hadd : ∏ i ∈ S₀, (Polynomial.X - Polynomial.C (A i i)) =
        ∏ i ∈ S₀, (Polynomial.X + Polynomial.C (-A i i)) :=
      Finset.prod_congr rfl fun i _ ↦ by rw [sub_eq_add_neg, map_neg]
    rw [hadd, Finset.prod_add]
    exact Finset.sum_congr rfl fun F _ ↦ by rw [Finset.prod_const, map_prod, mul_comm]
  have hterm : ∀ i : V, ∃ d : ℝ, i ∈ Finset.univ \ S₀ →
      P_V i (ψ i) = Polynomial.C d ∧ (d ≠ 0 → sys.systemDigraph.Adj (ψ i) (.inl i)) := by
    intro i; by_cases hi : i ∈ Finset.univ \ S₀
    · have hne : ψ i ≠ .inl i := fun h ↦
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      cases hψi : ψ i with
      | inl j =>
        have hij : i ≠ j := fun h ↦ hne (h ▸ hψi)
        refine ⟨-A i j, fun _ ↦ ⟨by simp [P_V, hij], fun hd ↦ ?_⟩⟩
        rw [sys.systemDigraph_adj_inl_inl]
        by_contra hfalse
        exact neg_ne_zero.mp hd (hAB.1 i j (Bool.eq_false_iff.mpr hfalse))
      | inr s =>
        refine ⟨-B i s, fun _ ↦ ⟨by simp [P_V], fun hd ↦ ?_⟩⟩
        rw [sys.systemDigraph_adj_inr_inl]
        by_contra hfalse
        exact neg_ne_zero.mp hd (hAB.2 i s (Bool.eq_false_iff.mpr hfalse))
    · exact ⟨0, fun h ↦ (hi h).elim⟩
  choose d hd using hterm
  let c : ℝ := ∏ i ∈ Finset.univ \ S₀, d i
  have hc_eq : ∏ i ∈ Finset.univ \ S₀, P_V i (ψ i) = Polynomial.C c := by
    rw [map_prod]; exact Finset.prod_congr rfl fun i hi ↦ (hd i hi).1
  rw [hsplit, hdiag_exp, hc_eq, Finset.sum_mul, coeff_finset_sum] at hprod_coeff
  obtain ⟨F, hF_mem, hF_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hprod_coeff
  have hmul_eq : Polynomial.C (∏ i ∈ S₀ \ F, (-A i i)) * Polynomial.X ^ F.card * Polynomial.C c =
      Polynomial.C ((∏ i ∈ S₀ \ F, (-A i i)) * c) * Polynomial.X ^ F.card := by
    rw [map_mul]; ring
  rw [hmul_eq, Polynomial.coeff_C_mul_X_pow] at hF_nz
  split_ifs at hF_nz with hcard
  · have hc_ne : c ≠ 0 := right_ne_zero_of_mul hF_nz
    have hdiag_ne : ∏ i ∈ S₀ \ F, (-A i i) ≠ 0 := left_ne_zero_of_mul hF_nz
    refine ⟨Finset.univ \ F, ψ, hg.comp σ.symm.injective, ?_, ?_, ?_⟩
    · rw [Finset.card_sdiff_of_subset (Finset.subset_univ F), Finset.card_univ, hcard]
    · intro i hi
      by_cases hiS : i ∈ S₀
      · have hAii : A i i ≠ 0 := neg_ne_zero.mp (Finset.prod_ne_zero_iff.mp hdiag_ne i
          (Finset.mem_sdiff.mpr ⟨hiS, (Finset.mem_sdiff.mp hi).2⟩))
        rw [(Finset.mem_filter.mp hiS).2, sys.systemDigraph_adj_inl_inl]
        by_contra hfalse; exact hAii (hAB.1 i i (Bool.eq_false_iff.mpr hfalse))
      · have hi' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiS⟩
        exact (hd i hi').2 (Finset.prod_ne_zero_iff.mp hc_ne i hi')
    · intro i hi j hψi
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, fun hjF ↦ ?_⟩
      have hψj : ψ j = .inl j :=
        (Finset.mem_filter.mp (Finset.mem_powerset.mp hF_mem hjF)).2
      exact (Finset.mem_sdiff.mp hi).2 ((hg.comp σ.symm.injective) (hψi.trans hψj.symm) ▸ hjF)
  · exact (hF_nz rfl).elim

private def stepV {V U : Type*} (succ : SystemNode V U → Option V) : ℕ → V → Option V
  | 0, v => some v
  | k + 1, v => (stepV succ k v).bind (fun y ↦ succ (.inl y))

private def chainV {V U : Type*} (succ : SystemNode V U → Option V) : ℕ → V → List V
  | 0, v => [v]
  | k + 1, v => match succ (.inl v) with
    | none => [v]
    | some v' => v :: chainV succ k v'

private lemma stepV_add {V U : Type*} (succ : SystemNode V U → Option V) (a b : ℕ) (v : V) :
    stepV succ (a + b) v = (stepV succ a v).bind (fun y ↦ stepV succ b y) := by
  induction b with
  | zero => cases stepV succ a v <;> rfl
  | succ b ih => rw [← Nat.add_assoc, stepV, ih]; cases stepV succ a v <;> rfl

private lemma mem_chainV_iff {V U : Type*} (succ : SystemNode V U → Option V) (m : ℕ)
    (v x : V) : x ∈ chainV succ m v ↔ ∃ j ≤ m, stepV succ j v = some x := by
  induction m generalizing v with
  | zero =>
    simp only [chainV, List.mem_singleton, Nat.le_zero, exists_eq_left, stepV, Option.some.injEq]
    exact eq_comm
  | succ m ih =>
    dsimp only [chainV]
    cases hsv : succ (.inl v) with
    | none =>
      simp only [List.mem_singleton]; refine ⟨by rintro rfl; exact ⟨0, Nat.zero_le _, rfl⟩, ?_⟩
      rintro ⟨j, _, hj⟩
      cases j with
      | zero => exact (Option.some.inj hj).symm
      | succ j' =>
        have h1 := stepV_add succ 1 j' v
        have hs1 : stepV succ 1 v = none := by simp [stepV, hsv]
        rw [Nat.add_comm 1 j', hs1] at h1; rw [h1] at hj; cases hj
    | some v' =>
      rw [List.mem_cons, ih v']; constructor
      · rintro (rfl | ⟨j, hj_le, hj⟩)
        · exact ⟨0, Nat.zero_le _, rfl⟩
        · have h1 := stepV_add succ 1 j v
          have hs1 : stepV succ 1 v = some v' := by simp [stepV, hsv]
          simp only [hs1, Option.bind_some, Nat.add_comm 1 j] at h1
          exact ⟨j + 1, Nat.succ_le_succ hj_le, h1.trans hj⟩
      · rintro ⟨j, hj_le, hj⟩
        cases j with
        | zero => exact .inl (Option.some.inj hj).symm
        | succ j' =>
          have h1 := stepV_add succ 1 j' v
          have hs1 : stepV succ 1 v = some v' := by simp [stepV, hsv]
          simp only [hs1, Option.bind_some, Nat.add_comm 1 j'] at h1
          exact .inr ⟨j', Nat.le_of_succ_le_succ hj_le, h1.symm.trans hj⟩

private lemma isDisjointCoverable_of_inj_adj {V U P : Type*}
    (sys : StructuredSystem V U P) {Z : Finset V} {ψ : V → V ⊕ U}
    (hψ_inj : Function.Injective ψ)
    (hZ_adj : ∀ i ∈ Z, sys.systemDigraph.Adj (ψ i) (.inl i))
    (hZ_closed : ∀ i ∈ Z, ∀ j : V, ψ i = .inl j → j ∈ Z) :
    sys.IsDisjointCoverable Z := by
  classical
  let succ (w : SystemNode V U) : Option V :=
    if h : ∃ i ∈ Z, ψ i = w then some h.choose else none
  have hsucc_some {w : SystemNode V U} {i : V} (hi : succ w = some i) :
      i ∈ Z ∧ ψ i = w := by
    dsimp only [succ] at hi; split_ifs at hi with h; exact (Option.some.inj hi) ▸ h.choose_spec
  have hsucc_eq {w : SystemNode V U} {i : V} (hiZ : i ∈ Z) (hψi : ψ i = w) :
      succ w = some i := by
    have hex : ∃ j ∈ Z, ψ j = w := ⟨i, hiZ, hψi⟩
    have heq : succ w = some hex.choose := by dsimp only [succ]; split_ifs; rfl
    rw [heq, hψ_inj (hex.choose_spec.2.trans hψi.symm)]
  have hstep_mem : ∀ {k : ℕ} {v x : V}, v ∈ Z → stepV succ k v = some x → x ∈ Z := by
    intro k; induction k with
    | zero => intro v x hv hx; exact (Option.some.inj hx) ▸ hv
    | succ k _ =>
      intro v x _ hx; simp only [stepV, Option.bind_eq_some_iff] at hx
      obtain ⟨_, _, hy⟩ := hx; exact (hsucc_some hy).1
  have hstep_inj : ∀ {k₁ k₂ : ℕ} {u₁ u₂ : U} {v₁ v₂ x : V},
      succ (.inr u₁) = some v₁ → succ (.inr u₂) = some v₂ →
      stepV succ k₁ v₁ = some x → stepV succ k₂ v₂ = some x → u₁ = u₂ ∧ v₁ = v₂ ∧ k₁ = k₂ := by
    intro k₁; induction k₁ with
    | zero =>
      intro k₂ u₁ u₂ v₁ v₂ x hs₁ hs₂ hk₁ hk₂; obtain rfl : v₁ = x := Option.some.inj hk₁
      cases k₂ with
      | zero =>
        obtain rfl : v₂ = v₁ := Option.some.inj hk₂
        exact ⟨Sum.inr.inj ((hsucc_some hs₁).2.symm.trans (hsucc_some hs₂).2), rfl, rfl⟩
      | succ k₂' =>
        simp only [stepV, Option.bind_eq_some_iff] at hk₂; obtain ⟨y, _, hy⟩ := hk₂
        cases (hsucc_some hs₁).2.symm.trans (hsucc_some hy).2
    | succ k₁' ih =>
      intro k₂ u₁ u₂ v₁ v₂ x hs₁ hs₂ hk₁ hk₂
      simp only [stepV, Option.bind_eq_some_iff] at hk₁; obtain ⟨y₁, hy₁, hsy₁⟩ := hk₁
      cases k₂ with
      | zero =>
        obtain rfl : v₂ = x := Option.some.inj hk₂
        cases (hsucc_some hsy₁).2.symm.trans (hsucc_some hs₂).2
      | succ k₂' =>
        simp only [stepV, Option.bind_eq_some_iff] at hk₂; obtain ⟨y₂, hy₂, hsy₂⟩ := hk₂
        have hy_eq : y₁ = y₂ := Sum.inl.inj ((hsucc_some hsy₁).2.symm.trans (hsucc_some hsy₂).2)
        obtain ⟨rfl, rfl, rfl⟩ := ih hs₁ hs₂ hy₁ (hy_eq ▸ hy₂); exact ⟨rfl, rfl, rfl⟩
  have hchain_nodup_from : ∀ (m k₀ : ℕ) {u : U} {v₀ v : V},
      succ (.inr u) = some v₀ → stepV succ k₀ v₀ = some v → (chainV succ m v).Nodup := by
    intro m; induction m with
    | zero => intro _ _ _ _ _ _; exact List.nodup_singleton _
    | succ m ih =>
      intro k₀ u v₀ v hsu hk₀; dsimp only [chainV]
      cases hsv : succ (.inl v) with
      | none => exact List.nodup_singleton v
      | some v' =>
        have hk₁ : stepV succ (k₀ + 1) v₀ = some v' := by simp [stepV, hk₀, hsv]
        rw [List.nodup_cons]; refine ⟨fun hv_mem ↦ ?_, ih (k₀ + 1) hsu hk₁⟩
        obtain ⟨j, _, hj⟩ := (mem_chainV_iff succ m v' v).mp hv_mem
        have hloop : stepV succ ((k₀ + 1) + j) v₀ = some v := by
          rw [stepV_add, hk₁, Option.bind_some]; exact hj
        have := (hstep_inj hsu hsu hk₀ hloop).2.2; omega
  have hchain_chain : ∀ (n : ℕ) (v : V), v ∈ Z →
      ((chainV succ n v).map (Sum.inl : V → SystemNode V U)).IsChain sys.systemDigraph.Adj := by
    intro n; induction n with
    | zero => intro v _; exact List.isChain_singleton (Sum.inl v : SystemNode V U)
    | succ n ih =>
      intro v _; dsimp only [chainV]
      cases hsv : succ (.inl v) with
      | none => exact List.isChain_singleton (Sum.inl v : SystemNode V U)
      | some v' =>
        have h' := hsucc_some hsv
        have hadj : sys.systemDigraph.Adj (.inl v) (.inl v') := by
          rw [← h'.2]; exact hZ_adj v' h'.1
        cases hmap : (chainV succ n v').map (Sum.inl : V → SystemNode V U) with
        | nil =>
          exfalso
          have hne : chainV succ n v' ≠ [] := by cases n <;> simp [chainV]; split <;> simp
          exact hne (List.map_eq_nil_iff.mp hmap)
        | cons w ws =>
          have hhead : w = .inl v' := by
            have h0 : ((chainV succ n v').map (Sum.inl : V → SystemNode V U)).head? = some w := by
              rw [hmap]; rfl
            cases n with
            | zero => simp [chainV] at h0; exact h0.symm
            | succ n' =>
              dsimp only [chainV] at h0
              cases hsn : succ (.inl v') <;> simp [hsn] at h0 <;> exact h0.symm
          subst hhead; rw [List.map_cons, hmap, List.isChain_cons_cons]
          refine ⟨hadj, ?_⟩; rw [← hmap]; exact ih v' h'.1
  have hchain_end_none {u : U} {v₀ y : V} (hsu : succ (.inr u) = some v₀)
      (hy : stepV succ Z.card v₀ = some y) : succ (.inl y) = none := by
    by_contra hne; obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp hne
    have hstep_all : ∀ k : Fin (Z.card + 2), ∃ x ∈ Z, stepV succ k.1 v₀ = some x := by
      intro k; by_cases hjc : k.1 ≤ Z.card
      · have hj_is : (stepV succ k.1 v₀).isSome := by
          have h1 := stepV_add succ k.1 (Z.card - k.1) v₀
          rw [Nat.add_sub_of_le hjc, hy] at h1
          cases hsa : stepV succ k.1 v₀ <;> simp [hsa] at h1 ⊢
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hj_is
        exact ⟨x, hstep_mem (hsucc_some hsu).1 hx, hx⟩
      · have hj_eq : k.1 = Z.card + 1 := by have := k.isLt; omega
        rw [hj_eq]; exact ⟨z, (hsucc_some hz).1, by simp [stepV, hy, hz]⟩
    choose f hfZ hfstep using hstep_all
    let fZ : Fin (Z.card + 2) → Z := fun k ↦ ⟨f k, hfZ k⟩
    have hcard := Fintype.card_le_of_injective fZ fun k₁ k₂ heq ↦ by
      have hfeq : f k₁ = f k₂ := congrArg Subtype.val heq
      exact Fin.ext (hstep_inj hsu hsu (hfstep k₁) (hfeq ▸ hfstep k₂)).2.2
    simp at hcard
  let U₀ : List U :=
    (Z.toList.filterMap fun i ↦ match ψ i with | .inr u => some u | .inl _ => none).dedup
  have hU₀_mem (u : U) : u ∈ U₀ ↔ ∃ i ∈ Z, ψ i = .inr u := by
    simp only [U₀, List.mem_dedup, List.mem_filterMap, Finset.mem_toList]; constructor
    · rintro ⟨i, hi, hmatch⟩
      cases hψi : ψ i <;> rw [hψi] at hmatch <;> cases hmatch; exact ⟨i, hi, hψi⟩
    · rintro ⟨i, hi, hψi⟩; exact ⟨i, hi, by simp [hψi]⟩
  let mkStem (u : U) : List (SystemNode V U) :=
    match succ (.inr u) with
    | none => []
    | some v₀ => .inr u :: (chainV succ Z.card v₀).map .inl
  let stems : List (List (SystemNode V U)) := U₀.map mkStem
  let Z_stem : Finset V :=
    Z.filter fun x ↦ ∃ u v₀, succ (.inr u) = some v₀ ∧ x ∈ chainV succ Z.card v₀
  have hZ_stem_next {y x : V} (hy : y ∈ Z_stem) (hyx : succ (.inl y) = some x) : x ∈ Z_stem := by
    obtain ⟨_, u, v₀, hsu, hy_mem⟩ := Finset.mem_filter.mp hy
    obtain ⟨k, _, hky⟩ := (mem_chainV_iff succ Z.card v₀ y).mp hy_mem
    have hk_lt : k < Z.card := by
      by_contra hge; have hkeq : k = Z.card := by omega
      subst hkeq; rw [hchain_end_none hsu hky] at hyx; cases hyx
    exact Finset.mem_filter.mpr ⟨(hsucc_some hyx).1, u, v₀, hsu,
      (mem_chainV_iff succ Z.card v₀ x).mpr ⟨k + 1, hk_lt, by simp [stepV, hky, hyx]⟩⟩
  let Z_cyc : Finset V := Z \ Z_stem
  have hZ_cyc_pred (x : Z_cyc) : ∃ y : Z_cyc, ψ x.1 = .inl y.1 := by
    have hxZ : x.1 ∈ Z := (Finset.mem_sdiff.mp x.2).1
    have hxNS : x.1 ∉ Z_stem := (Finset.mem_sdiff.mp x.2).2
    cases hψx : ψ x.1 with
    | inr u =>
      exact (hxNS (Finset.mem_filter.mpr ⟨hxZ, u, x.1, hsucc_eq hxZ hψx,
        (mem_chainV_iff succ Z.card x.1 x.1).mpr ⟨0, Nat.zero_le _, rfl⟩⟩)).elim
    | inl y =>
      exact ⟨⟨y, Finset.mem_sdiff.mpr ⟨hZ_closed x.1 hxZ y hψx,
        fun hyS ↦ hxNS (hZ_stem_next hyS (hsucc_eq hxZ hψx))⟩⟩, rfl⟩
  let pred (x : Z_cyc) : Z_cyc := (hZ_cyc_pred x).choose
  have hpred_eq (x : Z_cyc) : ψ x.1 = .inl (pred x).1 := (hZ_cyc_pred x).choose_spec
  let ePred : Equiv.Perm Z_cyc := Equiv.ofBijective pred
    ((Fintype.bijective_iff_injective_and_card pred).mpr
      ⟨fun a b hab ↦ Subtype.ext (hψ_inj (by rw [hpred_eq a, hpred_eq b, hab])), rfl⟩)
  let τ : Equiv.Perm Z_cyc := ePred.symm
  let D_cyc : Digraph Z_cyc := ⟨fun a b ↦ sys.systemDigraph.Adj (.inl a.1) (.inl b.1)⟩
  have hτ_one : D_cyc.IsOneFactor τ := fun a ↦ by
    have hpa : pred (τ a) = a := ePred.apply_symm_apply a
    have hψτ : ψ (τ a).1 = .inl a.1 := by rw [hpred_eq, hpa]
    change sys.systemDigraph.Adj (.inl a.1) (.inl (τ a).1)
    rw [← hψτ]; exact hZ_adj (τ a).1 (Finset.mem_sdiff.mp (τ a).2).1
  obtain ⟨Cs, _, hCs_cyc, hCs_disj, hCs_cov, _⟩ := hτ_one.exists_cycle_decomposition
  let cycles : List (List (SystemNode V U)) := Cs.map (fun Q ↦ Q.map (fun a ↦ .inl a.1))
  refine ⟨⟨stems, cycles⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro S hS; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hS
    obtain ⟨i, hiZ, hψi⟩ := (hU₀_mem u).mp hu; have hsu : succ (.inr u) = some i := hsucc_eq hiZ hψi
    have hmk : mkStem u = .inr u :: (chainV succ Z.card i).map .inl := by simp [mkStem, hsu]
    rw [hmk]
    have hch : ((.inr u :: (chainV succ Z.card i).map .inl) : List (SystemNode V U)).IsChain
        sys.systemDigraph.Adj := by
      have hhead : ((chainV succ Z.card i).map (Sum.inl : V → SystemNode V U)).head? =
          some (.inl i) := by
        cases Z.card with
        | zero => simp [chainV]
        | succ _ => dsimp only [chainV]; cases succ (.inl i) <;> simp
      cases hmap : (chainV succ Z.card i).map (Sum.inl : V → SystemNode V U) with
      | nil => simp [hmap] at hhead
      | cons w ws =>
        have hw : w = .inl i := by simpa [hmap] using hhead
        subst hw; rw [List.isChain_cons_cons]
        refine ⟨by rw [← hψi]; exact hZ_adj i hiZ, ?_⟩; rw [← hmap]; exact hchain_chain Z.card i hiZ
    have hlast : ∃ v : V,
        ((Sum.inr u :: (chainV succ Z.card i).map Sum.inl) : List (SystemNode V U)).getLast? =
          some (.inl v) := by
      have hne : (chainV succ Z.card i).map (Sum.inl : V → SystemNode V U) ≠ [] :=
        mt List.map_eq_nil_iff.mp (by cases Z.card <;> simp [chainV]; split <;> simp)
      obtain ⟨v, _, hveq⟩ := List.mem_map.mp (List.getLast_mem hne)
      exact ⟨v, by
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), List.getLast_cons hne, ← hveq]⟩
    exact ⟨⟨List.cons_ne_nil _ _,
      List.nodup_cons.mpr ⟨by simp, (hchain_nodup_from Z.card 0 hsu rfl).map Sum.inl_injective⟩,
      hch⟩, ⟨u, rfl⟩, hlast⟩
  · intro Q hQ; obtain ⟨Q₀, hQ₀, rfl⟩ := List.mem_map.mp hQ; have hcyc := hCs_cyc Q₀ hQ₀
    have hinj : Function.Injective (fun a : Z_cyc ↦ (Sum.inl a.1 : SystemNode V U)) :=
      fun _ _ h ↦ Subtype.ext (Sum.inl.inj h)
    refine ⟨mt List.map_eq_nil_iff.mp hcyc.ne_nil, hcyc.nodup.map hinj, ?_, ?_⟩
    · rw [List.isChain_map]; exact hcyc.isChain.imp fun _ _ hab ↦ hab
    · rw [List.getLast_map, List.head_map]; exact hcyc.adj_getLast_head
  · change (stems ++ cycles).Pairwise List.Disjoint; rw [List.pairwise_append]; refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      refine (List.nodup_dedup _).imp_of_mem fun {u₁ u₂} hu₁ hu₂ hne w hw₁ hw₂ ↦ ?_
      obtain ⟨i₁, hi₁Z, hψ₁⟩ := (hU₀_mem u₁).mp hu₁; obtain ⟨i₂, hi₂Z, hψ₂⟩ := (hU₀_mem u₂).mp hu₂
      have hs₁ := hsucc_eq hi₁Z hψ₁; have hs₂ := hsucc_eq hi₂Z hψ₂
      simp only [mkStem, hs₁, hs₂] at hw₁ hw₂
      rcases List.mem_cons.mp hw₁ with rfl | hw₁'
      · rcases List.mem_cons.mp hw₂ with hEq | hw₂'
        · exact hne (Sum.inr.inj hEq)
        · obtain ⟨_, _, hcontra⟩ := List.mem_map.mp hw₂'; cases hcontra
      · obtain ⟨x, hx₁, rfl⟩ := List.mem_map.mp hw₁'
        rcases List.mem_cons.mp hw₂ with hcontra | hw₂'
        · cases hcontra
        · obtain ⟨y, hy₂, heq⟩ := List.mem_map.mp hw₂'
          have hyx : y = x := Sum.inl.inj heq; subst hyx
          obtain ⟨_, _, hk₁⟩ := (mem_chainV_iff succ Z.card i₁ y).mp hx₁
          obtain ⟨_, _, hk₂⟩ := (mem_chainV_iff succ Z.card i₂ y).mp hy₂
          exact hne (hstep_inj hs₁ hs₂ hk₁ hk₂).1
    · rw [List.pairwise_map]
      refine hCs_disj.imp fun {Q₁ Q₂} hQ w hw₁ hw₂ ↦ ?_
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hw₁; obtain ⟨b, hb, heq⟩ := List.mem_map.mp hw₂
      exact hQ ha (Subtype.ext (Sum.inl.inj heq).symm ▸ hb)
    · intro S hS Q hQ w hwS hwQ; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hS
      obtain ⟨i, hiZ, hψi⟩ := (hU₀_mem u).mp hu; have hsu := hsucc_eq hiZ hψi
      simp only [mkStem, hsu] at hwS
      obtain ⟨Q₀, _, rfl⟩ := List.mem_map.mp hQ; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hwQ
      rcases List.mem_cons.mp hwS with hcontra | hwS'
      · cases hcontra
      · obtain ⟨x, hx, heq⟩ := List.mem_map.mp hwS'
        exact (Finset.mem_sdiff.mp a.2).2
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp a.2).1, u, i, hsu, Sum.inl.inj heq ▸ hx⟩)
  · intro v hvZ; by_cases hvS : v ∈ Z_stem
    · obtain ⟨_, u, v₀, hsu, hv_ch⟩ := Finset.mem_filter.mp hvS; have hm := hsucc_some hsu
      refine ⟨mkStem u, List.mem_append_left _
        (List.mem_map.mpr ⟨u, (hU₀_mem u).mpr ⟨v₀, hm.1, hm.2⟩, rfl⟩), ?_⟩
      simp only [mkStem, hsu, List.mem_cons, List.mem_map]; exact .inr ⟨v, hv_ch, rfl⟩
    · obtain ⟨Q₀, hQ₀, hvQ₀⟩ := hCs_cov ⟨v, Finset.mem_sdiff.mpr ⟨hvZ, hvS⟩⟩
      exact ⟨Q₀.map (fun a ↦ .inl a.1),
        List.mem_append_right _ (List.mem_map.mpr ⟨Q₀, hQ₀, rfl⟩), List.mem_map.mpr ⟨_, hvQ₀, rfl⟩⟩

/-- Every admissible numerical realization `(A, B)` of `sys` has controllability rank at most
`sys.maxDisjointCoverSize` (unconditionally, without input-accessibility). -/
theorem StructuredSystem.controllabilityRank_le_maxDisjointCoverSize
    {V U P : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    {sys : StructuredSystem V U P} {A : Matrix V V ℝ} {B : Matrix V U ℝ}
    (hAB : sys.IsRealization A B) :
    Matrix.controllabilityRank A B ≤ sys.maxDisjointCoverSize := by
  classical
  let n : ℕ := Fintype.card V; let m : ℕ := Fintype.card U
  let eV : V ≃ Fin n := Fintype.equivFin V; let eU : U ≃ Fin m := Fintype.equivFin U
  let A' : Matrix (Fin n) (Fin n) ℝ := A.submatrix eV.symm eV.symm
  let B' : Matrix (Fin n) (Fin m) ℝ := B.submatrix eV.symm eU.symm
  have hpow_sub (k : ℕ) : A' ^ k = (A ^ k).submatrix eV.symm eV.symm := by
    induction k with
    | zero => ext i j; simp [Matrix.one_apply, eV.symm.apply_eq_iff_eq]
    | succ k ih =>
      rw [pow_succ, ih]; ext i j; simp only [Matrix.submatrix_apply, Matrix.mul_apply, A']
      exact Equiv.sum_comp eV.symm (fun x ↦ (A ^ k) (eV.symm i) x * A x (eV.symm j))
  have hrank_eq : Matrix.controllabilityRank A B = Matrix.observabilityRank A'ᵀ B'ᵀ := by
    rw [Matrix.controllabilityRank_eq_rank, Matrix.observabilityRank_eq_rank,
      ← Matrix.transpose_controllabilityMatrix, Matrix.rank_transpose]
    let eC : Fin (Fintype.card (Fin n)) × Fin m ≃ Fin (Fintype.card V) × U :=
      Equiv.prodCongr (finCongr (by simp [n])) eU.symm
    have hcm : Matrix.controllabilityMatrix A' B' =
        (Matrix.controllabilityMatrix A B).submatrix eV.symm eC := by
      ext i q; simp only [Matrix.controllabilityMatrix_apply, Matrix.submatrix_apply, hpow_sub,
        Matrix.mul_apply, B', eC]
      exact Equiv.sum_comp eV.symm (fun x ↦ (A ^ (q.1 : ℕ)) (eV.symm i) x * B x (eU.symm q.2))
    rw [hcm]; apply le_antisymm
    · have hback : Matrix.controllabilityMatrix A B =
          ((Matrix.controllabilityMatrix A B).submatrix eV.symm eC).submatrix eV eC.symm := by
        ext i q; simp
      conv_lhs => rw [hback]
      exact Matrix.rank_submatrix_le _ (⇑eV) (⇑eC.symm)
    · exact Matrix.rank_submatrix_le _ (⇑eV.symm) (⇑eC)
  let r : ℕ := Matrix.observabilityRank A'ᵀ B'ᵀ
  have hr_le : r ≤ n := by simpa [r] using Matrix.observabilityRank_le A'ᵀ B'ᵀ
  let e : Fin (n - r) ⊕ Fin r ≃ Fin n := Matrix.kalmanBlockEquiv hr_le
  obtain ⟨P_k, M₁, M₂, M₃, G₁, hPdet, hM, hG⟩ :=
    Matrix.exists_kalman_observable_decomposition A'ᵀ B'ᵀ
  obtain ⟨f₁, hf₁_inj, hf₁_nz⟩ := exists_det_submatrix_coeff_zero_ne_zero M₃ᵀ G₁ᵀ
    (isControllable_sub_of_kalman A' B' P_k M₁ M₂ M₃ G₁ hPdet hM hG)
  let A₁₁ : Matrix (Fin r) (Fin r) ℝ := M₃ᵀ; let A₁₂ : Matrix (Fin r) (Fin (n - r)) ℝ := M₂ᵀ
  let A₂₂ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ := M₁ᵀ; let B₁ : Matrix (Fin r) (Fin m) ℝ := G₁ᵀ
  let g₂ : ℝ[X] := A₂₂.charpoly
  have hg₂_ex : ∃ k : ℕ, g₂.coeff k ≠ 0 := ⟨n - r, by
    have hnd : g₂.natDegree = n - r := by simp [g₂]
    rw [← hnd, A₂₂.charpoly_monic.coeff_natDegree]; exact one_ne_zero⟩
  let k₀ : ℕ := Nat.find hg₂_ex
  have hk₀_le : k₀ ≤ n - r := Nat.find_min' hg₂_ex (by
    have hnd : g₂.natDegree = n - r := by simp [g₂]
    rw [← hnd, A₂₂.charpoly_monic.coeff_natDegree]; exact one_ne_zero)
  let g₁ : ℝ[X] :=
    ((Matrix.fromCols A₁₁.charmatrix (-(B₁.map Polynomial.C))).submatrix id f₁).det
  have hprod_nz : (g₁ * g₂).coeff k₀ ≠ 0 := by
    rw [Polynomial.coeff_mul, Finset.sum_eq_single (0, k₀)]
    · exact mul_ne_zero hf₁_nz (Nat.find_spec hg₂_ex)
    · rintro ⟨a, b⟩ hab hne; rw [Finset.mem_antidiagonal] at hab
      by_cases ha : a = 0
      · subst ha; exfalso; apply hne; ext <;> [rfl; omega]
      · have hb0 : g₂.coeff b = 0 := by by_contra h; exact Nat.find_min hg₂_ex (by omega) h
        rw [hb0, mul_zero]
    · intro hmem; exact (hmem (Finset.mem_antidiagonal.mpr (zero_add k₀))).elim
  let Q : Matrix (Fin n) (Fin n) ℝ := (P_k⁻¹)ᵀ; let Qinv : Matrix (Fin n) (Fin n) ℝ := P_kᵀ
  have hQQinv : Q * Qinv = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv P_k hPdet, Matrix.transpose_one]
  let e' : Fin r ⊕ Fin (n - r) ≃ Fin n := (Equiv.sumComm (Fin r) (Fin (n - r))).trans e
  have hQAQ : (Q * A' * Qinv).submatrix e' e' = Matrix.fromBlocks A₁₁ A₁₂ 0 A₂₂ := by
    have hT : Q * A' * Qinv = (P_k * A'ᵀ * P_k⁻¹)ᵀ := by
      simp [Q, Qinv, Matrix.transpose_mul, Matrix.mul_assoc]
    change (P_k * A'ᵀ * P_k⁻¹).submatrix e e = Matrix.fromBlocks M₁ M₂ 0 M₃ at hM
    ext (i | i) (j | j)
    · simpa only [Matrix.submatrix_apply, hT, Matrix.transpose_apply, e', Equiv.trans_apply,
        Equiv.sumComm_apply, Sum.swap_inl, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₁,
        A₁₁] using congrFun (congrFun hM (.inr j)) (.inr i)
    · simpa only [Matrix.submatrix_apply, hT, Matrix.transpose_apply, e', Equiv.trans_apply,
        Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr, Matrix.fromBlocks_apply₁₂, A₁₂] using
        congrFun (congrFun hM (.inl j)) (.inr i)
    · simpa only [Matrix.submatrix_apply, hT, Matrix.transpose_apply, e', Equiv.trans_apply,
        Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply] using congrFun (congrFun hM (.inr j)) (.inl i)
    · simpa only [Matrix.submatrix_apply, hT, Matrix.transpose_apply, e', Equiv.trans_apply,
        Equiv.sumComm_apply, Sum.swap_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂,
        A₂₂] using congrFun (congrFun hM (.inl j)) (.inl i)
  have hQB : (Q * B').submatrix e' id = Matrix.fromRows B₁ 0 := by
    have hT : Q * B' = (B'ᵀ * P_k⁻¹)ᵀ := by simp [Q, Matrix.transpose_mul]
    change (B'ᵀ * P_k⁻¹).submatrix id e = Matrix.fromCols 0 G₁ at hG
    ext (i | i) s
    · simpa only [Matrix.submatrix_apply, hT, Matrix.transpose_apply, id_eq, e', Equiv.trans_apply,
        Equiv.sumComm_apply, Sum.swap_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl,
        B₁] using congrFun (congrFun hG s) (.inr i)
    · simpa only [Matrix.submatrix_apply, hT, Matrix.transpose_apply, id_eq, e', Equiv.trans_apply,
        Equiv.sumComm_apply, Sum.swap_inr, Matrix.fromCols_apply_inl, Matrix.fromRows_apply_inr,
        Matrix.zero_apply] using congrFun (congrFun hG s) (.inl i)
  let colSel : Fin r ⊕ Fin (n - r) → Fin n ⊕ Fin m := fun q ↦ match q with
    | .inl j => match f₁ j with | .inl k => .inl (e' (.inl k)) | .inr s => .inr s
    | .inr j => .inl (e' (.inr j))
  let H : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ := Matrix.fromBlocks Qinv 0 0 1
  let T : Matrix (Fin n) (Fin n ⊕ Fin m) ℝ[X] :=
    (Q.map Polynomial.C) * Matrix.fromCols A'.charmatrix (-(B'.map Polynomial.C)) *
      (H.map Polynomial.C)
  have hT_eq : T = Matrix.fromCols (Matrix.charmatrix (Q * A' * Qinv))
      (-((Q * B').map Polynomial.C)) := by
    have hHmap : H.map Polynomial.C =
        Matrix.fromBlocks (Qinv.map Polynomial.C) 0 0 (1 : Matrix (Fin m) (Fin m) ℝ[X]) := by
      refine Matrix.ext fun a b ↦ ?_
      rcases a with i | i <;> rcases b with j | j <;> simp [H, Matrix.one_apply]
    dsimp only [T]; rw [hHmap]; exact fromCols_charmatrix_mul_fromBlocks_eq Q Qinv A' B' hQQinv
  let N : Matrix (Fin r ⊕ Fin (n - r)) (Fin r ⊕ Fin (n - r)) ℝ[X] := T.submatrix e' colSel
  have hN_blocks : N = Matrix.fromBlocks
      ((Matrix.fromCols A₁₁.charmatrix (-(B₁.map Polynomial.C))).submatrix id f₁)
      N.toBlocks₁₂ 0 A₂₂.charmatrix := by
    refine Matrix.ext fun a b ↦ ?_
    rcases a with i | i <;> rcases b with j | j
    · simp only [N, hT_eq, Matrix.submatrix_apply, colSel, Matrix.fromBlocks_apply₁₁]
      cases hfj : f₁ j with
      | inl k =>
        have hQa : (Q * A' * Qinv) (e' (.inl i)) (e' (.inl k)) = A₁₁ i k := by
          simpa using congrFun (congrFun hQAQ (.inl i)) (.inl k)
        have he_inj : (e' (.inl i) = e' (.inl k)) ↔ (i = k) := by
          rw [e'.apply_eq_iff_eq]; simp
        by_cases hik : i = k
        · subst hik; simp [hQa]
        · simp [hQa, he_inj, hik]
      | inr s =>
        have hQbs : (Q * B') (e' (.inl i)) s = B₁ i s := by
          simpa using congrFun (congrFun hQB (.inl i)) s
        simp only [Matrix.fromCols_apply_inr, id_eq, Matrix.neg_apply, Matrix.map_apply, hQbs]
    · rfl
    · simp only [N, hT_eq, Matrix.submatrix_apply, colSel, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply]
      cases hfj : f₁ j with
      | inl k =>
        have hQa : (Q * A' * Qinv) (e' (.inr i)) (e' (.inl k)) = 0 := by
          simpa using congrFun (congrFun hQAQ (.inr i)) (.inl k)
        have hne : e' (.inr i) ≠ e' (.inl k) := fun heq ↦ by cases e'.injective heq
        simp [hQa, hne]
      | inr s =>
        have hQbs : (Q * B') (e' (.inr i)) s = 0 := by
          simpa using congrFun (congrFun hQB (.inr i)) s
        simp only [Matrix.fromCols_apply_inr, Matrix.neg_apply, Matrix.map_apply, hQbs, map_zero,
          neg_zero]
    · simp only [N, hT_eq, Matrix.submatrix_apply, colSel, Matrix.fromBlocks_apply₂₂]
      have hQa : (Q * A' * Qinv) (e' (.inr i)) (e' (.inr j)) = A₂₂ i j := by
        simpa using congrFun (congrFun hQAQ (.inr i)) (.inr j)
      have he_inj : (e' (.inr i) = e' (.inr j)) ↔ (i = j) := by
        rw [e'.apply_eq_iff_eq]; simp
      by_cases hij : i = j
      · subst hij; simp [hQa]
      · simp [hQa, he_inj, hij]
  let e_all : V ≃ Fin r ⊕ Fin (n - r) := eV.trans e'.symm
  let N_V : Matrix V V ℝ[X] := N.submatrix e_all e_all
  have hNV_nz : N_V.det.coeff k₀ ≠ 0 := by
    rw [Matrix.det_submatrix_equiv_self e_all N, hN_blocks, Matrix.det_fromBlocks_zero₂₁]
    exact hprod_nz
  let P_V : Matrix V (V ⊕ U) ℝ[X] := Matrix.fromCols A.charmatrix (-(B.map Polynomial.C))
  let L_V : Matrix V V ℝ := Q.submatrix eV eV
  let R_V : Matrix (V ⊕ U) V ℝ := H.submatrix (Equiv.sumCongr eV eU) (fun v ↦ colSel (e_all v))
  have hNV_prod : N_V = (L_V.map Polynomial.C) * P_V * (R_V.map Polynomial.C) := by
    refine Matrix.ext fun v₁ v₂ ↦ ?_
    have hev₁ : e' (e_all v₁) = eV v₁ := e'.apply_symm_apply (eV v₁)
    simp only [N_V, N, T, Matrix.submatrix_apply, hev₁, Matrix.mul_apply, Matrix.map_apply]
    have hP (w : V) (z : V ⊕ U) : P_V w z =
        (Matrix.fromCols A'.charmatrix (-(B'.map Polynomial.C)))
          (eV w) (Equiv.sumCongr eV eU z) := by
      cases z with
      | inl w' =>
        by_cases hww' : w = w'
        · subst hww'; simp [P_V, A']
        · have hew : eV w ≠ eV w' := fun h ↦ hww' (eV.injective h)
          simp [P_V, A', hww', hew]
      | inr s => simp [P_V, B']
    rw [← Equiv.sum_comp (Equiv.sumCongr eV eU)]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← Equiv.sum_comp eV]; simp [L_V, R_V, hP]
  have hPR_nz : (P_V * (R_V.map Polynomial.C)).det.coeff k₀ ≠ 0 := by
    have hLdet : (L_V.map Polynomial.C).det = Polynomial.C L_V.det :=
      (RingHom.map_det Polynomial.C L_V).symm
    rw [hNV_prod, Matrix.mul_assoc, Matrix.det_mul, hLdet, Polynomial.coeff_C_mul] at hNV_nz
    exact right_ne_zero_of_mul hNV_nz
  obtain ⟨g, hg_inj, hg_nz⟩ := exists_injective_col_det_coeff_ne_zero P_V R_V k₀ hPR_nz
  obtain ⟨Z, ψ, hψ_inj, hZ_card, hZ_adj, hZ_closed⟩ :=
    exists_finset_inj_adj_of_det_coeff_ne_zero sys hAB hg_inj hg_nz
  have hr_le_Z : Matrix.controllabilityRank A B ≤ Z.card := by
    have hr_eq : Matrix.controllabilityRank A B = r := hrank_eq
    omega
  exact hr_le_Z.trans (sys.card_le_maxDisjointCoverSize
    (isDisjointCoverable_of_inj_adj sys hψ_inj hZ_adj hZ_closed))

/-- The generic controllability dimension `sys.genericControllabilityDim` of any structured linear
system is at most `sys.maxDisjointCoverSize` (unconditionally, without input-accessibility). -/
theorem StructuredSystem.genericControllabilityDim_le_maxDisjointCoverSize
    {V U P : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    (sys : StructuredSystem V U P) :
    sys.genericControllabilityDim ≤ sys.maxDisjointCoverSize := by
  obtain ⟨A, B, hAB, hr⟩ := sys.exists_realization_controllabilityRank_eq
  exact hr ▸ sys.controllabilityRank_le_maxDisjointCoverSize hAB

end UpperBound

end Papers.arxiv_2504_17417
