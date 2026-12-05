module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Jon Ryu, Samuel Zhou, Gregory W.
   Wornell, "Revisiting Orbital Minimization Method for Neural Operator Decomposition",
   arXiv:2510.21952 (v1), https://arxiv.org/abs/2510.21952. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21952.Defs
public import Papers.arxiv_2510_21952.OperatorOMM
public import TauCeti.LinearAlgebra.LinearPMap.Shift
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Shift
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
public import PaperLib.Analysis.Spectral.CompactInverse

/-!
# Unbounded Inverse-Operator Trick and Shifted-Resolvent Spectral Correspondence

This module formalizes the inverse-operator and shifted-inverse tricks of Section 3.2.2 (and
footnote 3) for genuinely unbounded positive self-adjoint operators `L : H →ₗ.[ℝ] H` on real
Hilbert spaces:

1. Unbounded inverse-operator spectral correspondence (`invPMap_eigenvector_and_gap`): for a
   self-adjoint `L : H →ₗ.[ℝ] H` with `(0 : ℝ) ∈ L.resolventSet` and bottom-`k` eigenvectors
   `φ i ∈ L.domain` with eigenvalues `0 < lam i < Λ` below the spectral threshold `Λ` on
   `(span φ)ᗮ ∩ L.domain`, the bounded inverse `T := -L.resolvent 0 : H →L[ℝ] H` is self-adjoint,
   positive semidefinite, and has top-`k` eigenvalues `(lam i)⁻¹ > Λ⁻¹`.
2. Equivalence and optimality for `opOmmInvPMapObj` (`opOmmInvPMapObj_eq_opOmmOneObj_resolvent`,
   `opOmmInvPMapObj_eq_opOmmObj_one_resolvent`, `opOmmInvPMapObj_spectralGap_ge_and_eq`).
3. Shifted-inverse extension `(L + ε I)⁻¹` (`neg_mem_resolventSet_of_isSelfAdjoint_isNonnegative`,
   `isSelfAdjoint_subScalar_real`, `shifted_invPMap_eigenvector_and_gap`,
   `opOmmInvPMapObj_shifted_spectralGap_ge_and_eq`) for nonnegative self-adjoint `L : H →ₗ.[ℝ] H`
   (covering spectra whose infimum is `0`), with zero extra boundedness or resolvent hypotheses.
4. Infinite-dimensional unbounded-operator witnesses on `ℓ²(ℕ, ℝ)`
   (`exists_infDim_unbounded_inv_witness` via `LinearPMap.harmonicMulOp`, and
   `exists_infDim_unbounded_shifted_inv_witness` via `harmonicMulOp.subScalar 1` where
   `0 ∉ L₀.resolventSet` and `L₀.domain ≠ ⊤`).

All declarations live in `namespace Papers.«arxiv-2510.21952»` under standard Lean axioms.

## Source correspondence

Formalizes Section 3.2.2 ("Unbounded-Spectrum Case") and footnote 3 of
`neurips_2025.tex` (`arXiv:2510.21952v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_21952

open Finset InnerProductSpace
open scoped InnerProductSpace

/-! ### 1. Unbounded Inverse-Operator Spectral Correspondence (`0 ∈ L.resolventSet`) -/

section UnboundedInverseOperator

private lemma sub_fourier_mem_orthogonal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {k : ℕ} {φ : Fin k → H} (hφ : Orthonormal ℝ φ) (x : H) :
    x - ∑ i : Fin k, ⟪φ i, x⟫_ℝ • φ i ∈ (Submodule.span ℝ (Set.range φ))ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro v hv
  induction hv using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i, rfl⟩ := hu
    simp [inner_sub_right, inner_sum, inner_smul_right, orthonormal_iff_ite.mp hφ i]
  | zero => simp
  | add _ _ _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul _ _ _ hx => rw [inner_smul_left, hx, mul_zero]

private lemma resolvent_zero_neg_mem_domain {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (L : H →ₗ.[ℝ] H) (h0 : (0 : ℝ) ∈ L.resolventSet) (x : H) :
    (-L.resolvent 0) x ∈ L.domain := by
  simpa only [_root_.neg_apply] using L.domain.neg_mem (L.resolvent_mem_domain h0 x)

private lemma apply_resolvent_zero_neg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (L : H →ₗ.[ℝ] H) (h0 : (0 : ℝ) ∈ L.resolventSet) (x : H) :
    L ⟨(-L.resolvent 0) x, resolvent_zero_neg_mem_domain L h0 x⟩ = x := by
  have hsub :
      (⟨(-L.resolvent 0) x, resolvent_zero_neg_mem_domain L h0 x⟩ : L.domain) =
        -⟨L.resolvent 0 x, L.resolvent_mem_domain h0 x⟩ := rfl
  rw [hsub, LinearPMap.map_neg, L.apply_resolvent h0 x, zero_smul, zero_sub, neg_neg]

private lemma resolvent_zero_neg_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (L : H →ₗ.[ℝ] H) (h0 : (0 : ℝ) ∈ L.resolventSet) (x : L.domain) :
    (-L.resolvent 0) (L x) = (x : H) := by
  have hres := L.resolvent_smul_sub_apply h0 x
  rw [zero_smul, zero_sub, ContinuousLinearMap.map_neg] at hres
  simpa only [_root_.neg_apply] using hres

private lemma inner_nonneg_of_spectral_gap {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {k : ℕ} (L : H →ₗ.[ℝ] H)
    (hL_sa : IsSelfAdjoint L) (φ : Fin k → H) (hφ : Orthonormal ℝ φ)
    (hφ_dom : ∀ i, φ i ∈ L.domain) (lam : Fin k → ℝ) (hlam_pos : ∀ i, 0 ≤ lam i)
    (hlam_eig : ∀ i, L ⟨φ i, hφ_dom i⟩ = lam i • φ i) (Λ : ℝ) (hΛ_nonneg : 0 ≤ Λ)
    (h_orth_ge : ∀ y : L.domain, (y : H) ∈ (Submodule.span ℝ (Set.range φ))ᗮ →
      Λ * ‖(y : H)‖ ^ 2 ≤ ⟪(y : H), L y⟫_ℝ)
    (u : L.domain) :
    0 ≤ ⟪(u : H), L u⟫_ℝ := by
  let V := Submodule.span ℝ (Set.range φ)
  have hu_par_dom : (∑ i : Fin k, ⟪φ i, (u : H)⟫_ℝ • φ i) ∈ L.domain :=
    L.domain.sum_mem fun i _ ↦ L.domain.smul_mem _ (hφ_dom i)
  let u_par : L.domain := ⟨∑ i : Fin k, ⟪φ i, (u : H)⟫_ℝ • φ i, hu_par_dom⟩
  let u_perp : L.domain := u - u_par
  have hu_eq : u = u_par + u_perp := by simp [u_perp]
  have hLu_par : L u_par = ∑ i : Fin k, (lam i * ⟪φ i, (u : H)⟫_ℝ) • φ i := by
    have hsum_dom : u_par = ∑ i : Fin k, ⟪φ i, (u : H)⟫_ℝ • (⟨φ i, hφ_dom i⟩ : L.domain) := by
      ext; simp [u_par]
    change L.toFun u_par = _
    rw [hsum_dom, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
    change ⟪φ i, (u : H)⟫_ℝ • L ⟨φ i, hφ_dom i⟩ = _
    rw [hlam_eig i, smul_smul, mul_comm]
  have hLu_par_mem : L u_par ∈ V := hLu_par ▸
    Submodule.sum_mem V fun i _ ↦ Submodule.smul_mem V _ (Submodule.subset_span ⟨i, rfl⟩)
  have hu_perp_mem : (u_perp : H) ∈ Vᗮ := by
    simpa [u_perp, u_par] using sub_fourier_mem_orthogonal hφ (u : H)
  have h_orth1 : ⟪(u_perp : H), L u_par⟫_ℝ = 0 :=
    Submodule.inner_left_of_mem_orthogonal hLu_par_mem hu_perp_mem
  have hL_symm : ∀ a b : L.domain, ⟪L a, (b : H)⟫_ℝ = ⟪(a : H), L b⟫_ℝ :=
    hL_sa.isFormalAdjoint
  have h_orth2 : ⟪(u_par : H), L u_perp⟫_ℝ = 0 := by
    rw [← hL_symm u_par u_perp, real_inner_comm]
    exact h_orth1
  have hL_split : ⟪(u : H), L u⟫_ℝ = ⟪(u_par : H), L u_par⟫_ℝ + ⟪(u_perp : H), L u_perp⟫_ℝ := by
    conv_lhs => rw [hu_eq, LinearPMap.map_add]
    change ⟪(u_par : H) + (u_perp : H), L u_par + L u_perp⟫_ℝ = _
    rw [inner_add_left, inner_add_right, inner_add_right, h_orth1, h_orth2]
    ring
  have h_par_val : ⟪(u_par : H), L u_par⟫_ℝ = ∑ i : Fin k, lam i * ⟪φ i, (u : H)⟫_ℝ ^ 2 := by
    change ⟪∑ i : Fin k, ⟪φ i, (u : H)⟫_ℝ • φ i, L u_par⟫_ℝ = _
    rw [hLu_par, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, starRingEnd_apply, star_trivial, inner_sum]
    simp [inner_smul_right, orthonormal_iff_ite.mp hφ i, sq, mul_left_comm]
  have h_par_nonneg : 0 ≤ ⟪(u_par : H), L u_par⟫_ℝ :=
    h_par_val ▸ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam_pos i) (sq_nonneg _)
  have h_perp_nonneg : 0 ≤ ⟪(u_perp : H), L u_perp⟫_ℝ :=
    le_trans (mul_nonneg hΛ_nonneg (sq_nonneg _)) (h_orth_ge u_perp hu_perp_mem)
  linarith

/-- Spectral correspondence for an (in general unbounded) self-adjoint operator
`L : H →ₗ.[ℝ] H` with `(0 : ℝ) ∈ L.resolventSet`: if `φ i ∈ L.domain` are orthonormal
eigenvectors with `0 < lam i < Λ` and `Λ * ‖y‖ ^ 2 ≤ ⟪y, L y⟫_ℝ` on `(span φ)ᗮ ∩ L.domain`, then
the bounded inverse `T := -L.resolvent 0 : H →L[ℝ] H` is self-adjoint, positive semidefinite, has
eigenvalues `(lam i)⁻¹ > Λ⁻¹ ≥ 0` on `φ i`, and satisfies `⟪y, T y⟫_ℝ ≤ Λ⁻¹ * ‖y‖ ^ 2` on
`(span φ)ᗮ`. -/
theorem invPMap_eigenvector_and_gap {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {k : ℕ}
    (L : H →ₗ.[ℝ] H) (hL_sa : IsSelfAdjoint L) (h0 : (0 : ℝ) ∈ L.resolventSet)
    (φ : Fin k → H) (hφ : Orthonormal ℝ φ) (hφ_dom : ∀ i, φ i ∈ L.domain)
    (lam : Fin k → ℝ) (hlam_pos : ∀ i, 0 < lam i)
    (hlam_eig : ∀ i, L ⟨φ i, hφ_dom i⟩ = lam i • φ i)
    (Λ : ℝ) (hΛ_pos : 0 < Λ) (hlam_lt : ∀ i, lam i < Λ)
    (h_orth_ge : ∀ y : L.domain, (y : H) ∈ (Submodule.span ℝ (Set.range φ))ᗮ →
      Λ * ‖(y : H)‖ ^ 2 ≤ ⟪(y : H), L y⟫_ℝ) :
    let T : H →L[ℝ] H := -L.resolvent 0
    IsSelfAdjoint T ∧
    (∀ x : H, 0 ≤ ⟪x, T x⟫_ℝ) ∧
    (∀ i : Fin k, T (φ i) = (lam i)⁻¹ • φ i) ∧
    0 ≤ Λ⁻¹ ∧
    (∀ i : Fin k, Λ⁻¹ < (lam i)⁻¹) ∧
    (∀ y ∈ (Submodule.span ℝ (Set.range φ))ᗮ, ⟪y, T y⟫_ℝ ≤ Λ⁻¹ * ‖y‖ ^ 2) := by
  intro T
  have hT_sa : IsSelfAdjoint T := (hL_sa.isSelfAdjoint_resolvent h0 (by simp)).neg
  have hT_pos : ∀ x : H, 0 ≤ ⟪x, T x⟫_ℝ := fun x ↦ by
    let y : L.domain := ⟨T x, resolvent_zero_neg_mem_domain L h0 x⟩
    have hLy : L y = x := apply_resolvent_zero_neg L h0 x
    have hpos_y : 0 ≤ ⟪(y : H), L y⟫_ℝ :=
      inner_nonneg_of_spectral_gap L hL_sa φ hφ hφ_dom lam (fun i ↦ (hlam_pos i).le)
        hlam_eig Λ hΛ_pos.le h_orth_ge y
    have heq : ⟪x, T x⟫_ℝ = ⟪(y : H), L y⟫_ℝ := by
      rw [hLy, real_inner_comm]
    exact heq ▸ hpos_y
  have heig_T : ∀ i : Fin k, T (φ i) = (lam i)⁻¹ • φ i := fun i ↦ by
    have hres := L.resolvent_apply_of_apply_eq_smul h0 ⟨φ i, hφ_dom i⟩ (hlam_eig i)
    rw [zero_sub, inv_neg, neg_smul] at hres
    change -(L.resolvent 0 (φ i)) = (lam i)⁻¹ • φ i
    rw [hres, neg_neg]
  have h_orth_le : ∀ y ∈ (Submodule.span ℝ (Set.range φ))ᗮ,
      ⟪y, T y⟫_ℝ ≤ Λ⁻¹ * ‖y‖ ^ 2 := fun y hy ↦ by
    let z : L.domain := ⟨T y, resolvent_zero_neg_mem_domain L h0 y⟩
    have hz_orth : (z : H) ∈ (Submodule.span ℝ (Set.range φ))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro v hv
      induction hv using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨i, rfl⟩ := hu
        have hsym : ⟪φ i, (z : H)⟫_ℝ = ⟪T (φ i), y⟫_ℝ := by
          change ⟪φ i, T y⟫_ℝ = ⟪T (φ i), y⟫_ℝ
          exact (hT_sa.isSymmetric (φ i) y).symm
        rw [hsym, heig_T i, inner_smul_left, starRingEnd_apply, star_trivial,
          Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self i)) hy,
          mul_zero]
      | zero => simp
      | add _ _ _ _ hx hy' => rw [inner_add_left, hx, hy', add_zero]
      | smul _ _ _ hx => rw [inner_smul_left, hx, mul_zero]
    have h_low : Λ * ‖T y‖ ^ 2 ≤ ⟪T y, y⟫_ℝ := by
      have hLzy := apply_resolvent_zero_neg L h0 y
      have hge := h_orth_ge z hz_orth
      change Λ * ‖T y‖ ^ 2 ≤ ⟪T y, L ⟨T y, resolvent_zero_neg_mem_domain L h0 y⟩⟫_ℝ at hge
      rwa [hLzy] at hge
    have hexp : 0 ≤ ‖y‖ ^ 2 - 2 * Λ * ⟪y, T y⟫_ℝ + Λ ^ 2 * ‖T y‖ ^ 2 := by
      have h0 : 0 ≤ ‖y - Λ • T y‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hΛ_pos.le,
        mul_pow] at h0
      linarith
    have h_quad : Λ ^ 2 * ‖T y‖ ^ 2 ≤ Λ * ⟪y, T y⟫_ℝ := by
      have h1 : Λ * (Λ * ‖T y‖ ^ 2) ≤ Λ * ⟪T y, y⟫_ℝ :=
        mul_le_mul_of_nonneg_left h_low hΛ_pos.le
      rw [real_inner_comm] at h1
      linarith
    rw [← mul_le_mul_iff_right₀ hΛ_pos]
    calc
      Λ * ⟪y, T y⟫_ℝ ≤ ‖y‖ ^ 2 := by linarith
      _ = Λ * (Λ⁻¹ * ‖y‖ ^ 2) := by rw [← mul_assoc, mul_inv_cancel₀ hΛ_pos.ne', one_mul]
  exact ⟨hT_sa, hT_pos, heig_T, inv_nonneg.mpr hΛ_pos.le,
    fun i ↦ inv_strictAnti₀ (hlam_pos i) (hlam_lt i), h_orth_le⟩

/-- Rewrites the unbounded inverse-operator OMM-1 objective `opOmmInvPMapObj L g` in terms of
`T := -L.resolvent 0` applied to `f i = L (g i)`. -/
theorem opOmmInvPMapObj_eq_opOmmOneObj_resolvent {H κ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Fintype κ] (L : H →ₗ.[ℝ] H) (h0 : (0 : ℝ) ∈ L.resolventSet)
    (g : κ → L.domain) :
    opOmmInvPMapObj L g =
      opOmmOneObj ((-L.resolvent 0 : H →L[ℝ] H) : H →ₗ[ℝ] H) (fun i ↦ L (g i)) := by
  rw [opOmmInvPMapObj_def, opOmmOneObj_def]
  have hcomp :
      ((((-L.resolvent 0 : H →L[ℝ] H) : H →ₗ[ℝ] H) ∘ fun i ↦ L (g i))) =
        fun i ↦ (g i : H) := by
    funext i
    exact resolvent_zero_neg_apply L h0 (g i)
  rw [hcomp]

/-- Rewrites `opOmmInvPMapObj L g` as `opOmmObj (-L.resolvent 0) 1 (fun i ↦ L (g i))`. -/
theorem opOmmInvPMapObj_eq_opOmmObj_one_resolvent {H κ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Fintype κ] [DecidableEq κ] (L : H →ₗ.[ℝ] H)
    (h0 : (0 : ℝ) ∈ L.resolventSet) (g : κ → L.domain) :
    opOmmInvPMapObj L g =
      opOmmObj ((-L.resolvent 0 : H →L[ℝ] H) : H →ₗ[ℝ] H) 1 (fun i ↦ L (g i)) := by
  rw [opOmmInvPMapObj_eq_opOmmOneObj_resolvent L h0 g, opOmmObj_one]

/-- Optimality and minimizer characterization for the unbounded inverse-operator OMM-1 objective
`opOmmInvPMapObj L g`: global minimum `-(∑ i, (lam i)⁻¹)`, attained iff
`∑ i, rankOne ℝ (L (g i)) (L (g i)) = ∑ i, rankOne ℝ (φ i) (φ i)`, and achieved at
`g i = ⟨(lam i)⁻¹ • φ i, L.domain.smul_mem _ (hφ_dom i)⟩`. -/
theorem opOmmInvPMapObj_spectralGap_ge_and_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {k : ℕ}
    (L : H →ₗ.[ℝ] H) (hL_sa : IsSelfAdjoint L) (h0 : (0 : ℝ) ∈ L.resolventSet)
    (φ : Fin k → H) (hφ : Orthonormal ℝ φ) (hφ_dom : ∀ i, φ i ∈ L.domain)
    (lam : Fin k → ℝ) (hlam_pos : ∀ i, 0 < lam i)
    (hlam_eig : ∀ i, L ⟨φ i, hφ_dom i⟩ = lam i • φ i)
    (Λ : ℝ) (hΛ_pos : 0 < Λ) (hlam_lt : ∀ i, lam i < Λ)
    (h_orth_ge : ∀ y : L.domain, (y : H) ∈ (Submodule.span ℝ (Set.range φ))ᗮ →
      Λ * ‖(y : H)‖ ^ 2 ≤ ⟪(y : H), L y⟫_ℝ) :
    (∀ g : Fin k → L.domain, -(∑ i : Fin k, (lam i)⁻¹) ≤ opOmmInvPMapObj L g) ∧
    (∀ g : Fin k → L.domain,
      opOmmInvPMapObj L g = -(∑ i : Fin k, (lam i)⁻¹) ↔
        ∑ i : Fin k, InnerProductSpace.rankOne ℝ (L (g i)) (L (g i)) =
          ∑ i : Fin k, InnerProductSpace.rankOne ℝ (φ i) (φ i)) ∧
    opOmmInvPMapObj L (fun i ↦ ⟨(lam i)⁻¹ • φ i, L.domain.smul_mem _ (hφ_dom i)⟩) =
      -(∑ i : Fin k, (lam i)⁻¹) := by
  let T : H →L[ℝ] H := -L.resolvent 0
  obtain ⟨hT_sa, hT_pos, heig_T, hΛ_inv_nonneg, hgap_inv, h_orth_le⟩ :=
    invPMap_eigenvector_and_gap L hL_sa h0 φ hφ hφ_dom lam hlam_pos hlam_eig Λ hΛ_pos hlam_lt
      h_orth_ge
  refine ⟨fun g ↦ ?_, fun g ↦ ?_, ?_⟩
  · rw [opOmmInvPMapObj_eq_opOmmObj_one_resolvent L h0 g]
    exact opOmmObj_spectralGap_ge T hT_sa hT_pos φ hφ (fun i ↦ (lam i)⁻¹) heig_T Λ⁻¹
      hΛ_inv_nonneg hgap_inv h_orth_le le_rfl _
  · rw [opOmmInvPMapObj_eq_opOmmObj_one_resolvent L h0 g]
    exact opOmmObj_spectralGap_eq_iff T hT_sa hT_pos φ hφ (fun i ↦ (lam i)⁻¹) heig_T Λ⁻¹
      hΛ_inv_nonneg hgap_inv h_orth_le le_rfl _
  · rw [opOmmInvPMapObj_eq_opOmmObj_one_resolvent L h0]
    have hL_eval :
        (fun i : Fin k ↦ L ⟨(lam i)⁻¹ • φ i, L.domain.smul_mem _ (hφ_dom i)⟩) = φ := by
      funext i
      have hsmul : (⟨(lam i)⁻¹ • φ i, L.domain.smul_mem (lam i)⁻¹ (hφ_dom i)⟩ : L.domain) =
          (lam i)⁻¹ • (⟨φ i, hφ_dom i⟩ : L.domain) := rfl
      rw [hsmul, LinearPMap.map_smul, hlam_eig i, smul_smul, inv_mul_cancel₀ (hlam_pos i).ne',
        one_smul]
    rw [hL_eval]
    exact opOmmObj_spectralGap_apply_eigenbasis (T : H →ₗ[ℝ] H) φ hφ (fun i ↦ (lam i)⁻¹) heig_T
      le_rfl

end UnboundedInverseOperator

/-! ### 2. Shifted Unbounded Inverse-Operator Trick `(L + ε I)⁻¹` -/

section ShiftedUnboundedInverse

/-- For any self-adjoint nonnegative unbounded operator `L : H →ₗ.[ℝ] H` and every `ε > 0`,
`-ε` lies in `L.resolventSet`. -/
theorem neg_mem_resolventSet_of_isSelfAdjoint_isNonnegative {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (L : H →ₗ.[ℝ] H) (hL_sa : IsSelfAdjoint L)
    (hL_nn : L.IsNonnegative) {ε : ℝ} (hε : 0 < ε) :
    (-ε : ℝ) ∈ L.resolventSet := by
  refine hL_sa.mem_resolventSet_of_norm_le hε fun x ↦ ?_
  have hnn : 0 ≤ ⟪(x : H), L x⟫_ℝ := hL_nn.inner_nonneg_real x
  have hinner : ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), -((-ε) • (x : H) - L x)⟫_ℝ := by
    have heq : ⟪(x : H), -((-ε) • (x : H) - L x)⟫_ℝ = ⟪(x : H), L x⟫_ℝ + ε * ‖(x : H)‖ ^ 2 := by
      rw [neg_sub, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    linarith
  by_cases hx : ‖(x : H)‖ = 0
  · simp [hx]
  · have hx_pos : 0 < ‖(x : H)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
    have hcs : ⟪(x : H), -((-ε) • (x : H) - L x)⟫_ℝ ≤ ‖(x : H)‖ * ‖(-ε) • (x : H) - L x‖ := by
      simpa only [norm_neg] using real_inner_le_norm (x : H) (-((-ε) • (x : H) - L x))
    have hmul : ε * ‖(x : H)‖ * ‖(x : H)‖ ≤ ‖(-ε) • (x : H) - L x‖ * ‖(x : H)‖ := by
      have hsq : ε * ‖(x : H)‖ ^ 2 = ε * ‖(x : H)‖ * ‖(x : H)‖ := by ring
      linarith
    exact (mul_le_mul_iff_left₀ hx_pos).mp hmul

/-- Shifting a real self-adjoint unbounded operator `L : H →ₗ.[ℝ] H` by any real scalar `ω : ℝ`
preserves self-adjointness. -/
theorem isSelfAdjoint_subScalar_real {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (L : H →ₗ.[ℝ] H) (hL_sa : IsSelfAdjoint L)
    (ω : ℝ) :
    IsSelfAdjoint (L.subScalar ω) := by
  let Lω := L.subScalar ω
  have hdom : Lω.domain = L.domain := LinearPMap.subScalar_domain L ω
  have hsym : Lω.IsFormalAdjoint Lω := fun x y ↦ by
    let x' : L.domain := ⟨(x : H), hdom ▸ x.2⟩
    let y' : L.domain := ⟨(y : H), hdom ▸ y.2⟩
    have hx : Lω x = L x' - ω • (x : H) := LinearPMap.subScalar_apply L ω x
    have hy : Lω y = L y' - ω • (y : H) := LinearPMap.subScalar_apply L ω y
    rw [hx, hy, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial, hL_sa.isFormalAdjoint x' y']
  refine le_antisymm ?_ (hsym.le_adjoint (hdom ▸ hL_sa.dense_domain))
  change Lω.adjoint ≤ Lω
  refine LinearPMap.le_of_le_graph fun ⟨y₀, z₀⟩ hp ↦ ?_
  obtain ⟨⟨y, hy⟩, hy_eq, hz_eq⟩ := Lω.adjoint.mem_graph_iff.mp hp
  dsimp only at hy_eq hz_eq
  subst hy_eq
  subst hz_eq
  have hy_cont : Continuous (fun x : Lω.domain ↦ ⟪y, Lω x⟫_ℝ) :=
    (Lω.mem_adjoint_domain_iff y).mp hy
  let e : L.domain → Lω.domain := fun x ↦ ⟨(x : H), by rw [hdom]; exact x.2⟩
  have he_cont : Continuous e := continuous_subtype_val.subtype_mk _
  have hL_cont : Continuous (fun x : L.domain ↦ ⟪y, L x⟫_ℝ) := by
    have hcomp : Continuous (fun x : L.domain ↦ ⟪y, Lω (e x)⟫_ℝ) := hy_cont.comp he_cont
    have hsmul : Continuous (fun x : L.domain ↦ ω * ⟪y, (x : H)⟫_ℝ) :=
      continuous_const.mul ((innerSL ℝ y).continuous.comp continuous_subtype_val)
    have hadd : Continuous (fun x : L.domain ↦ ⟪y, Lω (e x)⟫_ℝ + ω * ⟪y, (x : H)⟫_ℝ) :=
      hcomp.add hsmul
    refine hadd.congr fun x ↦ ?_
    have he : Lω (e x) = L x - ω • (x : H) := LinearPMap.subScalar_apply L ω (e x)
    rw [he, inner_sub_right, inner_smul_right]
    ring
  have hy_Ladj : y ∈ L.adjoint.domain := (L.mem_adjoint_domain_iff y).mpr hL_cont
  have hy_L : y ∈ L.domain := by
    have hadj : L.adjoint = L := hL_sa
    rwa [hadj] at hy_Ladj
  have hy_dom : y ∈ Lω.domain := hdom ▸ hy_L
  have hadj_eq : Lω.adjoint ⟨y, hy⟩ = Lω ⟨y, hy_dom⟩ := by
    refine Lω.adjoint_apply_eq (hT := hdom ▸ hL_sa.dense_domain) ⟨y, hy⟩ fun x ↦ ?_
    have hx' : Lω x = L ⟨(x : H), hdom ▸ x.2⟩ - ω • (x : H) := LinearPMap.subScalar_apply L ω x
    have hy' : Lω ⟨y, hy_dom⟩ = L ⟨y, hy_L⟩ - ω • y :=
      LinearPMap.subScalar_apply L ω ⟨y, hy_dom⟩
    rw [hy', hx', inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial, hL_sa.isFormalAdjoint ⟨y, hy_L⟩ ⟨(x : H), hdom ▸ x.2⟩]
  exact Lω.mem_graph_iff.mpr ⟨⟨y, hy_dom⟩, rfl, hadj_eq.symm⟩

/-- Shifted inverse-operator spectral correspondence (`(L + ε I)⁻¹`, i.e.,
`-(L.subScalar (-ε)).resolvent 0 = -L.resolvent (-ε)`) for an unbounded nonnegative self-adjoint
operator `L : H →ₗ.[ℝ] H` with `0 ≤ lam i < Λ` and `ε > 0`. -/
theorem shifted_invPMap_eigenvector_and_gap {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {k : ℕ}
    (L : H →ₗ.[ℝ] H) (hL_sa : IsSelfAdjoint L) (hL_nn : L.IsNonnegative)
    (φ : Fin k → H) (hφ : Orthonormal ℝ φ) (hφ_dom : ∀ i, φ i ∈ L.domain)
    (lam : Fin k → ℝ) (hlam_nonneg : ∀ i, 0 ≤ lam i)
    (hlam_eig : ∀ i, L ⟨φ i, hφ_dom i⟩ = lam i • φ i)
    (Λ : ℝ) (hΛ_nonneg : 0 ≤ Λ) (hlam_lt : ∀ i, lam i < Λ)
    (h_orth_ge : ∀ y : L.domain, (y : H) ∈ (Submodule.span ℝ (Set.range φ))ᗮ →
      Λ * ‖(y : H)‖ ^ 2 ≤ ⟪(y : H), L y⟫_ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    let Lε := L.subScalar (-ε)
    let Rε : H →L[ℝ] H := -Lε.resolvent 0
    IsSelfAdjoint Lε ∧
    (0 : ℝ) ∈ Lε.resolventSet ∧
    IsSelfAdjoint Rε ∧
    (∀ x : H, 0 ≤ ⟪x, Rε x⟫_ℝ) ∧
    (∀ i : Fin k, Rε (φ i) = (lam i + ε)⁻¹ • φ i) ∧
    0 ≤ (Λ + ε)⁻¹ ∧
    (∀ i : Fin k, (Λ + ε)⁻¹ < (lam i + ε)⁻¹) ∧
    (∀ y ∈ (Submodule.span ℝ (Set.range φ))ᗮ, ⟪y, Rε y⟫_ℝ ≤ (Λ + ε)⁻¹ * ‖y‖ ^ 2) := by
  intro Lε Rε
  have hLε_sa : IsSelfAdjoint Lε := isSelfAdjoint_subScalar_real L hL_sa (-ε)
  have hneg : (-ε : ℝ) ∈ L.resolventSet :=
    neg_mem_resolventSet_of_isSelfAdjoint_isNonnegative L hL_sa hL_nn hε
  have h0_ε : (0 : ℝ) ∈ Lε.resolventSet :=
    TauCeti.LinearPMap.mem_resolventSet_subScalar_iff.mpr (by simpa using hneg)
  have hdom : Lε.domain = L.domain := LinearPMap.subScalar_domain L (-ε)
  have hφ_dom_ε : ∀ i, φ i ∈ Lε.domain := fun i ↦ hdom ▸ hφ_dom i
  have hlam_eig_ε : ∀ i, Lε ⟨φ i, hφ_dom_ε i⟩ = (lam i + ε) • φ i := fun i ↦ by
    rw [LinearPMap.subScalar_apply L (-ε), hlam_eig i, neg_smul, sub_neg_eq_add, add_smul]
  have h_orth_ge_ε : ∀ y : Lε.domain, (y : H) ∈ (Submodule.span ℝ (Set.range φ))ᗮ →
      (Λ + ε) * ‖(y : H)‖ ^ 2 ≤ ⟪(y : H), Lε y⟫_ℝ := fun y hy ↦ by
    let y' : L.domain := ⟨(y : H), hdom ▸ y.2⟩
    rw [LinearPMap.subScalar_apply L (-ε), neg_smul, sub_neg_eq_add, inner_add_right,
      inner_smul_right, real_inner_self_eq_norm_sq]
    linarith [h_orth_ge y' hy]
  obtain ⟨hR_sa, hR_pos, hR_eig, hΛ_inv, hgap_inv, hR_orth⟩ :=
    invPMap_eigenvector_and_gap Lε hLε_sa h0_ε φ hφ hφ_dom_ε
      (fun i ↦ lam i + ε) (fun i ↦ add_pos_of_nonneg_of_pos (hlam_nonneg i) hε) hlam_eig_ε
      (Λ + ε) (add_pos_of_nonneg_of_pos hΛ_nonneg hε) (fun i ↦ add_lt_add_left (hlam_lt i) ε)
      h_orth_ge_ε
  exact ⟨hLε_sa, h0_ε, hR_sa, hR_pos, hR_eig, hΛ_inv, hgap_inv, hR_orth⟩

/-- Optimality and minimizer characterization of `opOmmInvPMapObj (L.subScalar (-ε))`
(representing `(L + ε I)⁻¹`) when `L : H →ₗ.[ℝ] H` is an unbounded nonnegative self-adjoint
operator (`ε > 0`). -/
theorem opOmmInvPMapObj_shifted_spectralGap_ge_and_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {k : ℕ}
    (L : H →ₗ.[ℝ] H) (hL_sa : IsSelfAdjoint L) (hL_nn : L.IsNonnegative)
    (φ : Fin k → H) (hφ : Orthonormal ℝ φ) (hφ_dom : ∀ i, φ i ∈ L.domain)
    (lam : Fin k → ℝ) (hlam_nonneg : ∀ i, 0 ≤ lam i)
    (hlam_eig : ∀ i, L ⟨φ i, hφ_dom i⟩ = lam i • φ i)
    (Λ : ℝ) (hΛ_nonneg : 0 ≤ Λ) (hlam_lt : ∀ i, lam i < Λ)
    (h_orth_ge : ∀ y : L.domain, (y : H) ∈ (Submodule.span ℝ (Set.range φ))ᗮ →
      Λ * ‖(y : H)‖ ^ 2 ≤ ⟪(y : H), L y⟫_ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    let Lε := L.subScalar (-ε)
    (∀ g : Fin k → Lε.domain, -(∑ i : Fin k, (lam i + ε)⁻¹) ≤ opOmmInvPMapObj Lε g) ∧
    (∀ g : Fin k → Lε.domain,
      opOmmInvPMapObj Lε g = -(∑ i : Fin k, (lam i + ε)⁻¹) ↔
        ∑ i : Fin k, InnerProductSpace.rankOne ℝ (Lε (g i)) (Lε (g i)) =
          ∑ i : Fin k, InnerProductSpace.rankOne ℝ (φ i) (φ i)) ∧
    opOmmInvPMapObj Lε
        (fun i ↦ ⟨(lam i + ε)⁻¹ • φ i,
          (LinearPMap.subScalar_domain L (-ε)).symm ▸ L.domain.smul_mem _ (hφ_dom i)⟩) =
      -(∑ i : Fin k, (lam i + ε)⁻¹) := by
  intro Lε
  have hLε_sa : IsSelfAdjoint Lε := isSelfAdjoint_subScalar_real L hL_sa (-ε)
  have hneg : (-ε : ℝ) ∈ L.resolventSet :=
    neg_mem_resolventSet_of_isSelfAdjoint_isNonnegative L hL_sa hL_nn hε
  have h0_ε : (0 : ℝ) ∈ Lε.resolventSet :=
    TauCeti.LinearPMap.mem_resolventSet_subScalar_iff.mpr (by simpa using hneg)
  have hdom : Lε.domain = L.domain := LinearPMap.subScalar_domain L (-ε)
  have hφ_dom_ε : ∀ i, φ i ∈ Lε.domain := fun i ↦ hdom ▸ hφ_dom i
  have hlam_eig_ε : ∀ i, Lε ⟨φ i, hφ_dom_ε i⟩ = (lam i + ε) • φ i := fun i ↦ by
    rw [LinearPMap.subScalar_apply L (-ε), hlam_eig i, neg_smul, sub_neg_eq_add, add_smul]
  have h_orth_ge_ε : ∀ y : Lε.domain, (y : H) ∈ (Submodule.span ℝ (Set.range φ))ᗮ →
      (Λ + ε) * ‖(y : H)‖ ^ 2 ≤ ⟪(y : H), Lε y⟫_ℝ := fun y hy ↦ by
    let y' : L.domain := ⟨(y : H), hdom ▸ y.2⟩
    rw [LinearPMap.subScalar_apply L (-ε), neg_smul, sub_neg_eq_add, inner_add_right,
      inner_smul_right, real_inner_self_eq_norm_sq]
    linarith [h_orth_ge y' hy]
  simpa using opOmmInvPMapObj_spectralGap_ge_and_eq Lε hLε_sa h0_ε φ hφ hφ_dom_ε
    (fun i ↦ lam i + ε) (fun i ↦ add_pos_of_nonneg_of_pos (hlam_nonneg i) hε) hlam_eig_ε
    (Λ + ε) (add_pos_of_nonneg_of_pos hΛ_nonneg hε) (fun i ↦ add_lt_add_left (hlam_lt i) ε)
    h_orth_ge_ε

end ShiftedUnboundedInverse

/-! ### 3. Infinite-Dimensional Unbounded Non-Vacuity Witnesses on `ℓ²(ℕ, ℝ)` -/

section UnboundedWitnesses

private lemma lp_single_mem_harmonicMulOp_domain (n : ℕ) :
    lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ) ∈ LinearPMap.harmonicMulOp.domain := by
  rw [LinearPMap.harmonicMulOp_domain, LinearPMap.mem_harmonicMulDomain_iff]
  refine summable_of_ne_finset_zero (s := {n}) fun m hm ↦ ?_
  rw [lp.single_apply, Pi.single_eq_of_ne (Finset.mem_singleton.not.mp hm), mul_zero,
    zero_pow two_ne_zero]

private lemma harmonicMulOp_single_apply (n : ℕ) :
    LinearPMap.harmonicMulOp
        ⟨lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ), lp_single_mem_harmonicMulOp_domain n⟩ =
      ((n : ℝ) + 1) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ) := by
  ext m
  rw [LinearPMap.harmonicMulOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    lp.single_apply]
  by_cases h : m = n
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

private lemma harmonicMulOp_inner_lower_bound {k : ℕ} (y : LinearPMap.harmonicMulOp.domain)
    (hy : (y : lp (fun _ : ℕ ↦ ℝ) 2) ∈
      (Submodule.span ℝ (Set.range fun i : Fin k ↦
        lp.single (E := fun _ : ℕ ↦ ℝ) 2 (i : ℕ) (1 : ℝ)))ᗮ) :
    ((k : ℝ) + 1) * ‖(y : lp (fun _ : ℕ ↦ ℝ) 2)‖ ^ 2 ≤
      ⟪(y : lp (fun _ : ℕ ↦ ℝ) 2), LinearPMap.harmonicMulOp y⟫_ℝ := by
  let H := lp (fun _ : ℕ ↦ ℝ) 2
  have hzero : ∀ n : ℕ, n < k → (y : H) n = 0 := fun n hn ↦ by
    have hmem : lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ) ∈
        Submodule.span ℝ (Set.range fun i : Fin k ↦
          lp.single (E := fun _ : ℕ ↦ ℝ) 2 (i : ℕ) (1 : ℝ)) :=
      Submodule.subset_span ⟨⟨n, hn⟩, rfl⟩
    have horth := Submodule.inner_right_of_mem_orthogonal hmem hy
    simpa [lp.inner_single_left] using horth
  have hnorm_sum : HasSum (fun n : ℕ ↦ ‖(y : H) n‖ ^ 2) (‖(y : H)‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.hasSum_norm (p := 2) (by norm_num) (y : H)
  have hinner_sum :
      HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) * ‖(y : H) n‖ ^ 2)
        ⟪(y : H), (LinearPMap.harmonicMulOp y : H)⟫_ℝ := by
    have hterm (n : ℕ) :
        ⟪(y : H) n, (LinearPMap.harmonicMulOp y : H) n⟫_ℝ =
          ((n : ℝ) + 1) * ‖(y : H) n‖ ^ 2 := by
      rw [Real.inner_apply, LinearPMap.harmonicMulOp_apply, Real.norm_eq_abs, sq_abs]
      ring
    simpa only [hterm] using lp.hasSum_inner (𝕜 := ℝ) (y : H) (LinearPMap.harmonicMulOp y : H)
  have hmul_sum :
      HasSum (fun n : ℕ ↦ ((k : ℝ) + 1) * ‖(y : H) n‖ ^ 2)
        (((k : ℝ) + 1) * ‖(y : H)‖ ^ 2) :=
    hnorm_sum.mul_left ((k : ℝ) + 1)
  refine hasSum_le (fun n ↦ ?_) hmul_sum hinner_sum
  by_cases hn : n < k
  · simp [hzero n hn]
  · have hkn : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      have : k ≤ n := not_lt.mp hn
      exact_mod_cast Nat.succ_le_succ this
    exact mul_le_mul_of_nonneg_right hkn (sq_nonneg _)

/-- Non-vacuity witness on `ℓ²(ℕ, ℝ)` for `opOmmInvPMapObj_spectralGap_ge_and_eq` using the
genuinely unbounded self-adjoint operator `LinearPMap.harmonicMulOp` (`L.domain ≠ ⊤`, eigenvalues
`(n : ℝ) + 1 → ∞`). -/
theorem exists_infDim_unbounded_inv_witness (k : ℕ) :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
    ∃ (L : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ.[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (φ : Fin k → lp (fun _ : ℕ ↦ ℝ) 2) (lam : Fin k → ℝ) (Λ : ℝ),
      L.domain ≠ ⊤ ∧
      IsSelfAdjoint L ∧
      (0 : ℝ) ∈ L.resolventSet ∧
      Orthonormal ℝ φ ∧
      ∃ (hφ_dom : ∀ i : Fin k, φ i ∈ L.domain),
        (∀ i : Fin k, 0 < lam i) ∧
        (∀ i : Fin k, L ⟨φ i, hφ_dom i⟩ = lam i • φ i) ∧
        0 < Λ ∧
        (∀ i : Fin k, lam i < Λ) ∧
        (∀ y : L.domain, (y : lp (fun _ : ℕ ↦ ℝ) 2) ∈ (Submodule.span ℝ (Set.range φ))ᗮ →
          Λ * ‖(y : lp (fun _ : ℕ ↦ ℝ) 2)‖ ^ 2 ≤ ⟪(y : lp (fun _ : ℕ ↦ ℝ) 2), L y⟫_ℝ) ∧
        opOmmInvPMapObj L (fun i ↦ ⟨(lam i)⁻¹ • φ i, L.domain.smul_mem _ (hφ_dom i)⟩) =
          -(∑ i : Fin k, (lam i)⁻¹) := by
  let H := lp (fun _ : ℕ ↦ ℝ) 2
  let L : H →ₗ.[ℝ] H := LinearPMap.harmonicMulOp
  let φ : Fin k → H := fun i ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 (i : ℕ) (1 : ℝ)
  let lam : Fin k → ℝ := fun i ↦ (i : ℝ) + 1
  let Λ : ℝ := (k : ℝ) + 1
  have hφ : Orthonormal ℝ φ := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [lp.inner_single_left, lp.coeFn_single]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
      simp [hij, Pi.single_eq_of_ne hne]
  have hφ_dom : ∀ i : Fin k, φ i ∈ L.domain := fun i ↦ lp_single_mem_harmonicMulOp_domain (i : ℕ)
  have hlam_pos : ∀ i : Fin k, 0 < lam i := fun i ↦ by dsimp [lam]; positivity
  have hlam_eig : ∀ i : Fin k, L ⟨φ i, hφ_dom i⟩ = lam i • φ i := fun i ↦
    harmonicMulOp_single_apply (i : ℕ)
  have hΛ_pos : 0 < Λ := by dsimp [Λ]; positivity
  have hlam_lt : ∀ i : Fin k, lam i < Λ := fun i ↦ by
    dsimp [lam, Λ]
    exact_mod_cast Nat.succ_lt_succ i.isLt
  have h_orth_ge : ∀ y : L.domain, (y : H) ∈ (Submodule.span ℝ (Set.range φ))ᗮ →
      Λ * ‖(y : H)‖ ^ 2 ≤ ⟪(y : H), L y⟫_ℝ := fun y hy ↦
    harmonicMulOp_inner_lower_bound y hy
  have hL_sa : IsSelfAdjoint L := LinearPMap.isSelfAdjoint_harmonicMulOp
  have h0 : (0 : ℝ) ∈ L.resolventSet :=
    LinearPMap.hasCompactInverse_harmonicMulOp.zero_mem_resolventSet
  have hmin := (opOmmInvPMapObj_spectralGap_ge_and_eq L hL_sa h0 φ hφ hφ_dom lam hlam_pos
    hlam_eig Λ hΛ_pos hlam_lt h_orth_ge).2.2
  exact ⟨lp_nat_real_not_finiteDimensional, L, φ, lam, Λ, LinearPMap.harmonicMulOp_domain_ne_top,
    hL_sa, h0, hφ, hφ_dom, hlam_pos, hlam_eig, hΛ_pos, hlam_lt, h_orth_ge, hmin⟩

/-- Non-vacuity witness on `ℓ²(ℕ, ℝ)` for `opOmmInvPMapObj_shifted_spectralGap_ge_and_eq`
(footnote 3) using the unbounded nonnegative operator `L₀ := LinearPMap.harmonicMulOp.subScalar 1`
with eigenvalues `(n : ℝ) → ∞`: `L₀.domain ≠ ⊤`, `(0 : ℝ) ∉ L₀.resolventSet` (since `L₀ e₀ = 0`),
and for every `ε > 0`, `opOmmInvPMapObj (L₀.subScalar (-ε))` achieves its global minimum
`-(∑ i, ((i : ℝ) + ε)⁻¹)`. -/
theorem exists_infDim_unbounded_shifted_inv_witness (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
    ∃ (L₀ : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ.[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (φ : Fin k → lp (fun _ : ℕ ↦ ℝ) 2) (lam : Fin k → ℝ) (Λ : ℝ),
      L₀.domain ≠ ⊤ ∧
      (0 : ℝ) ∉ L₀.resolventSet ∧
      IsSelfAdjoint L₀ ∧
      L₀.IsNonnegative ∧
      Orthonormal ℝ φ ∧
      ∃ (hφ_dom : ∀ i : Fin k, φ i ∈ L₀.domain),
        (∀ i : Fin k, 0 ≤ lam i) ∧
        (∀ i : Fin k, L₀ ⟨φ i, hφ_dom i⟩ = lam i • φ i) ∧
        0 ≤ Λ ∧
        (∀ i : Fin k, lam i < Λ) ∧
        (∀ y : L₀.domain, (y : lp (fun _ : ℕ ↦ ℝ) 2) ∈ (Submodule.span ℝ (Set.range φ))ᗮ →
          Λ * ‖(y : lp (fun _ : ℕ ↦ ℝ) 2)‖ ^ 2 ≤ ⟪(y : lp (fun _ : ℕ ↦ ℝ) 2), L₀ y⟫_ℝ) ∧
        opOmmInvPMapObj (L₀.subScalar (-ε))
            (fun i ↦ ⟨(lam i + ε)⁻¹ • φ i,
              (LinearPMap.subScalar_domain L₀ (-ε)).symm ▸ L₀.domain.smul_mem _ (hφ_dom i)⟩) =
          -(∑ i : Fin k, (lam i + ε)⁻¹) := by
  let H := lp (fun _ : ℕ ↦ ℝ) 2
  let L₀ : H →ₗ.[ℝ] H := LinearPMap.harmonicMulOp.subScalar (1 : ℝ)
  let φ : Fin k → H := fun i ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 (i : ℕ) (1 : ℝ)
  let lam : Fin k → ℝ := fun i ↦ (i : ℝ)
  let Λ : ℝ := (k : ℝ)
  have hdom : L₀.domain = LinearPMap.harmonicMulOp.domain :=
    LinearPMap.subScalar_domain LinearPMap.harmonicMulOp 1
  have hdom_ne_top : L₀.domain ≠ ⊤ := hdom ▸ LinearPMap.harmonicMulOp_domain_ne_top
  have hL₀_sa : IsSelfAdjoint L₀ :=
    isSelfAdjoint_subScalar_real LinearPMap.harmonicMulOp LinearPMap.isSelfAdjoint_harmonicMulOp 1
  have he₀_dom : lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ) ∈ L₀.domain :=
    hdom ▸ lp_single_mem_harmonicMulOp_domain 0
  have he₀_eig : L₀ ⟨lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ), he₀_dom⟩ =
      (0 : ℝ) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ) := by
    rw [LinearPMap.subScalar_apply LinearPMap.harmonicMulOp 1, harmonicMulOp_single_apply 0]
    simp
  have h0_not_res : (0 : ℝ) ∉ L₀.resolventSet := fun h0 ↦ by
    have heq := L₀.eq_zero_of_apply_eq_smul h0 ⟨_, he₀_dom⟩ he₀_eig
    have h0' : lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ) = 0 := congrArg Subtype.val heq
    have h1 := congrArg (fun x : H ↦ x 0) h0'
    simp at h1
  have hL₀_nn : L₀.IsNonnegative := by
    rw [LinearPMap.isNonnegative_iff_real]
    intro x
    let x' : LinearPMap.harmonicMulOp.domain := ⟨(x : H), hdom ▸ x.2⟩
    rw [LinearPMap.subScalar_apply LinearPMap.harmonicMulOp 1, inner_sub_right, one_smul]
    have hnorm_sum : HasSum (fun n : ℕ ↦ ‖(x' : H) n‖ ^ 2) (‖(x' : H)‖ ^ 2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        lp.hasSum_norm (p := 2) (by norm_num) (x' : H)
    have hinner_sum :
        HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) * ‖(x' : H) n‖ ^ 2)
          ⟪(x' : H), (LinearPMap.harmonicMulOp x' : H)⟫_ℝ := by
      have hterm (n : ℕ) :
          ⟪(x' : H) n, (LinearPMap.harmonicMulOp x' : H) n⟫_ℝ =
            ((n : ℝ) + 1) * ‖(x' : H) n‖ ^ 2 := by
        rw [Real.inner_apply, LinearPMap.harmonicMulOp_apply, Real.norm_eq_abs, sq_abs]
        ring
      simpa only [hterm] using
        lp.hasSum_inner (𝕜 := ℝ) (x' : H) (LinearPMap.harmonicMulOp x' : H)
    have hle : ‖(x' : H)‖ ^ 2 ≤ ⟪(x' : H), (LinearPMap.harmonicMulOp x' : H)⟫_ℝ :=
      hasSum_le (fun n ↦ le_mul_of_one_le_left (sq_nonneg _)
        (by linarith [Nat.cast_nonneg (α := ℝ) n])) hnorm_sum hinner_sum
    have hself : ⟪(x : H), (x : H)⟫_ℝ = ‖(x' : H)‖ ^ 2 := real_inner_self_eq_norm_sq _
    linarith
  have hφ : Orthonormal ℝ φ := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [lp.inner_single_left, lp.coeFn_single]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
      simp [hij, Pi.single_eq_of_ne hne]
  have hφ_dom : ∀ i : Fin k, φ i ∈ L₀.domain := fun i ↦
    hdom ▸ lp_single_mem_harmonicMulOp_domain (i : ℕ)
  have hlam_nonneg : ∀ i : Fin k, 0 ≤ lam i := fun i ↦ Nat.cast_nonneg _
  have hlam_eig : ∀ i : Fin k, L₀ ⟨φ i, hφ_dom i⟩ = lam i • φ i := fun i ↦ by
    rw [LinearPMap.subScalar_apply LinearPMap.harmonicMulOp 1,
      harmonicMulOp_single_apply (i : ℕ), one_smul, add_smul, one_smul, add_sub_cancel_right]
  have hΛ_nonneg : 0 ≤ Λ := Nat.cast_nonneg _
  have hlam_lt : ∀ i : Fin k, lam i < Λ := fun i ↦ by
    dsimp [lam, Λ]
    exact_mod_cast i.isLt
  have h_orth_ge : ∀ y : L₀.domain, (y : H) ∈ (Submodule.span ℝ (Set.range φ))ᗮ →
      Λ * ‖(y : H)‖ ^ 2 ≤ ⟪(y : H), L₀ y⟫_ℝ := fun y hy ↦ by
    let y' : LinearPMap.harmonicMulOp.domain := ⟨(y : H), hdom ▸ y.2⟩
    have hge := harmonicMulOp_inner_lower_bound y' hy
    rw [LinearPMap.subScalar_apply LinearPMap.harmonicMulOp 1, inner_sub_right, one_smul,
      real_inner_self_eq_norm_sq]
    change ((k : ℝ)) * ‖(y' : H)‖ ^ 2 ≤ ⟪(y' : H), LinearPMap.harmonicMulOp y'⟫_ℝ - ‖(y' : H)‖ ^ 2
    linarith
  have hmin := (opOmmInvPMapObj_shifted_spectralGap_ge_and_eq L₀ hL₀_sa hL₀_nn φ hφ hφ_dom
    lam hlam_nonneg hlam_eig Λ hΛ_nonneg hlam_lt h_orth_ge hε).2.2
  exact ⟨lp_nat_real_not_finiteDimensional, L₀, φ, lam, Λ, hdom_ne_top, h0_not_res, hL₀_sa,
    hL₀_nn, hφ, hφ_dom, hlam_nonneg, hlam_eig, hΛ_nonneg, hlam_lt, h_orth_ge, hmin⟩

end UnboundedWitnesses

end Papers.arxiv_2510_21952
