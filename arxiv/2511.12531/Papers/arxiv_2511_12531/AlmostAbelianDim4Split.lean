module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vu A. Le, Hoa Q. Duong, Tuan A. Nguyen,
   "Complete and cocomplete Lie algebras with injective and projective properties",
   arXiv:2511.12531, https://arxiv.org/abs/2511.12531v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12531.AlmostAbelian
public import Papers.arxiv_2511_12531.AlmostAbelianClassification
public import Papers.arxiv_2511_12531.AlmostAbelianExamples

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.StdBasis

/-!
# Dimension-4 Split-Cubic and Complex Exhaustiveness (`arXiv:2511.12531`, Table 3)

This module proves the split-cubic normal-form exhaustiveness theorem over arbitrary fields
and deduces the classification of 4-dimensional complex cocomplete almost abelian Lie algebras
in Table 3 (`tab-aaCLA`) of `arXiv:2511.12531`:

* `exists_propSimilar_dim3_of_split_cubic`: every invertible `D : Module.End K (Fin 3 → K)` with
  split characteristic polynomial and no two eigenvalues summing to `0` is proportionally similar
  to `c41Op a b`, `c42Op a`, or `c44Op K` with the Table 3 parameter exclusions.
* `exists_propSimilar_dim3_complex`: every `D ∈ GL0 ℂ (Fin 3 → ℂ)` is proportionally similar to
  `c41Op a b`, `c42Op a`, or `c44Op ℂ`.
* `exists_lieEquiv_dim4_complex`: every 4-dimensional complex cocomplete almost abelian Lie algebra
  is isomorphic to `C41 a b`, `C42 a`, or `C44 ℂ`.

## Main declarations

* `Papers.arxiv_2511_12531.exists_propSimilar_dim3_of_split_cubic`,
  `Papers.arxiv_2511_12531.exists_propSimilar_dim3_complex`,
  `Papers.arxiv_2511_12531.exists_lieEquiv_dim4_complex`

## Source correspondence

* `ArXiv_Version.tex`: Table 3 (`tab-aaCLA`, lines 1096–1120).
-/

public section

namespace Papers.arxiv_2511_12531

open LieAlgebra Module

section Dim4SplitHelpers

private lemma propSimilar_of_basis3_eq {K : Type*} [Field K]
    {D D' : Module.End K (Fin 3 → K)} (α : Kˣ) (Φ : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K))
    (h : ∀ i : Fin 3, D (Φ (Pi.single i 1)) = Φ (α.1 • D' (Pi.single i 1))) :
    PropSimilar D D' := by
  rw [propSimilar_def]
  refine ⟨α, Φ, (Pi.basisFun K (Fin 3)).ext fun i ↦ ?_⟩
  rw [Pi.basisFun_apply]
  exact Φ.eq_symm_apply.mpr (h i).symm

private lemma forall_fin_three {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i, P i :=
  fun i ↦ match i with | 0 => h0 | 1 => h1 | 2 => h2

private lemma basis3_equivFun_symm_single {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : Module.Basis (Fin 3) K V) (i : Fin 3) :
    B.equivFun.symm (Pi.single i 1) = B i := by
  apply B.equivFun.injective
  rw [B.equivFun.apply_symm_apply]
  ext j
  simp [Module.Basis.equivFun_self, Pi.single_apply, eq_comm]

private lemma basis3_equivFun_symm_single_vec {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {v : Fin 3 → V} (hv : LinearIndependent K v)
    (hn : Fintype.card (Fin 3) = Module.finrank K V) (i : Fin 3) :
    (basisOfLinearIndependentOfCardEqFinrank hv hn).equivFun.symm (Pi.single i 1) = v i := by
  rw [basis3_equivFun_symm_single, coe_basisOfLinearIndependentOfCardEqFinrank]

private lemma ne_zero_of_eigenvalue_of_isUnit {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {D : Module.End K V} (hunit : IsUnit D)
    {μ : K} (hμ : D.HasEigenvalue μ) : μ ≠ 0 := by
  rintro rfl
  obtain ⟨v, hvmem, hv0⟩ := hμ.exists_hasEigenvector
  have hv : D v = 0 := by simpa using Module.End.mem_eigenspace_iff.mp hvmem
  have hker : v ∈ LinearMap.ker D := LinearMap.mem_ker.mpr hv
  rw [(LinearMap.isUnit_iff_ker_eq_bot D).mp hunit, Submodule.mem_bot] at hker
  exact hv0 hker

private lemma two_ne_zero_of_eigenvalue_sum_ne_zero {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {D : Module.End K V}
    (hsum : ∀ μ ν : K, D.HasEigenvalue μ → D.HasEigenvalue ν → μ + ν ≠ 0)
    {μ : K} (hμ : D.HasEigenvalue μ) : (2 : K) ≠ 0 := by
  intro h2
  apply hsum μ μ hμ hμ
  rw [← two_mul, h2, zero_mul]

end Dim4SplitHelpers

section Dim4SplitExhaustiveness

private lemma dim3_distinct_three {K : Type*} [Field K] {D : Module.End K (Fin 3 → K)}
    (hunit : IsUnit D) (hsum : ∀ μ ν : K, D.HasEigenvalue μ → D.HasEigenvalue ν → μ + ν ≠ 0)
    {μ₀ μ₁ μ₂ : K} (h0 : D.HasEigenvalue μ₀) (h1 : D.HasEigenvalue μ₁) (h2 : D.HasEigenvalue μ₂)
    (h01 : μ₀ ≠ μ₁) (h02 : μ₀ ≠ μ₂) (h12 : μ₁ ≠ μ₂) :
    ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ -1 ∧ b ≠ -1 ∧ a + b ≠ 0 ∧ PropSimilar D (c41Op a b) := by
  have hμ₀0 : μ₀ ≠ 0 := ne_zero_of_eigenvalue_of_isUnit hunit h0
  have hμ₁0 : μ₁ ≠ 0 := ne_zero_of_eigenvalue_of_isUnit hunit h1
  have hμ₂0 : μ₂ ≠ 0 := ne_zero_of_eigenvalue_of_isUnit hunit h2
  have hμ₀₁ : μ₀ + μ₁ ≠ 0 := hsum μ₀ μ₁ h0 h1
  have hμ₀₂ : μ₀ + μ₂ ≠ 0 := hsum μ₀ μ₂ h0 h2
  have hμ₁₂ : μ₁ + μ₂ ≠ 0 := hsum μ₁ μ₂ h1 h2
  obtain ⟨v₀, hv₀mem, hv₀0⟩ := h0.exists_hasEigenvector
  obtain ⟨v₁, hv₁mem, hv₁0⟩ := h1.exists_hasEigenvector
  obtain ⟨v₂, hv₂mem, hv₂0⟩ := h2.exists_hasEigenvector
  have hDv₀ : D v₀ = μ₀ • v₀ := Module.End.mem_eigenspace_iff.mp hv₀mem
  have hDv₁ : D v₁ = μ₁ • v₁ := Module.End.mem_eigenspace_iff.mp hv₁mem
  have hDv₂ : D v₂ = μ₂ • v₂ := Module.End.mem_eigenspace_iff.mp hv₂mem
  have hind : LinearIndependent K ![v₀, v₁, v₂] :=
    D.eigenvectors_linearIndependent' ![μ₀, μ₁, μ₂]
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all) ![v₀, v₁, v₂]
      (fun i ↦ by
        fin_cases i
        · exact ⟨hv₀mem, hv₀0⟩
        · exact ⟨hv₁mem, hv₁0⟩
        · exact ⟨hv₂mem, hv₂0⟩)
  let B := basisOfLinearIndependentOfCardEqFinrank hind (by simp)
  let Φ : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) := B.equivFun.symm
  refine ⟨μ₁ / μ₀, μ₂ / μ₀, div_ne_zero hμ₁0 hμ₀0, div_ne_zero hμ₂0 hμ₀0,
    fun h ↦ hμ₀₁ (by
      have h' := congrArg (fun x ↦ μ₀ * x) h
      rw [mul_div_cancel₀ _ hμ₀0] at h'
      linear_combination h'),
    fun h ↦ hμ₀₂ (by
      have h' := congrArg (fun x ↦ μ₀ * x) h
      rw [mul_div_cancel₀ _ hμ₀0] at h'
      linear_combination h'),
    fun h ↦ hμ₁₂ (by
      have h' := congrArg (fun x ↦ μ₀ * x) h
      rw [mul_add, mul_div_cancel₀ _ hμ₀0, mul_div_cancel₀ _ hμ₀0] at h'
      linear_combination h'),
    propSimilar_of_basis3_eq (Units.mk0 μ₀ hμ₀0) Φ (forall_fin_three ?_ ?_ ?_)⟩
  · have e0 : μ₀ • c41Op (μ₁ / μ₀) (μ₂ / μ₀) (Pi.single 0 1) = μ₀ • Pi.single 0 1 := by
      ext j; fin_cases j <;> simp
    rw [Units.val_mk0, e0, map_smul]
    simp only [Φ, B, basis3_equivFun_symm_single_vec]
    exact hDv₀
  · have e1 : μ₀ • c41Op (μ₁ / μ₀) (μ₂ / μ₀) (Pi.single 1 1) = μ₁ • Pi.single 1 1 := by
      ext j; fin_cases j <;> simp [mul_div_cancel₀ _ hμ₀0]
    rw [Units.val_mk0, e1, map_smul]
    simp only [Φ, B, basis3_equivFun_symm_single_vec]
    exact hDv₁
  · have e2 : μ₀ • c41Op (μ₁ / μ₀) (μ₂ / μ₀) (Pi.single 2 1) = μ₂ • Pi.single 2 1 := by
      ext j; fin_cases j <;> simp [mul_div_cancel₀ _ hμ₀0]
    rw [Units.val_mk0, e2, map_smul]
    simp only [Φ, B, basis3_equivFun_symm_single_vec]
    exact hDv₂

private lemma dim3_one_plus_double {K : Type*} [Field K] {D : Module.End K (Fin 3 → K)}
    (hunit : IsUnit D) (hsum : ∀ μ ν : K, D.HasEigenvalue μ → D.HasEigenvalue ν → μ + ν ≠ 0)
    {r₀ r₁ : K} (hr01 : r₀ ≠ r₁)
    (hcp : D.charpoly = (Polynomial.X - Polynomial.C r₀) * (Polynomial.X - Polynomial.C r₁) ^ 2) :
    (∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ -1 ∧ b ≠ -1 ∧ a + b ≠ 0 ∧ PropSimilar D (c41Op a b)) ∨
      (∃ a : K, a ≠ 0 ∧ a ≠ -1 ∧ PropSimilar D (c42Op a)) := by
  have hr₀ : D.HasEigenvalue r₀ :=
    (D.hasEigenvalue_iff_isRoot_charpoly r₀).mpr (by simp [Polynomial.IsRoot, hcp])
  have hr₁ : D.HasEigenvalue r₁ :=
    (D.hasEigenvalue_iff_isRoot_charpoly r₁).mpr (by simp [Polynomial.IsRoot, hcp])
  have hr₀0 : r₀ ≠ 0 := ne_zero_of_eigenvalue_of_isUnit hunit hr₀
  have hr₁0 : r₁ ≠ 0 := ne_zero_of_eigenvalue_of_isUnit hunit hr₁
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_eigenvalue_sum_ne_zero hsum hr₀
  have hr₀₁ : r₀ + r₁ ≠ 0 := hsum r₀ r₁ hr₀ hr₁
  have hr₁₁ : r₁ + r₁ ≠ 0 := hsum r₁ r₁ hr₁ hr₁
  let T₀ := D - r₀ • (1 : Module.End K (Fin 3 → K))
  let T₁ := D - r₁ • (1 : Module.End K (Fin 3 → K))
  let W₀ := LinearMap.ker T₀
  let W₁ := LinearMap.ker (T₁ ^ 2)
  have hsq : ∀ p : Polynomial K, Polynomial.aeval D (p ^ 2) = (Polynomial.aeval D p) ^ 2 :=
    fun p ↦ map_pow _ p 2
  have hch : T₀ * (T₁ ^ 2) = 0 := by
    have ha := LinearMap.aeval_self_charpoly D
    rw [hcp] at ha
    simp only [hsq, Polynomial.aeval_mul, Polynomial.aeval_sub,
      Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one] at ha
    exact ha
  have hcomm : T₁ ^ 2 * T₀ = 0 := by
    have ha := LinearMap.aeval_self_charpoly D
    rw [hcp, mul_comm] at ha
    simp only [hsq, Polynomial.aeval_mul, Polynomial.aeval_sub,
      Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one] at ha
    exact ha
  let Q := D + (r₀ - 2 * r₁) • (1 : Module.End K (Fin 3 → K))
  let d : K := (r₁ - r₀) ^ 2
  have hd0 : d ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hr01.symm)
  have hbez : T₁ ^ 2 - Q * T₀ = d • (1 : Module.End K (Fin 3 → K)) := by
    have hpoly : (Polynomial.X - Polynomial.C r₁) ^ 2 -
        (Polynomial.X + Polynomial.C (r₀ - 2 * r₁)) * (Polynomial.X - Polynomial.C r₀) =
        Polynomial.C d := by
      simp only [d, map_pow, map_sub, map_mul, map_ofNat]
      ring
    have ha := congrArg (Polynomial.aeval D) hpoly
    simp only [hsq, Polynomial.aeval_sub, Polynomial.aeval_mul,
      Polynomial.aeval_add, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one] at ha
    exact ha
  have hinf : W₀ ⊓ W₁ = ⊥ := by
    rw [eq_bot_iff]
    intro v ⟨hv0, hv1⟩
    dsimp only [W₀, W₁] at hv0 hv1
    rw [SetLike.mem_coe, LinearMap.mem_ker] at hv0 hv1
    have hv := LinearMap.congr_fun hbez v
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
      one_apply_eq_self] at hv
    rw [hv0, map_zero, hv1, sub_zero] at hv
    rw [Submodule.mem_bot]
    exact (smul_eq_zero.mp hv.symm).resolve_left hd0
  have hsup : W₀ ⊔ W₁ = ⊤ := by
    rw [eq_top_iff]
    intro v _
    let u := d⁻¹ • ((T₁ ^ 2) v)
    let w := -(d⁻¹ • (Q (T₀ v)))
    have hu : u ∈ W₀ := by
      dsimp only [W₀]
      rw [LinearMap.mem_ker, map_smul, ← mul_apply_eq_comp, hch, LinearMap.zero_apply, smul_zero]
    have hw : w ∈ W₁ := by
      dsimp only [W₁]
      rw [LinearMap.mem_ker, map_neg, map_smul]
      have hc : (T₁ ^ 2) (Q (T₀ v)) = (T₁ ^ 2 * Q) (T₀ v) := rfl
      have hcommQ : T₁ ^ 2 * Q = Q * T₁ ^ 2 := by
        have hpoly : (Polynomial.X - Polynomial.C r₁) ^ 2 *
            (Polynomial.X + Polynomial.C (r₀ - 2 * r₁)) =
            (Polynomial.X + Polynomial.C (r₀ - 2 * r₁)) * (Polynomial.X - Polynomial.C r₁) ^ 2 :=
          mul_comm _ _
        have ha := congrArg (Polynomial.aeval D) hpoly
        simp only [hsq, Polynomial.aeval_mul, Polynomial.aeval_sub,
          Polynomial.aeval_add, Polynomial.aeval_X, Polynomial.aeval_C,
          Algebra.algebraMap_eq_smul_one] at ha
        exact ha
      rw [hc, hcommQ, mul_apply_eq_comp, ← mul_apply_eq_comp (T₁ ^ 2) T₀ v, hcomm,
        LinearMap.zero_apply, map_zero, smul_zero, neg_zero]
    have hsum_uw : u + w = v := by
      have hv := LinearMap.congr_fun hbez v
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
        one_apply_eq_self] at hv
      have hs : d⁻¹ • ((T₁ ^ 2) v - Q (T₀ v)) = v := by
        rw [hv, smul_smul, inv_mul_cancel₀ hd0, one_smul]
      simpa [u, w, smul_sub, sub_eq_add_neg] using hs
    rw [← hsum_uw]
    exact Submodule.add_mem_sup hu hw
  have hdims : Module.finrank K W₀ + Module.finrank K W₁ = 3 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq W₀ W₁
    rw [hsup, hinf, finrank_top, finrank_bot, Module.finrank_fin_fun, add_zero] at h
    exact h.symm
  obtain ⟨e₀, he₀mem, he₀0⟩ := hr₀.exists_hasEigenvector
  obtain ⟨e₁, he₁mem, he₁0⟩ := hr₁.exists_hasEigenvector
  have he₀W : e₀ ∈ W₀ :=
    LinearMap.mem_ker.mpr (sub_eq_zero.mpr (Module.End.mem_eigenspace_iff.mp he₀mem))
  have he₁W : e₁ ∈ W₁ := by
    dsimp only [W₁]
    rw [LinearMap.mem_ker, pow_two, mul_apply_eq_comp]
    have h1 : T₁ e₁ = 0 := sub_eq_zero.mpr (Module.End.mem_eigenspace_iff.mp he₁mem)
    rw [h1, map_zero]
  have hW₀_pos : 0 < Module.finrank K W₀ :=
    Module.finrank_pos_iff.mpr ⟨⟨e₀, he₀W⟩, ⟨0, Submodule.zero_mem _⟩,
      fun h ↦ he₀0 (congrArg Subtype.val h)⟩
  have hW₁_pos : 0 < Module.finrank K W₁ :=
    Module.finrank_pos_iff.mpr ⟨⟨e₁, he₁W⟩, ⟨0, Submodule.zero_mem _⟩,
      fun h ↦ he₁0 (congrArg Subtype.val h)⟩
  have hcases : Module.finrank K W₀ = 2 ∨ Module.finrank K W₁ = 2 := by omega
  rcases hcases with h20 | h21
  · left
    let b₀ := Module.finBasisOfFinrankEq K (↥W₀) h20
    let v₀ : Fin 3 → K := (b₀ 0 : Fin 3 → K)
    let v₁ : Fin 3 → K := (b₀ 1 : Fin 3 → K)
    have hDv₀ : D v₀ = r₀ • v₀ := sub_eq_zero.mp (LinearMap.mem_ker.mp (b₀ 0).2)
    have hDv₁ : D v₁ = r₀ • v₁ := sub_eq_zero.mp (LinearMap.mem_ker.mp (b₀ 1).2)
    have hDe₁ : D e₁ = r₁ • e₁ := Module.End.mem_eigenspace_iff.mp he₁mem
    have hind : LinearIndependent K ![v₀, v₁, e₁] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc' : (c 0 • v₀ + c 1 • v₁) + c 2 • e₁ = 0 := by
        simpa [Fin.sum_univ_three, add_assoc] using hc
      have hW0_mem : c 0 • v₀ + c 1 • v₁ ∈ W₀ :=
        W₀.add_mem (W₀.smul_mem _ (b₀ 0).2) (W₀.smul_mem _ (b₀ 1).2)
      have hW1_mem : -(c 2 • e₁) ∈ W₁ := W₁.neg_mem (W₁.smul_mem _ he₁W)
      have heq_neg : c 0 • v₀ + c 1 • v₁ = -(c 2 • e₁) := eq_neg_of_add_eq_zero_left hc'
      have hzero : c 0 • v₀ + c 1 • v₁ = 0 := by
        have hm : c 0 • v₀ + c 1 • v₁ ∈ W₀ ⊓ W₁ := ⟨hW0_mem, heq_neg ▸ hW1_mem⟩
        rwa [hinf, Submodule.mem_bot] at hm
      have hc2 : c 2 = 0 := by
        have hce : c 2 • e₁ = 0 := by
          have h1 := heq_neg.symm.trans hzero
          exact neg_eq_zero.mp h1
        exact (smul_eq_zero.mp hce).resolve_right he₁0
      have hcomb : c 0 • b₀ 0 + c 1 • b₀ 1 = 0 := by
        apply Subtype.ext
        simpa using hzero
      have hb01 := Fintype.linearIndependent_iff.mp b₀.linearIndependent ![c 0, c 1] (by
        simpa [Fin.sum_univ_two] using hcomb)
      intro i; fin_cases i
      · exact hb01 0
      · exact hb01 1
      · exact hc2
    let B := basisOfLinearIndependentOfCardEqFinrank hind (by simp)
    let Φ : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) := B.equivFun.symm
    refine ⟨1, r₁ / r₀, one_ne_zero, div_ne_zero hr₁0 hr₀0,
      fun h ↦ h2 (by linear_combination h),
      fun h ↦ hr₀₁ (by
        have h' := congrArg (fun x ↦ r₀ * x) h
        rw [mul_div_cancel₀ _ hr₀0] at h'
        linear_combination h'),
      fun h ↦ hr₀₁ (by
        have h' := congrArg (fun x ↦ r₀ * x) h
        rw [mul_add, mul_one, mul_div_cancel₀ _ hr₀0] at h'
        linear_combination h'),
      propSimilar_of_basis3_eq (Units.mk0 r₀ hr₀0) Φ (forall_fin_three ?_ ?_ ?_)⟩
    · have e0 : r₀ • c41Op 1 (r₁ / r₀) (Pi.single 0 1) = r₀ • Pi.single 0 1 := by
        ext j; fin_cases j <;> simp
      rw [Units.val_mk0, e0, map_smul]
      simp only [Φ, B, basis3_equivFun_symm_single_vec]
      exact hDv₀
    · have e1 : r₀ • c41Op 1 (r₁ / r₀) (Pi.single 1 1) = r₀ • Pi.single 1 1 := by
        ext j; fin_cases j <;> simp
      rw [Units.val_mk0, e1, map_smul]
      simp only [Φ, B, basis3_equivFun_symm_single_vec]
      exact hDv₁
    · have e2 : r₀ • c41Op 1 (r₁ / r₀) (Pi.single 2 1) = r₁ • Pi.single 2 1 := by
        ext j; fin_cases j <;> simp [mul_div_cancel₀ _ hr₀0]
      rw [Units.val_mk0, e2, map_smul]
      simp only [Φ, B, basis3_equivFun_symm_single_vec]
      exact hDe₁
  · by_cases hT1W : ∀ w ∈ W₁, T₁ w = 0
    · left
      let b₁ := Module.finBasisOfFinrankEq K (↥W₁) h21
      let v₁ : Fin 3 → K := (b₁ 0 : Fin 3 → K)
      let v₂ : Fin 3 → K := (b₁ 1 : Fin 3 → K)
      have hDe₀ : D e₀ = r₀ • e₀ := Module.End.mem_eigenspace_iff.mp he₀mem
      have hDv₁ : D v₁ = r₁ • v₁ := sub_eq_zero.mp (hT1W v₁ (b₁ 0).2)
      have hDv₂ : D v₂ = r₁ • v₂ := sub_eq_zero.mp (hT1W v₂ (b₁ 1).2)
      have hind : LinearIndependent K ![e₀, v₁, v₂] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hc' : c 0 • e₀ + (c 1 • v₁ + c 2 • v₂) = 0 := by
          simpa [Fin.sum_univ_three, add_assoc] using hc
        have hW0_mem : c 0 • e₀ ∈ W₀ := W₀.smul_mem _ he₀W
        have hW1_mem : -(c 1 • v₁ + c 2 • v₂) ∈ W₁ :=
          W₁.neg_mem (W₁.add_mem (W₁.smul_mem _ (b₁ 0).2) (W₁.smul_mem _ (b₁ 1).2))
        have heq_neg : c 0 • e₀ = -(c 1 • v₁ + c 2 • v₂) := eq_neg_of_add_eq_zero_left hc'
        have hc0e : c 0 • e₀ = 0 := by
          have hm : c 0 • e₀ ∈ W₀ ⊓ W₁ := ⟨hW0_mem, heq_neg ▸ hW1_mem⟩
          rwa [hinf, Submodule.mem_bot] at hm
        have hc0 : c 0 = 0 := (smul_eq_zero.mp hc0e).resolve_right he₀0
        have hzero : c 1 • v₁ + c 2 • v₂ = 0 := neg_eq_zero.mp (heq_neg.symm.trans hc0e)
        have hcomb : c 1 • b₁ 0 + c 2 • b₁ 1 = 0 := by
          apply Subtype.ext
          simpa using hzero
        have hb12 := Fintype.linearIndependent_iff.mp b₁.linearIndependent ![c 1, c 2] (by
          simpa [Fin.sum_univ_two] using hcomb)
        intro i; fin_cases i
        · exact hc0
        · exact hb12 0
        · exact hb12 1
      let B := basisOfLinearIndependentOfCardEqFinrank hind (by simp)
      let Φ : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) := B.equivFun.symm
      refine ⟨r₁ / r₀, r₁ / r₀, div_ne_zero hr₁0 hr₀0, div_ne_zero hr₁0 hr₀0,
        fun h ↦ hr₀₁ (by
          have h' := congrArg (fun x ↦ r₀ * x) h
          rw [mul_div_cancel₀ _ hr₀0] at h'
          linear_combination h'),
        fun h ↦ hr₀₁ (by
          have h' := congrArg (fun x ↦ r₀ * x) h
          rw [mul_div_cancel₀ _ hr₀0] at h'
          linear_combination h'),
        fun h ↦ hr₁₁ (by
          have h' := congrArg (fun x ↦ r₀ * x) h
          rw [mul_add, mul_div_cancel₀ _ hr₀0] at h'
          linear_combination h'),
        propSimilar_of_basis3_eq (Units.mk0 r₀ hr₀0) Φ (forall_fin_three ?_ ?_ ?_)⟩
      · have e0' : r₀ • c41Op (r₁ / r₀) (r₁ / r₀) (Pi.single 0 1) = r₀ • Pi.single 0 1 := by
          ext j; fin_cases j <;> simp
        rw [Units.val_mk0, e0', map_smul]
        simp only [Φ, B, basis3_equivFun_symm_single_vec]
        exact hDe₀
      · have e1' : r₀ • c41Op (r₁ / r₀) (r₁ / r₀) (Pi.single 1 1) = r₁ • Pi.single 1 1 := by
          ext j; fin_cases j <;> simp [mul_div_cancel₀ _ hr₀0]
        rw [Units.val_mk0, e1', map_smul]
        simp only [Φ, B, basis3_equivFun_symm_single_vec]
        exact hDv₁
      · have e2' : r₀ • c41Op (r₁ / r₀) (r₁ / r₀) (Pi.single 2 1) = r₁ • Pi.single 2 1 := by
          ext j; fin_cases j <;> simp [mul_div_cancel₀ _ hr₀0]
        rw [Units.val_mk0, e2', map_smul]
        simp only [Φ, B, basis3_equivFun_symm_single_vec]
        exact hDv₂
    · right
      push Not at hT1W
      rcases hT1W with ⟨v₂, hv₂W, hv₂T⟩
      let v₁ : Fin 3 → K := r₀⁻¹ • T₁ v₂
      have hv₁0 : v₁ ≠ 0 := smul_ne_zero (inv_ne_zero hr₀0) hv₂T
      have hT2 : T₁ (T₁ v₂) = 0 := by
        have h := LinearMap.mem_ker.mp hv₂W
        rwa [pow_two, mul_apply_eq_comp] at h
      have hv₁W : v₁ ∈ W₁ := by
        dsimp only [W₁]
        rw [LinearMap.mem_ker, pow_two, mul_apply_eq_comp]
        change T₁ (T₁ (r₀⁻¹ • T₁ v₂)) = 0
        rw [map_smul T₁, map_smul T₁, hT2, map_zero, smul_zero]
      have hTv₁ : T₁ v₁ = 0 := by
        change T₁ (r₀⁻¹ • T₁ v₂) = 0
        rw [map_smul T₁, hT2, smul_zero]
      have hDe₀ : D e₀ = r₀ • e₀ := Module.End.mem_eigenspace_iff.mp he₀mem
      have hDv₁ : D v₁ = r₁ • v₁ := sub_eq_zero.mp hTv₁
      have hDv₂ : D v₂ = r₀ • v₁ + r₁ • v₂ := by
        have h1 : T₁ v₂ = r₀ • v₁ := by
          simp only [v₁, smul_smul, mul_inv_cancel₀ hr₀0, one_smul]
        have h2' : D v₂ - r₁ • v₂ = r₀ • v₁ := h1
        exact eq_add_of_sub_eq h2'
      have hind : LinearIndependent K ![e₀, v₁, v₂] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hc' : c 0 • e₀ + (c 1 • v₁ + c 2 • v₂) = 0 := by
          simpa [Fin.sum_univ_three, add_assoc] using hc
        have hW0_mem : c 0 • e₀ ∈ W₀ := W₀.smul_mem _ he₀W
        have hW1_mem : -(c 1 • v₁ + c 2 • v₂) ∈ W₁ :=
          W₁.neg_mem (W₁.add_mem (W₁.smul_mem _ hv₁W) (W₁.smul_mem _ hv₂W))
        have heq_neg : c 0 • e₀ = -(c 1 • v₁ + c 2 • v₂) := eq_neg_of_add_eq_zero_left hc'
        have hc0e : c 0 • e₀ = 0 := by
          have hm : c 0 • e₀ ∈ W₀ ⊓ W₁ := ⟨hW0_mem, heq_neg ▸ hW1_mem⟩
          rwa [hinf, Submodule.mem_bot] at hm
        have hc0 : c 0 = 0 := (smul_eq_zero.mp hc0e).resolve_right he₀0
        have hzero : c 1 • v₁ + c 2 • v₂ = 0 := neg_eq_zero.mp (heq_neg.symm.trans hc0e)
        have hTzero : T₁ (c 1 • v₁ + c 2 • v₂) = 0 := by rw [hzero, map_zero]
        rw [map_add T₁, map_smul T₁ (c 1) v₁, map_smul T₁ (c 2) v₂, hTv₁,
          smul_zero, zero_add] at hTzero
        have hc2 : c 2 = 0 := (smul_eq_zero.mp hTzero).resolve_right hv₂T
        rw [hc2, zero_smul, add_zero] at hzero
        have hc1 : c 1 = 0 := (smul_eq_zero.mp hzero).resolve_right hv₁0
        intro i; fin_cases i
        · exact hc0
        · exact hc1
        · exact hc2
      let B := basisOfLinearIndependentOfCardEqFinrank hind (by simp)
      let Φ : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) := B.equivFun.symm
      refine ⟨r₁ / r₀, div_ne_zero hr₁0 hr₀0,
        fun h ↦ hr₀₁ (by
          have h' := congrArg (fun x ↦ r₀ * x) h
          rw [mul_div_cancel₀ _ hr₀0] at h'
          linear_combination h'),
        propSimilar_of_basis3_eq (Units.mk0 r₀ hr₀0) Φ (forall_fin_three ?_ ?_ ?_)⟩
      · have e0' : r₀ • c42Op (r₁ / r₀) (Pi.single 0 1) = r₀ • Pi.single 0 1 := by
          ext j; fin_cases j <;> simp
        rw [Units.val_mk0, e0', map_smul]
        simp only [Φ, B, basis3_equivFun_symm_single_vec]
        exact hDe₀
      · have e1' : r₀ • c42Op (r₁ / r₀) (Pi.single 1 1) = r₁ • Pi.single 1 1 := by
          ext j; fin_cases j <;> simp [mul_div_cancel₀ _ hr₀0]
        rw [Units.val_mk0, e1', map_smul]
        simp only [Φ, B, basis3_equivFun_symm_single_vec]
        exact hDv₁
      · have e2' : r₀ • c42Op (r₁ / r₀) (Pi.single 2 1) =
            r₀ • Pi.single 1 1 + r₁ • Pi.single 2 1 := by
          ext j; fin_cases j <;> simp [mul_div_cancel₀ _ hr₀0]
        rw [Units.val_mk0, e2', map_add, map_smul, map_smul]
        simp only [Φ, B, basis3_equivFun_symm_single_vec]
        exact hDv₂

private lemma dim3_triple_jordan2_indep {K : Type*} [Field K]
    (T : Module.End K (Fin 3 → K)) (v₀ v₁ v₂ : Fin 3 → K)
    (hv₁0 : v₁ ≠ 0) (hv₀nmem : v₀ ∉ Submodule.span K {v₁})
    (hTv₀ : T v₀ = 0) (hTv₁ : T v₁ = 0) (hv₂ : T v₂ ≠ 0) :
    LinearIndependent K ![v₀, v₁, v₂] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc' : c 0 • v₀ + c 1 • v₁ + c 2 • v₂ = 0 := by
    simpa [Fin.sum_univ_three, add_assoc] using hc
  have hTc : T (c 0 • v₀ + c 1 • v₁ + c 2 • v₂) = 0 := by rw [hc', map_zero]
  rw [map_add T, map_add T, map_smul T (c 0) v₀, map_smul T (c 1) v₁, map_smul T (c 2) v₂,
    hTv₀, hTv₁, smul_zero, smul_zero, zero_add, zero_add] at hTc
  have hc2 : c 2 = 0 := (smul_eq_zero.mp hTc).resolve_right hv₂
  rw [hc2, zero_smul, add_zero] at hc'
  have hc0 : c 0 = 0 := by
    by_contra hc0ne
    apply hv₀nmem
    have hmem : v₀ = (-(c 0)⁻¹ * c 1) • v₁ := by
      have heq : c 0 • v₀ = -(c 1 • v₁) := eq_neg_of_add_eq_zero_left hc'
      calc v₀ = (c 0)⁻¹ • (c 0 • v₀) := by rw [smul_smul, inv_mul_cancel₀ hc0ne, one_smul]
        _ = (c 0)⁻¹ • (-(c 1 • v₁)) := by rw [heq]
        _ = (-(c 0)⁻¹ * c 1) • v₁ := by simp [smul_neg, smul_smul]
    rw [hmem]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v₁)
  rw [hc0, zero_smul, zero_add] at hc'
  have hc1 : c 1 = 0 := (smul_eq_zero.mp hc').resolve_right hv₁0
  intro i; fin_cases i
  · exact hc0
  · exact hc1
  · exact hc2

private lemma dim3_triple_jordan3_indep {K : Type*} [Field K]
    (T : Module.End K (Fin 3 → K)) (μ : K) (hμ0 : μ ≠ 0) (v₀ v₁ v₂ : Fin 3 → K)
    (hv₀0 : v₀ ≠ 0) (hTv₀ : T v₀ = 0) (hTv₁ : T v₁ = μ • v₀) (hT2v₂ : (T ^ 2) v₂ ≠ 0) :
    LinearIndependent K ![v₀, v₁, v₂] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc' : c 0 • v₀ + c 1 • v₁ + c 2 • v₂ = 0 := by
    simpa [Fin.sum_univ_three, add_assoc] using hc
  have hT2c : (T ^ 2) (c 0 • v₀ + c 1 • v₁ + c 2 • v₂) = 0 := by rw [hc', map_zero]
  have hT2v₀ : (T ^ 2) v₀ = 0 := by rw [pow_two, mul_apply_eq_comp, hTv₀, map_zero]
  have hT2v₁ : (T ^ 2) v₁ = 0 := by
    rw [pow_two, mul_apply_eq_comp, hTv₁, map_smul T, hTv₀, smul_zero]
  rw [map_add (T ^ 2), map_add (T ^ 2), map_smul (T ^ 2) (c 0) v₀,
    map_smul (T ^ 2) (c 1) v₁, map_smul (T ^ 2) (c 2) v₂,
    hT2v₀, hT2v₁, smul_zero, smul_zero, zero_add, zero_add] at hT2c
  have hc2 : c 2 = 0 := (smul_eq_zero.mp hT2c).resolve_right hT2v₂
  rw [hc2, zero_smul, add_zero] at hc'
  have hTc : T (c 0 • v₀ + c 1 • v₁) = 0 := by rw [hc', map_zero]
  rw [map_add T, map_smul T (c 0) v₀, map_smul T (c 1) v₁, hTv₀, hTv₁,
    smul_zero, zero_add] at hTc
  have hμv₀ : μ • v₀ ≠ 0 := smul_ne_zero hμ0 hv₀0
  have hc1 : c 1 = 0 := (smul_eq_zero.mp hTc).resolve_right hμv₀
  rw [hc1, zero_smul, add_zero] at hc'
  have hc0 : c 0 = 0 := (smul_eq_zero.mp hc').resolve_right hv₀0
  intro i; fin_cases i
  · exact hc0
  · exact hc1
  · exact hc2

private lemma dim3_triple {K : Type*} [Field K] {D : Module.End K (Fin 3 → K)}
    (h2 : (2 : K) ≠ 0) {μ : K} (hμ0 : μ ≠ 0)
    (hcp : D.charpoly = (Polynomial.X - Polynomial.C μ) ^ 3) :
    (∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ -1 ∧ b ≠ -1 ∧ a + b ≠ 0 ∧ PropSimilar D (c41Op a b)) ∨
      (∃ a : K, a ≠ 0 ∧ a ≠ -1 ∧ PropSimilar D (c42Op a)) ∨
      PropSimilar D (c44Op K) := by
  let T := D - μ • (1 : Module.End K (Fin 3 → K))
  have hT3 : T ^ 3 = 0 := by
    have ha := LinearMap.aeval_self_charpoly D
    rw [hcp] at ha
    simpa [T, map_pow, Polynomial.aeval_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one] using ha
  by_cases hT1 : T = 0
  · left
    have h11 : (1 + 1 : K) ≠ 0 := by rw [← two_mul, mul_one]; exact h2
    refine ⟨1, 1, one_ne_zero, one_ne_zero, fun h ↦ h2 (by linear_combination h),
      fun h ↦ h2 (by linear_combination h), h11, ?_⟩
    rw [propSimilar_def]
    refine ⟨Units.mk0 μ hμ0, LinearEquiv.refl K (Fin 3 → K), LinearMap.ext fun v ↦ ?_⟩
    have hDv : D v = μ • v := sub_eq_zero.mp (LinearMap.congr_fun hT1 v)
    ext i; fin_cases i <;> simp [hDv]
  · by_cases hT2 : T ^ 2 = 0
    · right; left
      obtain ⟨v₂, hv₂⟩ : ∃ v₂ : Fin 3 → K, T v₂ ≠ 0 := by
        by_contra hall; push Not at hall; exact hT1 (LinearMap.ext hall)
      let v₁ : Fin 3 → K := μ⁻¹ • T v₂
      have hv₁0 : v₁ ≠ 0 := smul_ne_zero (inv_ne_zero hμ0) hv₂
      have hTv₁ : T v₁ = 0 := by
        change T (μ⁻¹ • T v₂) = 0
        rw [map_smul T, ← mul_apply_eq_comp, ← pow_two, hT2, LinearMap.zero_apply, smul_zero]
      have hsub : LinearMap.range T ≤ LinearMap.ker T := by
        rintro _ ⟨x, rfl⟩
        rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← pow_two, hT2, LinearMap.zero_apply]
      have hrk := LinearMap.finrank_range_add_finrank_ker T
      rw [Module.finrank_fin_fun] at hrk
      have hr_pos : 0 < Module.finrank K (LinearMap.range T) :=
        Module.finrank_pos_iff.mpr ⟨⟨T v₂, ⟨v₂, rfl⟩⟩, ⟨0, Submodule.zero_mem _⟩,
          fun h ↦ hv₂ (congrArg Subtype.val h)⟩
      have hr_le := Submodule.finrank_mono hsub
      have hker_dim : Module.finrank K (LinearMap.ker T) = 2 := by omega
      have hne_span : LinearMap.ker T ≠ Submodule.span K {v₁} := by
        intro heq
        have hd := congrArg (fun S : Submodule K (Fin 3 → K) ↦ Module.finrank K S) heq
        rw [hker_dim, finrank_span_singleton hv₁0] at hd
        omega
      obtain ⟨v₀, hv₀ker, hv₀nmem⟩ : ∃ v₀ ∈ LinearMap.ker T, v₀ ∉ Submodule.span K {v₁} := by
        by_contra hall
        push Not at hall
        apply hne_span
        exact le_antisymm (fun x hx ↦ hall x hx)
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (LinearMap.mem_ker.mpr hTv₁)))
      have hTv₀ : T v₀ = 0 := LinearMap.mem_ker.mp hv₀ker
      have hDv₀ : D v₀ = μ • v₀ := sub_eq_zero.mp hTv₀
      have hDv₁ : D v₁ = μ • v₁ := sub_eq_zero.mp hTv₁
      have hDv₂ : D v₂ = μ • v₁ + μ • v₂ := by
        have h1 : T v₂ = μ • v₁ := by simp only [v₁, smul_smul, mul_inv_cancel₀ hμ0, one_smul]
        exact eq_add_of_sub_eq h1
      have hind : LinearIndependent K ![v₀, v₁, v₂] :=
        dim3_triple_jordan2_indep T v₀ v₁ v₂ hv₁0 hv₀nmem hTv₀ hTv₁ hv₂
      let B := basisOfLinearIndependentOfCardEqFinrank hind (by simp)
      let Φ : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) := B.equivFun.symm
      refine ⟨1, one_ne_zero, fun h ↦ h2 (by linear_combination h),
        propSimilar_of_basis3_eq (Units.mk0 μ hμ0) Φ (forall_fin_three ?_ ?_ ?_)⟩
      · have e0 : μ • c42Op (1 : K) (Pi.single 0 1) = μ • Pi.single 0 1 := by
          ext j; fin_cases j <;> simp
        rw [Units.val_mk0, e0, map_smul]
        simp only [Φ, B, basis3_equivFun_symm_single_vec]
        exact hDv₀
      · have e1 : μ • c42Op (1 : K) (Pi.single 1 1) = μ • Pi.single 1 1 := by
          ext j; fin_cases j <;> simp
        rw [Units.val_mk0, e1, map_smul]
        simp only [Φ, B, basis3_equivFun_symm_single_vec]
        exact hDv₁
      · have e2 : μ • c42Op (1 : K) (Pi.single 2 1) = μ • Pi.single 1 1 + μ • Pi.single 2 1 := by
          ext j; fin_cases j <;> simp
        rw [Units.val_mk0, e2, map_add, map_smul, map_smul]
        simp only [Φ, B, basis3_equivFun_symm_single_vec]
        exact hDv₂
    · right; right
      obtain ⟨v₂, hv₂⟩ : ∃ v₂ : Fin 3 → K, (T ^ 2) v₂ ≠ 0 := by
        by_contra hall; push Not at hall; exact hT2 (LinearMap.ext hall)
      let v₁ : Fin 3 → K := μ⁻¹ • T v₂
      let v₀ : Fin 3 → K := (μ ^ 2)⁻¹ • (T ^ 2) v₂
      have hv₀0 : v₀ ≠ 0 := smul_ne_zero (inv_ne_zero (pow_ne_zero 2 hμ0)) hv₂
      have hTv₀ : T v₀ = 0 := by
        change T ((μ ^ 2)⁻¹ • (T ^ 2) v₂) = 0
        rw [map_smul T, ← mul_apply_eq_comp, ← pow_succ', hT3, LinearMap.zero_apply, smul_zero]
      have hTv₁ : T v₁ = μ • v₀ := by
        change T (μ⁻¹ • T v₂) = μ • ((μ ^ 2)⁻¹ • (T ^ 2) v₂)
        rw [map_smul T, ← mul_apply_eq_comp, ← pow_two, smul_smul]
        congr 1
        field_simp
      have hTv₂ : T v₂ = μ • v₁ := by
        change T v₂ = μ • (μ⁻¹ • T v₂)
        rw [smul_smul, mul_inv_cancel₀ hμ0, one_smul]
      have hDv₀ : D v₀ = μ • v₀ := sub_eq_zero.mp hTv₀
      have hDv₁ : D v₁ = μ • v₀ + μ • v₁ := eq_add_of_sub_eq hTv₁
      have hDv₂ : D v₂ = μ • v₁ + μ • v₂ := eq_add_of_sub_eq hTv₂
      have hind : LinearIndependent K ![v₀, v₁, v₂] :=
        dim3_triple_jordan3_indep T μ hμ0 v₀ v₁ v₂ hv₀0 hTv₀ hTv₁ hv₂
      let B := basisOfLinearIndependentOfCardEqFinrank hind (by simp)
      let Φ : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) := B.equivFun.symm
      refine propSimilar_of_basis3_eq (Units.mk0 μ hμ0) Φ (forall_fin_three ?_ ?_ ?_)
      · have e0 : μ • c44Op K (Pi.single 0 1) = μ • Pi.single 0 1 := by
          ext j; fin_cases j <;> simp
        rw [Units.val_mk0, e0, map_smul]
        simp only [Φ, B, basis3_equivFun_symm_single_vec]
        exact hDv₀
      · have e1 : μ • c44Op K (Pi.single 1 1) = μ • Pi.single 0 1 + μ • Pi.single 1 1 := by
          ext j; fin_cases j <;> simp
        rw [Units.val_mk0, e1, map_add, map_smul, map_smul]
        simp only [Φ, B, basis3_equivFun_symm_single_vec]
        exact hDv₁
      · have e2 : μ • c44Op K (Pi.single 2 1) = μ • Pi.single 1 1 + μ • Pi.single 2 1 := by
          ext j; fin_cases j <;> simp
        rw [Units.val_mk0, e2, map_add, map_smul, map_smul]
        simp only [Φ, B, basis3_equivFun_symm_single_vec]
        exact hDv₂

/-- **Table 3 (split cubic case over any field `K`)**: if `D : Module.End K (Fin 3 → K)` is
invertible, has a split characteristic polynomial, and has no two eigenvalues summing to `0`,
then `D` is proportionally similar to `c41Op a b`, `c42Op a`, or `c44Op K` with the Table 3
parameter exclusions. -/
theorem exists_propSimilar_dim3_of_split_cubic
    {K : Type*} [Field K] {D : Module.End K (Fin 3 → K)}
    (hunit : IsUnit D) (hsplits : D.charpoly.Splits)
    (hsum : ∀ μ ν : K, D.HasEigenvalue μ → D.HasEigenvalue ν → μ + ν ≠ 0) :
    (∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ -1 ∧ b ≠ -1 ∧ a + b ≠ 0 ∧ PropSimilar D (c41Op a b)) ∨
      (∃ a : K, a ≠ 0 ∧ a ≠ -1 ∧ PropSimilar D (c42Op a)) ∨
      PropSimilar D (c44Op K) := by
  have hdeg : D.charpoly.natDegree = 3 := by
    rw [LinearMap.charpoly_natDegree, Module.finrank_fin_fun]
  have hcard : D.charpoly.roots.card = 3 :=
    (Polynomial.splits_iff_card_roots.mp hsplits).trans hdeg
  obtain ⟨μ₀, μ₁, μ₂, hroots⟩ := Multiset.card_eq_three.mp hcard
  have hcp : D.charpoly =
      (Polynomial.X - Polynomial.C μ₀) * (Polynomial.X - Polynomial.C μ₁) *
        (Polynomial.X - Polynomial.C μ₂) := by
    rw [hsplits.eq_prod_roots_of_monic D.charpoly_monic, hroots]
    simp [mul_assoc]
  have h0 : D.HasEigenvalue μ₀ :=
    (D.hasEigenvalue_iff_isRoot_charpoly μ₀).mpr (by simp [Polynomial.IsRoot, hcp])
  have h1 : D.HasEigenvalue μ₁ :=
    (D.hasEigenvalue_iff_isRoot_charpoly μ₁).mpr (by simp [Polynomial.IsRoot, hcp])
  have h2e : D.HasEigenvalue μ₂ :=
    (D.hasEigenvalue_iff_isRoot_charpoly μ₂).mpr (by simp [Polynomial.IsRoot, hcp])
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_eigenvalue_sum_ne_zero hsum h0
  by_cases h01 : μ₀ = μ₁
  · by_cases h12 : μ₁ = μ₂
    · subst h01 h12
      have hcp3 : D.charpoly = (Polynomial.X - Polynomial.C μ₀) ^ 3 := by rw [hcp]; ring
      exact dim3_triple h2 (ne_zero_of_eigenvalue_of_isUnit hunit h0) hcp3
    · subst h01
      have hcp' : D.charpoly =
          (Polynomial.X - Polynomial.C μ₂) * (Polynomial.X - Polynomial.C μ₀) ^ 2 := by
        rw [hcp]; ring
      rcases dim3_one_plus_double hunit hsum (Ne.symm h12) hcp' with hA | hB
      · exact Or.inl hA
      · exact Or.inr (Or.inl hB)
  · by_cases h02 : μ₀ = μ₂
    · subst h02
      have hcp' : D.charpoly =
          (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₀) ^ 2 := by
        rw [hcp]; ring
      rcases dim3_one_plus_double hunit hsum (Ne.symm h01) hcp' with hA | hB
      · exact Or.inl hA
      · exact Or.inr (Or.inl hB)
    · by_cases h12 : μ₁ = μ₂
      · subst h12
        have hcp' : D.charpoly =
            (Polynomial.X - Polynomial.C μ₀) * (Polynomial.X - Polynomial.C μ₁) ^ 2 := by
          rw [hcp]; ring
        rcases dim3_one_plus_double hunit hsum h01 hcp' with hA | hB
        · exact Or.inl hA
        · exact Or.inr (Or.inl hB)
      · exact Or.inl (dim3_distinct_three hunit hsum h0 h1 h2e h01 h02 h12)

/-- **Table 3 (over `ℂ`, matrix level)**: every `D ∈ GL0 ℂ (Fin 3 → ℂ)` is proportionally
similar to `c41Op a b`, `c42Op a`, or `c44Op ℂ` with the Table 3 parameter exclusions. -/
theorem exists_propSimilar_dim3_complex
    {D : Module.End ℂ (Fin 3 → ℂ)} (hD : D ∈ GL0 ℂ (Fin 3 → ℂ)) :
    (∃ a b : ℂ, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ -1 ∧ b ≠ -1 ∧ a + b ≠ 0 ∧ PropSimilar D (c41Op a b)) ∨
      (∃ a : ℂ, a ≠ 0 ∧ a ≠ -1 ∧ PropSimilar D (c42Op a)) ∨
      PropSimilar D (c44Op ℂ) := by
  have hcoc : IsCocomplete ℂ (almostAbelianLie D) := (mem_GL0_iff_isCocomplete_complex D).mp hD
  rw [isCocomplete_almostAbelianLie_iff_complex] at hcoc
  exact exists_propSimilar_dim3_of_split_cubic hcoc.1 (IsAlgClosed.splits _) hcoc.2

/-- **Table 3 (over `ℂ`, Lie algebra level)**: every 4-dimensional complex cocomplete almost
abelian Lie algebra is isomorphic to `C41 a b`, `C42 a`, or `C44 ℂ`. -/
theorem exists_lieEquiv_dim4_complex
    {C : Type*} [LieRing C] [LieAlgebra ℂ C] [FiniteDimensional ℂ C]
    (hdim : Module.finrank ℂ C = 4) (hAA : IsAlmostAbelian ℂ C) (hCoc : IsCocomplete ℂ C) :
    (∃ a b : ℂ, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ -1 ∧ b ≠ -1 ∧ a + b ≠ 0 ∧
        Nonempty (C ≃ₗ⁅ℂ⁆ C41 a b)) ∨
      (∃ a : ℂ, a ≠ 0 ∧ a ≠ -1 ∧ Nonempty (C ≃ₗ⁅ℂ⁆ C42 a)) ∨
      Nonempty (C ≃ₗ⁅ℂ⁆ C44 ℂ) := by
  obtain ⟨D, hD, ⟨e⟩⟩ := exists_mem_GL0_of_isAlmostAbelian_of_isCocomplete_complex
    (n := 3) hdim hAA hCoc
  rcases exists_propSimilar_dim3_complex hD with
      ⟨a, b, ha0, hb0, ha1, hb1, hab, hsim⟩ | ⟨a, ha0, ha1, hsim⟩ | hsim
  · rw [propSimilar_def] at hsim
    rcases hsim with ⟨α, Φ, hsim⟩
    exact Or.inl ⟨a, b, ha0, hb0, ha1, hb1, hab,
      ⟨e.trans (almostAbelianLie_equiv_of_propSimilar α Φ hsim)⟩⟩
  · rw [propSimilar_def] at hsim
    rcases hsim with ⟨α, Φ, hsim⟩
    exact Or.inr (Or.inl ⟨a, ha0, ha1,
      ⟨e.trans (almostAbelianLie_equiv_of_propSimilar α Φ hsim)⟩⟩)
  · rw [propSimilar_def] at hsim
    rcases hsim with ⟨α, Φ, hsim⟩
    exact Or.inr (Or.inr ⟨e.trans (almostAbelianLie_equiv_of_propSimilar α Φ hsim)⟩)

end Dim4SplitExhaustiveness

end Papers.arxiv_2511_12531
