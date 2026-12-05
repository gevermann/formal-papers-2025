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

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2511_12531.AlmostAbelian
public import Papers.arxiv_2511_12531.AlmostAbelianClassification
public import Papers.arxiv_2511_12531.AlmostAbelianExamples

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.StdBasis

/-!
# Dimension-4 Cross-Family Non-Isomorphisms (`arXiv:2511.12531`, Table 3)

This module proves that all four families of 4-dimensional complex and real almost abelian
cocomplete Lie algebras in Table 3 (`tab-aaCLA`) of `arXiv:2511.12531` (`C41`, `C42`, `R43`,
and `C44`) are pairwise non-isomorphic (`IsEmpty` for all 6 cross-family pairs).

## Main declarations

* `Papers.arxiv_2511_12531.isEmpty_c41_lieEquiv_c42`,
  `Papers.arxiv_2511_12531.isEmpty_c41_lieEquiv_c44`,
  `Papers.arxiv_2511_12531.isEmpty_c42_lieEquiv_c44`,
  `Papers.arxiv_2511_12531.isEmpty_r43_lieEquiv_c41`,
  `Papers.arxiv_2511_12531.isEmpty_r43_lieEquiv_c42`,
  `Papers.arxiv_2511_12531.isEmpty_r43_lieEquiv_c44`

## Source correspondence

* `ArXiv_Version.tex`: Table 3 (`tab-aaCLA`, lines 1096–1120).
-/

public section

namespace Papers.arxiv_2511_12531

open LieAlgebra Module
open scoped TensorProduct

section Dim4DistinctnessHelpers

private lemma charpoly_upperTri3 {K : Type*} [Field K]
    (f : Module.End K (Fin 3 → K))
    (hup : ∀ i j : Fin 3, j < i → f (Pi.single j 1) i = 0) :
    f.charpoly = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (f (Pi.single i 1) i)) := by
  have hM : (LinearMap.toMatrix (Pi.basisFun K (Fin 3))
      (Pi.basisFun K (Fin 3)) f).IsUpperTriangular := by
    intro i j hij
    rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
    exact hup i j hij
  rw [← LinearMap.charpoly_toMatrix (Pi.basisFun K (Fin 3)) (f := f),
    Matrix.charpoly_of_isUpperTriangular _ hM]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]

private lemma hasEigenvalue_upperTri3_iff {K : Type*} [Field K]
    (f : Module.End K (Fin 3 → K))
    (hup : ∀ i j : Fin 3, j < i → f (Pi.single j 1) i = 0) (μ : K) :
    f.HasEigenvalue μ ↔ ∃ i : Fin 3, μ = f (Pi.single i 1) i := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_upperTri3 f hup,
    Polynomial.IsRoot, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

private lemma hasEigenvalue_baseChange_fin3_iff
    (D : Module.End ℝ (Fin 3 → ℝ)) (Dℂ : Module.End ℂ (Fin 3 → ℂ))
    (hcompat : ∀ i j : Fin 3, Dℂ (Pi.single i 1) j = ((D (Pi.single i 1) j : ℝ) : ℂ))
    (μ : ℂ) :
    Module.End.HasEigenvalue (D.baseChange ℂ) μ ↔ Dℂ.HasEigenvalue μ := by
  let b := Pi.basisFun ℝ (Fin 3)
  let bC := b.baseChange ℂ
  let e : (ℂ ⊗[ℝ] (Fin 3 → ℝ)) ≃ₗ[ℂ] (Fin 3 → ℂ) := bC.equivFun
  have he_symm (j : Fin 3) : e.symm (Pi.single j 1) = (1 : ℂ) ⊗ₜ[ℝ] (Pi.single j 1) := by
    apply e.injective
    rw [e.apply_symm_apply]
    ext i
    simp [e, bC, b, Module.Basis.equivFun_apply, Module.Basis.baseChange_repr_tmul,
      Pi.basisFun_repr, Pi.single_apply, eq_comm]
  have hconj : e.conj (D.baseChange ℂ) = Dℂ := by
    apply (Pi.basisFun ℂ (Fin 3)).ext
    intro j
    rw [Pi.basisFun_apply]
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      he_symm, LinearMap.baseChange_tmul]
    ext i
    simp only [e, Module.Basis.equivFun_apply, bC, Module.Basis.baseChange_repr_tmul,
      b, Pi.basisFun_repr, Complex.real_smul, mul_one]
    exact (hcompat j i).symm
  rw [← hconj, Module.End.hasEigenvalue_iff_isRoot_charpoly,
    Module.End.hasEigenvalue_iff_isRoot_charpoly, LinearEquiv.charpoly_conj]

end Dim4DistinctnessHelpers

section Dim4Distinctness

private lemma c41Op_ne_zero' {K : Type*} [Field K] (a b : K) : c41Op a b ≠ 0 :=
  fun h0 ↦ one_ne_zero (α := K) (by simpa using congrFun (LinearMap.congr_fun h0 ![1, 0, 0]) 0)

private lemma c42Op_ne_zero' {K : Type*} [Field K] (a : K) : c42Op a ≠ 0 :=
  fun h0 ↦ one_ne_zero (α := K) (by simpa using congrFun (LinearMap.congr_fun h0 ![1, 0, 0]) 0)

private lemma c44Op_ne_zero' {K : Type*} [Field K] : c44Op K ≠ 0 :=
  fun h0 ↦ one_ne_zero (α := K) (by simpa using congrFun (LinearMap.congr_fun h0 ![1, 0, 0]) 0)

private lemma r43Op_ne_zero' (a b : ℝ) : r43Op a b ≠ 0 :=
  fun h0 ↦ one_ne_zero (α := ℝ) (by simpa using congrFun (LinearMap.congr_fun h0 ![0, 0, 1]) 1)

private lemma c41Op_genEigenspace_two_eq_one {K : Type*} [Field K] (a b μ : K) :
    (c41Op a b).genEigenspace μ 2 = (c41Op a b).genEigenspace μ 1 := by
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl,
    show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl,
    Module.End.genEigenspace_nat, Module.End.genEigenspace_nat]
  ext v
  simp only [LinearMap.mem_ker, pow_two, pow_one, mul_apply_eq_comp]
  refine ⟨fun hv ↦ ?_, fun hv ↦ by rw [hv, map_zero]⟩
  have hstep (r x : K) (hr : (r - μ) ^ 2 * x = 0) : (r - μ) * x = 0 := by
    rcases mul_eq_zero.mp hr with h | h
    · rw [sq_eq_zero_iff.mp h, zero_mul]
    · rw [h, mul_zero]
  have hv0 : (1 - μ) * v 0 = 0 := hstep 1 (v 0) (by
    have h := congrFun hv 0
    simp [Matrix.vecHead, Matrix.vecTail] at h
    linear_combination h)
  have hv1 : (a - μ) * v 1 = 0 := hstep a (v 1) (by
    have h := congrFun hv 1
    simp [Matrix.vecHead, Matrix.vecTail] at h
    linear_combination h)
  have hv2 : (b - μ) * v 2 = 0 := hstep b (v 2) (by
    have h := congrFun hv 2
    simp [Matrix.vecHead, Matrix.vecTail] at h
    linear_combination h)
  ext i; fin_cases i
  · simp; linear_combination hv0
  · simp; linear_combination hv1
  · simp; linear_combination hv2

private lemma c42Op_genEigenspace_finrank_one_lt_two {K : Type*} [Field K] (c : K) :
    Module.finrank K ((c42Op c).genEigenspace c 1) <
      Module.finrank K ((c42Op c).genEigenspace c 2) := by
  by_cases hc : c = 1
  · subst hc
    have hne : (c42Op (1 : K)).genEigenspace 1 1 ≠ ⊤ := by
      intro htop
      have hm : (![0, 0, 1] : Fin 3 → K) ∈ (c42Op (1 : K)).genEigenspace 1 1 :=
        htop ▸ Submodule.mem_top
      rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, Module.End.genEigenspace_nat,
        LinearMap.mem_ker, pow_one] at hm
      have h1 := congrFun hm 1
      simp at h1
    have hlt : Module.finrank K ((c42Op (1 : K)).genEigenspace 1 1) < 3 := by
      have h := Submodule.finrank_lt hne
      simpa using h
    have htop2 : (c42Op (1 : K)).genEigenspace 1 2 = ⊤ := by
      rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, Module.End.genEigenspace_nat, eq_top_iff]
      intro v _; rw [LinearMap.mem_ker, pow_two, mul_apply_eq_comp]
      ext i; fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail]
    rw [htop2, finrank_top, Module.finrank_fin_fun]
    exact hlt
  · have hle1 : Module.finrank K ((c42Op c).genEigenspace c 1) ≤ 1 := by
      have hsub : (c42Op c).genEigenspace c 1 ≤
          Submodule.span K {(![0, 1, 0] : Fin 3 → K)} := by
        intro v hv
        rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, Module.End.genEigenspace_nat,
          LinearMap.mem_ker, pow_one] at hv
        have hv0 : v 0 = 0 := (mul_eq_zero.mp (by
          have h := congrFun hv 0; simp at h; linear_combination h)).resolve_left
          (sub_ne_zero.mpr (Ne.symm hc))
        have hv2 : v 2 = 0 := by simpa using congrFun hv 1
        rw [Submodule.mem_span_singleton]
        exact ⟨v 1, by ext i; fin_cases i <;> simp [hv0, hv2]⟩
      exact (Submodule.finrank_mono hsub).trans (finrank_span_le_card _)
    let S : Submodule K (Fin 3 → K) := Submodule.span K {(![0, 1, 0] : Fin 3 → K), ![0, 0, 1]}
    have hSle : S ≤ (c42Op c).genEigenspace c 2 := by
      rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, Module.End.genEigenspace_nat, Submodule.span_le]
      rintro _ (rfl | rfl)
      · rw [SetLike.mem_coe, LinearMap.mem_ker, pow_two, mul_apply_eq_comp]
        ext i; fin_cases i <;> simp
      · rw [SetLike.mem_coe, LinearMap.mem_ker, pow_two, mul_apply_eq_comp]
        ext i; fin_cases i <;> simp
    have hl : LinearIndependent K ![(![0, 1, 0] : Fin 3 → K), ![0, 0, 1]] := by
      rw [Fintype.linearIndependent_iff]
      intro d hd i; fin_cases i
      · simpa [Fin.sum_univ_two] using congrFun hd 1
      · simpa [Fin.sum_univ_two] using congrFun hd 2
    have hSdim : Module.finrank K S = 2 := by
      have hsr : Set.range ![(![0, 1, 0] : Fin 3 → K), ![0, 0, 1]] =
          {(![0, 1, 0] : Fin 3 → K), ![0, 0, 1]} := by
        ext x; simp; tauto
      exact (congrArg (fun t : Set (Fin 3 → K) ↦
          Module.finrank K (Submodule.span K t)) hsr.symm).trans
        ((finrank_span_eq_card hl).trans (Fintype.card_fin 2))
    have hge2 : 2 ≤ Module.finrank K ((c42Op c).genEigenspace c 2) :=
      hSdim ▸ Submodule.finrank_mono hSle
    omega

/-- **Table 3 (`C41` vs `C42`)**: no `C41 a b` is isomorphic to `C42 c` over any field `K`. -/
theorem isEmpty_c41_lieEquiv_c42 {K : Type*} [Field K] (a b c : K) :
    IsEmpty (C41 a b ≃ₗ⁅K⁆ C42 c) := by
  refine ⟨fun ψ ↦ ?_⟩
  have hps := (lieEquiv_almostAbelianLie_iff_propSimilar
    (c41Op_ne_zero' a b) (c42Op_ne_zero' c)).mp ⟨ψ⟩
  rw [propSimilar_def] at hps
  rcases hps with ⟨α, Φ, hsim⟩
  have h1 := propSimilar_genEigenspace_finrank_eq hsim c 1
  have h2 := propSimilar_genEigenspace_finrank_eq hsim c 2
  have hlt := c42Op_genEigenspace_finrank_one_lt_two c
  rw [← h1, ← h2, c41Op_genEigenspace_two_eq_one] at hlt
  exact lt_irrefl _ hlt

private lemma c44Op_genEigenspace_one_one_lt_two {K : Type*} [Field K] :
    Module.finrank K ((c44Op K).genEigenspace 1 1) <
      Module.finrank K ((c44Op K).genEigenspace 1 2) := by
  have hle1 : Module.finrank K ((c44Op K).genEigenspace 1 1) ≤ 1 := by
    have hsub : (c44Op K).genEigenspace 1 1 ≤
        Submodule.span K {(![1, 0, 0] : Fin 3 → K)} := by
      intro v hv
      rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, Module.End.genEigenspace_nat,
        LinearMap.mem_ker, pow_one] at hv
      have hv1 : v 1 = 0 := by simpa using congrFun hv 0
      have hv2 : v 2 = 0 := by simpa using congrFun hv 1
      rw [Submodule.mem_span_singleton]
      exact ⟨v 0, by ext i; fin_cases i <;> simp [hv1, hv2]⟩
    exact (Submodule.finrank_mono hsub).trans (finrank_span_le_card _)
  let S : Submodule K (Fin 3 → K) := Submodule.span K {(![1, 0, 0] : Fin 3 → K), ![0, 1, 0]}
  have hSle : S ≤ (c44Op K).genEigenspace 1 2 := by
    rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, Module.End.genEigenspace_nat, Submodule.span_le]
    rintro _ (rfl | rfl)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, pow_two, mul_apply_eq_comp]
      ext i; fin_cases i <;> simp
    · rw [SetLike.mem_coe, LinearMap.mem_ker, pow_two, mul_apply_eq_comp]
      ext i; fin_cases i <;> simp
  have hl : LinearIndependent K ![(![1, 0, 0] : Fin 3 → K), ![0, 1, 0]] := by
    rw [Fintype.linearIndependent_iff]
    intro d hd i; fin_cases i
    · simpa [Fin.sum_univ_two] using congrFun hd 0
    · simpa [Fin.sum_univ_two] using congrFun hd 1
  have hSdim : Module.finrank K S = 2 := by
    have hsr : Set.range ![(![1, 0, 0] : Fin 3 → K), ![0, 1, 0]] =
        {(![1, 0, 0] : Fin 3 → K), ![0, 1, 0]} := by
      ext x; simp; tauto
    exact (congrArg (fun t : Set (Fin 3 → K) ↦
        Module.finrank K (Submodule.span K t)) hsr.symm).trans
      ((finrank_span_eq_card hl).trans (Fintype.card_fin 2))
  have hge2 : 2 ≤ Module.finrank K ((c44Op K).genEigenspace 1 2) :=
    hSdim ▸ Submodule.finrank_mono hSle
  omega

/-- **Table 3 (`C41` vs `C44`)**: no `C41 a b` is isomorphic to `C44 K` over any field `K`. -/
theorem isEmpty_c41_lieEquiv_c44 {K : Type*} [Field K] (a b : K) :
    IsEmpty (C41 a b ≃ₗ⁅K⁆ C44 K) := by
  refine ⟨fun ψ ↦ ?_⟩
  have hps := (lieEquiv_almostAbelianLie_iff_propSimilar
    (c41Op_ne_zero' a b) c44Op_ne_zero').mp ⟨ψ⟩
  rw [propSimilar_def] at hps
  rcases hps with ⟨α, Φ, hsim⟩
  have h1 := propSimilar_genEigenspace_finrank_eq hsim 1 1
  have h2 := propSimilar_genEigenspace_finrank_eq hsim 1 2
  have hlt := c44Op_genEigenspace_one_one_lt_two (K := K)
  rw [← h1, ← h2, c41Op_genEigenspace_two_eq_one] at hlt
  exact lt_irrefl _ hlt

private lemma c42Op_genEigenspace_three_eq_two {K : Type*} [Field K] (a μ : K) :
    (c42Op a).genEigenspace μ 3 = (c42Op a).genEigenspace μ 2 := by
  rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl,
    show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl,
    Module.End.genEigenspace_nat, Module.End.genEigenspace_nat]
  ext v
  simp only [LinearMap.mem_ker, pow_three, pow_two, mul_apply_eq_comp]
  refine ⟨fun hv ↦ ?_, fun hv ↦ by rw [hv, map_zero]⟩
  let T := c42Op a - μ • (1 : Module.End K (Fin 3 → K))
  change T (T (T v)) = 0 at hv
  have hT (w : Fin 3 → K) : T w = ![(1 - μ) * w 0, (a - μ) * w 1 + w 2, (a - μ) * w 2] := by
    ext i; fin_cases i <;> simp [T, sub_mul]; ring
  have hT0 (w : Fin 3 → K) : T w 0 = (1 - μ) * w 0 := by simp [hT]
  have hT1 (w : Fin 3 → K) : T w 1 = (a - μ) * w 1 + w 2 := by simp [hT]
  have hT2 (w : Fin 3 → K) : T w 2 = (a - μ) * w 2 := by simp [hT]
  have h0 : (1 - μ) ^ 3 * v 0 = 0 := by
    have hz : T (T (T v)) 0 = (0 : K) := congrFun hv 0
    rw [hT0, hT0, hT0] at hz
    linear_combination hz
  have hv0 : (1 - μ) * v 0 = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · rw [eq_zero_of_pow_eq_zero h, zero_mul]
    · rw [h, mul_zero]
  have h2 : (a - μ) ^ 3 * v 2 = 0 := by
    have hz : T (T (T v)) 2 = (0 : K) := congrFun hv 2
    rw [hT2, hT2, hT2] at hz
    linear_combination hz
  have hv2 : (a - μ) * v 2 = 0 := by
    rcases mul_eq_zero.mp h2 with h | h
    · rw [eq_zero_of_pow_eq_zero h, zero_mul]
    · rw [h, mul_zero]
  have h1 : (a - μ) ^ 2 * ((a - μ) * v 1 + v 2) = 0 := by
    have hz : T (T (T v)) 1 = (0 : K) := congrFun hv 1
    rw [hT1, hT1, hT2, hT1, hT2, hT2] at hz
    linear_combination hz - 2 * (a - μ) * hv2
  change T (T v) = 0
  by_cases ha : a - μ = 0
  · ext i; fin_cases i
    · simp [hT, hv0]
    · simp [hT, ha]
    · simp [hT, ha]
  · have hv2_zero : v 2 = 0 := (mul_eq_zero.mp hv2).resolve_left ha
    have hv1_zero : v 1 = 0 := by
      have ha2 : (a - μ) ^ 2 ≠ 0 := pow_ne_zero 2 ha
      have hz := (mul_eq_zero.mp h1).resolve_left ha2
      rw [hv2_zero, add_zero] at hz
      exact (mul_eq_zero.mp hz).resolve_left ha
    ext i; fin_cases i
    · simp [hT, hv0]
    · simp [hT, hv1_zero, hv2_zero]
    · simp [hT, hv2_zero]

/-- **Table 3 (`C42` vs `C44`)**: no `C42 a` is isomorphic to `C44 K` over any field `K`. -/
theorem isEmpty_c42_lieEquiv_c44 {K : Type*} [Field K] (a : K) :
    IsEmpty (C42 a ≃ₗ⁅K⁆ C44 K) := by
  refine ⟨fun ψ ↦ ?_⟩
  have hps := (lieEquiv_almostAbelianLie_iff_propSimilar
    (c42Op_ne_zero' a) c44Op_ne_zero').mp ⟨ψ⟩
  rw [propSimilar_def] at hps
  rcases hps with ⟨α, Φ, hsim⟩
  have h2 := propSimilar_genEigenspace_finrank_eq hsim 1 2
  have h3 := propSimilar_genEigenspace_finrank_eq hsim 1 3
  have hne2 : (c44Op K).genEigenspace 1 2 ≠ ⊤ := by
    intro htop
    have hm : (![0, 0, 1] : Fin 3 → K) ∈ (c44Op K).genEigenspace 1 2 :=
      htop ▸ Submodule.mem_top
    rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, Module.End.genEigenspace_nat,
      LinearMap.mem_ker, pow_two, mul_apply_eq_comp] at hm
    have h0 := congrFun hm 0
    simp [Matrix.vecHead, Matrix.vecTail] at h0
  have htop3 : (c44Op K).genEigenspace 1 3 = ⊤ := by
    rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, Module.End.genEigenspace_nat, eq_top_iff]
    intro v _
    rw [LinearMap.mem_ker, pow_three, mul_apply_eq_comp, mul_apply_eq_comp]
    ext i; fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail]
  have hlt : Module.finrank K ((c44Op K).genEigenspace 1 2) <
      Module.finrank K ((c44Op K).genEigenspace 1 3) := by
    rw [htop3, finrank_top]
    exact Submodule.finrank_lt hne2
  rw [← h2, ← h3, c42Op_genEigenspace_three_eq_two] at hlt
  exact lt_irrefl _ hlt

private lemma isEmpty_r43_lieEquiv_of_realEigenvalues (a b : ℝ)
    (D : Module.End ℝ (Fin 3 → ℝ)) (hD0 : D ≠ 0) (Dℂ : Module.End ℂ (Fin 3 → ℂ))
    (hcompat : ∀ i j : Fin 3, Dℂ (Pi.single i 1) j = ((D (Pi.single i 1) j : ℝ) : ℂ))
    (hreal : ∀ μ : ℂ, Dℂ.HasEigenvalue μ → μ.im = 0) :
    IsEmpty (R43 a b ≃ₗ⁅ℝ⁆ almostAbelianLie D) := by
  refine ⟨fun ψ ↦ ?_⟩
  have hps := (lieEquiv_almostAbelianLie_iff_propSimilar (r43Op_ne_zero' a b) hD0).mp ⟨ψ⟩
  rw [propSimilar_def] at hps
  rcases hps with ⟨α, Φ, hsim⟩
  let r43C : Module.End ℂ (Fin 3 → ℂ) :=
    { toFun := fun v ↦ ![(a : ℂ) * v 0, (b : ℂ) * v 1 + v 2, -v 1 + (b : ℂ) * v 2]
      map_add' := fun v w ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp [smul_eq_mul] <;> ring }
  have hr43_det (μ : ℂ) :
      (Matrix.scalar (Fin 3) μ -
        LinearMap.toMatrix (Pi.basisFun ℂ (Fin 3)) (Pi.basisFun ℂ (Fin 3)) r43C).det =
        (μ - a) * ((μ - ((b : ℂ) + Complex.I)) * (μ - ((b : ℂ) - Complex.I))) := by
    have hdet :
        (Matrix.scalar (Fin 3) μ -
          LinearMap.toMatrix (Pi.basisFun ℂ (Fin 3)) (Pi.basisFun ℂ (Fin 3)) r43C).det =
          (μ - (a : ℂ)) * ((μ - (b : ℂ)) * (μ - (b : ℂ)) + 1) := by
      rw [Matrix.det_fin_three]
      simp [Matrix.scalar_apply, r43C]
      ring
    rw [hdet]
    calc (μ - (a : ℂ)) * ((μ - (b : ℂ)) * (μ - (b : ℂ)) + 1)
        = (μ - (a : ℂ)) * ((μ - (b : ℂ)) ^ 2 + 1) := by ring
      _ = (μ - (a : ℂ)) * ((μ - (b : ℂ)) ^ 2 - Complex.I ^ 2) := by rw [Complex.I_sq]; ring
      _ = _ := by ring
  have hr43_eig : r43C.HasEigenvalue ((b : ℂ) + Complex.I) := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,
      ← LinearMap.charpoly_toMatrix (Pi.basisFun ℂ (Fin 3)) (f := r43C), Polynomial.IsRoot,
      Matrix.eval_charpoly, hr43_det]
    simp
  have hr43_bc :
      Module.End.HasEigenvalue ((r43Op a b).baseChange ℂ) ((b : ℂ) + Complex.I) := by
    rw [hasEigenvalue_baseChange_fin3_iff (r43Op a b) r43C
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [r43C])]
    exact hr43_eig
  have hD_bc := (propSimilar_eigenvalue_scaling (L := ℂ) hsim ((b : ℂ) + Complex.I)).mp hr43_bc
  rw [hasEigenvalue_baseChange_fin3_iff D Dℂ hcompat] at hD_bc
  have him := hreal _ hD_bc
  have him' : (α.1)⁻¹ * 1 = 0 := by
    simp [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re] at him
  exact (inv_ne_zero α.ne_zero) (by simp at him')

private lemma isEmpty_r43_lieEquiv_of_upperTri (a b : ℝ)
    (D : Module.End ℝ (Fin 3 → ℝ)) (hD0 : D ≠ 0) (Dℂ : Module.End ℂ (Fin 3 → ℂ))
    (hcompat : ∀ i j : Fin 3, Dℂ (Pi.single i 1) j = ((D (Pi.single i 1) j : ℝ) : ℂ))
    (hup : ∀ i j : Fin 3, j < i → Dℂ (Pi.single j 1) i = 0)
    (hdiag : ∀ i : Fin 3, (Dℂ (Pi.single i 1) i).im = 0) :
    IsEmpty (R43 a b ≃ₗ⁅ℝ⁆ almostAbelianLie D) :=
  isEmpty_r43_lieEquiv_of_realEigenvalues a b D hD0 Dℂ hcompat fun μ hμ ↦ by
    rw [hasEigenvalue_upperTri3_iff Dℂ hup] at hμ
    rcases hμ with ⟨i, rfl⟩
    exact hdiag i

/-- **Table 3 (`R43` vs `C41`)**: no real `R43 a b` is isomorphic to `C41 c d`. -/
theorem isEmpty_r43_lieEquiv_c41 (a b c d : ℝ) : IsEmpty (R43 a b ≃ₗ⁅ℝ⁆ C41 c d) :=
  isEmpty_r43_lieEquiv_of_upperTri a b (c41Op c d) (c41Op_ne_zero' c d) (c41Op (c : ℂ) (d : ℂ))
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    (fun i ↦ by fin_cases i <;> simp)

/-- **Table 3 (`R43` vs `C42`)**: no real `R43 a b` is isomorphic to `C42 c`. -/
theorem isEmpty_r43_lieEquiv_c42 (a b c : ℝ) : IsEmpty (R43 a b ≃ₗ⁅ℝ⁆ C42 c) :=
  isEmpty_r43_lieEquiv_of_upperTri a b (c42Op c) (c42Op_ne_zero' c) (c42Op (c : ℂ))
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    (fun i ↦ by fin_cases i <;> simp)

/-- **Table 3 (`R43` vs `C44`)**: no real `R43 a b` is isomorphic to `C44 ℝ`. -/
theorem isEmpty_r43_lieEquiv_c44 (a b : ℝ) : IsEmpty (R43 a b ≃ₗ⁅ℝ⁆ C44 ℝ) :=
  isEmpty_r43_lieEquiv_of_upperTri a b (c44Op ℝ) c44Op_ne_zero' (c44Op ℂ)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    (fun i ↦ by fin_cases i <;> simp)

end Dim4Distinctness

end Papers.arxiv_2511_12531
