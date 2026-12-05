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
public import Papers.arxiv_2511_12531.AlmostAbelianDim4Split

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.StdBasis
import TauCeti.FieldTheory.IsAlgClosed.OddDegreeRoot

/-!
# Dimension-4 Real Classification Exhaustiveness (`arXiv:2511.12531`, Table 3)

This module completes the exhaustiveness of the Table 3 (`tab-aaCLA`) classification over `ℝ` in
dimension 4, combining the split-cubic classification (`exists_propSimilar_dim3_of_split_cubic` from
`AlmostAbelianDim4Split`) with the real irreducible-quadratic rotation case (`R43`):

* `exists_propSimilar_dim3_real`: every `D ∈ GL0 ℝ (Fin 3 → ℝ)` is proportionally similar to
  `c41Op a b`, `c42Op a`, `r43Op a b`, or `c44Op ℝ` with the Table 3 parameter exclusions.
* `exists_lieEquiv_dim4_real`: every 4-dimensional real cocomplete almost abelian Lie algebra is
  isomorphic to `C41 a b`, `C42 a`, `R43 a b`, or `C44 ℝ`.

## Main declarations

* `Papers.arxiv_2511_12531.exists_propSimilar_dim3_real`,
  `Papers.arxiv_2511_12531.exists_lieEquiv_dim4_real`

## Source correspondence

* `ArXiv_Version.tex`: Table 3 (`tab-aaCLA`, lines 1096–1120).
-/

public section

namespace Papers.arxiv_2511_12531

open LieAlgebra Module
open scoped TensorProduct

section Dim4RealHelpers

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

private lemma hasEigenvalue_baseChange_real {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (D : Module.End ℝ V) {μ : ℝ} (hμ : D.HasEigenvalue μ) :
    Module.End.HasEigenvalue (D.baseChange ℂ) (μ : ℂ) := by
  obtain ⟨v, hvmem, hv0⟩ := hμ.exists_hasEigenvector
  have hv : D v = μ • v := Module.End.mem_eigenspace_iff.mp hvmem
  let hb := Module.finBasis ℝ V
  let hbc := hb.baseChange ℂ
  have htmul0 : (1 : ℂ) ⊗ₜ[ℝ] v ≠ 0 := by
    intro h0
    apply hv0
    apply hb.ext_elem
    intro i
    have hi : hbc.repr ((1 : ℂ) ⊗ₜ[ℝ] v) i = 0 := by rw [h0, map_zero, Finsupp.zero_apply]
    simp only [hbc, Module.Basis.baseChange_repr_tmul, mul_one, Algebra.smul_def] at hi
    rw [map_zero]
    exact (RingHom.injective (algebraMap ℝ ℂ)) (by simpa using hi)
  refine Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr ?_, htmul0⟩
  rw [LinearMap.baseChange_tmul, hv, TensorProduct.tmul_smul]
  exact (algebraMap_smul ℂ μ ((1 : ℂ) ⊗ₜ[ℝ] v)).symm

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

end Dim4RealHelpers

section Dim4RealExhaustiveness

private lemma dim3_rot2_linearIndependent {W : Type*} [AddCommGroup W] [Module ℝ W]
    (T : Module.End ℝ W) (β : ℝ) (hβ : β ≠ 0) (v₁ v₂ : W) (hv₁0 : v₁ ≠ 0)
    (hw₀_step : T v₁ = (-β) • v₂) (hw₁_step : T v₂ = β • v₁) :
    LinearIndependent ℝ ![v₁, v₂] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc' : c 0 • v₁ + c 1 • v₂ = 0 := by simpa [Fin.sum_univ_two] using hc
  have hTc : T (c 0 • v₁ + c 1 • v₂) = 0 := by rw [hc', map_zero]
  rw [map_add T, map_smul T (c 0) v₁, map_smul T (c 1) v₂, hw₀_step, hw₁_step,
    smul_smul, smul_smul] at hTc
  have hcomb : (β * c 0) • (c 0 • v₁ + c 1 • v₂) +
      c 1 • ((c 0 * (-β)) • v₂ + (c 1 * β) • v₁) = 0 := by
    rw [hc', hTc, smul_zero, smul_zero, add_zero]
  have hscal : (β * (c 0 ^ 2 + c 1 ^ 2)) • v₁ = 0 := by
    calc (β * (c 0 ^ 2 + c 1 ^ 2)) • v₁
        = (β * c 0) • (c 0 • v₁ + c 1 • v₂) +
            c 1 • ((c 0 * (-β)) • v₂ + (c 1 * β) • v₁) := by
            rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
            have h1 : β * c 0 * c 1 + c 1 * (c 0 * (-β)) = 0 := by ring
            have h2 : β * c 0 * c 0 + c 1 * (c 1 * β) = β * (c 0 ^ 2 + c 1 ^ 2) := by ring
            rw [add_comm ((c 1 * (c 0 * (-β))) • v₂), add_add_add_comm, ← add_smul, ← add_smul,
              h2, h1, zero_smul, add_zero]
      _ = 0 := hcomb
  rcases smul_eq_zero.mp hscal with hcoeff | h0
  · have hsum0 : c 0 ^ 2 + c 1 ^ 2 = 0 := (mul_eq_zero.mp hcoeff).resolve_left hβ
    have hc0 : c 0 = 0 := by nlinarith
    have hc1 : c 1 = 0 := by nlinarith
    intro i; fin_cases i
    · exact hc0
    · exact hc1
  · exact absurd h0 hv₁0

private lemma dim3_real_irred_quadratic {D : Module.End ℝ (Fin 3 → ℝ)}
    (hD : D ∈ GL0 ℝ (Fin 3 → ℝ)) {μ₀ : ℝ} {q : Polynomial ℝ}
    (hqmul : D.charpoly = (Polynomial.X - Polynomial.C μ₀) * q)
    (hm : q.Monic) (hd : q.natDegree = 2) (hno : ∀ t : ℝ, ¬ q.IsRoot t) :
    ∃ a b : ℝ, a ≠ 0 ∧ b ≠ 0 ∧ PropSimilar D (r43Op a b) := by
  have hμ₀ : D.HasEigenvalue μ₀ :=
    (D.hasEigenvalue_iff_isRoot_charpoly μ₀).mpr (by simp [Polynomial.IsRoot, hqmul])
  have hq : q = Polynomial.X ^ 2 + Polynomial.C (q.coeff 1) * Polynomial.X +
      Polynomial.C (q.coeff 0) := by
    ext n
    rcases n with _ | _ | _ | k
    · simp [Polynomial.coeff_X_pow]
    · simp [Polynomial.coeff_X_pow]
    · have hl : q.leadingCoeff = 1 := hm.leadingCoeff
      rw [Polynomial.leadingCoeff, hd] at hl
      simp [Polynomial.coeff_X_pow, hl]
    · have hlt : q.natDegree < k + 3 := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
      have hdeg1 : (Polynomial.C (q.coeff 1) * Polynomial.X).natDegree ≤ 1 := by
        calc (Polynomial.C (q.coeff 1) * Polynomial.X).natDegree
            ≤ (Polynomial.C (q.coeff 1)).natDegree + Polynomial.X.natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 0 + 1 := by simp
      rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : _ < k + 3),
        Polynomial.coeff_C_of_ne_zero (by omega)]
      simp [show k + 3 ≠ 2 by omega]
  set b := -(q.coeff 1) / 2
  set β := Real.sqrt (q.coeff 0 - (q.coeff 1) ^ 2 / 4)
  have hpos : 0 < q.coeff 0 - (q.coeff 1) ^ 2 / 4 := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · apply hno b; rw [Polynomial.IsRoot, hq]; simp [b]; linarith
    · let s := Real.sqrt (-((q.coeff 0) - (q.coeff 1) ^ 2 / 4))
      have hs2 : s ^ 2 = -((q.coeff 0) - (q.coeff 1) ^ 2 / 4) := Real.sq_sqrt (by linarith)
      apply hno (b + s); rw [Polynomial.IsRoot, hq]; simp [b]; linear_combination hs2
  have hβ0 : β ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hβ2 : β ^ 2 = q.coeff 0 - (q.coeff 1) ^ 2 / 4 := Real.sq_sqrt hpos.le
  have hqsq : q = (Polynomial.X - Polynomial.C b) ^ 2 + Polynomial.C (β ^ 2) := by
    rw [hq]
    have hc1 : Polynomial.C (q.coeff 1) = Polynomial.C (-2 * b) := by congr 1; simp [b]; ring
    have hc0 : Polynomial.C (q.coeff 0) = Polynomial.C (b ^ 2 + β ^ 2) := by
      congr 1; simp only [b, hβ2]; ring
    rw [hc1, hc0, map_mul, map_neg, map_ofNat, map_add, map_pow]
    ring
  let T₀ := D - μ₀ • (1 : Module.End ℝ (Fin 3 → ℝ))
  let Aq := Polynomial.aeval D q
  let W₀ := LinearMap.ker T₀
  let W₁ := LinearMap.ker Aq
  have hsq : ∀ p : Polynomial ℝ, Polynomial.aeval D (p ^ 2) = (Polynomial.aeval D p) ^ 2 :=
    fun p ↦ map_pow _ p 2
  have hAq_sq : Aq = (D - b • (1 : Module.End ℝ (Fin 3 → ℝ))) ^ 2 + β ^ 2 • 1 := by
    dsimp only [Aq]
    rw [hqsq, Polynomial.aeval_add, hsq, Polynomial.aeval_sub, Polynomial.aeval_X,
      Polynomial.aeval_C, Polynomial.aeval_C]
    simp only [Algebra.algebraMap_eq_smul_one]
  have hch : T₀ * Aq = 0 := by
    have ha := LinearMap.aeval_self_charpoly D
    rw [hqmul] at ha
    simpa [T₀, Aq, Polynomial.aeval_mul, Polynomial.aeval_sub, Polynomial.aeval_X,
      Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one] using ha
  have hcomm : Aq * T₀ = 0 := by
    have ha := LinearMap.aeval_self_charpoly D
    rw [hqmul, mul_comm] at ha
    simpa [T₀, Aq, Polynomial.aeval_mul, Polynomial.aeval_sub, Polynomial.aeval_X,
      Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one] using ha
  let Q := D + (μ₀ + q.coeff 1) • (1 : Module.End ℝ (Fin 3 → ℝ))
  let d : ℝ := q.eval μ₀
  have hd0 : d ≠ 0 := hno μ₀
  have hbez : Aq - Q * T₀ = d • (1 : Module.End ℝ (Fin 3 → ℝ)) := by
    have hd_eq : d = μ₀ ^ 2 + q.coeff 1 * μ₀ + q.coeff 0 := by
      dsimp only [d]; conv_lhs => rw [hq]
      simp [pow_two]
    have hpoly : q - (Polynomial.X + Polynomial.C (μ₀ + q.coeff 1)) *
        (Polynomial.X - Polynomial.C μ₀) = Polynomial.C d := by
      nth_rw 1 [hq]
      rw [hd_eq]
      simp only [map_add, map_mul, map_pow]
      ring
    have ha := congrArg (Polynomial.aeval D) hpoly
    simp only [Polynomial.aeval_sub, Polynomial.aeval_mul, Polynomial.aeval_add,
      Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one] at ha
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
    let u := d⁻¹ • (Aq v)
    let w := -(d⁻¹ • (Q (T₀ v)))
    have hu : u ∈ W₀ := by
      dsimp only [W₀]
      rw [LinearMap.mem_ker, map_smul, ← mul_apply_eq_comp, hch, LinearMap.zero_apply, smul_zero]
    have hw : w ∈ W₁ := by
      dsimp only [W₁]
      rw [LinearMap.mem_ker, map_neg, map_smul]
      have hcommQ : Aq * Q = Q * Aq := by
        have hpoly : q * (Polynomial.X + Polynomial.C (μ₀ + q.coeff 1)) =
            (Polynomial.X + Polynomial.C (μ₀ + q.coeff 1)) * q := mul_comm _ _
        have ha := congrArg (Polynomial.aeval D) hpoly
        simp only [Polynomial.aeval_mul, Polynomial.aeval_add, Polynomial.aeval_X,
          Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one] at ha
        exact ha
      have hc : Aq (Q (T₀ v)) = (Aq * Q) (T₀ v) := rfl
      rw [hc, hcommQ, mul_apply_eq_comp, ← mul_apply_eq_comp Aq T₀ v, hcomm,
        LinearMap.zero_apply, map_zero, smul_zero, neg_zero]
    have hsum_uw : u + w = v := by
      have hv := LinearMap.congr_fun hbez v
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
        one_apply_eq_self] at hv
      have hs : d⁻¹ • (Aq v - Q (T₀ v)) = v := by
        rw [hv, smul_smul, inv_mul_cancel₀ hd0, one_smul]
      simpa [u, w, smul_sub, sub_eq_add_neg] using hs
    rw [← hsum_uw]
    exact Submodule.add_mem_sup hu hw
  have hdims : Module.finrank ℝ W₀ + Module.finrank ℝ W₁ = 3 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq W₀ W₁
    rw [hsup, hinf, finrank_top, finrank_bot, Module.finrank_fin_fun, add_zero] at h
    exact h.symm
  obtain ⟨v₀, hv₀mem, hv₀0⟩ := hμ₀.exists_hasEigenvector
  have hv₀W : v₀ ∈ W₀ :=
    LinearMap.mem_ker.mpr (sub_eq_zero.mpr (Module.End.mem_eigenspace_iff.mp hv₀mem))
  have hDv₀ : D v₀ = μ₀ • v₀ := Module.End.mem_eigenspace_iff.mp hv₀mem
  have hW₀_pos : 0 < Module.finrank ℝ W₀ :=
    Module.finrank_pos_iff.mpr ⟨⟨v₀, hv₀W⟩, ⟨0, Submodule.zero_mem _⟩,
      fun h ↦ hv₀0 (congrArg Subtype.val h)⟩
  have hW₁_ne_zero : Module.finrank ℝ W₁ ≠ 0 := by
    intro h0
    have hbot : W₁ = ⊥ := Submodule.finrank_eq_zero.mp h0
    rw [hbot, sup_bot_eq] at hsup
    have hD_sc : D = μ₀ • (1 : Module.End ℝ (Fin 3 → ℝ)) := by
      refine LinearMap.ext fun v ↦ ?_
      have hm : v ∈ W₀ := hsup ▸ (Submodule.mem_top : v ∈ (⊤ : Submodule ℝ (Fin 3 → ℝ)))
      exact sub_eq_zero.mp (LinearMap.mem_ker.mp hm)
    have hcp_sc : D.charpoly = (Polynomial.X - Polynomial.C μ₀) ^ 3 := by
      rw [hD_sc, charpoly_upperTri3 _ (fun i j hij ↦ by
        simp [Pi.single_eq_of_ne (Fin.ne_of_gt hij)]), Fin.prod_univ_three]
      simp only [LinearMap.smul_apply, one_apply_eq_self, Pi.smul_apply, Pi.single_eq_same,
        smul_eq_mul, mul_one]
      ring
    have hq_eq : q = (Polynomial.X - Polynomial.C μ₀) ^ 2 := by
      have heq := hqmul.symm.trans hcp_sc
      rw [pow_succ'] at heq
      exact mul_left_cancel₀ (Polynomial.monic_X_sub_C μ₀).ne_zero heq
    exact hno μ₀ (by simp [Polynomial.IsRoot, hq_eq])
  have hW₁_ne_one : Module.finrank ℝ W₁ ≠ 1 := by
    intro h1
    obtain ⟨w, hw0, hw_span⟩ := finrank_eq_one_iff'.mp h1
    have hDw_mem : D w.1 ∈ W₁ := by
      dsimp only [W₁]
      rw [LinearMap.mem_ker]
      have hcommD : Aq * D = D * Aq := by
        have hpoly : q * Polynomial.X = Polynomial.X * q := mul_comm _ _
        have ha := congrArg (Polynomial.aeval D) hpoly
        simpa [Aq, Polynomial.aeval_mul, Polynomial.aeval_X] using ha
      change (Aq * D) w.1 = 0
      rw [hcommD, mul_apply_eq_comp, LinearMap.mem_ker.mp w.2, map_zero]
    obtain ⟨lam, hlam⟩ := hw_span ⟨D w.1, hDw_mem⟩
    have hDw : D w.1 = lam • w.1 := by simpa using congrArg Subtype.val hlam.symm
    have haev_lam : Aq w.1 = (q.eval lam) • w.1 := by
      have hAq1 : (D - b • (1 : Module.End ℝ (Fin 3 → ℝ))) w.1 = (lam - b) • w.1 := by
        simp [hDw, sub_smul]
      have hAq2 : ((D - b • (1 : Module.End ℝ (Fin 3 → ℝ))) ^ 2) w.1 =
          ((lam - b) ^ 2) • w.1 := by
        rw [pow_two, mul_apply_eq_comp, hAq1, map_smul, hAq1, smul_smul]
        congr 1; ring
      rw [hAq_sq]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, hAq2, ← add_smul]
      congr 1
      rw [hqsq]
      simp [pow_two]
    have h0 : (q.eval lam) • w.1 = 0 := by rw [← haev_lam, LinearMap.mem_ker.mp w.2]
    have hw10 : w.1 ≠ 0 := fun h ↦ hw0 (Subtype.ext h)
    exact hno lam ((smul_eq_zero.mp h0).resolve_right hw10)
  have hW₁_ge2 : 2 ≤ Module.finrank ℝ W₁ := by omega
  have hW₁_pos : 0 < Module.finrank ℝ W₁ := by omega
  have _ : Nontrivial ↥W₁ := Module.finrank_pos_iff.mp hW₁_pos
  obtain ⟨⟨v₁, hv₁W⟩, hv₁sub0⟩ := exists_ne (0 : ↥W₁)
  have hv₁0 : v₁ ≠ 0 := fun h ↦ hv₁sub0 (Subtype.ext h)
  have hsq : ((D - b • (1 : Module.End ℝ (Fin 3 → ℝ))) ^ 2) v₁ = -(β ^ 2) • v₁ := by
    have h0 : Aq v₁ = 0 := LinearMap.mem_ker.mp hv₁W
    rw [hAq_sq] at h0
    simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self] at h0
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left h0
  let v₂ : Fin 3 → ℝ := (-β⁻¹) • (D - b • (1 : Module.End ℝ (Fin 3 → ℝ))) v₁
  have hv₂W : v₂ ∈ W₁ := by
    dsimp only [W₁]
    rw [LinearMap.mem_ker, map_smul]
    have hcommT : Aq * (D - b • (1 : Module.End ℝ (Fin 3 → ℝ))) =
        (D - b • (1 : Module.End ℝ (Fin 3 → ℝ))) * Aq := by
      have hpoly : q * (Polynomial.X - Polynomial.C b) = (Polynomial.X - Polynomial.C b) * q :=
        mul_comm _ _
      have ha := congrArg (Polynomial.aeval D) hpoly
      simpa [Aq, Polynomial.aeval_mul, Polynomial.aeval_sub, Polynomial.aeval_X,
        Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one] using ha
    change (-β⁻¹) • (Aq * (D - b • 1)) v₁ = 0
    rw [hcommT, mul_apply_eq_comp, LinearMap.mem_ker.mp hv₁W, map_zero, smul_zero]
  have hw₀_step : (D - b • (1 : Module.End ℝ (Fin 3 → ℝ))) v₁ = (-β) • v₂ := by
    simp only [v₂, smul_smul, neg_mul_neg, mul_inv_cancel₀ hβ0, one_smul]
  have hDv₁ : D v₁ = b • v₁ - β • v₂ := by
    have hsub : D v₁ - b • v₁ = (-β) • v₂ := hw₀_step
    rw [eq_add_of_sub_eq hsub, neg_smul, sub_eq_add_neg, add_comm]
  have hw₁_step : (D - b • (1 : Module.End ℝ (Fin 3 → ℝ))) v₂ = β • v₁ := by
    calc (D - b • (1 : Module.End ℝ (Fin 3 → ℝ))) v₂
        = (-β⁻¹) • (((D - b • (1 : Module.End ℝ (Fin 3 → ℝ))) ^ 2) v₁) := by
            simp only [v₂, map_smul, pow_two, mul_apply_eq_comp]
      _ = (-β⁻¹) • (-(β ^ 2) • v₁) := by rw [hsq]
      _ = β • v₁ := by rw [smul_smul]; congr 1; field_simp
  have hDv₂ : D v₂ = β • v₁ + b • v₂ := eq_add_of_sub_eq hw₁_step
  have hind12 : LinearIndependent ℝ ![v₁, v₂] :=
    dim3_rot2_linearIndependent (D - b • (1 : Module.End ℝ (Fin 3 → ℝ)))
      β hβ0 v₁ v₂ hv₁0 hw₀_step hw₁_step
  have hind : LinearIndependent ℝ ![v₀, v₁, v₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : c 0 • v₀ + (c 1 • v₁ + c 2 • v₂) = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hc
    have hW0_mem : c 0 • v₀ ∈ W₀ := W₀.smul_mem _ hv₀W
    have hW1_mem : -(c 1 • v₁ + c 2 • v₂) ∈ W₁ :=
      W₁.neg_mem (W₁.add_mem (W₁.smul_mem _ hv₁W) (W₁.smul_mem _ hv₂W))
    have heq_neg : c 0 • v₀ = -(c 1 • v₁ + c 2 • v₂) := eq_neg_of_add_eq_zero_left hc'
    have hc0v : c 0 • v₀ = 0 := by
      have hm : c 0 • v₀ ∈ W₀ ⊓ W₁ := ⟨hW0_mem, heq_neg ▸ hW1_mem⟩
      rwa [hinf, Submodule.mem_bot] at hm
    have hc0 : c 0 = 0 := (smul_eq_zero.mp hc0v).resolve_right hv₀0
    have hzero : c 1 • v₁ + c 2 • v₂ = 0 := neg_eq_zero.mp (heq_neg.symm.trans hc0v)
    have hc12 := Fintype.linearIndependent_iff.mp hind12 ![c 1, c 2] (by
      simpa [Fin.sum_univ_two] using hzero)
    intro i; fin_cases i
    · exact hc0
    · exact hc12 0
    · exact hc12 1
  let B := basisOfLinearIndependentOfCardEqFinrank hind (by simp)
  let Φ : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) := B.equivFun.symm
  have hsim : PropSimilar D (r43Op (μ₀ / β) (b / β)) := by
    refine propSimilar_of_basis3_eq (Units.mk0 β hβ0) Φ (forall_fin_three ?_ ?_ ?_)
    · have e0 : β • r43Op (μ₀ / β) (b / β) (Pi.single 0 1) = μ₀ • Pi.single 0 1 := by
        ext j; fin_cases j <;> simp [r43Op_apply, mul_div_cancel₀ _ hβ0]
      rw [Units.val_mk0, e0, map_smul]
      simp only [Φ, B, basis3_equivFun_symm_single_vec]
      exact hDv₀
    · have e1 : β • r43Op (μ₀ / β) (b / β) (Pi.single 1 1) =
          b • Pi.single 1 1 - β • Pi.single 2 1 := by
        ext j; fin_cases j <;> simp [r43Op_apply, mul_div_cancel₀ _ hβ0]
      rw [Units.val_mk0, e1, map_sub, map_smul, map_smul]
      simp only [Φ, B, basis3_equivFun_symm_single_vec]
      exact hDv₁
    · have e2 : β • r43Op (μ₀ / β) (b / β) (Pi.single 2 1) =
          β • Pi.single 1 1 + b • Pi.single 2 1 := by
        ext j; fin_cases j <;> simp [r43Op_apply, mul_div_cancel₀ _ hβ0]
      rw [Units.val_mk0, e2, map_add, map_smul, map_smul]
      simp only [Φ, B, basis3_equivFun_symm_single_vec]
      exact hDv₂
  have hsim' := hsim
  rw [propSimilar_def] at hsim'
  rcases hsim' with ⟨α, Ψ, hrel⟩
  have hcocD : IsCocomplete ℝ (almostAbelianLie D) := (mem_GL0_iff_isCocomplete_real D).mp hD
  have hcocR : IsCocomplete ℝ (R43 (μ₀ / β) (b / β)) :=
    (isCocomplete_congr (almostAbelianLie_equiv_of_propSimilar α Ψ hrel)).mp hcocD
  obtain ⟨ha0, hb0⟩ := (isCocomplete_r43_iff (μ₀ / β) (b / β)).mp hcocR
  exact ⟨μ₀ / β, b / β, ha0, hb0, hsim⟩

/-- **Table 3 (over `ℝ`, matrix level)**: every `D ∈ GL0 ℝ (Fin 3 → ℝ)` is proportionally
similar to `c41Op a b`, `c42Op a`, `r43Op a b`, or `c44Op ℝ` with the Table 3 parameter
exclusions. -/
theorem exists_propSimilar_dim3_real
    {D : Module.End ℝ (Fin 3 → ℝ)} (hD : D ∈ GL0 ℝ (Fin 3 → ℝ)) :
    (∃ a b : ℝ, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ -1 ∧ b ≠ -1 ∧ a + b ≠ 0 ∧ PropSimilar D (c41Op a b)) ∨
      (∃ a : ℝ, a ≠ 0 ∧ a ≠ -1 ∧ PropSimilar D (c42Op a)) ∨
      (∃ a b : ℝ, a ≠ 0 ∧ b ≠ 0 ∧ PropSimilar D (r43Op a b)) ∨
      PropSimilar D (c44Op ℝ) := by
  have hunit : IsUnit D := ((mem_GL0_iff D).mp hD).1
  have hnoC := ((mem_GL0_iff D).mp hD).2
  have hnoR : ∀ μ ν : ℝ, D.HasEigenvalue μ → D.HasEigenvalue ν → μ + ν ≠ 0 := by
    intro μ ν hμ hν hsum
    apply hnoC (μ : ℂ) (ν : ℂ) (hasEigenvalue_baseChange_real D hμ)
      (hasEigenvalue_baseChange_real D hν)
    exact_mod_cast hsum
  have hdeg : D.charpoly.natDegree = 3 := by
    rw [LinearMap.charpoly_natDegree, Module.finrank_fin_fun]
  have hodd : Odd D.charpoly.natDegree := by rw [hdeg]; exact ⟨1, by norm_num⟩
  have hfin2 : Module.finrank ℝ ℂ = 2 ^ 1 := by simp [Complex.finrank_real_complex]
  obtain ⟨μ₀, hμ₀⟩ := Polynomial.exists_isRoot_of_odd_natDegree_of_finrank_eq_two_pow
    D.charpoly hodd hfin2
  obtain ⟨q, hqmul⟩ := Polynomial.dvd_iff_isRoot.mpr hμ₀
  have hqmon : q.Monic :=
    (Polynomial.monic_X_sub_C μ₀).of_mul_monic_left (hqmul ▸ D.charpoly_monic)
  have hqdeg : q.natDegree = 2 := by
    have hmul : D.charpoly.natDegree =
        (Polynomial.X - Polynomial.C μ₀).natDegree + q.natDegree := by
      rw [hqmul, Polynomial.natDegree_mul (Polynomial.monic_X_sub_C μ₀).ne_zero hqmon.ne_zero]
    rw [hdeg, Polynomial.natDegree_X_sub_C] at hmul
    omega
  by_cases hqroot : ∃ μ₁ : ℝ, q.IsRoot μ₁
  · obtain ⟨μ₁, hμ₁⟩ := hqroot
    have hqspl : q.Splits := Polynomial.Splits.of_natDegree_eq_two hqdeg hμ₁
    have hspl : D.charpoly.Splits := by
      rw [hqmul]
      exact (Polynomial.Splits.of_natDegree_eq_one (Polynomial.natDegree_X_sub_C μ₀)).mul hqspl
    rcases exists_propSimilar_dim3_of_split_cubic hunit hspl hnoR with h1 | h2 | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inr h4))
  · push Not at hqroot
    right; right; left
    exact dim3_real_irred_quadratic hD hqmul hqmon hqdeg hqroot

/-- **Table 3 (over `ℝ`, Lie algebra level)**: every 4-dimensional real cocomplete almost
abelian Lie algebra is isomorphic to `C41 a b`, `C42 a`, `R43 a b`, or `C44 ℝ`. -/
theorem exists_lieEquiv_dim4_real
    {C : Type*} [LieRing C] [LieAlgebra ℝ C] [FiniteDimensional ℝ C]
    (hdim : Module.finrank ℝ C = 4) (hAA : IsAlmostAbelian ℝ C) (hCoc : IsCocomplete ℝ C) :
    (∃ a b : ℝ, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ -1 ∧ b ≠ -1 ∧ a + b ≠ 0 ∧
        Nonempty (C ≃ₗ⁅ℝ⁆ C41 a b)) ∨
      (∃ a : ℝ, a ≠ 0 ∧ a ≠ -1 ∧ Nonempty (C ≃ₗ⁅ℝ⁆ C42 a)) ∨
      (∃ a b : ℝ, a ≠ 0 ∧ b ≠ 0 ∧ Nonempty (C ≃ₗ⁅ℝ⁆ R43 a b)) ∨
      Nonempty (C ≃ₗ⁅ℝ⁆ C44 ℝ) := by
  obtain ⟨D, hD, ⟨e⟩⟩ := exists_mem_GL0_of_isAlmostAbelian_of_isCocomplete_real
    (n := 3) hdim hAA hCoc
  rcases exists_propSimilar_dim3_real hD with
      ⟨a, b, ha0, hb0, ha1, hb1, hab, hsim⟩ | ⟨a, ha0, ha1, hsim⟩ |
      ⟨a, b, ha0, hb0, hsim⟩ | hsim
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
    exact Or.inr (Or.inr (Or.inl ⟨a, b, ha0, hb0,
      ⟨e.trans (almostAbelianLie_equiv_of_propSimilar α Φ hsim)⟩⟩))
  · rw [propSimilar_def] at hsim
    rcases hsim with ⟨α, Φ, hsim⟩
    exact Or.inr (Or.inr (Or.inr ⟨e.trans (almostAbelianLie_equiv_of_propSimilar α Φ hsim)⟩))

end Dim4RealExhaustiveness

end Papers.arxiv_2511_12531
