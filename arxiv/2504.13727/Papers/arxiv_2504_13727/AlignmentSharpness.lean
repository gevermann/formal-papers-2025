module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Wan, Robert Rosenbaum,
   "High-dimensional dynamics in low-dimensional networks", arXiv:2504.13727,
   https://arxiv.org/abs/2504.13727. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2504_13727.LinearDynamics
public import Papers.arxiv_2504_13727.LowRankSuppression

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Sharpness Witnesses for the Alignment Theorem (`arXiv:2504.13727`)

Formalization of sharpness counterexamples showing the necessity of the uniform spectral stability
margin `d > 0` and strict perturbation norm bound `‖W₁‖ ≤ ρ < 1` in `ClaimLDD` / `C2` of Yue Wan
and Robert Rosenbaum, *High-dimensional dynamics in low-dimensional networks* (`arXiv:2504.13727`).

## Main declarations

* `alignment_sharpness_no_margin_witness`: Hurwitz-stable sequence with `‖W₁ N‖ ≤ 3/5 < 1` and
  `σ₀(P N) = 3/5 > 0`, lacking a uniform stability margin `d > 0`, exhibiting low-dimensional
  covariance (`IsLowDimCovarianceSeq`).
* `alignment_sharpness_norm_one_witness`: uniform stability margin `d = 1` and EP `W₀`
  (`σ₀(P) = 1`), with forward-shift perturbation `‖W₁ N‖ = 1` and vanishing smallest singular
  value `σ_{N-1}(1 - W N) → 0`.

## Source correspondence

* Section 3.4 & Appendix D (`ClaimLDD` / `C2`): `alignment_sharpness_no_margin_witness`,
  `alignment_sharpness_norm_one_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2504_13727

section PrivateHelpers

open scoped Matrix.Norms.L2Operator

private def basisVec (N : ℕ) (k : Fin N) : Fin N → ℝ := fun i ↦ if i = k then 1 else 0

@[simp] private lemma basisVec_apply (N : ℕ) (k i : Fin N) :
    basisVec N k i = if i = k then 1 else 0 := rfl

private lemma basisVec_dot {N : ℕ} (a b : Fin N) :
    basisVec N a ⬝ᵥ basisVec N b = if a = b then 1 else 0 := by
  by_cases hab : a = b
  · subst hab; simp [dotProduct, basisVec]
  · rw [ite_eq_right hab]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hxa : x = a <;> simp [basisVec, hxa, hab]

private lemma aeval_charpoly_eq_zero_iff_vec {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (μ : ℂ) :
    Polynomial.aeval μ A.charpoly = 0 ↔
      ∃ v : Fin N → ℂ, v ≠ 0 ∧ (A.map (algebraMap ℝ ℂ)) *ᵥ v = μ • v := by
  have ha : Polynomial.aeval μ A.charpoly = (A.map (algebraMap ℝ ℂ)).charpoly.eval μ := by
    rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  rw [ha, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  simp [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero, eq_comm]

private lemma norm_toLp_sq_eq_dot {n : ℕ} (a : Fin n → ℝ) :
    ‖WithLp.toLp 2 a‖ ^ 2 = a ⬝ᵥ a := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]

private lemma vecMulVec_mulVec_eq {m n : ℕ} (a : Fin m → ℝ) (b v : Fin n → ℝ) :
    Matrix.vecMulVec a b *ᵥ v = (b ⬝ᵥ v) • a := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma l2_opNorm_vecMulVec_le {N : ℕ} (a b : Fin N → ℝ) :
    ‖Matrix.vecMulVec a b‖ ≤ ‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  change ‖WithLp.toLp 2 (Matrix.vecMulVec a b *ᵥ x.ofLp)‖ ≤
    (‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖) * ‖x‖
  have hdot : |b ⬝ᵥ x.ofLp| ≤ ‖WithLp.toLp 2 b‖ * ‖x‖ := by
    have hin : b ⬝ᵥ x.ofLp = ⟪WithLp.toLp 2 b, x⟫_ℝ := by
      simp [PiLp.inner_apply, dotProduct, mul_comm]
    rw [hin]; exact abs_real_inner_le_norm _ _
  rw [vecMulVec_mulVec_eq, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
  calc |b ⬝ᵥ x.ofLp| * ‖WithLp.toLp 2 a‖
      ≤ (‖WithLp.toLp 2 b‖ * ‖x‖) * ‖WithLp.toLp 2 a‖ :=
        mul_le_mul_of_nonneg_right hdot (norm_nonneg _)
    _ = (‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖) * ‖x‖ := by ring

private lemma norm_toLp_basisVec {N : ℕ} (k : Fin N) : ‖WithLp.toLp 2 (basisVec N k)‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq]
  simp [basisVec]

private lemma norm_toLp_mulVec_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    ‖WithLp.toLp 2 (A *ᵥ v)‖ ≤ ‖A‖ * ‖WithLp.toLp 2 v‖ := by
  rw [Matrix.l2_opNorm_def]
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
    ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A).le_opNorm (WithLp.toLp 2 v)

private lemma last_singularValue_mul_norm_le {r : ℕ} (hr : 1 ≤ r) (P : Matrix (Fin r) (Fin r) ℝ)
    (y : Fin r → ℝ) :
    P.toEuclideanLin.singularValues (r - 1) * ‖WithLp.toLp 2 y‖ ≤
      ‖WithLp.toLp 2 (P *ᵥ y)‖ := by
  let T := P.toEuclideanLin
  let yE : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 y
  have hS := T.isSymmetric_adjoint_comp_self
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) = r := finrank_euclideanSpace_fin
  let b := hS.eigenvectorBasis hfin
  have hre := hS.re_inner_apply_self_eq_sum_eigenvalues_mul_sq hfin yE
  have hadj : RCLike.re ⟪(LinearMap.adjoint T ∘ₗ T) yE, yE⟫_ℝ = ‖T yE‖ ^ 2 := by
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]; rfl
  have hnorm_y : ‖yE‖ ^ 2 = ∑ i : Fin r, ‖b.repr yE i‖ ^ 2 := by
    rw [← b.repr.norm_map yE, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs]
  have heig_ge : ∀ i : Fin r,
      T.singularValues (r - 1) ^ 2 ≤ hS.eigenvalues hfin i := by
    intro i
    have hlt : (r - 1 : ℕ) < r := by omega
    have hsym := T.eigenvalues_adjoint_comp_self_eq_eigenvalues_self_comp_adjoint hfin hfin
      (by omega : r - 1 < r) hlt
    have hsq := T.sq_singularValues_eq_eigenvalues_self_comp_adjoint hfin hlt
    rw [hsq, ← hsym]
    exact hS.eigenvalues_antitone hfin (by omega : (i : ℕ) ≤ r - 1)
  have hsq_le : (T.singularValues (r - 1) * ‖yE‖) ^ 2 ≤ ‖T yE‖ ^ 2 := by
    rw [mul_pow, hnorm_y, Finset.mul_sum, ← hadj, hre]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (heig_ge i) (sq_nonneg _)
  have hnonneg : 0 ≤ T.singularValues (r - 1) * ‖yE‖ :=
    mul_nonneg (T.singularValues_nonneg _) (norm_nonneg _)
  exact (pow_le_pow_iff_left₀ hnonneg (norm_nonneg _) two_ne_zero).1 hsq_le

private lemma block2x2_add_one_eigenvalues₀ {N : ℕ} (hN : 2 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.IsHermitian)
    (hAB : ∀ i j : Fin N, A i j =
      if hi : i.1 < 2 then (if hj : j.1 < 2 then B ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0)
      else (if i = j then 1 else 0))
    (hμ₀ : 1 ≤ hB.eigenvalues₀ (Fin.cast (Fintype.card_fin 2).symm 0))
    (hμ₁ : hB.eigenvalues₀ (Fin.cast (Fintype.card_fin 2).symm 1) ≤ 1) :
    hA.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm ⟨0, by omega⟩) =
        hB.eigenvalues₀ (Fin.cast (Fintype.card_fin 2).symm 0) ∧
      ∀ j : ℕ, 1 ≤ j → (hj : j < N) →
        hA.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm ⟨j, hj⟩) ≤ 1 := by
  let SB := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  let b := SB.eigenvectorBasis finrank_euclideanSpace
  let i0B : Fin (Fintype.card (Fin 2)) := Fin.cast (Fintype.card_fin 2).symm 0
  let i1B : Fin (Fintype.card (Fin 2)) := Fin.cast (Fintype.card_fin 2).symm 1
  let μ₀ : ℝ := hB.eigenvalues₀ i0B
  let μ₁ : ℝ := hB.eigenvalues₀ i1B
  let liftVec (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin N) :=
    WithLp.toLp 2 fun i : Fin N ↦ if hi : i.1 < 2 then q ⟨i.1, hi⟩ else 0
  let idx0 : Fin N := ⟨0, by omega⟩
  let idx1 : Fin N := ⟨1, by omega⟩
  have hsplit : ∀ f : Fin N → ℝ, (∀ i : Fin N, i ≠ idx0 → i ≠ idx1 → f i = 0) →
      ∑ i : Fin N, f i = f idx0 + f idx1 := fun f hf ↦ by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ idx0)]
    have h1mem : idx1 ∈ Finset.univ.erase idx0 :=
      Finset.mem_erase.2 ⟨by simp [idx0, idx1], Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase idx0) f h1mem]
    have htail : ∑ i ∈ (Finset.univ.erase idx0).erase idx1, f i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ hf i
        (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1 (Finset.mem_erase.1 hi).1
    rw [htail, add_zero]
  have hlift_inner : ∀ p q : EuclideanSpace ℝ (Fin 2),
      ⟪liftVec p, liftVec q⟫_ℝ = ⟪p, q⟫_ℝ := fun p q ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [hsplit _ (fun i hi0 hi1 ↦ by
      have hge : ¬ i.1 < 2 := fun hlt ↦ by
        rcases (by omega : i.1 = 0 ∨ i.1 = 1) with h0 | h1
        · exact hi0 (Fin.ext h0)
        · exact hi1 (Fin.ext h1)
      simp [liftVec, hge])]
    simp [liftVec, idx0, idx1, Fin.sum_univ_two]
  let d' : Fin N → ℝ := fun k ↦ if k.1 = 0 then μ₀ else if k.1 = N - 1 then μ₁ else 1
  have hd'_anti : Antitone d' := fun i j hij ↦ by
    have hij' : (i : ℕ) ≤ (j : ℕ) := hij
    by_cases hi0 : i.1 = 0
    · simp only [d', hi0, ↓reduceIte]; split_ifs <;> linarith
    · by_cases hiL : i.1 = N - 1
      · have hjL : j.1 = N - 1 := by omega
        simp only [d', hiL, hjL, le_rfl]
      · have hj0 : j.1 ≠ 0 := by omega
        simp only [d', hi0, hiL, hj0, ↓reduceIte]; split_ifs <;> linarith
  have hlift_basis : ∀ (q : EuclideanSpace ℝ (Fin 2)) (m : ℕ) (hm : 2 ≤ m) (hmN : m < N),
      ⟪liftVec q, EuclideanSpace.basisFun (Fin N) ℝ ⟨m, hmN⟩⟫_ℝ = 0 := fun q m hm hmN ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i = ⟨m, hmN⟩
    · subst hi; simp [liftVec, show ¬ m < 2 by omega]
    · simp [hi]
  let v : Fin N → EuclideanSpace ℝ (Fin N) := fun k ↦
    if hk0 : k.1 = 0 then liftVec (b i0B)
    else if hkL : k.1 = N - 1 then liftVec (b i1B)
    else EuclideanSpace.basisFun (Fin N) ℝ ⟨k.1 + 1, by omega⟩
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi0B : i0B ≠ i1B := Fin.ne_of_val_ne (by simp [i0B, i1B])
    have hi1B : i1B ≠ i0B := hi0B.symm
    have hN1 : N - 1 ≠ 0 := by omega
    have h00 : ⟪liftVec (b i0B), liftVec (b i0B)⟫_ℝ = 1 := by
      rw [hlift_inner, real_inner_self_eq_norm_sq, b.orthonormal.1 i0B, one_pow]
    have h11 : ⟪liftVec (b i1B), liftVec (b i1B)⟫_ℝ = 1 := by
      rw [hlift_inner, real_inner_self_eq_norm_sq, b.orthonormal.1 i1B, one_pow]
    have h01 : ⟪liftVec (b i0B), liftVec (b i1B)⟫_ℝ = 0 := by
      rw [hlift_inner]; exact b.orthonormal.2 hi0B
    have h10 : ⟪liftVec (b i1B), liftVec (b i0B)⟫_ℝ = 0 := by
      rw [hlift_inner]; exact b.orthonormal.2 hi1B
    by_cases hi0 : i.1 = 0
    · by_cases hj0 : j.1 = 0
      · have hij : i = j := Fin.ext (by omega)
        simp only [v, hj0, hij, ↓reduceDIte, ↓reduceIte]; exact h00
      · by_cases hjL : j.1 = N - 1
        · have hij : i ≠ j := fun h ↦ by subst h; omega
          simp only [v, hi0, hjL, hij, hN1, ↓reduceDIte, ↓reduceIte]; exact h01
        · have hij : i ≠ j := fun h ↦ by subst h; omega
          simpa [v, hi0, hj0, hjL, hij] using hlift_basis (b i0B) (j.1 + 1) (by omega) (by omega)
    · by_cases hiL : i.1 = N - 1
      · by_cases hj0 : j.1 = 0
        · have hij : i ≠ j := fun h ↦ by subst h; omega
          simp only [v, hiL, hj0, hij, hN1, ↓reduceDIte, ↓reduceIte]; exact h10
        · by_cases hjL : j.1 = N - 1
          · have hij : i = j := Fin.ext (by omega)
            simp only [v, hjL, hij, hN1, ↓reduceDIte, ↓reduceIte]; exact h11
          · have hij : i ≠ j := fun h ↦ by subst h; omega
            simpa [v, hi0, hiL, hj0, hjL, hij, hN1] using
              hlift_basis (b i1B) (j.1 + 1) (by omega) (by omega)
      · by_cases hj0 : j.1 = 0
        · have hij : i ≠ j := fun h ↦ by subst h; omega
          rw [real_inner_comm]
          simpa [v, hi0, hiL, hj0, hij] using hlift_basis (b i0B) (i.1 + 1) (by omega) (by omega)
        · by_cases hjL : j.1 = N - 1
          · have hij : i ≠ j := fun h ↦ by subst h; omega
            rw [real_inner_comm]
            simpa [v, hi0, hiL, hj0, hjL, hij, hN1] using
              hlift_basis (b i1B) (i.1 + 1) (by omega) (by omega)
          · have h_eq : ((⟨i.1 + 1, by omega⟩ : Fin N) = ⟨j.1 + 1, by omega⟩) ↔ i = j :=
              ⟨fun h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega),
               fun h ↦ by subst h; rfl⟩
            have hbi := orthonormal_iff_ite.1 (EuclideanSpace.basisFun (Fin N) ℝ).orthonormal
              ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩
            simpa [v, hi0, hiL, hj0, hjL, h_eq] using hbi
  let hb_lin := basisOfLinearIndependentOfCardEqFinrank' v hv_ortho.linearIndependent
    (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
  let w : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)) :=
    hb_lin.toOrthonormalBasis (by
      simpa [hb_lin, coe_basisOfLinearIndependentOfCardEqFinrank'] using hv_ortho)
  have hw_eq : ∀ k : Fin N, w k = v k := fun k ↦ by
    simp [w, hb_lin, Module.Basis.coe_toOrthonormalBasis,
      coe_basisOfLinearIndependentOfCardEqFinrank']
  have hlift_mulVec : ∀ (idx : Fin (Fintype.card (Fin 2))) (μ : ℝ),
      B.toEuclideanLin (b idx) = μ • b idx →
      A.toEuclideanLin (liftVec (b idx)) = μ • liftVec (b idx) := by
    intro idx μ hμ
    ext r
    change (A *ᵥ (liftVec (b idx)).ofLp) r = μ * liftVec (b idx) r
    by_cases hr : r.1 < 2
    · rw [Matrix.mulVec, dotProduct, hsplit _ (fun c hc0 hc1 ↦ by
        have hge : ¬ c.1 < 2 := fun hlt ↦ by
          rcases (by omega : c.1 = 0 ∨ c.1 = 1) with h0 | h1
          · exact hc0 (Fin.ext h0)
          · exact hc1 (Fin.ext h1)
        simp [liftVec, hge])]
      simp only [hAB, hr, ↓reduceDIte, liftVec, idx0, idx1, Nat.zero_lt_succ, Nat.one_lt_two]
      have hrow := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x ⟨r.1, hr⟩) hμ
      change (B *ᵥ (b idx).ofLp) ⟨r.1, hr⟩ = μ * (b idx) ⟨r.1, hr⟩ at hrow
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hrow
    · simp only [Matrix.mulVec, dotProduct, liftVec, hr, ↓reduceDIte]
      rw [mul_zero]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases hc : c.1 < 2
      · have hrc : r ≠ c := fun h ↦ hr (h ▸ hc)
        rw [hAB r c, dite_eq_right hr, ite_eq_right hrc, zero_mul]
      · rw [dite_eq_right hc, mul_zero]
  have heig : ∀ k : Fin N, A.toEuclideanLin (w k) = d' k • w k := fun k ↦ by
    rw [hw_eq]
    by_cases hk0 : k.1 = 0
    · simp only [v, d', hk0, ↓reduceDIte, ↓reduceIte]
      have hbi := SB.apply_eigenvectorBasis finrank_euclideanSpace i0B
      exact hlift_mulVec i0B μ₀ hbi
    · by_cases hkL : k.1 = N - 1
      · simp only [v, d', dite_eq_right hk0, ite_eq_right hk0, hkL, ↓reduceDIte, ↓reduceIte]
        have hbi := SB.apply_eigenvectorBasis finrank_euclideanSpace i1B
        exact hlift_mulVec i1B μ₁ hbi
      · simp only [v, d', hk0, hkL, ↓reduceDIte, ↓reduceIte, one_smul]
        ext r
        change (A *ᵥ (EuclideanSpace.basisFun (Fin N) ℝ ⟨k.1 + 1, by omega⟩).ofLp) r =
          (EuclideanSpace.basisFun (Fin N) ℝ ⟨k.1 + 1, by omega⟩) r
        rw [Matrix.mulVec, dotProduct]
        have hsum : ∑ c : Fin N, A r c *
            (EuclideanSpace.basisFun (Fin N) ℝ ⟨k.1 + 1, by omega⟩) c =
            A r ⟨k.1 + 1, by omega⟩ := by
          rw [Finset.sum_eq_single ⟨k.1 + 1, by omega⟩]
          · simp
          · intro c _ hck; simp [hck]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hsum, hAB r ⟨k.1 + 1, by omega⟩]
        by_cases hr : r.1 < 2
        · have hne : r ≠ ⟨k.1 + 1, by omega⟩ := fun h ↦ by
            have hv := congrArg Fin.val h; dsimp at hv; omega
          simp [hr, show ¬ k.1 + 1 < 2 by omega, hne]
        · simp [hr]
  let ef : Fin (Fintype.card (Fin N)) ≃ Fin N := finCongr (Fintype.card_fin N)
  have heq := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues_eq_of_eigenbasis
    finrank_euclideanSpace (w.reindex ef.symm) (fun _ _ hij ↦ hd'_anti hij)
    (fun i ↦ by simpa [OrthonormalBasis.reindex_apply] using heig (ef i))
  have hval : ∀ k : Fin N,
      hA.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm k) = d' k := fun k ↦
    (congrFun heq (Fin.cast (Fintype.card_fin N).symm k)).trans (by simp [ef])
  have h0N : 0 < N := by omega
  have h0C : 0 < Fintype.card (Fin N) := by rw [Fintype.card_fin]; exact h0N
  have h0eq : (Fin.cast (Fintype.card_fin N).symm ⟨0, h0N⟩ :
      Fin (Fintype.card (Fin N))) = ⟨0, h0C⟩ := Fin.ext rfl
  have h0B : (hB.eigenvalues₀ 0 : ℝ) = μ₀ := rfl
  refine ⟨?_, fun j hj1 hjN ↦ ?_⟩
  · simpa [d', h0eq, h0B] using hval ⟨0, h0N⟩
  · rw [hval ⟨j, hjN⟩]
    dsimp only [d']
    split_ifs with h0 hL
    · omega
    · exact hμ₁
    · exact le_rfl

private lemma noMargin_inv_eigenvalues₀ {N : ℕ} (hN : 2 ≤ N)
    {W : Matrix (Fin N) (Fin N) ℝ}
    (hW_entry : ∀ i j : Fin N, W i j =
      if i.1 = 0 ∧ j.1 = 0 then -(3 / 5 : ℝ) * N
      else if i.1 = 0 ∧ j.1 = 1 then -(4 / 5 : ℝ) * N
      else if i.1 = 1 ∧ j.1 = 0 then -(12 / 25 : ℝ)
      else if i.1 = 1 ∧ j.1 = 1 then (9 / 25 : ℝ)
      else 0)
    (hC : ((1 - W)⁻¹ * ((1 - W)⁻¹)ᵀ).IsHermitian) :
    let e0 := hC.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm ⟨0, by omega⟩)
    (25 / 16 : ℝ) * (N : ℝ) ^ 2 < e0 ∧
      ∀ j : ℕ, 1 ≤ j → (hj : j < N) →
        hC.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm ⟨j, hj⟩) ≤ 1 := by
  let B₁inv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1
    else if i = 0 ∧ j = 1 then -((5 / 4 : ℝ) * N)
    else if i = 1 ∧ j = 0 then -(3 / 4 : ℝ)
    else (25 / 16 : ℝ) + (15 / 16 : ℝ) * N
  let Minv : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦
    if hi : i.1 < 2 then (if hj : j.1 < 2 then B₁inv ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0)
    else (if i = j then 1 else 0)
  have hMinv_ge : ∀ a b : Fin N, ¬ a.1 < 2 → Minv a b = if a = b then 1 else 0 :=
    fun a b ha ↦ dite_eq_right ha
  have hMinv_lt_ge : ∀ a b : Fin N, a.1 < 2 → ¬ b.1 < 2 → Minv a b = 0 :=
    fun a b ha hb ↦ (dite_eq_left ha).trans (dite_eq_right hb)
  have hinv_eq : (1 - W)⁻¹ = Minv := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    rw [Matrix.mul_apply]
    let i0 : Fin N := ⟨0, by omega⟩
    let i1 : Fin N := ⟨1, by omega⟩
    have h1W : ∀ a b : Fin N, (1 - W) a b =
        if a.1 = 0 ∧ b.1 = 0 then 1 + (3 / 5 : ℝ) * N
        else if a.1 = 0 ∧ b.1 = 1 then (4 / 5 : ℝ) * N
        else if a.1 = 1 ∧ b.1 = 0 then (12 / 25 : ℝ)
        else if a.1 = 1 ∧ b.1 = 1 then (16 / 25 : ℝ)
        else if a = b then 1 else 0 := fun a b ↦ by
      by_cases hab : a = b
      · subst hab; by_cases ha0 : a.1 = 0 <;> by_cases ha1 : a.1 = 1 <;>
          simp [hW_entry, ha0, ha1]; ring
      · have ha01 : ¬ (a.1 = 0 ∧ b.1 = 0) := fun ⟨h0, h1⟩ ↦ hab (Fin.ext (h0.trans h1.symm))
        have ha11 : ¬ (a.1 = 1 ∧ b.1 = 1) := fun ⟨h0, h1⟩ ↦ hab (Fin.ext (h0.trans h1.symm))
        simp [hW_entry, hab, ha01, ha11]; split_ifs <;> ring
    by_cases hj : j.1 < 2
    · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
      have h1m : i1 ∈ Finset.univ.erase i0 :=
        Finset.mem_erase.2 ⟨by simp [i0, i1, Fin.ext_iff], Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase i0) _ h1m]
      have htail : ∑ c ∈ (Finset.univ.erase i0).erase i1, (1 - W) i c * Minv c j = 0 :=
        Finset.sum_eq_zero fun c hc ↦ by
          have hc1 : c ≠ i1 := (Finset.mem_erase.1 hc).1
          have hc0 : c ≠ i0 := (Finset.mem_erase.1 (Finset.mem_erase.1 hc).2).1
          have hcge : ¬ c.1 < 2 := fun hlt ↦ by
            rcases (by omega : c.1 = 0 ∨ c.1 = 1) with h0 | h1
            · exact hc0 (Fin.ext h0)
            · exact hc1 (Fin.ext h1)
          have hcne : c ≠ j := fun h ↦ hcge (h ▸ hj)
          rw [hMinv_ge c j hcge, ite_eq_right hcne, mul_zero]
      rw [htail, add_zero]
      have hj01 : j.1 = 0 ∨ j.1 = 1 := by omega
      by_cases hi0 : i.1 = 0
      · rcases hj01 with hj0 | hj1
        · have hij : i = j := Fin.ext (hi0.trans hj0.symm)
          rw [hij, Matrix.one_apply_eq]
          simp [h1W, Minv, B₁inv, i0, i1, hj0]; ring
        · have hij : i ≠ j := fun h ↦ by have hv := congrArg Fin.val h; omega
          rw [Matrix.one_apply_ne hij]
          simp [h1W, Minv, B₁inv, i0, i1, hi0, hj1]; ring
      · by_cases hi1 : i.1 = 1
        · rcases hj01 with hj0 | hj1
          · have hij : i ≠ j := fun h ↦ by have hv := congrArg Fin.val h; omega
            rw [Matrix.one_apply_ne hij]
            simp [h1W, Minv, B₁inv, i0, i1, hi1, hj0]; ring
          · have hij : i = j := Fin.ext (hi1.trans hj1.symm)
            rw [hij, Matrix.one_apply_eq]
            simp [h1W, Minv, B₁inv, i0, i1, hj1]; ring
        · have hi_ge : ¬ i.1 < 2 := by omega
          have hne0 : i ≠ i0 := fun h ↦ hi0 (congrArg Fin.val h)
          have hne1 : i ≠ i1 := fun h ↦ hi1 (congrArg Fin.val h)
          have hij : i ≠ j := fun h ↦ hi_ge (h ▸ hj)
          simp [h1W, Minv, i0, i1, hi0, hi1, hne0, hne1, hij]
    · rw [Finset.sum_eq_single j]
      · rw [hMinv_ge j j hj, ite_eq_left rfl, mul_one, h1W i j]
        by_cases hij : i = j
        · subst hij
          have hj0 : i.1 ≠ 0 := by omega
          have hj1 : i.1 ≠ 1 := by omega
          simp [hj0, hj1]
        · by_cases hi0 : i.1 = 0
          · have hj0 : j.1 ≠ 0 := by omega
            have hj1 : j.1 ≠ 1 := by omega
            simp [hi0, hj0, hj1, hij]
          · by_cases hi1 : i.1 = 1
            · have hj0 : j.1 ≠ 0 := by omega
              have hj1 : j.1 ≠ 1 := by omega
              simp [hi1, hj0, hj1, hij]
            · simp [hi0, hi1, hij]
      · intro c _ hcj
        have hmc : Minv c j = 0 := by
          by_cases hc : c.1 < 2
          · exact hMinv_lt_ge c j hc hj
          · rw [hMinv_ge c j hc, ite_eq_right hcj]
        rw [hmc, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ j) hm
  let Cb : Matrix (Fin 2) (Fin 2) ℝ := B₁inv * B₁invᵀ
  have hCb : Cb.IsHermitian := by ext a b; simp [Cb, Matrix.mul_apply, mul_comm]
  have hC_block : ∀ i j : Fin N, (((1 - W)⁻¹ * ((1 - W)⁻¹)ᵀ : Matrix (Fin N) (Fin N) ℝ)) i j =
      if hi : i.1 < 2 then (if hj : j.1 < 2 then Cb ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0)
      else (if i = j then 1 else 0) := fun i j ↦ by
    rw [hinv_eq, Matrix.mul_apply]
    let i0 : Fin N := ⟨0, by omega⟩
    let i1 : Fin N := ⟨1, by omega⟩
    by_cases hi : i.1 < 2
    · by_cases hj : j.1 < 2
      · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
        have h1m : i1 ∈ Finset.univ.erase i0 :=
          Finset.mem_erase.2 ⟨by simp [i0, i1, Fin.ext_iff], Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase (Finset.univ.erase i0) _ h1m]
        have htail : ∑ c ∈ (Finset.univ.erase i0).erase i1, Minv i c * (Minvᵀ) c j = 0 :=
          Finset.sum_eq_zero fun c hc ↦ by
            have hc1 : c ≠ i1 := (Finset.mem_erase.1 hc).1
            have hc0 : c ≠ i0 := (Finset.mem_erase.1 (Finset.mem_erase.1 hc).2).1
            have hcge : ¬ c.1 < 2 := fun hlt ↦ by
              rcases (by omega : c.1 = 0 ∨ c.1 = 1) with h0 | h1
              · exact hc0 (Fin.ext h0)
              · exact hc1 (Fin.ext h1)
            rw [hMinv_lt_ge i c hi hcge, zero_mul]
        rw [htail, add_zero]
        simp [hi, hj, show i.1 ≤ 1 by omega, show j.1 ≤ 1 by omega, Minv, Cb, Matrix.mul_apply,
          Fin.sum_univ_two, i0, i1]
      · rw [dite_eq_left hi, dite_eq_right hj]
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        by_cases hc : c.1 < 2
        · rw [Matrix.transpose_apply, hMinv_ge j c hj,
            ite_eq_right (fun h : j = c ↦ hj (h ▸ hc)), mul_zero]
        · rw [hMinv_lt_ge i c hi hc, zero_mul]
    · rw [dite_eq_right hi]
      rw [Finset.sum_eq_single i]
      · rw [Matrix.transpose_apply, hMinv_ge i i hi, ite_eq_left rfl, one_mul]
        by_cases hj : j.1 < 2
        · rw [hMinv_lt_ge j i hj hi]
          exact (ite_eq_right (fun h : i = j ↦ hi (h ▸ hj))).symm
        · rw [hMinv_ge j i hj]
          by_cases hij : i = j
          · simp [hij]
          · simp [hij, Ne.symm hij]
      · intro c _ hci; rw [hMinv_ge i c hi, ite_eq_right hci.symm, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ i) hm
  let SB := Matrix.isSymmetric_toEuclideanLin_iff.mpr hCb
  let i0B : Fin (Fintype.card (Fin 2)) := Fin.cast (Fintype.card_fin 2).symm 0
  let i1B : Fin (Fintype.card (Fin 2)) := Fin.cast (Fintype.card_fin 2).symm 1
  let μ₀ := hCb.eigenvalues₀ i0B
  let μ₁ := hCb.eigenvalues₀ i1B
  have hμ₀_lb : (25 / 16 : ℝ) * (N : ℝ) ^ 2 < μ₀ := by
    let e0B : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 0
    have hray := SB.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace e0B
    have hLHS : RCLike.re ⟪Cb.toEuclideanLin e0B, e0B⟫_ℝ = 1 + (25 / 16 : ℝ) * (N : ℝ) ^ 2 := by
      rw [RCLike.re_to_real, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial]
      change e0B.ofLp 0 * (Cb *ᵥ e0B.ofLp) 0 + e0B.ofLp 1 * (Cb *ᵥ e0B.ofLp) 1 = _
      have he0 : e0B 0 = 1 := by simp [e0B]
      have he1 : e0B 1 = 0 := by simp [e0B]
      simp [Cb, B₁inv, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, he0, he1]
      ring
    have hRHS_le : ∑ i, SB.eigenvalues finrank_euclideanSpace i *
        ‖(SB.eigenvectorBasis finrank_euclideanSpace).repr e0B i‖ ^ 2 ≤ μ₀ := by
      have h0_le : ∀ i, SB.eigenvalues finrank_euclideanSpace i ≤ μ₀ := fun i ↦
        hCb.eigenvalues₀_antitone (by exact Fin.zero_le i)
      have hsum_sq : ∑ i, ‖(SB.eigenvectorBasis finrank_euclideanSpace).repr e0B i‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq,
          (SB.eigenvectorBasis finrank_euclideanSpace).repr.norm_map e0B,
          EuclideanSpace.real_norm_sq_eq]
        simp [e0B]
      calc ∑ i, SB.eigenvalues finrank_euclideanSpace i *
            ‖(SB.eigenvectorBasis finrank_euclideanSpace).repr e0B i‖ ^ 2
          ≤ ∑ i, μ₀ * ‖(SB.eigenvectorBasis finrank_euclideanSpace).repr e0B i‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (h0_le i) (sq_nonneg _)
        _ = μ₀ * ∑ i, ‖(SB.eigenvectorBasis finrank_euclideanSpace).repr e0B i‖ ^ 2 := by
            rw [Finset.mul_sum]
        _ = μ₀ := by rw [hsum_sq, mul_one]
    linarith
  have hdet_eq : μ₀ * μ₁ = (25 / 16 : ℝ) ^ 2 := by
    have hdet1 : Cb.det = ∏ i, hCb.eigenvalues₀ i := by
      have hlin := SB.det_eq_prod_eigenvalues finrank_euclideanSpace
      simp only [Matrix.toEuclideanLin, LinearMap.det_toLpLin] at hlin
      exact hlin
    have hprod2 : (∏ i : Fin (Fintype.card (Fin 2)), hCb.eigenvalues₀ i) = μ₀ * μ₁ := by
      let ef2 : Fin 2 ≃ Fin (Fintype.card (Fin 2)) := Fin.castOrderIso (Fintype.card_fin 2).symm
      rw [← Fintype.prod_equiv ef2 (fun i ↦ hCb.eigenvalues₀ (ef2 i))
        (fun i ↦ hCb.eigenvalues₀ i) (fun _ ↦ rfl), Fin.prod_univ_two]
      rfl
    have hCbdet : Cb.det = (25 / 16 : ℝ) ^ 2 := by
      rw [show Cb = B₁inv * B₁invᵀ from rfl, Matrix.det_mul, Matrix.det_transpose,
        Matrix.det_fin_two]
      simp [B₁inv]; ring
    linarith
  have hN2r : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hμ₀_pos : 0 < μ₀ := by
    have hpos : (0 : ℝ) < (25 / 16 : ℝ) * (N : ℝ) ^ 2 := by positivity
    exact hpos.trans hμ₀_lb
  have hμ₀_ge1 : 1 ≤ μ₀ := by nlinarith
  have hμ₁_lt1 : μ₁ ≤ 1 := by
    have h1 : μ₁ = (25 / 16 : ℝ) ^ 2 / μ₀ := by
      field_simp [hμ₀_pos.ne']; linarith
    rw [h1]
    have hdiv := div_le_div_of_nonneg_left (sq_nonneg (25 / 16 : ℝ))
      (by positivity : 0 < (25 / 16 : ℝ) * (N : ℝ) ^ 2) hμ₀_lb.le
    have hN4 : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have hle1 : (25 / 16 : ℝ) ^ 2 / ((25 / 16 : ℝ) * (N : ℝ) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    exact hdiv.trans hle1
  obtain ⟨hlam0, hlamj⟩ := block2x2_add_one_eigenvalues₀ hN hC hCb hC_block hμ₀_ge1 hμ₁_lt1
  refine ⟨?_, hlamj⟩
  rw [hlam0]
  exact hμ₀_lb

end PrivateHelpers

/-! ### 1. Sharpness Counterexamples for `ClaimLDD` / `C2` -/

section SharpnessWitnesses

open scoped Matrix.Norms.L2Operator

private lemma singularValues_one_fin1 :
    (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin.singularValues 0 = 1 := by
  let T := (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  have hsq := T.sq_singularValues_eq_eigenvalues_self_comp_adjoint hfin (by omega : 0 < 1)
  have hT1 : T = LinearMap.id := by
    ext x i; simp [T]
  have heig : (T.isSymmetric_self_comp_adjoint).eigenvalues hfin ⟨0, by omega⟩ = 1 := by
    set b := (T.isSymmetric_self_comp_adjoint).eigenvectorBasis hfin
    have h0 := (T.isSymmetric_self_comp_adjoint).apply_eigenvectorBasis hfin ⟨0, by omega⟩
    have hne : b ⟨0, by omega⟩ ≠ 0 := b.orthonormal.ne_zero ⟨0, by omega⟩
    have hcomp : (T ∘ₗ LinearMap.adjoint T) (b ⟨0, by omega⟩) = b ⟨0, by omega⟩ := by
      simp [hT1]
    rw [hcomp] at h0
    change b ⟨0, by omega⟩ =
      (T.isSymmetric_self_comp_adjoint).eigenvalues hfin ⟨0, by omega⟩ • b ⟨0, by omega⟩ at h0
    have h1 : (1 : ℝ) • b ⟨0, by omega⟩ =
        (T.isSymmetric_self_comp_adjoint).eigenvalues hfin ⟨0, by omega⟩ • b ⟨0, by omega⟩ := by
      rw [one_smul]; exact h0
    exact (smul_left_injective ℝ hne h1).symm
  rw [heig] at hsq
  nlinarith [T.singularValues_nonneg 0]

private lemma eigenvalues₀_mul_transpose_self_nonneg {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hC : (A * Aᵀ).IsHermitian) (idx : Fin (Fintype.card (Fin N))) :
    0 ≤ hC.eigenvalues₀ idx := by
  let hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr hC
  let b := hS.eigenvectorBasis finrank_euclideanSpace
  have heig := hS.apply_eigenvectorBasis finrank_euclideanSpace idx
  have hre : hC.eigenvalues₀ idx * ‖b idx‖ ^ 2 =
      ⟪(A * Aᵀ).toEuclideanLin (b idx), b idx⟫_ℝ := by
    have h1 : ⟪(A * Aᵀ).toEuclideanLin (b idx), b idx⟫_ℝ =
        ⟪hC.eigenvalues₀ idx • b idx, b idx⟫_ℝ := congrArg (⟪·, b idx⟫_ℝ) heig
    rw [h1, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hnonneg : 0 ≤ ⟪(A * Aᵀ).toEuclideanLin (b idx), b idx⟫_ℝ := by
    have hadj :
        (A * Aᵀ).toEuclideanLin = A.toEuclideanLin ∘ₗ LinearMap.adjoint A.toEuclideanLin := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      simp [Matrix.toEuclideanLin, ← Matrix.toLpLin_mul_same,
        Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [hadj, LinearMap.comp_apply, ← LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hnorm_pos : 0 < ‖b idx‖ ^ 2 := by rw [b.orthonormal.1 idx]; norm_num
  nlinarith

/-- **Sharpness of the uniform stability margin `d > 0`**: with uniform `‖W₁ N‖ ≤ 3/5 < 1`
and `σ₀(P N) = 3/5 > 0`, taking `u = e₀`, `v = -(3/5 e₀ + 4/5 e₁)`, `s₀ = N → ∞`, and
`W₁ = (-3/4 e₁)(16/25 e₀ - 12/25 e₁)ᵀ` gives `(W N - 1).IsHurwitzStable` for all `N`, no uniform
stability margin `d > 0`, and low-dimensional covariance `IsLowDimCovarianceSeq` for
`(1 - W N)⁻¹ (1 - W N)⁻ᵀ`. -/
theorem alignment_sharpness_no_margin_witness :
    ∃ (D : (N : ℕ) → CompactSVD N N 1)
      (W₀ W₁ W : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ),
      (∀ᶠ N in atTop, W N = W₀ N + W₁ N ∧ (D N).IsCompactSVD (W₀ N)) ∧
      Tendsto (fun N ↦ (D N).s 0) atTop atTop ∧
      (∀ᶠ N in atTop, ((D N).Vᵀ * (D N).U).toEuclideanLin.singularValues 0 = 3 / 5) ∧
      (∀ N, ‖W₁ N‖ ≤ 3 / 5 ∧ (W N - 1).IsHurwitzStable ∧ IsUnit (1 - W N)) ∧
      (¬ ∃ d > 0, ∀ᶠ N in atTop, HasSpectralStabilityMargin (W N) d) ∧
      ∀ hC : ∀ N, ((1 - W N)⁻¹ * ((1 - W N)⁻¹)ᵀ).IsHermitian,
        IsLowDimCovarianceSeq hC := by
  let D : (N : ℕ) → CompactSVD N N 1 := fun N ↦
    if hN : 2 ≤ N then
      let e0 := basisVec N ⟨0, by omega⟩
      let e1 := basisVec N ⟨1, by omega⟩
      let v : Fin N → ℝ := -((3 / 5 : ℝ) • e0 + (4 / 5 : ℝ) • e1)
      ⟨Matrix.of (fun i _ ↦ e0 i), fun _ ↦ (N : ℝ), Matrix.of (fun j _ ↦ v j)⟩
    else
      ⟨0, fun _ ↦ (N : ℝ), 0⟩
  let W₀ : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ := fun N ↦ if 2 ≤ N then (D N).eval else 0
  let W₁ : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ := fun N ↦
    if hN : 2 ≤ N then
      let e0 := basisVec N ⟨0, by omega⟩
      let e1 := basisVec N ⟨1, by omega⟩
      Matrix.vecMulVec (-(3 / 4 : ℝ) • e1) ((16 / 25 : ℝ) • e0 - (12 / 25 : ℝ) • e1)
    else 0
  let W : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ := fun N ↦ W₀ N + W₁ N
  have hD_svd : ∀ N, 2 ≤ N → (D N).IsCompactSVD (W₀ N) := fun N hN ↦ by
    let e0 := basisVec N ⟨0, by omega⟩
    let e1 := basisVec N ⟨1, by omega⟩
    have h00 : e0 ⬝ᵥ e0 = 1 := basisVec_dot _ _
    have h01' : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ :=
      Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 1)
    have h01 : e0 ⬝ᵥ e1 = 0 := by rw [basisVec_dot, ite_eq_right h01']
    have h11 : e1 ⬝ᵥ e1 = 1 := basisVec_dot _ _
    simp only [W₀, hN, ↓reduceIte]
    rw [CompactSVD.isCompactSVD_iff]
    refine ⟨?_, ?_, fun _ ↦ by simp [D, hN], rfl⟩
    · ext i j; fin_cases i; fin_cases j
      simp [D, hN, Matrix.mul_apply, basisVec_apply]
    · ext i j; fin_cases i; fin_cases j
      simp only [D, hN, ↓reduceDIte, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, mul_neg, neg_neg,
        Matrix.one_apply_eq]
      calc ∑ x : Fin N, ((3 / 5 : ℝ) * e0 x + (4 / 5 : ℝ) * e1 x) *
            ((3 / 5 : ℝ) * e0 x + (4 / 5 : ℝ) * e1 x)
          = (9 / 25 : ℝ) * (e0 ⬝ᵥ e0) + (24 / 25 : ℝ) * (e0 ⬝ᵥ e1) +
              (16 / 25 : ℝ) * (e1 ⬝ᵥ e1) := by
            simp only [dotProduct, Finset.mul_sum]
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            ring
        _ = 1 := by rw [h00, h01, h11]; norm_num
  have hP_sv : ∀ N, 2 ≤ N → ((D N).Vᵀ * (D N).U).toEuclideanLin.singularValues 0 = 3 / 5 :=
    fun N hN ↦ by
      let e0 := basisVec N ⟨0, by omega⟩
      let e1 := basisVec N ⟨1, by omega⟩
      have h00 : e0 ⬝ᵥ e0 = 1 := basisVec_dot _ _
      have h10' : (⟨1, by omega⟩ : Fin N) ≠ ⟨0, by omega⟩ :=
        Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 0)
      have h10 : e1 ⬝ᵥ e0 = 0 := by rw [basisVec_dot, ite_eq_right h10']
      have hP : (D N).Vᵀ * (D N).U = (-(3 / 5 : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        ext i j; fin_cases i; fin_cases j
        simp only [D, hN, ↓reduceDIte, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
          Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, Matrix.smul_apply,
          Matrix.one_apply_eq, mul_one]
        calc ∑ x : Fin N, -(((3 / 5 : ℝ) * e0 x + (4 / 5 : ℝ) * e1 x) * e0 x)
            = -(3 / 5 : ℝ) * (e0 ⬝ᵥ e0) - (4 / 5 : ℝ) * (e1 ⬝ᵥ e0) := by
              simp only [dotProduct, Finset.mul_sum]
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              ring
          _ = -(3 / 5 : ℝ) := by rw [h00, h10]; norm_num
      rw [hP, map_smul, LinearMap.singularValues_smul, Finsupp.smul_apply, smul_eq_mul,
        Real.norm_eq_abs, abs_of_neg (by norm_num : -(3 / 5 : ℝ) < 0), neg_neg,
        singularValues_one_fin1, mul_one]
  have hW₁_norm : ∀ N, ‖W₁ N‖ ≤ 3 / 5 := fun N ↦ by
    by_cases hN : 2 ≤ N
    · simp only [W₁, hN, ↓reduceDIte]
      let e0 := basisVec N ⟨0, by omega⟩
      let e1 := basisVec N ⟨1, by omega⟩
      have h00 : e0 ⬝ᵥ e0 = 1 := basisVec_dot _ _
      have h01' : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ :=
        Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 1)
      have h01 : e0 ⬝ᵥ e1 = 0 := by rw [basisVec_dot, ite_eq_right h01']
      have h10' : (⟨1, by omega⟩ : Fin N) ≠ ⟨0, by omega⟩ :=
        Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 0)
      have h10 : e1 ⬝ᵥ e0 = 0 := by rw [basisVec_dot, ite_eq_right h10']
      have h11 : e1 ⬝ᵥ e1 = 1 := basisVec_dot _ _
      have ha : ‖WithLp.toLp 2 (-(3 / 4 : ℝ) • e1)‖ = 3 / 4 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), norm_toLp_sq_eq_dot, smul_dotProduct,
          dotProduct_smul, smul_eq_mul, h11]
        norm_num
      have hb : ‖WithLp.toLp 2 ((16 / 25 : ℝ) • e0 - (12 / 25 : ℝ) • e1)‖ = 4 / 5 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), norm_toLp_sq_eq_dot, sub_dotProduct,
          dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_dotProduct,
          dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, h00, h01, h10, h11]
        norm_num
      have hle := l2_opNorm_vecMulVec_le (-(3 / 4 : ℝ) • e1)
        ((16 / 25 : ℝ) • e0 - (12 / 25 : ℝ) • e1)
      rw [ha, hb] at hle
      linarith
    · simp only [W₁, hN, ↓reduceDIte, norm_zero]; norm_num
  have hW_entry : ∀ N, 2 ≤ N → ∀ i j : Fin N, W N i j =
      if i.1 = 0 ∧ j.1 = 0 then -(3 / 5 : ℝ) * N
      else if i.1 = 0 ∧ j.1 = 1 then -(4 / 5 : ℝ) * N
      else if i.1 = 1 ∧ j.1 = 0 then -(12 / 25 : ℝ)
      else if i.1 = 1 ∧ j.1 = 1 then (9 / 25 : ℝ)
      else 0 := fun N hN i j ↦ by
    simp only [W, W₀, W₁, D, hN, ↓reduceIte, ↓reduceDIte, Matrix.add_apply, CompactSVD.eval_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply,
      Matrix.vecMulVec_apply, Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      basisVec_apply, Fin.ext_iff]
    by_cases hi0 : i.1 = 0 <;> by_cases hi1 : i.1 = 1
    · omega
    · by_cases hj0 : j.1 = 0 <;> by_cases hj1 : j.1 = 1
      · omega
      · simp [hi0, hj0]; ring
      · simp [hi0, hj1]; ring
      · simp [hi0, hj0, hj1]
    · by_cases hj0 : j.1 = 0 <;> by_cases hj1 : j.1 = 1
      · omega
      · simp [hi1, hj0]; norm_num
      · simp [hi1, hj1]; norm_num
      · simp [hi1, hj0, hj1]
    · simp [hi0, hi1]
  have hW_stab : ∀ N, (W N - 1).IsHurwitzStable := fun N ↦ by
    rw [Matrix.isHurwitzStable_iff]
    intro ν hν
    by_cases hN : 2 ≤ N
    · obtain ⟨w, hw, hmw⟩ := (aeval_charpoly_eq_zero_iff_vec (W N - 1) ν).1 hν
      let μ : ℂ := ν + 1
      have hWmu : (W N).map (algebraMap ℝ ℂ) *ᵥ w = μ • w := by
        ext r
        have hr : ((W N).map (algebraMap ℝ ℂ) *ᵥ w) r - w r = ν * w r := by
          have h1 := congrFun hmw r
          simp only [Matrix.map_sub, Matrix.map_one, map_zero, map_one, map_sub, implies_true,
            Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1
          exact h1
        change ((W N).map (algebraMap ℝ ℂ) *ᵥ w) r = (ν + 1) * w r
        linear_combination hr
      let i0 : Fin N := ⟨0, by omega⟩
      let i1 : Fin N := ⟨1, by omega⟩
      have hmul_eval : ∀ r : Fin N, ((W N).map (algebraMap ℝ ℂ) *ᵥ w) r =
          if r = i0 then (-(3 / 5 : ℂ) * N * w i0 - (4 / 5 : ℂ) * N * w i1)
          else if r = i1 then (-(12 / 25 : ℂ) * w i0 + (9 / 25 : ℂ) * w i1)
          else 0 := fun r ↦ by
        rw [Matrix.mulVec, dotProduct]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
        have h1m : i1 ∈ Finset.univ.erase i0 :=
          Finset.mem_erase.2
            ⟨Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 0), Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase (Finset.univ.erase i0) _ h1m]
        have htail : ∑ c ∈ (Finset.univ.erase i0).erase i1,
            ((W N).map (algebraMap ℝ ℂ) r c) * w c = 0 :=
          Finset.sum_eq_zero fun c hc ↦ by
            have hc1 : c ≠ i1 := (Finset.mem_erase.1 hc).1
            have hc0 : c ≠ i0 := (Finset.mem_erase.1 (Finset.mem_erase.1 hc).2).1
            have hc0' : c.1 ≠ 0 := fun h ↦ hc0 (Fin.ext h)
            have hc1' : c.1 ≠ 1 := fun h ↦ hc1 (Fin.ext h)
            simp [Matrix.map_apply, hW_entry N hN r c, hc0', hc1']
        rw [htail, add_zero]
        by_cases hr0 : r = i0
        · subst hr0; simp [Matrix.map_apply, hW_entry N hN, i0, i1]; ring
        · by_cases hr1 : r = i1
          · subst hr1; simp [Matrix.map_apply, hW_entry N hN, i0, i1]
          · have hr0' : r.1 ≠ 0 := fun h ↦ hr0 (Fin.ext h)
            have hr1' : r.1 ≠ 1 := fun h ↦ hr1 (Fin.ext h)
            simp [Matrix.map_apply, hW_entry N hN, hr0, hr1, hr0', hr1']
      by_cases hμ0 : μ = 0
      · have hν1 : ν = -1 := by linear_combination hμ0
        rw [hν1]; norm_num
      · have hw_tail : ∀ r : Fin N, r ≠ i0 → r ≠ i1 → w r = 0 := fun r hr0 hr1 ↦ by
          have hr := congrFun hWmu r
          rw [hmul_eval r, ite_eq_right hr0, ite_eq_right hr1] at hr
          exact (mul_eq_zero.1 hr.symm).resolve_left hμ0
        have hw01_ne : w i0 ≠ 0 ∨ w i1 ≠ 0 := by
          by_contra hboth
          push Not at hboth
          apply hw; ext r
          by_cases hr0 : r = i0
          · exact hr0 ▸ hboth.1
          · by_cases hr1 : r = i1
            · exact hr1 ▸ hboth.2
            · exact hw_tail r hr0 hr1
        have hrow0 := congrFun hWmu i0
        have hrow1 := congrFun hWmu i1
        have h01_ne : i1 ≠ i0 := Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 0)
        rw [hmul_eval i0, ite_eq_left rfl] at hrow0
        rw [hmul_eval i1, ite_eq_right h01_ne, ite_eq_left rfl] at hrow1
        simp only [Pi.smul_apply, smul_eq_mul] at hrow0 hrow1
        have hw1_ne : w i1 ≠ 0 := fun hw1 ↦ by
          rw [hw1, mul_zero, add_zero] at hrow1
          have hw0 : w i0 = 0 := by simpa using hrow1
          exact hw01_ne.elim (fun h ↦ h hw0) (fun h ↦ h hw1)
        have hquad : (μ * (μ - (9 / 25 : ℂ)) + (3 / 5 : ℂ) * N * (μ - 1)) * w i1 = 0 := by
          have h12 : (12 / 25 : ℂ) * w i0 = ((9 / 25 : ℂ) - μ) * w i1 := by
            linear_combination -hrow1
          have hzero : (μ + (3 / 5 : ℂ) * N) * w i0 + (4 / 5 : ℂ) * N * w i1 = 0 := by
            linear_combination -hrow0
          have hlin : (μ - (9 / 25 : ℂ)) * w i1 = -(12 / 25 : ℂ) * w i0 := by
            rw [← neg_sub, neg_mul, ← h12, neg_mul]
          calc (μ * (μ - (9 / 25 : ℂ)) + (3 / 5 : ℂ) * N * (μ - 1)) * w i1
              = (μ + (3 / 5 : ℂ) * N) * ((μ - (9 / 25 : ℂ)) * w i1) -
                  (3 / 5 : ℂ) * N * ((16 / 25 : ℂ) * w i1) := by ring
            _ = (μ + (3 / 5 : ℂ) * N) * (-(12 / 25 : ℂ) * w i0) -
                  (3 / 5 : ℂ) * N * ((16 / 25 : ℂ) * w i1) := by rw [hlin]
            _ = -(12 / 25 : ℂ) * ((μ + (3 / 5 : ℂ) * N) * w i0 + (4 / 5 : ℂ) * N * w i1) := by
                ring
            _ = 0 := by rw [hzero, mul_zero]
        have hpoly : μ * (μ - (9 / 25 : ℂ)) + (3 / 5 : ℂ) * N * (μ - 1) = 0 :=
          (mul_eq_zero.1 hquad).resolve_right hw1_ne
        have hre_lt : μ.re < 1 := by
          by_cases him : μ.im = 0
          · have hμR : μ = (μ.re : ℂ) := Complex.ext rfl him
            have hpolyR : μ.re * (μ.re - 9 / 25) + (3 / 5 : ℝ) * N * (μ.re - 1) = 0 := by
              have him_eval := congrArg Complex.re hpoly
              rw [hμR] at him_eval
              simpa using him_eval
            by_contra hge
            push Not at hge
            have h1 : (16 / 25 : ℝ) ≤ μ.re * (μ.re - 9 / 25) := by nlinarith
            have h2 : 0 ≤ (3 / 5 : ℝ) * N * (μ.re - 1) := by positivity
            linarith
          · have him_eval : (μ * (μ - (9 / 25 : ℂ)) + (3 / 5 : ℂ) * N * (μ - 1)).im = 0 := by
              simpa using congrArg Complex.im hpoly
            have hfac : μ.im * (2 * μ.re - 9 / 25 + (3 / 5 : ℝ) * N) = 0 := by
              have h35 : (3 / 5 : ℂ) * N = (((3 / 5 : ℝ) * N : ℝ) : ℂ) := by
                norm_num [Complex.ofReal_div, Complex.ofReal_ofNat]
              have h925 : (9 / 25 : ℂ) = ((9 / 25 : ℝ) : ℂ) := by
                norm_num [Complex.ofReal_div, Complex.ofReal_ofNat]
              have h1c : (1 : ℂ) = ((1 : ℝ) : ℂ) := rfl
              have him' : (μ * (μ - (9 / 25 : ℂ)) + (3 / 5 : ℂ) * N * (μ - 1)).im =
                  μ.im * (2 * μ.re - 9 / 25 + (3 / 5 : ℝ) * N) := by
                calc (μ * (μ - (9 / 25 : ℂ)) + (3 / 5 : ℂ) * N * (μ - 1)).im
                    = (μ * (μ - ((9 / 25 : ℝ) : ℂ)) +
                        (((3 / 5 : ℝ) * N : ℝ) : ℂ) * (μ - ((1 : ℝ) : ℂ))).im := by
                      rw [h35, h925, h1c]
                  _ = μ.im * (2 * μ.re - 9 / 25 + (3 / 5 : ℝ) * N) := by
                      simp only [Complex.add_im, Complex.mul_im, Complex.sub_im, Complex.sub_re,
                        Complex.ofReal_re, Complex.ofReal_im]
                      ring
              rw [← him', him_eval]
            have h2re : 2 * μ.re - 9 / 25 + (3 / 5 : ℝ) * N = 0 :=
              (mul_eq_zero.1 hfac).resolve_left him
            have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
            linarith
        have hνre : ν.re = μ.re - 1 := by simp [μ]
        linarith
    · have hW0 : W N = 0 := by simp [W, W₀, W₁, hN]
      rw [hW0, zero_sub] at hν
      have hneg1 : (-1 : Matrix (Fin N) (Fin N) ℝ) = Matrix.diagonal (fun _ ↦ (-1 : ℝ)) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hneg1, Matrix.charpoly_diagonal, map_prod] at hν
      obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.1 hν
      rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_neg, map_one,
        sub_neg_eq_add] at hk
      have hν1 : ν = -1 := eq_neg_of_add_eq_zero_left hk
      rw [hν1]; norm_num
  have h1W_unit : ∀ N, IsUnit (1 - W N) := fun N ↦ isUnit_one_sub_of_isHurwitzStable (hW_stab N)
  have hno_margin : ¬ ∃ d > 0, ∀ᶠ N in atTop, HasSpectralStabilityMargin (W N) d := by
    rintro ⟨d, hd0, hdm⟩
    let δ : ℝ := min (d / 2) (1 / 2)
    have hδ0 : 0 < δ := lt_min (half_pos hd0) (by norm_num)
    have hδd : δ < d := (min_le_left _ _).trans_lt (half_lt_self hd0)
    have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hdm
    obtain ⟨M, hM_gt⟩ := exists_nat_gt (max (N₀ : ℝ) (4 / δ + 2))
    have hM2 : 2 ≤ M := by
      have h2r : (2 : ℝ) < M := by
        have hpos : (0 : ℝ) < 4 / δ := by positivity
        have hle : 4 / δ + 2 ≤ max (N₀ : ℝ) (4 / δ + 2) := le_max_right _ _
        linarith
      exact_mod_cast h2r.le
    have hMN₀ : N₀ ≤ M := by
      have : (N₀ : ℝ) < M := (le_max_left _ _).trans_lt hM_gt
      exact_mod_cast this.le
    have hM_δ : 4 / δ + 2 < M := (le_max_right _ _).trans_lt hM_gt
    let b : ℝ := (3 / 5 : ℝ) * M - 9 / 25
    let disc : ℝ := b ^ 2 + (12 / 5 : ℝ) * M
    have hdisc_pos : 0 ≤ disc := by positivity
    let r : ℝ := (-b + Real.sqrt disc) / 2
    have hr_root : r * (r - 9 / 25) + (3 / 5 : ℝ) * M * (r - 1) = 0 := by
      have hsq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt hdisc_pos
      calc r * (r - 9 / 25) + (3 / 5 : ℝ) * M * (r - 1)
          = ((Real.sqrt disc) ^ 2 - disc) / 4 := by dsimp only [r, b, disc]; ring
        _ = 0 := by rw [hsq, sub_self, zero_div]
    let w : Fin M → ℂ := fun i ↦
      if i.1 = 0 then ((r - 9 / 25 : ℝ) : ℂ) else if i.1 = 1 then -(12 / 25 : ℂ) else 0
    have hw_ne : w ≠ 0 := fun h ↦ by
      have h1 := congrFun h ⟨1, by omega⟩
      norm_num [w] at h1
    have hWeig : (W M).map (algebraMap ℝ ℂ) *ᵥ w = (r : ℂ) • w := by
      let i0 : Fin M := ⟨0, by omega⟩
      let i1 : Fin M := ⟨1, by omega⟩
      ext k
      rw [Matrix.mulVec, dotProduct]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
      have h1m : i1 ∈ Finset.univ.erase i0 :=
        Finset.mem_erase.2
          ⟨Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 0), Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase i0) _ h1m]
      have htail : ∑ c ∈ (Finset.univ.erase i0).erase i1,
          ((W M).map (algebraMap ℝ ℂ) k c) * w c = 0 :=
        Finset.sum_eq_zero fun c hc ↦ by
          have hc1 : c ≠ i1 := (Finset.mem_erase.1 hc).1
          have hc0 : c ≠ i0 := (Finset.mem_erase.1 (Finset.mem_erase.1 hc).2).1
          have hc0' : c.1 ≠ 0 := fun h ↦ hc0 (Fin.ext h)
          have hc1' : c.1 ≠ 1 := fun h ↦ hc1 (Fin.ext h)
          simp [w, hc0', hc1']
      rw [htail, add_zero]
      by_cases hk0 : k.1 = 0
      · have h0 : ((W M).map (algebraMap ℝ ℂ) k i0) = -(3 / 5 : ℂ) * M := by
          simp [Matrix.map_apply, hW_entry M hM2, hk0, i0]
        have h1 : ((W M).map (algebraMap ℝ ℂ) k i1) = -(4 / 5 : ℂ) * M := by
          simp [Matrix.map_apply, hW_entry M hM2, hk0, i1]
        have hrC : -(3 / 5 * (M : ℂ) * ((r : ℂ) - 9 / 25)) +
            4 / 5 * (M : ℂ) * (12 / 25) = (r : ℂ) * ((r : ℂ) - 9 / 25) := by
          have hrc0 := congrArg Complex.ofReal hr_root
          push_cast at hrc0
          linear_combination -hrc0
        rw [h0, h1]
        simp only [w, hk0, ↓reduceIte, i0, i1, Pi.smul_apply, smul_eq_mul]
        norm_num
        exact hrC
      · by_cases hk1 : k.1 = 1
        · have h0 : ((W M).map (algebraMap ℝ ℂ) k i0) = -(12 / 25 : ℂ) := by
            simp [Matrix.map_apply, hW_entry M hM2, hk1, i0]
          have h1 : ((W M).map (algebraMap ℝ ℂ) k i1) = (9 / 25 : ℂ) := by
            simp [Matrix.map_apply, hW_entry M hM2, hk1, i1]
          rw [h0, h1]
          simp only [w, hk1, ↓reduceIte, i0, i1, Pi.smul_apply, smul_eq_mul]
          push_cast; ring
        · have h0 : ((W M).map (algebraMap ℝ ℂ) k i0) = 0 := by
            simp [Matrix.map_apply, hW_entry M hM2, hk0, hk1, i0]
          have h1 : ((W M).map (algebraMap ℝ ℂ) k i1) = 0 := by
            simp [Matrix.map_apply, hW_entry M hM2, hk0, hk1, i1]
          rw [h0, h1]
          simp [w, hk0, hk1]
    have hchar : Polynomial.aeval (r : ℂ) (W M).charpoly = 0 :=
      (aeval_charpoly_eq_zero_iff_vec (W M) (r : ℂ)).2 ⟨w, hw_ne, hWeig⟩
    have hr_le : r ≤ 1 - d := by
      simpa using (hasSpectralStabilityMargin_iff (W := W M) (d := d)).1 (hN₀ M hMN₀) |>.2
        (r : ℂ) hchar
    have h1δ_lt : 1 - δ < r := by
      have hM2r : (2 : ℝ) ≤ M := by exact_mod_cast hM2
      have hlin : 2 * (1 - δ) + b > 0 := by dsimp only [b]; linarith
      have hdiff : (2 * (1 - δ) + b) ^ 2 < disc := by
        have hMδ' : 4 < (M : ℝ) * δ := by
          have : 4 / δ < M := by linarith
          exact (div_lt_iff₀ hδ0).1 this
        have h1δ2 : 4 * (1 - δ) ^ 2 ≤ 4 := by nlinarith
        dsimp only [b, disc]
        nlinarith
      have hsqrt : 2 * (1 - δ) + b < Real.sqrt disc :=
        Real.lt_sqrt_of_sq_lt hdiff
      dsimp only [r]
      linarith
    linarith
  refine ⟨D, W₀, W₁, W, eventually_atTop.2 ⟨2, fun N hN ↦ ⟨rfl, hD_svd N hN⟩⟩, ?_,
    eventually_atTop.2 ⟨2, fun N hN ↦ hP_sv N hN⟩,
    fun N ↦ ⟨hW₁_norm N, hW_stab N, h1W_unit N⟩, hno_margin, fun hC ↦ ?_⟩
  · exact (tendsto_natCast_atTop_atTop (R := ℝ)).congr fun N ↦ by
      by_cases h : 2 ≤ N <;> simp [D, h]
  · rw [isLowDimCovarianceSeq_iff]
    refine ⟨1, le_rfl, eventually_ge_atTop 2, ?_, ?_⟩
    · filter_upwards [eventually_ge_atTop 2] with N hN k hk hkr
      obtain rfl : k = 0 := by omega
      have hNpos : (0 : ℝ) < (25 / 16 : ℝ) * (N : ℝ) ^ 2 := by positivity
      exact hNpos.trans (noMargin_inv_eigenvalues₀ hN (hW_entry N hN) (hC N)).1
    · intro k j hk hj
      obtain rfl : k = 0 := by omega
      have hbound : Tendsto (fun N : ℕ ↦ (16 / 25 : ℝ) / (N : ℝ) ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
      refine squeeze_zero' (Eventually.of_forall fun N ↦ by
        split_ifs with h
        · exact div_nonneg (eigenvalues₀_mul_transpose_self_nonneg ((1 - W N)⁻¹) (hC N) _)
            (eigenvalues₀_mul_transpose_self_nonneg ((1 - W N)⁻¹) (hC N) _)
        · exact le_rfl) ?_ hbound
      filter_upwards [eventually_ge_atTop (max 2 (j + 1))] with N hNbig
      have hN : 2 ≤ N := le_trans (le_max_left _ _) hNbig
      have hjN : j < N := lt_of_lt_of_le (Nat.lt_succ_self j) (le_trans (le_max_right _ _) hNbig)
      have h0N : 0 < N := by omega
      rw [dite_eq_left ⟨hjN, h0N⟩]
      obtain ⟨hden_lb, hlamj⟩ := noMargin_inv_eigenvalues₀ hN (hW_entry N hN) (hC N)
      have hnum : (hC N).eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm ⟨j, hjN⟩) ≤ 1 :=
        hlamj j (by omega) hjN
      have hden_pos : (0 : ℝ) < (25 / 16 : ℝ) * (N : ℝ) ^ 2 := by positivity
      have hdiv := div_le_div₀ zero_le_one hnum hden_pos hden_lb.le
      refine hdiv.trans_eq ?_
      field_simp [(by positivity : (N : ℝ) ≠ 0)]

/-- **Sharpness of `‖W₁‖ ≤ ρ < 1`**: taking `W₀ = -N • e₀ e₀ᵀ` (symmetric EP, `σ₀(P) = 1`) and
`W₁` the upper-triangular forward shift on `{1, …, N - 1}` gives `‖W₁‖ = 1`, uniform spectral
stability margin `d = 1`, and `(1 - W N).singularValues (N - 1) → 0`. -/
theorem alignment_sharpness_norm_one_witness :
    ∃ (D : (N : ℕ) → CompactSVD N N 1)
      (W₀ W₁ W : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ),
      (∀ᶠ N in atTop, W N = W₀ N + W₁ N ∧ (D N).IsCompactSVD (W₀ N)) ∧
      Tendsto (fun N ↦ (D N).s 0) atTop atTop ∧
      (∀ᶠ N in atTop, ((D N).Vᵀ * (D N).U).toEuclideanLin.singularValues 0 = 1) ∧
      (∀ᶠ N in atTop, ‖W₁ N‖ = 1) ∧
      (∀ N, HasSpectralStabilityMargin (W N) 1) ∧
      Tendsto (fun N ↦ (1 - W N).toEuclideanLin.singularValues (N - 1)) atTop (𝓝 0) := by
  let D : (N : ℕ) → CompactSVD N N 1 := fun N ↦
    if hN : 3 ≤ N then
      let e0 := basisVec N ⟨0, by omega⟩
      ⟨Matrix.of (fun i _ ↦ e0 i), fun _ ↦ (N : ℝ), Matrix.of (fun j _ ↦ -e0 j)⟩
    else ⟨0, fun _ ↦ (N : ℝ), 0⟩
  let W₀ : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ := fun N ↦ if 3 ≤ N then (D N).eval else 0
  let W₁ : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ := fun N ↦
    if 3 ≤ N then Matrix.of fun i j ↦ if 1 ≤ i.1 ∧ i.1 + 1 = j.1 then 1 else 0 else 0
  let W : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ := fun N ↦ W₀ N + W₁ N
  have hD_svd : ∀ N, 3 ≤ N → (D N).IsCompactSVD (W₀ N) := fun N hN ↦ by
    simp only [W₀, hN, ↓reduceIte]
    rw [CompactSVD.isCompactSVD_iff]
    refine ⟨?_, ?_, fun _ ↦ by simp [D, hN], rfl⟩
    · ext i j; fin_cases i; fin_cases j
      simp [D, hN, Matrix.mul_apply, basisVec_apply]
    · ext i j; fin_cases i; fin_cases j
      simp [D, hN, Matrix.mul_apply, basisVec_apply]
  have hP_sv : ∀ N, 3 ≤ N → ((D N).Vᵀ * (D N).U).toEuclideanLin.singularValues 0 = 1 :=
    fun N hN ↦ by
      have hP : (D N).Vᵀ * (D N).U = (-1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        ext i j; fin_cases i; fin_cases j
        simp [D, hN, Matrix.mul_apply, basisVec_apply]
      rw [hP, map_smul, LinearMap.singularValues_smul, Finsupp.smul_apply, smul_eq_mul,
        Real.norm_eq_abs, abs_neg, abs_one, one_mul, singularValues_one_fin1]
  have hW₁_norm : ∀ N, 3 ≤ N → ‖W₁ N‖ = 1 := fun N hN ↦ by
    refine le_antisymm ?_ ?_
    · rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [one_mul]
      change ‖WithLp.toLp 2 (W₁ N *ᵥ x.ofLp)‖ ≤ ‖x‖
      have hsq : ‖WithLp.toLp 2 (W₁ N *ᵥ x.ofLp)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [norm_toLp_sq_eq_dot, dotProduct, EuclideanSpace.real_norm_sq_eq]
        have hrow : ∀ i : Fin N, (W₁ N *ᵥ x.ofLp) i * (W₁ N *ᵥ x.ofLp) i =
            if h : 1 ≤ i.1 ∧ i.1 + 1 < N then x ⟨i.1 + 1, h.2⟩ ^ 2 else 0 := fun i ↦ by
          rw [Matrix.mulVec, dotProduct]
          by_cases hi : 1 ≤ i.1 ∧ i.1 + 1 < N
          · have hsum : ∑ j : Fin N, W₁ N i j * x j = x ⟨i.1 + 1, hi.2⟩ := by
              rw [Finset.sum_eq_single ⟨i.1 + 1, hi.2⟩]
              · simp [W₁, hN, hi.1]
              · intro j _ hj
                have hj' : i.1 + 1 ≠ j.1 := fun he ↦ hj (Fin.ext he.symm)
                simp [W₁, hN, hj']
              · intro hm; exact absurd (Finset.mem_univ _) hm
            rw [hsum, dite_eq_left hi, sq]
          · have hsum : ∑ j : Fin N, W₁ N i j * x j = 0 := Finset.sum_eq_zero fun j _ ↦ by
              by_cases hj : 1 ≤ i.1 ∧ i.1 + 1 = j.1
              · exact absurd ⟨hj.1, hj.2 ▸ j.2⟩ hi
              · simp [W₁, hN, hj]
            rw [hsum, zero_mul, dite_eq_right hi]
        simp_rw [hrow]
        let f : Fin N → Fin N := fun i ↦ if h : i.1 + 1 < N then ⟨i.1 + 1, h⟩ else ⟨0, by omega⟩
        let S := Finset.univ.filter (fun i : Fin N ↦ 1 ≤ i.1 ∧ i.1 + 1 < N)
        have hinj : Set.InjOn f S := fun a ha b hb hab ↦ by
          have ha' := (Finset.mem_filter.1 ha).2
          have hb' := (Finset.mem_filter.1 hb).2
          simp only [f, ha'.2, ↓reduceDIte, hb'.2] at hab
          exact Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
        calc ∑ i : Fin N, (if h : 1 ≤ i.1 ∧ i.1 + 1 < N then x ⟨i.1 + 1, h.2⟩ ^ 2 else 0)
            = ∑ i ∈ S, x (f i) ^ 2 := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              by_cases hi' : 1 ≤ i.1 ∧ i.1 + 1 < N
              · simp [f, hi']
              · simp [hi']
          _ = ∑ j ∈ S.image f, x j ^ 2 := by
              rw [Finset.sum_image hinj]
          _ ≤ ∑ j : Fin N, x j ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq
    · let e1 := basisVec N ⟨1, by omega⟩
      let e2 := basisVec N ⟨2, by omega⟩
      have hmul : W₁ N *ᵥ e2 = e1 := by
        ext i; rw [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single ⟨2, by omega⟩]
        · by_cases hi : i = ⟨1, by omega⟩
          · subst hi; simp [W₁, hN, e1, e2]
          · have hi1 : i.1 ≠ 1 := fun h ↦ hi (Fin.ext h)
            simp [W₁, hN, e1, e2, hi, hi1]
        · intro j _ hj; simp [e2, hj]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hle := norm_toLp_mulVec_le (W₁ N) e2
      rw [hmul, norm_toLp_basisVec, norm_toLp_basisVec, mul_one] at hle
      exact hle
  have hW_entry_0 : ∀ (N : ℕ) (hN : 3 ≤ N) (c : Fin N), W N ⟨0, by omega⟩ c =
      if c.1 = 0 then -(N : ℝ) else 0 := fun N hN c ↦ by
    have h0N : 0 < N := by omega
    by_cases hc0 : c.1 = 0
    · have hc_eq : c = ⟨0, h0N⟩ := Fin.ext hc0
      rw [hc_eq]
      simp [W, W₀, W₁, D, hN, CompactSVD.eval_apply, basisVec_apply]
    · have hc_ne : c ≠ ⟨0, h0N⟩ := fun h ↦ hc0 (congrArg Fin.val h)
      simp [W, W₀, W₁, D, hN, CompactSVD.eval_apply, hc0, hc_ne, basisVec_apply]
  have hW_entry_ge1 : ∀ N, 3 ≤ N → ∀ r : Fin N, r.1 ≠ 0 → ∀ c : Fin N, W N r c =
      if r.1 + 1 = c.1 then 1 else 0 := fun N hN r hr0 c ↦ by
    have hr_ne : r ≠ ⟨0, by omega⟩ := fun h ↦ hr0 (congrArg Fin.val h)
    by_cases hrc : r.1 + 1 = c.1
    · simp [W, W₀, W₁, D, hN, CompactSVD.eval_apply, hr_ne, hrc, show 1 ≤ r.1 by omega,
        basisVec_apply]
    · simp [W, W₀, W₁, D, hN, CompactSVD.eval_apply, hr_ne, hrc, basisVec_apply]
  have hmargin : ∀ N, HasSpectralStabilityMargin (W N) 1 := fun N ↦ by
    rw [hasSpectralStabilityMargin_iff]
    refine ⟨one_pos, fun μ hμ ↦ ?_⟩
    by_cases hN : 3 ≤ N
    · obtain ⟨w, hw, hmw⟩ := (aeval_charpoly_eq_zero_iff_vec (W N) μ).1 hμ
      have hrow : ∀ r : Fin N, ((W N).map (algebraMap ℝ ℂ) *ᵥ w) r =
          if r.1 = 0 then -(N : ℂ) * w ⟨0, by omega⟩
          else if hlt : r.1 + 1 < N then w ⟨r.1 + 1, hlt⟩
          else 0 := fun r ↦ by
        rw [Matrix.mulVec, dotProduct]
        by_cases hr0 : r.1 = 0
        · have hr_eq : r = ⟨0, by omega⟩ := Fin.ext hr0
          rw [hr_eq, Finset.sum_eq_single ⟨0, by omega⟩]
          · simp [Matrix.map_apply, hW_entry_0 N hN]
          · intro c _ hc
            have hc0 : c.1 ≠ 0 := fun h ↦ hc (Fin.ext h)
            simp [Matrix.map_apply, hW_entry_0 N hN, hc0]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · by_cases hlt : r.1 + 1 < N
          · rw [Finset.sum_eq_single ⟨r.1 + 1, hlt⟩]
            · simp [Matrix.map_apply, hW_entry_ge1 N hN r hr0, hr0, hlt]
            · intro c _ hc
              have hc' : r.1 + 1 ≠ c.1 := fun h ↦ hc (Fin.ext h.symm)
              simp [Matrix.map_apply, hW_entry_ge1 N hN r hr0, hc']
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · rw [ite_eq_right hr0, dite_eq_right hlt]
            refine Finset.sum_eq_zero fun c _ ↦ ?_
            have hc' : r.1 + 1 ≠ c.1 := fun h ↦ hlt (h ▸ c.2)
            simp [Matrix.map_apply, hW_entry_ge1 N hN r hr0, hc']
      by_cases hμ0 : μ = 0
      · rw [hμ0]; norm_num
      · have hw_tail : ∀ d : ℕ, ∀ r : Fin N, 1 ≤ r.1 → N - r.1 ≤ d → w r = 0 := by
          intro d
          induction d with
          | zero => intro r _ hle; omega
          | succ d ih =>
            intro r hr1 hle
            have hrr := congrFun hmw r
            rw [hrow r, ite_eq_right (by omega : r.1 ≠ 0)] at hrr
            by_cases hlt : r.1 + 1 < N
            · rw [dite_eq_left hlt] at hrr
              have h1 : N ≤ d + 1 + r.1 :=
                Nat.sub_le_iff_le_add.1 (Nat.succ_eq_add_one d ▸ hle)
              have hd_sub : N - (r.1 + 1) ≤ d := Nat.sub_le_iff_le_add.2 (by linarith)
              have hnext : w ⟨r.1 + 1, hlt⟩ = 0 :=
                ih ⟨r.1 + 1, hlt⟩ (Nat.le_add_left 1 r.1) hd_sub
              rw [hnext] at hrr
              exact (mul_eq_zero.1 hrr.symm).resolve_left hμ0
            · rw [dite_eq_right hlt] at hrr
              exact (mul_eq_zero.1 hrr.symm).resolve_left hμ0
        have hw0_ne : w ⟨0, by omega⟩ ≠ 0 := fun hw0 ↦ by
          apply hw; ext r
          by_cases hr0 : r.1 = 0
          · rw [show r = ⟨0, by omega⟩ from Fin.ext hr0]; exact hw0
          · exact hw_tail N r (by omega) (by omega)
        have h0 := congrFun hmw ⟨0, by omega⟩
        rw [hrow ⟨0, by omega⟩, ite_eq_left rfl] at h0
        simp only [Pi.smul_apply, smul_eq_mul] at h0
        have hμN : μ = -(N : ℂ) :=
          (mul_eq_zero.1 (by linear_combination -h0 : (μ + (N : ℂ)) * w ⟨0, by omega⟩ = 0))
            |>.resolve_right hw0_ne |> eq_neg_of_add_eq_zero_left
        rw [hμN]; norm_num
    · have hW0 : W N = 0 := by simp [W, W₀, W₁, hN]
      by_cases hN0 : N = 0
      · subst hN0
        simp [Matrix.charpoly, Matrix.det_isEmpty] at hμ
      · have : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero hN0⟩⟩
        rw [hW0, Matrix.charpoly_zero, map_pow, Polynomial.aeval_X] at hμ
        have hμ0 : μ = 0 := eq_zero_of_pow_eq_zero hμ
        rw [hμ0]; norm_num
  have hsmall : Tendsto (fun N ↦ (1 - W N).toEuclideanLin.singularValues (N - 1)) atTop (𝓝 0) := by
    let y (N : ℕ) : Fin N → ℝ := fun i ↦
      if i.1 = 0 then 0 else (Real.sqrt ((N : ℝ) - 1))⁻¹
    have hbound : Tendsto (fun N : ℕ ↦ (Real.sqrt ((N : ℝ) - 1))⁻¹) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun N : ℕ ↦ Real.sqrt ((N : ℝ) - 1)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      exact tendsto_inv_atTop_zero.comp hdiv
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ LinearMap.singularValues_nonneg _ _)
      ?_ hbound
    filter_upwards [eventually_ge_atTop 3] with N hN
    have hN1r : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (3 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have hy_norm : ‖WithLp.toLp 2 (y N)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_toLp_sq_eq_dot, dotProduct]
      let i0 : Fin N := ⟨0, by omega⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
      have h0y : y N i0 * y N i0 = 0 := by simp [y, i0]
      have hrest : ∑ i ∈ Finset.univ.erase i0, y N i * y N i =
          (N - 1 : ℕ) * (((Real.sqrt ((N : ℝ) - 1))⁻¹) ^ 2) := by
        have hconst : ∀ i ∈ Finset.univ.erase i0,
            y N i * y N i = ((Real.sqrt ((N : ℝ) - 1))⁻¹) ^ 2 := fun i hi ↦ by
          have hi0 : i.1 ≠ 0 := fun h ↦ (Finset.mem_erase.1 hi).1 (Fin.ext h)
          simp [y, hi0, sq]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      rw [h0y, zero_add, hrest]
      rw [inv_pow, Real.sq_sqrt hN1r.le, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      exact mul_inv_cancel₀ hN1r.ne'
    have h1Wy : (1 - W N) *ᵥ y N =
        (Real.sqrt ((N : ℝ) - 1))⁻¹ • basisVec N ⟨N - 1, by omega⟩ := by
      ext i
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
      by_cases hi0 : i.1 = 0
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        have hW0y : ∑ c : Fin N, W N i c * y N c = 0 := by
          rw [hi_eq, Finset.sum_eq_single ⟨0, by omega⟩]
          · simp [y]
          · intro c _ hc
            have hc0 : c.1 ≠ 0 := fun h ↦ hc (Fin.ext h)
            simp [hW_entry_0 N hN, hc0]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        have hine : i ≠ ⟨N - 1, by omega⟩ := fun h ↦ by
          have hv := congrArg Fin.val h
          dsimp at hv
          omega
        rw [hW0y]
        simp [y, hi0, hine]
      · by_cases hiL : i.1 = N - 1
        · have hWy : ∑ c : Fin N, W N i c * y N c = 0 := Finset.sum_eq_zero fun c _ ↦ by
            have hne : i.1 + 1 ≠ c.1 := by omega
            simp [hW_entry_ge1 N hN i hi0, hne]
          have hieq : i = ⟨N - 1, by omega⟩ := Fin.ext hiL
          rw [hWy]
          simp [y, hieq]
          omega
        · have hlt : i.1 + 1 < N := by omega
          have hWy : ∑ c : Fin N, W N i c * y N c = (Real.sqrt ((N : ℝ) - 1))⁻¹ := by
            rw [Finset.sum_eq_single ⟨i.1 + 1, hlt⟩]
            · simp [hW_entry_ge1 N hN i hi0, y]
            · intro c _ hc
              have hc' : i.1 + 1 ≠ c.1 := fun h ↦ hc (Fin.ext h.symm)
              simp [hW_entry_ge1 N hN i hi0, hc']
            · intro hm; exact absurd (Finset.mem_univ _) hm
          have hine : i ≠ ⟨N - 1, by omega⟩ := fun h ↦ hiL (congrArg Fin.val h)
          rw [hWy]
          simp [y, hi0, hine]
    have hnorm := last_singularValue_mul_norm_le (by omega : 1 ≤ N) (1 - W N) (y N)
    rw [hy_norm, mul_one, h1Wy, WithLp.toLp_smul, norm_smul, norm_toLp_basisVec, mul_one,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hnorm
    exact hnorm
  refine ⟨D, W₀, W₁, W, eventually_atTop.2 ⟨3, fun N hN ↦ ⟨rfl, hD_svd N hN⟩⟩, ?_,
    eventually_atTop.2 ⟨3, fun N hN ↦ hP_sv N hN⟩,
    eventually_atTop.2 ⟨3, fun N hN ↦ hW₁_norm N hN⟩, hmargin, hsmall⟩
  exact (tendsto_natCast_atTop_atTop (R := ℝ)).congr fun N ↦ by
    by_cases h : 3 ≤ N <;> simp [D, h]

end SharpnessWitnesses

end Papers.arxiv_2504_13727
