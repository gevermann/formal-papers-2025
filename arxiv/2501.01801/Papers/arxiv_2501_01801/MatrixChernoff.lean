module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David P. Woodruff, Taisuke Yasuda, "John
   Ellipsoids via Lazy Updates", arXiv:2501.01801, https://arxiv.org/abs/2501.01801. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01801.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Data.Matrix.Block
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Entropy
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.StrongSubadditivity
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Lieb's Concavity Theorem and Matrix Chernoff Bounds for Rank-1 Sampling

This module establishes Lieb's concavity theorem directly from TauCeti's data processing inequality
for quantum relative entropy (`Matrix.PosDef.relativeEntropy_partialTraceRight_le`) and Klein's
inequality (`Matrix.PosSemidef.re_trace_sub_trace_le_relativeEntropy`), and deduces Tropp's
Matrix Chernoff bound for sums of independent rank-1 Bernoulli-sampled positive semidefinite
matrices, together with the scalar Bernoulli cardinality Chernoff bound.

## Main results

* `Papers.arxiv_2501_01801.lieb_concavity_sum`: finite-sum form of Lieb's concavity theorem.
* `Papers.arxiv_2501_01801.tropp_master_mgf_bound`: Tropp's master MGF bound for independent
  Bernoulli-indexed symmetric random matrices.
* `Papers.arxiv_2501_01801.matrix_chernoff_rank1_bernoulli`: two-sided Matrix Chernoff bound
  for independent rank-1 Bernoulli sampling.
* `Papers.arxiv_2501_01801.bernoulli_card_tail`: scalar Chernoff upper tail for the number of
  sampled coordinates.
-/

public section

namespace Papers.arxiv_2501_01801

open scoped Matrix ComplexOrder

/-! ### Section 1: Matrix exponential and functional-calculus helpers -/

private theorem trace_exp_smul_eq_sum_exp_eigenvalues {m : Type*} [Fintype m] [DecidableEq m]
    {𝕜 : Type*} [RCLike 𝕜] {A : Matrix m m 𝕜} (hA : A.IsHermitian) (c : ℝ) :
    (NormedSpace.exp ((c : 𝕜) • A)).trace =
      ∑ i : m, ((Real.exp (c * hA.eigenvalues i) : ℝ) : 𝕜) := by
  let U : Matrix m m 𝕜 := (hA.eigenvectorUnitary : Matrix m m 𝕜)
  have hU_inv : U⁻¹ = star U := by
    apply Matrix.inv_eq_right_inv
    simp [U]
  have hU_unit : IsUnit U := by
    refine ⟨⟨U, star U, by simp [U], by simp [U]⟩, rfl⟩
  have hspec : (c : 𝕜) • A = U *
      Matrix.diagonal (fun i ↦ ((c * hA.eigenvalues i : ℝ) : 𝕜)) * U⁻¹ := by
    have h := hA.spectral_theorem
    have h1 : A = U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * U⁻¹ := by
      simpa [U, hU_inv, Unitary.conjStarAlgAut_apply] using h
    conv_lhs => rw [h1]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext a b
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  have hexp : NormedSpace.exp ((c : 𝕜) • A) = U *
      NormedSpace.exp (Matrix.diagonal (fun i ↦ ((c * hA.eigenvalues i : ℝ) : 𝕜))) * U⁻¹ := by
    conv_lhs => rw [hspec]
    exact Matrix.exp_conj U _ hU_unit
  rw [hexp, Matrix.trace_mul_cycle]
  have hinv : U⁻¹ * U = 1 := by
    rw [hU_inv]; simp [U]
  rw [hinv, Matrix.one_mul, Matrix.exp_diagonal]
  simp only [Matrix.trace_diagonal, Pi.coe_exp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.exp_ofReal]

private theorem re_trace_exp_eq_sum_exp_eigenvalues {m : Type*} [Fintype m] [DecidableEq m]
    {𝕜 : Type*} [RCLike 𝕜] {A : Matrix m m 𝕜} (hA : A.IsHermitian) :
    RCLike.re (NormedSpace.exp A).trace = ∑ i : m, Real.exp (hA.eigenvalues i) := by
  have h := trace_exp_smul_eq_sum_exp_eigenvalues hA 1
  simp only [RCLike.ofReal_one, one_smul, one_mul] at h
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by simp

private theorem trace_exp_real_smul_eq_sum {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) (c : ℝ) :
    (NormedSpace.exp (c • A)).trace = ∑ i : m, Real.exp (c * hA.eigenvalues i) := by
  simpa using trace_exp_smul_eq_sum_exp_eigenvalues (𝕜 := ℝ) hA c

private theorem trace_exp_le_of_posSemidef_sub {m : Type*} [Fintype m] [DecidableEq m]
    {𝕜 : Type*} [RCLike 𝕜] {A B : Matrix m m 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hBA : (B - A).PosSemidef) :
    RCLike.re (NormedSpace.exp A).trace ≤ RCLike.re (NormedSpace.exp B).trace := by
  rw [re_trace_exp_eq_sum_exp_eigenvalues hA, re_trace_exp_eq_sum_exp_eigenvalues hB]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))
  rw [← Equiv.sum_comp e, ← Equiv.sum_comp e]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [hA.eigenvalues_apply_equivOfCardEq i, hB.eigenvalues_apply_equivOfCardEq i]
  apply Real.exp_le_exp.mpr
  have hcard : 0 < Fintype.card m := Fin.pos i
  let jlast : Fin (Fintype.card m) := ⟨Fintype.card m - 1, by omega⟩
  have hle := hA.le_eigenvalues₀_add hBA.isHermitian (i := i) (j := jlast) (k := i) (by
    dsimp only [jlast]; omega)
  have hsum : A + (B - A) = B := add_sub_cancel A B
  have heq : (hA.add hBA.isHermitian).eigenvalues₀ i = hB.eigenvalues₀ i := by
    congr 1
  have hnn : 0 ≤ hBA.isHermitian.eigenvalues₀ jlast := hBA.eigenvalues₀_nonneg jlast
  linarith [hle, heq, hnn]

private theorem map_ofReal_isHermitian {m : Type*} {A : Matrix m m ℝ} (hA : A.IsHermitian) :
    (A.map Complex.ofReal).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
  have h := congrFun (congrFun hA.eq i) j
  simp only [Matrix.conjTranspose_apply, star_trivial] at h
  exact congrArg Complex.ofReal h

private theorem map_ofReal_posSemidef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) : (A.map Complex.ofReal).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨map_ofReal_isHermitian hA.isHermitian, fun x ↦ ?_⟩
  let u : Fin d → ℝ := fun i ↦ (x i).re
  let v : Fin d → ℝ := fun i ↦ (x i).im
  have hsymm : Aᵀ = A := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian
  have hcross : u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, dotProduct_comm]
  have hval : star x ⬝ᵥ ((A.map Complex.ofReal) *ᵥ x) =
      (((u ⬝ᵥ (A *ᵥ u) + v ⬝ᵥ (A *ᵥ v)) : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Complex.star_def,
      Finset.mul_sum]
    rw [Complex.ofReal_add]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul]
    have h0 : ∑ i : Fin d, ∑ j : Fin d,
        ((u i * (A i j * v j) - v i * (A i j * u j)) : ℝ) = 0 := by
      have h1 : ∑ i : Fin d, ∑ j : Fin d, u i * (A i j * v j) = u ⬝ᵥ (A *ᵥ v) := by
        simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
      have h2 : ∑ i : Fin d, ∑ j : Fin d, v i * (A i j * u j) = v ⬝ᵥ (A *ᵥ u) := by
        simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
      simp only [Finset.sum_sub_distrib, h1, h2, hcross, sub_self]
    apply Complex.ext
    · simp only [Complex.re_sum, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, mul_zero, sub_zero, zero_mul,
        neg_mul, sub_neg_eq_add, add_zero, u, v]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
    · simp only [Complex.im_sum, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, mul_zero, zero_mul, add_zero,
        sub_zero, neg_mul]
      calc ∑ i : Fin d, ∑ j : Fin d,
            ((x i).re * (A i j * (x j).im) + -((x i).im * (A i j * (x j).re)))
          = ∑ i : Fin d, ∑ j : Fin d, (u i * (A i j * v j) - v i * (A i j * u j)) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            dsimp only [u, v]; ring
        _ = 0 := h0
        _ = _ := by simp
  rw [hval]
  have hu : 0 ≤ u ⬝ᵥ (A *ᵥ u) := by simpa using hA.dotProduct_mulVec_nonneg u
  have hv : 0 ≤ v ⬝ᵥ (A *ᵥ v) := by simpa using hA.dotProduct_mulVec_nonneg v
  exact RCLike.nonneg_iff.mpr ⟨by simpa using add_nonneg hu hv, by simp⟩

private theorem map_ofReal_pow {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (k : ℕ) :
    (A.map Complex.ofReal) ^ k = (A ^ k).map Complex.ofReal := by
  induction k with
  | zero =>
    ext i j; by_cases hij : i = j <;> simp [hij]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    ext i j
    simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

private theorem exp_map_ofReal {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℝ) :
    NormedSpace.exp (A.map Complex.ofReal) = (NormedSpace.exp A).map Complex.ofReal := by
  ext i j
  have hC := Matrix.exp_series_hasSum_exp_apply (A.map Complex.ofReal) i j
  have hR := Matrix.exp_series_hasSum_exp_apply A i j
  have hR' := hR.map (Complex.ofRealHom : ℝ →+ ℂ) Complex.continuous_ofReal
  have hcongr : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((A.map Complex.ofReal) ^ k) i j)
      (Complex.ofReal (NormedSpace.exp A i j)) := by
    refine hR'.congr_fun fun k ↦ ?_
    simp only [Function.comp_apply, map_ofReal_pow A k, Matrix.map_apply]
    simp [Rat.smul_def]
  exact hC.unique hcongr

private theorem re_trace_exp_map_ofReal {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) :
    RCLike.re (NormedSpace.exp (A.map Complex.ofReal)).trace = (NormedSpace.exp A).trace := by
  rw [exp_map_ofReal]
  simp [Matrix.trace]

private theorem exp_smul_vecMulVec {m : Type*} [Fintype m] [DecidableEq m]
    (u : m → ℝ) (c : ℝ) :
    NormedSpace.exp (c • Matrix.vecMulVec u u) =
      1 + (if u ⬝ᵥ u = 0 then (0 : ℝ) else (Real.exp (c * (u ⬝ᵥ u)) - 1) / (u ⬝ᵥ u)) •
        Matrix.vecMulVec u u := by
  set s : ℝ := u ⬝ᵥ u
  by_cases hs : s = 0
  · have hu : u = 0 := by
      ext i
      have hsum : ∑ j : m, u j ^ 2 = 0 := by simpa [s, dotProduct, sq] using hs
      have hle := Finset.single_le_sum (f := fun j ↦ u j ^ 2)
        (fun j _ ↦ sq_nonneg (u j)) (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp (by linarith [sq_nonneg (u i)])
    subst hu
    have hvec0 : Matrix.vecMulVec (0 : m → ℝ) (0 : m → ℝ) = 0 := by
      ext a b; simp [Matrix.vecMulVec_apply]
    rw [hvec0]
    simp [hs]
  · simp only [hs, ↓reduceIte]
    have hpow : ∀ k : ℕ, (c • Matrix.vecMulVec u u) ^ (k + 1) =
        (c ^ (k + 1) * s ^ k) • Matrix.vecMulVec u u := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        have hvv : Matrix.vecMulVec u u * Matrix.vecMulVec u u = s • Matrix.vecMulVec u u := by
          ext i j
          simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
            s, dotProduct]
          calc ∑ r : m, u i * u r * (u r * u j)
              = (∑ r : m, u r * u r) * (u i * u j) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun r _ ↦ by ring
            _ = _ := rfl
        rw [hvv, smul_smul]
        congr 1; ring
    ext i j
    have hhas := Matrix.exp_series_hasSum_exp_apply (c • Matrix.vecMulVec u u) i j
    have hreal : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * (c * s) ^ k) (Real.exp (c * s)) := by
      simpa [Real.exp_eq_exp_ℝ, div_eq_inv_mul] using
        (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (c * s))
    have hshift : HasSum (fun k : ℕ ↦ ((k + 1).factorial : ℝ)⁻¹ * (c * s) ^ (k + 1))
        (Real.exp (c * s) - 1) := by
      have h1 := (hasSum_nat_add_iff' 1).mpr hreal
      simpa using h1
    have hscaled : HasSum
        (fun k : ℕ ↦ ((k + 1).factorial : ℝ)⁻¹ * (c ^ (k + 1) * s ^ k) * (u i * u j))
        (((Real.exp (c * s) - 1) / s) * (u i * u j)) := by
      have h2 := hshift.mul_right ((u i * u j) / s)
      have h3 : ((Real.exp (c * s) - 1) * (u i * u j / s)) =
          ((Real.exp (c * s) - 1) / s) * (u i * u j) := by ring
      rw [h3] at h2
      refine h2.congr_fun fun k ↦ ?_
      rw [mul_pow, pow_succ]
      field_simp [hs]
      ring
    have h0 := (hasSum_nat_add_iff' 1).mpr hhas
    have hcongr : HasSum
        (fun k : ℕ ↦ ((k + 1).factorial : ℝ)⁻¹ * (c ^ (k + 1) * s ^ k) * (u i * u j))
        (NormedSpace.exp (c • Matrix.vecMulVec u u) i j - (1 : Matrix m m ℝ) i j) := by
      have hsub : NormedSpace.exp (c • Matrix.vecMulVec u u) i j -
          ∑ k ∈ Finset.range 1, (k.factorial⁻¹ : ℚ) • ((c • Matrix.vecMulVec u u) ^ k) i j =
          NormedSpace.exp (c • Matrix.vecMulVec u u) i j - (1 : Matrix m m ℝ) i j := by
        simp
      rw [hsub] at h0
      refine h0.congr_fun fun k ↦ ?_
      rw [hpow k]
      simp [Rat.smul_def, Matrix.vecMulVec_apply, mul_assoc]
    have heq := hcongr.unique hscaled
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
    linarith

private theorem cfc_log_smul_pos {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.PosDef) {c : ℝ} (hc : 0 < c) :
    cfc Real.log ((c : ℂ) • A) = ((Real.log c : ℝ) : ℂ) • (1 : Matrix m m ℂ) + cfc Real.log A := by
  have hH1 : (((Real.log c : ℝ) : ℂ) • (1 : Matrix m m ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp
  have hH2 : (cfc Real.log A).IsHermitian :=
    IsSelfAdjoint.cfc (f := Real.log) (a := A)
  have hcomm : Commute (((Real.log c : ℝ) : ℂ) • (1 : Matrix m m ℂ)) (cfc Real.log A) := by
    simp [Commute, SemiconjBy]
  have hexp : NormedSpace.exp (((Real.log c : ℝ) : ℂ) • (1 : Matrix m m ℂ) + cfc Real.log A) =
      (c : ℂ) • A := by
    rw [Matrix.exp_add_of_commute _ _ hcomm, hA.exp_cfc_log]
    have h1 : NormedSpace.exp (((Real.log c : ℝ) : ℂ) • (1 : Matrix m m ℂ)) =
        ((c : ℂ) • (1 : Matrix m m ℂ)) := by
      have hd : (((Real.log c : ℝ) : ℂ) • (1 : Matrix m m ℂ)) =
          Matrix.diagonal (fun _ : m ↦ ((Real.log c : ℝ) : ℂ)) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hd, Matrix.exp_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Pi.coe_exp, Matrix.smul_apply, Matrix.one_apply_eq,
          smul_eq_mul, mul_one]
        rw [← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp, Real.exp_log hc]
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    rw [h1, Matrix.smul_mul, Matrix.one_mul]
  rw [← hexp]
  exact (hH1.add hH2).cfc_log_exp

/-! ### Section 2: Block-diagonal functional calculus, joint convexity, and Lieb's theorem -/

private theorem blockDiagonal_isHermitian {m ι : Type*} [DecidableEq ι]
    {X : ι → Matrix m m ℂ} (hX : ∀ k, (X k).IsHermitian) :
    (Matrix.blockDiagonal X).IsHermitian := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [Matrix.conjTranspose_apply, Matrix.blockDiagonal_apply]
  split_ifs with h1 h2 h2
  · cases h1
    have h := congrFun (congrFun (hX k).eq i) j
    simpa [Matrix.conjTranspose_apply] using h
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

private theorem blockDiagonal_posDef {m ι : Type*} [Finite m] [Finite ι] [DecidableEq ι]
    {X : ι → Matrix m m ℂ} (hX : ∀ k, (X k).PosDef) :
    (Matrix.blockDiagonal X).PosDef := by
  have : Fintype m := Fintype.ofFinite m
  have : Fintype ι := Fintype.ofFinite ι
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨blockDiagonal_isHermitian (fun k ↦ (hX k).isHermitian), fun v hv ↦ ?_⟩
  have hsum : star v ⬝ᵥ (Matrix.blockDiagonal X *ᵥ v) =
      ∑ k : ι, star (fun i ↦ v (i, k)) ⬝ᵥ (X k *ᵥ fun i ↦ v (i, k)) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type,
      Matrix.blockDiagonal_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single k]
    · simp
    · intro l _ hlk; simp [Ne.symm hlk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hsum]
  have hex : ∃ k : ι, (fun i ↦ v (i, k)) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv
    ext ⟨i, k⟩
    exact congrFun (hall k) i
  rcases hex with ⟨k0, hk0⟩
  have hpos_k0 : 0 < star (fun i ↦ v (i, k0)) ⬝ᵥ (X k0 *ᵥ fun i ↦ v (i, k0)) :=
    (Matrix.posDef_iff_dotProduct_mulVec.mp (hX k0)).2 hk0
  have hnn : ∀ k ∈ Finset.univ, 0 ≤ star (fun i ↦ v (i, k)) ⬝ᵥ (X k *ᵥ fun i ↦ v (i, k)) :=
    fun k _ ↦ (hX k).posSemidef.dotProduct_mulVec_nonneg _
  exact Finset.sum_pos' hnn ⟨k0, Finset.mem_univ k0, hpos_k0⟩

private theorem partialTraceRight_blockDiagonal {m ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : ι → Matrix m m ℂ) :
    (Matrix.blockDiagonal X).partialTraceRight = ∑ k : ι, X k := by
  ext i j
  simp [Matrix.partialTraceRight_apply, Matrix.sum_apply, Matrix.blockDiagonal_apply]

private theorem cfc_blockDiagonal {m ι : Type*} [Fintype m] [DecidableEq m]
    [Fintype ι] [DecidableEq ι] {X : ι → Matrix m m ℂ} (hX : ∀ k, (X k).IsHermitian)
    (f : ℝ → ℝ) :
    cfc f (Matrix.blockDiagonal X) = Matrix.blockDiagonal (fun k ↦ cfc f (X k)) := by
  have hB : (Matrix.blockDiagonal X).IsHermitian := blockDiagonal_isHermitian hX
  ext ⟨i, l⟩ ⟨j, k⟩
  let E : Matrix (m × ι) m ℂ := Matrix.of fun p r ↦ if p.2 = k ∧ p.1 = r then 1 else 0
  have hBE : Matrix.blockDiagonal X * E = E * X k := by
    ext ⟨a, b⟩ c
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    have hlhs : ∑ r : m, ∑ s : ι,
        Matrix.blockDiagonal X (a, b) (r, s) * E (r, s) c =
        if b = k then X k a c else 0 := by
      simp only [Matrix.blockDiagonal_apply, E, Matrix.of_apply]
      by_cases hbk : b = k
      · subst hbk
        rw [Finset.sum_eq_single c]
        · rw [Finset.sum_eq_single b]
          · simp
          · intro s _ hsb; simp [hsb]
          · intro hb; exact absurd (Finset.mem_univ b) hb
        · intro r _ hrc
          refine Finset.sum_eq_zero fun s _ ↦ ?_
          simp [hrc]
        · intro hc; exact absurd (Finset.mem_univ c) hc
      · simp only [hbk, ↓reduceIte]
        refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
        by_cases hbs : b = s
        · subst hbs; simp [hbk]
        · simp [hbs]
    have hrhs : ∑ r : m, E (a, b) r * X k r c = if b = k then X k a c else 0 := by
      simp only [E, Matrix.of_apply]
      by_cases hbk : b = k
      · subst hbk
        rw [Finset.sum_eq_single a]
        · simp
        · intro r _ hra; simp [Ne.symm hra]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · simp [hbk]
    rw [hlhs, hrhs]
  have hcfc := hB.cfc_mul_eq_mul_cfc (hX k) hBE f
  have hent := congrFun (congrFun hcfc (i, l)) j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type] at hent
  have hlhs' : ∑ r : m, ∑ s : ι,
      cfc f (Matrix.blockDiagonal X) (i, l) (r, s) * E (r, s) j =
      cfc f (Matrix.blockDiagonal X) (i, l) (j, k) := by
    simp only [E, Matrix.of_apply]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro s _ hsk; simp [hsk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    · intro r _ hrj
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      simp [hrj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hrhs' : ∑ r : m, E (i, l) r * cfc f (X k) r j =
      if l = k then cfc f (X l) i j else 0 := by
    simp only [E, Matrix.of_apply]
    by_cases hlk : l = k
    · subst hlk
      rw [Finset.sum_eq_single i]
      · simp
      · intro r _ hri; simp [Ne.symm hri]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · simp [hlk]
  rw [hlhs', hrhs'] at hent
  simpa [Matrix.blockDiagonal_apply] using hent

private theorem posDef_ofReal_smul {m : Type*} {A : Matrix m m ℂ} (hA : A.PosDef)
    {c : ℝ} (hc : 0 < c) : ((c : ℂ) • A).PosDef :=
  hA.smul (RCLike.pos_iff.mpr ⟨by simpa using hc, by simp⟩)

private theorem relativeEntropy_sum_le {m ι : Type*} [Fintype m] [DecidableEq m]
    [Fintype ι] [Nonempty ι]
    {p : ι → ℝ} (hp : ∀ k, 0 < p k)
    {ρ σ : ι → Matrix m m ℂ} (hρ : ∀ k, (ρ k).PosDef) (hσ : ∀ k, (σ k).PosDef) :
    let ρbar := ∑ k : ι, (p k : ℂ) • ρ k
    let σbar := ∑ k : ι, (p k : ℂ) • σ k
    RCLike.re (ρbar * (cfc Real.log ρbar - cfc Real.log σbar)).trace ≤
      ∑ k : ι, p k * RCLike.re (ρ k * (cfc Real.log (ρ k) - cfc Real.log (σ k))).trace := by
  classical
  intro ρbar σbar
  let ρ' : ι → Matrix m m ℂ := fun k ↦ (p k : ℂ) • ρ k
  let σ' : ι → Matrix m m ℂ := fun k ↦ (p k : ℂ) • σ k
  have hρ' : ∀ k, (ρ' k).PosDef := fun k ↦ posDef_ofReal_smul (hρ k) (hp k)
  have hσ' : ∀ k, (σ' k).PosDef := fun k ↦ posDef_ofReal_smul (hσ k) (hp k)
  let R : Matrix (m × ι) (m × ι) ℂ := Matrix.blockDiagonal ρ'
  let S : Matrix (m × ι) (m × ι) ℂ := Matrix.blockDiagonal σ'
  have hR : R.PosDef := blockDiagonal_posDef hρ'
  have hS : S.PosDef := blockDiagonal_posDef hσ'
  have hdp := Matrix.PosDef.relativeEntropy_partialTraceRight_le hR hS
  have hptR : R.partialTraceRight = ρbar := partialTraceRight_blockDiagonal ρ'
  have hptS : S.partialTraceRight = σbar := partialTraceRight_blockDiagonal σ'
  rw [hptR, hptS] at hdp
  have hσbar : σbar.PosDef := by
    rw [← hptS]; exact hS.partialTraceRight
  rw [Matrix.relativeEntropy_of_posDef hσbar, Matrix.relativeEntropy_of_posDef hS] at hdp
  have hreal : RCLike.re (ρbar * (cfc Real.log ρbar - cfc Real.log σbar)).trace ≤
      RCLike.re (R * (cfc Real.log R - cfc Real.log S)).trace :=
    EReal.coe_le_coe_iff.mp hdp
  refine le_trans hreal (le_of_eq ?_)
  have hlogR : cfc Real.log R = Matrix.blockDiagonal (fun k ↦ cfc Real.log (ρ' k)) :=
    cfc_blockDiagonal (fun k ↦ (hρ' k).isHermitian) Real.log
  have hlogS : cfc Real.log S = Matrix.blockDiagonal (fun k ↦ cfc Real.log (σ' k)) :=
    cfc_blockDiagonal (fun k ↦ (hσ' k).isHermitian) Real.log
  rw [hlogR, hlogS, ← Matrix.blockDiagonal_sub, ← Matrix.blockDiagonal_mul]
  simp only [Pi.sub_apply]
  have htr :
      (Matrix.blockDiagonal (fun k ↦ ρ' k * (cfc Real.log (ρ' k) - cfc Real.log (σ' k)))).trace =
      ∑ k : ι, (ρ' k * (cfc Real.log (ρ' k) - cfc Real.log (σ' k))).trace := by
    simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Matrix.blockDiagonal_apply,
      ↓reduceIte]
    rw [Finset.sum_comm]
  rw [htr, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hdiff : cfc Real.log (ρ' k) - cfc Real.log (σ' k) =
      cfc Real.log (ρ k) - cfc Real.log (σ k) := by
    dsimp only [ρ', σ']
    rw [cfc_log_smul_pos (hρ k) (hp k), cfc_log_smul_pos (hσ k) (hp k)]
    abel
  rw [hdiff]
  dsimp only [ρ']
  rw [Matrix.smul_mul, Matrix.trace_smul]
  simp

private theorem gibbs_variational_le {m : Type*} [Fintype m] [DecidableEq m]
    {H X ρ : Matrix m m ℂ} (hH : H.IsHermitian) (hρ : ρ.PosDef) :
    RCLike.re ρ.trace + RCLike.re (ρ * H).trace -
        RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log X)).trace ≤
      RCLike.re (NormedSpace.exp (H + cfc Real.log X)).trace := by
  have hM : (H + cfc Real.log X).IsHermitian :=
    hH.add (IsSelfAdjoint.cfc (f := Real.log) (a := X))
  set ρstar : Matrix m m ℂ := NormedSpace.exp (H + cfc Real.log X)
  have hρstar : ρstar.PosDef := hM.posDef_exp
  have hklein := Matrix.PosSemidef.re_trace_sub_trace_le_relativeEntropy
    hρ.posSemidef hρstar.posSemidef
  rw [Matrix.relativeEntropy_of_posDef hρstar] at hklein
  have hreal : RCLike.re (ρ.trace - ρstar.trace) ≤
      RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log ρstar)).trace :=
    EReal.coe_le_coe_iff.mp hklein
  have hlog : cfc Real.log ρstar = H + cfc Real.log X := hM.cfc_log_exp
  rw [hlog] at hreal
  have hsub : ρ * (cfc Real.log ρ - (H + cfc Real.log X)) =
      ρ * (cfc Real.log ρ - cfc Real.log X) - ρ * H := by
    rw [← Matrix.mul_sub]
    congr 1; abel
  rw [hsub, Matrix.trace_sub, map_sub, map_sub] at hreal
  linarith

/-- **Lieb's concavity theorem** (finite-sum form): for a fixed complex Hermitian matrix `H`,
positive weights `p`, and positive definite matrices `X k`,
`∑ k, p k * Re tr exp(H + log (X k)) ≤ Re tr exp(H + log (∑ k, p k • X k))`. -/
theorem lieb_concavity_sum {m ι : Type*} [Fintype m] [DecidableEq m]
    [Fintype ι] [Nonempty ι]
    {H : Matrix m m ℂ} (hH : H.IsHermitian)
    {p : ι → ℝ} (hp : ∀ k, 0 < p k)
    {X : ι → Matrix m m ℂ} (hX : ∀ k, (X k).PosDef) :
    ∑ k : ι, p k * RCLike.re (NormedSpace.exp (H + cfc Real.log (X k))).trace ≤
      RCLike.re (NormedSpace.exp (H + cfc Real.log (∑ k : ι, (p k : ℂ) • X k))).trace := by
  classical
  let ρ : ι → Matrix m m ℂ := fun k ↦ NormedSpace.exp (H + cfc Real.log (X k))
  have hM : ∀ k, (H + cfc Real.log (X k)).IsHermitian := fun k ↦
    hH.add (IsSelfAdjoint.cfc (f := Real.log) (a := X k))
  have hρ : ∀ k, (ρ k).PosDef := fun k ↦ (hM k).posDef_exp
  have hlog_ρ : ∀ k, cfc Real.log (ρ k) = H + cfc Real.log (X k) := fun k ↦ (hM k).cfc_log_exp
  let ρbar : Matrix m m ℂ := ∑ k : ι, (p k : ℂ) • ρ k
  have hρbar : ρbar.PosDef := by
    have hbd := blockDiagonal_posDef (fun k ↦ posDef_ofReal_smul (hρ k) (hp k))
    have hpt : (Matrix.blockDiagonal (fun k ↦ (p k : ℂ) • ρ k)).partialTraceRight = ρbar :=
      partialTraceRight_blockDiagonal (fun k ↦ (p k : ℂ) • ρ k)
    rw [← hpt]; exact hbd.partialTraceRight
  have heq_each : ∀ k : ι,
      RCLike.re (ρ k).trace =
        RCLike.re (ρ k).trace + RCLike.re (ρ k * H).trace -
          RCLike.re (ρ k * (cfc Real.log (ρ k) - cfc Real.log (X k))).trace := by
    intro k
    rw [hlog_ρ k, add_sub_cancel_right]
    ring
  have htr_bar : RCLike.re ρbar.trace = ∑ k : ι, p k * RCLike.re (ρ k).trace := by
    simp only [ρbar, Matrix.trace_sum, Matrix.trace_smul, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by simp
  have htr_H : RCLike.re (ρbar * H).trace = ∑ k : ι, p k * RCLike.re (ρ k * H).trace := by
    simp only [ρbar, Finset.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by simp
  have hrel := relativeEntropy_sum_le hp hρ hX
  have hgibbs := gibbs_variational_le (X := ∑ k : ι, (p k : ℂ) • X k) hH hρbar
  have hcomb : ∑ k : ι, p k * RCLike.re (ρ k).trace =
      RCLike.re ρbar.trace + RCLike.re (ρbar * H).trace -
        ∑ k : ι, p k * RCLike.re (ρ k * (cfc Real.log (ρ k) - cfc Real.log (X k))).trace := by
    rw [htr_bar, htr_H, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    calc p k * RCLike.re (ρ k).trace
        = p k * (RCLike.re (ρ k).trace + RCLike.re (ρ k * H).trace -
            RCLike.re (ρ k * (cfc Real.log (ρ k) - cfc Real.log (X k))).trace) := by
          rw [← heq_each k]
      _ = _ := by ring
  linarith [hcomb, hrel, hgibbs]

/-! ### Section 3: Independent Bernoulli probability model and Tropp's master MGF bound -/

/-- Exact product Bernoulli probability mass of `ω : Fin n → Bool` under success probabilities
`p : Fin n → ℝ`. -/
def bernoulliWeight {n : ℕ} (p : Fin n → ℝ) (ω : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if ω i then p i else 1 - p i

theorem bernoulliWeight_eq {n : ℕ} (p : Fin n → ℝ) (ω : Fin n → Bool) :
    bernoulliWeight p ω = ∏ i : Fin n, if ω i then p i else 1 - p i := by rfl

/-- Expectation of `f : (Fin n → Bool) → ℝ` under the product Bernoulli distribution
`bernoulliWeight p`. -/
def bernoulliExpect {n : ℕ} (p : Fin n → ℝ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ ω : Fin n → Bool, bernoulliWeight p ω * f ω

theorem bernoulliExpect_eq {n : ℕ} (p : Fin n → ℝ) (f : (Fin n → Bool) → ℝ) :
    bernoulliExpect p f = ∑ ω : Fin n → Bool, bernoulliWeight p ω * f ω := by rfl

theorem bernoulliWeight_nonneg {n : ℕ} {p : Fin n → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (ω : Fin n → Bool) :
    0 ≤ bernoulliWeight p ω := by
  unfold bernoulliWeight
  refine Finset.prod_nonneg fun i _ ↦ ?_
  split_ifs
  · exact hp0 i
  · linarith [hp1 i]

theorem sum_bernoulliWeight {n : ℕ} (p : Fin n → ℝ) :
    ∑ ω : Fin n → Bool, bernoulliWeight p ω = 1 := by
  induction n with
  | zero =>
    simp [bernoulliWeight]
  | succ n ih =>
    let e : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
      { toFun := fun ω ↦ (ω 0, fun i ↦ ω i.succ)
        invFun := fun q ↦ Fin.cons (α := fun _ ↦ Bool) q.1 q.2
        left_inv := fun ω ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun ⟨b, ω'⟩ ↦ by ext <;> rfl }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hterm : ∀ (b : Bool) (ω' : Fin n → Bool),
        bernoulliWeight p (e.symm (b, ω')) =
          (if b then p 0 else 1 - p 0) * bernoulliWeight (fun i ↦ p i.succ) ω' := by
      intro b ω'
      unfold bernoulliWeight
      rw [Fin.prod_univ_succ]
      simp [e]
    simp_rw [hterm, ← Finset.mul_sum, ih (fun i ↦ p i.succ)]
    simp

private theorem bernoulliExpect_succ {n : ℕ} (p : Fin (n + 1) → ℝ)
    (f : (Fin (n + 1) → Bool) → ℝ) :
    bernoulliExpect p f =
      p 0 * bernoulliExpect (fun i ↦ p i.succ)
          (fun ω' ↦ f (Fin.cons (α := fun _ ↦ Bool) true ω')) +
        (1 - p 0) * bernoulliExpect (fun i ↦ p i.succ)
          (fun ω' ↦ f (Fin.cons (α := fun _ ↦ Bool) false ω')) := by
  unfold bernoulliExpect
  let e : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
    { toFun := fun ω ↦ (ω 0, fun i ↦ ω i.succ)
      invFun := fun q ↦ Fin.cons (α := fun _ ↦ Bool) q.1 q.2
      left_inv := fun ω ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
      right_inv := fun ⟨b, ω'⟩ ↦ by ext <;> rfl }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Fintype.sum_bool]
  have hterm : ∀ (b : Bool) (ω' : Fin n → Bool),
      bernoulliWeight p (e.symm (b, ω')) * f (e.symm (b, ω')) =
        (if b then p 0 else 1 - p 0) *
          (bernoulliWeight (fun i ↦ p i.succ) ω' * f (Fin.cons (α := fun _ ↦ Bool) b ω')) := by
    intro b ω'
    unfold bernoulliWeight
    rw [Fin.prod_univ_succ]
    simp [e, mul_assoc]
  simp_rw [hterm, ← Finset.mul_sum]
  simp

private theorem lieb_concavity_bern {m : Type*} [Fintype m] [DecidableEq m]
    {H A B : Matrix m m ℂ} (hH : H.IsHermitian) (hA : A.IsHermitian) (hB : B.IsHermitian)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    q * RCLike.re (NormedSpace.exp (H + A)).trace +
        (1 - q) * RCLike.re (NormedSpace.exp (H + B)).trace ≤
      RCLike.re (NormedSpace.exp (H + cfc Real.log
        ((q : ℂ) • NormedSpace.exp A + ((1 - q : ℝ) : ℂ) • NormedSpace.exp B))).trace := by
  by_cases hq_zero : q = 0
  · subst hq_zero
    simp [hB.cfc_log_exp]
  · by_cases hq_one : q = 1
    · subst hq_one
      simp [hA.cfc_log_exp]
    · have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq_zero)
      have h1mq_pos : 0 < 1 - q := by
        have : q < 1 := lt_of_le_of_ne hq1 hq_one
        linarith
      let w : Fin 2 → ℝ := ![q, 1 - q]
      let X : Fin 2 → Matrix m m ℂ := ![NormedSpace.exp A, NormedSpace.exp B]
      have hw : ∀ k : Fin 2, 0 < w k := fun k ↦ by
        fin_cases k
        · simpa [w] using hq_pos
        · simpa [w] using h1mq_pos
      have hX : ∀ k : Fin 2, (X k).PosDef := fun k ↦ by
        fin_cases k
        · simpa [X] using hA.posDef_exp
        · simpa [X] using hB.posDef_exp
      have hlieb := lieb_concavity_sum hH hw hX
      simp only [Fin.sum_univ_two, w, X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, hA.cfc_log_exp, hB.cfc_log_exp] at hlieb
      exact hlieb

/-- **Tropp's master MGF bound** for independent Bernoulli-indexed symmetric matrices:
for Hermitian `X : Fin n → Bool → Matrix (Fin d) (Fin d) ℂ`,
`E[Re tr exp(H + ∑_i X i (ω i))] ≤ Re tr exp(H + ∑_i log E[exp(X i)])`. -/
theorem tropp_master_mgf_bound {n d : ℕ} {p : Fin n → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    (X : Fin n → Bool → Matrix (Fin d) (Fin d) ℂ)
    (hX : ∀ i b, (X i b).IsHermitian) :
    bernoulliExpect p (fun ω ↦ RCLike.re (NormedSpace.exp (H + ∑ i : Fin n, X i (ω i))).trace) ≤
      RCLike.re (NormedSpace.exp (H + ∑ i : Fin n,
        cfc Real.log ((p i : ℂ) • NormedSpace.exp (X i true) +
          ((1 - p i : ℝ) : ℂ) • NormedSpace.exp (X i false)))).trace := by
  induction n generalizing H with
  | zero =>
    simp [bernoulliExpect, bernoulliWeight]
  | succ n ih =>
    rw [bernoulliExpect_succ]
    have hstep_true :
        bernoulliExpect (fun i ↦ p i.succ)
          (fun ω' ↦ RCLike.re (NormedSpace.exp
            (H + ∑ i : Fin (n + 1), X i (Fin.cons (α := fun _ ↦ Bool) true ω' i))).trace) ≤
          RCLike.re (NormedSpace.exp ((H + X 0 true) + ∑ i : Fin n,
            cfc Real.log ((p i.succ : ℂ) • NormedSpace.exp (X i.succ true) +
              ((1 - p i.succ : ℝ) : ℂ) • NormedSpace.exp (X i.succ false)))).trace := by
      have h1 := ih (fun i ↦ hp0 i.succ) (fun i ↦ hp1 i.succ) (hH.add (hX 0 true))
        (fun i ↦ X i.succ) (fun i b ↦ hX i.succ b)
      refine le_trans (le_of_eq ?_) h1
      refine Finset.sum_congr rfl fun ω' _ ↦ ?_
      dsimp only
      congr 3
      rw [Fin.sum_univ_succ, ← add_assoc]
      rfl
    have hstep_false :
        bernoulliExpect (fun i ↦ p i.succ)
          (fun ω' ↦ RCLike.re (NormedSpace.exp
            (H + ∑ i : Fin (n + 1), X i (Fin.cons (α := fun _ ↦ Bool) false ω' i))).trace) ≤
          RCLike.re (NormedSpace.exp ((H + X 0 false) + ∑ i : Fin n,
            cfc Real.log ((p i.succ : ℂ) • NormedSpace.exp (X i.succ true) +
              ((1 - p i.succ : ℝ) : ℂ) • NormedSpace.exp (X i.succ false)))).trace := by
      have h1 := ih (fun i ↦ hp0 i.succ) (fun i ↦ hp1 i.succ) (hH.add (hX 0 false))
        (fun i ↦ X i.succ) (fun i b ↦ hX i.succ b)
      refine le_trans (le_of_eq ?_) h1
      refine Finset.sum_congr rfl fun ω' _ ↦ ?_
      dsimp only
      congr 3
      rw [Fin.sum_univ_succ, ← add_assoc]
      rfl
    set tail : Matrix (Fin d) (Fin d) ℂ :=
      ∑ i : Fin n, cfc Real.log ((p i.succ : ℂ) • NormedSpace.exp (X i.succ true) +
        ((1 - p i.succ : ℝ) : ℂ) • NormedSpace.exp (X i.succ false))
    have htail : tail.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun i _ ↦ IsSelfAdjoint.cfc (f := Real.log)
    have hcomb :
        p 0 * bernoulliExpect (fun i ↦ p i.succ)
            (fun ω' ↦ RCLike.re (NormedSpace.exp
              (H + ∑ i : Fin (n + 1), X i (Fin.cons (α := fun _ ↦ Bool) true ω' i))).trace) +
          (1 - p 0) * bernoulliExpect (fun i ↦ p i.succ)
            (fun ω' ↦ RCLike.re (NormedSpace.exp
              (H + ∑ i : Fin (n + 1), X i (Fin.cons (α := fun _ ↦ Bool) false ω' i))).trace) ≤
          p 0 * RCLike.re (NormedSpace.exp ((H + tail) + X 0 true)).trace +
            (1 - p 0) * RCLike.re (NormedSpace.exp ((H + tail) + X 0 false)).trace := by
      have h1mp0 : 0 ≤ 1 - p 0 := by linarith [hp1 0]
      have h1 := mul_le_mul_of_nonneg_left hstep_true (hp0 0)
      have h2 := mul_le_mul_of_nonneg_left hstep_false h1mp0
      have hre1 : (H + X 0 true) + tail = (H + tail) + X 0 true := by abel
      have hre2 : (H + X 0 false) + tail = (H + tail) + X 0 false := by abel
      rw [hre1] at h1
      rw [hre2] at h2
      linarith
    refine le_trans hcomb ?_
    have hlieb := lieb_concavity_bern (hH.add htail) (hX 0 true) (hX 0 false) (hp0 0) (hp1 0)
    refine le_trans hlieb (le_of_eq ?_)
    congr 2
    rw [Fin.sum_univ_succ]
    dsimp only [tail]
    rw [add_assoc, add_comm (∑ i : Fin n, _), ← add_assoc]

/-! ### Section 4: Rank-1 Bernoulli MGF bound and two-sided Matrix Chernoff -/

private theorem scalar_secant_exp_le {θ α t : ℝ} (hα : 0 < α) (ht0 : 0 ≤ t) (htα : t ≤ α) :
    Real.exp (θ * t) ≤ 1 + ((Real.exp (θ * α) - 1) / α) * t := by
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) α) (fun x ↦ Real.exp (θ * x)) := by
    have h1 := convexOn_exp.comp_affineMap (AffineMap.homothety (0 : ℝ) θ)
    have h2 : (fun x : ℝ ↦ Real.exp (θ * x)) = Real.exp ∘ AffineMap.homothety (0 : ℝ) θ := by
      ext x; simp [AffineMap.homothety]
    rw [h2]
    exact h1.subset (Set.subset_univ _) (convex_Icc 0 α)
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) α := ⟨le_refl 0, hα.le⟩
  have hαm : α ∈ Set.Icc (0 : ℝ) α := ⟨hα.le, le_refl α⟩
  have ha : 0 ≤ 1 - t / α := by
    have : t / α ≤ 1 := (div_le_one hα).mpr htα
    linarith
  have hb : 0 ≤ t / α := div_nonneg ht0 hα.le
  have hab : (1 - t / α) + t / α = 1 := by ring
  have hpt : (1 - t / α) • (0 : ℝ) + (t / α) • α = t := by
    simp only [smul_eq_mul, mul_zero, zero_add]
    exact div_mul_cancel₀ t hα.ne'
  have hle := hconv.2 h0 hαm ha hb hab
  rw [hpt] at hle
  simp only [mul_zero, Real.exp_zero, smul_eq_mul, mul_one] at hle
  linarith [show (1 - t / α) + t / α * Real.exp (θ * α) =
      1 + ((Real.exp (θ * α) - 1) / α) * t by field_simp [hα.ne']; ring]

private theorem upper_chernoff_exponent {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ε ^ 2 / 3 ≤ (1 + ε) * Real.log (1 + ε) - ε := by
  have hlog_ge : ∀ x ∈ Set.Icc (0 : ℝ) 1, 2 * x / (2 + x) ≤ Real.log (1 + x) := by
    let h : ℝ → ℝ := fun x ↦ Real.log (1 + x) - 2 * x / (2 + x)
    have hmono : MonotoneOn h (Set.Icc (0 : ℝ) 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      · refine ContinuousOn.sub ?_ ?_
        · exact (continuousOn_const.add continuousOn_id).log
            (fun x hx ↦ by dsimp only [Pi.add_apply, id_eq]; linarith [hx.1])
        · exact (continuousOn_const.mul continuousOn_id).div
            (continuousOn_const.add continuousOn_id)
            (fun x hx ↦ by linarith [hx.1])
      · intro x hx
        rw [interior_Icc] at hx
        have h1 : (0 : ℝ) < 1 + x := by linarith [hx.1]
        have h2 : (2 : ℝ) + x ≠ 0 := by linarith [hx.1]
        have hd1 : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x := by
          simpa using ((hasDerivAt_id x).const_add 1).log h1.ne'
        have hd2 : HasDerivAt (fun y : ℝ ↦ 2 * y / (2 + y))
            ((2 * (2 + x) - 2 * x * 1) / (2 + x) ^ 2) x := by
          have hraw := ((hasDerivAt_id x).const_mul 2).div ((hasDerivAt_id x).const_add 2) h2
          convert hraw using 1
          · ext y; rfl
          · dsimp only [id_eq]; ring
        exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have h1 : (0 : ℝ) < 1 + x := by linarith [hx.1]
        have h2 : (0 : ℝ) < 2 + x := by linarith [hx.1]
        have hd1 : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x := by
          simpa using ((hasDerivAt_id x).const_add 1).log h1.ne'
        have hd2 : HasDerivAt (fun y : ℝ ↦ 2 * y / (2 + y))
            ((2 * (2 + x) - 2 * x * 1) / (2 + x) ^ 2) x := by
          have hraw := ((hasDerivAt_id x).const_mul 2).div ((hasDerivAt_id x).const_add 2) h2.ne'
          convert hraw using 1
          · ext y; rfl
          · dsimp only [id_eq]; ring
        have hd : HasDerivAt h (1 / (1 + x) - (2 * (2 + x) - 2 * x * 1) / (2 + x) ^ 2) x :=
          hd1.sub hd2
        rw [hd.deriv]
        have hsimp : 1 / (1 + x) - (2 * (2 + x) - 2 * x * 1) / (2 + x) ^ 2 =
            x ^ 2 / ((1 + x) * (2 + x) ^ 2) := by
          field_simp [h1.ne', h2.ne']; ring
        rw [hsimp]; positivity
    intro x hx
    have h0 := hmono ⟨le_refl 0, zero_le_one⟩ hx hx.1
    dsimp only [h] at h0
    simp only [add_zero, Real.log_one, mul_zero, zero_div, sub_zero] at h0
    linarith
  let g : ℝ → ℝ := fun x ↦ (1 + x) * Real.log (1 + x) - x - x ^ 2 / 3
  have hg_mono : MonotoneOn g (Set.Icc (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · refine ((ContinuousOn.mul (continuousOn_const.add continuousOn_id)
        ((continuousOn_const.add continuousOn_id).log
          (fun x hx ↦ by dsimp only [Pi.add_apply, id_eq]; linarith [hx.1]))).sub
        continuousOn_id).sub ((continuous_pow 2).continuousOn.div_const 3)
    · intro x hx
      rw [interior_Icc] at hx
      have h1 : (0 : ℝ) < 1 + x := by linarith [hx.1]
      have hd1 : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := by
        simpa using (hasDerivAt_id x).const_add 1
      have hd2 : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x := by
        simpa using hd1.log h1.ne'
      have hd3 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 3) (2 * x / 3) x := by
        simpa using (hasDerivAt_pow 2 x).div_const 3
      exact (((hd1.mul hd2).sub (hasDerivAt_id x)).sub hd3).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have h1 : (0 : ℝ) < 1 + x := by linarith [hx.1]
      have hd1 : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := by
        simpa using (hasDerivAt_id x).const_add 1
      have hd2 : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x := by
        simpa using hd1.log h1.ne'
      have hd3 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 3) (2 * x / 3) x := by
        simpa using (hasDerivAt_pow 2 x).div_const 3
      have hd : HasDerivAt g (1 * Real.log (1 + x) + (1 + x) * (1 / (1 + x)) - 1 - 2 * x / 3) x :=
        ((hd1.mul hd2).sub (hasDerivAt_id x)).sub hd3
      rw [hd.deriv]
      have hsimp : 1 * Real.log (1 + x) + (1 + x) * (1 / (1 + x)) - 1 - 2 * x / 3 =
          Real.log (1 + x) - 2 * x / 3 := by
        field_simp [h1.ne']; ring
      rw [hsimp]
      have h2 := hlog_ge x ⟨hx.1.le, hx.2.le⟩
      have h3 : 2 * x / 3 ≤ 2 * x / (2 + x) := by
        have h2x : (0 : ℝ) < 2 + x := by linarith [hx.1]
        rw [div_le_div_iff₀ (by positivity) h2x]
        nlinarith [hx.1, hx.2]
      linarith
  have h0 := hg_mono ⟨le_refl 0, zero_le_one⟩ ⟨hε0, hε1⟩ hε0
  dsimp only [g] at h0
  simp only [add_zero, Real.log_one, mul_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0),
    zero_div] at h0
  linarith

private theorem lower_chernoff_exponent {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    ε ^ 2 / 2 ≤ (1 - ε) * Real.log (1 - ε) + ε := by
  let f : ℝ → ℝ := fun x ↦ (1 - x) * Real.log (1 - x) + x - x ^ 2 / 2
  have hf_mono : MonotoneOn f (Set.Icc (0 : ℝ) ε) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 ε)
    · refine ((ContinuousOn.mul (continuousOn_const.sub continuousOn_id)
        ((continuousOn_const.sub continuousOn_id).log
          (fun x hx ↦ by dsimp only [Pi.sub_apply, id_eq]; linarith [hx.2]))).add
        continuousOn_id).sub ((continuous_pow 2).continuousOn.div_const 2)
    · intro x hx
      rw [interior_Icc] at hx
      have h1 : (0 : ℝ) < 1 - x := by linarith [hx.2]
      have hd1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      have hd2 : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) ((-1) / (1 - x)) x :=
        hd1.log h1.ne'
      have hd3 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) (2 * x / 2) x := by
        simpa using (hasDerivAt_pow 2 x).div_const 2
      exact (((hd1.mul hd2).add (hasDerivAt_id x)).sub hd3).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have h1 : (0 : ℝ) < 1 - x := by linarith [hx.2]
      have hd1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      have hd2 : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) ((-1) / (1 - x)) x :=
        hd1.log h1.ne'
      have hd3 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) (2 * x / 2) x := by
        simpa using (hasDerivAt_pow 2 x).div_const 2
      have hd : HasDerivAt f
          (-1 * Real.log (1 - x) + (1 - x) * (-1 / (1 - x)) + 1 - 2 * x / 2) x :=
        ((hd1.mul hd2).add (hasDerivAt_id x)).sub hd3
      rw [hd.deriv]
      have hsimp : -1 * Real.log (1 - x) + (1 - x) * (-1 / (1 - x)) + 1 - 2 * x / 2 =
          -Real.log (1 - x) - x := by
        field_simp [h1.ne']; ring
      rw [hsimp]
      have hle : Real.log (1 - x) ≤ -x := by
        have hexp : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
        calc Real.log (1 - x) ≤ Real.log (Real.exp (-x)) := Real.log_le_log h1 hexp
          _ = -x := Real.log_exp (-x)
      linarith
  have h0 := hf_mono ⟨le_refl 0, hε0⟩ ⟨hε0, le_refl ε⟩ hε0
  dsimp only [f] at h0
  simp only [sub_zero, Real.log_one, mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0),
    zero_div] at h0
  linarith

private theorem dotProduct_vecMulVec_mulVec {d : ℕ} (u x : Fin d → ℝ) :
    x ⬝ᵥ (Matrix.vecMulVec u u *ᵥ x) = (u ⬝ᵥ x) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private theorem cfc_log_rank1_bern_le {d : ℕ} (u : Fin d → ℝ) {q α θ : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 0 < α)
    (hzero : q = 0 → u = 0) (hbound : q ≠ 0 → q ≠ 1 → (u ⬝ᵥ u) / q ≤ α) :
    let X : Matrix (Fin d) (Fin d) ℝ :=
      if q = 0 then 0 else q⁻¹ • Matrix.vecMulVec u u
    let M : Matrix (Fin d) (Fin d) ℂ :=
      (q : ℂ) • NormedSpace.exp ((θ • X).map Complex.ofReal) +
        ((1 - q : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
    ((((Real.exp (θ * α) - 1) / α) • Matrix.vecMulVec u u).map Complex.ofReal -
      cfc Real.log M).PosSemidef := by
  intro X M
  set s : ℝ := u ⬝ᵥ u
  by_cases hq : q = 0
  · have hu : u = 0 := hzero hq
    subst hu
    have hM1 : M = 1 := by dsimp only [M, X]; simp [hq]
    have hlog1 : cfc Real.log M = 0 := by rw [hM1]; simp
    have hvec0 : Matrix.vecMulVec (0 : Fin d → ℝ) (0 : Fin d → ℝ) = 0 := by
      ext a b; simp [Matrix.vecMulVec_apply]
    rw [hlog1, hvec0, smul_zero, Matrix.map_zero _ Complex.ofReal_zero, sub_zero]
    exact Matrix.PosSemidef.zero
  · by_cases hq_one : q = 1
    · subst hq_one
      have hX1 : X = Matrix.vecMulVec u u := by simp [X]
      have hM_eq : M = NormedSpace.exp ((θ • Matrix.vecMulVec u u).map Complex.ofReal) := by
        dsimp only [M]; rw [hX1]; simp
      have hH_cl : ((θ • Matrix.vecMulVec u u).map Complex.ofReal).IsHermitian := by
        refine map_ofReal_isHermitian ?_
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul,
          Matrix.transpose_vecMulVec]
      rw [hM_eq, hH_cl.cfc_log_exp]
      have hcoef : θ ≤ (Real.exp (θ * α) - 1) / α := by
        rw [le_div_iff₀ hα]
        linarith [Real.add_one_le_exp (θ * α)]
      have hsub_eq : (((Real.exp (θ * α) - 1) / α) • Matrix.vecMulVec u u).map Complex.ofReal -
          (θ • Matrix.vecMulVec u u).map Complex.ofReal =
          ((((Real.exp (θ * α) - 1) / α) - θ) • Matrix.vecMulVec u u).map Complex.ofReal := by
        ext i j; simp [sub_mul]
      rw [hsub_eq]
      refine map_ofReal_posSemidef ?_
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul,
          Matrix.transpose_vecMulVec], fun x ↦ ?_⟩
      simp only [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        dotProduct_vecMulVec_mulVec]
      exact mul_nonneg (sub_nonneg.mpr hcoef) (sq_nonneg _)
    · by_cases hs : s = 0
      · have hu : u = 0 := by
          ext i
          have hsum : ∑ j : Fin d, u j ^ 2 = 0 := by simpa [s, dotProduct, sq] using hs
          have hle := Finset.single_le_sum (f := fun j ↦ u j ^ 2)
            (fun j _ ↦ sq_nonneg (u j)) (Finset.mem_univ i)
          exact sq_eq_zero_iff.mp (by linarith [sq_nonneg (u i)])
        subst hu
        have hvec0 : Matrix.vecMulVec (0 : Fin d → ℝ) (0 : Fin d → ℝ) = 0 := by
          ext a b; simp [Matrix.vecMulVec_apply]
        have hX0 : X = 0 := by dsimp only [X]; rw [hvec0]; simp
        have hM1 : M = 1 := by
          dsimp only [M]
          rw [hX0, smul_zero, Matrix.map_zero _ Complex.ofReal_zero, NormedSpace.exp_zero,
            ← add_smul]
          norm_cast
          simp
        have hlog1 : cfc Real.log M = 0 := by rw [hM1]; simp
        rw [hlog1, hvec0, smul_zero, Matrix.map_zero _ Complex.ofReal_zero, sub_zero]
        exact Matrix.PosSemidef.zero
      · have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq)
        have hs_pos : 0 < s := by
          have hnn : 0 ≤ s := by
            dsimp only [s, dotProduct]
            exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)
          exact lt_of_le_of_ne hnn (Ne.symm hs)
        have hsq_le : s / q ≤ α := hbound hq hq_one
        have hX_eq : θ • X = (θ * q⁻¹) • Matrix.vecMulVec u u := by
          dsimp only [X]; rw [ite_eq_right hq, smul_smul]
        set β : ℝ := 1 - q + q * Real.exp (θ * (s / q))
        have hβ_pos : 0 < β := by
          have : 0 < q * Real.exp (θ * (s / q)) := mul_pos hq_pos (Real.exp_pos _)
          linarith
        set c_log : ℝ := Real.log β / s
        have hM_eq_exp :
            M = NormedSpace.exp ((c_log • Matrix.vecMulVec u u).map Complex.ofReal) := by
          rw [exp_map_ofReal, exp_smul_vecMulVec u c_log]
          have hX_exp : NormedSpace.exp ((θ • X).map Complex.ofReal) =
              (1 + ((Real.exp (θ * (s / q)) - 1) / s) •
                Matrix.vecMulVec u u).map Complex.ofReal := by
            rw [exp_map_ofReal, hX_eq, exp_smul_vecMulVec u (θ * q⁻¹)]
            simp only [show u ⬝ᵥ u = s from rfl, hs, ↓reduceIte]
            have hmul_eq : θ * q⁻¹ * s = θ * (s / q) := by rw [div_eq_mul_inv]; ring
            rw [hmul_eq]
          dsimp only [M]
          rw [hX_exp]
          have hcs : c_log * s = Real.log β := div_mul_cancel₀ _ hs
          simp only [show u ⬝ᵥ u = s from rfl, hs, ↓reduceIte, hcs, Real.exp_log hβ_pos]
          ext i j
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply,
            Matrix.vecMulVec_apply, smul_eq_mul]
          have hβsub : β - 1 = q * (Real.exp (θ * (s / q)) - 1) := by dsimp only [β]; ring
          rw [hβsub]
          split_ifs <;> push_cast <;> ring
        have hH_cl : ((c_log • Matrix.vecMulVec u u).map Complex.ofReal).IsHermitian := by
          refine map_ofReal_isHermitian ?_
          rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
            Matrix.transpose_smul, Matrix.transpose_vecMulVec]
        have hlogM : cfc Real.log M = (c_log • Matrix.vecMulVec u u).map Complex.ofReal := by
          rw [hM_eq_exp]
          exact hH_cl.cfc_log_exp
        rw [hlogM]
        have hcoef : c_log ≤ (Real.exp (θ * α) - 1) / α := by
          have h1 : Real.log β ≤ β - 1 := Real.log_le_sub_one_of_pos hβ_pos
          have h2 : β - 1 = q * (Real.exp (θ * (s / q)) - 1) := by dsimp only [β]; ring
          have h3 : Real.exp (θ * (s / q)) - 1 ≤ ((Real.exp (θ * α) - 1) / α) * (s / q) := by
            have := scalar_secant_exp_le (θ := θ) hα (div_nonneg hs_pos.le hq_pos.le) hsq_le
            linarith
          have h4 : Real.log β ≤ ((Real.exp (θ * α) - 1) / α) * s := by
            calc Real.log β ≤ q * (Real.exp (θ * (s / q)) - 1) := by linarith [h1, h2]
              _ ≤ q * (((Real.exp (θ * α) - 1) / α) * (s / q)) :=
                mul_le_mul_of_nonneg_left h3 hq_pos.le
              _ = ((Real.exp (θ * α) - 1) / α) * s := by field_simp [hq_pos.ne']
          exact (div_le_iff₀ hs_pos).mpr h4
        have hsub_eq : (((Real.exp (θ * α) - 1) / α) • Matrix.vecMulVec u u).map Complex.ofReal -
            (c_log • Matrix.vecMulVec u u).map Complex.ofReal =
            ((((Real.exp (θ * α) - 1) / α) - c_log) • Matrix.vecMulVec u u).map Complex.ofReal := by
          ext i j; simp [sub_mul]
        rw [hsub_eq]
        refine map_ofReal_posSemidef ?_
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
            Matrix.transpose_smul, Matrix.transpose_vecMulVec], fun x ↦ ?_⟩
        simp only [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
          dotProduct_vecMulVec_mulVec]
        exact mul_nonneg (sub_nonneg.mpr hcoef) (sq_nonneg _)

/-- **Two-sided Matrix Chernoff bound for independent rank-1 Bernoulli sampling**:
for vectors `u : Fin n → Fin d → ℝ` summing to `∑ i, u_i u_iᵀ = I_d` and Bernoulli sampling
probabilities `p : Fin n → ℝ` with `‖u_i‖² / p_i ≤ α` whenever `0 < p_i < 1`, the sampled sum
`S(ω) = ∑_{i : ω i = true} p_i⁻¹ u_i u_iᵀ` satisfies `IsApproxLoewner ε (S ω) 1` with probability
at least `1 - 2 d exp(-ε² / (3 α))` for every `ε ∈ (0, 1)`. -/
theorem matrix_chernoff_rank1_bernoulli {n d : ℕ}
    {u : Fin n → Fin d → ℝ} {p : Fin n → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    {α : ℝ} (hα : 0 < α)
    (hzero : ∀ i, p i = 0 → u i = 0)
    (hbound : ∀ i, p i ≠ 0 → p i ≠ 1 → (u i ⬝ᵥ u i) / p i ≤ α)
    (hmean : ∑ i : Fin n, Matrix.vecMulVec (u i) (u i) = 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let S : (Fin n → Bool) → Matrix (Fin d) (Fin d) ℝ := fun ω ↦
      ∑ i : Fin n, if ω i then (if p i = 0 then 0 else (p i)⁻¹ • Matrix.vecMulVec (u i) (u i))
        else 0
    1 - 2 * (d : ℝ) * Real.exp (-ε ^ 2 / (3 * α)) ≤
      ∑ ω : Fin n → Bool,
        by classical exact if IsApproxLoewner ε (S ω) 1 then bernoulliWeight p ω else 0 := by
  classical
  intro S
  have hS_herm : ∀ ω, (S ω).IsHermitian := fun ω ↦ by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs
    · simp
    · simp [Matrix.transpose_smul, Matrix.transpose_vecMulVec]
    · simp
  have hmgf : ∀ θ : ℝ,
      bernoulliExpect p (fun ω ↦ (NormedSpace.exp (θ • S ω)).trace) ≤
        (d : ℝ) * Real.exp ((Real.exp (θ * α) - 1) / α) := by
    intro θ
    let X : Fin n → Bool → Matrix (Fin d) (Fin d) ℂ := fun i b ↦
      if b then
        (θ • (if p i = 0 then (0 : Matrix (Fin d) (Fin d) ℝ)
          else (p i)⁻¹ • Matrix.vecMulVec (u i) (u i))).map Complex.ofReal
      else 0
    have hX_herm : ∀ i b, (X i b).IsHermitian := fun i b ↦ by
      dsimp only [X]
      split_ifs
      · simp [Matrix.isHermitian_zero]
      · refine map_ofReal_isHermitian ?_
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul,
          Matrix.transpose_smul, Matrix.transpose_vecMulVec]
      · exact Matrix.isHermitian_zero
    have htr_eq : bernoulliExpect p (fun ω ↦ (NormedSpace.exp (θ • S ω)).trace) =
        bernoulliExpect p (fun ω ↦
          RCLike.re (NormedSpace.exp ((0 : Matrix (Fin d) (Fin d) ℂ) +
            ∑ i : Fin n, X i (ω i))).trace) := by
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      dsimp only
      congr 1
      rw [zero_add, ← re_trace_exp_map_ofReal (θ • S ω)]
      congr 3
      dsimp only [S, X]
      rw [Finset.smul_sum]
      ext a b
      simp only [Matrix.map_apply, Matrix.sum_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    rw [htr_eq]
    have htropp := tropp_master_mgf_bound hp0 hp1 Matrix.isHermitian_zero X hX_herm
    rw [zero_add] at htropp
    refine le_trans htropp ?_
    set A : Matrix (Fin d) (Fin d) ℂ :=
      ∑ i : Fin n, cfc Real.log ((p i : ℂ) • NormedSpace.exp (X i true) +
        ((1 - p i : ℝ) : ℂ) • NormedSpace.exp (X i false))
    set B : Matrix (Fin d) (Fin d) ℂ :=
      (((Real.exp (θ * α) - 1) / α) • (1 : Matrix (Fin d) (Fin d) ℝ)).map Complex.ofReal
    have hA_herm : A.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun i _ ↦ IsSelfAdjoint.cfc (f := Real.log)
    have hB_herm : B.IsHermitian := map_ofReal_isHermitian (by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul,
        Matrix.transpose_one])
    have hBA : (B - A).PosSemidef := by
      have hBeq : B = ∑ i : Fin n,
          ((((Real.exp (θ * α) - 1) / α) • Matrix.vecMulVec (u i) (u i)).map Complex.ofReal) := by
        dsimp only [B]
        rw [← hmean, Finset.smul_sum]
        ext a b
        simp [Matrix.sum_apply, Complex.ofReal_sum]
      rw [hBeq]
      dsimp only [A]
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ i : Fin n,
          ((((Real.exp (θ * α) - 1) / α) • Matrix.vecMulVec (u i) (u i)).map Complex.ofReal -
            cfc Real.log ((p i : ℂ) • NormedSpace.exp (X i true) +
              ((1 - p i : ℝ) : ℂ) • NormedSpace.exp (X i false))).PosSemidef := fun i ↦ by
        have hXfalse : NormedSpace.exp (X i false) = 1 := by simp [X]
        rw [hXfalse]
        simpa [X] using cfc_log_rank1_bern_le (u i) (hp0 i) (hp1 i) hα (hzero i) (hbound i)
          (θ := θ)
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
        exact Finset.sum_congr rfl fun i _ ↦ (hterm i).isHermitian.eq, fun x ↦ ?_⟩
      simp only [Matrix.sum_mulVec, dotProduct_sum]
      exact Finset.sum_nonneg fun i _ ↦ (hterm i).dotProduct_mulVec_nonneg x
    refine le_trans (trace_exp_le_of_posSemidef_sub hA_herm hB_herm hBA) (le_of_eq ?_)
    dsimp only [B]
    rw [re_trace_exp_map_ofReal]
    have h1 : (((Real.exp (θ * α) - 1) / α) • (1 : Matrix (Fin d) (Fin d) ℝ)) =
        Matrix.diagonal (fun _ : Fin d ↦ (Real.exp (θ * α) - 1) / α) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [h1, Matrix.exp_diagonal]
    simp [Matrix.trace_diagonal, Pi.coe_exp, Real.exp_eq_exp_ℝ]
  -- Upper tail: `Pr[¬((1 + ε) • 1 - S ω).PosSemidef] ≤ d * exp(-ε^2 / (3 α))`.
  have hupper :
      ∑ ω : Fin n → Bool,
        (if ¬(((1 + ε) • (1 : Matrix (Fin d) (Fin d) ℝ) - S ω).PosSemidef)
          then bernoulliWeight p ω else 0) ≤
        (d : ℝ) * Real.exp (-ε ^ 2 / (3 * α)) := by
    set θ : ℝ := Real.log (1 + ε) / α
    have hθ_pos : 0 < θ := div_pos (Real.log_pos (by linarith)) hα
    have hmarkov : ∀ ω : Fin n → Bool,
        Real.exp (θ * (1 + ε)) *
          (if ¬(((1 + ε) • (1 : Matrix (Fin d) (Fin d) ℝ) - S ω).PosSemidef)
            then bernoulliWeight p ω else 0) ≤
          bernoulliWeight p ω * (NormedSpace.exp (θ • S ω)).trace := by
      intro ω
      have htr_nn : 0 ≤ (NormedSpace.exp (θ • S ω)).trace := by
        rw [trace_exp_real_smul_eq_sum (hS_herm ω) θ]
        exact Finset.sum_nonneg fun i _ ↦ (Real.exp_pos _).le
      by_cases hgood : ((1 + ε) • (1 : Matrix (Fin d) (Fin d) ℝ) - S ω).PosSemidef
      · simp only [hgood, not_true_eq_false, ↓reduceIte, mul_zero]
        exact mul_nonneg (bernoulliWeight_nonneg hp0 hp1 ω) htr_nn
      · simp only [hgood, not_false_eq_true, ↓reduceIte]
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (bernoulliWeight_nonneg hp0 hp1 ω)
        have hnot_le : ¬ ∀ i : Fin d, (hS_herm ω).eigenvalues i ≤ 1 + ε := by
          intro hall
          apply hgood
          rw [Matrix.posSemidef_iff_dotProduct_mulVec]
          refine ⟨(Matrix.isHermitian_one.smul (IsSelfAdjoint.all (1 + ε))).sub (hS_herm ω),
            fun x ↦ ?_⟩
          have hspec := (hS_herm ω).spectral_theorem
          let U : Matrix (Fin d) (Fin d) ℝ := (hS_herm ω).eigenvectorUnitary
          let y : Fin d → ℝ := Uᵀ *ᵥ x
          have hUorth : U * Uᵀ = 1 := by
            have h := (hS_herm ω).eigenvectorUnitary.2.2
            simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
              using h
          have hS_eq : S ω = U * Matrix.diagonal (hS_herm ω).eigenvalues * Uᵀ := by
            simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
              Matrix.conjTranspose_eq_transpose_of_trivial] using hspec
          have hquad : x ⬝ᵥ (((1 + ε) • (1 : Matrix (Fin d) (Fin d) ℝ) - S ω) *ᵥ x) =
              ∑ i : Fin d, ((1 + ε) - (hS_herm ω).eigenvalues i) * (y i) ^ 2 := by
            have h1 : x ⬝ᵥ ((S ω) *ᵥ x) = ∑ i : Fin d, (hS_herm ω).eigenvalues i * (y i) ^ 2 := by
              conv_lhs => rw [hS_eq]
              rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
                Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
              change y ⬝ᵥ (Matrix.diagonal (hS_herm ω).eigenvalues *ᵥ y) = _
              simp only [dotProduct, Matrix.mulVec_diagonal]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
            have h2 : x ⬝ᵥ x = ∑ i : Fin d, (y i) ^ 2 := by
              have : y ⬝ᵥ y = x ⬝ᵥ ((U * Uᵀ) *ᵥ x) := by
                dsimp only [y]
                rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
                  dotProduct_comm]
              rw [hUorth, Matrix.one_mulVec] at this
              simpa [dotProduct, sq] using this.symm
            simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
              dotProduct_smul, smul_eq_mul, h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
          simpa only [star_trivial, hquad] using
            Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hall i)) (sq_nonneg _)
        push Not at hnot_le
        rcases hnot_le with ⟨i0, hi0⟩
        rw [trace_exp_real_smul_eq_sum (hS_herm ω) θ]
        refine le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi0.le hθ_pos.le)) ?_
        exact Finset.single_le_sum (f := fun i ↦ Real.exp (θ * (hS_herm ω).eigenvalues i))
          (fun i _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i0)
    have hsum := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) ↦ hmarkov ω
    rw [← Finset.mul_sum] at hsum
    have htot := le_trans hsum (hmgf θ)
    have hexp_pos : 0 < Real.exp (θ * (1 + ε)) := Real.exp_pos _
    have hdiv := (le_div_iff₀' hexp_pos).mpr htot
    refine le_trans hdiv ?_
    rw [mul_div_assoc, ← Real.exp_sub]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg d)
    have hθα : θ * α = Real.log (1 + ε) := div_mul_cancel₀ _ hα.ne'
    rw [hθα, Real.exp_log (by linarith)]
    have hexp_alg : (1 + ε - 1) / α - θ * (1 + ε) =
        -((1 + ε) * Real.log (1 + ε) - ε) / α := by
      dsimp only [θ]; field_simp [hα.ne']; ring
    rw [hexp_alg]
    have hup := upper_chernoff_exponent hε0.le hε1.le
    rw [div_le_div_iff₀ hα (by positivity)]
    nlinarith
  -- Lower tail: `Pr[¬(S ω - (1 - ε) • 1).PosSemidef] ≤ d * exp(-ε^2 / (3 α))`.
  have hlower :
      ∑ ω : Fin n → Bool,
        (if ¬((S ω - (1 - ε) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
          then bernoulliWeight p ω else 0) ≤
        (d : ℝ) * Real.exp (-ε ^ 2 / (3 * α)) := by
    set θ : ℝ := Real.log (1 - ε) / α
    have hθ_neg : θ < 0 := div_neg_of_neg_of_pos (Real.log_neg (by linarith) (by linarith)) hα
    have hmarkov : ∀ ω : Fin n → Bool,
        Real.exp (θ * (1 - ε)) *
          (if ¬((S ω - (1 - ε) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
            then bernoulliWeight p ω else 0) ≤
          bernoulliWeight p ω * (NormedSpace.exp (θ • S ω)).trace := by
      intro ω
      have htr_nn : 0 ≤ (NormedSpace.exp (θ • S ω)).trace := by
        rw [trace_exp_real_smul_eq_sum (hS_herm ω) θ]
        exact Finset.sum_nonneg fun i _ ↦ (Real.exp_pos _).le
      by_cases hgood : (S ω - (1 - ε) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef
      · simp only [hgood, not_true_eq_false, ↓reduceIte, mul_zero]
        exact mul_nonneg (bernoulliWeight_nonneg hp0 hp1 ω) htr_nn
      · simp only [hgood, not_false_eq_true, ↓reduceIte]
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (bernoulliWeight_nonneg hp0 hp1 ω)
        have hnot_ge : ¬ ∀ i : Fin d, 1 - ε ≤ (hS_herm ω).eigenvalues i := by
          intro hall
          apply hgood
          rw [Matrix.posSemidef_iff_dotProduct_mulVec]
          refine ⟨(hS_herm ω).sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all (1 - ε))),
            fun x ↦ ?_⟩
          have hspec := (hS_herm ω).spectral_theorem
          let U : Matrix (Fin d) (Fin d) ℝ := (hS_herm ω).eigenvectorUnitary
          let y : Fin d → ℝ := Uᵀ *ᵥ x
          have hUorth : U * Uᵀ = 1 := by
            have h := (hS_herm ω).eigenvectorUnitary.2.2
            simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
              using h
          have hS_eq : S ω = U * Matrix.diagonal (hS_herm ω).eigenvalues * Uᵀ := by
            simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
              Matrix.conjTranspose_eq_transpose_of_trivial] using hspec
          have hquad : x ⬝ᵥ ((S ω - (1 - ε) • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ x) =
              ∑ i : Fin d, ((hS_herm ω).eigenvalues i - (1 - ε)) * (y i) ^ 2 := by
            have h1 : x ⬝ᵥ ((S ω) *ᵥ x) = ∑ i : Fin d, (hS_herm ω).eigenvalues i * (y i) ^ 2 := by
              conv_lhs => rw [hS_eq]
              rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
                Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
              change y ⬝ᵥ (Matrix.diagonal (hS_herm ω).eigenvalues *ᵥ y) = _
              simp only [dotProduct, Matrix.mulVec_diagonal]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
            have h2 : x ⬝ᵥ x = ∑ i : Fin d, (y i) ^ 2 := by
              have : y ⬝ᵥ y = x ⬝ᵥ ((U * Uᵀ) *ᵥ x) := by
                dsimp only [y]
                rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
                  dotProduct_comm]
              rw [hUorth, Matrix.one_mulVec] at this
              simpa [dotProduct, sq] using this.symm
            simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
              dotProduct_smul, smul_eq_mul, h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
          simpa only [star_trivial, hquad] using
            Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hall i)) (sq_nonneg _)
        push Not at hnot_ge
        rcases hnot_ge with ⟨i0, hi0⟩
        rw [trace_exp_real_smul_eq_sum (hS_herm ω) θ]
        have hmul_le : θ * (1 - ε) ≤ θ * (hS_herm ω).eigenvalues i0 :=
          mul_le_mul_of_nonpos_left hi0.le hθ_neg.le
        refine le_trans (Real.exp_le_exp.mpr hmul_le) ?_
        exact Finset.single_le_sum (f := fun i ↦ Real.exp (θ * (hS_herm ω).eigenvalues i))
          (fun i _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i0)
    have hsum := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) ↦ hmarkov ω
    rw [← Finset.mul_sum] at hsum
    have htot := le_trans hsum (hmgf θ)
    have hexp_pos : 0 < Real.exp (θ * (1 - ε)) := Real.exp_pos _
    have hdiv := (le_div_iff₀' hexp_pos).mpr htot
    refine le_trans hdiv ?_
    rw [mul_div_assoc, ← Real.exp_sub]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg d)
    have hθα : θ * α = Real.log (1 - ε) := div_mul_cancel₀ _ hα.ne'
    rw [hθα, Real.exp_log (by linarith)]
    have hexp_alg : (1 - ε - 1) / α - θ * (1 - ε) =
        -((1 - ε) * Real.log (1 - ε) + ε) / α := by
      dsimp only [θ]; field_simp [hα.ne']; ring
    rw [hexp_alg]
    have hlo := lower_chernoff_exponent hε0.le hε1
    rw [div_le_div_iff₀ hα (by positivity)]
    nlinarith
  have hunion :
      ∑ ω : Fin n → Bool, bernoulliWeight p ω ≤
        (∑ ω : Fin n → Bool, if IsApproxLoewner ε (S ω) 1 then bernoulliWeight p ω else 0) +
        (∑ ω : Fin n → Bool,
          if ¬(((1 + ε) • (1 : Matrix (Fin d) (Fin d) ℝ) - S ω).PosSemidef)
            then bernoulliWeight p ω else 0) +
        (∑ ω : Fin n → Bool,
          if ¬((S ω - (1 - ε) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
            then bernoulliWeight p ω else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    have hw_nn := bernoulliWeight_nonneg hp0 hp1 ω
    by_cases hgood : IsApproxLoewner ε (S ω) 1
    · simp only [hgood, ↓reduceIte]
      have h1 : 0 ≤ if ¬(((1 + ε) • (1 : Matrix (Fin d) (Fin d) ℝ) - S ω).PosSemidef)
          then bernoulliWeight p ω else 0 := by split_ifs <;> linarith
      have h2 : 0 ≤ if ¬((S ω - (1 - ε) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
          then bernoulliWeight p ω else 0 := by split_ifs <;> linarith
      linarith
    · simp only [hgood, ↓reduceIte, zero_add]
      rw [isApproxLoewner_iff] at hgood
      by_cases h1 : ((1 + ε) • (1 : Matrix (Fin d) (Fin d) ℝ) - S ω).PosSemidef
      · have h2 : ¬ (S ω - (1 - ε) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := fun h2 ↦
          hgood ⟨h2, h1⟩
        simp [h1, h2]
      · simp only [h1, not_false_eq_true, ↓reduceIte]
        have h2 : 0 ≤ if ¬((S ω - (1 - ε) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
            then bernoulliWeight p ω else 0 := by split_ifs <;> linarith
        linarith
  rw [sum_bernoulliWeight p] at hunion
  linarith [hunion, hupper, hlower]

/-! ### Section 5: Scalar Bernoulli cardinality Chernoff bound -/

/-- Scalar multiplicative Chernoff upper tail for the number of sampled coordinates under
independent Bernoulli probabilities `p : Fin n → ℝ`:
for any `t : ℝ`,
`Pr[#{i | ω i = true} ≥ t] ≤ exp(2 * ∑ i, p i - t)`. -/
theorem bernoulli_card_tail {n : ℕ} {p : Fin n → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (t : ℝ) :
    ∑ ω : Fin n → Bool,
        (if t ≤ (Finset.univ.filter (fun i : Fin n ↦ ω i = true)).card
          then bernoulliWeight p ω else 0) ≤
      Real.exp (2 * (∑ i : Fin n, p i) - t) := by
  have hmgf : bernoulliExpect p (fun ω ↦
      Real.exp ((Finset.univ.filter (fun i : Fin n ↦ ω i = true)).card : ℝ)) =
      ∏ i : Fin n, (1 + p i * (Real.exp 1 - 1)) := by
    induction n with
    | zero => simp [bernoulliExpect, bernoulliWeight]
    | succ n ih =>
      rw [bernoulliExpect_succ, Fin.prod_univ_succ]
      have hcard_t : ∀ ω' : Fin n → Bool,
          ((Finset.univ.filter (fun i : Fin (n + 1) ↦
            Fin.cons (α := fun _ ↦ Bool) true ω' i = true)).card : ℝ) =
            1 + ((Finset.univ.filter (fun i : Fin n ↦ ω' i = true)).card : ℝ) := by
        intro ω'
        have hsum : ∀ (k : ℕ) (g : Fin k → Bool),
            ((Finset.univ.filter (fun i : Fin k ↦ g i = true)).card : ℝ) =
              ∑ i : Fin k, if g i = true then (1 : ℝ) else 0 := fun k g ↦ by
          simp [Finset.sum_boole]
        rw [hsum, hsum, Fin.sum_univ_succ]
        simp
      have hcard_f : ∀ ω' : Fin n → Bool,
          ((Finset.univ.filter (fun i : Fin (n + 1) ↦
            Fin.cons (α := fun _ ↦ Bool) false ω' i = true)).card : ℝ) =
            ((Finset.univ.filter (fun i : Fin n ↦ ω' i = true)).card : ℝ) := by
        intro ω'
        have hsum : ∀ (k : ℕ) (g : Fin k → Bool),
            ((Finset.univ.filter (fun i : Fin k ↦ g i = true)).card : ℝ) =
              ∑ i : Fin k, if g i = true then (1 : ℝ) else 0 := fun k g ↦ by
          simp [Finset.sum_boole]
        rw [hsum, hsum, Fin.sum_univ_succ]
        simp
      have he1 : bernoulliExpect (fun i ↦ p i.succ) (fun ω' ↦
          Real.exp ((Finset.univ.filter (fun i : Fin (n + 1) ↦
            Fin.cons (α := fun _ ↦ Bool) true ω' i = true)).card : ℝ)) =
          Real.exp 1 * bernoulliExpect (fun i ↦ p i.succ) (fun ω' ↦
            Real.exp ((Finset.univ.filter (fun i : Fin n ↦ ω' i = true)).card : ℝ)) := by
        unfold bernoulliExpect
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω' _ ↦ ?_
        dsimp only
        rw [hcard_t ω', Real.exp_add]; ring
      have he2 : bernoulliExpect (fun i ↦ p i.succ) (fun ω' ↦
          Real.exp ((Finset.univ.filter (fun i : Fin (n + 1) ↦
            Fin.cons (α := fun _ ↦ Bool) false ω' i = true)).card : ℝ)) =
          bernoulliExpect (fun i ↦ p i.succ) (fun ω' ↦
            Real.exp ((Finset.univ.filter (fun i : Fin n ↦ ω' i = true)).card : ℝ)) := by
        unfold bernoulliExpect
        refine Finset.sum_congr rfl fun ω' _ ↦ ?_
        dsimp only
        rw [hcard_f ω']
      rw [he1, he2, ih (fun i ↦ hp0 i.succ) (fun i ↦ hp1 i.succ)]
      ring
  have hprod_le : ∏ i : Fin n, (1 + p i * (Real.exp 1 - 1)) ≤
      Real.exp (2 * ∑ i : Fin n, p i) := by
    have he2 : Real.exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_d9]
    have hfactor : ∀ i : Fin n, 1 + p i * (Real.exp 1 - 1) ≤ Real.exp (2 * p i) := fun i ↦ by
      have h1 : p i * (Real.exp 1 - 1) ≤ 2 * p i := by nlinarith [hp0 i, he2]
      linarith [Real.add_one_le_exp (2 * p i)]
    calc ∏ i : Fin n, (1 + p i * (Real.exp 1 - 1))
        ≤ ∏ i : Fin n, Real.exp (2 * p i) := by
          refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ hfactor i)
          have : 0 ≤ Real.exp 1 - 1 := by linarith [Real.one_le_exp zero_le_one]
          nlinarith [hp0 i]
      _ = Real.exp (∑ i : Fin n, 2 * p i) := (Real.exp_sum Finset.univ _).symm
      _ = Real.exp (2 * ∑ i : Fin n, p i) := by rw [← Finset.mul_sum]
  have hmarkov : Real.exp t *
      ∑ ω : Fin n → Bool,
        (if t ≤ (Finset.univ.filter (fun i : Fin n ↦ ω i = true)).card
          then bernoulliWeight p ω else 0) ≤
      bernoulliExpect p (fun ω ↦
        Real.exp ((Finset.univ.filter (fun i : Fin n ↦ ω i = true)).card : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    split_ifs with hge
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hge) (bernoulliWeight_nonneg hp0 hp1 ω)
    · rw [mul_zero]
      exact mul_nonneg (bernoulliWeight_nonneg hp0 hp1 ω) (Real.exp_pos _).le
  have hdiv := (le_div_iff₀' (Real.exp_pos t)).mpr (le_trans hmarkov (hmgf ▸ hprod_le))
  simpa [Real.exp_sub] using hdiv

end Papers.arxiv_2501_01801

end
