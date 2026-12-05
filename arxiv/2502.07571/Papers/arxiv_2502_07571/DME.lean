module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, Tzu-Chieh Wei, "Estimation
   of Nonlinear Physical Quantities By Measuring Ancillas", arXiv:2502.07571v1,
   https://arxiv.org/abs/2502.07571v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import Papers.arxiv_2502_07571.MatrixPerturbation
public import Papers.arxiv_2502_07571.PolyApprox

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Logarithm of Unitary and Density Matrix Exponentiation (`lemma: logU`)

This module proves unconditionally under standard Lean axioms:

1. **Logarithm of Unitary** (`lemma: logarithmicofunitary`, `main.tex:106-109`): both the GSLW
   Corollary 71 normalization `(2 / π) H` (`lemma_logarithmicofunitary_gslw`) and the literal
   paper normalization `(π / 2) H` (`lemma_logarithmicofunitary`, via `U^3` and
   `(π² / 12) * arcsinPoly`), each using `O(log(1 / ε))` calls to `U` and `Uᴴ`.
2. **Density Matrix Exponentiation & Block Encoding of `πρ/4`** (`lemma: logU`,
   `main.tex:98-103`): exact single-step partial-SWAP channel `dmeStep`, dimension-independent
   `O(dt²)` trace-distance error `dme_step_error`, iterated `N = O(t² / ε)` simulation
   `dme_simulation`, and `lemma_logU` constructing a `Δ`-approximated unitary block encoding of
   `(π / 4) • ρ`.

## Main definitions

- `Papers.«arxiv-2502.07571».sinBlockEncoding`: 1-ancilla LCU block encoding of `(-I / 2)(Wᴴ - W)`.
- `Papers.«arxiv-2502.07571».swapMatrix`: bipartite SWAP operator on `n × n`.
- `Papers.«arxiv-2502.07571».dmeSwapUnitary`: partial-SWAP unitary `exp(-i S dt)`.
- `Papers.«arxiv-2502.07571».dmeStep`: single-step density matrix exponentiation channel.
- `Papers.«arxiv-2502.07571».dmeIter`: `N`-copy iterated density matrix exponentiation channel.

## Main results

- `Papers.«arxiv-2502.07571».lemma_logarithmicofunitary_gslw`
- `Papers.«arxiv-2502.07571».lemma_logarithmicofunitary`
- `Papers.«arxiv-2502.07571».dme_step_error`
- `Papers.«arxiv-2502.07571».dme_simulation`
- `Papers.«arxiv-2502.07571».lemma_logU`
-/

public section

noncomputable section

namespace Papers.arxiv_2502_07571

open Matrix Polynomial Finset Cslib.Quantum
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator InnerProductSpace

/-! ### Part 1: Logarithm of Unitary (`lemma: logarithmicofunitary`, `main.tex:106-109`) -/

private def had2Mat : Matrix Bool Bool ℂ :=
  Matrix.of fun a b ↦ (if a && b then (-1 : ℂ) else 1) * ((Real.sqrt 2 : ℂ)⁻¹)

private theorem had2Mat_mem_unitaryGroup : had2Mat ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext a b
  have h2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h1 : (2⁻¹ : ℂ) + 2⁻¹ = 1 := by norm_num
  cases a <;> cases b <;>
    simp [had2Mat, Matrix.mul_apply, star_eq_conjTranspose, Complex.conj_ofReal, h2, h1]

/-- One-ancilla LCU unitary on `Bool × n` built from a single call to controlled-`W` and
controlled-`Wᴴ`, block-encoding `(-I / 2) • (Wᴴ - W)`. When `W = exp(-i m H)`, this is an exact
block encoding of `sin(m H)`. -/
def sinBlockEncoding {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ) :
    Matrix (Bool × n) (Bool × n) ℂ :=
  let H1 : Matrix (Bool × n) (Bool × n) ℂ := had2Mat ⊗ₖ (1 : Matrix n n ℂ)
  let sel : Matrix (Bool × n) (Bool × n) ℂ :=
    Matrix.of fun p q ↦
      if p.1 = q.1 then
        if p.1 then Complex.I * W p.2 q.2 else (-Complex.I) * Wᴴ p.2 q.2
      else 0
  H1 * sel * H1

/-- `sinBlockEncoding W` is unitary whenever `W` is unitary. -/
theorem sinBlockEncoding_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : W ∈ Matrix.unitaryGroup n ℂ) :
    sinBlockEncoding W ∈ Matrix.unitaryGroup (Bool × n) ℂ := by
  let H1 : Matrix (Bool × n) (Bool × n) ℂ := had2Mat ⊗ₖ (1 : Matrix n n ℂ)
  let sel : Matrix (Bool × n) (Bool × n) ℂ :=
    Matrix.of fun p q ↦
      if p.1 = q.1 then
        if p.1 then Complex.I * W p.2 q.2 else (-Complex.I) * Wᴴ p.2 q.2
      else 0
  have hH1 : H1 ∈ Matrix.unitaryGroup (Bool × n) ℂ :=
    kronecker_mem_unitaryGroup had2Mat_mem_unitaryGroup (Submonoid.one_mem _)
  have hW' : Wᴴ * W = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hW
  have hW'' : W * Wᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hW
  have hsel : sel ∈ Matrix.unitaryGroup (Bool × n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext ⟨b₁, i⟩ ⟨b₂, j⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, Matrix.one_apply]
    cases b₁ <;> cases b₂
    · simp only [sel, star_eq_conjTranspose, conjTranspose_apply, of_apply, ↓reduceIte,
        Bool.true_eq_false, Bool.false_eq_true, mul_zero, Finset.sum_const_zero,
        zero_add, Prod.mk.injEq, true_and]
      have hsum' : ∑ y : n, star (-Complex.I * star (W i y)) * (-Complex.I * star (W j y)) =
          (W * Wᴴ) i j := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hs1 : star (-Complex.I * star (W i y)) = W i y * Complex.I := by
          rw [star_mul', star_neg, star_star, Complex.star_def, Complex.conj_I, neg_neg]; ring
        rw [hs1, conjTranspose_apply]
        calc
          W i y * Complex.I * (-Complex.I * star (W j y))
              = (Complex.I * -Complex.I) * (W i y * star (W j y)) := by ring
          _ = W i y * star (W j y) := by simp
      rw [hsum', hW'', Matrix.one_apply]
    · simp [sel]
    · simp [sel]
    · simp only [sel, star_eq_conjTranspose, conjTranspose_apply, of_apply, ↓reduceIte,
        Bool.false_eq_true, mul_zero, Finset.sum_const_zero, add_zero, Prod.mk.injEq,
        true_and]
      have hsum : ∑ y : n, star (Complex.I * W y i) * (Complex.I * W y j) = (Wᴴ * W) i j := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hs1 : star (Complex.I * W y i) = star (W y i) * (-Complex.I) := by
          rw [star_mul', Complex.star_def, Complex.conj_I]; ring
        rw [hs1, conjTranspose_apply]
        calc
          star (W y i) * -Complex.I * (Complex.I * W y j)
              = (-Complex.I * Complex.I) * (star (W y i) * W y j) := by ring
          _ = star (W y i) * W y j := by simp
      rw [hsum, hW', Matrix.one_apply]
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hH1 hsel) hH1

/-- Top-left block of `sinBlockEncoding W` equals `(-I / 2) • (Wᴴ - W)`. -/
theorem blockExtract_sinBlockEncoding {n : Type*} [Fintype n] [DecidableEq n]
    (W : Matrix n n ℂ) :
    blockExtract false (sinBlockEncoding W) = ((-Complex.I) / 2) • (Wᴴ - W) := by
  ext i j
  rw [blockExtract_apply, sinBlockEncoding, Matrix.mul_apply, Fintype.sum_prod_type]
  have hmul : ∀ b : Bool, ∀ k : n,
      ((had2Mat ⊗ₖ (1 : Matrix n n ℂ)) *
        Matrix.of (fun p q : Bool × n ↦
          if p.1 = q.1 then
            if p.1 then Complex.I * W p.2 q.2 else (-Complex.I) * Wᴴ p.2 q.2
          else 0)) (false, i) (b, k) =
        ((Real.sqrt 2 : ℂ)⁻¹) * (if b then Complex.I * W i k else (-Complex.I) * Wᴴ i k) := by
    intro b k
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single i]
      · simp [had2Mat, kroneckerMap_apply]
      · intro r _ hr; simp [kroneckerMap_apply, hr.symm]
      · simp
    · intro b' _ hb'; refine Finset.sum_eq_zero fun r _ ↦ by simp [hb']
    · simp
  simp_rw [hmul, kroneckerMap_apply, Matrix.one_apply]
  have hcol : ∀ b : Bool,
      ∑ k : n, ((Real.sqrt 2 : ℂ)⁻¹) *
        (if b then Complex.I * W i k else (-Complex.I) * Wᴴ i k) *
          (had2Mat b false * if k = j then 1 else 0) =
        (2 : ℂ)⁻¹ * (if b then Complex.I * W i j else (-Complex.I) * Wᴴ i j) := by
    intro b
    rw [Finset.sum_eq_single j]
    · have hH : had2Mat b false = ((Real.sqrt 2 : ℂ)⁻¹) := by
        cases b <;> simp [had2Mat]
      have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
        push_cast; rfl
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one, hH]
      calc
        ((Real.sqrt 2 : ℂ)⁻¹) * (if b then Complex.I * W i j else (-Complex.I) * Wᴴ i j) *
            ((Real.sqrt 2 : ℂ)⁻¹)
            = (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) *
                (if b then Complex.I * W i j else (-Complex.I) * Wᴴ i j) := by ring
        _ = (2 : ℂ)⁻¹ * (if b then Complex.I * W i j else (-Complex.I) * Wᴴ i j) := by rw [hsq]
    · intro k _ hk; simp [hk]
    · simp
  simp_rw [hcol, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

/-- For Hermitian `H` and real `m`, `sinBlockEncoding (exp((-I * m) • H))` is an exact unitary
block encoding of `cfc (fun x ↦ Real.sin (m * x)) H`. -/
theorem isExactBlockEncoding_sinBlockEncoding_exp {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (m : ℝ) :
    IsExactBlockEncoding false
      (sinBlockEncoding (NormedSpace.exp (((-Complex.I) * (m : ℂ)) • H)))
      (cfc (fun x : ℝ ↦ Real.sin (m * x)) H) := by
  refine ⟨sinBlockEncoding_mem_unitaryGroup (exp_neg_I_smul_mem_unitaryGroup hH m), ?_⟩
  rw [blockExtract_sinBlockEncoding]
  refine eq_of_mulVec_eigenvectorBasis_eq hH fun j ↦ ?_
  have hU := exp_neg_I_smul_mulVec_eigenvector hH m j
  have hUstar : (NormedSpace.exp (((-Complex.I) * (m : ℂ)) • H))ᴴ *ᵥ
      (hH.eigenvectorBasis j).ofLp =
      Complex.exp (Complex.I * (m : ℂ) * (hH.eigenvalues j : ℂ)) •
        (hH.eigenvectorBasis j).ofLp := by
    have hconj : (NormedSpace.exp (((-Complex.I) * (m : ℂ)) • H))ᴴ =
        NormedSpace.exp (((-Complex.I) * ((-m : ℝ) : ℂ)) • H) := by
      rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]
      congr 1; simp
    rw [hconj, exp_neg_I_smul_mulVec_eigenvector hH (-m) j]
    congr 2; push_cast; ring
  rw [Matrix.smul_mulVec, Matrix.sub_mulVec, hU, hUstar, ← sub_smul, smul_smul,
    cfc_mulVec_eigenvector]
  congr 1
  have h1 : Complex.exp (Complex.I * (m : ℂ) * (hH.eigenvalues j : ℂ)) =
      (Real.cos (m * hH.eigenvalues j) : ℂ) +
        (Real.sin (m * hH.eigenvalues j) : ℂ) * Complex.I := by
    rw [show Complex.I * (m : ℂ) * (hH.eigenvalues j : ℂ) =
        (((m * hH.eigenvalues j : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h2 : Complex.exp (-Complex.I * (m : ℂ) * (hH.eigenvalues j : ℂ)) =
      (Real.cos (m * hH.eigenvalues j) : ℂ) -
        (Real.sin (m * hH.eigenvalues j) : ℂ) * Complex.I := by
    rw [show -Complex.I * (m : ℂ) * (hH.eigenvalues j : ℂ) =
        (((-(m * hH.eigenvalues j) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [h1, h2]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination -(Real.sin (m * hH.eigenvalues j) : ℂ) * hI2

private theorem sin_three_halves_le : Real.sin (3 / 2 : ℝ) ≤ 1799 / 1800 := by
  let u : ℝ := Real.pi / 2 - 3 / 2
  have hu_lo : 7 / 100 < u := by dsimp only [u]; linarith [Real.pi_gt_d2]
  have hu_hi : u < 1 := by dsimp only [u]; linarith [Real.pi_lt_d2]
  have hcos_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 / 2 : ℝ) ≤ Real.cos t := by
    intro t ht
    have hf : MonotoneOn (fun x : ℝ ↦ Real.cos x + x ^ 2 / 2) (Set.Icc 0 1) :=
      monotoneOn_of_hasDerivAt_nonneg (by fun_prop)
        (fun x _ ↦ by
          convert (Real.hasDerivAt_cos x).add ((hasDerivAt_pow 2 x).div_const 2) using 1)
        (fun x hx ↦ by
          have hsin : Real.sin x ≤ x := by
            have h1 := Real.abs_sin_le_abs (x := x)
            rw [abs_of_nonneg hx.1.le] at h1
            exact (le_abs_self _).trans h1
          linarith)
    have h0 := hf ⟨le_rfl, zero_le_one⟩ ht ht.1
    simp only [Real.cos_zero, zero_pow two_ne_zero, zero_div, add_zero] at h0
    nlinarith [ht.1, ht.2]
  have hsin_u : u / 2 ≤ Real.sin u := by
    have hg : MonotoneOn (fun x : ℝ ↦ Real.sin x - x / 2) (Set.Icc 0 1) :=
      monotoneOn_of_hasDerivAt_nonneg (by fun_prop)
        (fun x _ ↦ by
          convert (Real.hasDerivAt_sin x).sub ((hasDerivAt_id' x).div_const 2) using 1)
        (fun x hx ↦ by linarith [hcos_ge x ⟨hx.1.le, hx.2.le⟩])
    have h0 := hg ⟨le_rfl, zero_le_one⟩ ⟨by linarith, hu_hi.le⟩ (by linarith)
    simp only [Real.sin_zero, zero_div, sub_self] at h0
    linarith
  have hcos32 : (1 / 30 : ℝ) ≤ Real.cos (3 / 2 : ℝ) := by
    have heq : Real.cos (3 / 2 : ℝ) = Real.sin u := by
      dsimp only [u]; rw [Real.sin_pi_div_two_sub]
    rw [heq]; linarith
  have hsq := Real.sin_sq_add_cos_sq (3 / 2 : ℝ)
  have hsin_sq : Real.sin (3 / 2 : ℝ) ^ 2 ≤ (1799 / 1800 : ℝ) ^ 2 := by nlinarith
  nlinarith [Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num : (0 : ℝ) ≤ 3 / 2)
    (by linarith [Real.pi_gt_three])]

/-- **Logarithm of Unitary (GSLW Corollary 71 normalization `(2 / π) H`)**: given
`U = exp(-i H)` with Hermitian `H` satisfying `‖H‖ ≤ 1 / 2` and `ε ∈ (0, 1 / 2]`, QSVT with
`arcsinPoly K` (`K = ⌈2 log(1 / ε)⌉`, degree `2 K + 1 = O(log(1 / ε))`) implements an
`ε`-approximated unitary block encoding of `(2 / π) • H`. -/
theorem lemma_logarithmicofunitary_gslw {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (hHn : ‖H‖ ≤ 1 / 2)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    let U : Matrix n n ℂ := NormedSpace.exp ((-Complex.I) • H)
    let K : ℕ := Nat.ceil (2 * Real.log (1 / ε))
    ∃ φ : Fin (2 * K + 2) → ℝ,
      IsApproxBlockEncoding (false, (false, false)) ε
        (qsvtRealUnitary false (sinBlockEncoding U) φ)
        (((2 / Real.pi : ℝ) : ℂ) • H) := by
  intro U K
  have hU_eq : U = NormedSpace.exp (((-Complex.I) * ((1 : ℝ) : ℂ)) • H) := by
    simp [U]
  have hsin_be : IsExactBlockEncoding false (sinBlockEncoding U) (cfc Real.sin H) := by
    rw [hU_eq]
    simpa only [one_mul] using isExactBlockEncoding_sinBlockEncoding_exp hH 1
  have hsin_herm : (cfc Real.sin H).IsHermitian := IsSelfAdjoint.cfc
  obtain ⟨φ, hqsvt⟩ := hermitian_qsvt hsin_be hsin_herm (arcsinPoly K) (arcsinPoly_natDegree_le K)
    (arcsinPoly_odd K) (fun x hx ↦ arcsinPoly_abs_le_one K hx)
  refine ⟨φ, hqsvt.mem_unitaryGroup, ?_⟩
  rw [hqsvt.blockExtract_eq]
  have hcomp : cfc (fun y : ℝ ↦ (arcsinPoly K).eval y) (cfc Real.sin H) =
      cfc (fun x : ℝ ↦ (arcsinPoly K).eval (Real.sin x)) H := by
    refine eq_of_mulVec_eigenvectorBasis_eq hH fun j ↦ ?_
    have h1 := hsin_herm.toEuclideanLin_cfc_apply_of_apply_eq_smul
      (fun y : ℝ ↦ (arcsinPoly K).eval y) (μ := Real.sin (hH.eigenvalues j))
      (x := hH.eigenvectorBasis j)
      (by ext r; exact congrFun (cfc_mulVec_eigenvector hH Real.sin j) r)
    have h1' : cfc (fun y : ℝ ↦ (arcsinPoly K).eval y) (cfc Real.sin H) *ᵥ
        (hH.eigenvectorBasis j).ofLp =
        (((arcsinPoly K).eval (Real.sin (hH.eigenvalues j)) : ℝ) : ℂ) •
          (hH.eigenvectorBasis j).ofLp :=
      congrArg WithLp.ofLp h1
    exact h1'.trans (cfc_mulVec_eigenvector hH (fun x ↦ (arcsinPoly K).eval (Real.sin x)) j).symm
  have htarget : (((2 / Real.pi : ℝ) : ℂ) • H) = cfc (fun x : ℝ ↦ (2 / Real.pi) * x) H := by
    refine eq_of_mulVec_eigenvectorBasis_eq hH fun j ↦ ?_
    have heig : H *ᵥ (hH.eigenvectorBasis j).ofLp =
        ((hH.eigenvalues j : ℝ) : ℂ) • (hH.eigenvectorBasis j).ofLp := by
      simpa [Complex.real_smul] using hH.mulVec_eigenvectorBasis j
    rw [Matrix.smul_mulVec, heig, smul_smul, cfc_mulVec_eigenvector, Complex.ofReal_mul]
  rw [hcomp, htarget]
  refine norm_cfc_sub_cfc_le hH _ _ hε0.le fun j ↦ ?_
  have hev : |hH.eigenvalues j| ≤ 1 / 2 := by
    rw [hH.l2_opNorm_eq_norm_eigenvalues] at hHn
    simpa [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg (by norm_num)).mp hHn j
  have hsin_le : |Real.sin (hH.eigenvalues j)| ≤ 1 / 2 :=
    (Real.abs_sin_le_abs).trans hev
  have harcsin : Real.arcsin (Real.sin (hH.eigenvalues j)) = hH.eigenvalues j := by
    refine Real.arcsin_sin ?_ ?_
    · linarith [(abs_le.mp hev).1, Real.pi_gt_three]
    · linarith [(abs_le.mp hev).2, Real.pi_gt_three]
  have happ := arcsinPoly_approx K (r := 1 / 2) (by norm_num) (by norm_num) hsin_le
  rw [harcsin] at happ
  refine happ.trans ?_
  have h2k_le : (2 * (K : ℝ) + 1) ≤ (2 : ℝ) ^ (K + 1) := by
    have hind : ∀ m : ℕ, 2 * m + 1 ≤ 2 ^ (m + 1) := by
      intro m; induction m with
      | zero => norm_num
      | succ m ih =>
        have h1 : (1 : ℕ) ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by norm_num)
        rw [pow_succ]; omega
    exact_mod_cast hind K
  have hpi : 2 / Real.pi / (2 * (1 - (1 / 2 : ℝ) ^ 2)) ≤ 1 := by
    have h1 : 2 / Real.pi / (2 * (1 - (1 / 2 : ℝ) ^ 2)) = 4 / (3 * Real.pi) := by ring
    rw [h1, div_le_one (by positivity)]; linarith [Real.pi_gt_three]
  have hpow : (1 / 2 : ℝ) ^ (K + 2) ≤ ε := by
    have hK_ge : 2 * Real.log (1 / ε) ≤ (K : ℝ) := Nat.le_ceil _
    have h12 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      have he1 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num; exact he1
      have hehalf : Real.exp (2⁻¹ : ℝ) ≤ 2 := by
        have : Real.exp (1 / 2 : ℝ) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        simpa [one_div] using this
      rw [Real.exp_neg, one_div]
      exact (inv_le_inv₀ two_pos (Real.exp_pos _)).mpr hehalf
    calc
      (1 / 2 : ℝ) ^ (K + 2) ≤ (1 / 2 : ℝ) ^ K :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right K 2)
      _ ≤ (Real.exp (-(1 / 2 : ℝ))) ^ K := pow_le_pow_left₀ (by norm_num) h12 K
      _ = Real.exp (-((K : ℝ) / 2)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-Real.log (1 / ε)) := Real.exp_le_exp.mpr (by linarith)
      _ = ε := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
  have hsplit : (1 / 2 : ℝ) ^ (2 * K + 3) = ((2 : ℝ) ^ (K + 1))⁻¹ * (1 / 2 : ℝ) ^ (K + 2) := by
    rw [one_div, inv_pow, inv_pow, ← mul_inv, ← pow_add]
    congr 2; omega
  calc
    2 / Real.pi * ((2 * (K : ℝ) + 1) / (2 * (1 - (1 / 2 : ℝ) ^ 2))) * (1 / 2 : ℝ) ^ (2 * K + 3)
        = (2 / Real.pi / (2 * (1 - (1 / 2 : ℝ) ^ 2))) *
            ((2 * (K : ℝ) + 1) * ((2 : ℝ) ^ (K + 1))⁻¹) * (1 / 2 : ℝ) ^ (K + 2) := by
      rw [hsplit]; ring
    _ ≤ 1 * 1 * ε := by
      have hratio : (2 * (K : ℝ) + 1) * ((2 : ℝ) ^ (K + 1))⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact h2k_le
      exact mul_le_mul (mul_le_mul hpi hratio (by positivity) zero_le_one) hpow
        (by positivity) (by norm_num)
    _ = ε := by ring

/-- **Logarithm of Unitary (`lemma: logarithmicofunitary`, `main.tex:106-109`)**: given
`U = exp(-i H)` with Hermitian `H` satisfying `‖H‖ ≤ 1 / 2` and `ε ∈ (0, 1 / 2]`, QSVT applied
to `sinBlockEncoding (U ^ 3)` with `(π² / 12) * arcsinPoly K` (`K = ⌈1800 log(3240000 / ε)⌉`,
degree `2 K + 1 = O(log(1 / ε))`) implements an `ε`-approximated unitary block encoding of
`(π / 2) • H` using `O(log(1 / ε))` uses of `U` and `Uᴴ`. -/
theorem lemma_logarithmicofunitary {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (hHn : ‖H‖ ≤ 1 / 2)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    let U : Matrix n n ℂ := NormedSpace.exp ((-Complex.I) • H)
    let K : ℕ := Nat.ceil (1800 * Real.log (3240000 / ε))
    ∃ φ : Fin (2 * K + 2) → ℝ,
      IsApproxBlockEncoding (false, (false, false)) ε
        (qsvtRealUnitary false (sinBlockEncoding (U ^ 3)) φ)
        (((Real.pi / 2 : ℝ) : ℂ) • H) := by
  intro U K
  have hU3_eq : U ^ 3 = NormedSpace.exp (((-Complex.I) * ((3 : ℝ) : ℂ)) • H) := by
    dsimp only [U]
    rw [← Matrix.exp_nsmul]
    congr 1; rw [← Nat.cast_smul_eq_nsmul ℂ 3, smul_smul]; congr 1; push_cast; ring
  have hsin_be : IsExactBlockEncoding false (sinBlockEncoding (U ^ 3))
      (cfc (fun x : ℝ ↦ Real.sin (3 * x)) H) := by
    rw [hU3_eq]; exact isExactBlockEncoding_sinBlockEncoding_exp hH 3
  have hsin_herm : (cfc (fun x : ℝ ↦ Real.sin (3 * x)) H).IsHermitian := IsSelfAdjoint.cfc
  let P : ℝ[X] := C (Real.pi ^ 2 / 12) * arcsinPoly K
  have hscale_pos : 0 < Real.pi ^ 2 / 12 := by positivity
  have hscale_le : Real.pi ^ 2 / 12 ≤ 1 := by
    have h1 : Real.pi ^ 2 ≤ 3.15 ^ 2 :=
      pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2
    linarith
  have hP_deg : P.natDegree ≤ 2 * K + 1 :=
    (natDegree_C_mul_le _ _).trans (arcsinPoly_natDegree_le K)
  have hP_odd : P.comp (-X) = (-1 : ℝ[X]) ^ (2 * K + 1) * P := by
    simp only [P, mul_comp, C_comp, arcsinPoly_odd K]
    ring
  have hP_bdd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ 1 := by
    intro x hx
    simp only [P, eval_mul, eval_C, abs_mul, abs_of_pos hscale_pos]
    exact (mul_le_mul hscale_le (arcsinPoly_abs_le_one K hx) (abs_nonneg _) zero_le_one).trans
      (by norm_num)
  obtain ⟨φ, hqsvt⟩ := hermitian_qsvt hsin_be hsin_herm P hP_deg hP_odd hP_bdd
  refine ⟨φ, hqsvt.mem_unitaryGroup, ?_⟩
  rw [hqsvt.blockExtract_eq]
  have hcomp : cfc (fun y : ℝ ↦ P.eval y) (cfc (fun x : ℝ ↦ Real.sin (3 * x)) H) =
      cfc (fun x : ℝ ↦ P.eval (Real.sin (3 * x))) H := by
    refine eq_of_mulVec_eigenvectorBasis_eq hH fun j ↦ ?_
    have h1 := hsin_herm.toEuclideanLin_cfc_apply_of_apply_eq_smul
      (fun y : ℝ ↦ P.eval y) (μ := Real.sin (3 * hH.eigenvalues j))
      (x := hH.eigenvectorBasis j)
      (by ext r; exact congrFun (cfc_mulVec_eigenvector hH (fun x ↦ Real.sin (3 * x)) j) r)
    have h1' : cfc (fun y : ℝ ↦ P.eval y) (cfc (fun x : ℝ ↦ Real.sin (3 * x)) H) *ᵥ
        (hH.eigenvectorBasis j).ofLp =
        ((P.eval (Real.sin (3 * hH.eigenvalues j)) : ℝ) : ℂ) • (hH.eigenvectorBasis j).ofLp :=
      congrArg WithLp.ofLp h1
    exact h1'.trans (cfc_mulVec_eigenvector hH (fun x ↦ P.eval (Real.sin (3 * x))) j).symm
  have htarget : (((Real.pi / 2 : ℝ) : ℂ) • H) = cfc (fun x : ℝ ↦ (Real.pi / 2) * x) H := by
    refine eq_of_mulVec_eigenvectorBasis_eq hH fun j ↦ ?_
    have heig : H *ᵥ (hH.eigenvectorBasis j).ofLp =
        ((hH.eigenvalues j : ℝ) : ℂ) • (hH.eigenvectorBasis j).ofLp := by
      simpa [Complex.real_smul] using hH.mulVec_eigenvectorBasis j
    rw [Matrix.smul_mulVec, heig, smul_smul, cfc_mulVec_eigenvector, Complex.ofReal_mul]
  rw [hcomp, htarget]
  refine norm_cfc_sub_cfc_le hH _ _ hε0.le fun j ↦ ?_
  have hev : |hH.eigenvalues j| ≤ 1 / 2 := by
    rw [hH.l2_opNorm_eq_norm_eigenvalues] at hHn
    simpa [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg (by norm_num)).mp hHn j
  have h3ev : |3 * hH.eigenvalues j| ≤ 3 / 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith
  have hsin_le : |Real.sin (3 * hH.eigenvalues j)| ≤ 1799 / 1800 := by
    have hsin_abs : |Real.sin (3 * hH.eigenvalues j)| = Real.sin |3 * hH.eigenvalues j| := by
      rcases le_total 0 (3 * hH.eigenvalues j) with hpos | hneg
      · rw [abs_of_nonneg hpos, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hpos
          (by linarith [(abs_le.mp h3ev).2, Real.pi_gt_three]))]
      · rw [abs_of_nonpos hneg, Real.sin_neg]
        have hsn : 0 ≤ Real.sin (-(3 * hH.eigenvalues j)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
            (by linarith [(abs_le.mp h3ev).1, Real.pi_gt_three])
        rw [Real.sin_neg] at hsn
        rw [abs_of_nonpos (by linarith)]
    rw [hsin_abs]
    have hmono := Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [abs_nonneg (3 * hH.eigenvalues j), Real.pi_pos],
        by linarith [Real.pi_gt_three]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩ h3ev
    exact hmono.trans sin_three_halves_le
  have harcsin : Real.arcsin (Real.sin (3 * hH.eigenvalues j)) = 3 * hH.eigenvalues j := by
    refine Real.arcsin_sin ?_ ?_
    · linarith [(abs_le.mp h3ev).1, Real.pi_gt_three]
    · linarith [(abs_le.mp h3ev).2, Real.pi_gt_three]
  have happ := arcsinPoly_approx K (r := 1799 / 1800) (by norm_num) (by norm_num) hsin_le
  rw [harcsin] at happ
  have hrew : P.eval (Real.sin (3 * hH.eigenvalues j)) - Real.pi / 2 * hH.eigenvalues j =
      (Real.pi ^ 2 / 12) *
        ((arcsinPoly K).eval (Real.sin (3 * hH.eigenvalues j)) -
          2 / Real.pi * (3 * hH.eigenvalues j)) := by
    simp only [P, eval_mul, eval_C]
    field_simp [Real.pi_ne_zero]; ring
  rw [hrew, abs_mul, abs_of_pos hscale_pos]
  have hcoeff : (Real.pi ^ 2 / 12) * (2 / Real.pi) ≤ 1 := by
    have h1 : (Real.pi ^ 2 / 12) * (2 / Real.pi) = Real.pi / 6 := by
      field_simp [Real.pi_ne_zero]; ring
    rw [h1]; linarith [Real.pi_lt_d2]
  have hden : (1 / 900 : ℝ) ≤ 2 * (1 - (1799 / 1800 : ℝ) ^ 2) := by norm_num
  have hpow_comb : (2 * (K : ℝ) + 1) * (1799 / 1800 : ℝ) ^ (2 * K + 3) ≤ ε / 900 := by
    have hK_ge : 1800 * Real.log (3240000 / ε) ≤ (K : ℝ) := Nat.le_ceil _
    have h1 : (1799 / 1800 : ℝ) ^ (2 * K + 3) ≤ (1 - 1 / 1800 : ℝ) ^ (2 * K + 1) := by
      rw [show (1 - 1 / 1800 : ℝ) = 1799 / 1800 by norm_num]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h2 : (1 - 1 / 1800 : ℝ) ^ (2 * K + 1) ≤ Real.exp (-((2 * (K : ℝ) + 1) / 1800)) := by
      have h := one_sub_pow_le_exp (by norm_num : (0 : ℝ) ≤ 1 / 1800) (by norm_num) (2 * K + 1)
      refine h.trans_eq ?_; congr 1; push_cast; ring
    have hlin : (2 * (K : ℝ) + 1) / 3600 ≤ Real.exp ((2 * (K : ℝ) + 1) / 3600) :=
      le_trans (by linarith) (Real.add_one_le_exp _)
    have hexp_prod : Real.exp ((2 * (K : ℝ) + 1) / 3600) *
        Real.exp (-((2 * (K : ℝ) + 1) / 1800)) = Real.exp (-((2 * (K : ℝ) + 1) / 3600)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      (2 * (K : ℝ) + 1) * (1799 / 1800 : ℝ) ^ (2 * K + 3)
          ≤ 3600 * ((2 * (K : ℝ) + 1) / 3600) * Real.exp (-((2 * (K : ℝ) + 1) / 1800)) := by
        have hle := h1.trans h2
        calc
          (2 * (K : ℝ) + 1) * (1799 / 1800 : ℝ) ^ (2 * K + 3)
              ≤ (2 * (K : ℝ) + 1) * Real.exp (-((2 * (K : ℝ) + 1) / 1800)) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
          _ = 3600 * ((2 * (K : ℝ) + 1) / 3600) * Real.exp (-((2 * (K : ℝ) + 1) / 1800)) := by ring
      _ ≤ 3600 * (Real.exp ((2 * (K : ℝ) + 1) / 3600) *
            Real.exp (-((2 * (K : ℝ) + 1) / 1800))) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le) (by norm_num)
      _ = 3600 * Real.exp (-((2 * (K : ℝ) + 1) / 3600)) := by rw [hexp_prod]
      _ ≤ 3600 * Real.exp (-Real.log (3240000 / ε)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
      _ = ε / 900 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]; ring
  calc
    Real.pi ^ 2 / 12 *
        |(arcsinPoly K).eval (Real.sin (3 * hH.eigenvalues j)) -
          2 / Real.pi * (3 * hH.eigenvalues j)|
        ≤ Real.pi ^ 2 / 12 *
            (2 / Real.pi * ((2 * (K : ℝ) + 1) / (2 * (1 - (1799 / 1800 : ℝ) ^ 2))) *
              (1799 / 1800 : ℝ) ^ (2 * K + 3)) :=
      mul_le_mul_of_nonneg_left happ hscale_pos.le
    _ = ((Real.pi ^ 2 / 12) * (2 / Real.pi)) *
          (((2 * (K : ℝ) + 1) * (1799 / 1800 : ℝ) ^ (2 * K + 3)) /
            (2 * (1 - (1799 / 1800 : ℝ) ^ 2))) := by ring
    _ ≤ 1 * ((ε / 900) / (1 / 900)) :=
      mul_le_mul hcoeff (div_le_div₀ (by positivity) hpow_comb (by norm_num) hden)
        (by positivity) zero_le_one
    _ = ε := by ring

/-! ### Part 2: Density Matrix Exponentiation and `lemma: logU` (`main.tex:98-103`) -/

/-- Bipartite SWAP matrix on `n × n`. -/
def swapMatrix (n : Type*) [DecidableEq n] : Matrix (n × n) (n × n) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- Partial-SWAP unitary `exp(-i S dt) = cos(dt) I - i sin(dt) S` on `n × n`. -/
def dmeSwapUnitary (n : Type*) [DecidableEq n] (dt : ℝ) : Matrix (n × n) (n × n) ℂ :=
  (Real.cos dt : ℂ) • (1 : Matrix (n × n) (n × n) ℂ) -
    (Complex.I * (Real.sin dt : ℂ)) • swapMatrix n

/-- Single step of density matrix exponentiation (Lloyd–Mohseni–Rebentrost 2014):
`ℰ_{ρ, dt}(σ) = Tr₁(e^{-i S dt} (ρ ⊗ σ) e^{i S dt})`. -/
def dmeStep {n : Type*} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) (dt : ℝ)
    (σ : Matrix n n ℂ) : Matrix n n ℂ :=
  Cslib.Quantum.partialTraceLeft
    (dmeSwapUnitary n dt * (ρ ⊗ₖ σ) * (dmeSwapUnitary n dt)ᴴ)

/-- `N`-copy iterated density matrix exponentiation channel `(ℰ_{ρ, dt})^[N](σ)`. -/
def dmeIter {n : Type*} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) (dt : ℝ) (N : ℕ)
    (σ : Matrix n n ℂ) : Matrix n n ℂ :=
  (dmeStep ρ dt)^[N] σ

private theorem swapMatrix_isHermitian (n : Type*) [DecidableEq n] :
    (swapMatrix n).IsHermitian := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [swapMatrix, conjTranspose_apply, of_apply]
  by_cases h : a₂ = b₁ ∧ b₂ = a₁
  · rcases h with ⟨rfl, rfl⟩; simp
  · have h' : ¬(a₁ = b₂ ∧ b₁ = a₂) := fun ⟨h1, h2⟩ ↦ h ⟨h2.symm, h1.symm⟩
    simp [h, h']

private theorem swapMatrix_mul_self (n : Type*) [Fintype n] [DecidableEq n] :
    swapMatrix n * swapMatrix n = 1 := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  rw [Finset.sum_eq_single b₁]
  · rw [Finset.sum_eq_single a₁]
    · simp only [swapMatrix, of_apply, and_self, ↓reduceIte, one_mul, Prod.mk.injEq]
      by_cases h : a₁ = a₂ ∧ b₁ = b₂
      · rcases h with ⟨rfl, rfl⟩; simp
      · have h' : ¬(b₁ = b₂ ∧ a₁ = a₂) := fun ⟨h1, h2⟩ ↦ h ⟨h2, h1⟩
        simp [h, h']
    · intro y _ hy; simp [swapMatrix, hy.symm]
    · simp
  · intro x _ hx; refine Finset.sum_eq_zero fun y _ ↦ by simp [swapMatrix, hx.symm]
  · simp

/-- `dmeSwapUnitary n dt` equals `exp((-I * dt) • swapMatrix n)` and is unitary. -/
theorem dmeSwapUnitary_eq_exp_and_unitary (n : Type*) [Fintype n] [DecidableEq n] (dt : ℝ) :
    dmeSwapUnitary n dt =
        NormedSpace.exp (((-Complex.I) * (dt : ℂ)) • swapMatrix n) ∧
      dmeSwapUnitary n dt ∈ Matrix.unitaryGroup (n × n) ℂ := by
  have hS_herm := swapMatrix_isHermitian n
  have hS_sq := swapMatrix_mul_self n
  have heq : dmeSwapUnitary n dt =
      NormedSpace.exp (((-Complex.I) * (dt : ℂ)) • swapMatrix n) := by
    refine eq_of_mulVec_eigenvectorBasis_eq hS_herm fun j ↦ ?_
    have heig : swapMatrix n *ᵥ (hS_herm.eigenvectorBasis j).ofLp =
        ((hS_herm.eigenvalues j : ℝ) : ℂ) • (hS_herm.eigenvectorBasis j).ofLp := by
      simpa [Complex.real_smul] using hS_herm.mulVec_eigenvectorBasis j
    have hsq_ev : hS_herm.eigenvalues j ^ 2 = 1 := by
      have h1 : (swapMatrix n * swapMatrix n) *ᵥ (hS_herm.eigenvectorBasis j).ofLp =
          (((hS_herm.eigenvalues j ^ 2 : ℝ) : ℂ)) • (hS_herm.eigenvectorBasis j).ofLp := by
        rw [← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, heig, smul_smul]
        congr 1; push_cast; ring
      rw [hS_sq, Matrix.one_mulVec] at h1
      have hne : (hS_herm.eigenvectorBasis j).ofLp ≠ 0 := by
        intro h0
        have hn := hS_herm.eigenvectorBasis.orthonormal.1 j
        have hzero : hS_herm.eigenvectorBasis j = 0 := by ext k; exact congrFun h0 k
        rw [hzero, norm_zero] at hn; norm_num at hn
      have hunit : (((hS_herm.eigenvalues j ^ 2 : ℝ) : ℂ)) = 1 := by
        by_contra hc
        have : ((((hS_herm.eigenvalues j ^ 2 : ℝ) : ℂ) - 1) •
            (hS_herm.eigenvectorBasis j).ofLp) = 0 := by
          rw [sub_smul, one_smul, ← h1, sub_self]
        exact (smul_eq_zero.mp this).elim (sub_ne_zero.mpr hc) hne
      exact_mod_cast hunit
    rw [dmeSwapUnitary, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, heig, smul_smul, ← sub_smul, exp_neg_I_smul_mulVec_eigenvector hS_herm]
    congr 1
    have hpm : hS_herm.eigenvalues j = 1 ∨ hS_herm.eigenvalues j = -1 := sq_eq_one_iff.mp hsq_ev
    rcases hpm with h1 | hm1
    · rw [h1]; push_cast
      rw [show -Complex.I * (dt : ℂ) * 1 = ((-dt : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I]
      push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
    · rw [hm1]; push_cast
      rw [show -Complex.I * (dt : ℂ) * (-1) = (dt : ℂ) * Complex.I by ring,
        Complex.exp_mul_I]
      ring
  exact ⟨heq, heq ▸ exp_neg_I_smul_mem_unitaryGroup hS_herm dt⟩

/-- Exact closed-form expansion of a single DME step for any density matrix `ρ` (with `Tr ρ = 1`)
and any operator `σ`:
`dmeStep ρ dt σ = cos²(dt) σ - i sin(dt) cos(dt) (ρ σ - σ ρ) + sin²(dt) Tr(σ) ρ`. -/
theorem dmeStep_eq {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ_tr : ρ.trace = 1) (dt : ℝ) (σ : Matrix n n ℂ) :
    dmeStep ρ dt σ =
      ((Real.cos dt ^ 2 : ℝ) : ℂ) • σ -
        (Complex.I * ((Real.sin dt * Real.cos dt : ℝ) : ℂ)) • (ρ * σ - σ * ρ) +
        (((Real.sin dt ^ 2 : ℝ) : ℂ) * σ.trace) • ρ := by
  have hS_herm := swapMatrix_isHermitian n
  have hU_conj : (dmeSwapUnitary n dt)ᴴ =
      (Real.cos dt : ℂ) • (1 : Matrix (n × n) (n × n) ℂ) +
        (Complex.I * (Real.sin dt : ℂ)) • swapMatrix n := by
    rw [dmeSwapUnitary, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hS_herm.eq]
    simp only [Complex.star_def, Complex.conj_ofReal, map_mul, Complex.conj_I, neg_mul,
      neg_smul, sub_neg_eq_add]
  have hexpand : dmeSwapUnitary n dt * (ρ ⊗ₖ σ) * (dmeSwapUnitary n dt)ᴴ =
      ((Real.cos dt ^ 2 : ℝ) : ℂ) • (ρ ⊗ₖ σ) +
        (Complex.I * ((Real.sin dt * Real.cos dt : ℝ) : ℂ)) • ((ρ ⊗ₖ σ) * swapMatrix n) -
        (Complex.I * ((Real.sin dt * Real.cos dt : ℝ) : ℂ)) • (swapMatrix n * (ρ ⊗ₖ σ)) +
        ((Real.sin dt ^ 2 : ℝ) : ℂ) • (swapMatrix n * (ρ ⊗ₖ σ) * swapMatrix n) := by
    rw [hU_conj, dmeSwapUnitary]
    simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub,
      one_mul, mul_one, smul_smul]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hc1 : (Real.cos dt : ℂ) * (Real.cos dt : ℂ) = ((Real.cos dt ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    have hc2 : (Real.cos dt : ℂ) * (Complex.I * (Real.sin dt : ℂ)) =
        Complex.I * ((Real.sin dt * Real.cos dt : ℝ) : ℂ) := by push_cast; ring
    have hc3 : (Complex.I * (Real.sin dt : ℂ)) * (Real.cos dt : ℂ) =
        Complex.I * ((Real.sin dt * Real.cos dt : ℝ) : ℂ) := by push_cast; ring
    have hc4 : (Complex.I * (Real.sin dt : ℂ)) * (Complex.I * (Real.sin dt : ℂ)) =
        -(((Real.sin dt ^ 2 : ℝ) : ℂ)) := by
      calc
        Complex.I * (Real.sin dt : ℂ) * (Complex.I * (Real.sin dt : ℂ))
            = (Complex.I * Complex.I) * ((Real.sin dt : ℂ) * (Real.sin dt : ℂ)) := by ring
        _ = -(((Real.sin dt ^ 2 : ℝ) : ℂ)) := by rw [hI2]; push_cast; ring
    rw [hc1, hc2, hc3, hc4, neg_smul, sub_neg_eq_add]
    abel
  ext i j
  rw [dmeStep, hexpand, Cslib.Quantum.partialTraceLeft_apply]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hp1 : ∑ k : n, (ρ ⊗ₖ σ) (k, i) (k, j) = σ i j := by
    simp only [kroneckerMap_apply, ← Finset.sum_mul]
    change ρ.trace * σ i j = σ i j
    rw [hρ_tr, one_mul]
  have hp2 : ∑ k : n, ((ρ ⊗ₖ σ) * swapMatrix n) (k, i) (k, j) = (σ * ρ) i j := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single k]
      · simp [swapMatrix, kroneckerMap_apply, mul_comm]
      · intro b _ hb; simp [swapMatrix, hb]
      · simp
    · intro a _ ha; refine Finset.sum_eq_zero fun b _ ↦ by simp [swapMatrix, ha]
    · simp
  have hp3 : ∑ k : n, (swapMatrix n * (ρ ⊗ₖ σ)) (k, i) (k, j) = (ρ * σ) i j := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single k]
      · simp [swapMatrix, kroneckerMap_apply]
      · intro b _ hb; simp [swapMatrix, hb.symm]
      · simp
    · intro a _ ha; refine Finset.sum_eq_zero fun b _ ↦ by simp [swapMatrix, ha.symm]
    · simp
  have hp4 : ∑ k : n, (swapMatrix n * (ρ ⊗ₖ σ) * swapMatrix n) (k, i) (k, j) =
      σ.trace * ρ i j := by
    have hent : ∀ k : n, (swapMatrix n * (ρ ⊗ₖ σ) * swapMatrix n) (k, i) (k, j) =
        ρ i j * σ k k := by
      intro k
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single k]
        · rw [Matrix.mul_apply, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single k]
            · simp [swapMatrix, kroneckerMap_apply]
            · intro b _ hb; simp [swapMatrix, hb.symm]
            · simp
          · intro a _ ha; refine Finset.sum_eq_zero fun b _ ↦ by simp [swapMatrix, ha.symm]
          · simp
        · intro b _ hb; simp [swapMatrix, hb]
        · simp
      · intro a _ ha; refine Finset.sum_eq_zero fun b _ ↦ by simp [swapMatrix, ha]
      · simp
    simp_rw [hent, ← Finset.mul_sum]
    change ρ i j * σ.trace = σ.trace * ρ i j
    ring
  rw [hp1, hp2, hp3, hp4]
  ring

private theorem traceNorm_mul_density_mul_le {n : Type*} [Fintype n] [DecidableEq n]
    {σ : Matrix n n ℂ} (hσ : IsDensityMatrix σ) (A B : Matrix n n ℂ) :
    (A * σ * B).traceNorm ≤ ‖A‖ * ‖B‖ := by
  obtain ⟨U, hU, hmax, _⟩ := Matrix.traceNorm_eq_max_re_trace (A * σ * B)
  rw [← hmax]
  let hH := hσ.posSemidef.isHermitian
  let M : Matrix n n ℂ := B * Uᴴ * A
  have htr : (Uᴴ * (A * σ * B)).trace =
      ∑ i : n, (hH.eigenvalues i : ℂ) *
        ⟪hH.eigenvectorBasis i, M.toEuclideanLin (hH.eigenvectorBasis i)⟫_ℂ := by
    have hcyc : (Uᴴ * (A * σ * B)).trace = (M * σ).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc]
    rw [hcyc]
    let V : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
    have hspec : σ = V * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Vᴴ := by
      simpa [V, star_eq_conjTranspose, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
    conv_lhs => rw [hspec]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.mul_assoc Vᴴ M V]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm]
    congr 1
    have hcol : ∀ r : n, V r i = (hH.eigenvectorBasis i).ofLp r := by
      intro r; simp [V, Matrix.IsHermitian.eigenvectorUnitary_apply]
    simp only [conjTranspose_apply, hcol, PiLp.inner_apply, RCLike.inner_apply]
    change ∑ x : n, (∑ y : n, star ((hH.eigenvectorBasis i).ofLp y) * M y x) *
        (hH.eigenvectorBasis i).ofLp x =
      ∑ y : n, (M *ᵥ (hH.eigenvectorBasis i).ofLp) y * star ((hH.eigenvectorBasis i).ofLp y)
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  rw [htr, Complex.re_sum]
  have hM_norm : ‖M‖ ≤ ‖A‖ * ‖B‖ := by
    calc
      ‖B * Uᴴ * A‖ ≤ ‖B * Uᴴ‖ * ‖A‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖B‖ * ‖Uᴴ‖) * ‖A‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (‖B‖ * 1) * ‖A‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (norm_unitary_le_one (conjTranspose_mem_unitaryGroup hU))
            (norm_nonneg _)) (norm_nonneg _)
      _ = ‖A‖ * ‖B‖ := by ring
  calc
    ∑ i : n, ((hH.eigenvalues i : ℂ) *
        ⟪hH.eigenvectorBasis i, M.toEuclideanLin (hH.eigenvectorBasis i)⟫_ℂ).re
        ≤ ∑ i : n, hH.eigenvalues i * (‖A‖ * ‖B‖) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Complex.re_ofReal_mul]
      refine mul_le_mul_of_nonneg_left ?_ (isDensityMatrix_eigenvalues_nonneg hσ i)
      have hv : ‖hH.eigenvectorBasis i‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
      calc
        (⟪hH.eigenvectorBasis i, M.toEuclideanLin (hH.eigenvectorBasis i)⟫_ℂ).re
            ≤ ‖⟪hH.eigenvectorBasis i, M.toEuclideanLin (hH.eigenvectorBasis i)⟫_ℂ‖ :=
          Complex.re_le_norm _
        _ ≤ ‖hH.eigenvectorBasis i‖ * ‖M.toEuclideanLin (hH.eigenvectorBasis i)‖ :=
          norm_inner_le_norm _ _
        _ = ‖M.toEuclideanLin (hH.eigenvectorBasis i)‖ := by rw [hv, one_mul]
        _ ≤ ‖M‖ * ‖hH.eigenvectorBasis i‖ := by
          rw [Matrix.l2_opNorm_def]
          exact ContinuousLinearMap.le_opNorm
            ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M) _
        _ = ‖M‖ := by rw [hv, mul_one]
        _ ≤ ‖A‖ * ‖B‖ := hM_norm
    _ = (∑ i : n, hH.eigenvalues i) * (‖A‖ * ‖B‖) := by rw [Finset.sum_mul]
    _ = ‖A‖ * ‖B‖ := by rw [isDensityMatrix_sum_eigenvalues_eq_one hσ, one_mul]

private theorem traceNorm_kronecker_density_le {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) (Δ : Matrix n n ℂ) :
    (ρ ⊗ₖ Δ).traceNorm ≤ Δ.traceNorm := by
  let hH := hρ.posSemidef.isHermitian
  have hdecomp : ρ = ∑ i : n, (hH.eigenvalues i : ℂ) •
      Cslib.Quantum.pureState (hH.eigenvectorBasis i) := by
    let V : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
    have hspec : ρ = V * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Vᴴ := by
      simpa [V, star_eq_conjTranspose, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
    conv_lhs => rw [hspec]
    ext a b
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Cslib.Quantum.pureState_apply, conjTranspose_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcol : ∀ r : n, V r i = (hH.eigenvectorBasis i).ofLp r := by
      intro r; simp [V, Matrix.IsHermitian.eigenvectorUnitary_apply]
    rw [hcol a, hcol b]
    change (hH.eigenvectorBasis i).ofLp a * (hH.eigenvalues i : ℂ) *
        star ((hH.eigenvectorBasis i).ofLp b) =
      (hH.eigenvalues i : ℂ) * ((hH.eigenvectorBasis i).ofLp a *
        star ((hH.eigenvectorBasis i).ofLp b))
    ring
  have hkron_sum : ρ ⊗ₖ Δ = ∑ i : n, (hH.eigenvalues i : ℂ) •
      (Cslib.Quantum.pureState (hH.eigenvectorBasis i) ⊗ₖ Δ) := by
    conv_lhs => rw [hdecomp]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hkron_sum]
  have hsum_le : ∀ s : Finset n,
      (∑ i ∈ s, (hH.eigenvalues i : ℂ) •
        (Cslib.Quantum.pureState (hH.eigenvectorBasis i) ⊗ₖ Δ)).traceNorm ≤
        ∑ i ∈ s, hH.eigenvalues i * Δ.traceNorm := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Matrix.traceNorm_zero]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      refine (Matrix.traceNorm_add_le _ _).trans (add_le_add ?_ ih)
      rw [Matrix.traceNorm_smul, Complex.norm_real,
        Real.norm_of_nonneg (isDensityMatrix_eigenvalues_nonneg hρ i)]
      let W : Matrix (n × n) n ℂ :=
        Matrix.of fun p c ↦ if p.2 = c then (hH.eigenvectorBasis i).ofLp p.1 else 0
      have hW_iso : Wᴴ * W = 1 := by
        ext c₁ c₂
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
        by_cases hc : c₁ = c₂
        · subst hc
          simp only [↓reduceIte]
          have hsum_v : ∑ a : n, ∑ b : n, Wᴴ c₁ (a, b) * W (a, b) c₁ =
              ⟪hH.eigenvectorBasis i, hH.eigenvectorBasis i⟫_ℂ := by
            rw [PiLp.inner_apply]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_eq_single c₁]
            · simp only [W, conjTranspose_apply, of_apply, ↓reduceIte, RCLike.inner_apply,
                Complex.star_def, mul_comm]
            · intro b _ hb; simp [W, conjTranspose_apply, hb]
            · simp
          rw [hsum_v, orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal i i]; simp
        · simp only [hc, ↓reduceIte]
          refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
          by_cases h1 : b = c₁
          · subst h1; simp [W, conjTranspose_apply, hc]
          · simp [W, conjTranspose_apply, h1]
      have hconj_eq : Cslib.Quantum.pureState (hH.eigenvectorBasis i) ⊗ₖ Δ = W * Δ * Wᴴ := by
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
        rw [kroneckerMap_apply, Cslib.Quantum.pureState_apply, Matrix.mul_apply]
        rw [Finset.sum_eq_single b₂]
        · rw [Matrix.mul_apply, Finset.sum_eq_single b₁]
          · simp only [W, conjTranspose_apply, of_apply, ↓reduceIte]
            ring
          · intro c _ hc; simp [W, Ne.symm hc]
          · simp
        · intro c _ hc; simp [W, conjTranspose_apply, Ne.symm hc]
        · simp
      rw [hconj_eq, Matrix.traceNorm_isometry_conj hW_iso Δ]
  calc
    (∑ i : n, (hH.eigenvalues i : ℂ) •
        (Cslib.Quantum.pureState (hH.eigenvectorBasis i) ⊗ₖ Δ)).traceNorm
        ≤ ∑ i : n, hH.eigenvalues i * Δ.traceNorm := hsum_le Finset.univ
    _ = (∑ i : n, hH.eigenvalues i) * Δ.traceNorm := by rw [Finset.sum_mul]
    _ = Δ.traceNorm := by rw [isDensityMatrix_sum_eigenvalues_eq_one hρ, one_mul]

/-- `dmeStep` preserves density matrices. -/
theorem dmeStep_isDensityMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) (dt : ℝ) :
    IsDensityMatrix (dmeStep ρ dt σ) := by
  have hprod : IsDensityMatrix (ρ ⊗ₖ σ) :=
    ⟨hρ.posSemidef.kronecker hσ.posSemidef, by
      rw [Matrix.trace_kronecker, hρ.trace_eq_one, hσ.trace_eq_one, mul_one]⟩
  have hU := (dmeSwapUnitary_eq_exp_and_unitary n dt).2
  exact (hprod.conj_unitary hU).partialTraceLeft

private theorem exp_linear_remainder_norm {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) (dt : ℝ) :
    ‖NormedSpace.exp (((-Complex.I) * (dt : ℂ)) • ρ) -
      (1 - (Complex.I * (dt : ℂ)) • ρ)‖ ≤ dt ^ 2 / 2 := by
  let hH := hρ.posSemidef.isHermitian
  refine norm_le_of_eigenvectorBasis_smul hH
    (w := fun i ↦ Complex.exp (-Complex.I * (dt : ℂ) * (hH.eigenvalues i : ℂ)) -
      (1 - Complex.I * (dt : ℂ) * (hH.eigenvalues i : ℂ)))
    (fun i ↦ ?_) (by positivity) fun i ↦ ?_
  · have heig : ρ *ᵥ (hH.eigenvectorBasis i).ofLp =
        ((hH.eigenvalues i : ℝ) : ℂ) • (hH.eigenvectorBasis i).ofLp := by
      simpa [Complex.real_smul] using hH.mulVec_eigenvectorBasis i
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      exp_neg_I_smul_mulVec_eigenvector hH dt i, heig, smul_smul]
    rw [sub_smul, sub_smul, one_smul]
  · let θ : ℝ := dt * hH.eigenvalues i
    have hθ_le : |θ| ≤ |dt| := by
      dsimp only [θ]; rw [abs_mul, abs_of_nonneg (isDensityMatrix_eigenvalues_nonneg hρ i)]
      exact mul_le_of_le_one_right (abs_nonneg dt) (isDensityMatrix_eigenvalues_le_one hρ i)
    have harg : Complex.exp (-Complex.I * (dt : ℂ) * (hH.eigenvalues i : ℂ)) -
        (1 - Complex.I * (dt : ℂ) * (hH.eigenvalues i : ℂ)) =
        ((Real.cos θ - 1 : ℝ) : ℂ) + ((θ - Real.sin θ : ℝ) : ℂ) * Complex.I := by
      have h1 : Complex.exp (-Complex.I * (dt : ℂ) * (hH.eigenvalues i : ℂ)) =
          (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
        rw [show -Complex.I * (dt : ℂ) * (hH.eigenvalues i : ℂ) =
            ((-θ : ℝ) : ℂ) * Complex.I by dsimp only [θ]; push_cast; ring,
          Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
        push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
      rw [h1]; dsimp only [θ]; push_cast; ring
    rw [harg]
    have hnorm_sq : ‖((Real.cos θ - 1 : ℝ) : ℂ) + ((θ - Real.sin θ : ℝ) : ℂ) * Complex.I‖ ^ 2 =
        (Real.cos θ - 1) ^ 2 + (θ - Real.sin θ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hkey : ∀ t : ℝ, 0 ≤ t →
        (Real.cos t - 1) ^ 2 + (t - Real.sin t) ^ 2 ≤ (t ^ 2 / 2) ^ 2 := by
      intro t ht
      have hcos_lb : ∀ x : ℝ, 0 ≤ x → 1 - x ^ 2 / 2 ≤ Real.cos x := by
        intro x hx
        have hm : MonotoneOn (fun y : ℝ ↦ Real.cos y + y ^ 2 / 2) (Set.Icc 0 x) :=
          monotoneOn_of_hasDerivAt_nonneg (by fun_prop)
            (fun y _ ↦ by
              convert (Real.hasDerivAt_cos y).add ((hasDerivAt_pow 2 y).div_const 2) using 1)
            (fun y hy ↦ by
              have h1 := Real.abs_sin_le_abs (x := y)
              rw [abs_of_nonneg hy.1.le] at h1
              linarith [(le_abs_self _).trans h1])
        have h0 := hm ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
        simp only [Real.cos_zero, zero_pow two_ne_zero, zero_div, add_zero] at h0
        linarith
      have hmono : MonotoneOn (fun x : ℝ ↦
          x ^ 4 / 4 - ((Real.cos x - 1) ^ 2 + (x - Real.sin x) ^ 2)) (Set.Icc 0 t) :=
        monotoneOn_of_hasDerivAt_nonneg (by fun_prop)
          (fun x _ ↦ by
            have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ 4 / 4) (x ^ 3) x := by
              convert (hasDerivAt_pow 4 x).div_const 4 using 1; ring
            have hd2 : HasDerivAt (fun y : ℝ ↦ (Real.cos y - 1) ^ 2)
                (2 * (Real.cos x - 1) * (-Real.sin x)) x := by
              have h := (hasDerivAt_pow 2 (Real.cos x - 1)).comp x
                ((Real.hasDerivAt_cos x).sub_const 1)
              change HasDerivAt (fun y : ℝ ↦ (Real.cos y - 1) ^ 2) _ x at h
              convert h using 1; ring
            have hd3 : HasDerivAt (fun y : ℝ ↦ (y - Real.sin y) ^ 2)
                (2 * (x - Real.sin x) * (1 - Real.cos x)) x := by
              have h := (hasDerivAt_pow 2 (x - Real.sin x)).comp x
                ((hasDerivAt_id' x).sub (Real.hasDerivAt_sin x))
              change HasDerivAt (fun y : ℝ ↦ (y - Real.sin y) ^ 2) _ x at h
              convert h using 1; ring
            convert hd1.sub (hd2.add hd3) using 1)
          (fun x hx ↦ by
            have hc := hcos_lb x hx.1.le
            have hfact : x ^ 3 - (2 * (Real.cos x - 1) * -Real.sin x +
                2 * (x - Real.sin x) * (1 - Real.cos x)) =
                x * (x ^ 2 - 2 * (1 - Real.cos x)) := by ring
            rw [hfact]
            exact mul_nonneg hx.1.le (by linarith))
      have h0 := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
      simp only [zero_pow (by norm_num : 4 ≠ 0), zero_div, Real.cos_zero, sub_self,
        zero_pow two_ne_zero, Real.sin_zero, add_zero] at h0
      linarith
    have hsq_bound : (Real.cos θ - 1) ^ 2 + (θ - Real.sin θ) ^ 2 ≤ (dt ^ 2 / 2) ^ 2 := by
      have h1 : (Real.cos |θ| - 1) ^ 2 + (|θ| - Real.sin |θ|) ^ 2 ≤ (|θ| ^ 2 / 2) ^ 2 :=
        hkey |θ| (abs_nonneg θ)
      have heq_abs : (Real.cos |θ| - 1) ^ 2 + (|θ| - Real.sin |θ|) ^ 2 =
          (Real.cos θ - 1) ^ 2 + (θ - Real.sin θ) ^ 2 := by
        rcases le_total 0 θ with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h, Real.cos_neg, Real.sin_neg]; ring
      rw [heq_abs, sq_abs] at h1
      have hθ2 : θ ^ 2 ≤ dt ^ 2 := by
        rw [← sq_abs θ, ← sq_abs dt]; exact pow_le_pow_left₀ (abs_nonneg _) hθ_le 2
      exact h1.trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    nlinarith [norm_nonneg (((Real.cos θ - 1 : ℝ) : ℂ) + ((θ - Real.sin θ : ℝ) : ℂ) * Complex.I),
      sq_nonneg (dt ^ 2 / 2)]

private theorem abs_sub_sin_mul_cos_le_sq (dt : ℝ) :
    |dt - Real.sin dt * Real.cos dt| ≤ dt ^ 2 := by
  have hpos : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - Real.sin t ∧ t - Real.sin t ≤ t ^ 2 / 2 := by
    intro t ht
    have h1 : Real.sin t ≤ t := by
      have h := Real.abs_sin_le_abs (x := t); rw [abs_of_nonneg ht] at h
      exact (le_abs_self _).trans h
    have hm : MonotoneOn (fun x : ℝ ↦ x ^ 2 / 2 - (x - Real.sin x)) (Set.Icc 0 t) :=
      monotoneOn_of_hasDerivAt_nonneg (by fun_prop)
        (fun x _ ↦ by
          convert ((hasDerivAt_pow 2 x).div_const 2).sub
            ((hasDerivAt_id' x).sub (Real.hasDerivAt_sin x)) using 1)
        (fun x hx ↦ by
          have hm2 : MonotoneOn (fun y : ℝ ↦ y + Real.cos y) (Set.Icc 0 x) :=
            monotoneOn_of_hasDerivAt_nonneg (by fun_prop)
              (fun y _ ↦ (hasDerivAt_id' y).add (Real.hasDerivAt_cos y))
              (fun y _ ↦ by linarith [Real.sin_le_one y])
          have h0 := hm2 ⟨le_rfl, hx.1.le⟩ ⟨hx.1.le, le_rfl⟩ hx.1.le
          simp only [zero_add, Real.cos_zero] at h0; linarith)
    have h0 := hm ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    simp only [zero_pow two_ne_zero, zero_div, Real.sin_zero, sub_self] at h0
    exact ⟨by linarith, by linarith⟩
  have h2 : |2 * dt - Real.sin (2 * dt)| ≤ 2 * dt ^ 2 := by
    rcases le_total 0 dt with h | h
    · have hp := hpos (2 * dt) (by linarith)
      rw [abs_of_nonneg hp.1]; linarith
    · have hp := hpos (-2 * dt) (by linarith)
      have heq : 2 * dt - Real.sin (2 * dt) = -(-2 * dt - Real.sin (-2 * dt)) := by
        rw [show -2 * dt = -(2 * dt) by ring, Real.sin_neg]; ring
      rw [heq, abs_neg, abs_of_nonneg hp.1]; linarith
  have hrew : dt - Real.sin dt * Real.cos dt = (2 * dt - Real.sin (2 * dt)) / 2 := by
    rw [Real.sin_two_mul]; ring
  rw [hrew, abs_div, abs_two]
  linarith

/-- **Single-Step DME Error Bound**: for any density matrices `ρ, σ` and step size `|dt| ≤ 1`,
`traceDistance (dmeStep ρ dt σ) (e^{-i ρ dt} σ e^{i ρ dt}) ≤ 4 dt²` (dimension-independent). -/
theorem dme_step_error {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    {dt : ℝ} (hdt : |dt| ≤ 1) :
    Cslib.Quantum.traceDistance (dmeStep ρ dt σ)
      (NormedSpace.exp (((-Complex.I) * (dt : ℂ)) • ρ) * σ *
        (NormedSpace.exp (((-Complex.I) * (dt : ℂ)) • ρ))ᴴ) ≤ 4 * dt ^ 2 := by
  let U := NormedSpace.exp (((-Complex.I) * (dt : ℂ)) • ρ)
  let R := U - (1 - (Complex.I * (dt : ℂ)) • ρ)
  have hU_unit : U ∈ Matrix.unitaryGroup n ℂ :=
    exp_neg_I_smul_mem_unitaryGroup hρ.posSemidef.isHermitian dt
  have hR_norm : ‖R‖ ≤ dt ^ 2 / 2 := exp_linear_remainder_norm hρ dt
  have hU_eq : U = (1 - (Complex.I * (dt : ℂ)) • ρ) + R := by dsimp only [R]; abel
  have hUh_eq : Uᴴ = (1 + (Complex.I * (dt : ℂ)) • ρ) + Rᴴ := by
    rw [hU_eq, Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, hρ.posSemidef.isHermitian.eq]
    simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul,
      neg_smul, sub_neg_eq_add]
  have hdiff : dmeStep ρ dt σ - U * σ * Uᴴ =
      (-((Real.sin dt ^ 2 : ℝ) : ℂ)) • σ +
        ((Real.sin dt ^ 2 : ℝ) : ℂ) • ρ +
        (Complex.I * (((dt - Real.sin dt * Real.cos dt : ℝ) : ℂ))) • (ρ * σ - σ * ρ) -
        (((dt ^ 2 : ℝ) : ℂ)) • (ρ * σ * ρ) -
        R * σ * Uᴴ -
        (1 - (Complex.I * (dt : ℂ)) • ρ) * σ * Rᴴ := by
    rw [dmeStep_eq hρ.trace_eq_one dt σ, hσ.trace_eq_one, mul_one]
    have hUσUh : U * σ * Uᴴ =
        σ - (Complex.I * (dt : ℂ)) • (ρ * σ - σ * ρ) +
          ((dt ^ 2 : ℝ) : ℂ) • (ρ * σ * ρ) +
          R * σ * Uᴴ + (1 - (Complex.I * (dt : ℂ)) • ρ) * σ * Rᴴ := by
      have hstep1 : U * σ * Uᴴ = (1 - (Complex.I * (dt : ℂ)) • ρ) * σ * Uᴴ + R * σ * Uᴴ := by
        calc
          U * σ * Uᴴ = ((1 - (Complex.I * (dt : ℂ)) • ρ) + R) * σ * Uᴴ := by
            exact congrArg (fun X ↦ X * σ * Uᴴ) hU_eq
          _ = (1 - (Complex.I * (dt : ℂ)) • ρ) * σ * Uᴴ + R * σ * Uᴴ := by
            rw [add_mul, add_mul]
      have hstep2 : (1 - (Complex.I * (dt : ℂ)) • ρ) * σ * Uᴴ =
          (1 - (Complex.I * (dt : ℂ)) • ρ) * σ * (1 + (Complex.I * (dt : ℂ)) • ρ) +
            (1 - (Complex.I * (dt : ℂ)) • ρ) * σ * Rᴴ := by
        rw [hUh_eq, mul_add]
      have hmain : (1 - (Complex.I * (dt : ℂ)) • ρ) * σ * (1 + (Complex.I * (dt : ℂ)) • ρ) =
          σ - (Complex.I * (dt : ℂ)) • (ρ * σ - σ * ρ) +
            ((dt ^ 2 : ℝ) : ℂ) • (ρ * σ * ρ) := by
        simp only [sub_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul,
          smul_sub]
        have hI2 : (Complex.I * (dt : ℂ)) * (Complex.I * (dt : ℂ)) = -((dt ^ 2 : ℝ) : ℂ) := by
          calc
            Complex.I * (dt : ℂ) * (Complex.I * (dt : ℂ))
                = (Complex.I * Complex.I) * ((dt : ℂ) * (dt : ℂ)) := by ring
            _ = -((dt ^ 2 : ℝ) : ℂ) := by rw [Complex.I_mul_I]; push_cast; ring
        rw [hI2, neg_smul, sub_neg_eq_add]
        abel
      rw [hstep1, hstep2, hmain]; abel
    rw [hUσUh]
    have hcos_sin : ((Real.cos dt ^ 2 : ℝ) : ℂ) • σ - σ =
        (-((Real.sin dt ^ 2 : ℝ) : ℂ)) • σ := by
      have h1 : Real.cos dt ^ 2 - 1 = -(Real.sin dt ^ 2) := by linarith [Real.sin_sq_add_cos_sq dt]
      conv_lhs => arg 2; rw [← one_smul ℂ σ]
      rw [← sub_smul]; congr 1; exact_mod_cast h1
    have hcomm_c : (Complex.I * ((dt - Real.sin dt * Real.cos dt : ℝ) : ℂ)) • (ρ * σ - σ * ρ) =
        (Complex.I * (dt : ℂ)) • (ρ * σ - σ * ρ) -
          (Complex.I * ((Real.sin dt * Real.cos dt : ℝ) : ℂ)) • (ρ * σ - σ * ρ) := by
      rw [← sub_smul]; congr 1; push_cast; ring
    rw [hcomm_c, ← hcos_sin]; abel
  have hnorm1 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := norm_unitary_le_one (Submonoid.one_mem _)
  have hσ_tn : σ.traceNorm ≤ 1 := by
    have h := traceNorm_mul_density_mul_le hσ 1 1
    simp only [one_mul, mul_one] at h
    exact h.trans (by nlinarith [hnorm1, norm_nonneg (1 : Matrix n n ℂ)])
  have hρ_tn : ρ.traceNorm ≤ 1 := by
    have h := traceNorm_mul_density_mul_le hρ 1 1
    simp only [one_mul, mul_one] at h
    exact h.trans (by nlinarith [hnorm1, norm_nonneg (1 : Matrix n n ℂ)])
  have hsin_sq : Real.sin dt ^ 2 ≤ dt ^ 2 := by
    rw [← sq_abs (Real.sin dt), ← sq_abs dt]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  have hterm1 : ((-((Real.sin dt ^ 2 : ℝ) : ℂ)) • σ).traceNorm ≤ dt ^ 2 := by
    rw [Matrix.traceNorm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hσ_tn (sq_nonneg _)).trans (by linarith)
  have hterm2 : (((Real.sin dt ^ 2 : ℝ) : ℂ) • ρ).traceNorm ≤ dt ^ 2 := by
    rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hρ_tn (sq_nonneg _)).trans (by linarith)
  have hterm3 : ((Complex.I * (((dt - Real.sin dt * Real.cos dt : ℝ) : ℂ))) •
      (ρ * σ - σ * ρ)).traceNorm ≤ 2 * dt ^ 2 := by
    rw [Matrix.traceNorm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    have hcomm_tn : (ρ * σ - σ * ρ).traceNorm ≤ 2 := by
      rw [sub_eq_add_neg]
      refine (Matrix.traceNorm_add_le _ _).trans ?_
      rw [Matrix.traceNorm_neg]
      have ha : (ρ * σ).traceNorm ≤ 1 := by
        simpa [mul_one] using (traceNorm_mul_density_mul_le hσ ρ 1).trans
          ((mul_le_mul (isDensityMatrix_norm_le_one hρ) hnorm1 (norm_nonneg _) zero_le_one).trans
            (by norm_num))
      have hb : (σ * ρ).traceNorm ≤ 1 := by
        simpa [one_mul] using (traceNorm_mul_density_mul_le hσ 1 ρ).trans
          ((mul_le_mul hnorm1 (isDensityMatrix_norm_le_one hρ) (norm_nonneg _) zero_le_one).trans
            (by norm_num))
      linarith
    exact (mul_le_mul (abs_sub_sin_mul_cos_le_sq dt) hcomm_tn (Matrix.traceNorm_nonneg _)
      (sq_nonneg dt)).trans (by linarith)
  have hterm4 : ((((dt ^ 2 : ℝ) : ℂ)) • (ρ * σ * ρ)).traceNorm ≤ dt ^ 2 := by
    rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have hρσρ : (ρ * σ * ρ).traceNorm ≤ 1 :=
      (traceNorm_mul_density_mul_le hσ ρ ρ).trans
        ((mul_le_mul (isDensityMatrix_norm_le_one hρ) (isDensityMatrix_norm_le_one hρ)
          (norm_nonneg _) zero_le_one).trans (by norm_num))
    exact (mul_le_mul_of_nonneg_left hρσρ (sq_nonneg _)).trans (by linarith)
  have hterm5 : (R * σ * Uᴴ).traceNorm ≤ dt ^ 2 / 2 := by
    refine (traceNorm_mul_density_mul_le hσ R Uᴴ).trans ?_
    exact (mul_le_mul hR_norm (norm_unitary_le_one (conjTranspose_mem_unitaryGroup hU_unit))
      (norm_nonneg _) (by positivity)).trans (by linarith)
  have hterm6 : ((1 - (Complex.I * (dt : ℂ)) • ρ) * σ * Rᴴ).traceNorm ≤ dt ^ 2 := by
    refine (traceNorm_mul_density_mul_le hσ (1 - (Complex.I * (dt : ℂ)) • ρ) Rᴴ).trans ?_
    have hlin : ‖(1 : Matrix n n ℂ) - (Complex.I * (dt : ℂ)) • ρ‖ ≤ 2 := by
      calc
        ‖(1 : Matrix n n ℂ) - (Complex.I * (dt : ℂ)) • ρ‖
            ≤ ‖(1 : Matrix n n ℂ)‖ + ‖(Complex.I * (dt : ℂ)) • ρ‖ := norm_sub_le _ _
        _ = ‖(1 : Matrix n n ℂ)‖ + |dt| * ‖ρ‖ := by
          rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 1 + 1 * 1 := add_le_add hnorm1 (mul_le_mul hdt (isDensityMatrix_norm_le_one hρ)
          (norm_nonneg _) zero_le_one)
        _ = 2 := by norm_num
    have hRh : ‖Rᴴ‖ ≤ dt ^ 2 / 2 := by simpa only [← star_eq_conjTranspose, norm_star] using hR_norm
    exact (mul_le_mul hlin hRh (norm_nonneg _) zero_le_two).trans (by linarith)
  rw [Cslib.Quantum.traceDistance, hdiff]
  have htri : ∀ A B C D E F : Matrix n n ℂ,
      (A + B + C - D - E - F).traceNorm ≤
        A.traceNorm + B.traceNorm + C.traceNorm + D.traceNorm + E.traceNorm + F.traceNorm := by
    intro A B C D E F
    simp only [sub_eq_add_neg]
    have h1 := Matrix.traceNorm_add_le (A + B + C + -D + -E) (-F)
    have h2 := Matrix.traceNorm_add_le (A + B + C + -D) (-E)
    have h3 := Matrix.traceNorm_add_le (A + B + C) (-D)
    have h4 := Matrix.traceNorm_add_le (A + B) C
    have h5 := Matrix.traceNorm_add_le A B
    rw [Matrix.traceNorm_neg] at h1 h2 h3
    linarith
  have hsum := htri
    ((-((Real.sin dt ^ 2 : ℝ) : ℂ)) • σ)
    (((Real.sin dt ^ 2 : ℝ) : ℂ) • ρ)
    ((Complex.I * (((dt - Real.sin dt * Real.cos dt : ℝ) : ℂ))) • (ρ * σ - σ * ρ))
    ((((dt ^ 2 : ℝ) : ℂ)) • (ρ * σ * ρ))
    (R * σ * Uᴴ)
    ((1 - (Complex.I * (dt : ℂ)) • ρ) * σ * Rᴴ)
  linarith [sq_nonneg dt]

/-- **Iterated DME Simulation Bound (`O(t² / ε)` copies of `ρ`)**: applying `N` steps of
`dmeStep ρ (t / N)` to any density matrix `σ` approximates `e^{-i ρ t} σ e^{i ρ t}` to trace
distance at most `4 t² / N` whenever `|t| ≤ N` and `1 ≤ N`. -/
theorem dme_simulation {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    {t : ℝ} {N : ℕ} (hN : 1 ≤ N) (ht : |t| ≤ (N : ℝ)) :
    Cslib.Quantum.traceDistance (dmeIter ρ (t / (N : ℝ)) N σ)
      (NormedSpace.exp (((-Complex.I) * (t : ℂ)) • ρ) * σ *
        (NormedSpace.exp (((-Complex.I) * (t : ℂ)) • ρ))ᴴ) ≤
      4 * t ^ 2 / (N : ℝ) := by
  let dt : ℝ := t / (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hdt : |dt| ≤ 1 := by
    dsimp only [dt]; rw [abs_div, abs_of_pos hNpos, div_le_one hNpos]; exact ht
  have hstep_contract : ∀ σ₁ σ₂ : Matrix n n ℂ,
      Cslib.Quantum.traceDistance (dmeStep ρ dt σ₁) (dmeStep ρ dt σ₂) ≤
        Cslib.Quantum.traceDistance σ₁ σ₂ := by
    intro σ₁ σ₂
    have hU := (dmeSwapUnitary_eq_exp_and_unitary n dt).2
    calc
      Cslib.Quantum.traceDistance (dmeStep ρ dt σ₁) (dmeStep ρ dt σ₂)
          ≤ Cslib.Quantum.traceDistance
              (dmeSwapUnitary n dt * (ρ ⊗ₖ σ₁) * (dmeSwapUnitary n dt)ᴴ)
              (dmeSwapUnitary n dt * (ρ ⊗ₖ σ₂) * (dmeSwapUnitary n dt)ᴴ) :=
        Cslib.Quantum.traceDistance_partialTraceLeft_le _ _
      _ = Cslib.Quantum.traceDistance (ρ ⊗ₖ σ₁) (ρ ⊗ₖ σ₂) :=
        Cslib.Quantum.traceDistance_conj_unitary hU _ _
      _ ≤ Cslib.Quantum.traceDistance σ₁ σ₂ := by
        rw [Cslib.Quantum.traceDistance, Cslib.Quantum.traceDistance]
        have hsub : ρ ⊗ₖ σ₁ - ρ ⊗ₖ σ₂ = ρ ⊗ₖ (σ₁ - σ₂) := by
          ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [kroneckerMap_apply, mul_sub]
        rw [hsub]
        exact div_le_div_of_nonneg_right (traceNorm_kronecker_density_le hρ _) zero_le_two
  have hind : ∀ m : ℕ,
      IsDensityMatrix (dmeIter ρ dt m σ) ∧
      Cslib.Quantum.traceDistance (dmeIter ρ dt m σ)
        (NormedSpace.exp (((-Complex.I) * (((m : ℝ) * dt : ℝ) : ℂ)) • ρ) * σ *
          (NormedSpace.exp (((-Complex.I) * (((m : ℝ) * dt : ℝ) : ℂ)) • ρ))ᴴ) ≤
        4 * (m : ℝ) * dt ^ 2 := by
    intro m
    induction m with
    | zero =>
      refine ⟨by simpa [dmeIter] using hσ, ?_⟩
      simp [dmeIter, NormedSpace.exp_zero, Cslib.Quantum.traceDistance_self]
    | succ m ih =>
      have hiter : dmeIter ρ dt (m + 1) σ = dmeStep ρ dt (dmeIter ρ dt m σ) := by
        simp [dmeIter, Function.iterate_succ_apply']
      refine ⟨hiter ▸ dmeStep_isDensityMatrix hρ ih.1 dt, ?_⟩
      let Um := NormedSpace.exp (((-Complex.I) * (((m : ℝ) * dt : ℝ) : ℂ)) • ρ)
      let U1 := NormedSpace.exp (((-Complex.I) * (dt : ℂ)) • ρ)
      have hUm_u : Um ∈ Matrix.unitaryGroup n ℂ :=
        exp_neg_I_smul_mem_unitaryGroup hρ.posSemidef.isHermitian ((m : ℝ) * dt)
      have hUsucc : NormedSpace.exp (((-Complex.I) * ((((m + 1 : ℕ) : ℝ) * dt : ℝ) : ℂ)) • ρ) =
          U1 * Um := by
        have hcomm : Commute (((-Complex.I) * (dt : ℂ)) • ρ)
            (((-Complex.I) * (((m : ℝ) * dt : ℝ) : ℂ)) • ρ) := by
          rw [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_smul, smul_smul, smul_smul]
          congr 1; ring
        rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul]
        congr 2; push_cast; ring
      have hτ_dm : IsDensityMatrix (Um * σ * Umᴴ) := hσ.conj_unitary hUm_u
      have hconj_succ : U1 * Um * σ * (U1 * Um)ᴴ = U1 * (Um * σ * Umᴴ) * U1ᴴ := by
        rw [Matrix.conjTranspose_mul]; noncomm_ring
      rw [hiter, hUsucc, hconj_succ]
      have htri : Cslib.Quantum.traceDistance (dmeStep ρ dt (dmeIter ρ dt m σ))
          (U1 * (Um * σ * Umᴴ) * U1ᴴ) ≤
          Cslib.Quantum.traceDistance (dmeStep ρ dt (dmeIter ρ dt m σ))
            (dmeStep ρ dt (Um * σ * Umᴴ)) +
          Cslib.Quantum.traceDistance (dmeStep ρ dt (Um * σ * Umᴴ))
            (U1 * (Um * σ * Umᴴ) * U1ᴴ) := by
        simp only [Cslib.Quantum.traceDistance]
        have hrew : dmeStep ρ dt (dmeIter ρ dt m σ) - U1 * (Um * σ * Umᴴ) * U1ᴴ =
            (dmeStep ρ dt (dmeIter ρ dt m σ) - dmeStep ρ dt (Um * σ * Umᴴ)) +
            (dmeStep ρ dt (Um * σ * Umᴴ) - U1 * (Um * σ * Umᴴ) * U1ᴴ) := by abel
        rw [hrew, ← add_div]
        exact div_le_div_of_nonneg_right (Matrix.traceNorm_add_le _ _) zero_le_two
      calc
        Cslib.Quantum.traceDistance (dmeStep ρ dt (dmeIter ρ dt m σ))
            (U1 * (Um * σ * Umᴴ) * U1ᴴ)
            ≤ Cslib.Quantum.traceDistance (dmeStep ρ dt (dmeIter ρ dt m σ))
                (dmeStep ρ dt (Um * σ * Umᴴ)) +
              Cslib.Quantum.traceDistance (dmeStep ρ dt (Um * σ * Umᴴ))
                (U1 * (Um * σ * Umᴴ) * U1ᴴ) := htri
        _ ≤ Cslib.Quantum.traceDistance (dmeIter ρ dt m σ) (Um * σ * Umᴴ) + 4 * dt ^ 2 :=
          add_le_add (hstep_contract _ _) (dme_step_error hρ hτ_dm hdt)
        _ ≤ 4 * (m : ℝ) * dt ^ 2 + 4 * dt ^ 2 := add_le_add ih.2 le_rfl
        _ = 4 * ((m + 1 : ℕ) : ℝ) * dt ^ 2 := by push_cast; ring
  have hfinal := (hind N).2
  have hNt : (N : ℝ) * dt = t := mul_div_cancel₀ t hNpos.ne'
  rw [hNt] at hfinal
  refine hfinal.trans_eq ?_
  dsimp only [dt]; field_simp [hNpos.ne']

/-- **Block Encoding of `πρ/4` (`lemma: logU`, `main.tex:98-103`)**: given a density matrix `ρ`
and accuracy `Δ ∈ (0, 1 / 2]`, applying `lemma_logarithmicofunitary` to `H = (1 / 2) • ρ`
(`U = exp(-i ρ / 2)`, simulated via `dme_simulation`) produces an explicit `Δ`-approximated
unitary block encoding of `(π / 4) • ρ` using `K = ⌈1800 log(3240000 / Δ)⌉` (`O(log(1 / Δ))`)
QSVT steps. -/
theorem lemma_logU {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ)
    {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 2) :
    let U : Matrix n n ℂ := NormedSpace.exp (((-Complex.I) * ((1 / 2 : ℝ) : ℂ)) • ρ)
    let K : ℕ := Nat.ceil (1800 * Real.log (3240000 / Δ))
    ∃ φ : Fin (2 * K + 2) → ℝ,
      IsApproxBlockEncoding (false, (false, false)) Δ
        (qsvtRealUnitary false (sinBlockEncoding (U ^ 3)) φ)
        (((Real.pi / 4 : ℝ) : ℂ) • ρ) := by
  intro U K
  let H : Matrix n n ℂ := ((1 / 2 : ℝ) : ℂ) • ρ
  have hU_eq : U = NormedSpace.exp ((-Complex.I) • H) := by
    dsimp only [U, H]; congr 1; rw [smul_smul]
  have hH_herm : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hρ.posSemidef.isHermitian.eq]
    dsimp only [H]; simp
  have hH_norm : ‖H‖ ≤ 1 / 2 := by
    dsimp only [H]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc (1 / 2 : ℝ) * ‖ρ‖ ≤ (1 / 2 : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (isDensityMatrix_norm_le_one hρ) (by norm_num)
      _ = 1 / 2 := by ring
  have htarget : (((Real.pi / 2 : ℝ) : ℂ) • H) = (((Real.pi / 4 : ℝ) : ℂ) • ρ) := by
    dsimp only [H]; rw [smul_smul]; congr 1; push_cast; ring
  obtain ⟨φ, hbe⟩ := lemma_logarithmicofunitary hH_herm hH_norm hΔ0 hΔ1
  rw [← hU_eq, htarget] at hbe
  exact ⟨φ, hbe⟩

end Papers.arxiv_2502_07571
