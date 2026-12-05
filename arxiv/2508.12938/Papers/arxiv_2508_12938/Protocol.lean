module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sawan Bhattacharyya, Turbasu Chatterjee,
   Pankaj Agrawal, Prasenjit Deb, "Modified security analysis of device-independent quantum key
   distribution with random key basis", arXiv:2508.12938 (v1), https://arxiv.org/abs/2508.12938.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Analysis.Matrix.Kronecker
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.Polynomial

/-!
# DIQKD with Random Key Basis: Protocol Parameters, CHSH, and Entropy Reduction

This module formalizes Section 2 and Appendix Section 1 of Bhattacharyya–Chatterjee–Agrawal–Deb
(`arXiv:2508.12938v1`). It covers:

1. Sifting probability `p_s = p² + (1 - p)²`, basis weight `λ = p² / p_s`, protocol setting
   probabilities, bit-normalized entropies, the CHSH score, the secret fraction `r_∞`, and the
   asymptotic key rate `K_∞ = p_s r_∞`.
2. Dichotomic projective observables `P₀ - P₁` and the general bipartite CHSH correlation operator,
   including the projector product expansion and correlation identity.
3. Pure bipartite marginal entropy equality `S(Tr₂ |ψ⟩⟨ψ|) = S(Tr₁ |ψ⟩⟨ψ|)` proved from trace
   cyclicity of `C * Cᴴ` and `Cᴴ * C` via Lagrange polynomial interpolation, together with the
   Holevo–mutual-information identity and the Stinespring measurement purification proof of
   `H(A_X | E) = H(Λ[ρ_AB]) - H(ρ_AB)`.

## Main declarations

- `Papers.«arxiv-2508.12938».siftingMatchProb`, `Papers.«arxiv-2508.12938».basisWeight`,
  `Papers.«arxiv-2508.12938».binEntropyBits`, `Papers.«arxiv-2508.12938».vonNeumannEntropyBits`,
  `Papers.«arxiv-2508.12938».relativeEntropyBits`, `Papers.«arxiv-2508.12938».chshScore`,
  `Papers.«arxiv-2508.12938».secretFraction`, `Papers.«arxiv-2508.12938».asymptoticKeyRate`.
- `Papers.«arxiv-2508.12938».dichotomicObs`, `Papers.«arxiv-2508.12938».generalCHSH`,
  `Papers.«arxiv-2508.12938».kronecker_dichotomicObs`,
  `Papers.«arxiv-2508.12938».re_trace_mul_generalCHSH`.
- `Papers.«arxiv-2508.12938».pureBipartiteState`,
  `Papers.«arxiv-2508.12938».vonNeumannEntropy_partialTraceRight_eq_partialTraceLeft`,
  `Papers.«arxiv-2508.12938».coherentMeasMat`,
  `Papers.«arxiv-2508.12938».partialTraceRight_pureBipartiteState_coherentMeasMat`,
  `Papers.«arxiv-2508.12938».partialTraceLeft_pureBipartiteState_coherentMeasMat`,
  `Papers.«arxiv-2508.12938».condEntropyBits_coherentMeas_eq_delta`.

## Source correspondence

- `sec2` (Eqs. 1–3): `siftingMatchProb`, `basisWeight`, `chshScore`, `secretFraction`,
  `asymptoticKeyRate`, `alice_bob_match_prob`.
- Appendix Section 1 (`eqna.1`–`eqn17`): `dichotomicObs`, `generalCHSH`,
  `kronecker_dichotomicObs`, `re_trace_mul_generalCHSH`,
  `condEntropyBits_eq_mutualInfo_sub_holevo`,
  `partialTraceRight_pureBipartiteState_coherentMeasMat`,
  `partialTraceLeft_pureBipartiteState_coherentMeasMat`,
  `condEntropyBits_coherentMeas_eq_delta`.
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix

namespace Papers.arxiv_2508_12938

/-! ### 1. Protocol probabilities, bit-unit entropies, and asymptotic key rate -/

section ProtocolRates

/-- Alice's measurement setting distribution `P(X = 0) = p`, `P(X = 1) = 1 - p`. -/
def aliceSettingProb (p : ℝ) (x : Fin 2) : ℝ :=
  if x = 0 then p else 1 - p

/-- Bob's measurement setting distribution: `qp`, `q(1 - p)`, `(1 - q)/2`, `(1 - q)/2`. -/
def bobSettingProb (p q : ℝ) (y : Fin 4) : ℝ :=
  match y with
  | 0 => q * p
  | 1 => q * (1 - p)
  | 2 => (1 - q) / 2
  | 3 => (1 - q) / 2

/-- Probability of Alice and Bob choosing matching key bases in the `q → 1` limit:
`p_s = p² + (1 - p)²`. -/
def siftingMatchProb (p : ℝ) : ℝ :=
  p ^ 2 + (1 - p) ^ 2

theorem siftingMatchProb_def (p : ℝ) : siftingMatchProb p = p ^ 2 + (1 - p) ^ 2 := by rfl

/-- The sifting match probability is bounded below by `1 / 2` for every real `p`. -/
theorem one_half_le_siftingMatchProb (p : ℝ) : (1 : ℝ) / 2 ≤ siftingMatchProb p := by
  rw [siftingMatchProb_def]
  nlinarith [sq_nonneg (2 * p - 1)]

/-- Positivity of the sifting match probability `p_s = p² + (1 - p)²`. -/
theorem siftingMatchProb_pos (p : ℝ) : 0 < siftingMatchProb p :=
  lt_of_lt_of_le (by norm_num) (one_half_le_siftingMatchProb p)

/-- Matching key-generation round probability under independent setting choices equals
`q * (p² + (1 - p)²)`. -/
theorem alice_bob_match_prob (p q : ℝ) :
    aliceSettingProb p 0 * bobSettingProb p q 0 +
      aliceSettingProb p 1 * bobSettingProb p q 1 = q * siftingMatchProb p := by
  simp only [aliceSettingProb, bobSettingProb, siftingMatchProb]
  norm_num; ring

/-- Key-basis weight `λ = p² / p_s`. -/
def basisWeight (p : ℝ) : ℝ :=
  p ^ 2 / siftingMatchProb p

theorem basisWeight_def (p : ℝ) : basisWeight p = p ^ 2 / siftingMatchProb p := by rfl

/-- The key-basis weight `λ` is nonnegative for all `p : ℝ`. -/
theorem basisWeight_nonneg (p : ℝ) : 0 ≤ basisWeight p :=
  div_nonneg (sq_nonneg p) (siftingMatchProb_pos p).le

/-- The key-basis weight `λ` is at most `1` for all `p : ℝ`. -/
theorem basisWeight_le_one (p : ℝ) : basisWeight p ≤ 1 := by
  rw [basisWeight_def, div_le_one (siftingMatchProb_pos p), siftingMatchProb_def]
  linarith [sq_nonneg (1 - p)]

/-- The key-basis weight `λ` lies in `[0, 1]`. -/
theorem basisWeight_mem_Icc (p : ℝ) : basisWeight p ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨basisWeight_nonneg p, basisWeight_le_one p⟩

/-- Complement of the key-basis weight: `1 - λ = (1 - p)² / p_s`. -/
theorem one_sub_basisWeight (p : ℝ) :
    1 - basisWeight p = (1 - p) ^ 2 / siftingMatchProb p := by
  have hpos : siftingMatchProb p ≠ 0 := (siftingMatchProb_pos p).ne'
  rw [basisWeight_def]
  field_simp [hpos]
  rw [siftingMatchProb_def]
  ring

@[simp]
theorem basisWeight_two_inv : basisWeight (2⁻¹) = 2⁻¹ := by
  rw [basisWeight_def, siftingMatchProb_def]
  norm_num

/-- Binary Shannon entropy in bits: `h(x) = Real.binEntropy x / Real.log 2`. -/
def binEntropyBits (x : ℝ) : ℝ :=
  Real.binEntropy x / Real.log 2

theorem binEntropyBits_def (x : ℝ) : binEntropyBits x = Real.binEntropy x / Real.log 2 := by rfl

@[simp]
theorem binEntropyBits_zero : binEntropyBits 0 = 0 := by
  simp [binEntropyBits_def, Real.binEntropy_zero]

@[simp]
theorem binEntropyBits_one : binEntropyBits 1 = 0 := by
  simp [binEntropyBits_def, Real.binEntropy_one]

@[simp]
theorem binEntropyBits_two_inv : binEntropyBits (2⁻¹) = 1 := by
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [binEntropyBits_def, Real.binEntropy_two_inv, div_self hlog]

theorem binEntropyBits_one_sub (p : ℝ) : binEntropyBits (1 - p) = binEntropyBits p := by
  simp [binEntropyBits_def, Real.binEntropy_one_sub]

theorem binEntropyBits_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ binEntropyBits p :=
  div_nonneg (Real.binEntropy_nonneg hp0 hp1) (Real.log_pos (by norm_num)).le

theorem binEntropyBits_le_one (p : ℝ) : binEntropyBits p ≤ 1 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [binEntropyBits_def, div_le_one hlog]
  exact Real.binEntropy_le_log_two

/-- Von Neumann entropy in bits: `S(ρ) / log 2`. -/
def vonNeumannEntropyBits {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (ρ : Matrix n n 𝕜) : ℝ :=
  ρ.vonNeumannEntropy / Real.log 2

theorem vonNeumannEntropyBits_def {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (ρ : Matrix n n 𝕜) : vonNeumannEntropyBits ρ = ρ.vonNeumannEntropy / Real.log 2 := by rfl

/-- Quantum relative entropy in bits on the support-compatible domain (`ker σ ≤ ker ρ`). -/
def relativeEntropyBits {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n 𝕜) : ℝ :=
  RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace / Real.log 2

theorem relativeEntropyBits_def {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n 𝕜) :
    relativeEntropyBits ρ σ =
      RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace / Real.log 2 := by rfl

/-- Extended-real quantum relative entropy in bits. -/
def relativeEntropyBitsE {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n 𝕜) : EReal :=
  ρ.relativeEntropy σ / ((Real.log 2 : ℝ) : EReal)

theorem relativeEntropyBitsE_def {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n 𝕜) :
    relativeEntropyBitsE ρ σ = ρ.relativeEntropy σ / ((Real.log 2 : ℝ) : EReal) := by rfl

theorem relativeEntropyBitsE_eq_coe {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n 𝕜} (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    relativeEntropyBitsE ρ σ = (relativeEntropyBits ρ σ : EReal) := by
  rw [relativeEntropyBitsE_def, Matrix.relativeEntropy_of_ker_le hker, relativeEntropyBits_def]
  exact (EReal.coe_div _ _).symm

/-- Nonnegativity of bit-unit von Neumann entropy for density matrices. -/
theorem vonNeumannEntropyBits_nonneg {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {ρ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) : 0 ≤ vonNeumannEntropyBits ρ :=
  div_nonneg hρ.vonNeumannEntropy_nonneg (Real.log_pos (by norm_num)).le

/-- Upper bound `H(ρ) ≤ log₂ (card n)` for density matrices. -/
theorem vonNeumannEntropyBits_le_logb_card {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {ρ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) :
    vonNeumannEntropyBits ρ ≤ Real.logb 2 (Fintype.card n) := by
  rw [vonNeumannEntropyBits_def, Real.logb]
  exact div_le_div_of_nonneg_right hρ.vonNeumannEntropy_le_log_card
    (Real.log_pos (by norm_num)).le

/-- CHSH parameter from raw correlators `C₁₂, C₀₂, C₀₃, C₁₃`:
`S = max {0, C₁₂ - C₀₂ - C₀₃ - C₁₃}`. -/
def chshScoreFromCorrs (C12 C02 C03 C13 : ℝ) : ℝ :=
  max 0 (C12 - C02 - C03 - C13)

theorem chshScoreFromCorrs_def (C12 C02 C03 C13 : ℝ) :
    chshScoreFromCorrs C12 C02 C03 C13 = max 0 (C12 - C02 - C03 - C13) := by rfl

/-- CHSH score from a `2 × 2` correlation table `C x y` (with Bob's parameter-estimation
settings `2, 3` indexed by `0, 1`). -/
def chshScore (C : Fin 2 → Fin 2 → ℝ) : ℝ :=
  chshScoreFromCorrs (C 1 0) (C 0 0) (C 0 1) (C 1 1)

theorem chshScore_def (C : Fin 2 → Fin 2 → ℝ) :
    chshScore C = chshScoreFromCorrs (C 1 0) (C 0 0) (C 0 1) (C 1 1) := by rfl

theorem chshScore_nonneg (C : Fin 2 → Fin 2 → ℝ) : 0 ≤ chshScore C := by
  rw [chshScore_def, chshScoreFromCorrs_def]
  exact le_max_left 0 _

/-- Asymptotic secret fraction `r_∞ = λ H(A₀|E) + (1 - λ) H(A₁|E) - λ h(Q₀) - (1 - λ) h(Q₁)`. -/
def secretFraction (lam H0 H1 Q0 Q1 : ℝ) : ℝ :=
  lam * H0 + (1 - lam) * H1 - lam * binEntropyBits Q0 - (1 - lam) * binEntropyBits Q1

theorem secretFraction_def (lam H0 H1 Q0 Q1 : ℝ) :
    secretFraction lam H0 H1 Q0 Q1 =
      lam * H0 + (1 - lam) * H1 - lam * binEntropyBits Q0 - (1 - lam) * binEntropyBits Q1 := by
  rfl

/-- Asymptotic secret key rate `K_∞ = p_s r_∞`. -/
def asymptoticKeyRate (p lam H0 H1 Q0 Q1 : ℝ) : ℝ :=
  siftingMatchProb p * secretFraction lam H0 H1 Q0 Q1

theorem asymptoticKeyRate_def (p lam H0 H1 Q0 Q1 : ℝ) :
    asymptoticKeyRate p lam H0 H1 Q0 Q1 =
      siftingMatchProb p * secretFraction lam H0 H1 Q0 Q1 := by rfl

theorem asymptoticKeyRate_eq_match_mul_secretFraction (p H0 H1 Q0 Q1 : ℝ) :
    asymptoticKeyRate p (basisWeight p) H0 H1 Q0 Q1 =
      p ^ 2 * (H0 - binEntropyBits Q0) + (1 - p) ^ 2 * (H1 - binEntropyBits Q1) := by
  have hps := (siftingMatchProb_pos p).ne'
  rw [asymptoticKeyRate_def, secretFraction_def, one_sub_basisWeight, basisWeight_def]
  field_simp [hps]
  ring

end ProtocolRates

/-! ### 2. Dichotomic observables and general CHSH operators -/

section GeneralCHSH

variable {𝕜 dA dB : Type*} [RCLike 𝕜]

/-- Dichotomic correlation observable `C = P₀ - P₁` from two outcome operators. -/
def dichotomicObs {d : Type*} (P0 P1 : Matrix d d 𝕜) : Matrix d d 𝕜 :=
  P0 - P1

theorem dichotomicObs_def {d : Type*} (P0 P1 : Matrix d d 𝕜) :
    dichotomicObs P0 P1 = P0 - P1 := by rfl

/-- When `P₀ + P₁ = 1`, `P₀ - P₁ = 2 P₀ - 1`. -/
theorem dichotomicObs_eq_two_mul_sub_one {d : Type*} [DecidableEq d]
    {P0 P1 : Matrix d d 𝕜} (hsum : P0 + P1 = 1) :
    dichotomicObs P0 P1 = (2 : ℝ) • P0 - 1 := by
  have hP1 : P1 = 1 - P0 := eq_sub_of_add_eq' hsum
  rw [dichotomicObs_def, hP1, two_smul]
  abel

/-- A binary projective measurement observable squares to the identity. -/
theorem dichotomicObs_sq_eq_one {d : Type*} [Fintype d] [DecidableEq d]
    {P0 P1 : Matrix d d 𝕜} (hP0 : P0 * P0 = P0) (hsum : P0 + P1 = 1) :
    dichotomicObs P0 P1 * dichotomicObs P0 P1 = 1 := by
  rw [dichotomicObs_eq_two_mul_sub_one hsum, two_smul, sub_mul, mul_sub, add_mul, mul_add,
    one_mul, mul_one, hP0]
  abel

/-- If `P₀` and `P₁` are Hermitian, then `dichotomicObs P₀ P₁` is Hermitian. -/
theorem isHermitian_dichotomicObs {d : Type*} {P0 P1 : Matrix d d 𝕜}
    (h0 : P0.IsHermitian) (h1 : P1.IsHermitian) : (dichotomicObs P0 P1).IsHermitian := by
  rw [dichotomicObs_def]
  exact h0.sub h1

/-- General bipartite CHSH operator `A₁ ⊗ B₂ - A₀ ⊗ B₂ - A₀ ⊗ B₃ - A₁ ⊗ B₃`. -/
def generalCHSH (A0 A1 : Matrix dA dA 𝕜) (B2 B3 : Matrix dB dB 𝕜) :
    Matrix (dA × dB) (dA × dB) 𝕜 :=
  A1 ⊗ₖ B2 - A0 ⊗ₖ B2 - A0 ⊗ₖ B3 - A1 ⊗ₖ B3

theorem generalCHSH_def (A0 A1 : Matrix dA dA 𝕜) (B2 B3 : Matrix dB dB 𝕜) :
    generalCHSH A0 A1 B2 B3 = A1 ⊗ₖ B2 - A0 ⊗ₖ B2 - A0 ⊗ₖ B3 - A1 ⊗ₖ B3 := by rfl

/-- Kronecker expansion of the tensor product of two dichotomic observables in terms of outcome
projectors (Eq. 11 of Appendix Section 1). -/
theorem kronecker_dichotomicObs (PA0 PA1 : Matrix dA dA 𝕜) (PB0 PB1 : Matrix dB dB 𝕜) :
    dichotomicObs PA0 PA1 ⊗ₖ dichotomicObs PB0 PB1 =
      (PA0 ⊗ₖ PB0 + PA1 ⊗ₖ PB1) - (PA0 ⊗ₖ PB1 + PA1 ⊗ₖ PB0) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [dichotomicObs_def, Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.add_apply]
  ring

/-- The general CHSH operator is Hermitian when its constituent observables are Hermitian. -/
theorem isHermitian_generalCHSH {A0 A1 : Matrix dA dA 𝕜} {B2 B3 : Matrix dB dB 𝕜}
    (hA0 : A0.IsHermitian) (hA1 : A1.IsHermitian)
    (hB2 : B2.IsHermitian) (hB3 : B3.IsHermitian) :
    (generalCHSH A0 A1 B2 B3).IsHermitian := by
  rw [generalCHSH_def]
  exact (((Matrix.IsHermitian.kronecker hA1 hB2).sub
    (Matrix.IsHermitian.kronecker hA0 hB2)).sub
    (Matrix.IsHermitian.kronecker hA0 hB3)).sub
    (Matrix.IsHermitian.kronecker hA1 hB3)

/-- Relation between `Re Tr(ρ * CHSH)` and the four Bell correlators. -/
theorem re_trace_mul_generalCHSH [Fintype dA] [Fintype dB]
    (ρ : Matrix (dA × dB) (dA × dB) 𝕜)
    (A0 A1 : Matrix dA dA 𝕜) (B2 B3 : Matrix dB dB 𝕜) :
    RCLike.re (ρ * generalCHSH A0 A1 B2 B3).trace =
      RCLike.re (ρ * (A1 ⊗ₖ B2)).trace - RCLike.re (ρ * (A0 ⊗ₖ B2)).trace -
        RCLike.re (ρ * (A0 ⊗ₖ B3)).trace - RCLike.re (ρ * (A1 ⊗ₖ B3)).trace := by
  simp only [generalCHSH_def, mul_sub, Matrix.trace_sub, map_sub]

end GeneralCHSH

/-! ### 3. Pure bipartite marginal entropy equality and Araki–Lieb measurement identity -/

open Polynomial in
private lemma trace_aeval_map_sum_range {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    (M : Matrix d d 𝕜) (q : ℝ[X]) (hq0 : q.coeff 0 = 0) :
    (Polynomial.aeval M (q.map (algebraMap ℝ 𝕜))).trace =
      ∑ k ∈ Finset.range q.natDegree, q.coeff (k + 1) • (M ^ (k + 1)).trace := by
  have hq_decomp : q = ∑ k ∈ Finset.range q.natDegree,
      Polynomial.C (q.coeff (k + 1)) * Polynomial.X ^ (k + 1) := by
    conv_lhs => rw [q.as_sum_range_C_mul_X_pow, Finset.sum_range_succ', hq0]
    simp
  conv_lhs => rw [hq_decomp]
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
    Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_sum, Matrix.trace_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Algebra.smul_def]

section PureStateEntropy

variable {𝕜 m n : Type*} [RCLike 𝕜]

private lemma trace_pow_mul_conjTranspose_eq_conjTranspose_mul
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (C : Matrix m n 𝕜) :
    ∀ k : ℕ, 1 ≤ k → ((C * Cᴴ) ^ k).trace = ((Cᴴ * C) ^ k).trace
  | 0, hk => absurd hk (by decide)
  | 1, _ => by simpa only [pow_one] using Matrix.trace_mul_comm C Cᴴ
  | k + 2, _ => by
    calc
      ((C * Cᴴ) ^ (k + 2)).trace
          = ((C * Cᴴ) ^ (k + 1) * (C * Cᴴ)).trace := by rw [pow_succ]
      _ = (Cᴴ * ((C * Cᴴ) ^ (k + 1) * C)).trace := by
          rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = (Cᴴ * (C * (Cᴴ * C) ^ (k + 1))).trace := by
          have hshift (j : ℕ) : (C * Cᴴ) ^ j * C = C * (Cᴴ * C) ^ j := by
            induction j with
            | zero => simp
            | succ j ihj =>
              calc
                (C * Cᴴ) ^ (j + 1) * C = ((C * Cᴴ) ^ j * (C * Cᴴ)) * C := by rw [pow_succ]
                _ = ((C * Cᴴ) ^ j * C) * (Cᴴ * C) := by simp only [Matrix.mul_assoc]
                _ = C * (Cᴴ * C) ^ j * (Cᴴ * C) := by rw [ihj]
                _ = C * (Cᴴ * C) ^ (j + 1) := by rw [pow_succ, Matrix.mul_assoc]
          rw [hshift]
      _ = ((Cᴴ * C) * (Cᴴ * C) ^ (k + 1)).trace := by simp only [Matrix.mul_assoc]
      _ = ((Cᴴ * C) ^ (k + 2)).trace := by rw [← pow_succ']

private lemma trace_pow_transpose_eq {d : Type*} [Fintype d] [DecidableEq d]
    (A : Matrix d d 𝕜) (k : ℕ) : ((Aᵀ) ^ k).trace = (A ^ k).trace := by
  rw [← Matrix.transpose_pow, Matrix.trace_transpose]

open Polynomial in
private lemma re_trace_cfc_eq_of_trace_pow_eq
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m m 𝕜} {B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hpow : ∀ k : ℕ, 1 ≤ k → (A ^ k).trace = (B ^ k).trace) :
    RCLike.re (cfc f A).trace = RCLike.re (cfc f B).trace := by
  classical
  set s : Finset ℝ :=
    insert 0 (A.finite_real_spectrum.toFinset ∪ B.finite_real_spectrum.toFinset)
  set q : ℝ[X] := Lagrange.interpolate s id f
  have hq : ∀ t ∈ s, q.eval t = f t := fun t ht ↦
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) ht
  have hq0 : q.coeff 0 = 0 := by
    have h0 := hq 0 (Finset.mem_insert_self 0 _)
    rw [← Polynomial.coeff_zero_eq_eval_zero] at h0
    rw [h0, hf0]
  have hA' : cfc f A = Polynomial.aeval A (q.map (algebraMap ℝ 𝕜)) := by
    rw [Polynomial.aeval_map_algebraMap, ← cfc_polynomial q A hA.isSelfAdjoint]
    exact cfc_congr fun t ht ↦ (hq t (by simp [s, ht])).symm
  have hB' : cfc f B = Polynomial.aeval B (q.map (algebraMap ℝ 𝕜)) := by
    rw [Polynomial.aeval_map_algebraMap, ← cfc_polynomial q B hB.isSelfAdjoint]
    exact cfc_congr fun t ht ↦ (hq t (by simp [s, ht])).symm
  rw [hA', hB', trace_aeval_map_sum_range A q hq0, trace_aeval_map_sum_range B q hq0]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hpow (k + 1) (Nat.succ_pos k)]

/-- Pure bipartite density matrix `|ψ⟩⟨ψ|` associated with an amplitude matrix `C : Matrix m n 𝕜`,
where `|ψ⟩ = ∑ i j, C i j |i⟩ ⊗ |j⟩`. -/
def pureBipartiteState (C : Matrix m n 𝕜) : Matrix (m × n) (m × n) 𝕜 :=
  Matrix.vecMulVec (fun p ↦ C p.1 p.2) (star fun p ↦ C p.1 p.2)

theorem pureBipartiteState_apply (C : Matrix m n 𝕜) (p q : m × n) :
    pureBipartiteState C p q = C p.1 p.2 * star (C q.1 q.2) := by
  simp [pureBipartiteState, Matrix.vecMulVec_apply]

/-- Every `pureBipartiteState C` is positive semidefinite. -/
theorem posSemidef_pureBipartiteState (C : Matrix m n 𝕜) :
    (pureBipartiteState C).PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · ext p q
    simp [Matrix.conjTranspose_apply, pureBipartiteState_apply, star_mul]
  · set s : 𝕜 := ∑ q ∈ x.support, star (C q.1 q.2) * x q
    have hs : star s * s =
        x.sum fun p xp ↦ x.sum fun q xq ↦ star xp * pureBipartiteState C p q * xq := by
      simp only [s, Finsupp.sum, star_sum, star_mul, star_star]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [pureBipartiteState_apply]
      ring
    rw [← hs]
    exact star_mul_self_nonneg s

/-- Trace of `pureBipartiteState C` equals `Tr(C * Cᴴ)`. -/
@[simp]
theorem trace_pureBipartiteState [Fintype m] [Fintype n] (C : Matrix m n 𝕜) :
    (pureBipartiteState C).trace = (C * Cᴴ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, pureBipartiteState_apply, Fintype.sum_prod_type,
    Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- A pure bipartite state with unit norm (`Tr(C * Cᴴ) = 1`) is a density matrix. -/
theorem isDensityMatrix_pureBipartiteState [Fintype m] [Fintype n]
    {C : Matrix m n 𝕜} (hC : (C * Cᴴ).trace = 1) :
    (pureBipartiteState C).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr
    ⟨posSemidef_pureBipartiteState C, by rw [trace_pureBipartiteState, hC]⟩

/-- The reduced state on the first subsystem of `pureBipartiteState C` is `C * Cᴴ`. -/
@[simp]
theorem partialTraceRight_pureBipartiteState [Fintype n] (C : Matrix m n 𝕜) :
    (pureBipartiteState C).partialTraceRight = C * Cᴴ := by
  ext i j
  simp [Matrix.partialTraceRight_apply, pureBipartiteState_apply, Matrix.mul_apply]

/-- The reduced state on the second subsystem of `pureBipartiteState C` is `(Cᴴ * C)ᵀ`. -/
@[simp]
theorem partialTraceLeft_pureBipartiteState [Fintype m] (C : Matrix m n 𝕜) :
    (pureBipartiteState C).partialTraceLeft = (Cᴴ * C)ᵀ := by
  ext j₁ j₂
  simp [Matrix.partialTraceLeft_apply, pureBipartiteState_apply, Matrix.mul_apply, mul_comm]

/-- Transpose preserves the von Neumann entropy of a Hermitian matrix. -/
theorem vonNeumannEntropy_transpose {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d 𝕜} (hA : A.IsHermitian) :
    Aᵀ.vonNeumannEntropy = A.vonNeumannEntropy := by
  rw [Matrix.vonNeumannEntropy_def, Matrix.vonNeumannEntropy_def]
  exact re_trace_cfc_eq_of_trace_pow_eq hA.transpose hA Real.negMulLog_zero
    fun k _ ↦ trace_pow_transpose_eq A k

/-- `C * Cᴴ` and `Cᴴ * C` have equal von Neumann entropy. -/
theorem vonNeumannEntropy_mul_conjTranspose_eq [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (C : Matrix m n 𝕜) :
    (C * Cᴴ).vonNeumannEntropy = (Cᴴ * C).vonNeumannEntropy := by
  rw [Matrix.vonNeumannEntropy_def, Matrix.vonNeumannEntropy_def]
  exact re_trace_cfc_eq_of_trace_pow_eq
    (Matrix.isHermitian_mul_conjTranspose_self C)
    (Matrix.isHermitian_conjTranspose_mul_self C)
    Real.negMulLog_zero
    (trace_pow_mul_conjTranspose_eq_conjTranspose_mul C)

/-- **Pure-state bipartite marginal entropy equality (Araki–Lieb special case)**: the two reduced
density matrices of a pure bipartite state have equal von Neumann entropy. -/
theorem vonNeumannEntropy_partialTraceRight_eq_partialTraceLeft
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (C : Matrix m n 𝕜) :
    (pureBipartiteState C).partialTraceRight.vonNeumannEntropy =
      (pureBipartiteState C).partialTraceLeft.vonNeumannEntropy := by
  rw [partialTraceRight_pureBipartiteState, partialTraceLeft_pureBipartiteState,
    vonNeumannEntropy_transpose (Matrix.isHermitian_conjTranspose_mul_self C),
    vonNeumannEntropy_mul_conjTranspose_eq]

/-- Bit-unit equality of pure-state bipartite marginal entropies. -/
theorem vonNeumannEntropyBits_partialTraceRight_eq_partialTraceLeft
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (C : Matrix m n 𝕜) :
    vonNeumannEntropyBits (pureBipartiteState C).partialTraceRight =
      vonNeumannEntropyBits (pureBipartiteState C).partialTraceLeft := by
  simp only [vonNeumannEntropyBits_def, vonNeumannEntropy_partialTraceRight_eq_partialTraceLeft]

end PureStateEntropy

/-! ### 4. Conditional entropy, Holevo information, and Stinespring measurement purification -/

section MeasurementPurification

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Conditional von Neumann entropy `H(A | B) = H(AB) - H(B)` in bits for a bipartite state
indexed by `m × n` when conditioning on the left factor. -/
def condEntropyRightGivenLeftBits {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ρ : Matrix (m × n) (m × n) 𝕜) : ℝ :=
  vonNeumannEntropyBits ρ - vonNeumannEntropyBits ρ.partialTraceRight

theorem condEntropyRightGivenLeftBits_def {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ρ : Matrix (m × n) (m × n) 𝕜) :
    condEntropyRightGivenLeftBits ρ =
      vonNeumannEntropyBits ρ - vonNeumannEntropyBits ρ.partialTraceRight := by rfl

/-- Conditional von Neumann entropy `H(A | B) = H(AB) - H(B)` when conditioning on the right
factor (`m` conditioned on `n`). -/
def condEntropyLeftGivenRightBits {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ρ : Matrix (m × n) (m × n) 𝕜) : ℝ :=
  vonNeumannEntropyBits ρ - vonNeumannEntropyBits ρ.partialTraceLeft

theorem condEntropyLeftGivenRightBits_def {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ρ : Matrix (m × n) (m × n) 𝕜) :
    condEntropyLeftGivenRightBits ρ =
      vonNeumannEntropyBits ρ - vonNeumannEntropyBits ρ.partialTraceLeft := by rfl

/-- Quantum mutual information `I(A ; B) = H(A) + H(B) - H(AB)` in bits. -/
def mutualInfoBits {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ρ : Matrix (m × n) (m × n) 𝕜) : ℝ :=
  vonNeumannEntropyBits ρ.partialTraceRight +
    vonNeumannEntropyBits ρ.partialTraceLeft - vonNeumannEntropyBits ρ

theorem mutualInfoBits_def {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ρ : Matrix (m × n) (m × n) 𝕜) :
    mutualInfoBits ρ = vonNeumannEntropyBits ρ.partialTraceRight +
      vonNeumannEntropyBits ρ.partialTraceLeft - vonNeumannEntropyBits ρ := by rfl

/-- Conditional entropy identity `H(A | E) = I(A ; B) + H(A | B) - χ(A ; E)` relating Eve's
uncertainty, Alice–Bob correlations, and Holevo information (Appendix Eqs. 13–14). -/
theorem condEntropyBits_eq_mutualInfo_sub_holevo
    {dX dB dE : Type*} [Fintype dX] [DecidableEq dX]
    [Fintype dB] [DecidableEq dB] [Fintype dE] [DecidableEq dE]
    (ρAB : Matrix (dX × dB) (dX × dB) 𝕜) (ρAE : Matrix (dX × dE) (dX × dE) 𝕜)
    (hA : ρAB.partialTraceRight = ρAE.partialTraceRight) :
    condEntropyLeftGivenRightBits ρAE =
      mutualInfoBits ρAB + condEntropyLeftGivenRightBits ρAB - mutualInfoBits ρAE := by
  simp only [condEntropyLeftGivenRightBits_def, mutualInfoBits_def, hA]
  ring

/-- Coherent post-measurement bipartite amplitude matrix mapping an `ABE` pure state `ψ`
via Alice's projective measurement `{P 0, P 1}` into `(A' × B) × (E × A_X)`. -/
def coherentMeasMat {dA dB dE : Type*} [Fintype dA]
    (P : Fin 2 → Matrix dA dA 𝕜) (ψ : Matrix (dA × dB) dE 𝕜) :
    Matrix (dA × dB) (dE × Fin 2) 𝕜 :=
  fun (a', b) (e, x) ↦ ∑ a : dA, P x a' a * ψ (a, b) e

theorem coherentMeasMat_apply {dA dB dE : Type*} [Fintype dA]
    (P : Fin 2 → Matrix dA dA 𝕜) (ψ : Matrix (dA × dB) dE 𝕜)
    (a' : dA) (b : dB) (e : dE) (x : Fin 2) :
    coherentMeasMat P ψ (a', b) (e, x) = ∑ a : dA, P x a' a * ψ (a, b) e := by rfl

/-- Tracing out `E × A_X` from the coherent post-measurement state yields the pinching of `ρ_AB`
by Alice's projectors `{P x ⊗ I_B}` (Appendix Eqs. 16–20). -/
theorem partialTraceRight_pureBipartiteState_coherentMeasMat
    {dA dB dE : Type*} [Fintype dA] [Fintype dB] [DecidableEq dB] [Fintype dE]
    {P : Fin 2 → Matrix dA dA 𝕜} (hHerm : ∀ x, (P x).IsHermitian)
    (ψ : Matrix (dA × dB) dE 𝕜) :
    (pureBipartiteState (coherentMeasMat P ψ)).partialTraceRight =
      ∑ x : Fin 2, (P x ⊗ₖ (1 : Matrix dB dB 𝕜)) * (ψ * ψᴴ) *
        (P x ⊗ₖ (1 : Matrix dB dB 𝕜)) := by
  rw [partialTraceRight_pureBipartiteState]
  ext ⟨a', b⟩ ⟨a'', b'⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, coherentMeasMat_apply,
    Matrix.sum_apply, Fintype.sum_prod_type]
  have hterm (x : Fin 2) :
      (∑ e : dE, (∑ a : dA, P x a' a * ψ (a, b) e) *
          star (∑ a₁ : dA, P x a'' a₁ * ψ (a₁, b') e)) =
        ∑ a₁ : dA, ∑ b₁ : dB,
          (∑ a : dA, ∑ b₀ : dB,
            (P x ⊗ₖ (1 : Matrix dB dB 𝕜)) (a', b) (a, b₀) * (ψ * ψᴴ) (a, b₀) (a₁, b₁)) *
            (P x ⊗ₖ (1 : Matrix dB dB 𝕜)) (a₁, b₁) (a'', b') := by
    have hPconj (a₁ : dA) : star (P x a'' a₁) = P x a₁ a'' := by
      simpa using congr_fun₂ (hHerm x).eq a₁ a''
    have hlhs :
        (∑ e : dE, (∑ a : dA, P x a' a * ψ (a, b) e) *
            star (∑ a₁ : dA, P x a'' a₁ * ψ (a₁, b') e)) =
          ∑ a₁ : dA, ∑ a : dA, ∑ e : dE,
            P x a' a * ψ (a, b) e * star (ψ (a₁, b') e) * P x a₁ a'' := by
      calc
        ∑ e : dE, (∑ a : dA, P x a' a * ψ (a, b) e) *
            star (∑ a₁ : dA, P x a'' a₁ * ψ (a₁, b') e)
            = ∑ e : dE, ∑ a : dA, ∑ a₁ : dA,
                P x a' a * ψ (a, b) e * star (ψ (a₁, b') e) * P x a₁ a'' := by
              refine Finset.sum_congr rfl fun e _ ↦ ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [star_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
              rw [star_mul, hPconj]
              ring
        _ = ∑ a : dA, ∑ e : dE, ∑ a₁ : dA,
              P x a' a * ψ (a, b) e * star (ψ (a₁, b') e) * P x a₁ a'' := Finset.sum_comm
        _ = ∑ a : dA, ∑ a₁ : dA, ∑ e : dE,
              P x a' a * ψ (a, b) e * star (ψ (a₁, b') e) * P x a₁ a'' :=
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
        _ = ∑ a₁ : dA, ∑ a : dA, ∑ e : dE,
              P x a' a * ψ (a, b) e * star (ψ (a₁, b') e) * P x a₁ a'' := Finset.sum_comm
    have hrhs :
        (∑ a₁ : dA, ∑ b₁ : dB,
            (∑ a : dA, ∑ b₀ : dB,
              (P x ⊗ₖ (1 : Matrix dB dB 𝕜)) (a', b) (a, b₀) * (ψ * ψᴴ) (a, b₀) (a₁, b₁)) *
              (P x ⊗ₖ (1 : Matrix dB dB 𝕜)) (a₁, b₁) (a'', b')) =
          ∑ a₁ : dA, ∑ a : dA, ∑ e : dE,
            P x a' a * ψ (a, b) e * star (ψ (a₁, b') e) * P x a₁ a'' := by
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
      rw [Finset.sum_eq_single b' (fun b₁ _ hb₁ ↦ by simp [hb₁]) (by simp)]
      simp only [↓reduceIte, mul_one]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single b (fun b₀ _ hb₀ ↦ by simp [hb₀.symm]) (by simp)]
      simp only [↓reduceIte, mul_one, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ ↦ by ring
    exact hlhs.trans hrhs.symm
  calc
    ∑ e : dE, ∑ x : Fin 2,
        (∑ a : dA, P x a' a * ψ (a, b) e) *
          star (∑ a₁ : dA, P x a'' a₁ * ψ (a₁, b') e)
        = ∑ x : Fin 2, ∑ e : dE,
            (∑ a : dA, P x a' a * ψ (a, b) e) *
              star (∑ a₁ : dA, P x a'' a₁ * ψ (a₁, b') e) := Finset.sum_comm
    _ = ∑ x : Fin 2, ∑ a₁ : dA, ∑ b₁ : dB,
          (∑ a : dA, ∑ b₀ : dB,
            (P x ⊗ₖ (1 : Matrix dB dB 𝕜)) (a', b) (a, b₀) * (ψ * ψᴴ) (a, b₀) (a₁, b₁)) *
            (P x ⊗ₖ (1 : Matrix dB dB 𝕜)) (a₁, b₁) (a'', b') :=
        Finset.sum_congr rfl fun x _ ↦ hterm x

/-- Tracing out `A' × B` from the coherent post-measurement state produces the classical–quantum
state on `E × A_X` (Appendix Eq. 16). -/
theorem partialTraceLeft_pureBipartiteState_coherentMeasMat
    {dA dB dE : Type*} [Fintype dA] [Fintype dB]
    {P : Fin 2 → Matrix dA dA 𝕜}
    (hHerm : ∀ x, (P x).IsHermitian)
    (hOrth : ∀ x y, P x * P y = if x = y then P x else 0)
    (ψ : Matrix (dA × dB) dE 𝕜) :
    (pureBipartiteState (coherentMeasMat P ψ)).partialTraceLeft =
      Matrix.of fun p q : dE × Fin 2 ↦
        if p.2 = q.2 then
          ∑ a : dA, ∑ a₁ : dA, ∑ b : dB,
            P p.2 a₁ a * ψ (a, b) p.1 * star (ψ (a₁, b) q.1)
        else 0 := by
  rw [partialTraceLeft_pureBipartiteState]
  ext ⟨e, x⟩ ⟨e', x'⟩
  simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    coherentMeasMat_apply, Fintype.sum_prod_type, Matrix.of_apply]
  have hPconj (y : Fin 2) (a' a : dA) : star (P y a' a) = P y a a' := by
    simpa using congr_fun₂ (hHerm y).eq a a'
  have hinner (a a₁ : dA) :
      (∑ a' : dA, P x' a₁ a' * P x a' a) = if x' = x then P x' a₁ a else 0 := by
    have hmul : (P x' * P x) a₁ a = (if x' = x then P x' else 0) a₁ a :=
      congr_fun₂ (hOrth x' x) a₁ a
    rw [Matrix.mul_apply] at hmul
    rcases eq_or_ne x' x with rfl | hne
    · simpa using hmul
    · simpa [hne] using hmul
  calc
    ∑ a' : dA, ∑ b : dB,
        star (∑ a₁ : dA, P x' a' a₁ * ψ (a₁, b) e') * (∑ a : dA, P x a' a * ψ (a, b) e)
        = ∑ a' : dA, ∑ b : dB, ∑ a : dA, ∑ a₁ : dA,
            P x' a₁ a' * P x a' a * ψ (a, b) e * star (ψ (a₁, b) e') := by
          refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [star_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
          rw [star_mul, hPconj]
          ring
    _ = ∑ a' : dA, ∑ a : dA, ∑ b : dB, ∑ a₁ : dA,
          P x' a₁ a' * P x a' a * ψ (a, b) e * star (ψ (a₁, b) e') :=
        Finset.sum_congr rfl fun a' _ ↦ Finset.sum_comm
    _ = ∑ a : dA, ∑ a' : dA, ∑ b : dB, ∑ a₁ : dA,
          P x' a₁ a' * P x a' a * ψ (a, b) e * star (ψ (a₁, b) e') := Finset.sum_comm
    _ = ∑ a : dA, ∑ a' : dA, ∑ a₁ : dA, ∑ b : dB,
          P x' a₁ a' * P x a' a * ψ (a, b) e * star (ψ (a₁, b) e') :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun a' _ ↦ Finset.sum_comm
    _ = ∑ a : dA, ∑ a₁ : dA, ∑ a' : dA, ∑ b : dB,
          P x' a₁ a' * P x a' a * ψ (a, b) e * star (ψ (a₁, b) e') :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ = ∑ a : dA, ∑ a₁ : dA, ∑ b : dB,
          (∑ a' : dA, P x' a₁ a' * P x a' a) * ψ (a, b) e * star (ψ (a₁, b) e') := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun a₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_mul]
    _ = if x = x' then
          ∑ a : dA, ∑ a₁ : dA, ∑ b : dB,
            P x a₁ a * ψ (a, b) e * star (ψ (a₁, b) e')
        else 0 := by
          simp_rw [hinner]
          by_cases hxx' : x = x'
          · subst hxx'; simp
          · simp [hxx', Ne.symm hxx']

/-- Tracing out Alice's classical outcome register `A_X` from the `E × A_X` post-measurement
state recovers Eve's reduced state `ρ_E = Tr_{AB}(|Ψ⟩⟨Ψ|)`. -/
theorem partialTraceRight_partialTraceLeft_coherentMeasMat
    {dA dB dE : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB]
    {P : Fin 2 → Matrix dA dA 𝕜}
    (hHerm : ∀ x, (P x).IsHermitian)
    (hOrth : ∀ x y, P x * P y = if x = y then P x else 0)
    (hSum : ∑ x : Fin 2, P x = 1)
    (ψ : Matrix (dA × dB) dE 𝕜) :
    (pureBipartiteState (coherentMeasMat P ψ)).partialTraceLeft.partialTraceRight =
      (pureBipartiteState ψ).partialTraceLeft := by
  rw [partialTraceLeft_pureBipartiteState_coherentMeasMat hHerm hOrth,
    partialTraceLeft_pureBipartiteState]
  ext e e'
  simp only [Matrix.partialTraceRight_apply, Matrix.of_apply, ↓reduceIte,
    Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  have hPsum (a₁ a : dA) : (∑ x : Fin 2, P x a₁ a) = if a₁ = a then 1 else 0 := by
    have h := congr_fun₂ hSum a₁ a
    simpa [Matrix.sum_apply, Matrix.one_apply] using h
  calc
    ∑ x : Fin 2, ∑ a : dA, ∑ a₁ : dA, ∑ b : dB, P x a₁ a * ψ (a, b) e * star (ψ (a₁, b) e')
        = ∑ a : dA, ∑ x : Fin 2, ∑ a₁ : dA, ∑ b : dB,
            P x a₁ a * ψ (a, b) e * star (ψ (a₁, b) e') := Finset.sum_comm
    _ = ∑ a : dA, ∑ a₁ : dA, ∑ x : Fin 2, ∑ b : dB,
          P x a₁ a * ψ (a, b) e * star (ψ (a₁, b) e') :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ = ∑ a : dA, ∑ a₁ : dA, ∑ b : dB, ∑ x : Fin 2,
          P x a₁ a * ψ (a, b) e * star (ψ (a₁, b) e') :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_comm
    _ = ∑ a : dA, ∑ a₁ : dA, ∑ b : dB,
          (∑ x : Fin 2, P x a₁ a) * ψ (a, b) e * star (ψ (a₁, b) e') := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun a₁ _ ↦
          Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_mul]
    _ = ∑ a : dA, ∑ b : dB, star (ψ (a, b) e') * ψ (a, b) e := by
        simp_rw [hPsum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_eq_single a (fun a₁ _ ha₁ ↦ by simp [ha₁]) (by simp)]
        simp [mul_comm]

/-- **Stinespring entropy-production identity (Appendix Eq. 17)**: for any projective
measurement `{P 0, P 1}` on Alice's subsystem of a pure tripartite state `|Ψ⟩_{ABE}`,
`H(A_X | E) = H(Λ[ρ_AB]) - H(ρ_AB)`. -/
theorem condEntropyBits_coherentMeas_eq_delta
    {dA dB dE : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    [Fintype dE] [DecidableEq dE]
    {P : Fin 2 → Matrix dA dA 𝕜}
    (hHerm : ∀ x, (P x).IsHermitian)
    (hOrth : ∀ x y, P x * P y = if x = y then P x else 0)
    (hSum : ∑ x : Fin 2, P x = 1)
    (ψ : Matrix (dA × dB) dE 𝕜) :
    condEntropyRightGivenLeftBits
        (pureBipartiteState (coherentMeasMat P ψ)).partialTraceLeft =
      vonNeumannEntropyBits
          (∑ x : Fin 2, (P x ⊗ₖ (1 : Matrix dB dB 𝕜)) * (ψ * ψᴴ) *
            (P x ⊗ₖ (1 : Matrix dB dB 𝕜))) -
        vonNeumannEntropyBits (ψ * ψᴴ) := by
  rw [condEntropyRightGivenLeftBits_def,
    partialTraceRight_partialTraceLeft_coherentMeasMat hHerm hOrth hSum ψ,
    ← vonNeumannEntropyBits_partialTraceRight_eq_partialTraceLeft (coherentMeasMat P ψ),
    partialTraceRight_pureBipartiteState_coherentMeasMat hHerm ψ,
    ← vonNeumannEntropyBits_partialTraceRight_eq_partialTraceLeft ψ,
    partialTraceRight_pureBipartiteState]

end MeasurementPurification

end Papers.arxiv_2508_12938

end
