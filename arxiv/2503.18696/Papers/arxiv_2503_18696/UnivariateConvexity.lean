module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, "Quantum Advantage in
   Testing (Local) Convexity and Monotonicity of Function", arXiv:2503.18696,
   https://arxiv.org/abs/2503.18696. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2503_18696.BlockEncoding
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_18696.Amplification
import Papers.arxiv_2503_18696.QSVT

/-!
# Univariate Convexity and Monotonicity Testing (`arXiv:2503.18696`)

Complete formalization under standard Lean axioms of Sections 2, 4, and Appendices B–C of
Nghiem (`arXiv:2503.18696`), including:

* **Section 2 setup (`main.tex:140, 155-158`)**: sample-grid diagonal block encodings
  `sampleDiagMatrix`, `polyDiagMatrix`, `matrixM1`, `matrixM2`, QSVT polynomial evaluation via
  Lemma 1, and the exact `‖x‖₂ = √n / 2` norm scaling showing why removing `‖x‖₂` via Lemma 12
  costs `Ω(√n)` rather than `O(1)`.
* **Section 2.1 (`sec: secondderivativetest`, `main.tex:161-171`)**: block encoding of
  `(1/2)(I - ℳ₂)`, positive-semidefiniteness, spectral-shift threshold equivalence
  `λ_max < 1/2 ↔ ∀ i, 0 < f''(x_i)`, and `ConvexOn` from `f'' ≥ 0`.
* **Section 2.2, Lemma 3 (`lemma: constructingm1`, `main.tex:172-179`), and Appendix B
  (`sec: constructingm1`, `main.tex:354-387`)**:
  - Public refutations of the cyclic `ℳ₃` criterion (`Tr(ℳ₃) = 0`, so `λ_min(ℳ₃) ≤ 0`
    always and `λ_min(ℳ₃) < 0` on every strictly convex polynomial such as `f(x) = x²/2`), the
    claimed PSD property of `(1/(2√n))(I - ℳ₃)`, Lemma 3's exact block encoding of `(1/√n) ℳ₃`
    (operator norm `√2 > 1` for `n = 2`), and Appendix B's unscaled circulant `L`
    (`matOpNorm L ≥ √2 > 1` for every `n ≥ 2`).
  - Sharp positive repairs: exact block encoding of `(1/2) L`, exact block encoding of
    `(1/(2√n)) ℳ₃`, and the non-cyclic forward-difference monotonicity equivalence.
* **Section 2.3, Lemma 4 (`lemma: detaillambdax`, `main.tex:180-196`), and Appendix C
  (`sec: detaillambdax`, `main.tex:389-402`)**: exact factor-1 Lemma 4 construction, faithful
  Appendix C density-matrix construction (factor `1/4`), counterexample to the sign claim
  `diag(f(s), -f(s))` at `main.tex:188`, positive `|0⟩⟨0|` amplitude extraction at `main.tex:190`,
  and univariate Jensen's inequality.
* **Section 4 (`main.tex:220-226`)**: monotonicity block encodings `(1/2)(I ∓ ℳ₁)`, spectral
  thresholds, and `MonotoneOn` / `AntitoneOn` characterizations.

Downstream `O(log² n)` complexity claims (`main.tex:170, 178, 226`) depending strictly on the
refuted Lemma 2 (`EigenvalueLowerBound.refute_lemma_largestsmallest`) are omitted.

## Main definitions

* `Papers.«arxiv-2503.18696».sampleDiagMatrix`, `polyDiagMatrix`, `matrixM1`, `matrixM2`,
  `matrixM3`, `circulantDiffL`, `nonCyclicDiffMatrix`.

## Main results

* `sec2_standing_hypotheses_inhabited`: unconditional non-vacuity witness for Section 2's
  standing hypotheses (`f(x) = (1/2) x²`, `𝒫 = 1/2`, `𝒬 = 1`).
* `exists_blockEncoding_shifted_M2`, `shifted_M2_posSemidef`, `shifted_M2_max_eigenvalue`,
  `poly_convexOn_of_deriv2_nonneg`.
* `trace_matrixM3_eq_zero`, `refute_sec22_M3_criterion_always_nonpos`,
  `refute_sec22_M3_criterion_strictly_convex`, `refute_sec22_shifted_M3_psd`,
  `refute_lemma_constructingm1`, `refute_circulantDiffL_blockEncoding`.
* `exists_blockEncoding_half_circulantDiffL`, `exists_blockEncoding_half_sqrt_M3`,
  `nonCyclicDiffMatrix_nonneg_iff`.
* `lemma_detaillambdax`, `appendixC_densityMatrix_blockEncoding`,
  `refute_sec23_qsvt_sign_claim`, `sec23_jensen_amplitude_extract`,
  `univariate_jensen_of_convexOn`.
* `exists_blockEncoding_shifted_M1_inc`, `exists_blockEncoding_shifted_M1_dec`,
  `poly_monotoneOn_of_deriv_nonneg`, `poly_antitoneOn_of_deriv_nonpos`.
-/

public section

namespace Papers.arxiv_2503_18696

open Matrix Polynomial Complex Finset
open scoped Real ComplexOrder

/-! ### Core Matrix Definitions & Non-Vacuity Witness (`main.tex:140, 155-178, 367-380`) -/

/-- Diagonal matrix `diag(x)` of sample points (`main.tex:140`). -/
def sampleDiagMatrix {ι : Type*} [DecidableEq ι] (x : ι → ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal fun i ↦ (x i : ℂ)

theorem sampleDiagMatrix_eq {ι : Type*} [DecidableEq ι] (x : ι → ℝ) :
    sampleDiagMatrix x = Matrix.diagonal fun i ↦ (x i : ℂ) := by
  rfl

/-- Diagonal matrix `ℳ = ∑_i f(x_i) |i⟩⟨i|` of polynomial evaluations (`main.tex:155`). -/
def polyDiagMatrix {ι : Type*} [DecidableEq ι] (f : ℝ[X]) (x : ι → ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal fun i ↦ ((f.eval (x i) : ℝ) : ℂ)

/-- First-derivative diagonal matrix `ℳ₁ = (1 / 𝒫) ∑_i f'(x_i) |i⟩⟨i|` (`main.tex:157, 224`). -/
noncomputable def matrixM1 {ι : Type*} [DecidableEq ι] (P : ℝ) (f : ℝ[X]) (x : ι → ℝ) :
    Matrix ι ι ℂ :=
  Matrix.diagonal fun i ↦ ((f.derivative.eval (x i) / P : ℝ) : ℂ)

/-- Second-derivative diagonal matrix `ℳ₂ = (1 / 𝒬) ∑_i f''(x_i) |i⟩⟨i|` (`main.tex:157`). -/
noncomputable def matrixM2 {ι : Type*} [DecidableEq ι] (Q : ℝ) (f : ℝ[X]) (x : ι → ℝ) :
    Matrix ι ι ℂ :=
  Matrix.diagonal fun i ↦ ((f.derivative.derivative.eval (x i) / Q : ℝ) : ℂ)

/-- Cyclic successor index `(i + 1) mod n` on `Fin n` (`n > 0`). -/
def nextIdx {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩

/-- Cyclic first-derivative difference matrix
`ℳ₃ = (1 / 𝒫) ∑_{i=1}^n (f'(x_{i+1}) - f'(x_i)) |i-1⟩⟨i-1|` with wrap-around
`x_{n+1} ≡ x_1` (`main.tex:173, 367`). -/
noncomputable def matrixM3 {n : ℕ} (hn : 0 < n) (P : ℝ) (f : ℝ[X]) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun i ↦
    (((f.derivative.eval (x (nextIdx hn i)) - f.derivative.eval (x i)) / P : ℝ) : ℂ)

/-- Appendix B circulant difference matrix `L = S - I` (`main.tex:375-380`), whose `(i, j)` entry
is `1` for `j = (i + 1) mod n` minus `1` for `j = i`. -/
def circulantDiffL (n : ℕ) (hn : 0 < n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ (if j = nextIdx hn i then (1 : ℂ) else 0) - if i = j then 1 else 0

/-- Sharp repaired non-cyclic forward-difference matrix dropping the wrap-around entry on the last
sample index `n - 1`. -/
noncomputable def nonCyclicDiffMatrix {n : ℕ} (P : ℝ) (f : ℝ[X]) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun i ↦
    if h : i.val + 1 < n then
      (((f.derivative.eval (x ⟨i.val + 1, h⟩) - f.derivative.eval (x i)) / P : ℝ) : ℂ)
    else 0

/-- Canonical standing-hypothesis witness polynomial `f(x) = (1/2) x²` for Section 2. -/
noncomputable def quadraticWitnessPoly : ℝ[X] :=
  Polynomial.C (1 / 2 : ℝ) * X ^ 2

theorem quadraticWitnessPoly_eval (x : ℝ) :
    quadraticWitnessPoly.eval x = (1 / 2) * x ^ 2 := by
  simp [quadraticWitnessPoly]

theorem quadraticWitnessPoly_deriv_eval (x : ℝ) :
    quadraticWitnessPoly.derivative.eval x = x := by
  simp [quadraticWitnessPoly, Polynomial.derivative_mul, Polynomial.derivative_C]
  ring

theorem quadraticWitnessPoly_deriv2_eval (x : ℝ) :
    quadraticWitnessPoly.derivative.derivative.eval x = 1 := by
  have hd : quadraticWitnessPoly.derivative = X := by
    ext k
    simp [quadraticWitnessPoly, Polynomial.derivative_mul, Polynomial.derivative_C]
    ring_nf
    simp [Polynomial.coeff_X]
  rw [hd]
  simp

/-- Unconditional non-vacuity witness showing that Section 2's standing hypotheses
(`|f(x)| ≤ 1/2`, `|f'(x)| ≤ 𝒫`, `|f''(x)| ≤ 𝒬` on `[-1/2, 1/2]`, strictly convex, with strictly
increasing grids for every `n ≥ 2`) are jointly inhabited by `f(x) = (1/2) x²`, `𝒫 = 1/2`,
`𝒬 = 1`. -/
theorem sec2_standing_hypotheses_inhabited :
    ∃ (f : ℝ[X]) (P Q : ℝ),
      0 < P ∧ 0 < Q ∧
      (∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
        |f.eval x| ≤ 1 / 2 ∧ |f.derivative.eval x| ≤ P ∧
          |f.derivative.derivative.eval x| ≤ Q) ∧
      (∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), 0 < f.derivative.derivative.eval x) ∧
      (∀ n : ℕ, 2 ≤ n → ∃ x : Fin n → ℝ,
        (∀ i, x i ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) ∧ StrictMono x) := by
  refine ⟨quadraticWitnessPoly, 1 / 2, 1, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro x hx
    rw [quadraticWitnessPoly_eval, quadraticWitnessPoly_deriv_eval,
      quadraticWitnessPoly_deriv2_eval]
    have hx_abs : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
    refine ⟨?_, hx_abs, by norm_num⟩
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_pow]
    nlinarith [abs_nonneg x]
  · intro x _
    rw [quadraticWitnessPoly_deriv2_eval]; norm_num
  · intro n hn
    refine ⟨fun i ↦ -1 / 2 + (i.val : ℝ) / ((n - 1 : ℕ) : ℝ), ?_, ?_⟩
    · intro i
      have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
        have : 1 ≤ n - 1 := by omega
        exact_mod_cast (by omega : 0 < n - 1)
      have hile : (i.val : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : i.val ≤ n - 1)
      have hdiv0 : 0 ≤ (i.val : ℝ) / ((n - 1 : ℕ) : ℝ) := div_nonneg (Nat.cast_nonneg _) hn1.le
      have hdiv1 : (i.val : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ 1 := (div_le_one hn1).mpr hile
      exact ⟨by linarith, by linarith⟩
    · intro i j hij
      have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < n - 1)
      have hlt : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
      have hdiv : (i.val : ℝ) / ((n - 1 : ℕ) : ℝ) < (j.val : ℝ) / ((n - 1 : ℕ) : ℝ) :=
        div_lt_div_of_pos_right hlt hn1
      linarith

/-! ### Section 2 Setup: Diagonal Block Encoding & `‖x‖₂ = Θ(√n)` (`main.tex:140, 155-158`) -/

/-- Exact norm of the constant `1/2` sample vector on `Fin n`: `‖(1/2, ..., 1/2)‖₂ = √n / 2`,
demonstrating that removing `‖x‖₂` from `diag(x) / ‖x‖₂` via Lemma 12 requires amplification
factor `γ = Θ(√n)` rather than `O(1)` (`main.tex:140`). -/
theorem norm_half_vec_eq_sqrt_div_two (n : ℕ) :
    ‖(WithLp.toLp 2 (fun _ : Fin n ↦ ((1 / 2 : ℝ) : ℂ)) : EuclideanSpace ℂ (Fin n))‖ =
      Real.sqrt (n : ℝ) / 2 := by
  have hsq : ‖(WithLp.toLp 2 (fun _ : Fin n ↦ ((1 / 2 : ℝ) : ℂ)) :
      EuclideanSpace ℂ (Fin n))‖ ^ 2 = (Real.sqrt (n : ℝ) / 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    simp only [Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  nlinarith [norm_nonneg
    (WithLp.toLp 2 (fun _ : Fin n ↦ ((1 / 2 : ℝ) : ℂ)) : EuclideanSpace ℂ (Fin n)),
    Real.sqrt_nonneg (n : ℝ)]

/-- Step 1 of Section 2 (`main.tex:140`): given any nonzero `m`-qubit sample vector `x`,
combining amplitude encoding (`statePrepUnitary`) with Lemma 14
(`exists_blockEncoding_diagonal_of_statePrep`) produces an exact block encoding of
`diag(x) / ‖x‖₂`. -/
theorem exists_blockEncoding_diag_normalized (m : ℕ) (x : (Fin m → Bool) → ℝ)
    (hx : WithLp.toLp 2 (fun k ↦ (x k : ℂ)) ≠ (0 : EuclideanSpace ℂ (Fin m → Bool))) :
    let xE : EuclideanSpace ℂ (Fin m → Bool) := WithLp.toLp 2 fun k ↦ (x k : ℂ)
    ∃ U : Matrix.unitaryGroup ((Fin m → Bool) × (Fin m → Bool)) ℂ,
      IsExactBlockEncoding (fun _ ↦ false) U
        (((‖xE‖⁻¹ : ℝ) : ℂ) • sampleDiagMatrix x) := by
  intro xE
  have hpos : 0 < ‖xE‖ := norm_pos_iff.mpr hx
  let u : EuclideanSpace ℂ (Fin m → Bool) := (((‖xE‖⁻¹ : ℝ) : ℂ)) • xE
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hpos).le]
    exact inv_mul_cancel₀ hpos.ne'
  let Uprep := statePrepUnitary (fun _ : Fin m ↦ false) u hu
  refine ⟨bitwiseCnotUnitary m *
    unitaryKronecker Uprep (1 : Matrix.unitaryGroup (Fin m → Bool) ℂ), ?_⟩
  have hdiag := exists_blockEncoding_diagonal_of_statePrep m Uprep
  convert hdiag using 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [sampleDiagMatrix, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul,
      Uprep, statePrepUnitary_col, u, PiLp.smul_apply, xE]
  · simp [sampleDiagMatrix, hij]

/-- Step 2 of Section 2 (`main.tex:140`): amplifying `diag(x) / ‖x‖₂` via Lemma 12
(`exists_blockEncoding_amplify`) removes the factor `γ = ‖x‖₂ > 1` up to accuracy `ε ∈ (0, 1/2)`
whenever `∀ k, |x k| ≤ 1/2`, with circuit depth `O(‖x‖₂ log(‖x‖₂ / ε))`. -/
theorem exists_blockEncoding_diag_amplified (m : ℕ) (x : (Fin m → Bool) → ℝ)
    (hx_bound : ∀ k, |x k| ≤ 1 / 2)
    (hnorm_gt1 : 1 < ‖(WithLp.toLp 2 (fun k ↦ (x k : ℂ)) : EuclideanSpace ℂ (Fin m → Bool))‖)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    let γ : ℝ := ‖(WithLp.toLp 2 (fun k ↦ (x k : ℂ)) : EuclideanSpace ℂ (Fin m → Bool))‖
    ∃ (deg : ℕ) (Uamp : Matrix.unitaryGroup ((Bool × (Fin m → Bool)) × (Fin m → Bool)) ℂ),
      deg % 2 = 1 ∧
      (deg : ℝ) ≤ 203 * (γ / (1 / 4)) * Real.log (γ / ε) ∧
      IsBlockEncoding 1 ε (false, fun _ ↦ false) Uamp (sampleDiagMatrix x) := by
  intro γ
  have hxne : WithLp.toLp 2 (fun k ↦ (x k : ℂ)) ≠ (0 : EuclideanSpace ℂ (Fin m → Bool)) := by
    intro h0
    have : γ = 0 := by simp [γ, h0]
    linarith
  obtain ⟨U, hU⟩ := exists_blockEncoding_diag_normalized m x hxne
  have hnorm_le : matOpNorm (sampleDiagMatrix x) ≤ 1 - 1 / 4 := by
    rw [sampleDiagMatrix, matOpNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun k ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith [hx_bound k]
  exact exists_blockEncoding_amplify (fun _ ↦ false) hnorm_gt1 (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1 / 2) hε0 hε1 hnorm_le U hU

/-- Polynomial transformation of `diag(x)` via Lemma 1 (`main.tex:155-158`): given an exact block
encoding of `sampleDiagMatrix x` and `f : ℝ[X]` satisfying `|f(t)| ≤ 1/2` on `[-1, 1]`, produces
an exact block encoding of `polyDiagMatrix f x`. -/
theorem exists_blockEncoding_polyDiag {ι_a ι_s : Type*} [Fintype ι_a] [Fintype ι_s]
    [DecidableEq ι_a] [DecidableEq ι_s] (a₀ : ι_a) (x : ι_s → ℝ)
    (U : Matrix.unitaryGroup (ι_a × ι_s) ℂ)
    (hU : IsExactBlockEncoding a₀ U (sampleDiagMatrix x))
    (f : ℝ[X]) (hf : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |f.eval t| ≤ 1 / 2) :
    ∃ Uf : Matrix.unitaryGroup ((Bool × Bool × ι_a) × ι_s) ℂ,
      IsExactBlockEncoding (false, false, a₀) Uf (polyDiagMatrix f x) := by
  exact lemma_theorem56_diagonal a₀ x U hU f hf

/-- Constructing exact block encodings of `(1/2) ℳ₁` and `(1/2) ℳ₂` (or `ℳ₁` and `ℳ₂` when
`|f'| ≤ 𝒫/2`, `|f''| ≤ 𝒬/2` on `[-1, 1]`) via Lemma 1 (`main.tex:157-158`). -/
theorem exists_blockEncoding_M1 {ι_a ι_s : Type*} [Fintype ι_a] [Fintype ι_s]
    [DecidableEq ι_a] [DecidableEq ι_s] (a₀ : ι_a) (x : ι_s → ℝ)
    (U : Matrix.unitaryGroup (ι_a × ι_s) ℂ)
    (hU : IsExactBlockEncoding a₀ U (sampleDiagMatrix x))
    {P : ℝ} (hP : 0 < P) (f : ℝ[X])
    (hf' : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |f.derivative.eval t| ≤ P / 2) :
    ∃ U1 : Matrix.unitaryGroup ((Bool × Bool × ι_a) × ι_s) ℂ,
      IsExactBlockEncoding (false, false, a₀) U1 (matrixM1 P f x) := by
  let q : ℝ[X] := Polynomial.C P⁻¹ * f.derivative
  have hq : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |q.eval t| ≤ 1 / 2 := by
    intro t ht
    simp only [q, Polynomial.eval_mul, Polynomial.eval_C, inv_mul_eq_div]
    rw [abs_div, abs_of_pos hP, div_le_iff₀ hP]
    linarith [hf' t ht]
  obtain ⟨U1, hU1⟩ := lemma_theorem56_diagonal a₀ x U hU q hq
  refine ⟨U1, ?_⟩
  convert hU1 using 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp [matrixM1, q, div_eq_inv_mul]
  · simp [matrixM1, hij]

theorem exists_blockEncoding_M2 {ι_a ι_s : Type*} [Fintype ι_a] [Fintype ι_s]
    [DecidableEq ι_a] [DecidableEq ι_s] (a₀ : ι_a) (x : ι_s → ℝ)
    (U : Matrix.unitaryGroup (ι_a × ι_s) ℂ)
    (hU : IsExactBlockEncoding a₀ U (sampleDiagMatrix x))
    {Q : ℝ} (hQ : 0 < Q) (f : ℝ[X])
    (hf'' : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |f.derivative.derivative.eval t| ≤ Q / 2) :
    ∃ U2 : Matrix.unitaryGroup ((Bool × Bool × ι_a) × ι_s) ℂ,
      IsExactBlockEncoding (false, false, a₀) U2 (matrixM2 Q f x) := by
  let q : ℝ[X] := Polynomial.C Q⁻¹ * f.derivative.derivative
  have hq : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |q.eval t| ≤ 1 / 2 := by
    intro t ht
    simp only [q, Polynomial.eval_mul, Polynomial.eval_C, inv_mul_eq_div]
    rw [abs_div, abs_of_pos hQ, div_le_iff₀ hQ]
    linarith [hf'' t ht]
  obtain ⟨U2, hU2⟩ := lemma_theorem56_diagonal a₀ x U hU q hq
  refine ⟨U2, ?_⟩
  convert hU2 using 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp [matrixM2, q, div_eq_inv_mul]
  · simp [matrixM2, hij]

/-! ### Section 2.1: Second Derivative Test (`sec: secondderivativetest`, `main.tex:161-171`) -/

private theorem exists_blockEncoding_half_one_sub_or_add {ι_a ι_s : Type*} [Fintype ι_a]
    [Fintype ι_s] [DecidableEq ι_a] [DecidableEq ι_s] (a₀ : ι_a)
    (U : Matrix.unitaryGroup (ι_a × ι_s) ℂ) (M : Matrix ι_s ι_s ℂ)
    (hU : IsExactBlockEncoding a₀ U M) (sign : Bool) :
    ∃ V : Matrix.unitaryGroup ((Fin 2 × ι_a) × ι_s) ℂ,
      IsExactBlockEncoding (⟨0, by decide⟩, a₀) V
        (((1 / 2 : ℝ) : ℂ) • ((1 : Matrix ι_s ι_s ℂ) + (if sign then (1 : ℂ) else -1) • M)) := by
  let Us : Fin 2 → Matrix.unitaryGroup (ι_a × ι_s) ℂ :=
    fun k ↦ if k = 0 then (1 : Matrix.unitaryGroup (ι_a × ι_s) ℂ) else U
  let Ms : Fin 2 → Matrix ι_s ι_s ℂ := fun k ↦ if k = 0 then 1 else M
  have hUs : ∀ k : Fin 2, IsExactBlockEncoding a₀ (Us k) (Ms k) := by
    intro k
    fin_cases k
    · exact isExactBlockEncoding_of_entry_eq fun i j ↦ by simp [Us, Ms, Matrix.one_apply]
    · simpa [Us, Ms] using hU
  let signs : Fin 2 → Bool := fun k ↦ if k = 0 then true else sign
  obtain ⟨V, hV⟩ := exists_blockEncoding_lcu_signs (by decide : 0 < 2) a₀ Us Ms hUs signs
  refine ⟨V, ?_⟩
  convert hV using 1
  simp only [Fin.sum_univ_two, Ms, signs, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, one_smul]
  norm_num

/-- Section 2.1 (`main.tex:165`): exact block encoding of `(1/2)(I - ℳ₂)` from a block encoding of
`ℳ₂` via Lemma 10 (`exists_blockEncoding_lcu_signs`). -/
theorem exists_blockEncoding_shifted_M2 {ι_a ι_s : Type*} [Fintype ι_a] [Fintype ι_s]
    [DecidableEq ι_a] [DecidableEq ι_s] (a₀ : ι_a) (Q : ℝ) (f : ℝ[X]) (x : ι_s → ℝ)
    (U2 : Matrix.unitaryGroup (ι_a × ι_s) ℂ)
    (hU2 : IsExactBlockEncoding a₀ U2 (matrixM2 Q f x)) :
    ∃ V : Matrix.unitaryGroup ((Fin 2 × ι_a) × ι_s) ℂ,
      IsExactBlockEncoding (⟨0, by decide⟩, a₀) V
        (((1 / 2 : ℝ) : ℂ) • ((1 : Matrix ι_s ι_s ℂ) - matrixM2 Q f x)) := by
  obtain ⟨V, hV⟩ := exists_blockEncoding_half_one_sub_or_add a₀ U2 (matrixM2 Q f x) hU2 false
  refine ⟨V, ?_⟩
  convert hV using 1
  ext i j; simp [sub_eq_add_neg]

private theorem diagonal_real_posSemidef {ι : Type*} [Finite ι] [DecidableEq ι]
    (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) :
    (Matrix.diagonal fun i ↦ (d i : ℂ)).PosSemidef := by
  let : Fintype ι := Fintype.ofFinite ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by
      rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
      ext i j; by_cases hij : i = j <;> simp [hij],
    fun v ↦ ?_⟩
  have hsum : star v ⬝ᵥ Matrix.diagonal (fun i ↦ (d i : ℂ)) *ᵥ v =
      ((∑ i : ι, d i * ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.ofReal_sum,
      Complex.ofReal_mul, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hc : star (v i) * v i = (‖v i‖ : ℂ) ^ 2 := by rw [Complex.star_def, Complex.conj_mul']
    calc star (v i) * ((d i : ℂ) * v i) = (d i : ℂ) * (star (v i) * v i) := by ring
      _ = (d i : ℂ) * (‖v i‖ : ℂ) ^ 2 := by rw [hc]
  rw [hsum]
  exact Complex.zero_le_real.mpr (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd i) (sq_nonneg _))

/-- Section 2.1 (`main.tex:165`): if `0 < Q` and `∀ i, |f''(x_i)| ≤ Q`, then `(1/2)(I - ℳ₂)` is
positive semidefinite with all diagonal eigenvalues in `[0, 1]`. -/
theorem shifted_M2_posSemidef {ι : Type*} [Finite ι] [DecidableEq ι]
    {Q : ℝ} (hQ : 0 < Q) (f : ℝ[X]) (x : ι → ℝ)
    (hb : ∀ i, |f.derivative.derivative.eval (x i)| ≤ Q) :
    (((1 / 2 : ℝ) : ℂ) • ((1 : Matrix ι ι ℂ) - matrixM2 Q f x)).PosSemidef ∧
      ∀ i, (1 - f.derivative.derivative.eval (x i) / Q) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
  have heig : ∀ i, (1 - f.derivative.derivative.eval (x i) / Q) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    have h1 : |f.derivative.derivative.eval (x i) / Q| ≤ 1 := by
      rw [abs_div, abs_of_pos hQ, div_le_one hQ]
      exact hb i
    have h2 := abs_le.mp h1
    exact ⟨by linarith, by linarith⟩
  have hdiag : ((1 / 2 : ℝ) : ℂ) • ((1 : Matrix ι ι ℂ) - matrixM2 Q f x) =
      Matrix.diagonal fun i ↦ (((1 - f.derivative.derivative.eval (x i) / Q) / 2 : ℝ) : ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq, matrixM2,
        Matrix.diagonal_apply_eq, smul_eq_mul]
      push_cast; ring
    · simp [matrixM2, hij]
  rw [hdiag]
  exact ⟨diagonal_real_posSemidef _ fun i ↦ (heig i).1, heig⟩

/-- Section 2.1 (`main.tex:165`): spectral-shift identity and threshold equivalence
`λ_max((1/2)(I - ℳ₂)) = (1/2)(1 - λ_min(ℳ₂))`, with `λ_max < 1/2 ↔ ∀ i, 0 < f''(x_i)`. -/
theorem shifted_M2_max_eigenvalue {ι : Type*} [Fintype ι] [Nonempty ι]
    {Q : ℝ} (hQ : 0 < Q) (f : ℝ[X]) (x : ι → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ (1 - f.derivative.derivative.eval (x i) / Q) / 2) =
      (1 - Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ f.derivative.derivative.eval (x i) / Q)) / 2 ∧
    (Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ (1 - f.derivative.derivative.eval (x i) / Q) / 2) < 1 / 2 ↔
      ∀ i : ι, 0 < f.derivative.derivative.eval (x i)) ∧
    (Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ (1 - f.derivative.derivative.eval (x i) / Q) / 2) ≤ 1 / 2 ↔
      ∀ i : ι, 0 ≤ f.derivative.derivative.eval (x i)) := by
  have hmax :
      Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ (1 - f.derivative.derivative.eval (x i) / Q) / 2) =
      (1 - Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ f.derivative.derivative.eval (x i) / Q)) / 2 := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      have hi : Finset.univ.inf' Finset.univ_nonempty
          (fun j ↦ f.derivative.derivative.eval (x j) / Q) ≤
          f.derivative.derivative.eval (x i) / Q :=
        Finset.inf'_le _ (Finset.mem_univ i)
      linarith
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun j ↦ f.derivative.derivative.eval (x j) / Q)
      rw [hi₀]
      exact Finset.le_sup' (f := fun i ↦ (1 - f.derivative.derivative.eval (x i) / Q) / 2)
        (Finset.mem_univ i₀)
  refine ⟨hmax, ?_, ?_⟩
  · constructor
    · intro hlt i
      have hi := (Finset.le_sup' (f := fun j ↦ (1 - f.derivative.derivative.eval (x j) / Q) / 2)
        (Finset.mem_univ i)).trans_lt hlt
      have hdiv : 0 < f.derivative.derivative.eval (x i) / Q := by linarith
      exact (div_pos_iff_of_pos_right hQ).mp hdiv
    · intro hpos
      rw [Finset.sup'_lt_iff]
      intro i _
      have hdiv : 0 < f.derivative.derivative.eval (x i) / Q := div_pos (hpos i) hQ
      linarith
  · constructor
    · intro hle i
      have hi := (Finset.le_sup' (f := fun j ↦ (1 - f.derivative.derivative.eval (x j) / Q) / 2)
        (Finset.mem_univ i)).trans hle
      have hdiv : 0 ≤ f.derivative.derivative.eval (x i) / Q := by linarith
      exact (div_nonneg_iff.mp hdiv).elim (fun h ↦ h.1) (fun h ↦ by linarith)
    · intro hnn
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      have hdiv : 0 ≤ f.derivative.derivative.eval (x i) / Q := div_nonneg (hnn i) hQ.le
      linarith

/-- Second-derivative convexity test for polynomials on `[-1/2, 1/2]` (`main.tex:163`). -/
theorem poly_convexOn_of_deriv2_nonneg (f : ℝ[X])
    (hf'' : ∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), 0 ≤ f.derivative.derivative.eval x) :
    ConvexOn ℝ (Set.Icc (-1 / 2 : ℝ) (1 / 2)) f.eval := by
  have hd1 : deriv f.eval = f.derivative.eval := by
    ext x; exact (Polynomial.hasDerivAt f x).deriv
  have hd2 : (deriv^[2] f.eval) = f.derivative.derivative.eval := by
    ext x
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, hd1]
    exact (Polynomial.hasDerivAt f.derivative x).deriv
  exact convexOn_of_deriv2_nonneg' (convex_Icc (-1 / 2) (1 / 2))
    (fun x _ ↦ (Polynomial.hasDerivAt f x).differentiableAt.differentiableWithinAt)
    (fun x _ ↦ by
      rw [hd1]
      exact (Polynomial.hasDerivAt f.derivative x).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [hd2]; exact hf'' x hx)

/-! ### Section 2.2, Lemma 3, & Appendix B: Refutations and Sharp Repairs -/

/-- Exact telescoping identity (`main.tex:173, 367`): the trace of the cyclic difference matrix
`ℳ₃` vanishes identically for EVERY `n ≥ 1`, `P`, polynomial `f`, and sample grid `x`. -/
theorem trace_matrixM3_eq_zero {n : ℕ} (hn : 0 < n) (P : ℝ) (f : ℝ[X]) (x : Fin n → ℝ) :
    Matrix.trace (matrixM3 hn P f x) = 0 := by
  simp only [Matrix.trace, Matrix.diag, matrixM3, Matrix.diagonal_apply_eq]
  have hshift : ∑ i : Fin n, (((f.derivative.eval (x (nextIdx hn i)) / P : ℝ) : ℂ)) =
      ∑ i : Fin n, (((f.derivative.eval (x i) / P : ℝ) : ℂ)) := by
    let e : Equiv.Perm (Fin n) :=
      { toFun := nextIdx hn
        invFun := fun i ↦ ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn⟩
        left_inv := fun i ↦ by
          ext; dsimp [nextIdx]
          have hi := i.isLt
          by_cases h : i.val + 1 < n
          · rw [Nat.mod_eq_of_lt h, show i.val + 1 + n - 1 = i.val + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hi]
          · have heq : i.val + 1 = n := by omega
            rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        right_inv := fun i ↦ by
          ext; dsimp [nextIdx]
          have hi := i.isLt
          by_cases h0 : i.val = 0
          · have hmod : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
            rw [h0, zero_add, hmod, show n - 1 + 1 = n by omega, Nat.mod_self]
          · have hmod : (i.val - 1) % n = i.val - 1 := Nat.mod_eq_of_lt (by omega)
            rw [show i.val + n - 1 = (i.val - 1) + n by omega, Nat.add_mod_right,
              hmod, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi] }
    exact Equiv.sum_comp e fun j ↦ (((f.derivative.eval (x j) / P : ℝ) : ℂ))
  have hsub :
      ∑ i : Fin n, (((f.derivative.eval (x (nextIdx hn i)) - f.derivative.eval (x i)) / P : ℝ) : ℂ)
        = (∑ i : Fin n, (((f.derivative.eval (x (nextIdx hn i)) / P : ℝ) : ℂ))) -
          (∑ i : Fin n, (((f.derivative.eval (x i) / P : ℝ) : ℂ))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sub_div, Complex.ofReal_sub]
  rw [hsub, hshift, sub_self]

/-- **Refutation of Section 2.2 (`main.tex:173`) — universal obstruction**:
Because `Tr(ℳ₃) = 0`, the minimum eigenvalue of `ℳ₃` is ALWAYS `≤ 0` for EVERY `n ≥ 1`, EVERY
`P : ℝ`, EVERY polynomial `f`, and EVERY sample grid `x`. Hence the paper's positive-eigenvalue
convexity test `λ_min(ℳ₃) > 0` (`main.tex:173`) is vacuously unsatisfiable! -/
theorem refute_sec22_M3_criterion_always_nonpos {n : ℕ} (hn : 0 < n) (P : ℝ)
    (f : ℝ[X]) (x : Fin n → ℝ) :
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    Finset.univ.inf' Finset.univ_nonempty
      (fun i : Fin n ↦ (f.derivative.eval (x (nextIdx hn i)) - f.derivative.eval (x i)) / P) ≤
      0 := by
  dsimp only
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hsum0 : ∑ i : Fin n,
      (f.derivative.eval (x (nextIdx hn i)) - f.derivative.eval (x i)) / P = 0 := by
    have htr := congr_arg Complex.re (trace_matrixM3_eq_zero hn P f x)
    simp only [Matrix.trace, Matrix.diag, matrixM3, Matrix.diagonal_apply_eq, Complex.re_sum,
      Complex.ofReal_re, Complex.zero_re] at htr
    exact htr
  by_contra hpos
  push Not at hpos
  have hall : ∀ i : Fin n,
      0 < (f.derivative.eval (x (nextIdx hn i)) - f.derivative.eval (x i)) / P := fun i ↦
    hpos.trans_le (Finset.inf'_le _ (Finset.mem_univ i))
  have hsum_pos : 0 < ∑ i : Fin n,
      (f.derivative.eval (x (nextIdx hn i)) - f.derivative.eval (x i)) / P :=
    Finset.sum_pos (fun i _ ↦ hall i) Finset.univ_nonempty
  linarith

/-- **Refutation of Section 2.2 (`main.tex:173`) on strictly convex polynomials**:
Under ALL standing hypotheses of Section 2 (witnessed by `f(x) = (1/2) x²`, `𝒫 = 1/2`, `𝒬 = 1`,
which is strictly convex on `[-1/2, 1/2]`), for EVERY `n ≥ 2` and EVERY strictly increasing grid
`x : Fin n → ℝ` in `[-1/2, 1/2]`, `λ_min(ℳ₃) < 0` (so the paper's rule at `main.tex:173`
incorrectly classifies every strictly convex polynomial as non-convex!). -/
theorem refute_sec22_M3_criterion_strictly_convex {n : ℕ} (hn : 2 ≤ n)
    (x : Fin n → ℝ) (hx_strict : StrictMono x) :
    have hn0 : 0 < n := by omega
    have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
    Finset.univ.inf' Finset.univ_nonempty
      (fun i : Fin n ↦
        (quadraticWitnessPoly.derivative.eval (x (nextIdx hn0 i)) -
          quadraticWitnessPoly.derivative.eval (x i)) / (1 / 2)) < 0 := by
  have hn0 : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  have hnext : nextIdx hn0 last = ⟨0, hn0⟩ := by
    ext; simp [nextIdx, last, show n - 1 + 1 = n by omega]
  have hlt : x ⟨0, hn0⟩ < x last := hx_strict (show (⟨0, hn0⟩ : Fin n) < last by
    simp [Fin.lt_def, last]; omega)
  have hlast_neg :
      (quadraticWitnessPoly.derivative.eval (x (nextIdx hn0 last)) -
        quadraticWitnessPoly.derivative.eval (x last)) / (1 / 2) < 0 := by
    rw [hnext, quadraticWitnessPoly_deriv_eval, quadraticWitnessPoly_deriv_eval]
    linarith
  exact (Finset.inf'_le _ (Finset.mem_univ last)).trans_lt hlast_neg

/-- **Refutation of Section 2.2 (`main.tex:178`)**: the shifted matrix
`(1 / (2 √n)) (I_n - ℳ₃)` passed to Lemma 2 is NOT even positive semidefinite under the standing
hypotheses (`f(x) = (1/2) x²`, `𝒫 = 1/2`, `n = 2`, `x = ![-1/2, 1/2]`), because its `(0, 0)`
entry equals `(1 - 2) / (2 √2) < 0`. -/
theorem refute_sec22_shifted_M3_psd :
    let x : Fin 2 → ℝ := ![-1 / 2, 1 / 2]
    let M : Matrix (Fin 2) (Fin 2) ℂ :=
      ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ) •
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) - matrixM3 (by decide : 0 < 2) (1 / 2)
          quadraticWitnessPoly x)
    (∀ i, x i ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) ∧ StrictMono x ∧ ¬ M.PosSemidef := by
  intro x M
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [x] <;> norm_num
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [x]; norm_num
  · intro hpsd
    have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 (Pi.single (0 : Fin 2) (1 : ℂ))
    have heval : star (Pi.single (0 : Fin 2) (1 : ℂ)) ⬝ᵥ
        M *ᵥ Pi.single (0 : Fin 2) (1 : ℂ) = (((-1 : ℝ) / (2 * Real.sqrt 2) : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
        Pi.star_apply, Fin.sum_univ_two, Pi.single_eq_same,
        Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), star_one, star_zero, one_mul, zero_mul,
        add_zero, M, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq, matrixM3,
        Matrix.diagonal_apply_eq, smul_eq_mul, quadraticWitnessPoly_deriv_eval]
      have hnext0 : nextIdx (by decide : 0 < 2) (0 : Fin 2) = 1 := by decide
      rw [hnext0]
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast; ring
    rw [heval] at h0
    have hre := (Complex.le_def.mp h0).1
    simp only [Complex.zero_re, Complex.ofReal_re] at hre
    have hneg : (-1 : ℝ) / (2 * Real.sqrt 2) < 0 :=
      div_neg_of_neg_of_pos (by norm_num) (by positivity)
    linarith

/-- **Refutation of Lemma 3 (`lemma: constructingm1`, `main.tex:174-177`)**:
Under all standing hypotheses of Section 2 (`f(x) = (1/2) x²`, `𝒫 = 1/2`, `𝒬 = 1`, `n = 2`,
`x = ![-1/2, 1/2]`), the matrix `(1/√2) ℳ₃` has operator norm `√2 > 1`, so NO unitary matrix of
any ancilla dimension can block-encode `(1/√2) ℳ₃`. -/
theorem refute_lemma_constructingm1 :
    let x : Fin 2 → ℝ := ![-1 / 2, 1 / 2]
    let target : Matrix (Fin 2) (Fin 2) ℂ :=
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • matrixM3 (by decide : 0 < 2) (1 / 2) quadraticWitnessPoly x
    (∀ i, x i ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) ∧ StrictMono x ∧
    1 < matOpNorm target ∧
    ∀ {ι_a : Type*} [Fintype ι_a] [DecidableEq ι_a] (a₀ : ι_a)
      (U : Matrix.unitaryGroup (ι_a × Fin 2) ℂ), ¬ IsExactBlockEncoding a₀ U target := by
  intro x target
  have hnorm_gt1 : 1 < matOpNorm target := by
    have hdiag : target = Matrix.diagonal fun i : Fin 2 ↦
        if i = 0 then ((Real.sqrt 2 : ℝ) : ℂ) else -((Real.sqrt 2 : ℝ) : ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        fin_cases i
        · change target 0 0 =
            Matrix.diagonal (fun i : Fin 2 ↦
              if i = 0 then ((Real.sqrt 2 : ℝ) : ℂ) else -((Real.sqrt 2 : ℝ) : ℂ)) 0 0
          have hnext0 : nextIdx (by decide : 0 < 2) (0 : Fin 2) = 1 := by decide
          simp only [target, Matrix.smul_apply, matrixM3, Matrix.diagonal_apply_eq, smul_eq_mul,
            hnext0, quadraticWitnessPoly_deriv_eval, x, Matrix.cons_val_zero, Matrix.cons_val_one,
            ↓reduceIte]
          have h2 : (Real.sqrt 2 : ℝ)⁻¹ * ((1 / 2 - -1 / 2) / (1 / 2)) = Real.sqrt 2 := by
            have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
            have hne : Real.sqrt 2 ≠ 0 := by positivity
            field_simp [hne]; linarith
          exact_mod_cast h2
        · change target 1 1 =
            Matrix.diagonal (fun i : Fin 2 ↦
              if i = 0 then ((Real.sqrt 2 : ℝ) : ℂ) else -((Real.sqrt 2 : ℝ) : ℂ)) 1 1
          have hnext1 : nextIdx (by decide : 0 < 2) (1 : Fin 2) = 0 := by decide
          have h10 : (1 : Fin 2) ≠ 0 := by decide
          simp only [target, Matrix.smul_apply, matrixM3, Matrix.diagonal_apply_eq, smul_eq_mul,
            hnext1, quadraticWitnessPoly_deriv_eval, x, Matrix.cons_val_zero, Matrix.cons_val_one,
            h10, ↓reduceIte]
          have h2 : (Real.sqrt 2 : ℝ)⁻¹ * ((-1 / 2 - 1 / 2) / (1 / 2)) = -Real.sqrt 2 := by
            have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
            have hne : Real.sqrt 2 ≠ 0 := by positivity
            field_simp [hne]; linarith
          exact_mod_cast h2
      · simp [target, matrixM3, hij]
    rw [hdiag]
    have h0 := norm_diag_le_matOpNorm
      (fun i : Fin 2 ↦ if i = 0 then ((Real.sqrt 2 : ℝ) : ℂ) else -((Real.sqrt 2 : ℝ) : ℂ)) 0
    simp only [↓reduceIte, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)] at h0
    have hgt1 : 1 < Real.sqrt 2 := by
      have : (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      rw [this]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  refine ⟨?_, ?_, hnorm_gt1, ?_⟩
  · intro i; fin_cases i <;> simp [x] <;> norm_num
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [x]; norm_num
  · intro ι_a _ _ a₀ U hU
    linarith [hU.opNorm_le_one]

/-- **Refutation of Appendix B's unscaled circulant `L` (`main.tex:375-380`)**:
For EVERY `n ≥ 2`, `‖L e₀‖₂ = √2 > 1`, so `matOpNorm (circulantDiffL n hn) ≥ √2 > 1` and NO
exact unitary block encoding of `L` exists for any ancilla dimension! -/
theorem refute_circulantDiffL_blockEncoding {n : ℕ} (hn : 2 ≤ n) :
    have hn0 : 0 < n := by omega
    Real.sqrt 2 ≤ matOpNorm (circulantDiffL n hn0) ∧
    1 < matOpNorm (circulantDiffL n hn0) ∧
    ∀ {ι_a : Type*} [Fintype ι_a] [DecidableEq ι_a] (a₀ : ι_a)
      (U : Matrix.unitaryGroup (ι_a × Fin n) ℂ),
      ¬ IsExactBlockEncoding a₀ U (circulantDiffL n hn0) := by
  have hn0 : 0 < n := by omega
  let e0 : EuclideanSpace ℂ (Fin n) := Cslib.Quantum.ket (⟨0, hn0⟩ : Fin n)
  let last : Fin n := ⟨n - 1, by omega⟩
  have hne : (⟨0, hn0⟩ : Fin n) ≠ last := by
    intro h; have := congr_arg Fin.val h; simp [last] at this; omega
  have hnorm_e0 : ‖e0‖ = 1 := Cslib.Quantum.norm_ket _
  have hLe0_0 : (circulantDiffL n hn0 *ᵥ e0.ofLp) ⟨0, hn0⟩ = -1 := by
    simp only [Matrix.mulVec, dotProduct, e0, Cslib.Quantum.ket_apply]
    rw [Finset.sum_eq_single ⟨0, hn0⟩]
    · have h0ne : (⟨0, hn0⟩ : Fin n) ≠ nextIdx hn0 ⟨0, hn0⟩ := by
        intro h; have := congr_arg Fin.val h
        simp [nextIdx, Nat.mod_eq_of_lt (show 1 < n by omega)] at this
      simp [circulantDiffL, h0ne]
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hLe0_last : (circulantDiffL n hn0 *ᵥ e0.ofLp) last = 1 := by
    simp only [Matrix.mulVec, dotProduct, e0, Cslib.Quantum.ket_apply]
    rw [Finset.sum_eq_single ⟨0, hn0⟩]
    · have hnext : nextIdx hn0 last = ⟨0, hn0⟩ := by
        ext; simp [nextIdx, last, show n - 1 + 1 = n by omega]
      simp [circulantDiffL, hnext, Ne.symm hne]
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hge_sq : 2 ≤ ‖(WithLp.toLp 2 (circulantDiffL n hn0 *ᵥ e0.ofLp) :
      EuclideanSpace ℂ (Fin n))‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hpair : ({⟨0, hn0⟩, last} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg hpair
      (f := fun i : Fin n ↦ ‖(circulantDiffL n hn0 *ᵥ e0.ofLp) i‖ ^ 2)
      (fun _ _ _ ↦ sq_nonneg _)
    rw [Finset.sum_pair hne, hLe0_0, hLe0_last] at hsub
    norm_num at hsub
    exact hsub
  have hge_sqrt2 : Real.sqrt 2 ≤ matOpNorm (circulantDiffL n hn0) := by
    have hle := matOpNorm_mulVec_le (circulantDiffL n hn0) e0
    rw [hnorm_e0, mul_one] at hle
    exact (Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hge_sq⟩).trans hle
  have hgt1 : 1 < matOpNorm (circulantDiffL n hn0) := by
    have : 1 < Real.sqrt 2 := by
      have h1 : (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      rw [h1]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  refine ⟨hge_sqrt2, hgt1, fun a₀ U hU ↦ ?_⟩
  linarith [hU.opNorm_le_one]

/-- **Sharp positive repair of Appendix B's circulant `L`**: `(1/2) • circulantDiffL n hn` DOES
admit an exact unitary block encoding (via LCU of the cyclic-shift permutation unitary and `-I`). -/
theorem exists_blockEncoding_half_circulantDiffL {n : ℕ} (hn : 0 < n) :
    ∃ U : Matrix.unitaryGroup ((Fin 2 × Unit) × Fin n) ℂ,
      IsExactBlockEncoding (⟨0, by decide⟩, ()) U
        (((1 / 2 : ℝ) : ℂ) • circulantDiffL n hn) := by
  let shiftPerm : Equiv.Perm (Fin n) :=
    { toFun := fun j ↦ ⟨(j.val + n - 1) % n, Nat.mod_lt _ hn⟩
      invFun := nextIdx hn
      left_inv := fun j ↦ by
        ext; dsimp [nextIdx]
        have hj := j.isLt
        by_cases h0 : j.val = 0
        · have hmod : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
          rw [h0, zero_add, hmod, show n - 1 + 1 = n by omega, Nat.mod_self]
        · have hmod : (j.val - 1) % n = j.val - 1 := Nat.mod_eq_of_lt (by omega)
          rw [show j.val + n - 1 = (j.val - 1) + n by omega, Nat.add_mod_right,
            hmod, show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt hj]
      right_inv := fun i ↦ by
        ext; dsimp [nextIdx]
        have hi := i.isLt
        by_cases h : i.val + 1 < n
        · rw [Nat.mod_eq_of_lt h, show i.val + 1 + n - 1 = i.val + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · have heq : i.val + 1 = n := by omega
          rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega }
  let S : Matrix.unitaryGroup (Fin n) ℂ := permUnitary shiftPerm
  let Us : Fin 2 → Matrix.unitaryGroup (Unit × Fin n) ℂ :=
    fun k ↦ if k = 0 then unitaryReindex (Equiv.punitProd (Fin n)) S
      else unitaryReindex (Equiv.punitProd (Fin n)) (1 : Matrix.unitaryGroup (Fin n) ℂ)
  let Ms : Fin 2 → Matrix (Fin n) (Fin n) ℂ := fun k ↦ if k = 0 then S.1 else 1
  have hUs : ∀ k : Fin 2, IsExactBlockEncoding () (Us k) (Ms k) := by
    intro k; fin_cases k
    · exact isExactBlockEncoding_self S
    · exact isExactBlockEncoding_self (1 : Matrix.unitaryGroup (Fin n) ℂ)
  obtain ⟨V, hV⟩ := exists_blockEncoding_lcu_signs (by decide : 0 < 2) () Us Ms hUs
    (fun k ↦ if k = 0 then true else false)
  refine ⟨V, ?_⟩
  convert hV using 1
  ext i j
  have hshift_iff : shiftPerm j = i ↔ j = nextIdx hn i := by
    constructor
    · intro h; exact (shiftPerm.symm_apply_eq.mpr h.symm).symm
    · intro h; rw [h]; exact shiftPerm.apply_symm_apply i
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [Fin.sum_univ_two, Ms, Fin.isValue, ↓reduceIte, h10, Bool.false_eq_true,
    Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    circulantDiffL, Matrix.of_apply, S, permUnitary_apply, hshift_iff, Matrix.one_apply]
  split_ifs <;> norm_num

/-- General finite-`n` diagonal extraction unitary: given any unitary `U` on `ι_a × Fin n`
encoding a matrix `A`, extracts `Matrix.diagonal (fun i ↦ A i ⟨0, hn⟩)` exactly using a cyclic
modular subtraction unitary on `Fin n` (Lemma 14 analogue valid for every `n ≥ 1`). -/
private theorem exists_blockEncoding_diag_col0 {ι_a : Type*} [Fintype ι_a] [DecidableEq ι_a]
    {n : ℕ} (hn : 0 < n) (a₀ : ι_a) (U : Matrix.unitaryGroup (ι_a × Fin n) ℂ)
    {A : Matrix (Fin n) (Fin n) ℂ} (hU : IsExactBlockEncoding a₀ U A) :
    ∃ W : Matrix.unitaryGroup ((ι_a × Fin n) × Fin n) ℂ,
      IsExactBlockEncoding (a₀, ⟨0, hn⟩) W (Matrix.diagonal fun i : Fin n ↦ A i ⟨0, hn⟩) := by
  let subPerm : Equiv.Perm ((ι_a × Fin n) × Fin n) :=
    { toFun := fun p ↦ ((p.1.1, ⟨(p.1.2.val + n - p.2.val) % n, Nat.mod_lt _ hn⟩), p.2)
      invFun := fun q ↦ ((q.1.1, ⟨(q.1.2.val + q.2.val) % n, Nat.mod_lt _ hn⟩), q.2)
      left_inv := fun ⟨⟨a, c⟩, s⟩ ↦ by
        ext
        · rfl
        · dsimp
          have hc := c.isLt; have hs := s.isLt
          have h1 : ((c.val + n - s.val) % n + s.val) % n = (c.val + n) % n := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            congr 1; omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hc]
        · rfl
      right_inv := fun ⟨⟨a, c⟩, s⟩ ↦ by
        ext
        · rfl
        · dsimp
          have hc := c.isLt; have hs := s.isLt
          have h1 : ((c.val + s.val) % n + n - s.val) % n = c.val % n := by
            by_cases hlt : c.val + s.val < n
            · rw [Nat.mod_eq_of_lt hlt, show c.val + s.val + n - s.val = c.val + n by omega,
                Nat.add_mod_right]
            · have hmod : (c.val + s.val - n) % n = c.val + s.val - n :=
                Nat.mod_eq_of_lt (by omega)
              rw [show c.val + s.val = (c.val + s.val - n) + n by omega, Nat.add_mod_right,
                hmod, show c.val + s.val - n + n - s.val = c.val by omega]
          rw [h1, Nat.mod_eq_of_lt hc]
        · rfl }
  let W : Matrix.unitaryGroup ((ι_a × Fin n) × Fin n) ℂ :=
    permUnitary subPerm * unitaryKronecker U (1 : Matrix.unitaryGroup (Fin n) ℂ)
  refine ⟨W, isExactBlockEncoding_of_entry_eq fun i j ↦ ?_⟩
  simp only [W, Submonoid.coe_mul, Matrix.mul_apply, Fintype.sum_prod_type,
    permUnitary_apply, unitaryKronecker_apply, Submonoid.coe_one, Matrix.one_apply,
    Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single a₀]
    · rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single i]
        · have hsub : subPerm ((a₀, i), i) = ((a₀, ⟨0, hn⟩), i) := by
            ext
            · rfl
            · dsimp [subPerm]; rw [show i.val + n - i.val = n by omega, Nat.mod_self]
            · rfl
          simp [hsub, hU.entry_eq i ⟨0, hn⟩]
        · intro s _ hs; simp [hs]
        · intro h; exact absurd (Finset.mem_univ i) h
      · intro c _ hc
        exact Finset.sum_eq_zero fun s _ ↦ by
          by_cases hsi : s = i
          · subst hsi
            have hne : subPerm ((a₀, c), s) ≠ ((a₀, ⟨0, hn⟩), s) := by
              intro heq
              have hval := congr_arg (fun p : (ι_a × Fin n) × Fin n ↦ p.1.2.val) heq
              dsimp [subPerm] at hval
              have hc' := c.isLt; have hs' := s.isLt
              apply hc; ext
              by_cases hcs : s.val ≤ c.val
              · rw [show c.val + n - s.val = (c.val - s.val) + n by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)] at hval
                omega
              · rw [Nat.mod_eq_of_lt (by omega)] at hval
                omega
            simp [hne]
          · simp [hsi]
      · intro h; exact absurd (Finset.mem_univ i) h
    · intro a _ ha
      exact Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun s _ ↦ by
        have hne : subPerm ((a, c), s) ≠ ((a₀, ⟨0, hn⟩), i) := by
          intro heq
          exact ha (congr_arg (fun p : (ι_a × Fin n) × Fin n ↦ p.1.1) heq)
        simp [hne]
    · intro h; exact absurd (Finset.mem_univ a₀) h
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hsi : s = i
    · subst hsi; simp [hij]
    · have hne : subPerm ((a, c), s) ≠ ((a₀, ⟨0, hn⟩), i) := by
        intro heq; exact hsi (congr_arg Prod.snd heq)
      simp [hne]

/-- **Sharp positive repair of Lemma 3 (`lemma: constructingm1`) and Appendix B**:
Using the valid `(1/2) • circulantDiffL` block encoding instead of the norm-`> 1` unscaled `L`,
following Appendix B's pipeline (`ℳ₁ → ℳ₁ U_unif → ((1/2) L) ℳ₁ U_unif →` diagonal extraction)
produces an **exact** unitary block encoding of `(1 / (2 √n)) • ℳ₃` for EVERY `n ≥ 1`! -/
theorem exists_blockEncoding_half_sqrt_M3.{u} {ι_a : Type u} [Fintype ι_a] [DecidableEq ι_a]
    {n : ℕ} (hn : 0 < n) (a₀ : ι_a) (P : ℝ) (f : ℝ[X]) (x : Fin n → ℝ)
    (U1 : Matrix.unitaryGroup (ι_a × Fin n) ℂ)
    (hU1 : IsExactBlockEncoding a₀ U1 (matrixM1 P f x)) :
    ∃ (ι_b : Type u) (_ : Fintype ι_b) (_ : DecidableEq ι_b) (b₀ : ι_b)
      (W : Matrix.unitaryGroup (ι_b × Fin n) ℂ),
      IsExactBlockEncoding b₀ W
        (((1 / (2 * Real.sqrt (n : ℝ)) : ℝ) : ℂ) • matrixM3 hn P f x) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let unif : EuclideanSpace ℂ (Fin n) :=
    WithLp.toLp 2 fun _ ↦ (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ)
  have hunif : ‖unif‖ = 1 := by
    have hsq : ‖unif‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [unif, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow,
        Real.sq_sqrt hnpos.le]
      exact mul_inv_cancel₀ hnpos.ne'
    nlinarith [norm_nonneg unif]
  let Uunif : Matrix.unitaryGroup (Unit × Fin n) ℂ :=
    unitaryReindex (Equiv.punitProd (Fin n)) (statePrepUnitary ⟨0, hn⟩ unif hunif)
  have hUnif : IsExactBlockEncoding () Uunif (statePrepUnitary ⟨0, hn⟩ unif hunif).1 :=
    isExactBlockEncoding_self _
  obtain ⟨UL, hUL⟩ := exists_blockEncoding_half_circulantDiffL hn
  have hM1H := exists_blockEncoding_mul hU1 hUnif
  have hLM1H := exists_blockEncoding_mul hUL hM1H
  obtain ⟨W, hW⟩ := exists_blockEncoding_diag_col0 hn _ _ hLM1H
  refine ⟨_, inferInstance, inferInstance, (((⟨0, by decide⟩, ()), (a₀, ())), ⟨0, hn⟩), W, ?_⟩
  convert hW using 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.smul_apply, matrixM3, Matrix.diagonal_apply_eq, smul_eq_mul, Matrix.mul_apply,
      circulantDiffL, Matrix.of_apply, matrixM1, Matrix.diagonal_apply]
    have hsum :
        ∑ k : Fin n,
          (((1 / 2 : ℝ) : ℂ) * ((if k = nextIdx hn i then (1 : ℂ) else 0) - if i = k then 1 else 0))
            * (∑ l : Fin n,
                (if k = l then ((f.derivative.eval (x k) / P : ℝ) : ℂ) else 0) *
                  (statePrepUnitary ⟨0, hn⟩ unif hunif).1 l ⟨0, hn⟩) =
        ((1 / 2 : ℝ) : ℂ) *
          (((f.derivative.eval (x (nextIdx hn i)) / P : ℝ) : ℂ) * (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ)
            - ((f.derivative.eval (x i) / P : ℝ) : ℂ) * (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ)) := by
      have hinner : ∀ k : Fin n,
          ∑ l : Fin n, (if k = l then ((f.derivative.eval (x k) / P : ℝ) : ℂ) else 0) *
            (statePrepUnitary ⟨0, hn⟩ unif hunif).1 l ⟨0, hn⟩ =
          ((f.derivative.eval (x k) / P : ℝ) : ℂ) * (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) := by
        intro k
        rw [Finset.sum_eq_single k]
        · simp [statePrepUnitary_col, unif]
        · intro l _ hlk; simp [Ne.symm hlk]
        · intro h; exact absurd (Finset.mem_univ k) h
      simp_rw [hinner, mul_sub, sub_mul, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_eq_single (nextIdx hn i)]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    push_cast; ring
  · simp [matrixM3, hij]

/-- **Sharp positive repair of Section 2.2's first-derivative convexity test**:
Dropping the cyclic wrap-around entry on index `n - 1` yields `nonCyclicDiffMatrix P f x`, whose
diagonal entries are all `≥ 0` if and only if `f'` is non-decreasing across the sample grid
`x_0, ..., x_{n-1}`. -/
theorem nonCyclicDiffMatrix_nonneg_iff {n : ℕ} {P : ℝ} (hP : 0 < P)
    (f : ℝ[X]) (x : Fin n → ℝ) :
    (∀ i : Fin n, 0 ≤ (nonCyclicDiffMatrix P f x i i).re) ↔
      Monotone (fun i : Fin n ↦ f.derivative.eval (x i)) := by
  constructor
  · intro hnn i j hij
    have hstep : ∀ k : ℕ, ∀ hk : k + 1 < n,
        f.derivative.eval (x ⟨k, by omega⟩) ≤ f.derivative.eval (x ⟨k + 1, hk⟩) := by
      intro k hk
      have h := hnn ⟨k, by omega⟩
      simp only [nonCyclicDiffMatrix, Matrix.diagonal_apply_eq, hk, ↓reduceDIte,
        Complex.ofReal_re] at h
      have hnum : 0 ≤ f.derivative.eval (x ⟨k + 1, hk⟩) - f.derivative.eval (x ⟨k, by omega⟩) :=
        (div_nonneg_iff.mp h).elim (fun h1 ↦ h1.1) (fun h2 ↦ by linarith)
      linarith
    have hind : ∀ d : ℕ, ∀ hd : i.val + d < n,
        f.derivative.eval (x i) ≤ f.derivative.eval (x ⟨i.val + d, hd⟩) := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ m ih =>
        intro hd
        exact (ih (by omega)).trans (hstep (i.val + m) hd)
    have hle : i.val ≤ j.val := hij
    have hj_eq : j = ⟨i.val + (j.val - i.val), by omega⟩ := by
      ext; dsimp; omega
    rw [hj_eq]
    exact hind (j.val - i.val) (by omega)
  · intro hmono i
    simp only [nonCyclicDiffMatrix, Matrix.diagonal_apply_eq]
    split_ifs with h
    · simp only [Complex.ofReal_re]
      exact div_nonneg (sub_nonneg.mpr (hmono (show i ≤ ⟨i.val + 1, h⟩ by simp [Fin.le_def]))) hP.le
    · simp

/-! ### Section 2.3, Lemma 4, & Appendix C (`main.tex:180-196, 389-402`) -/

/-- **Lemma 4** (`lemma: detaillambdax`, `main.tex:184-187`) — exact factor-1 construction:
Given an exact block encoding `U_X` of `diag(x)` and a state-preparation unitary `U_λ` preparing
`∑_i √λ_i |i⟩` (`λ_i ≥ 0`), the explicit unitary `((I_a ⊗ U_λᴴ) U_X (I_a ⊗ U_λ)) ⊗ σ_z`
(reindexed to ancilla `ι_a × ι_s`, 1-qubit system `Bool`) is an exact block encoding of
`(∑_i λ_i x_i) (|0⟩⟨0| - |1⟩⟨1|)` with exact factor `1` and a single use of `U_X`, `U_λ`, `U_λᴴ`. -/
theorem lemma_detaillambdax {ι_a ι_s : Type*} [Fintype ι_a] [Fintype ι_s]
    [DecidableEq ι_a] [DecidableEq ι_s] (a₀ : ι_a) (s₀ : ι_s)
    (x lam : ι_s → ℝ) (hlam_nn : ∀ i, 0 ≤ lam i)
    (UX : Matrix.unitaryGroup (ι_a × ι_s) ℂ)
    (hUX : IsExactBlockEncoding a₀ UX (sampleDiagMatrix x))
    (Ulam : Matrix.unitaryGroup ι_s ℂ)
    (hUlam : ∀ i, Ulam.1 i s₀ = (Real.sqrt (lam i) : ℂ)) :
    let Uconj : Matrix.unitaryGroup (ι_a × ι_s) ℂ :=
      unitaryKronecker (1 : Matrix.unitaryGroup ι_a ℂ) (star Ulam) * UX *
        unitaryKronecker (1 : Matrix.unitaryGroup ι_a ℂ) Ulam
    let W : Matrix.unitaryGroup ((ι_a × ι_s) × Bool) ℂ :=
      unitaryKronecker Uconj
        ⟨Cslib.Quantum.pauliZ, Cslib.Quantum.pauliZ_mem_unitaryGroup⟩
    IsExactBlockEncoding (a₀, s₀) W
      (((∑ i : ι_s, lam i * x i : ℝ) : ℂ) • Cslib.Quantum.pauliZ) := by
  intro Uconj W
  have hscalar : Uconj.1 (a₀, s₀) (a₀, s₀) = ((∑ i : ι_s, lam i * x i : ℝ) : ℂ) := by
    simp only [Uconj, Submonoid.coe_mul, Unitary.coe_star, Matrix.mul_apply, Fintype.sum_prod_type,
      unitaryKronecker_apply, Submonoid.coe_one, Matrix.one_apply, Matrix.star_apply]
    rw [Finset.sum_eq_single a₀]
    · simp only [↓reduceIte, one_mul, Complex.ofReal_sum, Complex.ofReal_mul]
      have hmid : ∀ j : ι_s,
          ∑ a : ι_a, ∑ k : ι_s,
            ((if a₀ = a then (1 : ℂ) else 0) * star (Ulam.1 k s₀)) * UX.1 (a, k) (a₀, j) =
          star (Ulam.1 j s₀) * (x j : ℂ) := by
        intro j
        rw [Finset.sum_eq_single a₀]
        · simp only [↓reduceIte, one_mul]
          rw [Finset.sum_eq_single j]
          · rw [hUX.entry_eq j j]; simp [sampleDiagMatrix]
          · intro k _ hkj
            rw [hUX.entry_eq k j]; simp [sampleDiagMatrix, hkj]
          · intro h; exact absurd (Finset.mem_univ j) h
        · intro a _ ha
          exact Finset.sum_eq_zero fun k _ ↦ by simp [Ne.symm ha]
        · intro h; exact absurd (Finset.mem_univ a₀) h
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hmid j, hUlam j, Complex.star_def, Complex.conj_ofReal]
      have hsq : ((Real.sqrt (lam j) : ℝ) : ℂ) * ((Real.sqrt (lam j) : ℝ) : ℂ) = (lam j : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam_nn j)]
      calc
        ((Real.sqrt (lam j) : ℝ) : ℂ) * (x j : ℂ) * ((Real.sqrt (lam j) : ℝ) : ℂ)
            = (((Real.sqrt (lam j) : ℝ) : ℂ) * ((Real.sqrt (lam j) : ℝ) : ℂ)) * (x j : ℂ) := by
              ring
        _ = (lam j : ℂ) * (x j : ℂ) := by rw [hsq]
    · intro a _ ha
      exact Finset.sum_eq_zero fun j _ ↦ by simp [ha]
    · intro h; exact absurd (Finset.mem_univ a₀) h
  exact isExactBlockEncoding_of_entry_eq fun b c ↦ by
    simp only [W, unitaryKronecker_apply, hscalar, Matrix.smul_apply, smul_eq_mul]

/-- **Appendix C density-matrix inner-product construction** (`sec: detaillambdax`,
`main.tex:389-402`): faithfully follows the circuit in Appendix C (Hadamard + controlled `U₁, U₂`
+ Hadamard + CNOT → partial trace `ρ = (1/2)(1 + Re⟨Φ₁, Φ₂⟩)|0⟩⟨0| + (1/2)(1 - Re⟨Φ₁, Φ₂⟩)|1⟩⟨1|`
→ Lemma 6 + Lemma 11 + Lemma 10) to produce an exact block encoding of
`((1/4) Re⟨Φ₁, Φ₂⟩) (|0⟩⟨0| - |1⟩⟨1|)` (`main.tex:396`). -/
theorem appendixC_densityMatrix_blockEncoding.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
    (b₀ : ι) (U₁ U₂ : Matrix.unitaryGroup ι ℂ) :
    let Φ₁ : EuclideanSpace ℂ ι :=
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U₁.1 (Cslib.Quantum.ket b₀)
    let Φ₂ : EuclideanSpace ℂ ι :=
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U₂.1 (Cslib.Quantum.ket b₀)
    ∃ (ι_a : Type u) (_ : Fintype ι_a) (_ : DecidableEq ι_a) (a₀ : ι_a)
      (W : Matrix.unitaryGroup (ι_a × Bool) ℂ),
      IsExactBlockEncoding a₀ W
        ((((inner ℂ Φ₁ Φ₂).re / 4 : ℝ) : ℂ) • Cslib.Quantum.pauliZ) := by
  intro Φ₁ Φ₂
  -- Build the Appendix C state-preparation unitary on `(Bool × ι) × Bool` (system qubit on right)
  let Hmat : Matrix.unitaryGroup Bool ℂ :=
    ⟨Cslib.Quantum.Gate.hadamardMatrix, Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup⟩
  let H_mid : Matrix.unitaryGroup ((Bool × ι) × Bool) ℂ :=
    unitaryReindex (Equiv.prodAssoc Bool ι Bool)
      (unitaryKronecker Hmat (1 : Matrix.unitaryGroup (ι × Bool) ℂ))
  let ctrlU : Matrix.unitaryGroup ((Bool × ι) × Bool) ℂ :=
    unitaryKronecker (selectUnitary fun c : Bool ↦ if c = false then U₁ else U₂)
      (1 : Matrix.unitaryGroup Bool ℂ)
  let cnot12 : Matrix.unitaryGroup ((Bool × ι) × Bool) ℂ :=
    permUnitary
      { toFun := fun p ↦ (p.1, p.2 ^^ p.1.1)
        invFun := fun p ↦ (p.1, p.2 ^^ p.1.1)
        left_inv := fun ⟨⟨c, i⟩, a⟩ ↦ by cases c <;> cases a <;> rfl
        right_inv := fun ⟨⟨c, i⟩, a⟩ ↦ by cases c <;> cases a <;> rfl }
  let Uprep : Matrix.unitaryGroup ((Bool × ι) × Bool) ℂ := cnot12 * H_mid * ctrlU * H_mid
  -- Evaluate the prepared state `Uprep |(false, b₀), false⟩`
  have hUprep_col : ∀ (c : Bool) (i : ι) (a : Bool),
      Uprep.1 ((c, i), a) ((false, b₀), false) =
        if a = c then
          ((1 / 2 : ℝ) : ℂ) * (if c = false then Φ₁.ofLp i + Φ₂.ofLp i else Φ₁.ofLp i - Φ₂.ofLp i)
        else 0 := by
    intro c i a
    have h2 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
      rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hΦ1 : ∀ k, U₁.1 k b₀ = Φ₁.ofLp k := fun k ↦ by
      simp [Φ₁, Cslib.Quantum.toEuclideanCLM_ket]
    have hΦ2 : ∀ k, U₂.1 k b₀ = Φ₂.ofLp k := fun k ↦ by
      simp [Φ₂, Cslib.Quantum.toEuclideanCLM_ket]
    simp only [Uprep, Submonoid.coe_mul, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      cnot12, permUnitary_apply, H_mid, unitaryReindex_apply, Equiv.prodAssoc_apply,
      unitaryKronecker_apply, Hmat, Cslib.Quantum.Gate.hadamardMatrix,
      Submonoid.coe_one, Matrix.one_apply, ctrlU, selectUnitary_apply, Prod.mk.injEq]
    cases c <;> cases a <;> simp [Finset.sum_ite_eq', hΦ1, hΦ2]
    · linear_combination (Φ₁.ofLp i + Φ₂.ofLp i) * h2
    · linear_combination (Φ₁.ofLp i - Φ₂.ofLp i) * h2
  -- Compute reduced density matrix `ρ = Tr_{Bool × ι} |Ψ⟩⟨Ψ|`
  let Ψ : EuclideanSpace ℂ ((Bool × ι) × Bool) :=
    Matrix.toEuclideanCLM (n := (Bool × ι) × Bool) (𝕜 := ℂ) Uprep.1
      (Cslib.Quantum.ket ((false, b₀), false))
  let ρ : Matrix Bool Bool ℂ := Cslib.Quantum.partialTraceLeft (Cslib.Quantum.pureState Ψ)
  have hnorm1 : ∑ i : ι, Φ₁.ofLp i * star (Φ₁.ofLp i) = 1 := by
    have hsq : ‖Φ₁‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hcol := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff'.mp U₁.2) b₀) b₀
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at hcol
      have hre := congr_arg Complex.re hcol
      simp only [Complex.re_sum, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re, Complex.one_re] at hre
      simpa [Φ₁, Cslib.Quantum.toEuclideanCLM_ket] using hre
    have hsum : ∑ i : ι, Φ₁.ofLp i * star (Φ₁.ofLp i) = ((∑ i : ι, ‖Φ₁.ofLp i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sum, Complex.ofReal_pow]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm, Complex.star_def, Complex.conj_mul']
    rw [hsum, ← EuclideanSpace.norm_sq_eq Φ₁, hsq, Complex.ofReal_one]
  have hnorm2 : ∑ i : ι, Φ₂.ofLp i * star (Φ₂.ofLp i) = 1 := by
    have hsq : ‖Φ₂‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hcol := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff'.mp U₂.2) b₀) b₀
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at hcol
      have hre := congr_arg Complex.re hcol
      simp only [Complex.re_sum, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re, Complex.one_re] at hre
      simpa [Φ₂, Cslib.Quantum.toEuclideanCLM_ket] using hre
    have hsum : ∑ i : ι, Φ₂.ofLp i * star (Φ₂.ofLp i) = ((∑ i : ι, ‖Φ₂.ofLp i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sum, Complex.ofReal_pow]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm, Complex.star_def, Complex.conj_mul']
    rw [hsum, ← EuclideanSpace.norm_sq_eq Φ₂, hsq, Complex.ofReal_one]
  have hcross : ∑ i : ι, (Φ₁.ofLp i * star (Φ₂.ofLp i) + Φ₂.ofLp i * star (Φ₁.ofLp i)) =
      ((2 * (inner ℂ Φ₁ Φ₂).re : ℝ) : ℂ) := by
    have hin : inner ℂ Φ₁ Φ₂ = ∑ i : ι, star (Φ₁.ofLp i) * Φ₂.ofLp i := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hconj : star (inner ℂ Φ₁ Φ₂) = ∑ i : ι, Φ₁.ofLp i * star (Φ₂.ofLp i) := by
      rw [hin, star_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by simp [star_mul', mul_comm]
    have hadd := Complex.add_conj (inner ℂ Φ₁ Φ₂)
    rw [← Complex.star_def, hconj] at hadd
    conv_lhs at hadd => rw [hin]
    rw [Finset.sum_add_distrib]
    have hswap : ∑ i : ι, Φ₂.ofLp i * star (Φ₁.ofLp i) =
        ∑ i : ι, star (Φ₁.ofLp i) * Φ₂.ofLp i :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hswap, add_comm, hadd]
  have hρ : ρ = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) +
      (((inner ℂ Φ₁ Φ₂).re / 2 : ℝ) : ℂ) • Cslib.Quantum.pauliZ := by
    ext a b
    simp only [ρ, Cslib.Quantum.partialTraceLeft_apply, Cslib.Quantum.pureState_apply,
      Fintype.sum_prod_type, Fintype.sum_bool, Ψ, Cslib.Quantum.toEuclideanCLM_ket,
      hUprep_col, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Cslib.Quantum.pauliZ_apply, smul_eq_mul]
    cases a <;> cases b
    · simp only [↓reduceIte, Bool.false_eq_true, star_zero, mul_zero, Finset.sum_const_zero]
      have hfac : ∑ i : ι,
          ((1 / 2 : ℝ) : ℂ) * (Φ₁.ofLp i + Φ₂.ofLp i) *
            star (((1 / 2 : ℝ) : ℂ) * (Φ₁.ofLp i + Φ₂.ofLp i)) =
          ((1 / 4 : ℝ) : ℂ) *
            ((∑ i : ι, Φ₁.ofLp i * star (Φ₁.ofLp i)) + (∑ i : ι, Φ₂.ofLp i * star (Φ₂.ofLp i)) +
             ∑ i : ι, (Φ₁.ofLp i * star (Φ₂.ofLp i) + Φ₂.ofLp i * star (Φ₁.ofLp i))) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [star_mul', star_add, Complex.star_def, Complex.conj_ofReal]
        push_cast; ring
      rw [hfac, hnorm1, hnorm2, hcross]; push_cast; ring
    · simp
    · simp
    · simp only [↓reduceIte, Bool.true_eq_false, star_zero, mul_zero, Finset.sum_const_zero]
      have hfac : ∑ i : ι,
          ((1 / 2 : ℝ) : ℂ) * (Φ₁.ofLp i - Φ₂.ofLp i) *
            star (((1 / 2 : ℝ) : ℂ) * (Φ₁.ofLp i - Φ₂.ofLp i)) =
          ((1 / 4 : ℝ) : ℂ) *
            ((∑ i : ι, Φ₁.ofLp i * star (Φ₁.ofLp i)) + (∑ i : ι, Φ₂.ofLp i * star (Φ₂.ofLp i)) -
             ∑ i : ι, (Φ₁.ofLp i * star (Φ₂.ofLp i) + Φ₂.ofLp i * star (Φ₁.ofLp i))) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [star_mul', star_sub, Complex.star_def, Complex.conj_ofReal]
        push_cast; ring
      rw [hfac, hnorm1, hnorm2, hcross]; push_cast; ring
  -- Lemma 6 block-encodes `ρ`, Lemma 11 block-encodes `(1/2) I`, Lemma 10 forms `(1/2)(ρ - (1/2)I)`
  have hBE_ρ := exists_blockEncoding_densityMatrix (false, b₀) false Uprep
  have hBE_ρ' : IsExactBlockEncoding ((false, b₀), false)
      (star (unitaryKronecker Uprep (1 : Matrix.unitaryGroup Bool ℂ)) *
        unitaryReindex (Equiv.prodAssoc (Bool × ι) Bool Bool)
          (unitaryKronecker (1 : Matrix.unitaryGroup (Bool × ι) ℂ) (swapUnitary Bool)) *
        unitaryKronecker Uprep (1 : Matrix.unitaryGroup Bool ℂ)) ρ := hBE_ρ
  have hBE_ρ_pad := isExactBlockEncoding_pad_ancilla false hBE_ρ'
  let ι_c := Bool × ((Bool × ι) × Bool)
  let c₀ : ι_c := (false, ((false, b₀), false))
  let U1_enc : Matrix.unitaryGroup (ι_c × Bool) ℂ :=
    unitaryReindex (Equiv.prodAssoc Bool ((Bool × ι) × Bool) Bool)
      (unitaryKronecker (1 : Matrix.unitaryGroup Bool ℂ)
        (star (unitaryKronecker Uprep (1 : Matrix.unitaryGroup Bool ℂ)) *
          unitaryReindex (Equiv.prodAssoc (Bool × ι) Bool Bool)
            (unitaryKronecker (1 : Matrix.unitaryGroup (Bool × ι) ℂ) (swapUnitary Bool)) *
          unitaryKronecker Uprep (1 : Matrix.unitaryGroup Bool ℂ)))
  have hBE_halfI_clean : IsExactBlockEncoding c₀
      (unitaryReindex (Equiv.prodAssoc Bool ((Bool × ι) × Bool) Bool)
        (unitaryKronecker (ryGate (2 * Real.arccos (1 / 2)))
          (unitaryKronecker (1 : Matrix.unitaryGroup ((Bool × ι) × Bool) ℂ)
            (1 : Matrix.unitaryGroup Bool ℂ))))
      (((1 / 2 : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ)) := by
    have h1 : IsExactBlockEncoding ((false, b₀), false)
        (unitaryKronecker (1 : Matrix.unitaryGroup ((Bool × ι) × Bool) ℂ)
          (1 : Matrix.unitaryGroup Bool ℂ)) (1 : Matrix Bool Bool ℂ) :=
      isExactBlockEncoding_of_entry_eq fun x y ↦ by
        simp [unitaryKronecker_apply, Matrix.one_apply]
    have h2 := exists_blockEncoding_scale h1 (by norm_num : (1 : ℝ) ≤ 2)
    convert h2 using 1
    norm_num
  let Us : Fin 2 → Matrix.unitaryGroup (ι_c × Bool) ℂ :=
    fun k ↦ if k = 0 then U1_enc
      else unitaryReindex (Equiv.prodAssoc Bool ((Bool × ι) × Bool) Bool)
        (unitaryKronecker (ryGate (2 * Real.arccos (1 / 2)))
          (unitaryKronecker (1 : Matrix.unitaryGroup ((Bool × ι) × Bool) ℂ)
            (1 : Matrix.unitaryGroup Bool ℂ)))
  let Ms : Fin 2 → Matrix Bool Bool ℂ :=
    fun k ↦ if k = 0 then ρ else ((1 / 2 : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ)
  have hUs : ∀ k : Fin 2, IsExactBlockEncoding c₀ (Us k) (Ms k) := by
    intro k; fin_cases k
    · exact hBE_ρ_pad
    · exact hBE_halfI_clean
  obtain ⟨W, hW⟩ := exists_blockEncoding_lcu_signs (by decide : 0 < 2) c₀ Us Ms hUs
    (fun k ↦ if k = 0 then true else false)
  refine ⟨_, inferInstance, inferInstance, (⟨0, by decide⟩, c₀), W, ?_⟩
  convert hW using 1
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [Fin.sum_univ_two, Ms, Fin.isValue, ↓reduceIte, h10, one_smul, hρ]
  ext a b
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Cslib.Quantum.pauliZ_apply,
    smul_eq_mul]
  cases a <;> cases b <;> (push_cast; ring)

/-- **Sign discrepancy at `main.tex:188`**: applying a polynomial `f` via Lemma 1 to
`s • pauliZ = diag(s, -s)` yields `diag(f(s), f(-s))`, NOT `diag(f(s), -f(s))` unless `f` is odd;
explicitly refuted on the standing witness `f(x) = (1/2) x²` at `s = 1/2`. -/
theorem refute_sec23_qsvt_sign_claim :
    let s : ℝ := 1 / 2
    Matrix.diagonal
      (fun b : Bool ↦ ((quadraticWitnessPoly.eval (if b = false then s else -s) : ℝ) : ℂ)) ≠
      ((quadraticWitnessPoly.eval s : ℝ) : ℂ) • Cslib.Quantum.pauliZ := by
  intro s h
  have h11 := congr_fun (congr_fun h true) true
  simp only [Matrix.diagonal_apply_eq, Bool.true_eq_false, ↓reduceIte,
    quadraticWitnessPoly_eval, Matrix.smul_apply, Cslib.Quantum.pauliZ_apply, smul_eq_mul, s] at h11
  have hre := congr_arg Complex.re h11
  norm_num at hre

/-- **Positive amplitude extraction for Section 2.3 (`main.tex:188-192`)**:
Despite the sign discrepancy in the `|1⟩⟨1|` block for non-odd polynomials, applying Lemma 1 to
`s • pauliZ` (`|s| ≤ 1`) produces an exact block encoding of `diag(f(s), f(-s))` whose action on
`|a₀⟩ ⊗ |0⟩` IS `|a₀⟩ ⊗ f(s)|0⟩ + |Garbage⟩` with orthogonal garbage (`main.tex:190`). -/
theorem sec23_jensen_amplitude_extract {ι_a : Type*} [Fintype ι_a] [DecidableEq ι_a]
    (a₀ : ι_a) {s : ℝ} (U : Matrix.unitaryGroup (ι_a × Bool) ℂ)
    (hU : IsExactBlockEncoding a₀ U ((s : ℂ) • Cslib.Quantum.pauliZ))
    (f : ℝ[X]) (hf : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |f.eval t| ≤ 1 / 2) :
    ∃ (Uf : Matrix.unitaryGroup ((Bool × Bool × ι_a) × Bool) ℂ)
      (garbage : EuclideanSpace ℂ ((Bool × Bool × ι_a) × Bool)),
      (∀ b, garbage.ofLp ((false, false, a₀), b) = 0) ∧
      Matrix.toEuclideanCLM (n := (Bool × Bool × ι_a) × Bool) (𝕜 := ℂ) Uf.1
        (Cslib.Quantum.ket ((false, false, a₀), false)) =
        ((f.eval s : ℝ) : ℂ) • Cslib.Quantum.ket ((false, false, a₀), false) + garbage ∧
      inner ℂ (((f.eval s : ℝ) : ℂ) • Cslib.Quantum.ket ((false, false, a₀), false))
        garbage = 0 := by
  let x : Bool → ℝ := fun b ↦ if b = false then s else -s
  have hUdiag : IsExactBlockEncoding a₀ U (Matrix.diagonal fun b ↦ (x b : ℂ)) := by
    convert hU using 1
    ext b c
    cases b <;> cases c <;> simp [x, Cslib.Quantum.pauliZ_apply]
  obtain ⟨Uf, hUf⟩ := lemma_theorem56_diagonal a₀ x U hUdiag f hf
  obtain ⟨garbage, hgarb0, hact, horth⟩ :=
    isExactBlockEncoding_action_orthogonal hUf (Cslib.Quantum.ket false)
  refine ⟨Uf, garbage, hgarb0, ?_, ?_⟩
  · have hinit : (WithLp.toLp 2 fun p : (Bool × Bool × ι_a) × Bool ↦
        if p.1 = (false, false, a₀) then (Cslib.Quantum.ket false).ofLp p.2 else 0) =
        Cslib.Quantum.ket ((false, false, a₀), false) := by
      ext ⟨a, b⟩
      by_cases ha : a = (false, false, a₀) <;> by_cases hb : b = false <;>
        simp [Cslib.Quantum.ket_apply, ha, hb]
    have hsig : (WithLp.toLp 2 fun p : (Bool × Bool × ι_a) × Bool ↦
        if p.1 = (false, false, a₀) then
          (Matrix.diagonal (fun b ↦ ((f.eval (x b) : ℝ) : ℂ)) *ᵥ
            (Cslib.Quantum.ket false).ofLp) p.2
        else 0) =
        ((f.eval s : ℝ) : ℂ) • Cslib.Quantum.ket ((false, false, a₀), false) := by
      ext ⟨a, b⟩
      by_cases ha : a = (false, false, a₀) <;> by_cases hb : b = false <;>
        simp [Cslib.Quantum.ket_apply, Matrix.mulVec_diagonal, x, ha, hb]
    rw [hinit, hsig] at hact
    exact hact
  · have hsig : (WithLp.toLp 2 fun p : (Bool × Bool × ι_a) × Bool ↦
        if p.1 = (false, false, a₀) then
          (Matrix.diagonal (fun b ↦ ((f.eval (x b) : ℝ) : ℂ)) *ᵥ
            (Cslib.Quantum.ket false).ofLp) p.2
        else 0) =
        ((f.eval s : ℝ) : ℂ) • Cslib.Quantum.ket ((false, false, a₀), false) := by
      ext ⟨a, b⟩
      by_cases ha : a = (false, false, a₀) <;> by_cases hb : b = false <;>
        simp [Cslib.Quantum.ket_apply, Matrix.mulVec_diagonal, x, ha, hb]
    rwa [hsig] at horth

/-- Univariate Jensen's inequality on `[-1/2, 1/2]` (`main.tex:181`). -/
theorem univariate_jensen_of_convexOn {ι : Type*} [Fintype ι] (f : ℝ[X])
    (hconv : ConvexOn ℝ (Set.Icc (-1 / 2 : ℝ) (1 / 2)) f.eval)
    (x lam : ι → ℝ) (hx : ∀ i, x i ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2))
    (hlam0 : ∀ i, 0 ≤ lam i) (hlam1 : ∑ i : ι, lam i = 1) :
    f.eval (∑ i : ι, lam i * x i) ≤ ∑ i : ι, lam i * f.eval (x i) := by
  simpa [smul_eq_mul] using
    hconv.map_sum_le (t := Finset.univ) (fun i _ ↦ hlam0 i) hlam1 (fun i _ ↦ hx i)

/-! ### Section 4: Testing Monotonicity (`main.tex:220-226`) -/

/-- Section 4 (`main.tex:224-226`): exact block encoding of `(1/2)(I - ℳ₁)` for testing
monotonically increasing polynomials. -/
theorem exists_blockEncoding_shifted_M1_inc {ι_a ι_s : Type*} [Fintype ι_a] [Fintype ι_s]
    [DecidableEq ι_a] [DecidableEq ι_s] (a₀ : ι_a) (P : ℝ) (f : ℝ[X]) (x : ι_s → ℝ)
    (U1 : Matrix.unitaryGroup (ι_a × ι_s) ℂ)
    (hU1 : IsExactBlockEncoding a₀ U1 (matrixM1 P f x)) :
    ∃ V : Matrix.unitaryGroup ((Fin 2 × ι_a) × ι_s) ℂ,
      IsExactBlockEncoding (⟨0, by decide⟩, a₀) V
        (((1 / 2 : ℝ) : ℂ) • ((1 : Matrix ι_s ι_s ℂ) - matrixM1 P f x)) := by
  obtain ⟨V, hV⟩ := exists_blockEncoding_half_one_sub_or_add a₀ U1 (matrixM1 P f x) hU1 false
  refine ⟨V, ?_⟩
  convert hV using 1
  ext i j; simp [sub_eq_add_neg]

/-- Section 4 (`main.tex:226`): exact block encoding of `(1/2)(I + ℳ₁)` for testing monotonically
decreasing polynomials. -/
theorem exists_blockEncoding_shifted_M1_dec {ι_a ι_s : Type*} [Fintype ι_a] [Fintype ι_s]
    [DecidableEq ι_a] [DecidableEq ι_s] (a₀ : ι_a) (P : ℝ) (f : ℝ[X]) (x : ι_s → ℝ)
    (U1 : Matrix.unitaryGroup (ι_a × ι_s) ℂ)
    (hU1 : IsExactBlockEncoding a₀ U1 (matrixM1 P f x)) :
    ∃ V : Matrix.unitaryGroup ((Fin 2 × ι_a) × ι_s) ℂ,
      IsExactBlockEncoding (⟨0, by decide⟩, a₀) V
        (((1 / 2 : ℝ) : ℂ) • ((1 : Matrix ι_s ι_s ℂ) + matrixM1 P f x)) := by
  obtain ⟨V, hV⟩ := exists_blockEncoding_half_one_sub_or_add a₀ U1 (matrixM1 P f x) hU1 true
  refine ⟨V, ?_⟩
  convert hV using 1
  ext i j; simp

/-- Section 4 (`main.tex:226`): PSD property and spectral threshold equivalences for
`(1/2)(I - ℳ₁)` (increasing test) and `(1/2)(I + ℳ₁)` (decreasing test). -/
theorem shifted_M1_spectral_criteria {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : ℝ} (hP : 0 < P) (f : ℝ[X]) (x : ι → ℝ)
    (hb : ∀ i, |f.derivative.eval (x i)| ≤ P) :
    (((1 / 2 : ℝ) : ℂ) • ((1 : Matrix ι ι ℂ) - matrixM1 P f x)).PosSemidef ∧
    (((1 / 2 : ℝ) : ℂ) • ((1 : Matrix ι ι ℂ) + matrixM1 P f x)).PosSemidef ∧
    (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (1 - f.derivative.eval (x i) / P) / 2) ≤ 1 / 2
      ↔ ∀ i : ι, 0 ≤ f.derivative.eval (x i)) ∧
    (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (1 + f.derivative.eval (x i) / P) / 2) ≤ 1 / 2
      ↔ ∀ i : ι, f.derivative.eval (x i) ≤ 0) := by
  have heig : ∀ i, |f.derivative.eval (x i) / P| ≤ 1 := fun i ↦ by
    rw [abs_div, abs_of_pos hP, div_le_one hP]; exact hb i
  have hdiag_sub : ((1 / 2 : ℝ) : ℂ) • ((1 : Matrix ι ι ℂ) - matrixM1 P f x) =
      Matrix.diagonal fun i ↦ (((1 - f.derivative.eval (x i) / P) / 2 : ℝ) : ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq, matrixM1,
        Matrix.diagonal_apply_eq, smul_eq_mul]
      push_cast; ring
    · simp [matrixM1, hij]
  have hdiag_add : ((1 / 2 : ℝ) : ℂ) • ((1 : Matrix ι ι ℂ) + matrixM1 P f x) =
      Matrix.diagonal fun i ↦ (((1 + f.derivative.eval (x i) / P) / 2 : ℝ) : ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq, matrixM1,
        Matrix.diagonal_apply_eq, smul_eq_mul]
      push_cast; ring
    · simp [matrixM1, hij]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hdiag_sub]
    exact diagonal_real_posSemidef _ fun i ↦ by linarith [(abs_le.mp (heig i)).2]
  · rw [hdiag_add]
    exact diagonal_real_posSemidef _ fun i ↦ by linarith [(abs_le.mp (heig i)).1]
  · constructor
    · intro hle i
      have hi := (Finset.le_sup' (f := fun j ↦ (1 - f.derivative.eval (x j) / P) / 2)
        (Finset.mem_univ i)).trans hle
      have hdiv : 0 ≤ f.derivative.eval (x i) / P := by linarith
      exact (div_nonneg_iff.mp hdiv).elim (fun h ↦ h.1) (fun h ↦ by linarith)
    · intro hnn
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      have hdiv : 0 ≤ f.derivative.eval (x i) / P := div_nonneg (hnn i) hP.le
      linarith
  · constructor
    · intro hle i
      have hi := (Finset.le_sup' (f := fun j ↦ (1 + f.derivative.eval (x j) / P) / 2)
        (Finset.mem_univ i)).trans hle
      have hdiv : f.derivative.eval (x i) / P ≤ 0 := by linarith
      have : f.derivative.eval (x i) ≤ 0 := by
        have hmul := mul_le_mul_of_nonneg_right hdiv hP.le
        rwa [div_mul_cancel₀ _ hP.ne', zero_mul] at hmul
      exact this
    · intro hnp
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      have hdiv : f.derivative.eval (x i) / P ≤ 0 := div_nonpos_of_nonpos_of_nonneg (hnp i) hP.le
      linarith

/-- First-derivative increasing monotonicity test on `[-1/2, 1/2]` (`main.tex:222`). -/
theorem poly_monotoneOn_of_deriv_nonneg (f : ℝ[X])
    (hf' : ∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), 0 ≤ f.derivative.eval x) :
    MonotoneOn f.eval (Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
  monotoneOn_of_deriv_nonneg (convex_Icc (-1 / 2) (1 / 2))
    f.continuous.continuousOn
    (fun x _ ↦ (Polynomial.hasDerivAt f x).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      rw [(Polynomial.hasDerivAt f x).deriv]
      exact hf' x (interior_subset hx))

/-- First-derivative decreasing monotonicity test on `[-1/2, 1/2]` (`main.tex:226`). -/
theorem poly_antitoneOn_of_deriv_nonpos (f : ℝ[X])
    (hf' : ∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), f.derivative.eval x ≤ 0) :
    AntitoneOn f.eval (Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
  antitoneOn_of_deriv_nonpos (convex_Icc (-1 / 2) (1 / 2))
    f.continuous.continuousOn
    (fun x _ ↦ (Polynomial.hasDerivAt f x).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      rw [(Polynomial.hasDerivAt f x).deriv]
      exact hf' x (interior_subset hx))

end Papers.arxiv_2503_18696
