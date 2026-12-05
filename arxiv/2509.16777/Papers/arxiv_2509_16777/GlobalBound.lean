module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seonggeun Park, "Explicit Quantum Circuits
   for Simulating Linear Differential Equations via Dilation", arXiv:2509.16777,
   https://arxiv.org/abs/2509.16777. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2509_16777.ContinuousDilation
public import Papers.arxiv_2509_16777.Discretization
public import Papers.arxiv_2509_16777.ErrorAnalysis
public import Papers.arxiv_2509_16777.ScalarGlobalBound
public import TauCeti.Analysis.ODE.DysonSeries
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Dilation Error Bound: Scalar and Simultaneously Diagonalizable Cases (Theorem 4)

Formalization of Theorem 4 (`thm:main`, `eq:final-topline`–`eq:main-bound`) of Seonggeun Park,
*Explicit Quantum Circuits for Simulating Linear Differential Equations via Dilation*
(`arXiv:2509.16777`, `main.tex:420-464`) for scalar dissipation `K(t) = -κ(t) I` with arbitrary
time-dependent Hermitian `H(t)` and for simultaneously diagonalizable Hermitian `H(t)` and
`K(t) ⪯ 0`.

## Main results

* `Papers.arxiv_2509_16777.thm_main_scalar_dissipation`: Theorem 4 (`eq:final-topline`–
  `eq:main-bound`) for arbitrary continuous time-dependent Hermitian `H(t)` and `K(t) = -κ(t) I`.
* `Papers.arxiv_2509_16777.thm_main_simultaneous_eigenbasis`: Theorem 4 (`eq:main-bound`) for
  simultaneously diagonalizable continuous Hermitian `H(t)` and `K(t) ⪯ 0`.
-/

public section

open Matrix
open scoped BigOperators Kronecker Matrix.Norms.L2Operator

namespace Papers.arxiv_2509_16777

section MainTheorem

private lemma dysonSeriesLeft_scalar_dissipation {M : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (θ : ℝ) {κ : ℝ → ℝ} (hκ : Continuous κ)
    {H : ℝ → Matrix n n ℂ} (hH : Continuous H) (t : ℝ) :
    TauCeti.dysonSeriesLeft
        (fun s ↦ dilatedEvolutionGen (θ • opFh M) (H s) (-(κ s : ℂ) • (1 : Matrix n n ℂ))) t =
      NormedSpace.exp ((-(θ * ∫ τ in (0 : ℝ)..t, κ τ)) • opFh M) ⊗ₖ
        TauCeti.dysonSeriesLeft (fun s ↦ (-Complex.I) • H s) t := by
  have hK : Continuous (fun s ↦ -(κ s : ℂ) • (1 : Matrix n n ℂ)) :=
    (Complex.continuous_ofReal.comp hκ).neg.smul continuous_const
  have hG : Continuous
      (fun s ↦ dilatedEvolutionGen (θ • opFh M) (H s) (-(κ s : ℂ) • (1 : Matrix n n ℂ))) :=
    continuous_dilatedGen_local (θ • opFh M) hH hK
  have hH' : Continuous (fun s ↦ (-Complex.I) • H s) := hH.const_smul (-Complex.I)
  set E : ℝ → Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
    fun s ↦ NormedSpace.exp ((-(θ * ∫ τ in (0 : ℝ)..s, κ τ)) • opFh M)
  set V : ℝ → Matrix n n ℂ := fun s ↦ TauCeti.dysonSeriesLeft (fun τ ↦ (-Complex.I) • H τ) s
  have hderiv : ∀ s : ℝ,
      HasDerivAt (fun τ ↦ E τ ⊗ₖ V τ)
        (dilatedEvolutionGen (θ • opFh M) (H s) (-(κ s : ℂ) • (1 : Matrix n n ℂ)) *
          (E s ⊗ₖ V s)) s := by
    intro s
    have hE : HasDerivAt E (((-(θ * κ s)) • opFh M) * E s) s :=
      hasDerivAt_exp_real_smul (opFh M) (((hasDerivAt_integral_right hκ s).const_mul θ).neg)
    have hV : HasDerivAt V (((-Complex.I) • H s) * V s) s :=
      TauCeti.hasDerivAt_dysonSeriesLeft hH' s
    have hk := kronecker_hasDerivAt_mul hE hV
    convert hk using 1
    rw [dilatedEvolutionGen_eq, Matrix.add_mul]
    rw [add_comm (((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) ⊗ₖ ((-Complex.I) • H s)) *
      (E s ⊗ₖ V s))]
    congr 1
    · have hsm : (θ • opFh M) ⊗ₖ (-(κ s : ℂ) • (1 : Matrix n n ℂ)) =
          ((-(θ * κ s)) • opFh M) ⊗ₖ (1 : Matrix n n ℂ) := by
        ext ⟨a, i⟩ ⟨b, j⟩
        simp [Complex.real_smul]
        ring
      rw [hsm, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    · rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have heq := TauCeti.eq_dysonSeriesLeft_mul hG hderiv t
  have h0 : E 0 ⊗ₖ V 0 = 1 := by
    simp [E, V, NormedSpace.exp_zero, TauCeti.dysonSeriesLeft_zero]
  rw [h0, Matrix.mul_one] at heq
  exact heq.symm

private lemma dysonSeriesLeft_system_scalar_dissipation {n : Type*} [Fintype n] [DecidableEq n]
    {κ : ℝ → ℝ} (hκ : Continuous κ) {H : ℝ → Matrix n n ℂ} (hH : Continuous H) (t : ℝ) :
    TauCeti.dysonSeriesLeft (fun s ↦ (-Complex.I) • H s + -(κ s : ℂ) • (1 : Matrix n n ℂ)) t =
      ((idealDecay κ t : ℝ) : ℂ) • TauCeti.dysonSeriesLeft (fun s ↦ (-Complex.I) • H s) t := by
  have hH' : Continuous (fun s ↦ (-Complex.I) • H s) := hH.const_smul (-Complex.I)
  have hA : Continuous (fun s ↦ (-Complex.I) • H s + -(κ s : ℂ) • (1 : Matrix n n ℂ)) :=
    hH'.add ((Complex.continuous_ofReal.comp hκ).neg.smul continuous_const)
  set V : ℝ → Matrix n n ℂ := fun s ↦ TauCeti.dysonSeriesLeft (fun τ ↦ (-Complex.I) • H τ) s
  have hderiv : ∀ s,
      HasDerivAt (fun τ ↦ ((idealDecay κ τ : ℝ) : ℂ) • V τ)
        (((-Complex.I) • H s + -(κ s : ℂ) • (1 : Matrix n n ℂ)) *
          (((idealDecay κ s : ℝ) : ℂ) • V s)) s := by
    intro s
    have hy : HasDerivAt (fun τ ↦ idealDecay κ τ) (-κ s * idealDecay κ s) s :=
      hasDerivAt_idealDecay hκ s
    have hV : HasDerivAt V (((-Complex.I) • H s) * V s) s :=
      TauCeti.hasDerivAt_dysonSeriesLeft hH' s
    have hsm : HasDerivAt (fun τ ↦ idealDecay κ τ • V τ)
        (idealDecay κ s • (((-Complex.I) • H s) * V s) + (-κ s * idealDecay κ s) • V s) s :=
      hy.fun_smul hV
    have hfn : (fun τ ↦ ((idealDecay κ τ : ℝ) : ℂ) • V τ) = fun τ ↦ idealDecay κ τ • V τ := by
      funext τ; ext i j; simp [Complex.real_smul]
    rw [hfn]
    convert hsm using 1
    ext i j
    simp [Matrix.add_mul, Complex.real_smul]
    ring
  have heq := TauCeti.eq_dysonSeriesLeft_mul hA hderiv t
  have h0 : ((idealDecay κ 0 : ℝ) : ℂ) • V 0 = 1 := by
    simp [V, idealDecay_zero, TauCeti.dysonSeriesLeft_zero]
  rw [h0, Matrix.mul_one] at heq
  exact heq.symm

/-- **Theorem 4 (Scalar dissipation case)** (`thm:main`, `eq:final-topline`–`eq:main-bound`,
`main.tex:420-464`):
For arbitrary continuous time-dependent Hermitian `H(t)` and scalar dissipation `K(t) = -κ(t) I`
with `0 ≤ κ(t) ≤ K_max`, `0 < θ ≤ 2/7`, `θ K_max T ≤ 1/(8e)`, `x ∈ I_mid`, and unit `|x₀⟩`,
the dilation error satisfies `eq:final-topline` (with equality) and `eq:main-bound` verbatim. -/
theorem thm_main_scalar_dissipation {M : ℕ} (hM : 0 < M) {n : Type*} [Fintype n] [DecidableEq n]
    {θ T Kmax : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ 2 / 7) (hT : 0 ≤ T) (hKmax_nn : 0 ≤ Kmax)
    (hstep : θ * Kmax * T ≤ 1 / (8 * Real.exp 1))
    {H : ℝ → Matrix n n ℂ} (hH : Continuous H) (hH_herm : ∀ s, (H s).IsHermitian)
    {κ : ℝ → ℝ} (hκ : Continuous κ)
    (hκ_nn : ∀ s ∈ Set.Icc 0 T, 0 ≤ κ s) (hκ_le : ∀ s ∈ Set.Icc 0 T, κ s ≤ Kmax)
    {x : Fin (M + 1)} (hx : x ∈ midIndices M)
    (x0 : EuclideanSpace ℂ n) (hx0 : ‖x0‖ = 1) :
    let U_A := TauCeti.dysonSeriesLeft
      (fun s ↦ (-Complex.I) • H s + -(κ s : ℂ) • (1 : Matrix n n ℂ)) T
    let U_E := TauCeti.dysonSeriesLeft
      (fun s ↦ dilatedEvolutionGen (θ • opFh M) (H s) (-(κ s : ℂ) • (1 : Matrix n n ℂ))) T
    let M_d := ancillaSandwich (braLh M (betaOfTheta θ) x) (ketRh M (betaOfTheta θ)).ofLp U_E
    ‖WithLp.toLp 2 (U_A *ᵥ x0.ofLp - M_d *ᵥ x0.ofLp)‖ =
        ((M : ℝ) / (x.val : ℝ)) ^ betaOfTheta θ *
          ‖idealProfile θ κ T (gridNode M x) - discreteProfileSol M θ κ T x‖ ∧
      ‖WithLp.toLp 2 (U_A *ᵥ x0.ofLp - M_d *ᵥ x0.ofLp)‖ ≤ globalErrorBound M θ := by
  intro U_A U_E M_d
  set β : ℝ := betaOfTheta θ
  have hβ : 3 ≤ β := three_le_betaOfTheta hθ_pos hθ_le
  set V := TauCeti.dysonSeriesLeft (fun s ↦ (-Complex.I) • H s) T
  have hV_u : V ∈ Matrix.unitaryGroup n ℂ := by
    refine dysonSeriesLeft_mem_unitary_of_skew (hH.const_smul (-Complex.I)) (fun s ↦ ?_) T
    rw [skewAdjoint.mem_iff]
    change ((-Complex.I) • H s)ᴴ = -((-Complex.I) • H s)
    rw [Matrix.conjTranspose_smul, (hH_herm s).eq]
    simp
  have hUA_eq : U_A = ((idealDecay κ T : ℝ) : ℂ) • V :=
    dysonSeriesLeft_system_scalar_dissipation hκ hH T
  have hUE_eq : U_E = NormedSpace.exp ((-(θ * ∫ τ in (0 : ℝ)..T, κ τ)) • opFh M) ⊗ₖ V :=
    dysonSeriesLeft_scalar_dissipation θ hκ hH T
  have hMd_eq : M_d =
      (((M : ℝ) / (x.val : ℝ)) ^ β : ℝ) •
        (discreteProfileSol M θ κ T x • V) := by
    have h1 : M_d = (braLh M β x ⬝ᵥ
        (NormedSpace.exp ((-(θ * ∫ τ in (0 : ℝ)..T, κ τ)) • opFh M) *ᵥ (ketRh M β).ofLp)) • V := by
      simpa [M_d, hUE_eq] using ancillaSandwich_kronecker_apply (braLh M β x) (ketRh M β).ofLp
        (NormedSpace.exp ((-(θ * ∫ τ in (0 : ℝ)..T, κ τ)) • opFh M)) V
    rw [h1]
    have hdot : braLh M β x ⬝ᵥ
        (NormedSpace.exp ((-(θ * ∫ τ in (0 : ℝ)..T, κ τ)) • opFh M) *ᵥ (ketRh M β).ofLp) =
        ((((M : ℝ) / (x.val : ℝ)) ^ β : ℝ) : ℂ) * discreteProfileSol M θ κ T x := by
      have hket : (ketRh M β).ofLp =
          (((normConst M β)⁻¹ : ℝ) : ℂ) • discreteProfileVec M β := by
        ext j; rw [ketRh_apply, Pi.smul_apply, smul_eq_mul]
      rw [hket, Matrix.mulVec_smul, ← discreteProfileSol_eq, dotProduct]
      have hsum : ∑ j : Fin (M + 1),
          braLh M β x j * ((((normConst M β)⁻¹ : ℝ) : ℂ) • discreteProfileSol M θ κ T) j =
          (((normConst M β * ((M : ℝ) / (x.val : ℝ)) ^ β : ℝ) : ℂ)) *
            ((((normConst M β)⁻¹ : ℝ) : ℂ) * discreteProfileSol M θ κ T x) := by
        rw [Finset.sum_eq_single x]
        · simp [braLh_apply]
        · intro j _ hne; simp [braLh_apply, hne]
        · intro h; exact absurd (Finset.mem_univ x) h
      rw [hsum]
      have hC_ne : normConst M β ≠ 0 := (normConst_pos hM β).ne'
      have hcancel : (((normConst M β * ((M : ℝ) / (x.val : ℝ)) ^ β : ℝ) : ℂ)) *
          (((normConst M β)⁻¹ : ℝ) : ℂ) = ((((M : ℝ) / (x.val : ℝ)) ^ β : ℝ) : ℂ) := by
        push_cast
        field_simp [Complex.ofReal_ne_zero.mpr hC_ne]
      rw [← mul_assoc, hcancel]
    rw [hdot]
    ext i j
    simp [Complex.real_smul, mul_assoc]
  have hx_pos : (0 : ℝ) < x.val := midIndex_pos hM hx
  have hM_pos : (0 : ℝ) < M := by positivity
  have hpow_cancel : ((M : ℝ) / (x.val : ℝ)) ^ β * gridNode M x ^ β = 1 := by
    rw [gridNode_eq, ← Real.mul_rpow (by positivity) (by positivity)]
    have hmul : (M : ℝ) / (x.val : ℝ) * ((x.val : ℝ) / (M : ℝ)) = 1 := by
      field_simp [hx_pos.ne', hM_pos.ne']
    rw [hmul, Real.one_rpow]
  have hdiff_vec : U_A *ᵥ x0.ofLp - M_d *ᵥ x0.ofLp =
      ((((((M : ℝ) / (x.val : ℝ)) ^ β : ℝ) : ℂ) *
        (idealProfile θ κ T (gridNode M x) - discreteProfileSol M θ κ T x)) • (V *ᵥ x0.ofLp)) := by
    rw [hUA_eq, hMd_eq, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
    ext j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul, idealProfile_eq,
      continuousR_apply, β]
    have hcast := congrArg Complex.ofReal hpow_cancel
    push_cast at hcast
    calc ((idealDecay κ T : ℝ) : ℂ) * (V *ᵥ x0.ofLp) j -
          ((((M : ℝ) / (x.val : ℝ)) ^ β : ℝ) : ℂ) *
            (discreteProfileSol M θ κ T x * (V *ᵥ x0.ofLp) j)
        = ((((M : ℝ) / (x.val : ℝ)) ^ β : ℝ) : ℂ) * ((gridNode M x ^ β : ℝ) : ℂ) *
            ((idealDecay κ T : ℝ) : ℂ) * (V *ᵥ x0.ofLp) j -
          ((((M : ℝ) / (x.val : ℝ)) ^ β : ℝ) : ℂ) *
            (discreteProfileSol M θ κ T x * (V *ᵥ x0.ofLp) j) := by
          have : ((((M : ℝ) / (x.val : ℝ)) ^ β : ℝ) : ℂ) * ((gridNode M x ^ β : ℝ) : ℂ) = 1 :=
            by simpa using hcast
          rw [this, one_mul]
      _ = ((((M : ℝ) / (x.val : ℝ)) ^ β : ℝ) : ℂ) *
            (((idealDecay κ T : ℝ) : ℂ) * ((gridNode M x ^ β : ℝ) : ℂ) -
              discreteProfileSol M θ κ T x) * (V *ᵥ x0.ofLp) j := by ring
  have htopline : ‖WithLp.toLp 2 (U_A *ᵥ x0.ofLp - M_d *ᵥ x0.ofLp)‖ =
      ((M : ℝ) / (x.val : ℝ)) ^ β *
        ‖idealProfile θ κ T (gridNode M x) - discreteProfileSol M θ κ T x‖ := by
    rw [hdiff_vec, WithLp.toLp_smul, norm_smul, norm_toLp_mulVec_of_mem_unitaryGroup hV_u,
      WithLp.toLp_ofLp, hx0, mul_one, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  refine ⟨htopline, ?_⟩
  rw [htopline, globalErrorBound_eq]
  have hfac : ((M : ℝ) / (x.val : ℝ)) ^ β ≤ (4 : ℝ) ^ β :=
    Real.rpow_le_rpow (by positivity) (div_le_four_of_mem_midIndices hM hx) (by linarith)
  have hscal := scalar_ancilla_error_bound hM hθ_pos hθ_le hT hKmax_nn hstep hκ hκ_nn hκ_le
    (mem_midIndices_iff.mp hx).2
  exact mul_le_mul hfac hscal (norm_nonneg _) (Real.rpow_nonneg (by norm_num) _)

/-- **Theorem 4 (Simultaneously diagonalizable case)** (`thm:main`, `eq:main-bound`,
`main.tex:420-464`):
Whenever continuous Hermitian `H(t)` and `K(t) ⪯ 0` are simultaneously diagonalized by a constant
unitary matrix `Q` (in particular, any commuting time-independent Hermitian `H, K ⪯ 0`), the
exact literal bound `eq:main-bound` holds for all `0 < θ ≤ 2/7`. -/
theorem thm_main_simultaneous_eigenbasis {M : ℕ} (hM : 0 < M) {n : Type*} [Fintype n]
    [DecidableEq n]
    {θ T Kmax : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ 2 / 7) (hT : 0 ≤ T) (hKmax_nn : 0 ≤ Kmax)
    (hstep : θ * Kmax * T ≤ 1 / (8 * Real.exp 1))
    {Q : Matrix n n ℂ} (hQ : Q ∈ Matrix.unitaryGroup n ℂ)
    {lamH lamK : ℝ → n → ℝ}
    (hlamH : ∀ j, Continuous (fun s ↦ lamH s j))
    (hlamK : ∀ j, Continuous (fun s ↦ lamK s j))
    (hlamK_nn : ∀ j, ∀ s ∈ Set.Icc 0 T, 0 ≤ lamK s j)
    (hlamK_le : ∀ j, ∀ s ∈ Set.Icc 0 T, lamK s j ≤ Kmax)
    {x : Fin (M + 1)} (hx : x ∈ midIndices M)
    (x0 : EuclideanSpace ℂ n) (hx0 : ‖x0‖ = 1) :
    let H : ℝ → Matrix n n ℂ := fun s ↦ Q * Matrix.diagonal (fun j ↦ (lamH s j : ℂ)) * Qᴴ
    let K : ℝ → Matrix n n ℂ := fun s ↦ Q * Matrix.diagonal (fun j ↦ -(lamK s j : ℂ)) * Qᴴ
    let U_A := TauCeti.dysonSeriesLeft (fun s ↦ (-Complex.I) • H s + K s) T
    let U_E := TauCeti.dysonSeriesLeft (fun s ↦ dilatedEvolutionGen (θ • opFh M) (H s) (K s)) T
    let M_d := ancillaSandwich (braLh M (betaOfTheta θ) x) (ketRh M (betaOfTheta θ)).ofLp U_E
    ‖WithLp.toLp 2 (U_A *ᵥ x0.ofLp - M_d *ᵥ x0.ofLp)‖ ≤ globalErrorBound M θ := by
  intro H K U_A U_E M_d
  set β : ℝ := betaOfTheta θ
  have hβ : 3 ≤ β := three_le_betaOfTheta hθ_pos hθ_le
  have hQQh : Q * Qᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hQ
  have hQhQ : Qᴴ * Q = 1 := Matrix.mem_unitaryGroup_iff'.mp hQ
  have hH_cont : Continuous H := by
    refine (continuous_const.mul ?_).mul continuous_const
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq]
      exact Complex.continuous_ofReal.comp (hlamH i)
    · simp only [Matrix.diagonal_apply_ne _ hij]
      exact continuous_const
  have hK_cont : Continuous K := by
    refine (continuous_const.mul ?_).mul continuous_const
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq]
      exact (Complex.continuous_ofReal.comp (hlamK i)).fun_neg
    · simp only [Matrix.diagonal_apply_ne _ hij]
      exact continuous_const
  have hUA_diag : U_A = Q * Matrix.diagonal (fun j ↦
      Complex.exp (-Complex.I * ((∫ τ in (0 : ℝ)..T, lamH τ j : ℝ) : ℂ)) *
        ((idealDecay (fun τ ↦ lamK τ j) T : ℝ) : ℂ)) * Qᴴ := by
    set D : ℝ → Matrix n n ℂ := fun t ↦ Matrix.diagonal fun j ↦
      Complex.exp (-Complex.I * ((∫ τ in (0 : ℝ)..t, lamH τ j : ℝ) : ℂ)) *
        ((idealDecay (fun τ ↦ lamK τ j) t : ℝ) : ℂ)
    have hD_deriv : ∀ t, HasDerivAt (fun s ↦ Q * D s * Qᴴ)
        (((-Complex.I) • H t + K t) * (Q * D t * Qᴴ)) t := by
      intro t
      have hDj : ∀ j, HasDerivAt (fun s ↦
          Complex.exp (-Complex.I * ((∫ τ in (0 : ℝ)..s, lamH τ j : ℝ) : ℂ)) *
            ((idealDecay (fun τ ↦ lamK τ j) s : ℝ) : ℂ))
          ((-Complex.I * (lamH t j : ℂ) + -(lamK t j : ℂ)) *
            (Complex.exp (-Complex.I * ((∫ τ in (0 : ℝ)..t, lamH τ j : ℝ) : ℂ)) *
              ((idealDecay (fun τ ↦ lamK τ j) t : ℝ) : ℂ))) t := by
        intro j
        have h1 : HasDerivAt
            (fun s ↦ Complex.exp (-Complex.I * ((∫ τ in (0 : ℝ)..s, lamH τ j : ℝ) : ℂ)))
            ((-Complex.I * (lamH t j : ℂ)) *
              Complex.exp (-Complex.I * ((∫ τ in (0 : ℝ)..t, lamH τ j : ℝ) : ℂ))) t := by
          have ha := ((hasDerivAt_integral_right (hlamH j) t).ofReal_comp).const_mul (-Complex.I)
          simpa [mul_comm] using ha.cexp
        have h2 : HasDerivAt (fun s ↦ ((idealDecay (fun τ ↦ lamK τ j) s : ℝ) : ℂ))
            ((-(lamK t j : ℂ)) * ((idealDecay (fun τ ↦ lamK τ j) t : ℝ) : ℂ)) t := by
          have hy := (hasDerivAt_idealDecay (hlamK j) t).ofReal_comp
          convert hy using 1; push_cast; ring
        have hmul := h1.fun_mul h2
        convert hmul using 1
        ring
      have hD : HasDerivAt D (Matrix.diagonal (fun j ↦
          (-Complex.I * (lamH t j : ℂ) + -(lamK t j : ℂ)) * D t j j)) t := by
        refine hasDerivAt_matrix_iff.mpr fun a b ↦ ?_
        by_cases hab : a = b
        · subst hab; simpa [D] using hDj a
        · simpa [D, Matrix.diagonal_apply_ne _ hab] using hasDerivAt_const t (0 : ℂ)
      let conjQ : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun X ↦ Q * X * Qᴴ
            map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]
            map_smul' := fun c X ↦ by simp }
      have hcomp : HasDerivAt (fun s ↦ Q * D s * Qᴴ)
          (Q * Matrix.diagonal (fun j ↦
            (-Complex.I * (lamH t j : ℂ) + -(lamK t j : ℂ)) * D t j j) * Qᴴ) t :=
        conjQ.hasFDerivAt.comp_hasDerivAt t hD
      convert hcomp using 1
      have hsum : (-Complex.I) • H t + K t =
          Q * Matrix.diagonal (fun j ↦ -Complex.I * (lamH t j : ℂ) + -(lamK t j : ℂ)) * Qᴴ := by
        simp only [H, K]
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add]
        congr 2
        ext a b
        by_cases hab : a = b
        · subst hab; simp [Matrix.diagonal_apply_eq]
        · simp [Matrix.diagonal_apply_ne _ hab]
      rw [hsum]
      symm
      calc Q * Matrix.diagonal (fun j ↦ (-Complex.I * (lamH t j : ℂ) + -(lamK t j : ℂ)) * D t j j) *
            Qᴴ
          = Q * (Matrix.diagonal (fun j ↦ -Complex.I * (lamH t j : ℂ) + -(lamK t j : ℂ)) *
              D t) * Qᴴ := by
            congr 2; ext a b
            by_cases hab : a = b
            · subst hab; simp [D]
            · simp [D, Matrix.diagonal_apply_ne _ hab]
        _ = (Q * Matrix.diagonal (fun j ↦ -Complex.I * (lamH t j : ℂ) + -(lamK t j : ℂ)) * Qᴴ) *
              (Q * D t * Qᴴ) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Qᴴ Q, hQhQ, Matrix.one_mul]
    have hA_cont : Continuous (fun s ↦ (-Complex.I) • H s + K s) :=
      (hH_cont.const_smul (-Complex.I)).add hK_cont
    have heq := TauCeti.eq_dysonSeriesLeft_mul hA_cont hD_deriv T
    have hD0 : Q * D 0 * Qᴴ = 1 := by
      have : D 0 = 1 := by
        ext a b
        by_cases hab : a = b
        · subst hab; simp [D, idealDecay_zero]
        · simp [D, Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
      rw [this, Matrix.mul_one, hQQh]
    rw [hD0, Matrix.mul_one] at heq
    exact heq.symm
  -- Likewise block-diagonalize `U_E` via `(1 ⊗ Q) * (∑_j E_j ⊗ |j⟩⟨j|) * (1 ⊗ Qᴴ)`
  set E_mode : ℝ → n → Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ := fun t j ↦
    Complex.exp (-Complex.I * ((∫ τ in (0 : ℝ)..t, lamH τ j : ℝ) : ℂ)) •
      NormedSpace.exp ((-(θ * ∫ τ in (0 : ℝ)..t, lamK τ j)) • opFh M)
  have hUE_diag : U_E =
      ((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) ⊗ₖ Q) *
        (Matrix.of fun (p q : Fin (M + 1) × n) ↦ if p.2 = q.2 then E_mode T p.2 p.1 q.1 else 0) *
        ((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) ⊗ₖ Qᴴ) := by
    set B : ℝ → Matrix (Fin (M + 1) × n) (Fin (M + 1) × n) ℂ :=
      fun t ↦ Matrix.of fun p q ↦ if p.2 = q.2 then E_mode t p.2 p.1 q.1 else 0
    have hE_deriv : ∀ t j, HasDerivAt (fun s ↦ E_mode s j)
        ((-Complex.I * (lamH t j : ℂ)) • E_mode t j +
          (-(lamK t j : ℂ) • (θ • opFh M)) * E_mode t j) t := by
      intro t j
      have h1 : HasDerivAt
          (fun s ↦ Complex.exp (-Complex.I * ((∫ τ in (0 : ℝ)..s, lamH τ j : ℝ) : ℂ)))
          ((-Complex.I * (lamH t j : ℂ)) *
            Complex.exp (-Complex.I * ((∫ τ in (0 : ℝ)..t, lamH τ j : ℝ) : ℂ))) t := by
        have ha := ((hasDerivAt_integral_right (hlamH j) t).ofReal_comp).const_mul (-Complex.I)
        simpa [mul_comm] using ha.cexp
      have h2 : HasDerivAt
          (fun s ↦ NormedSpace.exp ((-(θ * ∫ τ in (0 : ℝ)..s, lamK τ j)) • opFh M))
          (((-(θ * lamK t j)) • opFh M) *
            NormedSpace.exp ((-(θ * ∫ τ in (0 : ℝ)..t, lamK τ j)) • opFh M)) t :=
        hasDerivAt_exp_real_smul (opFh M)
          (((hasDerivAt_integral_right (hlamK j) t).const_mul θ).neg)
      have hsm := h1.smul h2
      convert hsm using 1
      ext a b
      simp [E_mode, Complex.real_smul]
      ring
    have hB_deriv : ∀ t, HasDerivAt (fun s ↦
        ((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) ⊗ₖ Q) * B s *
          ((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) ⊗ₖ Qᴴ))
        (dilatedEvolutionGen (θ • opFh M) (H t) (K t) *
          (((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) ⊗ₖ Q) * B t *
            ((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) ⊗ₖ Qᴴ))) t := by
      intro t
      have hB' : HasDerivAt B
          (Matrix.of fun p q ↦ if p.2 = q.2 then
            ((-Complex.I * (lamH t p.2 : ℂ)) • E_mode t p.2 +
              (-(lamK t p.2 : ℂ) • (θ • opFh M)) * E_mode t p.2) p.1 q.1 else 0) t := by
        refine hasDerivAt_matrix_iff.mpr fun p q ↦ ?_
        by_cases hpq : p.2 = q.2
        · simp only [B, Matrix.of_apply, hpq, ↓reduceIte]
          let ev : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ →L[ℝ] ℂ :=
            LinearMap.toContinuousLinearMap
              { toFun := fun X ↦ X p.1 q.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
          exact ev.hasFDerivAt.comp_hasDerivAt t (hE_deriv t q.2)
        · simpa [B, hpq] using hasDerivAt_const t (0 : ℂ)
      let conjIQ : Matrix (Fin (M + 1) × n) (Fin (M + 1) × n) ℂ →L[ℝ]
          Matrix (Fin (M + 1) × n) (Fin (M + 1) × n) ℂ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun X ↦ (1 ⊗ₖ Q) * X * (1 ⊗ₖ Qᴴ)
            map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]
            map_smul' := fun c X ↦ by simp }
      have hcomp : HasDerivAt (fun s ↦
          ((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) ⊗ₖ Q) * B s *
            ((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) ⊗ₖ Qᴴ))
          (((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) ⊗ₖ Q) *
            (Matrix.of fun p q ↦ if p.2 = q.2 then
              ((-Complex.I * (lamH t p.2 : ℂ)) • E_mode t p.2 +
                (-(lamK t p.2 : ℂ) • (θ • opFh M)) * E_mode t p.2) p.1 q.1 else 0) *
            ((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) ⊗ₖ Qᴴ)) t :=
        conjIQ.hasFDerivAt.comp_hasDerivAt t hB'
      convert hcomp using 1
      have hgen_conj : dilatedEvolutionGen (θ • opFh M) (H t) (K t) =
          (1 ⊗ₖ Q) * (dilatedEvolutionGen (θ • opFh M)
            (Matrix.diagonal fun j ↦ (lamH t j : ℂ))
            (Matrix.diagonal fun j ↦ -(lamK t j : ℂ))) * (1 ⊗ₖ Qᴴ) := by
        simp only [dilatedEvolutionGen_eq, H, K, Matrix.mul_add, Matrix.add_mul,
          ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.kronecker_smul]
      rw [hgen_conj]
      symm
      have hcancel : (1 ⊗ₖ Qᴴ) * ((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) ⊗ₖ Q) = 1 := by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hQhQ, Matrix.one_kronecker_one]
      have hmid : (dilatedEvolutionGen (θ • opFh M)
            (Matrix.diagonal fun j ↦ (lamH t j : ℂ))
            (Matrix.diagonal fun j ↦ -(lamK t j : ℂ))) * B t =
          Matrix.of fun p q ↦ if p.2 = q.2 then
            ((-Complex.I * (lamH t p.2 : ℂ)) • E_mode t p.2 +
              (-(lamK t p.2 : ℂ) • (θ • opFh M)) * E_mode t p.2) p.1 q.1 else 0 := by
        ext ⟨a, i⟩ ⟨b, j⟩
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        simp only [dilatedEvolutionGen_eq, Matrix.add_apply, Matrix.kronecker_apply,
          Matrix.smul_apply, smul_eq_mul, B, Matrix.of_apply]
        have hinner : ∀ c : Fin (M + 1),
            ∑ k : n, (((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) a c *
                (-Complex.I * Matrix.diagonal (fun r ↦ (lamH t r : ℂ)) i k) +
              (θ • opFh M) a c * Matrix.diagonal (fun r ↦ -(lamK t r : ℂ)) i k) *
              if k = j then E_mode t k c b else 0) =
            if i = j then
              ((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) a c * (-Complex.I * (lamH t i : ℂ)) +
                (θ • opFh M) a c * -(lamK t i : ℂ)) * E_mode t i c b else 0 := by
          intro c
          rw [Finset.sum_eq_single i]
          · split_ifs with hij
            · subst hij; simp [Matrix.diagonal_apply_eq]
            · simp
          · intro k _ hki
            simp [Matrix.diagonal_apply_ne _ (Ne.symm hki)]
          · intro h; exact absurd (Finset.mem_univ i) h
        calc ∑ c : Fin (M + 1), ∑ k : n,
              (((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) a c *
                  (-Complex.I * Matrix.diagonal (fun r ↦ (lamH t r : ℂ)) i k) +
                (θ • opFh M) a c * Matrix.diagonal (fun r ↦ -(lamK t r : ℂ)) i k) *
                if k = j then E_mode t k c b else 0)
            = ∑ c : Fin (M + 1), if i = j then
                ((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) a c * (-Complex.I * (lamH t i : ℂ)) +
                  (θ • opFh M) a c * -(lamK t i : ℂ)) * E_mode t i c b else 0 :=
              Finset.sum_congr rfl fun c _ ↦ hinner c
          _ = _ := by
              by_cases hij : i = j
              · subst hij
                simp only [↓reduceIte, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
                simp_rw [add_mul, Finset.sum_add_distrib]
                congr 1
                · rw [Finset.sum_eq_single a]
                  · simp
                  · intro c _ hca; simp [Matrix.one_apply_ne (Ne.symm hca)]
                  · intro h; exact absurd (Finset.mem_univ a) h
                · refine Finset.sum_congr rfl fun c _ ↦ ?_
                  simp only [Complex.real_smul]
                  ring
              · simp [hij]
      calc (1 ⊗ₖ Q) * (Matrix.of fun p q ↦ if p.2 = q.2 then
              ((-Complex.I * (lamH t p.2 : ℂ)) • E_mode t p.2 +
                (-(lamK t p.2 : ℂ) • (θ • opFh M)) * E_mode t p.2) p.1 q.1 else 0) * (1 ⊗ₖ Qᴴ)
          = (1 ⊗ₖ Q) * ((dilatedEvolutionGen (θ • opFh M)
              (Matrix.diagonal fun j ↦ (lamH t j : ℂ))
              (Matrix.diagonal fun j ↦ -(lamK t j : ℂ))) * B t) * (1 ⊗ₖ Qᴴ) := by rw [hmid]
        _ = ((1 ⊗ₖ Q) * dilatedEvolutionGen (θ • opFh M)
              (Matrix.diagonal fun j ↦ (lamH t j : ℂ))
              (Matrix.diagonal fun j ↦ -(lamK t j : ℂ)) * (1 ⊗ₖ Qᴴ)) *
              ((1 ⊗ₖ Q) * B t * (1 ⊗ₖ Qᴴ)) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (1 ⊗ₖ Qᴴ) (1 ⊗ₖ Q), hcancel, Matrix.one_mul]
    have hG_cont := continuous_dilatedGen_local (θ • opFh M) hH_cont hK_cont
    have heq := TauCeti.eq_dysonSeriesLeft_mul hG_cont hB_deriv T
    have hB0 : ((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) ⊗ₖ Q) * B 0 * (1 ⊗ₖ Qᴴ) = 1 := by
      have : B 0 = 1 := by
        ext ⟨a, i⟩ ⟨b, j⟩
        by_cases hij : i = j
        · subst hij
          by_cases hab : a = b
          · subst hab; simp [B, E_mode, NormedSpace.exp_zero]
          · simp [B, E_mode, NormedSpace.exp_zero, Matrix.one_apply_ne hab,
              Matrix.one_apply_ne (show (a, i) ≠ (b, i) by simp [hab])]
        · simp [B, hij, Matrix.one_apply_ne (show (a, i) ≠ (b, j) by simp [hij])]
      rw [this, Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hQQh,
        Matrix.one_kronecker_one]
    simpa [U_E, B, hB0, Matrix.mul_one] using heq.symm
  -- Compute `M_d` in the eigenbasis of `Q`
  have hMd_diag : M_d = Q * Matrix.diagonal (fun j ↦
      Complex.exp (-Complex.I * ((∫ τ in (0 : ℝ)..T, lamH τ j : ℝ) : ℂ)) *
        (((((M : ℝ) / (x.val : ℝ)) ^ β : ℝ) : ℂ) *
          discreteProfileSol M θ (fun τ ↦ lamK τ j) T x)) * Qᴴ := by
    have hsand : M_d = Q * ancillaSandwich (braLh M β x) (ketRh M β).ofLp
        (Matrix.of fun (p q : Fin (M + 1) × n) ↦ if p.2 = q.2 then E_mode T p.2 p.1 q.1 else 0) *
        Qᴴ := by
      have h1 := ancillaSandwich_one_kronecker_mul (braLh M β x) (ketRh M β).ofLp Q
        ((Matrix.of fun (p q : Fin (M + 1) × n) ↦ if p.2 = q.2 then E_mode T p.2 p.1 q.1 else 0) *
          ((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) ⊗ₖ Qᴴ))
      have h2 : ancillaSandwich (braLh M β x) (ketRh M β).ofLp
          ((Matrix.of fun (p q : Fin (M + 1) × n) ↦ if p.2 = q.2 then E_mode T p.2 p.1 q.1 else 0) *
            ((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) ⊗ₖ Qᴴ)) =
          ancillaSandwich (braLh M β x) (ketRh M β).ofLp
            (Matrix.of fun (p q : Fin (M + 1) × n) ↦
              if p.2 = q.2 then E_mode T p.2 p.1 q.1 else 0) * Qᴴ := by
        ext i j
        simp only [ancillaSandwich_apply, Matrix.mul_apply, Fintype.sum_prod_type,
          Matrix.kronecker_apply, Matrix.of_apply]
        calc ∑ a, ∑ b, braLh M β x a *
                (∑ c, ∑ k, (if i = k then E_mode T i a c else 0) *
                  ((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) c b * Qᴴ k j)) *
                (ketRh M β).ofLp b
            = ∑ a, ∑ b, braLh M β x a * (E_mode T i a b * Qᴴ i j) * (ketRh M β).ofLp b := by
              refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
              congr 2
              rw [Finset.sum_eq_single b]
              · rw [Finset.sum_eq_single i]
                · simp
                · intro k _ hki; simp [Ne.symm hki]
                · intro h; exact absurd (Finset.mem_univ i) h
              · intro c _ hcb
                refine Finset.sum_eq_zero fun k _ ↦ ?_
                simp [Matrix.one_apply_ne hcb]
              · intro h; exact absurd (Finset.mem_univ b) h
          _ = ∑ k, (∑ a, ∑ b, braLh M β x a * (if i = k then E_mode T i a b else 0) *
                (ketRh M β).ofLp b) * Qᴴ k j := by
              rw [Finset.sum_eq_single i]
              · simp only [↓reduceIte, Finset.sum_mul]
                refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
                ring
              · intro k _ hki; simp [Ne.symm hki]
              · intro h; exact absurd (Finset.mem_univ i) h
      rw [show M_d = ancillaSandwich (braLh M β x) (ketRh M β).ofLp U_E from rfl, hUE_diag,
        Matrix.mul_assoc, h1, h2, Matrix.mul_assoc]
    rw [hsand]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [ancillaSandwich_apply, Matrix.diagonal_apply_eq]
      simp only [Matrix.of_apply, ↓reduceIte, E_mode, Matrix.smul_apply, smul_eq_mul]
      have hfactor : ∑ a, ∑ b, braLh M β x a *
            (Complex.exp (-Complex.I * ((∫ τ in (0 : ℝ)..T, lamH τ i : ℝ) : ℂ)) *
              NormedSpace.exp ((-(θ * ∫ τ in (0 : ℝ)..T, lamK τ i)) • opFh M) a b) *
            (ketRh M β).ofLp b =
          Complex.exp (-Complex.I * ((∫ τ in (0 : ℝ)..T, lamH τ i : ℝ) : ℂ)) *
            (braLh M β x ⬝ᵥ
              (NormedSpace.exp ((-(θ * ∫ τ in (0 : ℝ)..T, lamK τ i)) • opFh M) *ᵥ
                (ketRh M β).ofLp)) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        ring
      rw [hfactor]
      congr 1
      have hket : (ketRh M β).ofLp =
          (((normConst M β)⁻¹ : ℝ) : ℂ) • discreteProfileVec M β := by
        ext k; rw [ketRh_apply, Pi.smul_apply, smul_eq_mul]
      rw [hket, Matrix.mulVec_smul, ← discreteProfileSol_eq, dotProduct, Finset.sum_eq_single x]
      · simp only [braLh_apply, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
        have hC_ne : normConst M β ≠ 0 := (normConst_pos hM β).ne'
        rw [← mul_assoc]
        congr 1
        push_cast
        field_simp [Complex.ofReal_ne_zero.mpr hC_ne]
      · intro k _ hkx; simp [braLh_apply, hkx]
      · intro h; exact absurd (Finset.mem_univ x) h
    · rw [ancillaSandwich_apply, Matrix.diagonal_apply_ne _ hij]
      simp [hij]
  -- Bound the diagonal difference in the eigenbasis
  set c : n → ℂ := Qᴴ *ᵥ x0.ofLp
  have hc_norm : ‖WithLp.toLp 2 c‖ = 1 := by
    have hQh : Qᴴ ∈ Matrix.unitaryGroup n ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      change Qᴴ * (Qᴴ)ᴴ = 1
      rw [Matrix.conjTranspose_conjTranspose]
      exact hQhQ
    rw [norm_toLp_mulVec_of_mem_unitaryGroup hQh, WithLp.toLp_ofLp, hx0]
  set diagDiff : n → ℂ := fun j ↦
    Complex.exp (-Complex.I * ((∫ τ in (0 : ℝ)..T, lamH τ j : ℝ) : ℂ)) *
      (((idealDecay (fun τ ↦ lamK τ j) T : ℝ) : ℂ) -
        ((((M : ℝ) / (x.val : ℝ)) ^ β : ℝ) : ℂ) *
          discreteProfileSol M θ (fun τ ↦ lamK τ j) T x)
  have hdiff_eq : U_A *ᵥ x0.ofLp - M_d *ᵥ x0.ofLp =
      Q *ᵥ (Matrix.diagonal diagDiff *ᵥ c) := by
    rw [hUA_diag, hMd_diag, ← Matrix.sub_mulVec]
    have hsub : Q * Matrix.diagonal (fun j ↦
          Complex.exp (-Complex.I * ((∫ τ in (0 : ℝ)..T, lamH τ j : ℝ) : ℂ)) *
            ((idealDecay (fun τ ↦ lamK τ j) T : ℝ) : ℂ)) * Qᴴ -
        Q * Matrix.diagonal (fun j ↦
          Complex.exp (-Complex.I * ((∫ τ in (0 : ℝ)..T, lamH τ j : ℝ) : ℂ)) *
            (((((M : ℝ) / (x.val : ℝ)) ^ β : ℝ) : ℂ) *
              discreteProfileSol M θ (fun τ ↦ lamK τ j) T x)) * Qᴴ =
        Q * Matrix.diagonal diagDiff * Qᴴ := by
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2
      ext a b
      by_cases hab : a = b
      · subst hab; simp [diagDiff]; ring
      · simp [Matrix.diagonal_apply_ne _ hab]
    rw [hsub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hmode_bd : ∀ j, ‖diagDiff j‖ ≤ globalErrorBound M θ := by
    intro j
    have hexp_n : ‖Complex.exp (-Complex.I * ((∫ τ in (0 : ℝ)..T, lamH τ j : ℝ) : ℂ))‖ = 1 := by
      have hre : (-Complex.I * ((∫ τ in (0 : ℝ)..T, lamH τ j : ℝ) : ℂ)) =
          ((-(∫ τ in (0 : ℝ)..T, lamH τ j) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hre, Complex.norm_exp_ofReal_mul_I]
    have hx_pos : (0 : ℝ) < x.val := midIndex_pos hM hx
    have hM_pos : (0 : ℝ) < M := by positivity
    have hpow_cancel : ((M : ℝ) / (x.val : ℝ)) ^ β * gridNode M x ^ β = 1 := by
      rw [gridNode_eq, ← Real.mul_rpow (by positivity) (by positivity)]
      have hmul : (M : ℝ) / (x.val : ℝ) * ((x.val : ℝ) / (M : ℝ)) = 1 := by
        field_simp [hx_pos.ne', hM_pos.ne']
      rw [hmul, Real.one_rpow]
    have hfac_eq : ((idealDecay (fun τ ↦ lamK τ j) T : ℝ) : ℂ) -
          ((((M : ℝ) / (x.val : ℝ)) ^ β : ℝ) : ℂ) *
            discreteProfileSol M θ (fun τ ↦ lamK τ j) T x =
        ((((M : ℝ) / (x.val : ℝ)) ^ β : ℝ) : ℂ) *
          (idealProfile θ (fun τ ↦ lamK τ j) T (gridNode M x) -
            discreteProfileSol M θ (fun τ ↦ lamK τ j) T x) := by
      rw [idealProfile_eq, continuousR_apply]
      have hcast := congrArg Complex.ofReal hpow_cancel
      push_cast at hcast
      have : ((((M : ℝ) / (x.val : ℝ)) ^ β : ℝ) : ℂ) * ((gridNode M x ^ β : ℝ) : ℂ) = 1 := by
        simpa [β] using hcast
      calc ((idealDecay (fun τ ↦ lamK τ j) T : ℝ) : ℂ) -
            ((((M : ℝ) / (x.val : ℝ)) ^ β : ℝ) : ℂ) *
              discreteProfileSol M θ (fun τ ↦ lamK τ j) T x
          = ((((M : ℝ) / (x.val : ℝ)) ^ β : ℝ) : ℂ) * ((gridNode M x ^ β : ℝ) : ℂ) *
              ((idealDecay (fun τ ↦ lamK τ j) T : ℝ) : ℂ) -
            ((((M : ℝ) / (x.val : ℝ)) ^ β : ℝ) : ℂ) *
              discreteProfileSol M θ (fun τ ↦ lamK τ j) T x := by rw [this, one_mul]
        _ = _ := by ring
    rw [show diagDiff j = _ from rfl, norm_mul, hexp_n, one_mul, hfac_eq, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      globalErrorBound_eq]
    exact mul_le_mul
      (Real.rpow_le_rpow (by positivity) (div_le_four_of_mem_midIndices hM hx) (by linarith))
      (scalar_ancilla_error_bound hM hθ_pos hθ_le hT hKmax_nn hstep (hlamK j)
        (hlamK_nn j) (hlamK_le j) (mem_midIndices_iff.mp hx).2)
      (norm_nonneg _) (Real.rpow_nonneg (by norm_num) _)
  rw [hdiff_eq, norm_toLp_mulVec_of_mem_unitaryGroup hQ]
  have hB_nn : 0 ≤ globalErrorBound M θ := by
    rw [globalErrorBound_eq]
    have hC_nn : 0 ≤ constC θ := (constC_pos hθ_pos hθ_le).le
    have hh_nn : 0 ≤ gridStep M ^ (3 / 2 : ℝ) := Real.rpow_nonneg (gridStep_pos hM).le _
    have h2_nn : 0 ≤ (2 : ℝ) ^ (-(M : ℝ) / 4) := Real.rpow_nonneg (by norm_num) _
    have h4_nn : 0 ≤ (4 : ℝ) ^ betaOfTheta θ := Real.rpow_nonneg (by norm_num) _
    positivity
  have hsq : ‖WithLp.toLp 2 (Matrix.diagonal diagDiff *ᵥ c)‖ ^ 2 ≤ (globalErrorBound M θ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ j : n, ‖(Matrix.diagonal diagDiff *ᵥ c) j‖ ^ 2
        = ∑ j : n, ‖diagDiff j‖ ^ 2 * ‖c j‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.mulVec_diagonal, norm_mul, mul_pow]
      _ ≤ ∑ j : n, (globalErrorBound M θ) ^ 2 * ‖c j‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hmode_bd j) 2)
              (sq_nonneg _)
      _ = (globalErrorBound M θ) ^ 2 * ∑ j : n, ‖c j‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = (globalErrorBound M θ) ^ 2 * ‖WithLp.toLp 2 c‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
      _ = (globalErrorBound M θ) ^ 2 := by rw [hc_norm, one_pow, mul_one]
  nlinarith [norm_nonneg (WithLp.toLp 2 (Matrix.diagonal diagDiff *ᵥ c))]

end MainTheorem


end Papers.arxiv_2509_16777
