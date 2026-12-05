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

public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.ODE.DysonSeries
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous Dilation Framework and Moment Conditions (Section 2.1)

Formalization of Section 2.1 of Seonggeun Park, *Explicit Quantum Circuits for Simulating
Linear Differential Equations via Dilation* (`arXiv:2509.16777`, `main.tex:192-268`),
building on `TauCeti.Analysis.ODE.DysonSeries` and Mathlib's `skewAdjoint` / `Matrix.IsHermitian`.

## Main definitions

* `Papers.arxiv_2509_16777.dilatedHamiltonian`: the dilated operator
  `I_A ⊗ H + i F ⊗ K` (`main.tex:218`).
* `Papers.arxiv_2509_16777.dilatedEvolutionGen`: the evolution generator
  `-i (I_A ⊗ H + i F ⊗ K) = I_A ⊗ (-i H) + F ⊗ K` (`main.tex:204`).
* `Papers.arxiv_2509_16777.ancillaSandwich`: the projection `((l| ⊗ I) U (|r) ⊗ I))`
  (`main.tex:204`).
* `Papers.arxiv_2509_16777.continuousF`, `continuousFTheta`, `betaOfTheta`, `continuousR`,
  `continuousL`: the continuous dilation triple `(F_θ, |r), (l|)` (`eq:HA`–`eq:rstate`).

## Main results

* `Papers.arxiv_2509_16777.dilatedHamiltonian_isHermitian`: `I_A ⊗ H + i F ⊗ K` is Hermitian
  when `F` is skew-Hermitian and `H`, `K` are Hermitian (`main.tex:216-220`).
* `Papers.arxiv_2509_16777.dysonSeriesLeft_dilatedEvolutionGen_mem_unitary`: unitarity of the
  dilated time-ordered evolution (`main.tex:216-220`).
* `Papers.arxiv_2509_16777.moment_conditions_exact_dilation`: Theorem 1 (`main.tex:196-208`,
  `eq:moment-condition`, `eq:dilation-method`), proving that `(l| F^k |r) = 1` for all `k`
  implies `((l| ⊗ I) T exp(-i ∫ (I_A ⊗ H + i F ⊗ K)) (|r) ⊗ I) = T exp(∫ (-i H + K))`.
* `Papers.arxiv_2509_16777.continuousF_skewHermitian` and
  `Papers.arxiv_2509_16777.continuous_moment_condition`: Lemma 2 (`main.tex:247-258`).
-/

public section

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

namespace Papers.arxiv_2509_16777

section AlgebraicDilation

variable {m n : Type*}

/-- The dilated Hamiltonian `I_A ⊗ H + i F ⊗ K` on the composite space `m × n`
(`main.tex:218`). -/
def dilatedHamiltonian [DecidableEq m] (F : Matrix m m ℂ) (H K : Matrix n n ℂ) :
    Matrix (m × n) (m × n) ℂ :=
  (1 : Matrix m m ℂ) ⊗ₖ H + Complex.I • (F ⊗ₖ K)

/-- Matrix decomposition of the dilated Hamiltonian `I_A ⊗ H + i F ⊗ K`. -/
theorem dilatedHamiltonian_eq [DecidableEq m] (F : Matrix m m ℂ) (H K : Matrix n n ℂ) :
    dilatedHamiltonian F H K = (1 : Matrix m m ℂ) ⊗ₖ H + Complex.I • (F ⊗ₖ K) := by
  unfold dilatedHamiltonian; rfl

/-- The time-evolution generator `-i (I_A ⊗ H + i F ⊗ K)` appearing inside the time-ordered
exponential (`main.tex:204`). -/
def dilatedEvolutionGen [DecidableEq m] (F : Matrix m m ℂ) (H K : Matrix n n ℂ) :
    Matrix (m × n) (m × n) ℂ :=
  (-Complex.I) • dilatedHamiltonian F H K

/-- Expansion `-i (I_A ⊗ H + i F ⊗ K) = I_A ⊗ (-i H) + F ⊗ K`. -/
theorem dilatedEvolutionGen_eq [DecidableEq m] (F : Matrix m m ℂ) (H K : Matrix n n ℂ) :
    dilatedEvolutionGen F H K =
      (1 : Matrix m m ℂ) ⊗ₖ ((-Complex.I) • H) + F ⊗ₖ K := by
  unfold dilatedEvolutionGen dilatedHamiltonian
  rw [smul_add, Matrix.kronecker_smul, smul_smul]
  have hI : (-Complex.I) * Complex.I = (1 : ℂ) := by
    rw [neg_mul, Complex.I_mul_I, neg_neg]
  rw [hI, one_smul]

/-- The Kronecker product of two matrices conjugates transpose componentwise. -/
theorem conjTranspose_kronecker (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [Matrix.conjTranspose_apply]

/-- Negation on the left factor of a Kronecker product pulls outside. -/
theorem neg_kronecker_left (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp

/-- When `F` is skew-Hermitian (`F ∈ skewAdjoint`) and `H`, `K` are Hermitian, the dilated
Hamiltonian `I_A ⊗ H + i F ⊗ K` is Hermitian (`main.tex:216-220`). -/
theorem dilatedHamiltonian_isHermitian [DecidableEq m] {F : Matrix m m ℂ} {H K : Matrix n n ℂ}
    (hF : F ∈ skewAdjoint (Matrix m m ℂ)) (hH : H.IsHermitian) (hK : K.IsHermitian) :
    (dilatedHamiltonian F H K).IsHermitian := by
  have hF' : Fᴴ = -F := skewAdjoint.mem_iff.mp hF
  rw [Matrix.IsHermitian, dilatedHamiltonian, Matrix.conjTranspose_add, conjTranspose_kronecker,
    Matrix.conjTranspose_one, hH.eq, Matrix.conjTranspose_smul, conjTranspose_kronecker,
    hF', hK.eq, neg_kronecker_left, Complex.star_def, Complex.conj_I, smul_neg, neg_smul, neg_neg]

/-- When `F` is skew-Hermitian and `H`, `K` are Hermitian, the dilated evolution generator
`-i (I_A ⊗ H + i F ⊗ K)` is skew-Hermitian. -/
theorem dilatedEvolutionGen_mem_skewAdjoint [DecidableEq m] {F : Matrix m m ℂ} {H K : Matrix n n ℂ}
    (hF : F ∈ skewAdjoint (Matrix m m ℂ)) (hH : H.IsHermitian) (hK : K.IsHermitian) :
    dilatedEvolutionGen F H K ∈ skewAdjoint (Matrix (m × n) (m × n) ℂ) := by
  rw [skewAdjoint.mem_iff]
  change (dilatedEvolutionGen F H K)ᴴ = -dilatedEvolutionGen F H K
  rw [dilatedEvolutionGen, Matrix.conjTranspose_smul,
    (dilatedHamiltonian_isHermitian hF hH hK).eq, Complex.star_def, map_neg, Complex.conj_I,
    neg_neg, neg_smul, neg_neg]

/-- The ancilla sandwiching operator `((l| ⊗ I) U (|r) ⊗ I))` mapping a composite matrix
`U : Matrix (m × n) (m × n) ℂ` to a system matrix `Matrix n n ℂ` (`main.tex:204`). -/
def ancillaSandwich [Fintype m] (l r : m → ℂ) (U : Matrix (m × n) (m × n) ℂ) :
    Matrix n n ℂ :=
  Matrix.of fun i j ↦ ∑ a : m, ∑ b : m, l a * U (a, i) (b, j) * r b

/-- Entry formula for `ancillaSandwich`. -/
theorem ancillaSandwich_apply [Fintype m] (l r : m → ℂ) (U : Matrix (m × n) (m × n) ℂ)
    (i j : n) :
    ancillaSandwich l r U i j = ∑ a : m, ∑ b : m, l a * U (a, i) (b, j) * r b := by
  unfold ancillaSandwich
  rfl

/-- `ancillaSandwich` acts on a Kronecker product `A ⊗ₖ B` as `(l ⬝ᵥ (A *ᵥ r)) • B`. -/
theorem ancillaSandwich_kronecker [Fintype m] (l r : m → ℂ) (A : Matrix m m ℂ)
    (B : Matrix n n ℂ) :
    ancillaSandwich l r (A ⊗ₖ B) = (l ⬝ᵥ (A *ᵥ r)) • B := by
  ext i j
  rw [ancillaSandwich_apply, Matrix.smul_apply, smul_eq_mul, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Matrix.kronecker_apply]
  ring

/-- Left multiplication by `A ⊗ₖ B` pulls `B` out of `ancillaSandwich` and applies `Aᵀ` to `l`. -/
theorem ancillaSandwich_kronecker_mul [Fintype m] [Fintype n] (l r : m → ℂ)
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) (M : Matrix (m × n) (m × n) ℂ) :
    ancillaSandwich l r ((A ⊗ₖ B) * M) = B * ancillaSandwich (Aᵀ *ᵥ l) r M := by
  ext i j
  rw [ancillaSandwich_apply, Matrix.mul_apply]
  calc
    ∑ a : m, ∑ b : m, l a * (((A ⊗ₖ B) * M) (a, i) (b, j)) * r b
      = ∑ a : m, ∑ b : m, ∑ c : m, ∑ k : n,
          l a * (A a c * B i k * M (c, k) (b, j)) * r b := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.kronecker_apply]
    _ = ∑ k : n, ∑ c : m, ∑ b : m, ∑ a : m,
          B i k * (A a c * l a * M (c, k) (b, j) * r b) := by
        calc
          ∑ a : m, ∑ b : m, ∑ c : m, ∑ k : n,
              l a * (A a c * B i k * M (c, k) (b, j)) * r b
            = ∑ a : m, ∑ b : m, ∑ k : n, ∑ c : m,
                l a * (A a c * B i k * M (c, k) (b, j)) * r b := by
              refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
              exact Finset.sum_comm
          _ = ∑ a : m, ∑ k : n, ∑ b : m, ∑ c : m,
                l a * (A a c * B i k * M (c, k) (b, j)) * r b := by
              refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
          _ = ∑ k : n, ∑ a : m, ∑ b : m, ∑ c : m,
                l a * (A a c * B i k * M (c, k) (b, j)) * r b := Finset.sum_comm
          _ = ∑ k : n, ∑ a : m, ∑ c : m, ∑ b : m,
                l a * (A a c * B i k * M (c, k) (b, j)) * r b := by
              refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
          _ = ∑ k : n, ∑ c : m, ∑ a : m, ∑ b : m,
                l a * (A a c * B i k * M (c, k) (b, j)) * r b := by
              refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
          _ = ∑ k : n, ∑ c : m, ∑ b : m, ∑ a : m,
                B i k * (A a c * l a * M (c, k) (b, j) * r b) := by
              refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
              ring
    _ = ∑ k : n, B i k * ancillaSandwich (Aᵀ *ᵥ l) r M k j := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [ancillaSandwich_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Matrix.transpose_apply]

/-- Left multiplication by `1 ⊗ₖ B` factors out of `ancillaSandwich`. -/
theorem ancillaSandwich_one_kronecker_mul [Fintype m] [Fintype n] [DecidableEq m]
    (l r : m → ℂ) (B : Matrix n n ℂ) (M : Matrix (m × n) (m × n) ℂ) :
    ancillaSandwich l r (((1 : Matrix m m ℂ) ⊗ₖ B) * M) = B * ancillaSandwich l r M := by
  rw [ancillaSandwich_kronecker_mul, Matrix.transpose_one, Matrix.one_mulVec]

/-- `ancillaSandwich` is additive in the matrix argument. -/
theorem ancillaSandwich_add [Fintype m] (l r : m → ℂ)
    (U V : Matrix (m × n) (m × n) ℂ) :
    ancillaSandwich l r (U + V) = ancillaSandwich l r U + ancillaSandwich l r V := by
  ext i j
  simp only [ancillaSandwich_apply, Matrix.add_apply]
  simp_rw [mul_add, add_mul, Finset.sum_add_distrib]

/-- `ancillaSandwich` is `ℝ`-linear in the matrix argument. -/
theorem ancillaSandwich_smul_real [Fintype m] (l r : m → ℂ) (c : ℝ)
    (U : Matrix (m × n) (m × n) ℂ) :
    ancillaSandwich l r (c • U) = c • ancillaSandwich l r U := by
  ext i j
  rw [ancillaSandwich_apply, Matrix.smul_apply, ancillaSandwich_apply, Complex.real_smul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Matrix.smul_apply, Complex.real_smul]
  ring

/-- `ancillaSandwich l r` bundled as a continuous `ℝ`-linear map between L2-operator-normed
matrix spaces. -/
noncomputable def ancillaSandwichCLM [Fintype m] [Fintype n] (l r : m → ℂ) :
    Matrix (m × n) (m × n) ℂ →L[ℝ] Matrix n n ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := ancillaSandwich l r
      map_add' := ancillaSandwich_add l r
      map_smul' := fun c U ↦ ancillaSandwich_smul_real l r c U }

theorem ancillaSandwichCLM_apply [Fintype m] [Fintype n]
    (l r : m → ℂ) (U : Matrix (m × n) (m × n) ℂ) :
    ancillaSandwichCLM l r U = ancillaSandwich l r U := by
  unfold ancillaSandwichCLM
  rfl

private lemma continuous_dilatedEvolutionGen [DecidableEq m]
    (F : Matrix m m ℂ) {H K : ℝ → Matrix n n ℂ} (hH : Continuous H) (hK : Continuous K) :
    Continuous (fun s ↦ dilatedEvolutionGen F (H s) (K s)) := by
  refine continuous_pi fun ⟨a, i⟩ ↦ continuous_pi fun ⟨b, j⟩ ↦ ?_
  have hHij : Continuous (fun s ↦ H s i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hH)
  have hKij : Continuous (fun s ↦ K s i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hK)
  have hfn : (fun s ↦ dilatedEvolutionGen F (H s) (K s) (a, i) (b, j)) =
      fun s ↦ (1 : Matrix m m ℂ) a b * (-Complex.I * H s i j) + F a b * K s i j := by
    funext s
    rw [dilatedEvolutionGen_eq]
    simp
  rw [hfn]
  exact (continuous_const.mul (continuous_const.mul hHij)).add (continuous_const.mul hKij)

private lemma dysonSeriesLeft_mem_unitary_of_skew {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ → Matrix ι ι ℂ} (hp : Continuous p)
    (hskew : ∀ t, p t ∈ skewAdjoint (Matrix ι ι ℂ)) (t : ℝ) :
    TauCeti.dysonSeriesLeft p t ∈ unitary (Matrix ι ι ℂ) := by
  have hop : Continuous (fun s ↦ MulOpposite.op (p s)) :=
    MulOpposite.continuous_op.comp hp
  have hskewOp : ∀ s, star (MulOpposite.op (p s)) = -MulOpposite.op (p s) := fun s ↦ by
    have hps : (p s)ᴴ = -p s := skewAdjoint.mem_iff.mp (hskew s)
    change MulOpposite.op (p s)ᴴ = MulOpposite.op (-p s)
    rw [hps]
  have hu := TauCeti.dysonSeries_mem_unitary hop hskewOp t
  rw [← TauCeti.op_dysonSeriesLeft] at hu
  rcases Unitary.mem_iff.mp hu with ⟨h1, h2⟩
  refine Unitary.mem_iff.mpr ⟨?_, ?_⟩
  · have := congrArg MulOpposite.unop h2
    simpa [MulOpposite.unop_mul, MulOpposite.unop_star] using this
  · have := congrArg MulOpposite.unop h1
    simpa [MulOpposite.unop_mul, MulOpposite.unop_star] using this

/-- Unitarity of the time-ordered dilated evolution propagator generated by
`-i (I_A ⊗ H(s) + i F ⊗ K(s))` whenever `F` is skew-Hermitian and `H(s)`, `K(s)` are continuous
Hermitian matrices (`main.tex:216-220`). -/
theorem dysonSeriesLeft_dilatedEvolutionGen_mem_unitary
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {F : Matrix m m ℂ} {H K : ℝ → Matrix n n ℂ}
    (hF : F ∈ skewAdjoint (Matrix m m ℂ)) (hH : Continuous H) (hK : Continuous K)
    (hH_herm : ∀ s, (H s).IsHermitian) (hK_herm : ∀ s, (K s).IsHermitian) (t : ℝ) :
    TauCeti.dysonSeriesLeft (fun s ↦ dilatedEvolutionGen F (H s) (K s)) t ∈
      unitary (Matrix (m × n) (m × n) ℂ) :=
  dysonSeriesLeft_mem_unitary_of_skew (continuous_dilatedEvolutionGen F hH hK)
    (fun s ↦ dilatedEvolutionGen_mem_skewAdjoint hF (hH_herm s) (hK_herm s)) t

/-- Helper: `MulOpposite.unop` as a continuous `ℝ`-linear map. -/
private noncomputable def unopCLM (B : Type*) [NormedRing B] [NormedAlgebra ℝ B] : Bᵐᵒᵖ →L[ℝ] B :=
  { toLinearMap := (MulOpposite.opLinearEquiv ℝ).symm.toLinearMap
    cont := MulOpposite.continuous_unop }

private lemma unopCLM_apply {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] (x : Bᵐᵒᵖ) :
    unopCLM B x = MulOpposite.unop x := rfl

/-- Helper: the left-ordered `d`-th Dyson term (`MulOpposite.unop` of `dysonTerm` in the opposite
algebra). -/
private noncomputable def dysonTermLeft {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    (p : ℝ → B) (d : ℕ) (t : ℝ) : B :=
  MulOpposite.unop (TauCeti.dysonTerm (fun s ↦ MulOpposite.op (p s)) d t)

private lemma dysonTermLeft_zero {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    (p : ℝ → B) (t : ℝ) : dysonTermLeft p 0 t = 1 := by
  simp [dysonTermLeft]

private lemma dysonTermLeft_succ {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    {p : ℝ → B} (hp : Continuous p) (d : ℕ) (t : ℝ) :
    dysonTermLeft p (d + 1) t = ∫ s in (0 : ℝ)..t, p s * dysonTermLeft p d s := by
  unfold dysonTermLeft
  rw [TauCeti.dysonTerm_succ]
  have hcont : Continuous (fun s ↦ TauCeti.dysonTerm (fun r ↦ MulOpposite.op (p r)) d s *
      MulOpposite.op (p s)) :=
    (TauCeti.continuous_dysonTerm (MulOpposite.continuous_op.comp hp) d).mul
      (MulOpposite.continuous_op.comp hp)
  have hint : IntervalIntegrable
      (fun s ↦ TauCeti.dysonTerm (fun r ↦ MulOpposite.op (p r)) d s * MulOpposite.op (p s))
      MeasureTheory.volume 0 t := hcont.intervalIntegrable 0 t
  have hmap := ContinuousLinearMap.intervalIntegral_comp_comm (unopCLM B) hint
  rw [← unopCLM_apply, ← hmap]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [unopCLM_apply, MulOpposite.unop_mul, MulOpposite.unop_op]

private lemma continuous_dysonTermLeft {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    {p : ℝ → B} (hp : Continuous p) (d : ℕ) : Continuous (dysonTermLeft p d) :=
  MulOpposite.continuous_unop.comp
    (TauCeti.continuous_dysonTerm (MulOpposite.continuous_op.comp hp) d)

private lemma hasSum_dysonSeriesLeft {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] {p : ℝ → B} (hp : Continuous p) (t : ℝ) :
    HasSum (fun d ↦ dysonTermLeft p d t) (TauCeti.dysonSeriesLeft p t) := by
  have hop : Continuous (fun s ↦ MulOpposite.op (p s)) := MulOpposite.continuous_op.comp hp
  have hs := TauCeti.hasSum_dysonSeries hop t
  have hmap := hs.map (unopCLM B) (unopCLM B).continuous
  rw [← TauCeti.op_dysonSeriesLeft, unopCLM_apply, MulOpposite.unop_op] at hmap
  exact hmap

private lemma dotProduct_transpose_pow_mulVec [Fintype m] [DecidableEq m]
    (F : Matrix m m ℂ) (l r : m → ℂ) (k : ℕ) :
    ((Fᵀ ^ k) *ᵥ l) ⬝ᵥ r = l ⬝ᵥ ((F ^ k) *ᵥ r) := by
  rw [← Matrix.transpose_pow, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

private lemma ancillaSandwich_dysonTermLeft [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {F : Matrix m m ℂ} {l r : m → ℂ} (hmom : ∀ k : ℕ, l ⬝ᵥ ((F ^ k) *ᵥ r) = 1)
    {H K : ℝ → Matrix n n ℂ} (hH : Continuous H) (hK : Continuous K) :
    ∀ (d k : ℕ) (t : ℝ),
      ancillaSandwich ((Fᵀ ^ k) *ᵥ l) r
        (dysonTermLeft (fun s ↦ dilatedEvolutionGen F (H s) (K s)) d t) =
      dysonTermLeft (fun s ↦ (-Complex.I) • H s + K s) d t := by
  have hG := continuous_dilatedEvolutionGen F hH hK
  have hA : Continuous (fun s ↦ (-Complex.I) • H s + K s) :=
    (hH.const_smul (-Complex.I)).add hK
  intro d
  induction d with
  | zero =>
    intro k t
    rw [dysonTermLeft_zero, dysonTermLeft_zero, ← Matrix.one_kronecker_one,
      ancillaSandwich_kronecker, Matrix.one_mulVec, dotProduct_transpose_pow_mulVec, hmom k,
      one_smul]
  | succ d ih =>
    intro k t
    rw [dysonTermLeft_succ hG, dysonTermLeft_succ hA]
    have hcontProd : Continuous (fun s ↦
        dilatedEvolutionGen F (H s) (K s) *
          dysonTermLeft (fun s ↦ dilatedEvolutionGen F (H s) (K s)) d s) :=
      hG.mul (continuous_dysonTermLeft hG d)
    have hint : IntervalIntegrable (fun s ↦
        dilatedEvolutionGen F (H s) (K s) *
          dysonTermLeft (fun s ↦ dilatedEvolutionGen F (H s) (K s)) d s)
        MeasureTheory.volume 0 t := hcontProd.intervalIntegrable 0 t
    rw [← ancillaSandwichCLM_apply,
      ← ContinuousLinearMap.intervalIntegral_comp_comm (ancillaSandwichCLM ((Fᵀ ^ k) *ᵥ l) r) hint]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [ancillaSandwichCLM_apply, dilatedEvolutionGen_eq, add_mul, ancillaSandwich_add,
      ancillaSandwich_one_kronecker_mul, ancillaSandwich_kronecker_mul,
      Matrix.mulVec_mulVec, ← pow_succ', ih k s, ih (k + 1) s, ← add_mul]

/-- **Theorem 1** (Moment conditions and exact dilation, `main.tex:196-208`,
`eq:moment-condition`, `eq:dilation-method`):
If a dilation triple `(F, |r), (l|)` satisfies the moment conditions `(l| F^k |r) = 1` for all
`k ≥ 0`, then sandwiching the dilated time-ordered evolution
`T exp(-i ∫₀ᵗ (I_A ⊗ H(s) + i F ⊗ K(s)) ds)` between `(l| ⊗ I` and `|r) ⊗ I` reproduces the
exact target propagator `T exp(∫₀ᵗ (-i H(s) + K(s)) ds)`. -/
theorem moment_conditions_exact_dilation [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {F : Matrix m m ℂ} {l r : m → ℂ} (hmom : ∀ k : ℕ, l ⬝ᵥ ((F ^ k) *ᵥ r) = 1)
    {H K : ℝ → Matrix n n ℂ} (hH : Continuous H) (hK : Continuous K) (t : ℝ) :
    ancillaSandwich l r
        (TauCeti.dysonSeriesLeft (fun s ↦ dilatedEvolutionGen F (H s) (K s)) t) =
      TauCeti.dysonSeriesLeft (fun s ↦ (-Complex.I) • H s + K s) t := by
  have hG := continuous_dilatedEvolutionGen F hH hK
  have hA : Continuous (fun s ↦ (-Complex.I) • H s + K s) :=
    (hH.const_smul (-Complex.I)).add hK
  have hsumG := hasSum_dysonSeriesLeft hG t
  have hsumA := hasSum_dysonSeriesLeft hA t
  have hmap : HasSum (fun d ↦ ancillaSandwichCLM l r
      (dysonTermLeft (fun s ↦ dilatedEvolutionGen F (H s) (K s)) d t))
      (ancillaSandwichCLM l r
        (TauCeti.dysonSeriesLeft (fun s ↦ dilatedEvolutionGen F (H s) (K s)) t)) :=
    hsumG.map (ancillaSandwichCLM l r) (ancillaSandwichCLM l r).continuous
  have hterm : (fun d ↦ ancillaSandwichCLM l r
      (dysonTermLeft (fun s ↦ dilatedEvolutionGen F (H s) (K s)) d t)) =
      (fun d ↦ dysonTermLeft (fun s ↦ (-Complex.I) • H s + K s) d t) := by
    funext d
    have h0 := ancillaSandwich_dysonTermLeft hmom hH hK d 0 t
    simpa [ancillaSandwichCLM_apply, pow_zero, Matrix.one_mulVec] using h0
  rw [hterm, ancillaSandwichCLM_apply] at hmap
  exact hmap.unique hsumA

end AlgebraicDilation

section ContinuousTriple

/-- The continuous ancillary dilation generator `F := p ∂_p + 1/2` (`eq:Ftheta`). -/
noncomputable def continuousF (f : ℝ → ℂ) (p : ℝ) : ℂ :=
  (p : ℂ) * deriv f p + (1 / 2 : ℂ) * f p

theorem continuousF_apply (f : ℝ → ℂ) (p : ℝ) :
    continuousF f p = (p : ℂ) * deriv f p + (1 / 2 : ℂ) * f p := by
  unfold continuousF; rfl

/-- The scaled continuous dilation generator `F_θ := θ F` (`eq:Ftheta`). -/
noncomputable def continuousFTheta (θ : ℝ) (f : ℝ → ℂ) (p : ℝ) : ℂ :=
  (θ : ℂ) * continuousF f p

theorem continuousFTheta_apply (θ : ℝ) (f : ℝ → ℂ) (p : ℝ) :
    continuousFTheta θ f p = (θ : ℂ) * continuousF f p := by
  unfold continuousFTheta; rfl

/-- The exponent `β := 1 / θ - 1 / 2` (`eq:rstate`). -/
noncomputable def betaOfTheta (θ : ℝ) : ℝ :=
  1 / θ - 1 / 2

theorem betaOfTheta_eq (θ : ℝ) : betaOfTheta θ = 1 / θ - 1 / 2 := by
  unfold betaOfTheta; rfl

/-- The continuous ancillary initial profile `|r)(p) := p^β` (`eq:rstate`). -/
noncomputable def continuousR (θ : ℝ) (p : ℝ) : ℂ :=
  ((p ^ betaOfTheta θ : ℝ) : ℂ)

theorem continuousR_apply (θ : ℝ) (p : ℝ) :
    continuousR θ p = ((p ^ betaOfTheta θ : ℝ) : ℂ) := by
  unfold continuousR; rfl

/-- The continuous evaluation functional `(l| f := 2^β f(1/2)` (`eq:rstate`). -/
noncomputable def continuousL (θ : ℝ) (f : ℝ → ℂ) : ℂ :=
  ((2 ^ betaOfTheta θ : ℝ) : ℂ) * f (1 / 2)

theorem continuousL_apply (θ : ℝ) (f : ℝ → ℂ) :
    continuousL θ f = ((2 ^ betaOfTheta θ : ℝ) : ℂ) * f (1 / 2) := by
  unfold continuousL; rfl

/-- **Lemma 2, part 1** (`main.tex:247-258`):
The continuous operator `F = p ∂_p + 1/2` is skew-Hermitian with respect to the `L²(0, 1)` inner
product on functions satisfying `f(1) = g(1) = 0`. -/
theorem continuousF_skewHermitian {f g : ℝ → ℂ}
    (hf : ∀ p ∈ Set.uIcc (0 : ℝ) 1, DifferentiableAt ℝ f p)
    (hg : ∀ p ∈ Set.uIcc (0 : ℝ) 1, DifferentiableAt ℝ g p)
    (hf' : IntervalIntegrable (deriv f) MeasureTheory.volume 0 1)
    (hg' : IntervalIntegrable (deriv g) MeasureTheory.volume 0 1)
    (hf1 : f 1 = 0) (hg1 : g 1 = 0) :
    ∫ p in (0 : ℝ)..1, star (f p) * continuousF g p =
      -(∫ p in (0 : ℝ)..1, star (continuousF f p) * g p) := by
  have hu : ∀ p ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ star (f x) * (x : ℂ))
        (star (deriv f p) * (p : ℂ) + star (f p) * 1) p := by
    intro p hp
    have hstar : HasDerivAt (fun x : ℝ ↦ star (f x)) (star (deriv f p)) p :=
      (hf p hp).hasDerivAt.star
    have hid : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) (1 : ℂ) p :=
      (hasDerivAt_id p).ofReal_comp
    exact hstar.fun_mul hid
  have hv : ∀ p ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (deriv g p) p :=
    fun p hp ↦ (hg p hp).hasDerivAt
  have hf_cont : ContinuousOn f (Set.uIcc 0 1) :=
    fun p hp ↦ (hf p hp).continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn g (Set.uIcc 0 1) :=
    fun p hp ↦ (hg p hp).continuousAt.continuousWithinAt
  have hstarf_cont : ContinuousOn (fun p ↦ star (f p)) (Set.uIcc 0 1) :=
    continuous_star.comp_continuousOn hf_cont
  have hu'_int : IntervalIntegrable
      (fun p : ℝ ↦ star (deriv f p) * (p : ℂ) + star (f p) * 1) MeasureTheory.volume 0 1 := by
    have hconj : IntervalIntegrable (fun p : ℝ ↦ star (deriv f p)) MeasureTheory.volume 0 1 :=
      ⟨Complex.conjCLE.toContinuousLinearMap.integrable_comp hf'.1,
       Complex.conjCLE.toContinuousLinearMap.integrable_comp hf'.2⟩
    have hmul : IntervalIntegrable (fun p : ℝ ↦ star (deriv f p) * (p : ℂ))
        MeasureTheory.volume 0 1 :=
      hconj.mul_continuousOn Complex.continuous_ofReal.continuousOn
    have h2 : IntervalIntegrable (fun p : ℝ ↦ star (f p) * (1 : ℂ)) MeasureTheory.volume 0 1 :=
      (hstarf_cont.mul continuousOn_const).intervalIntegrable
    exact hmul.add h2
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hg'
  have hbdry : star (f 1) * ((1 : ℝ) : ℂ) * g 1 - star (f 0) * ((0 : ℝ) : ℂ) * g 0 = 0 := by
    simp [hf1, hg1]
  rw [hbdry, zero_sub] at hibp
  have hterm1_int : IntervalIntegrable (fun p : ℝ ↦ star (f p) * (p : ℂ) * deriv g p)
      MeasureTheory.volume 0 1 :=
    hg'.continuousOn_mul (hstarf_cont.mul Complex.continuous_ofReal.continuousOn)
  have hterm2_int : IntervalIntegrable (fun p : ℝ ↦ star (f p) * ((1 / 2 : ℂ) * g p))
      MeasureTheory.volume 0 1 :=
    (hstarf_cont.mul (continuousOn_const.mul hg_cont)).intervalIntegrable
  have hrhs1_int : IntervalIntegrable
      (fun p : ℝ ↦ (star (deriv f p) * (p : ℂ) + star (f p) * 1) * g p)
      MeasureTheory.volume 0 1 :=
    hu'_int.mul_continuousOn hg_cont
  have hlhs_eq : (∫ p in (0 : ℝ)..1, star (f p) * continuousF g p) =
      (∫ p in (0 : ℝ)..1, star (f p) * (p : ℂ) * deriv g p) +
        ∫ p in (0 : ℝ)..1, star (f p) * ((1 / 2 : ℂ) * g p) := by
    rw [← intervalIntegral.integral_add hterm1_int hterm2_int]
    refine intervalIntegral.integral_congr fun p _ ↦ ?_
    unfold continuousF
    ring
  rw [hlhs_eq, hibp, neg_add_eq_sub, ← neg_sub,
    ← intervalIntegral.integral_sub hrhs1_int hterm2_int]
  congr 1
  refine intervalIntegral.integral_congr fun p _ ↦ ?_
  unfold continuousF
  simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal, map_div₀, map_one,
    map_ofNat]
  ring

/-- Eigenfunction identity `F_θ |r)(p) = |r)(p)` for `p > 0` (`main.tex:257`). -/
theorem continuousFTheta_r_eq_of_pos {θ p : ℝ} (hθ : θ ≠ 0) (hp : 0 < p) :
    continuousFTheta θ (continuousR θ) p = continuousR θ p := by
  have hderiv_r : HasDerivAt (fun x : ℝ ↦ x ^ betaOfTheta θ)
      (betaOfTheta θ * p ^ (betaOfTheta θ - 1)) p := by
    simpa using Real.hasDerivAt_rpow_const (p := betaOfTheta θ) (Or.inl hp.ne')
  have hderiv_c : HasDerivAt (continuousR θ)
      (((betaOfTheta θ * p ^ (betaOfTheta θ - 1) : ℝ) : ℂ)) p :=
    hderiv_r.ofReal_comp
  rw [continuousFTheta, continuousF, hderiv_c.deriv]
  unfold continuousR
  have hpow : p * p ^ (betaOfTheta θ - 1) = p ^ betaOfTheta θ := by
    conv_lhs => arg 1; rw [← Real.rpow_one p]
    rw [← Real.rpow_add hp]
    ring_nf
  have hval : θ * (p * (betaOfTheta θ * p ^ (betaOfTheta θ - 1)) +
      (1 / 2 : ℝ) * p ^ betaOfTheta θ) = p ^ betaOfTheta θ := by
    have h1 : p * (betaOfTheta θ * p ^ (betaOfTheta θ - 1)) =
        betaOfTheta θ * p ^ betaOfTheta θ := by
      calc p * (betaOfTheta θ * p ^ (betaOfTheta θ - 1))
          = betaOfTheta θ * (p * p ^ (betaOfTheta θ - 1)) := by ring
        _ = betaOfTheta θ * p ^ betaOfTheta θ := by rw [hpow]
    rw [h1, betaOfTheta]
    field_simp [hθ]
    ring
  have hc := congrArg (Complex.ofReal) hval
  simpa [Complex.ofReal_mul, Complex.ofReal_add] using hc

/-- Eigenfunction identity `F_θ |r)(p) = |r)(p)` for all `p ≥ 0` when `0 < θ ≤ 2/3`
(so `β ≥ 1`, ensuring differentiability at `p = 0`). -/
theorem continuousFTheta_r_eq_of_nonneg {θ p : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ 2 / 3)
    (hp : 0 ≤ p) :
    continuousFTheta θ (continuousR θ) p = continuousR θ p := by
  rcases hp.eq_or_lt with rfl | hpos
  · have hβ : 1 ≤ betaOfTheta θ := by
      unfold betaOfTheta
      have h1 : (3 / 2 : ℝ) ≤ 1 / θ := by
        rw [le_div_iff₀ hθ_pos]
        linarith
      linarith
    have hβ_pos : 0 < betaOfTheta θ := by linarith
    have h0 : (0 : ℝ) ^ betaOfTheta θ = 0 := Real.zero_rpow hβ_pos.ne'
    unfold continuousFTheta continuousF continuousR
    simp [h0]
  · exact continuousFTheta_r_eq_of_pos hθ_pos.ne' hpos

/-- Iterated action `(F_θ)^k |r)(p) = |r)(p)` on `(0, ∞)`. -/
theorem continuousFTheta_iterate_r_of_pos {θ : ℝ} (hθ : θ ≠ 0) :
    ∀ (k : ℕ) {p : ℝ}, 0 < p →
      (continuousFTheta θ)^[k] (continuousR θ) p = continuousR θ p := by
  intro k
  induction k with
  | zero => intro p _; rfl
  | succ k ih =>
    intro p hp
    rw [Function.iterate_succ_apply']
    have heq : (continuousFTheta θ)^[k] (continuousR θ) =ᶠ[nhds p] continuousR θ := by
      filter_upwards [eventually_gt_nhds hp] with q hq
      exact ih hq
    have hderiv : deriv ((continuousFTheta θ)^[k] (continuousR θ)) p =
        deriv (continuousR θ) p := heq.deriv_eq
    have hval : (continuousFTheta θ)^[k] (continuousR θ) p = continuousR θ p := ih hp
    rw [continuousFTheta, continuousF, hderiv, hval]
    exact continuousFTheta_r_eq_of_pos hθ hp

/-- **Lemma 2, part 2** (`main.tex:247-258`):
The continuous triple `(F_θ, |r), (l|)` satisfies the exact moment condition
`(l| F_θ^k |r) = 1` for all `k ≥ 0`. -/
theorem continuous_moment_condition {θ : ℝ} (hθ : θ ≠ 0) (k : ℕ) :
    continuousL θ ((continuousFTheta θ)^[k] (continuousR θ)) = 1 := by
  unfold continuousL
  rw [continuousFTheta_iterate_r_of_pos hθ k (by norm_num : (0 : ℝ) < 1 / 2)]
  unfold continuousR
  have hreal : (2 : ℝ) ^ betaOfTheta θ * ((1 / 2 : ℝ) ^ betaOfTheta θ) = 1 := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  exact_mod_cast hreal

end ContinuousTriple

section Witnesses

/-- Non-degenerate witness for `moment_conditions_exact_dilation` (Theorem 1):
a non-diagonal `2 × 2` matrix `F` with `F *ᵥ r ≠ r` yet `(l| F^k |r) = 1` for all `k ≥ 0`,
paired with non-commuting Hermitian `2 × 2` matrices `H` and `K`. -/
theorem exists_exact_dilation_witness :
    ∃ (F : Matrix (Fin 2) (Fin 2) ℂ) (l r : Fin 2 → ℂ)
      (H K : ℝ → Matrix (Fin 2) (Fin 2) ℂ),
      F *ᵥ r ≠ r ∧
      (∀ k : ℕ, l ⬝ᵥ ((F ^ k) *ᵥ r) = 1) ∧
      Continuous H ∧ Continuous K ∧
      (∀ s, (H s).IsHermitian) ∧ (∀ s, (K s).IsHermitian) ∧
      H 0 * K 0 ≠ K 0 * H 0 ∧
      (∀ t : ℝ, ancillaSandwich l r
        (TauCeti.dysonSeriesLeft (fun s ↦ dilatedEvolutionGen F (H s) (K s)) t) =
        TauCeti.dysonSeriesLeft (fun s ↦ (-Complex.I) • H s + K s) t) := by
  let F : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if j = 0 then (1 : ℂ) else 0
  let l : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else 0
  let r : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else 0
  let H : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun _ ↦ Matrix.of fun i j ↦ if i = j then 0 else (1 : ℂ)
  let K : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun _ ↦ Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (-1 : ℂ) else 0
  have hF_sq : F * F = F := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [F, Matrix.mul_apply]
  have hF_pow : ∀ k : ℕ, 1 ≤ k → F ^ k = F := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases k with _ | k
      · simp
      · rw [pow_succ, ih (by omega), hF_sq]
  have hFr : F *ᵥ r ≠ r := by
    intro h
    have h1 := congrFun h 1
    simp [F, r, Matrix.mulVec, dotProduct] at h1
  have hmom : ∀ k : ℕ, l ⬝ᵥ ((F ^ k) *ᵥ r) = 1 := by
    intro k
    rcases k with _ | k
    · simp [l, r, dotProduct]
    · rw [hF_pow (k + 1) (by omega)]
      simp [F, l, r, Matrix.mulVec, dotProduct]
  have hH_herm : ∀ s, (H s).IsHermitian := fun _ ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  have hK_herm : ∀ s, (K s).IsHermitian := fun _ ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [K]
  have hnoncomm : H 0 * K 0 ≠ K 0 * H 0 := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [H, K, Matrix.mul_apply] at h01
  exact ⟨F, l, r, H, K, hFr, hmom, continuous_const, continuous_const, hH_herm, hK_herm,
    hnoncomm, fun t ↦ moment_conditions_exact_dilation hmom continuous_const continuous_const t⟩

/-- Non-degenerate witness for `continuousF_skewHermitian` (Lemma 2):
nonzero smooth functions `f(p) = 1 - p` and `g(p) = (1 - p)^2` vanishing at `p = 1`. -/
theorem exists_continuousF_skewHermitian_witness :
    ∃ (f g : ℝ → ℂ),
      f 0 ≠ 0 ∧ g 0 ≠ 0 ∧ f 1 = 0 ∧ g 1 = 0 ∧
      ∫ p in (0 : ℝ)..1, star (f p) * continuousF g p =
        -(∫ p in (0 : ℝ)..1, star (continuousF f p) * g p) := by
  let f : ℝ → ℂ := fun p ↦ (1 : ℂ) - (p : ℂ)
  let g : ℝ → ℂ := fun p ↦ ((1 : ℂ) - (p : ℂ)) ^ 2
  have hf_diff : ∀ p : ℝ, HasDerivAt f (-1 : ℂ) p := fun p ↦ by
    have h1 : HasDerivAt (fun _ : ℝ ↦ (1 : ℂ)) (0 : ℂ) p := hasDerivAt_const p (1 : ℂ)
    have h2 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) (1 : ℂ) p := (hasDerivAt_id p).ofReal_comp
    simpa [f] using h1.fun_sub h2
  have hg_diff : ∀ p : ℝ, HasDerivAt g (-(2 : ℂ) * ((1 : ℂ) - (p : ℂ))) p := fun p ↦ by
    have h := (hf_diff p).pow 2
    convert h using 1
    ring
  have hf' : IntervalIntegrable (deriv f) MeasureTheory.volume 0 1 := by
    have : deriv f = fun _ ↦ (-1 : ℂ) := funext fun p ↦ (hf_diff p).deriv
    rw [this]
    exact intervalIntegrable_const
  have hg' : IntervalIntegrable (deriv g) MeasureTheory.volume 0 1 := by
    have : deriv g = fun p : ℝ ↦ -(2 : ℂ) * ((1 : ℂ) - (p : ℂ)) :=
      funext fun p ↦ (hg_diff p).deriv
    rw [this]
    exact (continuous_const.mul (continuous_const.sub Complex.continuous_ofReal)).intervalIntegrable
      0 1
  refine ⟨f, g, by simp [f], by simp [g], by simp [f], by simp [g],
    continuousF_skewHermitian (fun p _ ↦ (hf_diff p).differentiableAt)
      (fun p _ ↦ (hg_diff p).differentiableAt) hf' hg' (by simp [f]) (by simp [g])⟩

end Witnesses

end Papers.arxiv_2509_16777
