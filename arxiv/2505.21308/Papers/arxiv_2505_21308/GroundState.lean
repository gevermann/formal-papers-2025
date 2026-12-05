module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lin Lin, "Dissipative Preparation of
   Many-Body Quantum States: Towards Practical Quantum Advantage", arXiv:2505.21308,
   https://arxiv.org/abs/2505.21308, DOI: https://doi.org/10.1063/5.0283315. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2505_21308.Defs
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.Lebesgue.Norm
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Ground State Dissipative Preparation (`arXiv:2505.21308`, §3.1)

This module formalizes the dissipative ground-state preparation protocol from Lin Lin,
*Dissipative Preparation of Many-Body Quantum States: Towards Practical Quantum Advantage*
(`arXiv:2505.21308`, §3.1; Equations `(14)`–`(16)`).

## Main definitions

- `Papers.arxiv_2505_21308.eigenProj`: rank-1 eigenprojector `|ψ_i⟩⟨ψ_i|` of a Hermitian
  Hamiltonian `H`.
- `Papers.arxiv_2505_21308.freqJumpOperator`: frequency-domain jump operator
  `K = ∑_{i,j} f̂(λ_i - λ_j) |ψ_i⟩⟨ψ_i| A |ψ_j⟩⟨ψ_j|` (`eq:jump_operators`, `main.tex:403`).
- `Papers.arxiv_2505_21308.timeJumpOperator`: time-domain Bochner-integral jump operator
  `K = ∫ f(s) e^{iHs} A e^{-iHs} ds` (`eqn:jump_time`, `main.tex:414`).
- `Papers.arxiv_2505_21308.timeDomainFilter`: inverse Fourier filter
  `f(s) = (2π)⁻¹ ∫ f̂(ω) e^{-iωs} dω` (`main.tex:411`).

## Main results

- `exp_smul_eq_sum_eigenProj`: spectral decomposition `exp (z • H) = ∑_i exp (z λ_i) P_i`.
- `timeJumpOperator_eq_freqJumpOperator`, `fourier_timeDomainFilter_eq`,
  `timeJumpOperator_eq_freqJumpOperator_of_fourierFilter`: exact equivalence between time-domain
  and frequency-domain jump operators via Fourier inversion.
- `lindbladian_groundState_eq_zero`, `lindbladFlow_groundState_eq_self`: ground-state stationarity
  under the repaired condition `∀ ω ≥ 0, f̂(ω) = 0`.
- `groundState_not_fixed_point_of_vanish_pos`: concrete `2 × 2` counterexample showing that the
  literal strict inequality `∀ ω > 0, f̂(ω) = 0` (`main.tex:405`) allows `f̂(0) ≠ 0`, under which
  neither `K σ = 0` nor `ℒ(σ) = 0` holds in general.
-/

public section

noncomputable section

open Complex Matrix MeasureTheory
open scoped ComplexOrder FourierTransform Matrix.Norms.L2Operator MatrixOrder Real

namespace Papers.arxiv_2505_21308

/-! ### Private helper lemmas -/

private theorem exp_pi_apply {ι : Type*} [Finite ι] (v : ι → ℂ) (i : ι) :
    NormedSpace.exp v i = Complex.exp (v i) := by
  let _ := Fintype.ofFinite ι
  have h1 := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) v)
  have h2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (v i)
  have heq : (fun n : ℕ ↦ (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i)
      ((n.factorial : ℂ)⁻¹ • v ^ n)) =
      (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • (v i) ^ n) := by
    funext n
    simp
  rw [heq] at h1
  rw [Complex.exp_eq_exp_ℂ]
  exact h1.unique h2

private theorem integrable_finset_sum' {α κ E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset κ) {f : κ → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private theorem fin2_sum_eq {α : Type*} [AddCommMonoid α] {i₀ i₁ : Fin 2} (hne : i₀ ≠ i₁)
    (f : Fin 2 → α) : ∑ k : Fin 2, f k = f i₀ + f i₁ := by
  fin_cases i₀ <;> fin_cases i₁
  · exact absurd rfl hne
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two, add_comm]
  · exact absurd rfl hne

/-! ### Spectral eigenprojectors and matrix exponential decomposition -/

section Eigenprojectors

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The rank-1 spectral eigenprojector `|ψ_i⟩⟨ψ_i|` of a Hermitian matrix `H`. -/
def eigenProj {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (i : ι) : Matrix ι ι ℂ :=
  Cslib.Quantum.pureState (hH.eigenvectorBasis i)

/-- Identification of `eigenProj hH i` with `Cslib.Quantum.pureState (hH.eigenvectorBasis i)`. -/
theorem eigenProj_eq_pureState {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (i : ι) :
    eigenProj hH i = Cslib.Quantum.pureState (hH.eigenvectorBasis i) := by rfl

/-- Matrix entries of `eigenProj hH i` in terms of `hH.eigenvectorUnitary`. -/
theorem eigenProj_apply {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (i a b : ι) :
    eigenProj hH i a b =
      (hH.eigenvectorUnitary : Matrix ι ι ℂ) a i *
        star ((hH.eigenvectorUnitary : Matrix ι ι ℂ) b i) := by
  simp only [eigenProj, Cslib.Quantum.pureState_apply, Matrix.IsHermitian.eigenvectorUnitary_apply]

/-- Every eigenprojector is a pure density matrix. -/
theorem isDensityMatrix_eigenProj {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (i : ι) :
    Cslib.Quantum.IsDensityMatrix (eigenProj hH i) :=
  Cslib.Quantum.isDensityMatrix_pureState (hH.eigenvectorBasis.orthonormal.1 i)

/-- Every eigenprojector is Hermitian. -/
theorem isHermitian_eigenProj {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (i : ι) :
    (eigenProj hH i).IsHermitian :=
  (isDensityMatrix_eigenProj hH i).posSemidef.isHermitian

/-- Dissipator vanishes on an eigenprojector annihilated by `K`. -/
theorem dissipator_eigenProj_eq_zero_of_mulVec_eq_zero {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (K : Matrix ι ι ℂ) {i : ι} (hK : K *ᵥ (hH.eigenvectorBasis i).ofLp = 0) :
    dissipator K (eigenProj hH i) = 0 :=
  dissipator_pureState_eq_zero_of_mulVec_eq_zero K hK

/-- Orthogonality and idempotence of spectral eigenprojectors:
`P_i P_j = δ_{ij} P_i`. -/
theorem eigenProj_mul_eigenProj {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (i j : ι) :
    eigenProj hH i * eigenProj hH j = if i = j then eigenProj hH i else 0 := by
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  have hU' : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hH.eigenvectorUnitary.2
  ext a b
  rw [Matrix.mul_apply]
  have hterm : ∀ x : ι, eigenProj hH i a x * eigenProj hH j x b =
      (U a i * star (U b j)) * (star (U x i) * U x j) := by
    intro x
    rw [eigenProj_apply, eigenProj_apply]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hinner : ∑ x : ι, star (U x i) * U x j = if i = j then 1 else 0 := by
    have hij := congr_fun (congr_fun hU' i) j
    simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using hij
  rw [hinner]
  split_ifs with h
  · subst h; rw [mul_one, eigenProj_apply]
  · simp

/-- Completeness (resolution of the identity) of spectral eigenprojectors: `∑_i P_i = 1`. -/
theorem sum_eigenProj {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    ∑ i : ι, eigenProj hH i = 1 := by
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  have hU : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hH.eigenvectorUnitary.2
  ext a b
  have hab := congr_fun (congr_fun hU a) b
  rw [Matrix.sum_apply]
  simp_rw [eigenProj_apply]
  simpa [U, Matrix.mul_apply, conjTranspose_apply] using hab

/-- Action of `eigenProj hH i` on an eigenvector `|ψ_k⟩`. -/
theorem eigenProj_mulVec_eigenstate {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (i k : ι) :
    eigenProj hH i *ᵥ (hH.eigenvectorBasis k).ofLp =
      if i = k then (hH.eigenvectorBasis k).ofLp else 0 := by
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  have hU' : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hH.eigenvectorUnitary.2
  ext a
  simp only [Matrix.mulVec, dotProduct]
  have hterm : ∀ x : ι, eigenProj hH i a x * (hH.eigenvectorBasis k).ofLp x =
      U a i * (star (U x i) * U x k) := by
    intro x
    rw [eigenProj_apply]
    have hkx : (hH.eigenvectorBasis k).ofLp x = U x k := by
      simp [U]
    rw [hkx]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hinner : ∑ x : ι, star (U x i) * U x k = if i = k then 1 else 0 := by
    have hik := congr_fun (congr_fun hU' i) k
    simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using hik
  rw [hinner]
  split_ifs with h
  · subst h
    rw [mul_one]
    exact hH.eigenvectorUnitary_apply a i
  · simp

/-- Spectral decomposition `H = ∑_i λ_i |ψ_i⟩⟨ψ_i|`. -/
theorem eq_sum_eigenvalues_smul_eigenProj {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    H = ∑ i : ι, (hH.eigenvalues i : ℂ) • eigenProj hH i := by
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  have hUD : Uᴴ * H * U = Matrix.diagonal fun i ↦ (hH.eigenvalues i : ℂ) := by
    have h := hH.conjStarAlgAut_star_eigenvectorUnitary
    simp only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      conjTranspose_conjTranspose] at h
    exact h.trans (by congr 1)
  have hUU : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hH.eigenvectorUnitary.2
  have hH_eq : H = U * (Matrix.diagonal fun i ↦ (hH.eigenvalues i : ℂ)) * Uᴴ := by
    calc H = 1 * H * 1 := by simp
      _ = (U * Uᴴ) * H * (U * Uᴴ) := by rw [hUU]
      _ = U * (Uᴴ * H * U) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal fun i ↦ (hH.eigenvalues i : ℂ)) * Uᴴ := by rw [hUD]
  conv_lhs => rw [hH_eq]
  ext a b
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, eigenProj_apply, conjTranspose_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Spectral formula for the matrix exponential `exp (z • H) = ∑_i exp (z * λ_i) |ψ_i⟩⟨ψ_i|`. -/
theorem exp_smul_eq_sum_eigenProj {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (z : ℂ) :
    NormedSpace.exp (z • H) =
      ∑ i : ι, Complex.exp (z * (hH.eigenvalues i : ℂ)) • eigenProj hH i := by
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  have hUD : Uᴴ * H * U = Matrix.diagonal fun i ↦ (hH.eigenvalues i : ℂ) := by
    have h := hH.conjStarAlgAut_star_eigenvectorUnitary
    simp only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      conjTranspose_conjTranspose] at h
    exact h.trans (by congr 1)
  have hUU : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hH.eigenvectorUnitary.2
  have hU' : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hH.eigenvectorUnitary.2
  have hunit : IsUnit U := ⟨⟨U, Uᴴ, hUU, hU'⟩, rfl⟩
  have hUinv : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv hUU
  have hH_eq : z • H = U * (Matrix.diagonal fun i ↦ z * (hH.eigenvalues i : ℂ)) * U⁻¹ := by
    rw [hUinv]
    have hdiag : z • (Matrix.diagonal fun i ↦ (hH.eigenvalues i : ℂ)) =
        Matrix.diagonal fun i ↦ z * (hH.eigenvalues i : ℂ) := by
      ext a b; by_cases hab : a = b <;> simp [hab]
    rw [← hdiag, ← hUD, Matrix.mul_smul, Matrix.smul_mul]
    calc z • H = z • (1 * H * 1) := by simp
      _ = z • ((U * Uᴴ) * H * (U * Uᴴ)) := by rw [hUU]
      _ = z • (U * (Uᴴ * H * U) * Uᴴ) := by simp only [Matrix.mul_assoc]
  rw [hH_eq, Matrix.exp_conj U _ hunit, hUinv, Matrix.exp_diagonal]
  ext a b
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, eigenProj_apply, conjTranspose_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [exp_pi_apply]
  change U a i * Complex.exp (z * (hH.eigenvalues i : ℂ)) * star (U b i) =
    Complex.exp (z * (hH.eigenvalues i : ℂ)) * (U a i * star (U b i))
  ring

/-- `H` commutes with every eigenprojector `eigenProj hH i`. -/
theorem commute_self_eigenProj {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (i : ι) :
    Commute H (eigenProj hH i) := by
  rw [Commute, SemiconjBy]
  conv_lhs => arg 1; rw [eq_sum_eigenvalues_smul_eigenProj hH]
  conv_rhs => arg 2; rw [eq_sum_eigenvalues_smul_eigenProj hH]
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, eigenProj_mul_eigenProj, eigenProj_mul_eigenProj]
  by_cases hij : j = i
  · subst hij; simp
  · have hji : i ≠ j := Ne.symm hij
    simp [hij, hji]

/-- `H` maps each eigenprojector `eigenProj hH i` to `λ_i • eigenProj hH i`. -/
theorem mul_eigenProj {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (i : ι) :
    H * eigenProj hH i = (hH.eigenvalues i : ℂ) • eigenProj hH i := by
  conv_lhs => arg 1; rw [eq_sum_eigenvalues_smul_eigenProj hH]
  rw [Finset.sum_mul]
  have hterm : ∀ j : ι, ((hH.eigenvalues j : ℂ) • eigenProj hH j) * eigenProj hH i =
      if j = i then (hH.eigenvalues i : ℂ) • eigenProj hH i else 0 := by
    intro j
    rw [Matrix.smul_mul, eigenProj_mul_eigenProj]
    split_ifs with h
    · subst h; rfl
    · simp
  simp_rw [hterm]
  simp

end Eigenprojectors

/-! ### Frequency- and time-domain jump operators and Fourier equivalence (§3.1) -/

section GroundState

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Frequency-domain jump operator
`K = ∑_{i,j} f̂(λ_i - λ_j) |ψ_i⟩⟨ψ_i| A |ψ_j⟩⟨ψ_j|` (`eq:jump_operators`, `main.tex:403`). -/
def freqJumpOperator {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (fhat : ℝ → ℂ)
    (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ i : ι, ∑ j : ι,
    fhat (hH.eigenvalues i - hH.eigenvalues j) • (eigenProj hH i * A * eigenProj hH j)

/-- Sum expansion of `freqJumpOperator` in terms of spectral eigenprojectors. -/
theorem freqJumpOperator_eq_sum {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (fhat : ℝ → ℂ)
    (A : Matrix ι ι ℂ) :
    freqJumpOperator hH fhat A =
      ∑ i : ι, ∑ j : ι,
        fhat (hH.eigenvalues i - hH.eigenvalues j) • (eigenProj hH i * A * eigenProj hH j) := by
  rfl

/-- Time-domain jump operator
`K = ∫_{-∞}^{∞} f(s) e^{iHs} A e^{-iHs} ds` (`eqn:jump_time`, `main.tex:414`). -/
def timeJumpOperator (H : Matrix ι ι ℂ) (f : ℝ → ℂ) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∫ s : ℝ, f s • (NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * A *
    NormedSpace.exp (-(Complex.I * (s : ℂ)) • H))

/-- Bochner integral representation of `timeJumpOperator`. -/
theorem timeJumpOperator_eq_integral (H : Matrix ι ι ℂ) (f : ℝ → ℂ) (A : Matrix ι ι ℂ) :
    timeJumpOperator H f A =
      ∫ s : ℝ, f s • (NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * A *
        NormedSpace.exp (-(Complex.I * (s : ℂ)) • H)) := by
  rfl

/-- Time-domain filter function `f(s) = (2π)⁻¹ ∫ f̂(ω) e^{-iωs} dω` (`main.tex:411`). -/
def timeDomainFilter (fhat : ℝ → ℂ) (s : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ ω : ℝ, fhat ω * Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ))

/-- Action of `freqJumpOperator` on an eigenstate `|ψ_k⟩`. -/
theorem freqJumpOperator_mulVec_eigenstate {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (fhat : ℝ → ℂ) (A : Matrix ι ι ℂ) (k : ι) :
    freqJumpOperator hH fhat A *ᵥ (hH.eigenvectorBasis k).ofLp =
      ∑ i : ι, fhat (hH.eigenvalues i - hH.eigenvalues k) •
        (eigenProj hH i * A) *ᵥ (hH.eigenvectorBasis k).ofLp := by
  unfold freqJumpOperator
  rw [Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.sum_mulVec]
  have hterm : ∀ j : ι,
      (fhat (hH.eigenvalues i - hH.eigenvalues j) • (eigenProj hH i * A * eigenProj hH j)) *ᵥ
        (hH.eigenvectorBasis k).ofLp =
      if j = k then
        fhat (hH.eigenvalues i - hH.eigenvalues k) •
          (eigenProj hH i * A) *ᵥ (hH.eigenvectorBasis k).ofLp
      else 0 := by
    intro j
    rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, eigenProj_mulVec_eigenstate]
    split_ifs with h
    · subst h; rfl
    · simp
  simp_rw [hterm]
  simp

/-- Transition matrix element `⟨ψ_i | K | ψ_j⟩ = f̂(λ_i - λ_j) ⟨ψ_i | A | ψ_j⟩`
(`main.tex:403–408`). -/
theorem freqJumpOperator_matrix_element {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (fhat : ℝ → ℂ) (A : Matrix ι ι ℂ) (i j : ι) :
    star (hH.eigenvectorBasis i).ofLp ⬝ᵥ
        (freqJumpOperator hH fhat A *ᵥ (hH.eigenvectorBasis j).ofLp) =
      fhat (hH.eigenvalues i - hH.eigenvalues j) *
        (star (hH.eigenvectorBasis i).ofLp ⬝ᵥ (A *ᵥ (hH.eigenvectorBasis j).ofLp)) := by
  rw [freqJumpOperator_mulVec_eigenstate, dotProduct_sum]
  have hterm : ∀ k : ι,
      star (hH.eigenvectorBasis i).ofLp ⬝ᵥ
          (fhat (hH.eigenvalues k - hH.eigenvalues j) •
            (eigenProj hH k * A) *ᵥ (hH.eigenvectorBasis j).ofLp) =
      if k = i then
        fhat (hH.eigenvalues i - hH.eigenvalues j) *
          (star (hH.eigenvectorBasis i).ofLp ⬝ᵥ (A *ᵥ (hH.eigenvectorBasis j).ofLp))
      else 0 := by
    intro k
    rw [dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    have hproj : star (hH.eigenvectorBasis i).ofLp ᵥ* eigenProj hH k =
        if k = i then star (hH.eigenvectorBasis i).ofLp else 0 := by
      have hself : (eigenProj hH k)ᴴ = eigenProj hH k := (isHermitian_eigenProj hH k).eq
      have hvec : star (eigenProj hH k *ᵥ (hH.eigenvectorBasis i).ofLp) =
          star (hH.eigenvectorBasis i).ofLp ᵥ* eigenProj hH k := by
        rw [← hself, Matrix.vecMul_conjTranspose, star_star, hself]
      rw [← hvec, eigenProj_mulVec_eigenstate]
      split_ifs <;> simp
    rw [hproj]
    split_ifs with h
    · subst h; rfl
    · simp
  simp_rw [hterm]
  simp

/-- Strictly energy-lowering property: if `f̂(ω) = 0` for all `ω ≥ 0`, then transitions with
`λ_i ≥ λ_j` vanish (`main.tex:405`). -/
theorem freqJumpOperator_matrix_element_eq_zero_of_le {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {fhat : ℝ → ℂ} (hf : ∀ ω : ℝ, 0 ≤ ω → fhat ω = 0) (A : Matrix ι ι ℂ) {i j : ι}
    (hle : hH.eigenvalues j ≤ hH.eigenvalues i) :
    star (hH.eigenvectorBasis i).ofLp ⬝ᵥ
        (freqJumpOperator hH fhat A *ᵥ (hH.eigenvectorBasis j).ofLp) = 0 := by
  rw [freqJumpOperator_matrix_element, hf _ (sub_nonneg.mpr hle), zero_mul]

/-- **Time–frequency equivalence** (`eq:jump_operators` ↔ `eqn:jump_time`, `main.tex:403–415`):
for any Hermitian `H` and integrable `f : ℝ → ℂ`,
`∫ f(s) e^{iHs} A e^{-iHs} ds = ∑_{i,j} f̂(λ_i - λ_j) |ψ_i⟩⟨ψ_i| A |ψ_j⟩⟨ψ_j|`
where `f̂(ω) = ∫ f(s) e^{iωs} ds`. -/
theorem timeJumpOperator_eq_freqJumpOperator {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {f : ℝ → ℂ} (hf : Integrable f) (A : Matrix ι ι ℂ) :
    timeJumpOperator H f A =
      freqJumpOperator hH
        (fun ω ↦ ∫ s : ℝ, f s * Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ))) A := by
  unfold timeJumpOperator freqJumpOperator
  have hexpand : ∀ s : ℝ,
      f s • (NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * A *
        NormedSpace.exp (-(Complex.I * (s : ℂ)) • H)) =
      ∑ i : ι, ∑ j : ι,
        (f s * Complex.exp
          (Complex.I * ((hH.eigenvalues i - hH.eigenvalues j : ℝ) : ℂ) * (s : ℂ))) •
          (eigenProj hH i * A * eigenProj hH j) := by
    intro s
    rw [exp_smul_eq_sum_eigenProj hH (Complex.I * (s : ℂ)),
      exp_smul_eq_sum_eigenProj hH (-(Complex.I * (s : ℂ))),
      Finset.sum_mul, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
    congr 1
    rw [mul_assoc, ← Complex.exp_add]
    have harg : Complex.I * (s : ℂ) * (hH.eigenvalues i : ℂ) +
        -(Complex.I * (s : ℂ)) * (hH.eigenvalues j : ℂ) =
        Complex.I * ((hH.eigenvalues i - hH.eigenvalues j : ℝ) : ℂ) * (s : ℂ) := by
      push_cast; ring
    rw [harg]
  simp_rw [hexpand]
  have hint_term : ∀ i j : ι,
      Integrable (fun s : ℝ ↦
        (f s * Complex.exp
          (Complex.I * ((hH.eigenvalues i - hH.eigenvalues j : ℝ) : ℂ) * (s : ℂ))) •
          (eigenProj hH i * A * eigenProj hH j)) := by
    intro i j
    have hsc : Integrable (fun s : ℝ ↦
        f s * Complex.exp
          (Complex.I * ((hH.eigenvalues i - hH.eigenvalues j : ℝ) : ℂ) * (s : ℂ))) := by
      refine hf.norm.mono' ?_ (Filter.Eventually.of_forall fun s ↦ ?_)
      · exact hf.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))
      · rw [norm_mul]
        have hexp1 : ‖Complex.exp
            (Complex.I * ((hH.eigenvalues i - hH.eigenvalues j : ℝ) : ℂ) * (s : ℂ))‖ = 1 := by
          have harg : Complex.I * ((hH.eigenvalues i - hH.eigenvalues j : ℝ) : ℂ) * (s : ℂ) =
              (((hH.eigenvalues i - hH.eigenvalues j) * s : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [harg, Complex.norm_exp_ofReal_mul_I]
        rw [hexp1, mul_one]
    exact hsc.smul_const _
  rw [MeasureTheory.integral_finsetSum _ fun i _ ↦
    integrable_finset_sum' _ fun j _ ↦ hint_term i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ hint_term i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact integral_smul_const _ _

/-- **Fourier inversion bridge** (`main.tex:411`): for continuous integrable `f̂` with integrable
`timeDomainFilter f̂`, `∫ f(s) e^{iωs} ds = f̂(ω)`. -/
theorem fourier_timeDomainFilter_eq {fhat : ℝ → ℂ} (hcont : Continuous fhat)
    (hfhat : Integrable fhat) (hf : Integrable (timeDomainFilter fhat)) (ω : ℝ) :
    ∫ s : ℝ, timeDomainFilter fhat s * Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)) = fhat ω := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hF_eq : ∀ y : ℝ, (𝓕 fhat) y =
      ∫ u : ℝ, fhat u * Complex.exp (-Complex.I * (u : ℂ) * ((2 * Real.pi * y : ℝ) : ℂ)) := by
    intro y
    rw [Real.fourier_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [smul_eq_mul, mul_comm, RCLike.inner_apply, conj_trivial]
    congr 2
    push_cast
    ring
  have hf_eq : ∀ s : ℝ, timeDomainFilter fhat s =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (𝓕 fhat) ((2 * Real.pi)⁻¹ * s) := by
    intro s
    unfold timeDomainFilter
    congr 1
    rw [hF_eq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    have hmul : 2 * Real.pi * ((2 * Real.pi)⁻¹ * s) = s := by
      field_simp [h2pi_pos.ne']
    rw [hmul]
  have hF_int : Integrable (𝓕 fhat) := by
    have hcomp : Integrable (fun y : ℝ ↦ timeDomainFilter fhat (2 * Real.pi * y)) :=
      hf.comp_mul_left' h2pi_pos.ne'
    have hsm : Integrable (fun y : ℝ ↦ ((2 * Real.pi : ℝ) : ℂ) *
        timeDomainFilter fhat (2 * Real.pi * y)) := hcomp.const_mul _
    refine hsm.congr (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [hf_eq]
    have hcancel : (2 * Real.pi)⁻¹ * (2 * Real.pi * y) = y := by field_simp [h2pi_pos.ne']
    have hne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h2pi_pos.ne'
    rw [hcancel, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  have hinv : (𝓕⁻ (𝓕 fhat)) ω = fhat ω :=
    congr_fun (hcont.fourierInv_fourier_eq hfhat hF_int) ω
  rw [← hinv, Real.fourierInv_eq']
  have hchg := Measure.integral_comp_mul_left (g := fun s : ℝ ↦
      timeDomainFilter fhat s * Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ))) (2 * Real.pi)
  have h2pi_abs : |(2 * Real.pi : ℝ)⁻¹| = (2 * Real.pi)⁻¹ :=
    abs_of_pos (inv_pos.mpr h2pi_pos)
  rw [h2pi_abs] at hchg
  have hscaled : ∫ s : ℝ, timeDomainFilter fhat s * Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)) =
      (2 * Real.pi : ℝ) • ∫ y : ℝ, timeDomainFilter fhat (2 * Real.pi * y) *
        Complex.exp (Complex.I * (ω : ℂ) * ((2 * Real.pi * y : ℝ) : ℂ)) := by
    have h1 := congr_arg (fun z : ℂ ↦ (2 * Real.pi : ℝ) • z) hchg
    rw [smul_smul, mul_inv_cancel₀ h2pi_pos.ne', one_smul] at h1
    exact h1.symm
  rw [hscaled, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [hf_eq, Complex.real_smul, smul_eq_mul, RCLike.inner_apply, conj_trivial]
  have hcancel : (2 * Real.pi)⁻¹ * (2 * Real.pi * y) = y := by field_simp [h2pi_pos.ne']
  have hne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h2pi_pos.ne'
  rw [hcancel]
  have hcancel_c : ((2 * Real.pi : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ hne
  have harg : Complex.I * (ω : ℂ) * ((2 * Real.pi * y : ℝ) : ℂ) =
      ((2 * Real.pi * (ω * y) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg]
  calc ((2 * Real.pi : ℝ) : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (𝓕 fhat) y *
          Complex.exp (((2 * Real.pi * (ω * y) : ℝ) : ℂ) * Complex.I))
      = (((2 * Real.pi : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)⁻¹) *
          (Complex.exp (((2 * Real.pi * (ω * y) : ℝ) : ℂ) * Complex.I) * (𝓕 fhat) y) := by ring
    _ = Complex.exp (((2 * Real.pi * (ω * y) : ℝ) : ℂ) * Complex.I) * (𝓕 fhat) y := by
          rw [hcancel_c, one_mul]

/-- **Full Fourier-filter equivalence** (`main.tex:403–415`): when `f(s)` is defined by
`timeDomainFilter fhat`,
`timeJumpOperator H (timeDomainFilter fhat) A = freqJumpOperator hH fhat A`. -/
theorem timeJumpOperator_eq_freqJumpOperator_of_fourierFilter {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) {fhat : ℝ → ℂ} (hcont : Continuous fhat) (hfhat : Integrable fhat)
    (hf : Integrable (timeDomainFilter fhat)) (A : Matrix ι ι ℂ) :
    timeJumpOperator H (timeDomainFilter fhat) A = freqJumpOperator hH fhat A := by
  rw [timeJumpOperator_eq_freqJumpOperator hH hf A]
  congr 1
  funext ω
  exact fourier_timeDomainFilter_eq hcont hfhat hf ω

/-- **Ground-state annihilation** (repaired boundary condition `∀ ω ≥ 0, f̂(ω) = 0`;
`main.tex:405`): if `i₀` attains the minimum eigenvalue of `H` and `f̂(ω) = 0` for all `ω ≥ 0`,
then `K |ψ_{i₀}⟩ = 0`. -/
theorem freqJumpOperator_mulVec_groundState_eq_zero {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {fhat : ℝ → ℂ} (hf : ∀ ω : ℝ, 0 ≤ ω → fhat ω = 0) (A : Matrix ι ι ℂ) {i₀ : ι}
    (hmin : ∀ i : ι, hH.eigenvalues i₀ ≤ hH.eigenvalues i) :
    freqJumpOperator hH fhat A *ᵥ (hH.eigenvectorBasis i₀).ofLp = 0 := by
  rw [freqJumpOperator_mulVec_eigenstate]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [hf _ (sub_nonneg.mpr (hmin i)), zero_smul]

/-- **Ground-state stationarity under Lindblad dynamics** (`eq:lindblad_ground`,
`main.tex:405, 418`): for any ground state `|ψ_{i₀}⟩` of `H` and frequency filter vanishing on
`[0, ∞)`, `ℒ(|ψ_{i₀}⟩⟨ψ_{i₀}|) = 0`. -/
theorem lindbladian_groundState_eq_zero {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {fhat : ℝ → ℂ} (hf : ∀ ω : ℝ, 0 ≤ ω → fhat ω = 0) (A : Matrix ι ι ℂ) {i₀ : ι}
    (hmin : ∀ i : ι, hH.eigenvalues i₀ ≤ hH.eigenvalues i) :
    lindbladian H {()} (fun _ : Unit ↦ freqJumpOperator hH fhat A) (eigenProj hH i₀) = 0 := by
  rw [lindbladian_apply, Finset.sum_singleton]
  have hcoh : coherentLindbladian H (eigenProj hH i₀) = 0 :=
    coherentLindbladian_pureState_eq_zero_of_eigenvector hH (by
      simpa [Complex.real_smul] using hH.mulVec_eigenvectorBasis i₀)
  have hdiss : dissipator (freqJumpOperator hH fhat A) (eigenProj hH i₀) = 0 :=
    dissipator_eigenProj_eq_zero_of_mulVec_eq_zero hH _
      (freqJumpOperator_mulVec_groundState_eq_zero hH hf A hmin)
  rw [hcoh, hdiss, add_zero]

/-- Ground state `|ψ_{i₀}⟩⟨ψ_{i₀}|` is a fixed point of the continuous-time flow `e^{t ℒ}` for
all `t : ℝ` (`main.tex:405, 418`). -/
theorem lindbladFlow_groundState_eq_self {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {fhat : ℝ → ℂ} (hf : ∀ ω : ℝ, 0 ≤ ω → fhat ω = 0) (A : Matrix ι ι ℂ) {i₀ : ι}
    (hmin : ∀ i : ι, hH.eigenvalues i₀ ≤ hH.eigenvalues i) (t : ℝ) :
    lindbladFlow H {()} (fun _ : Unit ↦ freqJumpOperator hH fhat A) t (eigenProj hH i₀) =
      eigenProj hH i₀ :=
  lindbladFlow_eq_self_of_lindbladian_eq_zero H {()} _
    (lindbladian_groundState_eq_zero hH hf A hmin) t

/-- **Formalization-note counterexample to the strict inequality `ω > 0` at `main.tex:405`**:
there exist a `2 × 2` Hermitian Hamiltonian `H` with a non-degenerate ground state `|ψ_{i₀}⟩`
(`λ_{i₀} < λ_j` for `j ≠ i₀`), a Hermitian coupling matrix `A`, and a filter function `f̂`
satisfying `∀ ω > 0, f̂(ω) = 0` such that neither `K |ψ_{i₀}⟩⟨ψ_{i₀}| = 0` nor
`ℒ(|ψ_{i₀}⟩⟨ψ_{i₀}|) = 0` holds. -/
theorem groundState_not_fixed_point_of_vanish_pos :
    ∃ (H A : Matrix (Fin 2) (Fin 2) ℂ) (hH : H.IsHermitian) (fhat : ℝ → ℂ) (i₀ : Fin 2),
      A.IsHermitian ∧
      (∀ j : Fin 2, j ≠ i₀ → hH.eigenvalues i₀ < hH.eigenvalues j) ∧
      (∀ ω : ℝ, 0 < ω → fhat ω = 0) ∧
      freqJumpOperator hH fhat A * eigenProj hH i₀ ≠ 0 ∧
      lindbladian H {()} (fun _ : Unit ↦ freqJumpOperator hH fhat A) (eigenProj hH i₀) ≠ 0 := by
  let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (0 : ℂ) else 1
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    congr 1; funext i; fin_cases i <;> simp
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j : Fin 2 ↦
    if i = 1 ∧ j = 1 then (0 : ℂ) else 1
  have hA : A.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  let fhat : ℝ → ℂ := fun ω ↦ if 0 < ω then 0 else 1
  have hf : ∀ ω : ℝ, 0 < ω → fhat ω = 0 := fun ω hω ↦ by simp [fhat, hω]
  have hsum_eig : hH.eigenvalues 0 + hH.eigenvalues 1 = 1 := by
    have htr := congr_arg Complex.re hH.trace_eq_sum_eigenvalues
    simp [H, Matrix.trace, Fin.sum_univ_two] at htr
    linarith
  have hsq_eig : hH.eigenvalues 0 ^ 2 + hH.eigenvalues 1 ^ 2 = 1 := by
    have hH2 : H * H = H := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [H, Matrix.mul_apply, Fin.sum_univ_two]
    have htr2 : (H * H).trace = ∑ i : Fin 2, ((hH.eigenvalues i : ℂ) ^ 2) := by
      have hH2_spec : H * H = ∑ i : Fin 2, ((hH.eigenvalues i : ℂ) ^ 2) • eigenProj hH i := by
        conv_lhs => arg 2; rw [eq_sum_eigenvalues_smul_eigenProj hH]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.mul_smul, mul_eigenProj hH i, smul_smul, sq]
      rw [hH2_spec, trace_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [trace_smul, (isDensityMatrix_eigenProj hH i).trace_eq_one, smul_eq_mul, mul_one]
    rw [hH2] at htr2
    have hre := congr_arg Complex.re htr2
    simp [H, Matrix.trace, Fin.sum_univ_two, sq] at hre
    linarith
  have hprod_eig : hH.eigenvalues 0 * hH.eigenvalues 1 = 0 := by nlinarith
  have hcases : (hH.eigenvalues 0 = 0 ∧ hH.eigenvalues 1 = 1) ∨
      (hH.eigenvalues 0 = 1 ∧ hH.eigenvalues 1 = 0) := by
    rcases mul_eq_zero.mp hprod_eig with h0 | h1
    · left; exact ⟨h0, by linarith⟩
    · right; exact ⟨by linarith, h1⟩
  obtain ⟨i₀, i₁, hne, he0, he1⟩ :
      ∃ i₀ i₁ : Fin 2, i₀ ≠ i₁ ∧ hH.eigenvalues i₀ = 0 ∧ hH.eigenvalues i₁ = 1 := by
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact ⟨0, 1, by decide, h0, h1⟩
    · exact ⟨1, 0, by decide, h1, h0⟩
  have hmin : ∀ j : Fin 2, j ≠ i₀ → hH.eigenvalues i₀ < hH.eigenvalues j := by
    intro j hj
    have hj1 : j = i₁ := by
      fin_cases i₀ <;> fin_cases i₁ <;> fin_cases j <;> simp_all
    rw [hj1, he0, he1]; norm_num
  have hψ0_1 : (hH.eigenvectorBasis i₀).ofLp 1 = 0 := by
    have hv := congr_fun (hH.mulVec_eigenvectorBasis i₀) 1
    simpa [H, Matrix.mulVec, dotProduct, Fin.sum_univ_two, he0] using hv
  have hψ1_0 : (hH.eigenvectorBasis i₁).ofLp 0 = 0 := by
    have hv := congr_fun (hH.mulVec_eigenvectorBasis i₁) 0
    simpa [H, Matrix.mulVec, dotProduct, Fin.sum_univ_two, he1] using hv.symm
  have hψ0_norm : ‖(hH.eigenvectorBasis i₀).ofLp 0‖ = 1 := by
    have hn := hH.eigenvectorBasis.orthonormal.1 i₀
    have hsq : ‖hH.eigenvectorBasis i₀‖ ^ 2 = 1 := by rw [hn, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hψ0_1, norm_zero, zero_pow two_ne_zero,
      add_zero] at hsq
    nlinarith [norm_nonneg ((hH.eigenvectorBasis i₀).ofLp 0)]
  have hψ1_norm : ‖(hH.eigenvectorBasis i₁).ofLp 1‖ = 1 := by
    have hn := hH.eigenvectorBasis.orthonormal.1 i₁
    have hsq : ‖hH.eigenvectorBasis i₁‖ ^ 2 = 1 := by rw [hn, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hψ1_0, norm_zero, zero_pow two_ne_zero,
      zero_add] at hsq
    nlinarith [norm_nonneg ((hH.eigenvectorBasis i₁).ofLp 1)]
  have hψ0_0_ne : (hH.eigenvectorBasis i₀).ofLp 0 ≠ 0 := by
    intro h; rw [h, norm_zero] at hψ0_norm; norm_num at hψ0_norm
  have hψ1_1_ne : (hH.eigenvectorBasis i₁).ofLp 1 ≠ 0 := by
    intro h; rw [h, norm_zero] at hψ1_norm; norm_num at hψ1_norm
  let K := freqJumpOperator hH fhat A
  have hK00 : star (hH.eigenvectorBasis i₀).ofLp ⬝ᵥ (K *ᵥ (hH.eigenvectorBasis i₀).ofLp) ≠ 0 := by
    rw [freqJumpOperator_matrix_element]
    have hf0 : fhat (hH.eigenvalues i₀ - hH.eigenvalues i₀) = 1 := by simp [fhat]
    rw [hf0, one_mul]
    have hA00 : star (hH.eigenvectorBasis i₀).ofLp ⬝ᵥ (A *ᵥ (hH.eigenvectorBasis i₀).ofLp) =
        star ((hH.eigenvectorBasis i₀).ofLp 0) * (hH.eigenvectorBasis i₀).ofLp 0 := by
      simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hψ0_1]
    rw [hA00]
    exact mul_ne_zero (star_ne_zero.mpr hψ0_0_ne) hψ0_0_ne
  have hK01 : star (hH.eigenvectorBasis i₀).ofLp ⬝ᵥ (K *ᵥ (hH.eigenvectorBasis i₁).ofLp) ≠ 0 := by
    rw [freqJumpOperator_matrix_element]
    have hfneg : fhat (hH.eigenvalues i₀ - hH.eigenvalues i₁) = 1 := by
      rw [he0, he1]; norm_num [fhat]
    rw [hfneg, one_mul]
    have hA01 : star (hH.eigenvectorBasis i₀).ofLp ⬝ᵥ (A *ᵥ (hH.eigenvectorBasis i₁).ofLp) =
        star ((hH.eigenvectorBasis i₀).ofLp 0) * (hH.eigenvectorBasis i₁).ofLp 1 := by
      simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hψ1_0]
    rw [hA01]
    exact mul_ne_zero (star_ne_zero.mpr hψ0_0_ne) hψ1_1_ne
  have hK10 : star (hH.eigenvectorBasis i₁).ofLp ⬝ᵥ (K *ᵥ (hH.eigenvectorBasis i₀).ofLp) = 0 := by
    rw [freqJumpOperator_matrix_element]
    have hfpos : fhat (hH.eigenvalues i₁ - hH.eigenvalues i₀) = 0 := by
      rw [he0, he1]; norm_num [fhat]
    rw [hfpos, zero_mul]
  have hKσ_ne : K * eigenProj hH i₀ ≠ 0 := by
    intro h0
    have hv : (K * eigenProj hH i₀) *ᵥ (hH.eigenvectorBasis i₀).ofLp = 0 := by rw [h0]; simp
    rw [← Matrix.mulVec_mulVec, eigenProj_mulVec_eigenstate] at hv
    simp only [↓reduceIte] at hv
    exact hK00 (by rw [hv, dotProduct_zero])
  have hLσ_ne : lindbladian H {()} (fun _ : Unit ↦ K) (eigenProj hH i₀) ≠ 0 := by
    intro h0
    have hcoh : coherentLindbladian H (eigenProj hH i₀) = 0 :=
      coherentLindbladian_pureState_eq_zero_of_eigenvector hH (by
        simpa [Complex.real_smul] using hH.mulVec_eigenvectorBasis i₀)
    rw [lindbladian_apply, Finset.sum_singleton, hcoh, zero_add, dissipator_apply] at h0
    have hpair : star (hH.eigenvectorBasis i₁).ofLp ⬝ᵥ
        ((K * eigenProj hH i₀ * Kᴴ -
          (2⁻¹ : ℂ) • (Kᴴ * K * eigenProj hH i₀ + eigenProj hH i₀ * (Kᴴ * K))) *ᵥ
          (hH.eigenvectorBasis i₀).ofLp) = 0 := by
      rw [h0]; simp
    let c₀ : ℂ := star (hH.eigenvectorBasis i₀).ofLp ⬝ᵥ (K *ᵥ (hH.eigenvectorBasis i₀).ofLp)
    have hKψ0 : K *ᵥ (hH.eigenvectorBasis i₀).ofLp = c₀ • (hH.eigenvectorBasis i₀).ofLp := by
      have hdecomp : K *ᵥ (hH.eigenvectorBasis i₀).ofLp =
          (∑ k : Fin 2, eigenProj hH k) *ᵥ (K *ᵥ (hH.eigenvectorBasis i₀).ofLp) := by
        rw [sum_eigenProj hH, Matrix.one_mulVec]
      rw [hdecomp, Matrix.sum_mulVec]
      have hproj_v : ∀ k : Fin 2, eigenProj hH k *ᵥ (K *ᵥ (hH.eigenvectorBasis i₀).ofLp) =
          (star (hH.eigenvectorBasis k).ofLp ⬝ᵥ (K *ᵥ (hH.eigenvectorBasis i₀).ofLp)) •
            (hH.eigenvectorBasis k).ofLp := by
        intro k
        ext a
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Pi.star_apply,
          eigenProj_apply]
        have heq : (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) a k =
            (hH.eigenvectorBasis k).ofLp a := hH.eigenvectorUnitary_apply a k
        have hsum : ∑ x : Fin 2,
            (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) a k *
              star ((hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) x k) *
              (∑ y : Fin 2, K x y * (hH.eigenvectorBasis i₀).ofLp y) =
            (hH.eigenvectorBasis k).ofLp a *
              ∑ x : Fin 2, star ((hH.eigenvectorBasis k).ofLp x) *
                (∑ y : Fin 2, K x y * (hH.eigenvectorBasis i₀).ofLp y) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [heq, hH.eigenvectorUnitary_apply x k]
          ring
        rw [hsum, mul_comm]
      simp_rw [hproj_v]
      rw [fin2_sum_eq hne, hK10, zero_smul, add_zero]
    have hterm1 : star (hH.eigenvectorBasis i₁).ofLp ⬝ᵥ
        ((K * eigenProj hH i₀ * Kᴴ) *ᵥ (hH.eigenvectorBasis i₀).ofLp) = 0 := by
      have h1 : star (hH.eigenvectorBasis i₁).ofLp ᵥ* (K * eigenProj hH i₀) = 0 := by
        ext b
        simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, Matrix.mul_apply, eigenProj_apply,
          Pi.star_apply]
        have hr : ∑ x : Fin 2, star ((hH.eigenvectorBasis i₁).ofLp x) *
            ∑ y : Fin 2, K x y *
              ((hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) y i₀ *
                star ((hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) b i₀)) =
            (star (hH.eigenvectorBasis i₁).ofLp ⬝ᵥ (K *ᵥ (hH.eigenvectorBasis i₀).ofLp)) *
              star ((hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) b i₀) := by
          simp only [Matrix.mulVec, dotProduct, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          rw [hH.eigenvectorUnitary_apply y i₀]
          ring
        rw [hr, hK10, zero_mul]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, h1, zero_dotProduct]
    have hterm3 : star (hH.eigenvectorBasis i₁).ofLp ⬝ᵥ
        ((eigenProj hH i₀ * (Kᴴ * K)) *ᵥ (hH.eigenvectorBasis i₀).ofLp) = 0 := by
      have h1 : star (hH.eigenvectorBasis i₁).ofLp ᵥ* eigenProj hH i₀ = 0 := by
        have hself : (eigenProj hH i₀)ᴴ = eigenProj hH i₀ := (isHermitian_eigenProj hH i₀).eq
        have hv : star (eigenProj hH i₀ *ᵥ (hH.eigenvectorBasis i₁).ofLp) =
            star (hH.eigenvectorBasis i₁).ofLp ᵥ* eigenProj hH i₀ := by
          rw [← hself, Matrix.vecMul_conjTranspose, star_star, hself]
        rw [← hv, eigenProj_mulVec_eigenstate]
        simp [hne]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, h1, zero_dotProduct]
    have hterm2 : star (hH.eigenvectorBasis i₁).ofLp ⬝ᵥ
        ((Kᴴ * K * eigenProj hH i₀) *ᵥ (hH.eigenvectorBasis i₀).ofLp) =
        c₀ * star (star (hH.eigenvectorBasis i₀).ofLp ⬝ᵥ
          (K *ᵥ (hH.eigenvectorBasis i₁).ofLp)) := by
      rw [← Matrix.mulVec_mulVec, eigenProj_mulVec_eigenstate]
      simp only [↓reduceIte]
      rw [← Matrix.mulVec_mulVec, hKψ0, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      congr 1
      calc star (hH.eigenvectorBasis i₁).ofLp ⬝ᵥ (Kᴴ *ᵥ (hH.eigenvectorBasis i₀).ofLp)
          = (star (hH.eigenvectorBasis i₁).ofLp ᵥ* Kᴴ) ⬝ᵥ (hH.eigenvectorBasis i₀).ofLp :=
            Matrix.dotProduct_mulVec _ _ _
        _ = star (K *ᵥ (hH.eigenvectorBasis i₁).ofLp) ⬝ᵥ (hH.eigenvectorBasis i₀).ofLp := by
            rw [Matrix.vecMul_conjTranspose, star_star]
        _ = star (star (hH.eigenvectorBasis i₀).ofLp ⬝ᵥ
              (K *ᵥ (hH.eigenvectorBasis i₁).ofLp)) := by
            simp [dotProduct, mul_comm]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_smul,
      dotProduct_add, hterm1, hterm2, hterm3, add_zero, smul_eq_mul, zero_sub, neg_eq_zero,
      mul_eq_zero] at hpair
    rcases hpair with hhalf | hprod
    · norm_num at hhalf
    · rcases mul_eq_zero.mp hprod with hc0 | hc1
      · exact hK00 hc0
      · exact hK01 (star_eq_zero.mp hc1)
  exact ⟨H, A, hH, fhat, i₀, hA, hmin, hf, hKσ_ne, hLσ_ne⟩

end GroundState

end Papers.arxiv_2505_21308
