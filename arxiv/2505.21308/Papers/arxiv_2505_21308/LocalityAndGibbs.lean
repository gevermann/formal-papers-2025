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
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2505_21308.Defs
public import Papers.arxiv_2505_21308.GroundState
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra
import Mathlib.Analysis.SpecificLimits.Normed
import Papers.arxiv_2505_21308.Stinespring
import TauCeti.Analysis.CStarAlgebra.Action.Gibbs
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Locality, Quasi-Locality, Frustration-Free Parent Hamiltonians, and KMS Detailed Balance
(`arXiv:2505.21308`, §§3.2–3.3)

This module formalizes the structural results on local vs. quasi-local jump operators (§3.2,
Equations `(17)`–`(19)`) and classical/quantum KMS detailed balance for Gibbs state preparation
(§3.3, Equations `(17')`–`(19')` / `eqn:freq_jump`–`eqn:lindblad_dll`) from Lin Lin,
*Dissipative Preparation of Many-Body Quantum States: Towards Practical Quantum Advantage*
(`arXiv:2505.21308`, `main.tex:432–507`).

## Main definitions

- `Papers.arxiv_2505_21308.parentHamiltonian`: frustration-free parent Hamiltonian
  `ℋ = ∑_j K_j† K_j` (`main.tex:445`).
- `Papers.arxiv_2505_21308.IsSupportedOn`, `IsKLocal`, `latticeBall`, `IsQuasiLocal`:
  exact `k`-locality, geometric balls `ℬ_j(r)`, and exponentially decaying quasi-locality on
  quantum spin algebras via `TauCeti.QuantumSpin.inclusion` (`eqn:quasi_local`,
  `main.tex:439–455`).
- `Papers.arxiv_2505_21308.pauliX`, `pauliY`, `pauliZ`, `siteOp`, `tfim1DHamiltonian`,
  `expDecaySiteSum`: Pauli operators, single-site embeddings, the 1D transverse-field Ising model
  (`eqn:TFIM_1D`, `main.tex:441`), and the exponentially decaying spin-chain quasi-local operator
  (`main.tex:455`).
- `Papers.arxiv_2505_21308.SatisfiesClassicalDBC`: classical Markov detailed balance condition
  (`main.tex:474`).
- `Papers.arxiv_2505_21308.freqDependentJump`, `ckgLindbladian`: frequency-dependent jump
  operator `K(ω)` (`eqn:freq_jump`, `main.tex:484`) and continuous-frequency Lindbladian
  (`eqn:lindblad_ckg`, `main.tex:488`).
- `Papers.arxiv_2505_21308.kmsInner`, `SatisfiesKMSDBC`, `kmsSimilarityTransform`: KMS inner
  product `Tr(σ^{1/2} X† σ^{1/2} Y)`, KMS detailed balance condition (`main.tex:479–496`), and
  the KMS similarity transformation `X ↦ σ^{-1/4} ℒ(σ^{1/4} X σ^{1/4}) σ^{-1/4}` (`main.tex:500`).

## Main results

- `parentHamiltonian_mulVec_eq_zero_iff`, `dissipator_pureState_expectation`,
  `exists_smul_of_sum_dissipator_pureState_eq_zero`: frustration-free zero-energy ground-state
  equivalence and pure-state dissipator stationarity characterization (`eqn:annihilation_cond`,
  `main.tex:434–445`).
- `IsKLocal.conjTranspose_mul_self`, `isKLocal_tfim1D_terms`, `quasiLocal_truncation_bound`,
  `isQuasiLocal_expDecaySiteSum`: `k`-locality of `K_j† K_j` and 1D TFIM terms, exponential
  truncation error bound for quasi-local operators, and quasi-locality of `∑_k e^{-μ d(k,j)} X_k`.
- `classicalDBC_mulVec_eq_zero`: classical detailed balance implies stationarity `L π = 0`.
- `freqDependentJump_eq_sum`: eigenbasis expansion of `K(ω)`.
- `lindbladian_eq_zero_of_satisfiesKMSDBC`, `gksl_gibbs_eq_zero_of_satisfiesKMSDBC`:
  KMS detailed balance implies stationarity `ℒ(σ) = 0` (in particular for the Gibbs state `σ_β`).
- `satisfiesKMSDBC_iff_isHermitian_kmsSimilarityTransform`,
  `eigenvalue_im_eq_zero_of_satisfiesKMSDBC`: exact equivalence between KMS detailed balance and
  Hermiticity of the similarity-transformed superoperator `σ^{-1/4} ℒ(σ^{1/4} · σ^{1/4}) σ^{-1/4}`,
  yielding reality of all Liouvillian eigenvalues (`main.tex:500`).
-/

public section

noncomputable section

open Complex Matrix MeasureTheory Filter
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2505_21308

/-! ### Private helper lemmas -/

private theorem star_dotProduct_self_re {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    (star v ⬝ᵥ v).re = ∑ a : ι, ‖v a‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem star_dotProduct_self_im {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    (star v ⬝ᵥ v).im = 0 := by
  simp only [dotProduct, Pi.star_apply, Complex.im_sum, Complex.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im, Finset.sum_const_zero]

private theorem eq_zero_of_star_dotProduct_self_eq_zero {ι : Type*} [Fintype ι] {v : ι → ℂ}
    (h : star v ⬝ᵥ v = 0) : v = 0 := by
  have hre : ∑ a : ι, ‖v a‖ ^ 2 = 0 := by
    rw [← star_dotProduct_self_re, h, Complex.zero_re]
  ext a
  have ha : ‖v a‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg ‖v i‖).mp hre a (Finset.mem_univ a)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ha)

private theorem pureState_mulVec {ι : Type*} [Fintype ι] (ψ : EuclideanSpace ℂ ι) (v : ι → ℂ) :
    Cslib.Quantum.pureState ψ *ᵥ v = (star ψ.ofLp ⬝ᵥ v) • ψ.ofLp := by
  ext a
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Pi.star_apply,
    Cslib.Quantum.pureState_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

private theorem star_dotProduct_self_eq_one {ι : Type*} [Fintype ι] {ψ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) : star ψ.ofLp ⬝ᵥ ψ.ofLp = 1 := by
  have him : (star ψ.ofLp ⬝ᵥ ψ.ofLp).im = 0 := star_dotProduct_self_im ψ.ofLp
  have hre : (star ψ.ofLp ⬝ᵥ ψ.ofLp).re = 1 := by
    rw [star_dotProduct_self_re, ← EuclideanSpace.norm_sq_eq, hψ, one_pow]
  exact Complex.ext hre him

private theorem trace_conjTranspose_mul_self_re {ι : Type*} [Fintype ι] (Z : Matrix ι ι ℂ) :
    ((Zᴴ * Z).trace).re = ∑ i : ι, ∑ j : ι, ‖Z j i‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply,
    Complex.re_sum, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem eq_zero_of_trace_conjTranspose_mul_self_eq_zero {ι : Type*} [Fintype ι]
    {Z : Matrix ι ι ℂ} (h : (Zᴴ * Z).trace = 0) : Z = 0 := by
  have hre : ∑ i : ι, ∑ j : ι, ‖Z j i‖ ^ 2 = 0 := by
    rw [← trace_conjTranspose_mul_self_re, h, Complex.zero_re]
  ext j i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
    Finset.sum_nonneg fun b _ ↦ sq_nonneg ‖Z b a‖).mp hre i (Finset.mem_univ i)
  have hj := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
    sq_nonneg ‖Z b i‖).mp hi j (Finset.mem_univ j)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)

/-! ### Pure-state annihilation and frustration-free parent Hamiltonians (§3.2) -/

section ParentHamiltonian

variable {ι : Type*} [Fintype ι]

/-- The frustration-free parent Hamiltonian `ℋ = ∑_j K_j† K_j` associated with a finite family
of jump operators `K` (`main.tex:445`). -/
def parentHamiltonian {α : Type*} (s : Finset α) (K : α → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ j ∈ s, (K j)ᴴ * K j

/-- The parent Hamiltonian `∑_j K_j† K_j` is Hermitian. -/
theorem isHermitian_parentHamiltonian {α : Type*} (s : Finset α) (K : α → Matrix ι ι ℂ) :
    (parentHamiltonian s K).IsHermitian := by
  rw [Matrix.IsHermitian, parentHamiltonian, conjTranspose_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [conjTranspose_mul, conjTranspose_conjTranspose]

/-- The parent Hamiltonian `∑_j K_j† K_j` is positive semidefinite. -/
theorem posSemidef_parentHamiltonian {α : Type*} (s : Finset α) (K : α → Matrix ι ι ℂ) :
    (parentHamiltonian s K).PosSemidef := by
  rw [parentHamiltonian]
  exact Finset.sum_induction _ (fun M : Matrix ι ι ℂ ↦ M.PosSemidef)
    (fun _ _ hA hB ↦ hA.add hB) Matrix.PosSemidef.zero
    (fun j _ ↦ Matrix.posSemidef_conjTranspose_mul_self (K j))

/-- Quadratic form of the parent Hamiltonian:
`⟨ψ | ℋ | ψ⟩ = ∑_j ‖K_j ψ‖²`. -/
theorem dotProduct_parentHamiltonian_mulVec {α : Type*} (s : Finset α) (K : α → Matrix ι ι ℂ)
    (ψ : ι → ℂ) :
    star ψ ⬝ᵥ (parentHamiltonian s K *ᵥ ψ) =
      ∑ j ∈ s, star (K j *ᵥ ψ) ⬝ᵥ (K j *ᵥ ψ) := by
  rw [parentHamiltonian, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]

/-- **Frustration-free ground-state characterization** (`eqn:annihilation_cond`, `main.tex:445`):
a vector `ψ` is a zero-energy ground state of `ℋ = ∑_j K_j† K_j` if and only if it is
simultaneously annihilated by every jump operator `K_j`. -/
theorem parentHamiltonian_mulVec_eq_zero_iff {α : Type*} (s : Finset α) (K : α → Matrix ι ι ℂ)
    (ψ : ι → ℂ) :
    parentHamiltonian s K *ᵥ ψ = 0 ↔ ∀ j ∈ s, K j *ᵥ ψ = 0 := by
  refine ⟨fun h0 j hj ↦ ?_, fun hall ↦ ?_⟩
  · have hq : star ψ ⬝ᵥ (parentHamiltonian s K *ᵥ ψ) = 0 := by rw [h0, dotProduct_zero]
    rw [dotProduct_parentHamiltonian_mulVec] at hq
    have hre : ∑ k ∈ s, (star (K k *ᵥ ψ) ⬝ᵥ (K k *ᵥ ψ)).re = 0 := by
      rw [← Complex.re_sum, hq, Complex.zero_re]
    have hnonneg : ∀ k ∈ s, 0 ≤ (star (K k *ᵥ ψ) ⬝ᵥ (K k *ᵥ ψ)).re := fun k _ ↦ by
      rw [star_dotProduct_self_re]
      exact Finset.sum_nonneg fun a _ ↦ sq_nonneg _
    have hj_re : (star (K j *ᵥ ψ) ⬝ᵥ (K j *ᵥ ψ)).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hre j hj
    exact eq_zero_of_star_dotProduct_self_eq_zero
      (Complex.ext hj_re (star_dotProduct_self_im _))
  · rw [parentHamiltonian, Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [← Matrix.mulVec_mulVec, hall j hj, Matrix.mulVec_zero]

/-- **Pythagorean expectation formula for a single dissipator on a pure state**:
for any unit vector `ψ`,
`⟨ψ | ℒ_K(|ψ⟩⟨ψ|) | ψ⟩ = -‖(K - ⟨ψ, Kψ⟩ I) ψ‖²`. -/
theorem dissipator_pureState_expectation (K : Matrix ι ι ℂ) {ψ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) :
    let c : ℂ := star ψ.ofLp ⬝ᵥ (K *ᵥ ψ.ofLp)
    let w : ι → ℂ := K *ᵥ ψ.ofLp - c • ψ.ofLp
    star ψ.ofLp ⬝ᵥ (dissipator K (Cslib.Quantum.pureState ψ) *ᵥ ψ.ofLp) = -(star w ⬝ᵥ w) := by
  intro c w
  have h1 : star ψ.ofLp ⬝ᵥ ψ.ofLp = 1 := star_dotProduct_self_eq_one hψ
  have hPψ : Cslib.Quantum.pureState ψ *ᵥ ψ.ofLp = ψ.ofLp := by
    rw [pureState_mulVec, h1, one_smul]
  have hterm1 : star ψ.ofLp ⬝ᵥ ((K * Cslib.Quantum.pureState ψ * Kᴴ) *ᵥ ψ.ofLp) = star c * c := by
    have hKh : star ψ.ofLp ⬝ᵥ (Kᴴ *ᵥ ψ.ofLp) = star c := by
      calc star ψ.ofLp ⬝ᵥ (Kᴴ *ᵥ ψ.ofLp)
          = (star ψ.ofLp ᵥ* Kᴴ) ⬝ᵥ ψ.ofLp := Matrix.dotProduct_mulVec _ _ _
        _ = star (K *ᵥ ψ.ofLp) ⬝ᵥ ψ.ofLp := by rw [Matrix.vecMul_conjTranspose, star_star]
        _ = star (star ψ.ofLp ⬝ᵥ (K *ᵥ ψ.ofLp)) := by simp [dotProduct, mul_comm]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, pureState_mulVec, hKh,
      Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  have hterm2 : star ψ.ofLp ⬝ᵥ ((Kᴴ * K * Cslib.Quantum.pureState ψ) *ᵥ ψ.ofLp) =
      star (K *ᵥ ψ.ofLp) ⬝ᵥ (K *ᵥ ψ.ofLp) := by
    rw [← Matrix.mulVec_mulVec, hPψ, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_conjTranspose, star_star]
  have hterm3 : star ψ.ofLp ⬝ᵥ ((Cslib.Quantum.pureState ψ * (Kᴴ * K)) *ᵥ ψ.ofLp) =
      star (K *ᵥ ψ.ofLp) ⬝ᵥ (K *ᵥ ψ.ofLp) := by
    have hP_left : star ψ.ofLp ᵥ* Cslib.Quantum.pureState ψ = star ψ.ofLp := by
      have hself : (Cslib.Quantum.pureState ψ)ᴴ = Cslib.Quantum.pureState ψ :=
        (Cslib.Quantum.isDensityMatrix_pureState hψ).posSemidef.isHermitian.eq
      rw [← hself, Matrix.vecMul_conjTranspose, star_star, hPψ]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hP_left, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
  have hLHS : star ψ.ofLp ⬝ᵥ (dissipator K (Cslib.Quantum.pureState ψ) *ᵥ ψ.ofLp) =
      star c * c - star (K *ᵥ ψ.ofLp) ⬝ᵥ (K *ᵥ ψ.ofLp) := by
    rw [dissipator_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
      dotProduct_sub, dotProduct_smul, dotProduct_add, hterm1, hterm2, hterm3, smul_eq_mul]
    ring
  have hRHS : star w ⬝ᵥ w = star (K *ᵥ ψ.ofLp) ⬝ᵥ (K *ᵥ ψ.ofLp) - star c * c := by
    have hvc : star (K *ᵥ ψ.ofLp) ⬝ᵥ ψ.ofLp = star c := by
      simp [c, dotProduct, mul_comm]
    simp only [w, star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, h1, hvc, mul_one]
    have hcv : star ψ.ofLp ⬝ᵥ (K *ᵥ ψ.ofLp) = c := rfl
    rw [hcv]
    ring
  rw [hLHS, hRHS]
  ring

/-- **Pure-state dissipator stationarity converse** (`eqn:annihilation_cond`, `main.tex:434–436`):
if a pure state `|ψ⟩⟨ψ|` is stationary under the dissipative part `∑_j ℒ_{K_j}`, then `|ψ⟩` is
a simultaneous eigenvector of every `K_j` (and if `⟨ψ | K_j | ψ⟩ = 0`, then `K_j |ψ⟩ = 0`). -/
theorem exists_smul_of_sum_dissipator_pureState_eq_zero {α : Type*} (s : Finset α)
    (K : α → Matrix ι ι ℂ) {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    (hstat : ∑ j ∈ s, dissipator (K j) (Cslib.Quantum.pureState ψ) = 0) :
    ∀ j ∈ s, K j *ᵥ ψ.ofLp = (star ψ.ofLp ⬝ᵥ (K j *ᵥ ψ.ofLp)) • ψ.ofLp := by
  have hq : star ψ.ofLp ⬝ᵥ
      ((∑ j ∈ s, dissipator (K j) (Cslib.Quantum.pureState ψ)) *ᵥ ψ.ofLp) = 0 := by
    rw [hstat, Matrix.zero_mulVec, dotProduct_zero]
  rw [Matrix.sum_mulVec, dotProduct_sum] at hq
  have hsum : ∑ j ∈ s, -(star (K j *ᵥ ψ.ofLp - (star ψ.ofLp ⬝ᵥ (K j *ᵥ ψ.ofLp)) • ψ.ofLp) ⬝ᵥ
      (K j *ᵥ ψ.ofLp - (star ψ.ofLp ⬝ᵥ (K j *ᵥ ψ.ofLp)) • ψ.ofLp)) = 0 := by
    simpa only [dissipator_pureState_expectation _ hψ] using hq
  rw [Finset.sum_neg_distrib, neg_eq_zero] at hsum
  intro j hj
  have hre : ∑ k ∈ s, (star (K k *ᵥ ψ.ofLp - (star ψ.ofLp ⬝ᵥ (K k *ᵥ ψ.ofLp)) • ψ.ofLp) ⬝ᵥ
      (K k *ᵥ ψ.ofLp - (star ψ.ofLp ⬝ᵥ (K k *ᵥ ψ.ofLp)) • ψ.ofLp)).re = 0 := by
    rw [← Complex.re_sum, hsum, Complex.zero_re]
  have hnonneg : ∀ k ∈ s, 0 ≤ (star (K k *ᵥ ψ.ofLp - (star ψ.ofLp ⬝ᵥ (K k *ᵥ ψ.ofLp)) • ψ.ofLp) ⬝ᵥ
      (K k *ᵥ ψ.ofLp - (star ψ.ofLp ⬝ᵥ (K k *ᵥ ψ.ofLp)) • ψ.ofLp)).re := fun k _ ↦ by
    rw [star_dotProduct_self_re]
    exact Finset.sum_nonneg fun a _ ↦ sq_nonneg _
  have hj_re := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hre j hj
  exact sub_eq_zero.mp (eq_zero_of_star_dotProduct_self_eq_zero
    (Complex.ext hj_re (star_dotProduct_self_im _)))

end ParentHamiltonian

/-! ### `k`-locality, 1D TFIM, geometric balls, and quasi-locality (§3.2, `main.tex:439–455`) -/

section LocalityAndQuasiLocality

variable {L Q : Type*} [DecidableEq L] [Fintype Q] [DecidableEq Q]

/-- An operator on the spin algebra `Matrix (Λ → Q) (Λ → Q) ℂ` is **supported on** `S ⊆ Λ`
if it lies in the range of the canonical local-algebra inclusion
`TauCeti.QuantumSpin.inclusion hS`. -/
@[expose] def IsSupportedOn {Λ : Finset L} (S : Finset L) (hS : S ⊆ Λ)
    (O : Matrix (Λ → Q) (Λ → Q) ℂ) : Prop :=
  ∃ O_loc : Matrix (S → Q) (S → Q) ℂ, O = TauCeti.QuantumSpin.inclusion hS O_loc

/-- Support monotonicity: an operator supported on `S₁` is supported on any larger `S₂ ⊆ Λ`. -/
theorem IsSupportedOn.mono {Λ S₁ S₂ : Finset L} {h₁ : S₁ ⊆ Λ} {h₂ : S₂ ⊆ Λ} (h₁₂ : S₁ ⊆ S₂)
    {O : Matrix (Λ → Q) (Λ → Q) ℂ} (hO : IsSupportedOn S₁ h₁ O) :
    IsSupportedOn S₂ h₂ O := by
  rcases hO with ⟨O_loc, rfl⟩
  exact ⟨TauCeti.QuantumSpin.inclusion h₁₂ O_loc,
    (TauCeti.QuantumSpin.inclusion_inclusion h₁₂ h₂ O_loc).symm⟩

/-- `0` is supported on any subregion `S ⊆ Λ`. -/
theorem isSupportedOn_zero {Λ S : Finset L} (hS : S ⊆ Λ) :
    IsSupportedOn (Q := Q) S hS 0 :=
  ⟨0, (map_zero _).symm⟩

/-- Operators supported on `S` are closed under addition. -/
theorem IsSupportedOn.add {Λ S : Finset L} {hS : S ⊆ Λ} {O₁ O₂ : Matrix (Λ → Q) (Λ → Q) ℂ}
    (h₁ : IsSupportedOn S hS O₁) (h₂ : IsSupportedOn S hS O₂) :
    IsSupportedOn S hS (O₁ + O₂) := by
  rcases h₁ with ⟨A, rfl⟩
  rcases h₂ with ⟨B, rfl⟩
  exact ⟨A + B, (map_add _ A B).symm⟩

/-- Operators supported on `S` are closed under scalar multiplication. -/
theorem IsSupportedOn.smul {Λ S : Finset L} {hS : S ⊆ Λ} (c : ℂ)
    {O : Matrix (Λ → Q) (Λ → Q) ℂ} (hO : IsSupportedOn S hS O) :
    IsSupportedOn S hS (c • O) := by
  rcases hO with ⟨A, rfl⟩
  exact ⟨c • A, (map_smul _ c A).symm⟩

/-- Operators supported on `S` are closed under multiplication. -/
theorem IsSupportedOn.mul {Λ S : Finset L} {hS : S ⊆ Λ} {O₁ O₂ : Matrix (Λ → Q) (Λ → Q) ℂ}
    (h₁ : IsSupportedOn S hS O₁) (h₂ : IsSupportedOn S hS O₂) :
    IsSupportedOn S hS (O₁ * O₂) := by
  rcases h₁ with ⟨A, rfl⟩
  rcases h₂ with ⟨B, rfl⟩
  exact ⟨A * B, (map_mul _ A B).symm⟩

/-- Operators supported on `S` are closed under conjugate transpose. -/
theorem IsSupportedOn.conjTranspose {Λ S : Finset L} {hS : S ⊆ Λ}
    {O : Matrix (Λ → Q) (Λ → Q) ℂ} (hO : IsSupportedOn S hS O) :
    IsSupportedOn S hS Oᴴ := by
  rcases hO with ⟨A, rfl⟩
  exact ⟨Aᴴ, (map_star (TauCeti.QuantumSpin.inclusion hS) A).symm⟩

/-- **Canonical `k`-locality** (`main.tex:439`): an operator `O` on the finite spin lattice `Λ`
is `k`-local if it acts nontrivially on some subset `S ⊆ Λ` of cardinality at most `k`. -/
@[expose] def IsKLocal (Λ : Finset L) (k : ℕ) (O : Matrix (Λ → Q) (Λ → Q) ℂ) : Prop :=
  ∃ (S : Finset L) (hS : S ⊆ Λ), S.card ≤ k ∧ IsSupportedOn S hS O

/-- Monotonicity of `k`-locality (`main.tex:443`: e.g. 1-local operators are also 2-local). -/
theorem IsKLocal.mono {Λ : Finset L} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {O : Matrix (Λ → Q) (Λ → Q) ℂ} (hO : IsKLocal Λ k₁ O) : IsKLocal Λ k₂ O := by
  rcases hO with ⟨S, hS, hcard, hsupp⟩
  exact ⟨S, hS, hcard.trans hk, hsupp⟩

/-- Scalar multiples of a `k`-local operator remain `k`-local. -/
theorem IsKLocal.smul {Λ : Finset L} {k : ℕ} (c : ℂ) {O : Matrix (Λ → Q) (Λ → Q) ℂ}
    (hO : IsKLocal Λ k O) : IsKLocal Λ k (c • O) := by
  rcases hO with ⟨S, hS, hcard, hsupp⟩
  exact ⟨S, hS, hcard, hsupp.smul c⟩

/-- **Parent-Hamiltonian locality** (`main.tex:445`): if `K` is `k`-local, then `K† K` is
`k`-local (supported on the exact same subset of `≤ k` sites). -/
theorem IsKLocal.conjTranspose_mul_self {Λ : Finset L} {k : ℕ} {K : Matrix (Λ → Q) (Λ → Q) ℂ}
    (hK : IsKLocal Λ k K) : IsKLocal Λ k (Kᴴ * K) := by
  rcases hK with ⟨S, hS, hcard, hsupp⟩
  exact ⟨S, hS, hcard, hsupp.conjTranspose.mul hsupp⟩

/-- Sum of operators supported on `S₁` and `S₂` is `(k₁ + k₂)`-local (`main.tex:443`: e.g.
`V = X₁ + Y₂` is 2-local). -/
theorem IsKLocal.add {Λ : Finset L} {k₁ k₂ : ℕ} {O₁ O₂ : Matrix (Λ → Q) (Λ → Q) ℂ}
    (h₁ : IsKLocal Λ k₁ O₁) (h₂ : IsKLocal Λ k₂ O₂) :
    IsKLocal Λ (k₁ + k₂) (O₁ + O₂) := by
  rcases h₁ with ⟨S₁, hS₁, hc₁, hs₁⟩
  rcases h₂ with ⟨S₂, hS₂, hc₂, hs₂⟩
  have hU : S₁ ∪ S₂ ⊆ Λ := Finset.union_subset hS₁ hS₂
  refine ⟨S₁ ∪ S₂, hU, (Finset.card_union_le S₁ S₂).trans (Nat.add_le_add hc₁ hc₂), ?_⟩
  exact (hs₁.mono Finset.subset_union_left).add (hs₂.mono Finset.subset_union_right)

/-- Product of a `k₁`-local and `k₂`-local operator is `(k₁ + k₂)`-local. -/
theorem IsKLocal.mul {Λ : Finset L} {k₁ k₂ : ℕ} {O₁ O₂ : Matrix (Λ → Q) (Λ → Q) ℂ}
    (h₁ : IsKLocal Λ k₁ O₁) (h₂ : IsKLocal Λ k₂ O₂) :
    IsKLocal Λ (k₁ + k₂) (O₁ * O₂) := by
  rcases h₁ with ⟨S₁, hS₁, hc₁, hs₁⟩
  rcases h₂ with ⟨S₂, hS₂, hc₂, hs₂⟩
  have hU : S₁ ∪ S₂ ⊆ Λ := Finset.union_subset hS₁ hS₂
  refine ⟨S₁ ∪ S₂, hU, (Finset.card_union_le S₁ S₂).trans (Nat.add_le_add hc₁ hc₂), ?_⟩
  exact (hs₁.mono Finset.subset_union_left).mul (hs₂.mono Finset.subset_union_right)

/-- Canonical equivalence between configurations on a singleton site `{i}` and the local Hilbert
space basis `Q`. -/
def singletonConfigEquiv (i : L) : (({i} : Finset L) → Q) ≃ Q where
  toFun f := f ⟨i, Finset.mem_singleton_self i⟩
  invFun q _ := q
  left_inv f := by
    ext ⟨x, hx⟩
    have hx' : x = i := Finset.mem_singleton.mp hx
    subst hx'
    rfl
  right_inv _ := rfl

/-- Embed a single-site operator `M : Matrix Q Q ℂ` at site `i ∈ Λ` into the many-body spin
algebra `Matrix (Λ → Q) (Λ → Q) ℂ`. -/
def siteOp {Λ : Finset L} {i : L} (hi : i ∈ Λ) (M : Matrix Q Q ℂ) :
    Matrix (Λ → Q) (Λ → Q) ℂ :=
  TauCeti.QuantumSpin.inclusion (Finset.singleton_subset_iff.mpr hi)
    (M.submatrix (singletonConfigEquiv i) (singletonConfigEquiv i))

/-- Entrywise evaluation of `siteOp`: acts as `M` at site `i` and as the identity off `i`. -/
theorem siteOp_apply {Λ : Finset L} {i : L} (hi : i ∈ Λ) (M : Matrix Q Q ℂ) (σ τ : Λ → Q) :
    siteOp hi M σ τ =
      if ∀ x : Λ, (x : L) ≠ i → σ x = τ x then M (σ ⟨i, hi⟩) (τ ⟨i, hi⟩) else 0 := by
  simp [siteOp, TauCeti.QuantumSpin.inclusion_apply, singletonConfigEquiv, Finset.restrict₂_def]

/-- Every single-site operator `siteOp hi M` is supported on `{i}`. -/
theorem isSupportedOn_siteOp {Λ : Finset L} {i : L} (hi : i ∈ Λ) (M : Matrix Q Q ℂ) :
    IsSupportedOn {i} (Finset.singleton_subset_iff.mpr hi) (siteOp hi M) :=
  ⟨M.submatrix (singletonConfigEquiv i) (singletonConfigEquiv i), rfl⟩

/-- Every single-site operator is `1`-local. -/
theorem isKLocal_siteOp {Λ : Finset L} {i : L} (hi : i ∈ Λ) (M : Matrix Q Q ℂ) :
    IsKLocal Λ 1 (siteOp hi M) :=
  ⟨{i}, Finset.singleton_subset_iff.mpr hi, by simp, isSupportedOn_siteOp hi M⟩

/-- `siteOp` preserves Hermiticity. -/
theorem isHermitian_siteOp {Λ : Finset L} {i : L} (hi : i ∈ Λ) {M : Matrix Q Q ℂ}
    (hM : M.IsHermitian) : (siteOp hi M).IsHermitian := by
  rw [Matrix.IsHermitian, siteOp, ← Matrix.star_eq_conjTranspose, ← map_star]
  congr 1
  ext a b
  simpa [Matrix.star_eq_conjTranspose, conjTranspose_apply] using congr_fun (congr_fun hM.eq _) _

/-- `siteOp` preserves membership in the unitary group. -/
theorem siteOp_mem_unitaryGroup {Λ : Finset L} {i : L} (hi : i ∈ Λ) {M : Matrix Q Q ℂ}
    (hM : M ∈ Matrix.unitaryGroup Q ℂ) : siteOp hi M ∈ Matrix.unitaryGroup (Λ → Q) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff'] at hM ⊢
  rw [siteOp, ← map_star, ← map_mul, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, ← Matrix.star_eq_conjTranspose,
    hM, Matrix.submatrix_one_equiv, map_one]

/-- Pauli `X` matrix. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Matrix entries of Pauli `X`. -/
theorem pauliX_eq_of : pauliX = !![0, 1; 1, 0] := by rfl

/-- Pauli `Y` matrix. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- Matrix entries of Pauli `Y`. -/
theorem pauliY_eq_of : pauliY = !![0, -Complex.I; Complex.I, 0] := by rfl

/-- Pauli `Z` matrix. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Matrix entries of Pauli `Z`. -/
theorem pauliZ_eq_of : pauliZ = !![1, 0; 0, -1] := by rfl

/-- Pauli `X` is Hermitian. -/
theorem isHermitian_pauliX : pauliX.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX]

/-- Pauli `Y` is Hermitian. -/
theorem isHermitian_pauliY : pauliY.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY]

/-- Pauli `Z` is Hermitian. -/
theorem isHermitian_pauliZ : pauliZ.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ]

/-- Pauli `X` is unitary. -/
theorem pauliX_mem_unitaryGroup : pauliX ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]

/-- Pauli `Z` is unitary. -/
theorem pauliZ_mem_unitaryGroup : pauliZ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

/-- **One-dimensional transverse-field Ising model (TFIM) Hamiltonian**
(`eqn:TFIM_1D`, `main.tex:441`):
`H = -g ∑_{i=1}^n Z_i - J ∑_{i=1}^{n-1} X_i X_{i+1}`. -/
def tfim1DHamiltonian (n : ℕ) (g J : ℝ) :
    Matrix (↥(Finset.univ : Finset (Fin n)) → Fin 2)
      (↥(Finset.univ : Finset (Fin n)) → Fin 2) ℂ :=
  ((-g : ℝ) : ℂ) • ∑ i : Fin n, siteOp (Finset.mem_univ i) pauliZ +
  ((-J : ℝ) : ℂ) • ∑ i : Fin (n - 1),
    siteOp (Finset.mem_univ (⟨i.1, by omega⟩ : Fin n)) pauliX *
      siteOp (Finset.mem_univ (⟨i.1 + 1, by omega⟩ : Fin n)) pauliX

/-- Sum formula for `tfim1DHamiltonian`. -/
theorem tfim1DHamiltonian_eq_sum (n : ℕ) (g J : ℝ) :
    tfim1DHamiltonian n g J =
      ((-g : ℝ) : ℂ) • ∑ i : Fin n, siteOp (Finset.mem_univ i) pauliZ +
      ((-J : ℝ) : ℂ) • ∑ i : Fin (n - 1),
        siteOp (Finset.mem_univ (⟨i.1, by omega⟩ : Fin n)) pauliX *
          siteOp (Finset.mem_univ (⟨i.1 + 1, by omega⟩ : Fin n)) pauliX := by
  rfl

/-- The 1D TFIM Hamiltonian is Hermitian for all `g, J : ℝ`. -/
theorem isHermitian_tfim1DHamiltonian (n : ℕ) (g J : ℝ) :
    (tfim1DHamiltonian n g J).IsHermitian := by
  rw [Matrix.IsHermitian, tfim1DHamiltonian, conjTranspose_add, conjTranspose_smul,
    conjTranspose_smul, conjTranspose_sum, conjTranspose_sum]
  simp only [Complex.star_def, Complex.conj_ofReal]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun i _ ↦
      (isHermitian_siteOp (Finset.mem_univ i) isHermitian_pauliZ).eq
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdisj : Disjoint ({(⟨i.1, by omega⟩ : Fin n)} : Finset (Fin n))
        {(⟨i.1 + 1, by omega⟩ : Fin n)} := by
      simp [Fin.ext_iff]
    have hcomm := TauCeti.QuantumSpin.commute_inclusion_inclusion
      (Finset.singleton_subset_iff.mpr (Finset.mem_univ (⟨i.1, by omega⟩ : Fin n)))
      (Finset.singleton_subset_iff.mpr (Finset.mem_univ (⟨i.1 + 1, by omega⟩ : Fin n)))
      hdisj
      (pauliX.submatrix (singletonConfigEquiv _) (singletonConfigEquiv _))
      (pauliX.submatrix (singletonConfigEquiv _) (singletonConfigEquiv _))
    rw [conjTranspose_mul,
      (isHermitian_siteOp (Finset.mem_univ (⟨i.1 + 1, by omega⟩ : Fin n)) isHermitian_pauliX).eq,
      (isHermitian_siteOp (Finset.mem_univ (⟨i.1, by omega⟩ : Fin n)) isHermitian_pauliX).eq]
    exact hcomm.symm.eq

/-- Every field term `-g Z_i` and interaction term `-J X_i X_{i+1}` in the 1D TFIM Hamiltonian is
`2`-local (`main.tex:441–443`). -/
theorem isKLocal_tfim1D_terms (n : ℕ) (g J : ℝ) :
    (∀ i : Fin n, IsKLocal (Finset.univ : Finset (Fin n)) 2
      (((-g : ℝ) : ℂ) • siteOp (Finset.mem_univ i) pauliZ)) ∧
    (∀ i : Fin (n - 1), IsKLocal (Finset.univ : Finset (Fin n)) 2
      (((-J : ℝ) : ℂ) •
        (siteOp (Finset.mem_univ (⟨i.1, by omega⟩ : Fin n)) pauliX *
          siteOp (Finset.mem_univ (⟨i.1 + 1, by omega⟩ : Fin n)) pauliX))) := by
  refine ⟨fun i ↦ ((isKLocal_siteOp (Finset.mem_univ i) pauliZ).mono (by decide)).smul _,
    fun i ↦ ?_⟩
  exact ((isKLocal_siteOp (Finset.mem_univ (⟨i.1, by omega⟩ : Fin n)) pauliX).mul
    (isKLocal_siteOp (Finset.mem_univ (⟨i.1 + 1, by omega⟩ : Fin n)) pauliX)).smul _

end LocalityAndQuasiLocality

section LatticeBalls

variable {L : Type*}

/-- Geometric ball `ℬ_j(r) = {x ∈ Λ | dist x j ≤ r}` around site `j` of radius `r`
(`main.tex:450`; see `README.md` `## Formalization Notes` regarding the `r - 1` vs. `r` typo
in the prose alongside `ℬ_j(0) = {j}`). -/
def latticeBall (dist : L → L → ℕ) (Λ : Finset L) (j : L) (r : ℕ) : Finset L :=
  Λ.filter fun x ↦ dist x j ≤ r

/-- Every geometric ball `ℬ_j(r)` is a subset of the lattice `Λ`. -/
theorem latticeBall_subset (dist : L → L → ℕ) (Λ : Finset L) (j : L) (r : ℕ) :
    latticeBall dist Λ j r ⊆ Λ :=
  Finset.filter_subset _ _

/-- At radius `0`, `ℬ_j(0) = {j}` whenever `dist x j = 0 ↔ x = j` and `j ∈ Λ` (`main.tex:450`). -/
theorem latticeBall_zero {dist : L → L → ℕ} {j : L} (hdist : ∀ x, dist x j = 0 ↔ x = j)
    {Λ : Finset L} (hj : j ∈ Λ) : latticeBall dist Λ j 0 = {j} := by
  classical
  ext x
  simp only [latticeBall, Finset.mem_filter, Finset.mem_singleton, Nat.le_zero, hdist]
  exact ⟨fun h ↦ h.2, fun h ↦ by subst h; exact ⟨hj, rfl⟩⟩

/-- Concrete witness for the radius-convention note in `README.md` `## Formalization Notes`
(`main.tex:450`): on the two-site 1D lattice `Λ = Finset.univ : Finset (Fin 2)` with graph
distance `d(x, y) = 0` if `x = y` and `1` otherwise, interpreting `ℬ_0(r)` as
`{x ∈ Λ | (d(x, 0) : ℤ) ≤ r - 1}` yields `ℬ_0(0) = ∅ ≠ {0}` and omits the nearest neighbor
`1` (at distance `1`) from `ℬ_0(1)`, contradicting the explicit examples `ℬ_j(0) = {j}` and
"`ℬ_j(1)` includes `j` and its nearest neighbors" in `main.tex:450`. -/
theorem latticeBall_sub_one_contradicts_examples :
    let Λ : Finset (Fin 2) := Finset.univ
    let dist : Fin 2 → Fin 2 → ℕ := fun i j ↦ if i = j then 0 else 1
    (Λ.filter fun x ↦ (dist x 0 : ℤ) ≤ (0 : ℤ) - 1) ≠ {0} ∧
    dist 1 0 = 1 ∧
    (1 : Fin 2) ∉ (Λ.filter fun x ↦ (dist x 0 : ℤ) ≤ (1 : ℤ) - 1) ∧
    latticeBall dist Λ 0 0 = {0} ∧
    (1 : Fin 2) ∈ latticeBall dist Λ 0 1 := by
  refine ⟨?_, by decide, ?_, ?_, ?_⟩
  · intro h
    have h0 : (0 : Fin 2) ∈ (Finset.univ : Finset (Fin 2)).filter
        (fun x ↦ ((if x = 0 then (0 : ℕ) else 1 : ℕ) : ℤ) ≤ (0 : ℤ) - 1) := by
      rw [h]; exact Finset.mem_singleton_self 0
    simp at h0
  · simp
  · exact latticeBall_zero (fun x ↦ by fin_cases x <;> simp) (Finset.mem_univ 0)
  · simp [latticeBall]

end LatticeBalls

section QuasiLocality

variable {L Q : Type*} [DecidableEq L] [Fintype Q] [DecidableEq Q]

/-- **Quasi-local operator** (`eqn:quasi_local`, `main.tex:451–455`): `O` decomposes as an
infinite series `∑_{r=0}^∞ O_r` with each `O_r` supported on `ℬ_j(r)` and `‖O_r‖ ≤ C e^{-μ r}`
for constants `C > 0, μ > 0`. -/
@[expose] def IsQuasiLocal (dist : L → L → ℕ) (Λ : Finset L) (j : L)
    (O : Matrix (Λ → Q) (Λ → Q) ℂ) : Prop :=
  ∃ (O_r : ℕ → Matrix (Λ → Q) (Λ → Q) ℂ) (C μ : ℝ),
    0 < C ∧ 0 < μ ∧ HasSum O_r O ∧
    ∀ r : ℕ, IsSupportedOn (latticeBall dist Λ j r) (latticeBall_subset dist Λ j r) (O_r r) ∧
      ‖O_r r‖ ≤ C * Real.exp (-μ * (r : ℝ))

/-- **Exponential truncation bound for quasi-local operators** (`main.tex:455`):
truncating `O = ∑_{r=0}^∞ O_r` to radius `< R` incurs operator-norm error at most
`(C / (1 - e^{-μ})) e^{-μ R}`. -/
theorem quasiLocal_truncation_bound {Λ : Finset L} {O : Matrix (Λ → Q) (Λ → Q) ℂ}
    {O_r : ℕ → Matrix (Λ → Q) (Λ → Q) ℂ} {C μ : ℝ} (hμ : 0 < μ)
    (hsum : HasSum O_r O) (hbound : ∀ r : ℕ, ‖O_r r‖ ≤ C * Real.exp (-μ * (r : ℝ))) (R : ℕ) :
    ‖O - ∑ r ∈ Finset.range R, O_r r‖ ≤
      (C / (1 - Real.exp (-μ))) * Real.exp (-μ * (R : ℝ)) := by
  set q : ℝ := Real.exp (-μ)
  have hq0 : 0 ≤ q := (Real.exp_pos (-μ)).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hμ)
  have htail : HasSum (fun k : ℕ ↦ O_r (k + R)) (O - ∑ r ∈ Finset.range R, O_r r) :=
    (hasSum_nat_add_iff' R).mpr hsum
  have ht1 : Tendsto (fun n : ℕ ↦ ‖∑ k ∈ Finset.range n, O_r (k + R)‖) atTop
      (𝓝 ‖O - ∑ r ∈ Finset.range R, O_r r‖) :=
    htail.tendsto_sum_nat.norm
  have hgeom : HasSum (fun k : ℕ ↦ (C * q ^ R) * q ^ k) ((C * q ^ R) * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one hq0 hq1).mul_left (C * q ^ R)
  have ht2 : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (C * q ^ R) * q ^ k) atTop
      (𝓝 ((C * q ^ R) * (1 - q)⁻¹)) :=
    hgeom.tendsto_sum_nat
  have hle_n : ∀ n : ℕ, ‖∑ k ∈ Finset.range n, O_r (k + R)‖ ≤
      ∑ k ∈ Finset.range n, (C * q ^ R) * q ^ k := by
    intro n
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    refine (hbound (k + R)).trans (le_of_eq ?_)
    have hexp : Real.exp (-μ * ((k + R : ℕ) : ℝ)) = q ^ R * q ^ k := by
      rw [← pow_add, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hexp]
    ring
  have hlim := le_of_tendsto_of_tendsto ht1 ht2 (Filter.Eventually.of_forall hle_n)
  have hqR : q ^ R = Real.exp (-μ * (R : ℝ)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hqR] at hlim
  calc ‖O - ∑ r ∈ Finset.range R, O_r r‖
      ≤ C * Real.exp (-μ * (R : ℝ)) * (1 - q)⁻¹ := hlim
    _ = (C / (1 - q)) * Real.exp (-μ * (R : ℝ)) := by rw [div_eq_mul_inv]; ring

/-- Exponentially decaying single-site spin sum `O_j = ∑_{k ∈ Λ} e^{-μ d(k, j)} X_k`
(`main.tex:455`). -/
def expDecaySiteSum (dist : L → L → ℕ) (Λ : Finset L) (j : L) (μ : ℝ) :
    Matrix (Λ → Fin 2) (Λ → Fin 2) ℂ :=
  ∑ k ∈ Λ.attach, ((Real.exp (-μ * (dist k.1 j : ℝ)) : ℝ) : ℂ) • siteOp k.2 pauliX

/-- Sum formula for `expDecaySiteSum`. -/
theorem expDecaySiteSum_eq_sum (dist : L → L → ℕ) (Λ : Finset L) (j : L) (μ : ℝ) :
    expDecaySiteSum dist Λ j μ =
      ∑ k ∈ Λ.attach, ((Real.exp (-μ * (dist k.1 j : ℝ)) : ℝ) : ℂ) • siteOp k.2 pauliX := by
  rfl

/-- **Spin-chain quasi-local example** (`main.tex:455`): for any finite lattice `Λ` and decay
rate `μ > 0`, `O_j = ∑_{k ∈ Λ} e^{-μ d(k,j)} X_k` is quasi-local around site `j`. -/
theorem isQuasiLocal_expDecaySiteSum (dist : L → L → ℕ) (Λ : Finset L) (j : L) {μ : ℝ}
    (hμ : 0 < μ) : IsQuasiLocal dist Λ j (expDecaySiteSum dist Λ j μ) := by
  let O_r : ℕ → Matrix (Λ → Fin 2) (Λ → Fin 2) ℂ := fun r ↦
    ∑ k ∈ Λ.attach.filter (fun k ↦ dist k.1 j = r),
      ((Real.exp (-μ * (r : ℝ)) : ℝ) : ℂ) • siteOp k.2 pauliX
  let N : ℕ := (Λ.image (fun k ↦ dist k j)).sup id + 1
  have hlt : ∀ k : {x // x ∈ Λ}, dist k.1 j < N := fun k ↦ by
    have hle : dist k.1 j ≤ (Λ.image (fun x ↦ dist x j)).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem _ k.2)
    omega
  have hN : ∀ r ≥ N, O_r r = 0 := fun r hr ↦ by
    have hemp : Λ.attach.filter (fun k ↦ dist k.1 j = r) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro k _ hEq
      have := hlt k
      omega
    simp [O_r, hemp]
  have hsum_range : ∑ r ∈ Finset.range N, O_r r = expDecaySiteSum dist Λ j μ := by
    unfold expDecaySiteSum
    have hpart : ∑ r ∈ Finset.range N, O_r r =
        ∑ r ∈ Finset.range N, ∑ k ∈ Λ.attach.filter (fun k ↦ dist k.1 j = r),
          ((Real.exp (-μ * (dist k.1 j : ℝ)) : ℝ) : ℂ) • siteOp k.2 pauliX := by
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
      rw [(Finset.mem_filter.mp hk).2]
    rw [hpart]
    exact Finset.sum_fiberwise_of_maps_to (g := fun k : {x // x ∈ Λ} ↦ dist k.1 j)
      (fun k _ ↦ Finset.mem_range.mpr (hlt k)) _
  refine ⟨O_r, (Λ.card : ℝ) + 1, μ, by positivity, hμ, ?_, fun r ↦ ⟨?_, ?_⟩⟩
  · rw [← hsum_range]
    exact hasSum_sum_of_ne_finset_zero fun r hr ↦
      hN r (Nat.le_of_not_lt (Finset.mem_range.not.mp hr))
  · refine Finset.sum_induction _
      (IsSupportedOn (latticeBall dist Λ j r) (latticeBall_subset dist Λ j r))
      (fun _ _ h₁ h₂ ↦ h₁.add h₂) (isSupportedOn_zero _) fun k hk ↦ ?_
    have hmem : k.1 ∈ latticeBall dist Λ j r :=
      Finset.mem_filter.mpr ⟨k.2, le_of_eq (Finset.mem_filter.mp hk).2⟩
    exact ((isSupportedOn_siteOp k.2 pauliX).mono (Finset.singleton_subset_iff.mpr hmem)).smul _
  · calc ‖O_r r‖
        ≤ ∑ k ∈ Λ.attach.filter (fun k ↦ dist k.1 j = r),
            ‖((Real.exp (-μ * (r : ℝ)) : ℝ) : ℂ) • siteOp k.2 pauliX‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Λ.attach.filter (fun k ↦ dist k.1 j = r), Real.exp (-μ * (r : ℝ)) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          have hn : ‖siteOp k.2 pauliX‖ ≤ 1 :=
            l2OpNorm_le_one_of_mem_unitaryGroup
              (siteOp_mem_unitaryGroup k.2 pauliX_mem_unitaryGroup)
          calc Real.exp (-μ * (r : ℝ)) * ‖siteOp k.2 pauliX‖
              ≤ Real.exp (-μ * (r : ℝ)) * 1 :=
                mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le
            _ = Real.exp (-μ * (r : ℝ)) := mul_one _
      _ = ((Λ.attach.filter (fun k ↦ dist k.1 j = r)).card : ℝ) * Real.exp (-μ * (r : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Λ.card : ℝ) + 1) * Real.exp (-μ * (r : ℝ)) := by
          have hcard : ((Λ.attach.filter (fun k ↦ dist k.1 j = r)).card : ℝ) ≤
              (Λ.card : ℝ) + 1 := by
            have hle : (Λ.attach.filter (fun k ↦ dist k.1 j = r)).card ≤ Λ.card := by
              calc (Λ.attach.filter (fun k ↦ dist k.1 j = r)).card
                  ≤ Λ.attach.card := Finset.card_filter_le _ _
                _ = Λ.card := Finset.card_attach
            exact (Nat.cast_le.mpr hle).trans (le_add_of_nonneg_right zero_le_one)
          exact mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le

end QuasiLocality

/-! ### Classical detailed balance and CKG frequency-dependent jump operators (§3.3) -/

section ClassicalDBC

variable {ι : Type*} [Fintype ι]

/-- **Classical detailed balance condition** (`main.tex:474`): a Markov generator `L` satisfies
classical DBC with respect to a distribution `π` if `L_{ij} π_j = L_{ji} π_i` and columns sum to
zero (`∑_i L_{ij} = 0`). -/
@[expose] def SatisfiesClassicalDBC (L : Matrix ι ι ℝ) (π : ι → ℝ) : Prop :=
  (∀ i j : ι, L i j * π j = L j i * π i) ∧ (∀ j : ι, ∑ i : ι, L i j = 0)

/-- **Classical DBC implies stationarity** (`main.tex:474`): if `L` satisfies classical detailed
balance with respect to `π`, then `L π = 0`. -/
theorem classicalDBC_mulVec_eq_zero {L : Matrix ι ι ℝ} {π : ι → ℝ}
    (hdbc : SatisfiesClassicalDBC L π) : L *ᵥ π = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  have hrew : ∀ j : ι, L i j * π j = L j i * π i := hdbc.1 i
  simp_rw [hrew, ← Finset.sum_mul, hdbc.2 i, zero_mul]

end ClassicalDBC

section CKGJump

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Frequency-dependent jump operator** (`eqn:freq_jump`, `main.tex:484`):
`K(ω) = ∫ f(t) e^{-iωt} e^{iHt} A e^{-iHt} dt`. -/
def freqDependentJump (H : Matrix ι ι ℂ) (f : ℝ → ℂ) (A : Matrix ι ι ℂ) (ω : ℝ) :
    Matrix ι ι ℂ :=
  timeJumpOperator H (fun t ↦ f t * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))) A

/-- Eigenbasis expansion of `freqDependentJump H f A ω` (`eqn:freq_jump`, `main.tex:484`):
`K(ω) = ∑_{i,j} (∫ f(t) e^{i(λ_i - λ_j - ω)t} dt) |ψ_i⟩⟨ψ_i| A |ψ_j⟩⟨ψ_j|`. -/
theorem freqDependentJump_eq_sum {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {f : ℝ → ℂ}
    (hf : Integrable f) (A : Matrix ι ι ℂ) (ω : ℝ) :
    freqDependentJump H f A ω =
      freqJumpOperator hH
        (fun ν ↦ ∫ t : ℝ, f t * Complex.exp (Complex.I * ((ν - ω : ℝ) : ℂ) * (t : ℂ))) A := by
  have hfω : Integrable (fun t : ℝ ↦ f t * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))) := by
    refine hf.norm.mono' (hf.aestronglyMeasurable.mul
      (Continuous.aestronglyMeasurable (by fun_prop))) (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [norm_mul]
    have h1 : ‖Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))‖ = 1 := by
      have harg : -Complex.I * (ω : ℂ) * (t : ℂ) = (((-ω) * t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [h1, mul_one]
  rw [freqDependentJump, timeJumpOperator_eq_freqJumpOperator hH hfω A]
  congr 1
  funext ν
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- **Continuous-frequency Gibbs-sampler Lindbladian** (`eqn:lindblad_ckg`, `main.tex:488`):
`ℒ(ρ) = -i [G, ρ] + ∫ γ(ω) (K(ω) ρ K(ω)† - ½ {K(ω)† K(ω), ρ}) dω`. -/
def ckgLindbladian (G : Matrix ι ι ℂ) (γ : ℝ → ℝ) (K : ℝ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  coherentLindbladian G ρ + ∫ ω : ℝ, (γ ω : ℂ) • dissipator (K ω) ρ

/-- The continuous-frequency Lindbladian `ckgLindbladian` is trace-annihilating whenever its
dissipator integrand is Bochner-integrable. -/
theorem trace_ckgLindbladian (G : Matrix ι ι ℂ) (γ : ℝ → ℝ) (K : ℝ → Matrix ι ι ℂ)
    (ρ : Matrix ι ι ℂ) (hint : Integrable (fun ω : ℝ ↦ (γ ω : ℂ) • dissipator (K ω) ρ)) :
    (ckgLindbladian G γ K ρ).trace = 0 := by
  rw [ckgLindbladian, trace_add, trace_coherentLindbladian, zero_add]
  let trCLM : Matrix ι ι ℂ →L[ℂ] ℂ := (Matrix.traceLinearMap ι ℂ ℂ).toContinuousLinearMap
  change trCLM (∫ ω : ℝ, (γ ω : ℂ) • dissipator (K ω) ρ) = 0
  rw [← trCLM.integral_comp_comm hint]
  have h0 : ∀ ω : ℝ, trCLM ((γ ω : ℂ) • dissipator (K ω) ρ) = 0 := fun ω ↦ by
    change ((γ ω : ℂ) • dissipator (K ω) ρ).trace = 0
    rw [trace_smul, trace_dissipator, smul_zero]
  simp_rw [h0, integral_zero]

end CKGJump

/-! ### Quantum KMS detailed balance, Gibbs stationarity, and Hermitian similarity (§3.3) -/

section QuantumKMSDBC

variable {ι : Type*} [Fintype ι]

/-- Any positive-semidefinite square root `B` of a positive-definite matrix `σ` (`B * B = σ`)
is itself positive definite. -/
theorem posDef_of_sq_eq {σ B : Matrix ι ι ℂ} (hσ : σ.PosDef) (hB : B.PosSemidef)
    (hsq : B * B = σ) : B.PosDef := by
  classical
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hB.isHermitian, fun x hx ↦ ?_⟩
  have hge : (0 : ℂ) ≤ star x ⬝ᵥ (B *ᵥ x) :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hB).2 x
  have hne : star x ⬝ᵥ (B *ᵥ x) ≠ 0 := by
    intro h0
    let R : Matrix ι ι ℂ := CFC.sqrt B
    have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    have hR_sq : R * R = B := CFC.sqrt_mul_sqrt_self _ hB.nonneg
    have hR_zero : star (R *ᵥ x) ⬝ᵥ (R *ᵥ x) = 0 := by
      calc star (R *ᵥ x) ⬝ᵥ (R *ᵥ x)
          = (star x ᵥ* Rᴴ) ⬝ᵥ (R *ᵥ x) := by rw [Matrix.vecMul_conjTranspose, star_star]
        _ = star x ⬝ᵥ (Rᴴ *ᵥ (R *ᵥ x)) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = star x ⬝ᵥ ((R * R) *ᵥ x) := by rw [hR_psd.isHermitian.eq, Matrix.mulVec_mulVec]
        _ = star x ⬝ᵥ (B *ᵥ x) := by rw [hR_sq]
        _ = 0 := h0
    have hRx : R *ᵥ x = 0 := eq_zero_of_star_dotProduct_self_eq_zero hR_zero
    have hBx : B *ᵥ x = 0 := by
      rw [← hR_sq, ← Matrix.mulVec_mulVec, hRx, Matrix.mulVec_zero]
    have hσx : σ *ᵥ x = 0 := by
      rw [← hsq, ← Matrix.mulVec_mulVec, hBx, Matrix.mulVec_zero]
    have hpos : (0 : ℂ) < star x ⬝ᵥ (σ *ᵥ x) := (Matrix.posDef_iff_dotProduct_mulVec.mp hσ).2 hx
    rw [hσx, dotProduct_zero] at hpos
    exact lt_irrefl _ hpos
  exact lt_of_le_of_ne hge hne.symm

variable [DecidableEq ι]

/-- **KMS inner product** (`main.tex:479, 500`):
`⟨X, Y⟩_{KMS, σ} = Tr(σ^{1/2} X† σ^{1/2} Y)`. -/
def kmsInner (σ X Y : Matrix ι ι ℂ) : ℂ :=
  (CFC.sqrt σ * Xᴴ * CFC.sqrt σ * Y).trace

/-- Trace formula for `kmsInner`. -/
theorem kmsInner_eq_trace (σ X Y : Matrix ι ι ℂ) :
    kmsInner σ X Y = (CFC.sqrt σ * Xᴴ * CFC.sqrt σ * Y).trace := by rfl

/-- Conjugate symmetry of the KMS inner product for positive-semidefinite `σ`. -/
theorem kmsInner_conj_symm {σ : Matrix ι ι ℂ} (hσ : σ.PosSemidef) (X Y : Matrix ι ι ℂ) :
    star (kmsInner σ X Y) = kmsInner σ Y X := by
  have hSh : (CFC.sqrt σ)ᴴ = CFC.sqrt σ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian.eq
  have _ := hσ
  unfold kmsInner
  rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul,
    hSh, conjTranspose_conjTranspose]
  calc (Yᴴ * (CFC.sqrt σ * (X * CFC.sqrt σ))).trace
      = ((Yᴴ * CFC.sqrt σ * X) * CFC.sqrt σ).trace := by simp only [Matrix.mul_assoc]
    _ = (CFC.sqrt σ * (Yᴴ * CFC.sqrt σ * X)).trace := trace_mul_comm _ _
    _ = (CFC.sqrt σ * Yᴴ * CFC.sqrt σ * X).trace := by simp only [Matrix.mul_assoc]

/-- Nonnegativity of `⟨X, X⟩_{KMS, σ}` for positive-semidefinite `σ`. -/
theorem kmsInner_self_re_nonneg {σ : Matrix ι ι ℂ} (hσ : σ.PosSemidef) (X : Matrix ι ι ℂ) :
    0 ≤ (kmsInner σ X X).re := by
  have hq_psd : (CFC.sqrt (CFC.sqrt σ)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hq_sq : CFC.sqrt (CFC.sqrt σ) * CFC.sqrt (CFC.sqrt σ) = CFC.sqrt σ :=
    CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).nonneg
  have _ := hσ
  let Z : Matrix ι ι ℂ := CFC.sqrt (CFC.sqrt σ) * X * CFC.sqrt (CFC.sqrt σ)
  have htr : kmsInner σ X X = (Zᴴ * Z).trace := by
    unfold kmsInner
    have hZ : Zᴴ * Z =
        (CFC.sqrt (CFC.sqrt σ) * Xᴴ * CFC.sqrt σ * X) * CFC.sqrt (CFC.sqrt σ) := by
      calc Zᴴ * Z
          = CFC.sqrt (CFC.sqrt σ) * Xᴴ * (CFC.sqrt (CFC.sqrt σ) * CFC.sqrt (CFC.sqrt σ)) *
              X * CFC.sqrt (CFC.sqrt σ) := by
                simp only [Z, conjTranspose_mul, hq_psd.isHermitian.eq, Matrix.mul_assoc]
        _ = (CFC.sqrt (CFC.sqrt σ) * Xᴴ * CFC.sqrt σ * X) * CFC.sqrt (CFC.sqrt σ) := by
              rw [hq_sq]
    rw [hZ, trace_mul_comm (CFC.sqrt (CFC.sqrt σ) * Xᴴ * CFC.sqrt σ * X) (CFC.sqrt (CFC.sqrt σ))]
    calc (CFC.sqrt σ * Xᴴ * CFC.sqrt σ * X).trace
        = ((CFC.sqrt (CFC.sqrt σ) * CFC.sqrt (CFC.sqrt σ)) * Xᴴ * CFC.sqrt σ * X).trace := by
            rw [hq_sq]
      _ = (CFC.sqrt (CFC.sqrt σ) * (CFC.sqrt (CFC.sqrt σ) * Xᴴ * CFC.sqrt σ * X)).trace := by
            simp only [Matrix.mul_assoc]
  rw [htr, trace_conjTranspose_mul_self_re]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- **KMS detailed balance condition (KMS DBC)** (`main.tex:479–496`): a Heisenberg-picture
generator `ℒ†` satisfies KMS DBC with respect to `σ` if it is self-adjoint with respect to the
KMS inner product: `⟨ℒ†(X), Y⟩_{KMS, σ} = ⟨X, ℒ†(Y)⟩_{KMS, σ}` for all `X, Y`. -/
@[expose] def SatisfiesKMSDBC (σ : Matrix ι ι ℂ) (Ldual : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) : Prop :=
  ∀ X Y : Matrix ι ι ℂ, kmsInner σ (Ldual X) Y = kmsInner σ X (Ldual Y)

/-- **KMS detailed balance implies stationarity `ℒ(σ) = 0`** (`main.tex:490`):
for any positive-semidefinite state `σ` and Hilbert–Schmidt dual pair `(L, Ldual)` with
`Ldual 1 = 0`, if `Ldual` satisfies KMS DBC with respect to `σ`, then `L σ = 0`. -/
theorem lindbladian_eq_zero_of_satisfiesKMSDBC {σ : Matrix ι ι ℂ} (hσ : σ.PosSemidef)
    {L Ldual : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hdual : ∀ X Y : Matrix ι ι ℂ, (Xᴴ * L Y).trace = ((Ldual X)ᴴ * Y).trace)
    (hunit : Ldual 1 = 0) (hkms : SatisfiesKMSDBC σ Ldual) : L σ = 0 := by
  have hsq : ((L σ)ᴴ * L σ).trace = 0 := by
    calc ((L σ)ᴴ * L σ).trace
        = ((Ldual (L σ))ᴴ * σ).trace := hdual (L σ) σ
      _ = ((Ldual (L σ))ᴴ * (CFC.sqrt σ * CFC.sqrt σ)).trace := by
            rw [CFC.sqrt_mul_sqrt_self σ hσ.nonneg]
      _ = (((Ldual (L σ))ᴴ * CFC.sqrt σ) * CFC.sqrt σ).trace := by
            simp only [Matrix.mul_assoc]
      _ = (CFC.sqrt σ * ((Ldual (L σ))ᴴ * CFC.sqrt σ)).trace := trace_mul_comm _ _
      _ = (CFC.sqrt σ * (Ldual (L σ))ᴴ * CFC.sqrt σ * 1).trace := by
            rw [Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = kmsInner σ (Ldual (L σ)) 1 := rfl
      _ = kmsInner σ (L σ) (Ldual 1) := hkms (L σ) 1
      _ = 0 := by rw [hunit, kmsInner, Matrix.mul_zero, trace_zero]
  exact eq_zero_of_trace_conjTranspose_mul_self_eq_zero hsq

/-- **GKSL Gibbs-state stationarity under KMS DBC** (`main.tex:490, 494`):
if a GKSL Lindbladian with Hermitian coherent term `G` satisfies KMS detailed balance with
respect to the Gibbs state `σ_β = gibbsDensityMatrix H β`, then `ℒ(σ_β) = 0` and
`e^{t ℒ}(σ_β) = σ_β` for all `t : ℝ`. -/
theorem gksl_gibbs_eq_zero_of_satisfiesKMSDBC [Nonempty ι] {H G : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (hG : G.IsHermitian) (β : ℝ) {α : Type*} (s : Finset α)
    (K : α → Matrix ι ι ℂ)
    (hkms : SatisfiesKMSDBC (gibbsDensityMatrix H β) (lindbladianDual G s K)) :
    lindbladian G s K (gibbsDensityMatrix H β) = 0 ∧
    ∀ t : ℝ, lindbladFlow G s K t (gibbsDensityMatrix H β) = gibbsDensityMatrix H β := by
  have hdual : ∀ X Y : Matrix ι ι ℂ,
      (Xᴴ * lindbladian G s K Y).trace = ((lindbladianDual G s K X)ᴴ * Y).trace := by
    intro X Y
    have h := congr_arg star (trace_conjTranspose_lindbladian_mul s K hG Y X)
    simpa only [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose] using h
  have hL0 : lindbladian G s K (gibbsDensityMatrix H β) = 0 :=
    lindbladian_eq_zero_of_satisfiesKMSDBC (posDef_gibbsDensityMatrix hH β).posSemidef
      hdual (lindbladianDual_one G s K) hkms
  exact ⟨hL0, fun t ↦ lindbladFlow_eq_self_of_lindbladian_eq_zero G s K hL0 t⟩

/-- **KMS similarity transformation** (`main.tex:500`):
`L̃(X) = σ^{-1/4} L(σ^{1/4} X σ^{1/4}) σ^{-1/4}` where `σ^{1/4} = CFC.sqrt (CFC.sqrt σ)`. -/
def kmsSimilarityTransform (σ : Matrix ι ι ℂ) (L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun X :=
    let S := CFC.sqrt (CFC.sqrt σ)
    S⁻¹ * L (S * X * S) * S⁻¹
  map_add' X Y := by
    dsimp only
    rw [Matrix.mul_add, Matrix.add_mul, map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by
    dsimp only
    rw [Matrix.mul_smul, Matrix.smul_mul, map_smul, Matrix.mul_smul, Matrix.smul_mul,
      RingHom.id_apply]

/-- Evaluation formula for `kmsSimilarityTransform`. -/
theorem kmsSimilarityTransform_apply (σ : Matrix ι ι ℂ) (L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (X : Matrix ι ι ℂ) :
    kmsSimilarityTransform σ L X =
      (CFC.sqrt (CFC.sqrt σ))⁻¹ *
        L (CFC.sqrt (CFC.sqrt σ) * X * CFC.sqrt (CFC.sqrt σ)) *
        (CFC.sqrt (CFC.sqrt σ))⁻¹ := by
  rfl

/-- **KMS detailed balance ↔ Hermiticity of the similarity-transformed superoperator**
(`main.tex:500`): for any positive-definite `σ` and Hilbert–Schmidt dual pair `(L, Ldual)`,
`Ldual` satisfies KMS DBC with respect to `σ` if and only if `kmsSimilarityTransform σ L` is
Hermitian (self-adjoint) with respect to the Hilbert–Schmidt inner product
`⟨X, Y⟩_{HS} = Tr(X† Y)`. -/
theorem satisfiesKMSDBC_iff_isHermitian_kmsSimilarityTransform {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    {L Ldual : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hdual : ∀ X Y : Matrix ι ι ℂ, (Xᴴ * L Y).trace = ((Ldual X)ᴴ * Y).trace) :
    SatisfiesKMSDBC σ Ldual ↔
      ∀ X Y : Matrix ι ι ℂ,
        ((kmsSimilarityTransform σ L X)ᴴ * Y).trace =
          (Xᴴ * kmsSimilarityTransform σ L Y).trace := by
  let S : Matrix ι ι ℂ := CFC.sqrt (CFC.sqrt σ)
  have hsqrt_pos : (CFC.sqrt σ).PosDef :=
    posDef_of_sq_eq hσ (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ))
      (CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg)
  have hS_pos : S.PosDef :=
    posDef_of_sq_eq hsqrt_pos (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _))
      (CFC.sqrt_mul_sqrt_self _ hsqrt_pos.posSemidef.nonneg)
  have hSh : Sᴴ = S := hS_pos.isHermitian.eq
  have hSunit : IsUnit S.det := hsqrt_pos.isUnit_det_sqrt
  have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hSunit
  have hSinvS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hSunit
  have hSsq : S * S = CFC.sqrt σ :=
    CFC.sqrt_mul_sqrt_self _ hsqrt_pos.posSemidef.nonneg
  have hkey : ∀ A B : Matrix ι ι ℂ,
      ((S * A * S)ᴴ * kmsSimilarityTransform σ L (S * B * S)).trace =
        kmsInner σ (Ldual A) B := by
    intro A B
    rw [kmsSimilarityTransform_apply]
    change ((S * A * S)ᴴ * (S⁻¹ * L (S * (S * B * S) * S) * S⁻¹)).trace = _
    have harg : S * (S * B * S) * S = CFC.sqrt σ * B * CFC.sqrt σ := by
      calc S * (S * B * S) * S = (S * S) * B * (S * S) := by simp only [Matrix.mul_assoc]
        _ = CFC.sqrt σ * B * CFC.sqrt σ := by rw [hSsq]
    rw [harg, conjTranspose_mul, conjTranspose_mul, hSh]
    calc (S * (Aᴴ * S) * (S⁻¹ * L (CFC.sqrt σ * B * CFC.sqrt σ) * S⁻¹)).trace
        = ((S * (Aᴴ * S) * (S⁻¹ * L (CFC.sqrt σ * B * CFC.sqrt σ))) * S⁻¹).trace := by
            simp only [Matrix.mul_assoc]
      _ = (S⁻¹ * (S * (Aᴴ * S) * (S⁻¹ * L (CFC.sqrt σ * B * CFC.sqrt σ)))).trace :=
            trace_mul_comm (S * (Aᴴ * S) * (S⁻¹ * L (CFC.sqrt σ * B * CFC.sqrt σ))) S⁻¹
      _ = ((S⁻¹ * S) * Aᴴ * (S * S⁻¹) * L (CFC.sqrt σ * B * CFC.sqrt σ)).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Aᴴ * L (CFC.sqrt σ * B * CFC.sqrt σ)).trace := by
            rw [hSinvS, hSSinv, Matrix.one_mul, Matrix.mul_one]
      _ = ((Ldual A)ᴴ * (CFC.sqrt σ * B * CFC.sqrt σ)).trace := hdual A _
      _ = (((Ldual A)ᴴ * CFC.sqrt σ * B) * CFC.sqrt σ).trace := by
            simp only [Matrix.mul_assoc]
      _ = (CFC.sqrt σ * ((Ldual A)ᴴ * CFC.sqrt σ * B)).trace :=
            trace_mul_comm ((Ldual A)ᴴ * CFC.sqrt σ * B) (CFC.sqrt σ)
      _ = kmsInner σ (Ldual A) B := by
            unfold kmsInner; simp only [Matrix.mul_assoc]
  have hkey_left : ∀ A B : Matrix ι ι ℂ,
      ((kmsSimilarityTransform σ L (S * A * S))ᴴ * (S * B * S)).trace =
        kmsInner σ A (Ldual B) := by
    intro A B
    have hstar : ((kmsSimilarityTransform σ L (S * A * S))ᴴ * (S * B * S)).trace =
        star (((S * B * S)ᴴ * kmsSimilarityTransform σ L (S * A * S)).trace) := by
      rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [hstar, hkey B A, kmsInner_conj_symm hσ.posSemidef]
  refine ⟨fun hkms X Y ↦ ?_, fun hherm A B ↦ ?_⟩
  · have hX : X = S * (S⁻¹ * X * S⁻¹) * S := by
      calc X = 1 * X * 1 := by simp
        _ = (S * S⁻¹) * X * (S⁻¹ * S) := by rw [hSSinv, hSinvS]
        _ = S * (S⁻¹ * X * S⁻¹) * S := by simp only [Matrix.mul_assoc]
    have hY : Y = S * (S⁻¹ * Y * S⁻¹) * S := by
      calc Y = 1 * Y * 1 := by simp
        _ = (S * S⁻¹) * Y * (S⁻¹ * S) := by rw [hSSinv, hSinvS]
        _ = S * (S⁻¹ * Y * S⁻¹) * S := by simp only [Matrix.mul_assoc]
    rw [hX, hY, hkey_left, hkey, hkms]
  · rw [← hkey A B, ← hherm (S * A * S) (S * B * S), hkey_left A B]

/-- **Spectral consequence of KMS detailed balance** (`main.tex:500`): every eigenvalue of a
Lindbladian `L` satisfying KMS DBC with respect to a positive-definite state `σ` is real. -/
theorem eigenvalue_im_eq_zero_of_satisfiesKMSDBC {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    {L Ldual : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hdual : ∀ X Y : Matrix ι ι ℂ, (Xᴴ * L Y).trace = ((Ldual X)ᴴ * Y).trace)
    (hkms : SatisfiesKMSDBC σ Ldual) {X : Matrix ι ι ℂ} (hX : X ≠ 0) {c : ℂ}
    (heig : L X = c • X) : c.im = 0 := by
  let S : Matrix ι ι ℂ := CFC.sqrt (CFC.sqrt σ)
  have hsqrt_pos : (CFC.sqrt σ).PosDef :=
    posDef_of_sq_eq hσ (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ))
      (CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg)
  have hSunit : IsUnit S.det := hsqrt_pos.isUnit_det_sqrt
  have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hSunit
  have hSinvS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hSunit
  let Y : Matrix ι ι ℂ := S⁻¹ * X * S⁻¹
  have hYne : Y ≠ 0 := by
    intro h0
    apply hX
    calc X = (S * S⁻¹) * X * (S⁻¹ * S) := by rw [hSSinv, hSinvS, Matrix.one_mul, Matrix.mul_one]
      _ = S * Y * S := by simp only [Y, Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  have hYeig : kmsSimilarityTransform σ L Y = c • Y := by
    rw [kmsSimilarityTransform_apply]
    change S⁻¹ * L (S * (S⁻¹ * X * S⁻¹) * S) * S⁻¹ = c • (S⁻¹ * X * S⁻¹)
    have hSYS : S * (S⁻¹ * X * S⁻¹) * S = X := by
      calc S * (S⁻¹ * X * S⁻¹) * S = (S * S⁻¹) * X * (S⁻¹ * S) := by simp only [Matrix.mul_assoc]
        _ = X := by rw [hSSinv, hSinvS, Matrix.one_mul, Matrix.mul_one]
    rw [hSYS, heig, Matrix.mul_smul, Matrix.smul_mul]
  have hherm := (satisfiesKMSDBC_iff_isHermitian_kmsSimilarityTransform hσ hdual).mp hkms Y Y
  rw [hYeig, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul,
    smul_eq_mul, smul_eq_mul] at hherm
  have hYnorm_ne : (Yᴴ * Y).trace ≠ 0 := fun h0 ↦
    hYne (eq_zero_of_trace_conjTranspose_mul_self_eq_zero h0)
  have hconj : star c = c := mul_right_cancel₀ hYnorm_ne hherm
  have him := congr_arg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

end QuantumKMSDBC

end Papers.arxiv_2505_21308
