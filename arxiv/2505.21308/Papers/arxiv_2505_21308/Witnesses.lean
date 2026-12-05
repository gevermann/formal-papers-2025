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
public import PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic
public import Papers.arxiv_2505_21308.Defs
public import Papers.arxiv_2505_21308.ExcitedState
public import Papers.arxiv_2505_21308.GroundState
public import Papers.arxiv_2505_21308.LocalityAndGibbs
public import Papers.arxiv_2505_21308.Simulation
public import Papers.arxiv_2505_21308.SingularVectors
public import Papers.arxiv_2505_21308.Stinespring
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Non-Degenerate Witnesses (`arXiv:2505.21308`)

This module supplies unconditional, non-degenerate finite-dimensional witnesses inhabiting every
paper-local predicate, structure, and main theorem family across the formalization of
`arXiv:2505.21308`:

1. Non-commuting `2 × 2` Lindblad evolution and Stinespring dilation (`G = Z + X`, `K = |0⟩⟨1|`),
2. 3-level (`Fin 3`) excited-state spectral-projection jump operator `P_μ(H)` with nontrivial gap,
   dark ground state, stationary excited target, and active decay from the top level,
3. 2-qubit (`4 × 4`) `2`-local frustration-free Bell-state parent Hamiltonian, 1D TFIM, and
   exponentially decaying quasi-local spin-chain operator,
4. Classical DBC Markov generator and genuinely non-trivial `2 × 2` Davies quantum Gibbs sampler
   satisfying exact KMS detailed balance `SatisfiesKMSDBC` with respect to `gibbsDensityMatrix`,
5. Non-normal `2 × 2` Jordan-block eigenpair reduction and tight unitary `4 × 4` block encoding
   (`α = spectralOpNorm T = 2`).
-/

public section

noncomputable section

open Complex Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2505_21308

/-! ### Private helper -/

private theorem exp_pi_apply_wit {ι : Type*} [Finite ι] (v : ι → ℂ) (i : ι) :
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

/-! ### 1. Non-commuting `2 × 2` Lindblad and Stinespring witness -/

/-- Unconditional non-degenerate `2 × 2` witness with non-commuting coherent Hamiltonian
`G = Z + X` and amplitude-damping jump operator `K = |0⟩⟨1|`, confirming nontrivial evolution
while preserving density matrices under both `stinespringChannel` and `lindbladFlow`. -/
theorem witness_noncommuting_lindblad_and_stinespring :
    ∃ (G K ρ : Matrix (Fin 2) (Fin 2) ℂ),
      G.IsHermitian ∧
      G * K ≠ K * G ∧
      Cslib.Quantum.IsDensityMatrix ρ ∧
      lindbladian G {()} (fun _ : Unit ↦ K) ρ ≠ 0 ∧
      Cslib.Quantum.IsDensityMatrix (stinespringChannel K (1 / 10) ρ) ∧
      Cslib.Quantum.IsDensityMatrix (lindbladFlow G {()} (fun _ : Unit ↦ K) 1 ρ) := by
  let G : Matrix (Fin 2) (Fin 2) ℂ := pauliZ + pauliX
  let K : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
  let ψ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := Cslib.Quantum.pureState ψ
  have hG : G.IsHermitian := isHermitian_pauliZ.add isHermitian_pauliX
  have hnc : G * K ≠ K * G := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [G, K, pauliZ_eq_of, pauliX_eq_of, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have hψ : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [ψ]
    nlinarith [norm_nonneg ψ]
  have hρ : Cslib.Quantum.IsDensityMatrix ρ := Cslib.Quantum.isDensityMatrix_pureState hψ
  have hLne : lindbladian G {()} (fun _ : Unit ↦ K) ρ ≠ 0 := by
    intro h0
    have h00 := congr_fun (congr_fun h0 0) 0
    rw [lindbladian_apply, Finset.sum_singleton, coherentLindbladian_apply,
      dissipator_apply] at h00
    simp [G, K, ρ, ψ, pauliZ_eq_of, pauliX_eq_of, Cslib.Quantum.pureState_apply,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h00
  have hst : Cslib.Quantum.IsDensityMatrix (stinespringChannel K (1 / 10) ρ) :=
    isDensityMatrix_stinespringChannel K (1 / 10) hρ
  have hfl : Cslib.Quantum.IsDensityMatrix (lindbladFlow G {()} (fun _ : Unit ↦ K) 1 ρ) :=
    isDensityMatrix_lindbladFlow {()} (fun _ : Unit ↦ K) hG zero_le_one hρ
  exact ⟨G, K, ρ, hG, hnc, hρ, hLne, hst, hfl⟩

/-! ### 2. Non-trivial 3-level (`Fin 3`) excited-state spectral-projection witness -/

/-- Unconditional 3-level (`Fin 3`) witness for the spectral-projection excited-state jump
operator (`main.tex:526–538`): `H = diag(0, 2, 5)`, `μ = 1`, `Δ = 1`, with a dark low-energy
ground state (`λ = 0`), a stationary target excited state (`λ = 2`), exact invariance of
`ran(P_1(H))`, and non-vanishing decay from the top excited state (`λ = 5`). -/
theorem witness_excitedState_spectralProjection :
    ∃ (H A : Matrix (Fin 3) (Fin 3) ℂ) (hH : H.IsHermitian) (fhat : ℝ → ℂ)
      (k₀ i₁ i₂ : Fin 3),
      A.IsHermitian ∧
      (∀ i : Fin 3, 1 ≤ hH.eigenvalues i → 2 ≤ hH.eigenvalues i) ∧
      hH.eigenvalues k₀ < 1 ∧
      hH.eigenvalues i₁ = 2 ∧
      hH.eigenvalues i₂ = 5 ∧
      spectralProjGe hH 1 ≠ 0 ∧
      spectralProjGe hH 1 ≠ 1 ∧
      lindbladian H {()} (fun _ : Unit ↦ projectedFreqJumpOperator hH 1 fhat A)
        (eigenProj hH k₀) = 0 ∧
      lindbladian H {()} (fun _ : Unit ↦ projectedFreqJumpOperator hH 1 fhat A)
        (eigenProj hH i₁) = 0 ∧
      projectedFreqJumpOperator hH 1 fhat A *ᵥ (hH.eigenvectorBasis i₂).ofLp ≠ 0 := by
  let d : Fin 3 → ℂ := fun i ↦ if i = 0 then 0 else if i = 1 then 2 else 5
  let H : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal d
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    congr 1; funext i; fin_cases i <;> simp [d]
  let A : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 1, 0, 1; 0, 1, 0]
  have hA : A.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  let fhat : ℝ → ℂ := fun ω ↦ if 0 ≤ ω then 0 else 1
  have hf_le : ∀ ω : ℝ, 0 ≤ ω → fhat ω = 0 := fun ω hω ↦ by simp [fhat, hω]
  have hf_lt : ∀ ω : ℝ, 0 < ω → fhat ω = 0 := fun ω hω ↦ hf_le ω hω.le
  have hmul_coord : ∀ (i a : Fin 3),
      d a * (hH.eigenvectorBasis i).ofLp a =
        (hH.eigenvalues i : ℂ) * (hH.eigenvectorBasis i).ofLp a := by
    intro i a
    have hv := congr_fun (hH.mulVec_eigenvectorBasis i) a
    simpa [H, Matrix.mulVec_diagonal, Complex.real_smul] using hv
  have heig_mem : ∀ i : Fin 3,
      hH.eigenvalues i = 0 ∨ hH.eigenvalues i = 2 ∨ hH.eigenvalues i = 5 := by
    intro i
    have hne : (hH.eigenvectorBasis i).ofLp ≠ 0 := by
      intro h0
      have hn := hH.eigenvectorBasis.orthonormal.1 i
      have hsq : ‖hH.eigenvectorBasis i‖ ^ 2 = 1 := by rw [hn, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simp [h0] at hsq
    have hex : ∃ a : Fin 3, (hH.eigenvectorBasis i).ofLp a ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨a, ha⟩ := hex
    have hva := hmul_coord i a
    fin_cases a
    · have hd0 : d ⟨0, by decide⟩ = 0 := rfl
      rw [hd0, zero_mul] at hva
      have h0 : (hH.eigenvalues i : ℂ) = 0 := (mul_eq_zero.mp hva.symm).resolve_right ha
      left; exact_mod_cast h0
    · have hd1 : d ⟨1, by decide⟩ = 2 := rfl
      rw [hd1] at hva
      have h2 : (hH.eigenvalues i : ℂ) = (2 : ℝ) := by
        simpa using mul_right_cancel₀ ha hva.symm
      right; left; exact Complex.ofReal_injective h2
    · have hd2 : d ⟨2, by decide⟩ = 5 := rfl
      rw [hd2] at hva
      have h5 : (hH.eigenvalues i : ℂ) = (5 : ℝ) := by
        simpa using mul_right_cancel₀ ha hva.symm
      right; right; exact Complex.ofReal_injective h5
  have hex_coord : ∀ a : Fin 3, ∃ i : Fin 3, (hH.eigenvectorBasis i).ofLp a ≠ 0 := by
    intro a
    by_contra hall; push Not at hall
    have hsum := congr_fun (congr_fun (sum_eigenProj hH) a) a
    rw [Matrix.sum_apply, Matrix.one_apply_eq] at hsum
    have hzero : ∑ i : Fin 3, eigenProj hH i a a = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [eigenProj_apply, hH.eigenvectorUnitary_apply a i, hall i, zero_mul]
    rw [hzero] at hsum
    exact zero_ne_one hsum
  obtain ⟨k₀, hk₀_ne⟩ := hex_coord 0
  obtain ⟨i₁, hi₁_ne⟩ := hex_coord 1
  obtain ⟨i₂, hi₂_ne⟩ := hex_coord 2
  have hk₀_val : hH.eigenvalues k₀ = 0 := by
    have hv := hmul_coord k₀ 0
    have hd0 : d 0 = 0 := rfl
    rw [hd0, zero_mul] at hv
    exact_mod_cast (mul_eq_zero.mp hv.symm).resolve_right hk₀_ne
  have hi₁_val : hH.eigenvalues i₁ = 2 := by
    have hv := hmul_coord i₁ 1
    have hd1 : d 1 = 2 := rfl
    rw [hd1] at hv
    have h2 : (hH.eigenvalues i₁ : ℂ) = (2 : ℝ) := by
      simpa using mul_right_cancel₀ hi₁_ne hv.symm
    exact Complex.ofReal_injective h2
  have hi₂_val : hH.eigenvalues i₂ = 5 := by
    have hv := hmul_coord i₂ 2
    have hd2 : d 2 = 5 := rfl
    rw [hd2] at hv
    have h5 : (hH.eigenvalues i₂ : ℂ) = (5 : ℝ) := by
      simpa using mul_right_cancel₀ hi₂_ne hv.symm
    exact Complex.ofReal_injective h5
  have hi₁_0 : (hH.eigenvectorBasis i₁).ofLp 0 = 0 := by
    have hv := hmul_coord i₁ 0
    have hd0 : d 0 = 0 := rfl
    rw [hd0, zero_mul, hi₁_val] at hv
    exact (mul_eq_zero.mp hv.symm).resolve_left (by norm_num)
  have hi₁_2 : (hH.eigenvectorBasis i₁).ofLp 2 = 0 := by
    have hv := hmul_coord i₁ 2
    have hd2 : d 2 = 5 := rfl
    rw [hd2, hi₁_val] at hv
    have hdiff : ((5 : ℂ) - 2) * (hH.eigenvectorBasis i₁).ofLp 2 = 0 := by
      have hcast : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
      rw [hcast] at hv
      linear_combination hv
    exact (mul_eq_zero.mp hdiff).resolve_left (by norm_num)
  have hi₂_0 : (hH.eigenvectorBasis i₂).ofLp 0 = 0 := by
    have hv := hmul_coord i₂ 0
    have hd0 : d 0 = 0 := rfl
    rw [hd0, zero_mul, hi₂_val] at hv
    exact (mul_eq_zero.mp hv.symm).resolve_left (by norm_num)
  have hi₂_1 : (hH.eigenvectorBasis i₂).ofLp 1 = 0 := by
    have hv := hmul_coord i₂ 1
    have hd1 : d 1 = 2 := rfl
    rw [hd1, hi₂_val] at hv
    have hdiff : ((2 : ℂ) - 5) * (hH.eigenvectorBasis i₂).ofLp 1 = 0 := by
      have hcast : ((5 : ℝ) : ℂ) = (5 : ℂ) := by norm_num
      rw [hcast] at hv
      linear_combination hv
    exact (mul_eq_zero.mp hdiff).resolve_left (by norm_num)
  have hgap : ∀ i : Fin 3, 1 ≤ hH.eigenvalues i → 2 ≤ hH.eigenvalues i := by
    intro i hi
    rcases heig_mem i with h0 | h2 | h5 <;> linarith
  have hmin1 : ∀ i : Fin 3, 1 ≤ hH.eigenvalues i → hH.eigenvalues i₁ ≤ hH.eigenvalues i := by
    intro i hi
    rw [hi₁_val]; exact hgap i hi
  have hPne0 : spectralProjGe hH 1 ≠ 0 := by
    intro h0
    have hv := congr_arg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦
      M *ᵥ (hH.eigenvectorBasis i₁).ofLp) h0
    rw [spectralProjGe_mulVec_eigenstate, Matrix.zero_mulVec] at hv
    simp only [hi₁_val, show (1 : ℝ) ≤ 2 by norm_num, ↓reduceIte] at hv
    exact hi₁_ne (congr_fun hv 1)
  have hPne1 : spectralProjGe hH 1 ≠ 1 := by
    intro h1
    have hv := congr_arg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦
      M *ᵥ (hH.eigenvectorBasis k₀).ofLp) h1
    rw [spectralProjGe_mulVec_eigenstate, Matrix.one_mulVec] at hv
    simp only [hk₀_val, show ¬((1 : ℝ) ≤ 0) by norm_num, ↓reduceIte] at hv
    exact hk₀_ne (congr_fun hv.symm 0)
  have hdark := (projectedFreqJumpOperator_lowEnergy_dark hH 1 hf_lt A
    (by rw [hk₀_val]; norm_num)).2.2
  have htarget := (projectedFreqJumpOperator_target_fixed_point hH 1 hf_le A hmin1).2
  have hK2_ne : projectedFreqJumpOperator hH 1 fhat A *ᵥ (hH.eigenvectorBasis i₂).ofLp ≠ 0 := by
    intro h0
    have hpair : star (hH.eigenvectorBasis i₁).ofLp ⬝ᵥ
        (projectedFreqJumpOperator hH 1 fhat A *ᵥ (hH.eigenvectorBasis i₂).ofLp) = 0 := by
      rw [h0, dotProduct_zero]
    rw [projectedFreqJumpOperator_eq_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec] at hpair
    have hP1 : star (hH.eigenvectorBasis i₁).ofLp ᵥ* spectralProjGe hH 1 =
        star (hH.eigenvectorBasis i₁).ofLp := by
      have hself := (isHermitian_spectralProjGe hH 1).eq
      rw [← hself, Matrix.vecMul_conjTranspose, star_star, spectralProjGe_mulVec_eigenstate]
      simp [hi₁_val]
    rw [hP1, freqJumpOperator_matrix_element, hi₁_val, hi₂_val] at hpair
    have hfneg : fhat (2 - 5) = 1 := by norm_num [fhat]
    rw [hfneg, one_mul] at hpair
    have hA12 : star (hH.eigenvectorBasis i₁).ofLp ⬝ᵥ (A *ᵥ (hH.eigenvectorBasis i₂).ofLp) =
        star ((hH.eigenvectorBasis i₁).ofLp 1) * (hH.eigenvectorBasis i₂).ofLp 2 := by
      simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hi₁_0, hi₁_2, hi₂_0, hi₂_1]
    rw [hA12] at hpair
    exact mul_ne_zero (star_ne_zero.mpr hi₁_ne) hi₂_ne hpair
  exact ⟨H, A, hH, fhat, k₀, i₁, i₂, hA, hgap, by rw [hk₀_val]; norm_num, hi₁_val, hi₂_val,
    hPne0, hPne1, hdark, htarget, hK2_ne⟩

/-! ### 3. Two-qubit (`4 × 4`) locality, frustration-free Bell state, and quasi-locality witness -/

/-- Unconditional 2-qubit (`4 × 4`) witness for `IsKLocal`, `tfim1DHamiltonian`, `IsQuasiLocal`,
and a nonzero `2`-local frustration-free `parentHamiltonian` annihilating the entangled Bell
state `|Φ⁺⟩ = |00⟩ + |11⟩`. -/
theorem witness_twoQubit_locality_and_quasiLocality :
    let Λ : Finset (Fin 2) := Finset.univ
    let dist : Fin 2 → Fin 2 → ℕ := fun i j ↦ if i = j then 0 else 1
    (tfim1DHamiltonian 2 1 1).IsHermitian ∧
    tfim1DHamiltonian 2 1 1 ≠ 0 ∧
    IsQuasiLocal dist Λ 0 (expDecaySiteSum dist Λ 0 1) ∧
    expDecaySiteSum dist Λ 0 1 ≠ 0 ∧
    ∃ (K : Fin 2 → Matrix (↥Λ → Fin 2) (↥Λ → Fin 2) ℂ) (ψ : (↥Λ → Fin 2) → ℂ),
      (∀ j : Fin 2, IsKLocal Λ 2 (K j)) ∧
      ψ ≠ 0 ∧
      parentHamiltonian Finset.univ K ≠ 0 ∧
      parentHamiltonian Finset.univ K *ᵥ ψ = 0 := by
  intro Λ dist
  let c00 : ↥Λ → Fin 2 := fun _ ↦ 0
  let c01 : ↥Λ → Fin 2 := fun i ↦ if i.1 = 0 then 0 else 1
  let Z0 := siteOp (Finset.mem_univ (0 : Fin 2)) pauliZ
  let Z1 := siteOp (Finset.mem_univ (1 : Fin 2)) pauliZ
  let X0 := siteOp (Finset.mem_univ (0 : Fin 2)) pauliX
  let X1 := siteOp (Finset.mem_univ (1 : Fin 2)) pauliX
  let flip0 : (↥Λ → Fin 2) → (↥Λ → Fin 2) := fun d i ↦ if i.1 = 0 then 1 - d i else d i
  let flip1 : (↥Λ → Fin 2) → (↥Λ → Fin 2) := fun d i ↦ if i.1 = 1 then 1 - d i else d i
  have hZ0_apply : ∀ a b : ↥Λ → Fin 2, Z0 a b =
      if a = b then (if a ⟨0, Finset.mem_univ 0⟩ = 0 then 1 else -1) else 0 := by
    intro a b
    rw [show Z0 = siteOp (Finset.mem_univ (0 : Fin 2)) pauliZ from rfl, siteOp_apply, pauliZ_eq_of]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      generalize a ⟨0, Finset.mem_univ 0⟩ = v
      fin_cases v <;> simp
    · simp only [hab, ↓reduceIte]
      split_ifs with hagree
      · have hne0 : a ⟨0, Finset.mem_univ 0⟩ ≠ b ⟨0, Finset.mem_univ 0⟩ := by
          intro h0; apply hab; funext ⟨i, hi⟩
          fin_cases i
          · exact h0
          · exact hagree ⟨1, hi⟩ (by simp)
        generalize a ⟨0, Finset.mem_univ 0⟩ = u at hne0
        generalize b ⟨0, Finset.mem_univ 0⟩ = v at hne0
        fin_cases u <;> fin_cases v <;> simp_all
      · rfl
  have hZ1_apply : ∀ a b : ↥Λ → Fin 2, Z1 a b =
      if a = b then (if a ⟨1, Finset.mem_univ 1⟩ = 0 then 1 else -1) else 0 := by
    intro a b
    rw [show Z1 = siteOp (Finset.mem_univ (1 : Fin 2)) pauliZ from rfl, siteOp_apply, pauliZ_eq_of]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      generalize a ⟨1, Finset.mem_univ 1⟩ = v
      fin_cases v <;> simp
    · simp only [hab, ↓reduceIte]
      split_ifs with hagree
      · have hne1 : a ⟨1, Finset.mem_univ 1⟩ ≠ b ⟨1, Finset.mem_univ 1⟩ := by
          intro h1; apply hab; funext ⟨i, hi⟩
          fin_cases i
          · exact hagree ⟨0, hi⟩ (by simp)
          · exact h1
        generalize a ⟨1, Finset.mem_univ 1⟩ = u at hne1
        generalize b ⟨1, Finset.mem_univ 1⟩ = v at hne1
        fin_cases u <;> fin_cases v <;> simp_all
      · rfl
  have hX0_apply : ∀ a b : ↥Λ → Fin 2, X0 a b = if b = flip0 a then 1 else 0 := by
    intro a b
    rw [show X0 = siteOp (Finset.mem_univ (0 : Fin 2)) pauliX from rfl, siteOp_apply]
    by_cases hb : b = flip0 a
    · subst hb
      simp only [↓reduceIte, flip0]
      have hagree : ∀ x : ↥Λ, (x : Fin 2) ≠ 0 → a x = (if x.1 = 0 then 1 - a x else a x) := by
        intro ⟨i, _⟩ hi; fin_cases i <;> simp at hi ⊢
      split_ifs with h
      · generalize a ⟨0, Finset.mem_univ 0⟩ = u
        fin_cases u <;> simp [pauliX_eq_of]
      · exact absurd hagree h
    · simp only [hb, ↓reduceIte]
      split_ifs with hagree
      · have heq0 : a ⟨0, Finset.mem_univ 0⟩ = b ⟨0, Finset.mem_univ 0⟩ := by
          by_contra hne
          apply hb; funext ⟨i, hi⟩
          fin_cases i
          · change b ⟨0, hi⟩ = if (0 : Fin 2) = 0 then 1 - a ⟨0, hi⟩ else a ⟨0, hi⟩
            simp only [↓reduceIte]
            generalize a ⟨0, hi⟩ = u at hne; generalize b ⟨0, hi⟩ = v at hne
            fin_cases u <;> fin_cases v <;> simp_all
          · change b ⟨1, hi⟩ = if (1 : Fin 2) = 0 then 1 - a ⟨1, hi⟩ else a ⟨1, hi⟩
            simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
            exact (hagree ⟨1, hi⟩ (by simp)).symm
        rw [heq0]
        generalize b ⟨0, Finset.mem_univ 0⟩ = u
        fin_cases u <;> simp [pauliX_eq_of]
      · rfl
  have hX1_apply : ∀ a b : ↥Λ → Fin 2, X1 a b = if b = flip1 a then 1 else 0 := by
    intro a b
    rw [show X1 = siteOp (Finset.mem_univ (1 : Fin 2)) pauliX from rfl, siteOp_apply]
    by_cases hb : b = flip1 a
    · subst hb
      simp only [↓reduceIte, flip1]
      have hagree : ∀ x : ↥Λ, (x : Fin 2) ≠ 1 → a x = (if x.1 = 1 then 1 - a x else a x) := by
        intro ⟨i, _⟩ hi; fin_cases i <;> simp at hi ⊢
      split_ifs with h
      · generalize a ⟨1, Finset.mem_univ 1⟩ = u
        fin_cases u <;> simp [pauliX_eq_of]
      · exact absurd hagree h
    · simp only [hb, ↓reduceIte]
      split_ifs with hagree
      · have heq1 : a ⟨1, Finset.mem_univ 1⟩ = b ⟨1, Finset.mem_univ 1⟩ := by
          by_contra hne
          apply hb; funext ⟨i, hi⟩
          fin_cases i
          · change b ⟨0, hi⟩ = if (0 : Fin 2) = 1 then 1 - a ⟨0, hi⟩ else a ⟨0, hi⟩
            simp only [Fin.zero_eq_one_iff, Nat.reduceEqDiff, ↓reduceIte]
            exact (hagree ⟨0, hi⟩ (by simp)).symm
          · change b ⟨1, hi⟩ = if (1 : Fin 2) = 1 then 1 - a ⟨1, hi⟩ else a ⟨1, hi⟩
            simp only [↓reduceIte]
            generalize a ⟨1, hi⟩ = u at hne; generalize b ⟨1, hi⟩ = v at hne
            fin_cases u <;> fin_cases v <;> simp_all
        rw [heq1]
        generalize b ⟨1, Finset.mem_univ 1⟩ = u
        fin_cases u <;> simp [pauliX_eq_of]
      · rfl
  have htfim_ne : tfim1DHamiltonian 2 1 1 ≠ 0 := by
    intro h0
    have hval := congr_fun (congr_fun h0 c00) c00
    rw [tfim1DHamiltonian_eq_sum] at hval
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      Fin.sum_univ_two, Matrix.zero_apply] at hval
    have hZ0_c : Z0 c00 c00 = 1 := by simp [hZ0_apply, c00]
    have hZ1_c : Z1 c00 c00 = 1 := by simp [hZ1_apply, c00]
    have hXX_c : (X0 * X1) c00 c00 = 0 := by
      simp only [Matrix.mul_apply, hX0_apply, hX1_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hne : c00 ≠ flip1 (flip0 c00) := by
        intro heq
        have h := congr_fun heq ⟨0, Finset.mem_univ 0⟩
        simp [c00, flip0, flip1] at h
      simp [hne]
    have hsum1 : ∑ i : Fin (2 - 1),
        (siteOp (Finset.mem_univ (⟨i.1, by omega⟩ : Fin 2)) pauliX *
          siteOp (Finset.mem_univ (⟨i.1 + 1, by omega⟩ : Fin 2)) pauliX) c00 c00 =
        (X0 * X1) c00 c00 := by
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (2 - 1))]
      · intro i _ hi; exfalso; apply hi; exact Fin.ext (by omega)
      · simp
    rw [hsum1] at hval
    change ((-1 : ℝ) : ℂ) * (Z0 c00 c00 + Z1 c00 c00) + ((-1 : ℝ) : ℂ) * (X0 * X1) c00 c00 = 0
      at hval
    rw [hZ0_c, hZ1_c, hXX_c] at hval
    norm_num at hval
  have hql_ne : expDecaySiteSum dist Λ 0 1 ≠ 0 := by
    intro h0
    have hval := congr_fun (congr_fun h0 c00) c01
    rw [expDecaySiteSum_eq_sum] at hval
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hval
    have hterm : ∀ k ∈ Λ.attach,
        ((Real.exp (-(1 : ℝ) * (dist k.1 0 : ℝ)) : ℝ) : ℂ) * siteOp k.2 pauliX c00 c01 =
        if k.1 = 1 then ((Real.exp (-1) : ℝ) : ℂ) else 0 := by
      intro ⟨k, hk⟩ _
      fin_cases k
      · have hne : c01 ≠ flip0 c00 := by
          intro heq
          have h := congr_fun heq ⟨0, Finset.mem_univ 0⟩
          simp [c00, c01, flip0] at h
        have hX0_0 : siteOp hk pauliX c00 c01 = 0 := by
          simpa [X0, hne] using hX0_apply c00 c01
        simp [hX0_0]
      · have heq : c01 = flip1 c00 := by
          ext ⟨i, _⟩; fin_cases i <;> simp [c00, c01, flip1]
        have hX1_1 : siteOp hk pauliX c00 c01 = 1 := by
          simpa [X1, heq] using hX1_apply c00 c01
        simp [hX1_1, dist]
    rw [Finset.sum_congr rfl hterm] at hval
    have hsum : ∑ k ∈ Λ.attach, (if k.1 = (1 : Fin 2) then ((Real.exp (-1) : ℝ) : ℂ) else 0) =
        ((Real.exp (-1) : ℝ) : ℂ) := by
      rw [Finset.sum_eq_single ⟨1, Finset.mem_univ 1⟩]
      · simp
      · intro ⟨k, _⟩ _ hne; fin_cases k <;> simp_all
      · simp
    rw [hsum] at hval
    have hre := congr_arg Complex.re hval
    simp only [Complex.zero_re, Complex.ofReal_re] at hre
    exact (Real.exp_pos (-1)).ne' hre
  -- Bell-state stabilizers `K 0 = 1 - Z_0 Z_1`, `K 1 = 1 - X_0 X_1`.
  let K : Fin 2 → Matrix (↥Λ → Fin 2) (↥Λ → Fin 2) ℂ :=
    fun j ↦ if j = 0 then 1 - Z0 * Z1 else 1 - X0 * X1
  let ψ : (↥Λ → Fin 2) → ℂ := fun c ↦ if c ⟨0, Finset.mem_univ 0⟩ = c ⟨1, Finset.mem_univ 1⟩
    then 1 else 0
  have hK_local : ∀ j : Fin 2, IsKLocal Λ 2 (K j) := by
    intro j
    exact ⟨Λ, Finset.Subset.refl Λ, by simp [Λ], ⟨K j, by simp⟩⟩
  have hψ_ne : ψ ≠ 0 := by
    intro h0
    have hc := congr_fun h0 c00
    simp [ψ, c00] at hc
  have hK0ψ : K 0 *ᵥ ψ = 0 := by
    ext c
    simp only [K, ↓reduceIte, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply,
      sub_eq_zero]
    rw [← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct, hZ0_apply, hZ1_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    dsimp only [ψ]
    generalize c ⟨0, Finset.mem_univ 0⟩ = u
    generalize c ⟨1, Finset.mem_univ 1⟩ = v
    fin_cases u <;> fin_cases v <;> simp
  have hK1ψ : K 1 *ᵥ ψ = 0 := by
    ext c
    simp only [K, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, Matrix.sub_mulVec,
      Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
    rw [← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct, hX0_apply, hX1_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [ψ, flip0, flip1, ↓reduceIte, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff,
      Nat.reduceEqDiff]
    generalize c ⟨0, Finset.mem_univ 0⟩ = u
    generalize c ⟨1, Finset.mem_univ 1⟩ = v
    fin_cases u <;> fin_cases v <;> simp
  have hPψ : parentHamiltonian Finset.univ K *ᵥ ψ = 0 := by
    rw [parentHamiltonian_mulVec_eq_zero_iff]
    intro j _
    fin_cases j
    · exact hK0ψ
    · exact hK1ψ
  have hP_ne : parentHamiltonian Finset.univ K ≠ 0 := by
    intro h0
    have hv : parentHamiltonian Finset.univ K *ᵥ (Pi.single c01 1) = 0 := by rw [h0]; simp
    have hK0_c01 := (parentHamiltonian_mulVec_eq_zero_iff Finset.univ K (Pi.single c01 1)).mp hv
      0 (Finset.mem_univ 0)
    have hcontr : (1 - Z0 * Z1) c01 c01 = 2 := by
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, hZ0_apply, hZ1_apply,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, c01]
      norm_num
    have hmul_c : (K 0 *ᵥ Pi.single c01 (1 : ℂ)) c01 = (1 - Z0 * Z1) c01 c01 := by
      simp only [K, ↓reduceIte, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single c01]
      · simp
      · intro x _ hx; simp [Pi.single_eq_of_ne hx]
      · simp
    rw [hK0_c01, Pi.zero_apply] at hmul_c
    rw [hcontr] at hmul_c
    norm_num at hmul_c
  exact ⟨isHermitian_tfim1DHamiltonian 2 1 1, htfim_ne,
    isQuasiLocal_expDecaySiteSum dist Λ 0 one_pos, hql_ne, K, ψ, hK_local, hψ_ne, hP_ne, hPψ⟩

/-! ### 4. Classical DBC and quantum KMS DBC Gibbs-sampler witness -/

/-- Unconditional witnesses for classical DBC (`main.tex:474`) and a genuinely non-trivial
`2 × 2` Davies quantum Gibbs sampler satisfying exact KMS detailed balance (`SatisfiesKMSDBC`),
Gibbs stationarity `ℒ(σ_β) = 0`, and Hilbert–Schmidt Hermiticity of `kmsSimilarityTransform`
(`main.tex:490, 500`). -/
theorem witness_classical_and_quantum_KMS_DBC :
    (∃ (L : Matrix (Fin 2) (Fin 2) ℝ) (π : Fin 2 → ℝ),
      L ≠ 0 ∧ π 0 + π 1 = 1 ∧ SatisfiesClassicalDBC L π ∧ L *ᵥ π = 0) ∧
    (∃ (H : Matrix (Fin 2) (Fin 2) ℂ) (K : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ),
      H.IsHermitian ∧
      SatisfiesKMSDBC (gibbsDensityMatrix H 1) (lindbladianDual 0 Finset.univ K) ∧
      lindbladian 0 Finset.univ K (gibbsDensityMatrix H 1) = 0 ∧
      lindbladian 0 Finset.univ K (Matrix.diagonal ![1, 0]) ≠ 0 ∧
      ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ,
        ((kmsSimilarityTransform (gibbsDensityMatrix H 1)
            (lindbladian 0 Finset.univ K) X)ᴴ * Y).trace =
          (Xᴴ * kmsSimilarityTransform (gibbsDensityMatrix H 1)
            (lindbladian 0 Finset.univ K) Y).trace) := by
  refine ⟨?_, ?_⟩
  · let L : Matrix (Fin 2) (Fin 2) ℝ := !![(-1 : ℝ), 2; 1, -2]
    let π : Fin 2 → ℝ := ![2 / 3, 1 / 3]
    have hLne : L ≠ 0 := by
      intro h0
      have h00 := congr_fun (congr_fun h0 0) 0
      simp [L] at h00
    have hdbc : SatisfiesClassicalDBC L π := by
      refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
      · fin_cases i <;> fin_cases j <;> simp [L, π] <;> norm_num
      · fin_cases j <;> simp [L, Fin.sum_univ_two]
    exact ⟨L, π, hLne, by norm_num [π], hdbc, classicalDBC_mulVec_eq_zero hdbc⟩
  · let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(0 : ℂ), 1]
    have hH : H.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
      congr 1; funext i; fin_cases i <;> simp
    set c : ℝ := Real.exp (-(1 / 2 : ℝ))
    have hc_pos : 0 < c := Real.exp_pos _
    have hc_sq : c * c = Real.exp (-1) := by
      rw [← Real.exp_add]; congr 1; ring
    let K : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
      ![!![0, 1; 0, 0], (c : ℂ) • !![0, 0; 1, 0]]
    set Z : ℝ := 1 + Real.exp (-1)
    have hZ_pos : 0 < Z := by positivity
    have hexpH : NormedSpace.exp (-((1 : ℝ) • H)) =
        Matrix.diagonal ![(1 : ℂ), (Real.exp (-1) : ℂ)] := by
      have harg : -((1 : ℝ) • H) = Matrix.diagonal ![(0 : ℂ), -1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [H]
      rw [harg, Matrix.exp_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, exp_pi_apply_wit]
        fin_cases i
        · simp
        · simp [Complex.ofReal_exp]
      · simp [hij]
    have hZ_eq : gibbsPartitionFunction H 1 = (Z : ℂ) := by
      rw [gibbsPartitionFunction_eq_trace, hexpH]
      simp [Z, Matrix.trace, Fin.sum_univ_two]
    have hσ_eq : gibbsDensityMatrix H 1 =
        Matrix.diagonal fun i : Fin 2 ↦
          if i = 0 then ((Z⁻¹ : ℝ) : ℂ) else ((Z⁻¹ * Real.exp (-1) : ℝ) : ℂ) := by
      rw [gibbsDensityMatrix_eq_smul, hZ_eq, hexpH]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    set sZ : ℝ := (Real.sqrt Z)⁻¹
    have hsZ_pos : 0 < sZ := inv_pos.mpr (Real.sqrt_pos.mpr hZ_pos)
    have hsZ_sq : sZ * sZ = Z⁻¹ := by
      simp only [sZ, ← mul_inv, Real.mul_self_sqrt hZ_pos.le]
    let D : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (sZ : ℂ) else ((sZ * c : ℝ) : ℂ)
    have hD_psd : D.PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      fin_cases i
      · change 0 ≤ ((sZ : ℝ) : ℂ)
        simp [Complex.le_def, hsZ_pos.le]
      · change 0 ≤ ((sZ * c : ℝ) : ℂ)
        simp [Complex.le_def, mul_nonneg hsZ_pos.le hc_pos.le]
    have hD_sq : D * D = gibbsDensityMatrix H 1 := by
      rw [hσ_eq, Matrix.diagonal_mul_diagonal]
      ext i j
      fin_cases i <;> fin_cases j
      · change (sZ : ℂ) * (sZ : ℂ) = ((Z⁻¹ : ℝ) : ℂ)
        rw [← Complex.ofReal_mul, hsZ_sq]
      · simp
      · simp
      · change ((sZ * c : ℝ) : ℂ) * ((sZ * c : ℝ) : ℂ) = ((Z⁻¹ * Real.exp (-1) : ℝ) : ℂ)
        rw [← Complex.ofReal_mul]
        congr 1
        calc (sZ * c) * (sZ * c) = (sZ * sZ) * (c * c) := by ring
          _ = Z⁻¹ * Real.exp (-1) := by rw [hsZ_sq, hc_sq]
    have hsqrt_eq : CFC.sqrt (gibbsDensityMatrix H 1) = D := by
      rw [CFC.sqrt_eq_iff _ _ (posDef_gibbsDensityMatrix hH 1).posSemidef.nonneg hD_psd.nonneg]
      exact hD_sq
    have hkms : SatisfiesKMSDBC (gibbsDensityMatrix H 1) (lindbladianDual 0 Finset.univ K) := by
      intro X Y
      rw [kmsInner_eq_trace, kmsInner_eq_trace, hsqrt_eq]
      simp only [lindbladianDual_apply, Fin.sum_univ_two, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.conjTranspose_apply, Matrix.zero_apply, smul_eq_mul,
        D, K, Matrix.diagonal_apply, Complex.star_def]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.smul_apply,
        smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, ↓reduceIte,
        Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
        map_add, map_sub, map_mul, map_zero, map_one, map_inv₀, map_ofNat, Complex.conj_ofReal,
        zero_mul, mul_zero, add_zero, zero_add, mul_one, sub_zero]
      push_cast
      ring
    have hstat := (gksl_gibbs_eq_zero_of_satisfiesKMSDBC hH Matrix.isHermitian_zero 1
      Finset.univ K hkms).1
    have hLne : lindbladian 0 Finset.univ K (Matrix.diagonal ![1, 0]) ≠ 0 := by
      intro h0
      have h00 := congr_fun (congr_fun h0 0) 0
      rw [lindbladian_apply, coherentLindbladian_apply, zero_mul, mul_zero, sub_zero, smul_zero,
        zero_add, Fin.sum_univ_two] at h00
      simp only [dissipator_apply, K, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
        smul_eq_mul, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, ↓reduceIte,
        Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, Nat.reduceEqDiff, Complex.star_def,
        Complex.conj_ofReal, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one,
        Matrix.zero_apply] at h00
      have hcc : (c : ℂ) * (c : ℂ) = 0 := by linear_combination -h00
      have hre := congr_arg Complex.re hcc
      rw [← Complex.ofReal_mul, Complex.ofReal_re, Complex.zero_re] at hre
      nlinarith [hc_pos]
    have hdual : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ,
        (Xᴴ * lindbladian 0 Finset.univ K Y).trace =
          ((lindbladianDual 0 Finset.univ K X)ᴴ * Y).trace := by
      intro X Y
      have h := congr_arg star
        (trace_conjTranspose_lindbladian_mul Finset.univ K Matrix.isHermitian_zero Y X)
      simpa only [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose] using h
    have hherm := (satisfiesKMSDBC_iff_isHermitian_kmsSimilarityTransform
      (posDef_gibbsDensityMatrix hH 1) hdual).mp hkms
    exact ⟨H, K, hH, hkms, hstat, hLne, hherm⟩

/-! ### 5. Non-normal Jordan-block eigenpair and tight unitary block-encoding witness -/

/-- Unconditional witnesses for §3.5 (`main.tex:546–558`):
(a) a genuinely non-normal `2 × 2` Jordan block `A = [[2, 1], [0, 2]]` (`A† A ≠ A A†`) with
eigenpair `A |0⟩ = 2 |0⟩` reduced to a zero-energy ground state of `gramHamiltonian (A - 2 I)`,
and
(b) a tight `4 × 4` unitary block encoding of `T = diag(1, 2)` achieving `α = ‖T‖ = 2`. -/
theorem witness_nonnormal_eigenpair_and_blockEncoding :
    (∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (lam : ℂ) (v : EuclideanSpace ℂ (Fin 2)),
      Aᴴ * A ≠ A * Aᴴ ∧
      ‖v‖ = 1 ∧
      A *ᵥ v.ofLp = lam • v.ofLp ∧
      gramHamiltonian (shiftedMatrix A lam) ≠ 0 ∧
      gramHamiltonian (shiftedMatrix A lam) *ᵥ v.ofLp = 0) ∧
    (∃ (T : Matrix (Fin 2) (Fin 2) ℂ) (U : Matrix (Fin 4) (Fin 4) ℂ)
      (P Q : Matrix (Fin 4) (Fin 2) ℂ),
      IsBlockEncoding T 2 U P Q ∧
      Matrix.OrderedSVD.spectralOpNorm T = 2) := by
  refine ⟨?_, ?_⟩
  · let A : Matrix (Fin 2) (Fin 2) ℂ := !![(2 : ℂ), 1; 0, 2]
    let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have hnn : Aᴴ * A ≠ A * Aᴴ := by
      intro h
      have h00 := congr_fun (congr_fun h 0) 0
      simp [A, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] at h00
    have hv : ‖v‖ = 1 := by
      have hsq : ‖v‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [v]
      nlinarith [norm_nonneg v]
    have heig : A *ᵥ v.ofLp = (2 : ℂ) • v.ofLp := by
      ext i; fin_cases i <;> simp [A, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hGne : gramHamiltonian (shiftedMatrix A 2) ≠ 0 := by
      intro h0
      have h11 := congr_fun (congr_fun h0 1) 1
      rw [gramHamiltonian_eq_conjTranspose_mul, shiftedMatrix_eq_sub] at h11
      simp [A, Matrix.mul_apply, Fin.sum_univ_two] at h11
    exact ⟨A, 2, v, hnn, hv, heig, hGne,
      (eigenpair_iff_gramHamiltonian_mulVec_eq_zero A 2 v.ofLp).mp heig⟩
  · let T : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 2]
    let s : ℂ := ((Real.sqrt 3 / 2 : ℝ) : ℂ)
    let U : Matrix (Fin 4) (Fin 4) ℂ :=
      !![(1 / 2 : ℂ), 0, s, 0;
         0, 1, 0, 0;
         s, 0, -(1 / 2 : ℂ), 0;
         0, 0, 0, -1]
    let P : Matrix (Fin 4) (Fin 2) ℂ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
    have hs_conj : (starRingEnd ℂ) s = s := Complex.conj_ofReal _
    have hs2 : s * s = (3 / 4 : ℂ) := by
      simp only [s, ← Complex.ofReal_mul]
      have h : (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) = (3 : ℝ) / 4 := by
        have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
        linarith
      rw [h]; push_cast; rfl
    have hU : U ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff']
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [U, Matrix.mul_apply, Fin.sum_univ_four, hs_conj, hs2, map_ofNat] <;>
        ring
    have hP : Pᴴ * P = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_four]
    have hsub : Pᴴ * U * P = ((2 : ℝ) : ℂ)⁻¹ • T := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P, U, T, Matrix.mul_apply, Fin.sum_univ_four]
    have hbe : IsBlockEncoding T 2 U P P := ⟨by norm_num, hU, hP, hP, hsub⟩
    have hle : Matrix.OrderedSVD.spectralOpNorm T ≤ 2 :=
      spectralOpNorm_le_of_isBlockEncoding hbe
    have hge : 2 ≤ Matrix.OrderedSVD.spectralOpNorm T := by
      let e1 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
      have he1 : ‖e1‖ = 1 := by
        have hsq : ‖e1‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e1]
        nlinarith [norm_nonneg e1]
      have hTe1 : ‖Matrix.toEuclideanLin T e1‖ = 2 := by
        have hsq : ‖Matrix.toEuclideanLin T e1‖ ^ 2 = 4 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [T, e1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          norm_num
        nlinarith [norm_nonneg (Matrix.toEuclideanLin T e1)]
      have hbd := Matrix.OrderedSVD.norm_toEuclideanLin_le_spectralOpNorm_mul T e1
      rw [hTe1, he1, mul_one] at hbd
      exact hbd
    exact ⟨T, U, P, P, hbe, le_antisymm hle hge⟩

end Papers.arxiv_2505_21308
