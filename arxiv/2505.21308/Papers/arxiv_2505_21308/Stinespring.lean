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

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2505_21308.Defs
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# First-Order Stinespring Dilation Channel and Norm Equivalence (`arXiv:2505.21308`, §2.2)

This module constructs the block off-diagonal dilated Hamiltonian `H̃ = [[0, K†], [K, 0]]`, the
dilation unitary `U_D = e^{-i H̃ √Δt}`, the first-order Stinespring channel
`Φ(ρ) = Tr_a[U_D (|0⟩⟨0| ⊗ ρ) U_D†]` (`eqn:lindblad_hamsim_first`, `main.tex:282–291`), and the
general multi-ancilla Stinespring channel (`eqn:stinespring_highorder`, `main.tex:307`), and
establishes the `ℓ²`-operator/trace-norm equivalence and the second-order Taylor remainder bound
for `Φ(ρ) - (ρ + Δt ℒ_K(ρ))`.

## Main definitions

- `Papers.arxiv_2505_21308.dilatedHamiltonian`: block off-diagonal Hermitian dilation `H̃`.
- `Papers.arxiv_2505_21308.stinespringUnitary`: unitary evolution `U_D = e^{-i H̃ √Δt}`.
- `Papers.arxiv_2505_21308.stinespringChannel`: single-ancilla channel `Φ`.
- `Papers.arxiv_2505_21308.generalStinespringChannel`: general multi-ancilla Stinespring
  channel.

## Main results

- `traceNorm_le_card_mul_l2OpNorm`, `l2OpNorm_le_traceNorm`, `traceNorm_eq_one_of_isDensityMatrix`:
  operator/trace-norm equivalence on complex matrices.
- `isHermitian_dilatedHamiltonian`, `stinespringUnitary_mem_unitaryGroup`: Hermiticity and
  unitarity of the dilation.
- `generalStinespringChannel_eq_kraus`, `isDensityMatrix_generalStinespringChannel`,
  `traceNorm_generalStinespringChannel_le`: Kraus form, CPTP preservation, and trace-norm
  contractivity.
- `exists_stinespringChannel_taylor_bound`: second-order Taylor bound
  `‖Φ(ρ) - (ρ + Δt ℒ_K(ρ))‖ ≤ C (Δt)² ‖ρ‖` on `[0, 1]`.
-/

public section

noncomputable section

open Complex Matrix
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2505_21308

/-! ### Operator/trace-norm equivalence and exponential Taylor remainder -/

section NormBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Any unitary matrix has `ℓ²` operator norm at most `1`. -/
theorem l2OpNorm_le_one_of_mem_unitaryGroup {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) : ‖U‖ ≤ 1 := by
  have hU' : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  have hsq : ‖U‖ ^ 2 ≤ 1 := by
    have hcs : ‖Uᴴ * U‖ = ‖U‖ * ‖U‖ := CStarRing.norm_star_mul_self
    rw [hU'] at hcs
    have h1 : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
    nlinarith [sq_nonneg ‖U‖]
  nlinarith [norm_nonneg U]

/-- The trace norm of any square matrix is bounded by `|ι| * ‖A‖`. -/
theorem traceNorm_le_card_mul_l2OpNorm (A : Matrix ι ι ℂ) :
    A.traceNorm ≤ (Fintype.card ι : ℝ) * ‖A‖ := by
  obtain ⟨U, hU, hval, _⟩ := Matrix.traceNorm_eq_max_re_trace A
  have hU_le : ‖Uᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact l2OpNorm_le_one_of_mem_unitaryGroup hU
  calc A.traceNorm
      = (Uᴴ * A).trace.re := hval.symm
    _ ≤ ‖(Uᴴ * A).trace‖ := Complex.re_le_norm _
    _ ≤ (Fintype.card ι : ℝ) * ‖Uᴴ * A‖ := Matrix.norm_trace_le_card_mul_l2_opNorm _
    _ ≤ (Fintype.card ι : ℝ) * (‖Uᴴ‖ * ‖A‖) :=
        mul_le_mul_of_nonneg_left (norm_mul_le Uᴴ A) (Nat.cast_nonneg _)
    _ ≤ (Fintype.card ι : ℝ) * (1 * ‖A‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hU_le (norm_nonneg A)) (Nat.cast_nonneg _)
    _ = (Fintype.card ι : ℝ) * ‖A‖ := by ring

/-- The `ℓ²` operator norm of any square matrix is at most its trace norm. -/
theorem l2OpNorm_le_traceNorm (A : Matrix ι ι ℂ) : ‖A‖ ≤ A.traceNorm := by
  obtain ⟨U, hU, hpolar⟩ := Matrix.exists_unitary_polar A
  set H : Matrix ι ι ℂ := CFC.sqrt (Aᴴ * A)
  have hH_psd : H.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hH_herm : H.IsHermitian := hH_psd.isHermitian
  have hU_le : ‖U‖ ≤ 1 := l2OpNorm_le_one_of_mem_unitaryGroup hU
  have hA_le_H : ‖A‖ ≤ ‖H‖ := by
    rw [← hpolar]
    calc ‖U * H‖ ≤ ‖U‖ * ‖H‖ := norm_mul_le U H
      _ ≤ 1 * ‖H‖ := mul_le_mul_of_nonneg_right hU_le (norm_nonneg H)
      _ = ‖H‖ := one_mul _
  let V : Matrix ι ι ℂ := hH_herm.eigenvectorUnitary
  have hV_le : ‖V‖ ≤ 1 := l2OpNorm_le_one_of_mem_unitaryGroup hH_herm.eigenvectorUnitary.2
  have hVh_le : ‖Vᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hV_le
  let D : Matrix ι ι ℂ := Matrix.diagonal fun i ↦ (hH_herm.eigenvalues i : ℂ)
  have hH_eq : H = V * D * Vᴴ := by
    have hUD : Unitary.conjStarAlgAut ℂ _ (star hH_herm.eigenvectorUnitary) H = D :=
      hH_herm.conjStarAlgAut_star_eigenvectorUnitary
    have hUD' : Vᴴ * H * V = D := by
      simpa only [V, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star,
        Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose] using hUD
    have hVV : V * Vᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hH_herm.eigenvectorUnitary.2
    calc H = 1 * H * 1 := by simp
      _ = (V * Vᴴ) * H * (V * Vᴴ) := by rw [hVV]
      _ = V * (Vᴴ * H * V) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * D * Vᴴ := by rw [hUD']
  have hD_le : ‖D‖ ≤ ∑ i : ι, |hH_herm.eigenvalues i| := by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)).2 fun i ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun j : ι ↦ |hH_herm.eigenvalues j|)
      (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have hH_norm : ‖H‖ ≤ ∑ i : ι, |hH_herm.eigenvalues i| := by
    calc ‖H‖ = ‖V * D * Vᴴ‖ := congrArg norm hH_eq
      _ ≤ ‖V * D‖ * ‖Vᴴ‖ := norm_mul_le _ _
      _ ≤ (‖V‖ * ‖D‖) * ‖Vᴴ‖ := mul_le_mul_of_nonneg_right (norm_mul_le V D) (norm_nonneg Vᴴ)
      _ ≤ (1 * ‖D‖) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hV_le (norm_nonneg D)) hVh_le (norm_nonneg Vᴴ)
            (by positivity)
      _ = ‖D‖ := by ring
      _ ≤ ∑ i : ι, |hH_herm.eigenvalues i| := hD_le
  have hH_tr : H.traceNorm = A.traceNorm := by
    have htr : H.traceNorm = ∑ i : ι, |hH_herm.eigenvalues i| :=
      hH_herm.traceNorm_eq_sum_abs_eigenvalues
    have hA_tr : A.traceNorm = H.trace.re := rfl
    have hH_trace : H.trace.re = ∑ i : ι, |hH_herm.eigenvalues i| := by
      rw [hH_herm.trace_eq_sum_eigenvalues]
      simp only [Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp [abs_of_nonneg (hH_psd.eigenvalues_nonneg i)]
    rw [htr, hA_tr, hH_trace]
  calc ‖A‖ ≤ ‖H‖ := hA_le_H
    _ ≤ ∑ i : ι, |hH_herm.eigenvalues i| := hH_norm
    _ = H.traceNorm := hH_herm.traceNorm_eq_sum_abs_eigenvalues.symm
    _ = A.traceNorm := hH_tr

/-- Every density matrix has trace norm equal to `1`. -/
theorem traceNorm_eq_one_of_isDensityMatrix {ρ : Matrix ι ι ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) : ρ.traceNorm = 1 := by
  have hH : ρ.IsHermitian := hρ.posSemidef.isHermitian
  rw [hH.traceNorm_eq_sum_abs_eigenvalues]
  have hsum : ∑ i : ι, |hH.eigenvalues i| = ∑ i : ι, hH.eigenvalues i :=
    Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hρ.posSemidef.eigenvalues_nonneg i)
  rw [hsum]
  have hre := congr_arg Complex.re hH.trace_eq_sum_eigenvalues
  rw [hρ.trace_eq_one, Complex.one_re, Complex.re_sum] at hre
  simpa using hre.symm

/-- Every density matrix has `ℓ²` operator norm at most `1`. -/
theorem l2OpNorm_le_one_of_isDensityMatrix {ρ : Matrix ι ι ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) : ‖ρ‖ ≤ 1 :=
  (l2OpNorm_le_traceNorm ρ).trans (traceNorm_eq_one_of_isDensityMatrix hρ).le

/-- Continuity of `Matrix.traceNorm` on `Matrix ι ι ℂ`. -/
theorem continuous_traceNorm : Continuous (Matrix.traceNorm : Matrix ι ι ℂ → ℝ) := by
  rw [Metric.continuous_iff]
  intro A ε hε
  let d : ℝ := (Fintype.card ι : ℝ) + 1
  have hd : 0 < d := by positivity
  refine ⟨ε / d, div_pos hε hd, fun B hB ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 : B.traceNorm - A.traceNorm ≤ (B - A).traceNorm := by
    have htri := Matrix.traceNorm_add_le (B - A) A
    rw [sub_add_cancel] at htri
    linarith
  have h2 : A.traceNorm - B.traceNorm ≤ (B - A).traceNorm := by
    have htri := Matrix.traceNorm_add_le (A - B) B
    rw [sub_add_cancel, ← neg_sub B A, Matrix.traceNorm_neg] at htri
    linarith
  have habs : |B.traceNorm - A.traceNorm| ≤ (B - A).traceNorm := abs_le.mpr ⟨by linarith, h1⟩
  have hle : (B - A).traceNorm ≤ (Fintype.card ι : ℝ) * ‖B - A‖ :=
    traceNorm_le_card_mul_l2OpNorm (B - A)
  have hdist : ‖B - A‖ < ε / d := by simpa [dist_eq_norm] using hB
  have hcard_lt : (Fintype.card ι : ℝ) < d := by simp [d]
  have hmul : (Fintype.card ι : ℝ) * ‖B - A‖ < d * (ε / d) := by
    calc (Fintype.card ι : ℝ) * ‖B - A‖
        ≤ (Fintype.card ι : ℝ) * (ε / d) :=
          mul_le_mul_of_nonneg_left hdist.le (Nat.cast_nonneg _)
      _ < d * (ε / d) := mul_lt_mul_of_pos_right hcard_lt (div_pos hε hd)
  rw [mul_div_cancel₀ _ hd.ne'] at hmul
  exact habs.trans_lt (hle.trans_lt hmul)

/-- Universal exponential Taylor remainder bound in any complex Banach algebra for `k ≥ 1`:
`‖exp x - ∑_{n < k} (n!)⁻¹ x^n‖ ≤ ‖x‖^k * exp ‖x‖`. -/
theorem norm_exp_sub_sum_range_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] (x : 𝔸) {k : ℕ} (hk : 1 ≤ k) :
    ‖NormedSpace.exp x - ∑ n ∈ Finset.range k, (n.factorial : ℂ)⁻¹ • x ^ n‖ ≤
      ‖x‖ ^ k * Real.exp ‖x‖ := by
  have hsum : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • x ^ n) (NormedSpace.exp x) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) x
  have htail : HasSum (fun m : ℕ ↦ (((m + k).factorial : ℂ)⁻¹ • x ^ (m + k)))
      (NormedSpace.exp x - ∑ n ∈ Finset.range k, (n.factorial : ℂ)⁻¹ • x ^ n) :=
    (hasSum_nat_add_iff' k).mpr hsum
  have hreal_sum : HasSum (fun m : ℕ ↦ ‖x‖ ^ k * ((m.factorial : ℝ)⁻¹ * ‖x‖ ^ m))
      (‖x‖ ^ k * Real.exp ‖x‖) := by
    have hre : HasSum (fun m : ℕ ↦ (m.factorial : ℝ)⁻¹ * ‖x‖ ^ m) (Real.exp ‖x‖) := by
      have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖x‖
      simpa [Real.exp_eq_exp_ℝ, smul_eq_mul] using hs
    exact hre.mul_left (‖x‖ ^ k)
  have hterm : ∀ m : ℕ, ‖(((m + k).factorial : ℂ)⁻¹ • x ^ (m + k))‖ ≤
      ‖x‖ ^ k * ((m.factorial : ℝ)⁻¹ * ‖x‖ ^ m) := by
    intro m
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have hpow : ‖x ^ (m + k)‖ ≤ ‖x‖ ^ (m + k) := norm_pow_le' x (Nat.add_pos_right m hk)
    have hfac : (m.factorial : ℝ) ≤ ((m + k).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_add_right m k)
    have hfac_pos : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    have hinv : ((m + k).factorial : ℝ)⁻¹ ≤ (m.factorial : ℝ)⁻¹ := inv_anti₀ hfac_pos hfac
    calc ((m + k).factorial : ℝ)⁻¹ * ‖x ^ (m + k)‖
        ≤ (m.factorial : ℝ)⁻¹ * ‖x‖ ^ (m + k) :=
          mul_le_mul hinv hpow (norm_nonneg _) (by positivity)
      _ = ‖x‖ ^ k * ((m.factorial : ℝ)⁻¹ * ‖x‖ ^ m) := by rw [pow_add]; ring
  have hnorm_summable : Summable (fun m : ℕ ↦ ‖(((m + k).factorial : ℂ)⁻¹ • x ^ (m + k))‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hreal_sum.summable
  calc ‖NormedSpace.exp x - ∑ n ∈ Finset.range k, (n.factorial : ℂ)⁻¹ • x ^ n‖
      = ‖∑' m : ℕ, (((m + k).factorial : ℂ)⁻¹ • x ^ (m + k))‖ := by rw [htail.tsum_eq]
    _ ≤ ∑' m : ℕ, ‖(((m + k).factorial : ℂ)⁻¹ • x ^ (m + k))‖ :=
        norm_tsum_le_tsum_norm hnorm_summable
    _ ≤ ∑' m : ℕ, (‖x‖ ^ k * ((m.factorial : ℝ)⁻¹ * ‖x‖ ^ m)) :=
        Summable.tsum_le_tsum hterm hnorm_summable hreal_sum.summable
    _ = ‖x‖ ^ k * Real.exp ‖x‖ := hreal_sum.tsum_eq

/-- For a skew-Hermitian matrix `X` (`Xᴴ = -X`), `exp X` is unitary. -/
theorem exp_mem_unitaryGroup_of_conjTranspose_eq_neg {κ : Type*} [Fintype κ]
    [DecidableEq κ] {X : Matrix κ κ ℂ} (hX : Xᴴ = -X) :
    NormedSpace.exp X ∈ Matrix.unitaryGroup κ ℂ := by
  have hstar : (NormedSpace.exp X)ᴴ = NormedSpace.exp (-X) := by
    have hsum : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • X ^ n) (NormedSpace.exp X) :=
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) X
    have hsum_neg : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • (-X) ^ n) (NormedSpace.exp (-X)) :=
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (-X)
    have hmap := hsum.map (starAddEquiv (R := Matrix κ κ ℂ)).toAddMonoidHom continuous_star
    have hcongr : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • (-X) ^ n) (NormedSpace.exp X)ᴴ := by
      refine hmap.congr_fun fun n ↦ ?_
      change _ = ((n.factorial : ℂ)⁻¹ • X ^ n)ᴴ
      rw [conjTranspose_smul, conjTranspose_pow, hX]
      simp
    exact hcongr.unique hsum_neg
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hstar]
  exact Matrix.exp_neg_mul_exp X

end NormBounds

/-! ### Dilated Hamiltonian `H̃` and Stinespring channels (§2.2) -/

section DilatedHamiltonian

variable {ι : Type*}

/-- The Hermitian block off-diagonal dilated Hamiltonian `H̃ = [[0, K†], [K, 0]]` on `Fin 2 × ι`
(`main.tex:282–286`). -/
def dilatedHamiltonian (K : Matrix ι ι ℂ) : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ :=
  Matrix.of fun p q ↦
    if p.1 = 0 ∧ q.1 = 1 then Kᴴ p.2 q.2
    else if p.1 = 1 ∧ q.1 = 0 then K p.2 q.2
    else 0

/-- The dilated Hamiltonian `H̃` is Hermitian for every jump operator `K`. -/
theorem isHermitian_dilatedHamiltonian (K : Matrix ι ι ℂ) :
    (dilatedHamiltonian K).IsHermitian := by
  ext ⟨a, i⟩ ⟨b, j⟩
  fin_cases a <;> fin_cases b <;>
    simp [dilatedHamiltonian, conjTranspose_apply]

/-- `(0, 0)` block of `dilatedHamiltonian K`. -/
theorem dilatedHamiltonian_block00 (K : Matrix ι ι ℂ) (i j : ι) :
    dilatedHamiltonian K (0, i) (0, j) = 0 := by
  simp [dilatedHamiltonian]

/-- `(0, 1)` block of `dilatedHamiltonian K`. -/
theorem dilatedHamiltonian_block01 (K : Matrix ι ι ℂ) (i j : ι) :
    dilatedHamiltonian K (0, i) (1, j) = Kᴴ i j := by
  simp [dilatedHamiltonian]

/-- `(1, 0)` block of `dilatedHamiltonian K`. -/
theorem dilatedHamiltonian_block10 (K : Matrix ι ι ℂ) (i j : ι) :
    dilatedHamiltonian K (1, i) (0, j) = K i j := by
  simp [dilatedHamiltonian]

/-- `(1, 1)` block of `dilatedHamiltonian K`. -/
theorem dilatedHamiltonian_block11 (K : Matrix ι ι ℂ) (i j : ι) :
    dilatedHamiltonian K (1, i) (1, j) = 0 := by
  simp [dilatedHamiltonian]

end DilatedHamiltonian

section StinespringChannels

variable {ι : Type*} [Fintype ι]

/-- Square of the dilated Hamiltonian: `H̃² = diag(K† K, K K†)`. -/
theorem dilatedHamiltonian_sq_apply [DecidableEq ι] (K : Matrix ι ι ℂ) :
    (∀ i j : ι, (dilatedHamiltonian K ^ 2) (0, i) (0, j) = (Kᴴ * K) i j) ∧
    (∀ i j : ι, (dilatedHamiltonian K ^ 2) (1, i) (0, j) = 0) ∧
    (∀ i j : ι, (dilatedHamiltonian K ^ 2) (0, i) (1, j) = 0) ∧
    (∀ i j : ι, (dilatedHamiltonian K ^ 2) (1, i) (1, j) = (K * Kᴴ) i j) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
    simp [sq, Matrix.mul_apply, Fintype.sum_prod_type, dilatedHamiltonian]

/-- Cube of the dilated Hamiltonian: `(0, 0)` block vanishes and `(1, 0)` block is `K K† K`. -/
theorem dilatedHamiltonian_cube_block [DecidableEq ι] (K : Matrix ι ι ℂ) :
    (∀ i j : ι, (dilatedHamiltonian K ^ 3) (0, i) (0, j) = 0) ∧
    (∀ i j : ι, (dilatedHamiltonian K ^ 3) (1, i) (0, j) = (K * Kᴴ * K) i j) := by
  have hsq := dilatedHamiltonian_sq_apply K
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [pow_succ, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp_rw [hsq.1, hsq.2.2.1, dilatedHamiltonian_block00, dilatedHamiltonian_block10]
    simp
  · rw [pow_succ, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp_rw [hsq.2.1, hsq.2.2.2, dilatedHamiltonian_block00, dilatedHamiltonian_block10]
    simp [Matrix.mul_apply]

/-- The dilation unitary `U_D = e^{-i H̃ √Δt}` (`eqn:lindblad_hamsim_first`, `main.tex:289`). -/
def stinespringUnitary [DecidableEq ι] (K : Matrix ι ι ℂ) (dt : ℝ) :
    Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ :=
  NormedSpace.exp ((-Complex.I * (Real.sqrt dt : ℂ)) • dilatedHamiltonian K)

/-- `stinespringUnitary K dt` is unitary for every `K` and `dt : ℝ`. -/
theorem stinespringUnitary_mem_unitaryGroup [DecidableEq ι] (K : Matrix ι ι ℂ) (dt : ℝ) :
    stinespringUnitary K dt ∈ Matrix.unitaryGroup (Fin 2 × ι) ℂ := by
  apply exp_mem_unitaryGroup_of_conjTranspose_eq_neg
  rw [conjTranspose_smul, (isHermitian_dilatedHamiltonian K).eq, ← neg_smul]
  congr 1
  simp

/-- First-order Stinespring dilation channel `Φ(ρ) = Tr_a[U_D (|0⟩⟨0| ⊗ ρ) U_D†]`
(`eqn:lindblad_hamsim_first`, `main.tex:290`). -/
def stinespringChannel [DecidableEq ι] (K : Matrix ι ι ℂ) (dt : ℝ) (ρ : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  Cslib.Quantum.partialTraceLeft
    (stinespringUnitary K dt * (ancillaProj (0 : Fin 2) ⊗ₖ ρ) * (stinespringUnitary K dt)ᴴ)

/-- General multi-ancilla Stinespring dilation channel `Φ(ρ) = Tr_a[U_D (|a₀⟩⟨a₀| ⊗ ρ) U_D†]`
(`eqn:stinespring_highorder`, `main.tex:307`). -/
def generalStinespringChannel {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix (α × ι) (α × ι) ℂ) (a₀ : α) (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Cslib.Quantum.partialTraceLeft (U * (ancillaProj a₀ ⊗ₖ ρ) * Uᴴ)

/-- `generalStinespringChannel` in Kraus form: `∑_{a : α} A_a ρ A_a†`. -/
theorem generalStinespringChannel_eq_kraus {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix (α × ι) (α × ι) ℂ) (a₀ : α) (ρ : Matrix ι ι ℂ) :
    generalStinespringChannel U a₀ ρ =
      ∑ a : α, U.submatrix (fun i ↦ (a, i)) (fun j ↦ (a₀, j)) * ρ *
        (U.submatrix (fun i ↦ (a, i)) (fun j ↦ (a₀, j)))ᴴ := by
  ext i j
  rw [generalStinespringChannel, Cslib.Quantum.partialTraceLeft_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, ancillaProj_apply,
    Matrix.submatrix_apply, conjTranspose_apply]
  have hinner : ∀ x : α, ∀ y : ι,
      (∑ x_1 : α, ∑ x_2 : ι, U (a, i) (x_1, x_2) *
        ((if x_1 = a₀ ∧ x = a₀ then (1 : ℂ) else 0) * ρ x_2 y)) =
      if x = a₀ then ∑ x_2 : ι, U (a, i) (a₀, x_2) * ρ x_2 y else 0 := by
    intro x y
    by_cases hx : x = a₀
    · subst hx
      simp [ite_mul, one_mul, zero_mul]
    · simp [hx]
  simp_rw [hinner]
  simp [ite_mul]

/-- Completeness of the Kraus blocks of any unitary `U`: `∑_a A_a† A_a = 1`. -/
theorem kraus_blocks_complete [DecidableEq ι] {α : Type*} [Fintype α] [DecidableEq α]
    {U : Matrix (α × ι) (α × ι) ℂ} (hU : U ∈ Matrix.unitaryGroup (α × ι) ℂ) (a₀ : α) :
    ∑ a : α, (U.submatrix (fun i ↦ (a, i)) (fun j ↦ (a₀, j)))ᴴ *
      U.submatrix (fun i ↦ (a, i)) (fun j ↦ (a₀, j)) = 1 := by
  have hU' : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  ext i j
  have hij := congr_fun (congr_fun hU' (a₀, i)) (a₀, j)
  simpa [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply,
    conjTranspose_apply, Matrix.one_apply] using hij

/-- `generalStinespringChannel` preserves `PosSemidef`. -/
theorem posSemidef_generalStinespringChannel {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix (α × ι) (α × ι) ℂ) (a₀ : α) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    (generalStinespringChannel U a₀ ρ).PosSemidef := by
  unfold generalStinespringChannel
  exact Cslib.Quantum.posSemidef_partialTraceLeft
    (((isDensityMatrix_ancillaProj a₀).posSemidef.kronecker hρ).mul_mul_conjTranspose_same U)

/-- `generalStinespringChannel` preserves the trace for any unitary `U`. -/
theorem trace_generalStinespringChannel [DecidableEq ι] {α : Type*} [Fintype α] [DecidableEq α]
    {U : Matrix (α × ι) (α × ι) ℂ} (hU : U ∈ Matrix.unitaryGroup (α × ι) ℂ) (a₀ : α)
    (ρ : Matrix ι ι ℂ) :
    (generalStinespringChannel U a₀ ρ).trace = ρ.trace := by
  unfold generalStinespringChannel
  have hU' : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  rw [Cslib.Quantum.trace_partialTraceLeft, trace_mul_comm (U * (ancillaProj a₀ ⊗ₖ ρ)) Uᴴ,
    ← Matrix.mul_assoc, hU', Matrix.one_mul, trace_kronecker,
    (isDensityMatrix_ancillaProj a₀).trace_eq_one, one_mul]

/-- `generalStinespringChannel` maps density matrices to density matrices. -/
theorem isDensityMatrix_generalStinespringChannel [DecidableEq ι] {α : Type*} [Fintype α]
    [DecidableEq α] {U : Matrix (α × ι) (α × ι) ℂ} (hU : U ∈ Matrix.unitaryGroup (α × ι) ℂ)
    (a₀ : α) {ρ : Matrix ι ι ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    Cslib.Quantum.IsDensityMatrix (generalStinespringChannel U a₀ ρ) where
  posSemidef := posSemidef_generalStinespringChannel U a₀ hρ.posSemidef
  trace_eq_one := by rw [trace_generalStinespringChannel hU a₀ ρ, hρ.trace_eq_one]

/-- `generalStinespringChannel` is contractive in trace norm for any unitary `U`. -/
theorem traceNorm_generalStinespringChannel_le [DecidableEq ι] {α : Type*} [Fintype α]
    [DecidableEq α] {U : Matrix (α × ι) (α × ι) ℂ} (hU : U ∈ Matrix.unitaryGroup (α × ι) ℂ)
    (a₀ : α) (Δ : Matrix ι ι ℂ) :
    (generalStinespringChannel U a₀ Δ).traceNorm ≤ Δ.traceNorm := by
  rw [generalStinespringChannel_eq_kraus]
  exact Cslib.Quantum.traceNorm_kraus_le Finset.univ
    (fun a : α ↦ U.submatrix (fun i ↦ (a, i)) (fun j ↦ (a₀, j)))
    (kraus_blocks_complete hU a₀) Δ

/-- `generalStinespringChannel` is additive/subtractive in `ρ`. -/
theorem generalStinespringChannel_sub {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix (α × ι) (α × ι) ℂ) (a₀ : α) (ρ σ : Matrix ι ι ℂ) :
    generalStinespringChannel U a₀ (ρ - σ) =
      generalStinespringChannel U a₀ ρ - generalStinespringChannel U a₀ σ := by
  simp only [generalStinespringChannel_eq_kraus, Matrix.mul_sub, Matrix.sub_mul,
    Finset.sum_sub_distrib]

/-- `stinespringChannel K dt` is a special case of `generalStinespringChannel`. -/
theorem stinespringChannel_eq_general [DecidableEq ι] (K : Matrix ι ι ℂ) (dt : ℝ)
    (ρ : Matrix ι ι ℂ) :
    stinespringChannel K dt ρ = generalStinespringChannel (stinespringUnitary K dt) 0 ρ := by
  rfl

/-- `stinespringChannel` maps density matrices to density matrices. -/
theorem isDensityMatrix_stinespringChannel [DecidableEq ι] (K : Matrix ι ι ℂ) (dt : ℝ)
    {ρ : Matrix ι ι ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    Cslib.Quantum.IsDensityMatrix (stinespringChannel K dt ρ) :=
  isDensityMatrix_generalStinespringChannel (stinespringUnitary_mem_unitaryGroup K dt) 0 hρ

/-- `stinespringChannel` is contractive in trace norm. -/
theorem traceNorm_stinespringChannel_le [DecidableEq ι] (K : Matrix ι ι ℂ) (dt : ℝ)
    (Δ : Matrix ι ι ℂ) :
    (stinespringChannel K dt Δ).traceNorm ≤ Δ.traceNorm :=
  traceNorm_generalStinespringChannel_le (stinespringUnitary_mem_unitaryGroup K dt) 0 Δ

/-- `stinespringChannel K dt` as a continuous linear map on `Matrix ι ι ℂ`. -/
def stinespringChannelCLM [DecidableEq ι] (K : Matrix ι ι ℂ) (dt : ℝ) :
    Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ :=
  (LinearMap.mk
    (AddHom.mk (stinespringChannel K dt) fun ρ σ ↦ by
      simp only [stinespringChannel_eq_general, generalStinespringChannel_eq_kraus, Matrix.mul_add,
        Matrix.add_mul, Finset.sum_add_distrib])
    fun c ρ ↦ by
      simp only [stinespringChannel_eq_general, generalStinespringChannel_eq_kraus, Matrix.mul_smul,
        Matrix.smul_mul, RingHom.id_apply, Finset.smul_sum]).toContinuousLinearMap

/-- Evaluation of `stinespringChannelCLM`. -/
theorem stinespringChannelCLM_apply [DecidableEq ι] (K : Matrix ι ι ℂ) (dt : ℝ)
    (ρ : Matrix ι ι ℂ) :
    stinespringChannelCLM K dt ρ = stinespringChannel K dt ρ := by
  rfl

/-- Extracting a `Fin 2`-indexed block does not increase the `ℓ²` operator norm. -/
theorem l2OpNorm_submatrix_block_le [DecidableEq ι] (M : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ)
    (a b : Fin 2) :
    ‖M.submatrix (fun i ↦ (a, i)) (fun j ↦ (b, j))‖ ≤ ‖M‖ := by
  let B := M.submatrix (fun i ↦ (a, i)) (fun j ↦ (b, j))
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M)
  intro x
  let x' : EuclideanSpace ℂ (Fin 2 × ι) :=
    WithLp.toLp 2 fun p : Fin 2 × ι ↦ if p.1 = b then x.ofLp p.2 else 0
  have hx' : ‖x'‖ = ‖x‖ := by
    have hsq : ‖x'‖ ^ 2 = ‖x‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, x']
      fin_cases b <;> simp [Fin.sum_univ_two]
    nlinarith [norm_nonneg x', norm_nonneg x]
  have hcomp : ‖Matrix.toEuclideanLin B x‖ ^ 2 ≤ ‖Matrix.toEuclideanLin M x'‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hmatch : ∀ i : ι, (Matrix.toEuclideanLin M x').ofLp (a, i) =
        (Matrix.toEuclideanLin B x).ofLp i := by
      intro i
      change (M *ᵥ x'.ofLp) (a, i) = (B *ᵥ x.ofLp) i
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, B, Matrix.submatrix_apply, x']
      fin_cases b <;> simp
    have hsum_eq : ∑ i : ι, ‖(Matrix.toEuclideanLin B x).ofLp i‖ ^ 2 =
        ∑ i : ι, ‖(Matrix.toEuclideanLin M x').ofLp (a, i)‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hmatch i]
    rw [hsum_eq]
    exact Finset.single_le_sum
      (f := fun c : Fin 2 ↦ ∑ i : ι, ‖(Matrix.toEuclideanLin M x').ofLp (c, i)‖ ^ 2)
      (fun c _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (Finset.mem_univ a)
  have hle : ‖Matrix.toEuclideanLin B x‖ ≤ ‖Matrix.toEuclideanLin M x'‖ := by
    nlinarith [norm_nonneg (Matrix.toEuclideanLin B x), norm_nonneg (Matrix.toEuclideanLin M x')]
  have hM : ‖Matrix.toEuclideanLin M x'‖ ≤ ‖M‖ * ‖x'‖ := Matrix.l2_opNorm_mulVec M x'
  rw [hx'] at hM
  simpa [Matrix.toEuclideanCLM] using hle.trans hM

/-- **Single-step Taylor approximation bound for `stinespringChannel`** (for `0 ≤ dt ≤ 1`):
`‖Φ(ρ) - (ρ + dt · ℒ_K(ρ))‖ ≤ C * dt² * ‖ρ‖` with an explicit constant depending only on `K`. -/
theorem exists_stinespringChannel_taylor_bound [DecidableEq ι] (K : Matrix ι ι ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ dt : ℝ, 0 ≤ dt → dt ≤ 1 → ∀ ρ : Matrix ι ι ℂ,
      ‖stinespringChannel K dt ρ - (ρ + (dt : ℂ) • dissipator K ρ)‖ ≤ C * dt ^ 2 * ‖ρ‖ := by
  let H : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ := dilatedHamiltonian K
  let h0 : ℝ := ‖H‖
  let Rbound : ℝ := h0 ^ 4 * Real.exp h0
  let C0 : ℝ := ‖K‖ ^ 2 / 2
  let C1 : ℝ := ‖K‖ ^ 3 / 6 + Rbound
  let C : ℝ := 2 * Rbound + (C0 + Rbound) ^ 2 + 2 * ‖K‖ * C1 + C1 ^ 2
  refine ⟨C, by positivity, fun dt hdt0 hdt1 ρ ↦ ?_⟩
  let s : ℝ := Real.sqrt dt
  have hs0 : 0 ≤ s := Real.sqrt_nonneg dt
  have hs1 : s ≤ 1 := Real.sqrt_le_one.mpr hdt1
  have hsq : s ^ 2 = dt := Real.sq_sqrt hdt0
  let X : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ := (-Complex.I * (s : ℂ)) • H
  have hXnorm : ‖X‖ = s * h0 := by
    rw [norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hs0]
  have hXle : ‖X‖ ≤ h0 := by
    rw [hXnorm]
    exact mul_le_of_le_one_left (norm_nonneg H) hs1
  let U := stinespringUnitary K dt
  let P3 : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ :=
    ∑ n ∈ Finset.range 4, (n.factorial : ℂ)⁻¹ • X ^ n
  let R : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ := U - P3
  have hR : ‖R‖ ≤ Rbound * dt ^ 2 := by
    have hrem := norm_exp_sub_sum_range_le X (k := 4) (by decide)
    have hX4 : ‖X‖ ^ 4 = dt ^ 2 * h0 ^ 4 := by
      rw [hXnorm, mul_pow]
      have hs4 : s ^ 4 = dt ^ 2 := by
        calc s ^ 4 = (s ^ 2) ^ 2 := by ring
          _ = dt ^ 2 := by rw [hsq]
      rw [hs4]
    calc ‖R‖ ≤ ‖X‖ ^ 4 * Real.exp ‖X‖ := hrem
      _ ≤ (dt ^ 2 * h0 ^ 4) * Real.exp h0 := by
          rw [hX4]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hXle) (by positivity)
      _ = Rbound * dt ^ 2 := by simp [Rbound]; ring
  let A0 : Matrix ι ι ℂ := U.submatrix (fun i ↦ (0, i)) (fun j ↦ (0, j))
  let A1 : Matrix ι ι ℂ := U.submatrix (fun i ↦ (1, i)) (fun j ↦ (0, j))
  let E0 : Matrix ι ι ℂ := R.submatrix (fun i ↦ (0, i)) (fun j ↦ (0, j))
  let E1 : Matrix ι ι ℂ := A1 - (-Complex.I * (s : ℂ)) • K
  have hP3_exp : P3 = 1 + X + (2⁻¹ : ℂ) • X ^ 2 + (6⁻¹ : ℂ) • X ^ 3 := by
    simp only [P3, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, pow_zero, pow_one, Nat.cast_one, inv_one, one_smul]
    norm_num
  have hsqH := dilatedHamiltonian_sq_apply K
  have hcubeH := dilatedHamiltonian_cube_block K
  have hA0_eq : A0 = 1 - ((dt / 2 : ℝ) : ℂ) • (Kᴴ * K) + E0 := by
    have hUP : U = P3 + R := (add_sub_cancel _ _).symm
    ext i j
    simp only [A0, E0, Matrix.submatrix_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [hUP, Matrix.add_apply, hP3_exp]
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, X, H, smul_pow,
      dilatedHamiltonian_block00, hsqH.1, hcubeH.1, Prod.mk.injEq, true_and]
    have hI2 : (-Complex.I * (s : ℂ)) ^ 2 = -(dt : ℂ) := by
      have : (s : ℂ) ^ 2 = (dt : ℂ) := by exact_mod_cast hsq
      calc (-Complex.I * (s : ℂ)) ^ 2 = Complex.I ^ 2 * (s : ℂ) ^ 2 := by ring
        _ = -(dt : ℂ) := by rw [Complex.I_sq, this]; ring
    rw [hI2]
    push_cast
    ring
  have hE0_norm : ‖E0‖ ≤ Rbound * dt ^ 2 := (l2OpNorm_submatrix_block_le R 0 0).trans hR
  have hE1_eq : E1 = (6⁻¹ : ℂ) • ((-Complex.I * (s : ℂ)) ^ 3 • (K * Kᴴ * K)) +
      R.submatrix (fun i ↦ (1, i)) (fun j ↦ (0, j)) := by
    have hUP : U = P3 + R := (add_sub_cancel _ _).symm
    ext i j
    simp only [E1, A1, Matrix.sub_apply, Matrix.add_apply, Matrix.submatrix_apply,
      Matrix.smul_apply, smul_eq_mul]
    rw [hUP, Matrix.add_apply, hP3_exp]
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, X, H, smul_pow,
      dilatedHamiltonian_block10, hsqH.2.1, hcubeH.2, Prod.mk.injEq]
    have h10 : ¬((1 : Fin 2) = 0 ∧ i = j) := fun h ↦ by cases h.1
    simp only [h10, ↓reduceIte]
    ring
  have hE1_norm : ‖E1‖ ≤ C1 * (dt * s) := by
    rw [hE1_eq]
    have hterm1 : ‖(6⁻¹ : ℂ) • ((-Complex.I * (s : ℂ)) ^ 3 • (K * Kᴴ * K))‖ ≤
        (‖K‖ ^ 3 / 6) * (dt * s) := by
      rw [norm_smul, norm_smul, norm_inv, Complex.norm_ofNat, norm_pow, norm_mul, norm_neg,
        Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hs0]
      have hs3 : s ^ 3 = dt * s := by rw [pow_succ, hsq]
      have hK3 : ‖K * Kᴴ * K‖ ≤ ‖K‖ ^ 3 := by
        calc ‖K * Kᴴ * K‖ ≤ ‖K * Kᴴ‖ * ‖K‖ := norm_mul_le _ _
          _ ≤ (‖K‖ * ‖Kᴴ‖) * ‖K‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg K)
          _ = ‖K‖ ^ 3 := by rw [Matrix.l2_opNorm_conjTranspose]; ring
      rw [hs3]
      calc (6 : ℝ)⁻¹ * (dt * s * ‖K * Kᴴ * K‖)
          ≤ (6 : ℝ)⁻¹ * (dt * s * ‖K‖ ^ 3) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hK3 (mul_nonneg hdt0 hs0)) (by positivity)
        _ = ‖K‖ ^ 3 / 6 * (dt * s) := by ring
    have hterm2 : ‖R.submatrix (fun i ↦ (1, i)) (fun j ↦ (0, j))‖ ≤ Rbound * (dt * s) := by
      have hdt_s : dt ^ 2 ≤ dt * s := by
        have h1 : dt ≤ s := by
          calc dt = s ^ 2 := hsq.symm
            _ = s * s := sq s
            _ ≤ 1 * s := mul_le_mul_of_nonneg_right hs1 hs0
            _ = s := one_mul s
        calc dt ^ 2 = dt * dt := sq dt
          _ ≤ dt * s := mul_le_mul_of_nonneg_left h1 hdt0
      calc ‖R.submatrix (fun i ↦ (1, i)) (fun j ↦ (0, j))‖
          ≤ ‖R‖ := l2OpNorm_submatrix_block_le R 1 0
        _ ≤ Rbound * dt ^ 2 := hR
        _ ≤ Rbound * (dt * s) := mul_le_mul_of_nonneg_left hdt_s (by positivity)
    calc ‖(6⁻¹ : ℂ) • ((-Complex.I * (s : ℂ)) ^ 3 • (K * Kᴴ * K)) +
            R.submatrix (fun i ↦ (1, i)) (fun j ↦ (0, j))‖
        ≤ ‖(6⁻¹ : ℂ) • ((-Complex.I * (s : ℂ)) ^ 3 • (K * Kᴴ * K))‖ +
            ‖R.submatrix (fun i ↦ (1, i)) (fun j ↦ (0, j))‖ := norm_add_le _ _
      _ ≤ (‖K‖ ^ 3 / 6) * (dt * s) + Rbound * (dt * s) := add_le_add hterm1 hterm2
      _ = C1 * (dt * s) := by simp [C1]; ring
  have hchan : stinespringChannel K dt ρ = A0 * ρ * A0ᴴ + A1 * ρ * A1ᴴ := by
    rw [stinespringChannel_eq_general, generalStinespringChannel_eq_kraus, Fin.sum_univ_two]
  let B0 : Matrix ι ι ℂ := -((dt / 2 : ℝ) : ℂ) • (Kᴴ * K) + E0
  have hA0_B0 : A0 = 1 + B0 := by rw [hA0_eq]; simp [B0, sub_eq_add_neg, add_assoc]
  have hB0_norm : ‖B0‖ ≤ (C0 + Rbound) * dt := by
    have hKK : ‖Kᴴ * K‖ ≤ ‖K‖ ^ 2 := by
      calc ‖Kᴴ * K‖ ≤ ‖Kᴴ‖ * ‖K‖ := norm_mul_le _ _
        _ = ‖K‖ ^ 2 := by rw [Matrix.l2_opNorm_conjTranspose, sq]
    have hdt2 : dt ^ 2 ≤ dt := by nlinarith
    calc ‖B0‖ = ‖-((dt / 2 : ℝ) : ℂ) • (Kᴴ * K) + E0‖ := rfl
      _ ≤ ‖-((dt / 2 : ℝ) : ℂ) • (Kᴴ * K)‖ + ‖E0‖ := norm_add_le _ _
      _ ≤ (dt / 2) * ‖K‖ ^ 2 + Rbound * dt ^ 2 := by
          refine add_le_add ?_ hE0_norm
          rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left hKK (by positivity)
      _ ≤ C0 * dt + Rbound * dt := by
          refine add_le_add (by simp [C0]; ring_nf; exact le_rfl)
            (mul_le_mul_of_nonneg_left hdt2 (by positivity))
      _ = (C0 + Rbound) * dt := by ring
  have hA1_eq : A1 = (-Complex.I * (s : ℂ)) • K + E1 := (add_sub_cancel _ _).symm
  have hKK_herm : (Kᴴ * K)ᴴ = Kᴴ * K := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have hdiff : stinespringChannel K dt ρ - (ρ + (dt : ℂ) • dissipator K ρ) =
      E0 * ρ + ρ * E0ᴴ + B0 * ρ * B0ᴴ +
        ((-Complex.I * (s : ℂ)) • K) * ρ * E1ᴴ +
        E1 * ρ * ((-Complex.I * (s : ℂ)) • K)ᴴ + E1 * ρ * E1ᴴ := by
    rw [hchan, hA0_B0, hA1_eq, dissipator_apply]
    have hB0_h : B0ᴴ = -((dt / 2 : ℝ) : ℂ) • (Kᴴ * K) + E0ᴴ := by
      simp [B0, conjTranspose_add, conjTranspose_neg, conjTranspose_smul, hKK_herm]
    have hK_prod : ((-Complex.I * (s : ℂ)) • K) * ρ * ((-Complex.I * (s : ℂ)) • K)ᴴ =
        (dt : ℂ) • (K * ρ * Kᴴ) := by
      rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      have hss : star (-Complex.I * (s : ℂ)) * (-Complex.I * (s : ℂ)) = (dt : ℂ) := by
        have hs2 : (s : ℂ) * (s : ℂ) = (dt : ℂ) := by
          rw [← sq]; exact_mod_cast hsq
        simp only [star_mul', star_neg, Complex.star_def, Complex.conj_I, Complex.conj_ofReal,
          neg_neg]
        calc Complex.I * (s : ℂ) * (-Complex.I * (s : ℂ))
            = -(Complex.I * Complex.I) * ((s : ℂ) * (s : ℂ)) := by ring
          _ = (dt : ℂ) := by rw [Complex.I_mul_I, hs2]; ring
      rw [hss]
    have hA0_exp : (1 + B0) * ρ * (1 + B0)ᴴ =
        ρ + B0 * ρ + ρ * B0ᴴ + B0 * ρ * B0ᴴ := by
      rw [conjTranspose_add, conjTranspose_one]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
      abel
    have hA1_exp : ((-Complex.I * (s : ℂ)) • K + E1) * ρ * ((-Complex.I * (s : ℂ)) • K + E1)ᴴ =
        (dt : ℂ) • (K * ρ * Kᴴ) + ((-Complex.I * (s : ℂ)) • K) * ρ * E1ᴴ +
          E1 * ρ * ((-Complex.I * (s : ℂ)) • K)ᴴ + E1 * ρ * E1ᴴ := by
      rw [conjTranspose_add]
      simp only [Matrix.add_mul, Matrix.mul_add, hK_prod]
      abel
    rw [hA0_exp, hA1_exp]
    have hhalf : ((dt / 2 : ℝ) : ℂ) = (dt : ℂ) * (2⁻¹ : ℂ) := by push_cast; ring
    have hlin : B0 * ρ + ρ * B0ᴴ =
        -((dt : ℂ) • ((2⁻¹ : ℂ) • (Kᴴ * K * ρ + ρ * (Kᴴ * K)))) + (E0 * ρ + ρ * E0ᴴ) := by
      rw [hB0_h]
      simp only [B0, Matrix.add_mul, Matrix.mul_add, neg_smul, Matrix.neg_mul, Matrix.mul_neg,
        Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, hhalf]
      abel
    rw [smul_sub]
    calc (ρ + B0 * ρ + ρ * B0ᴴ + B0 * ρ * B0ᴴ) +
          ((dt : ℂ) • (K * ρ * Kᴴ) + ((-Complex.I * (s : ℂ)) • K) * ρ * E1ᴴ +
            E1 * ρ * ((-Complex.I * (s : ℂ)) • K)ᴴ + E1 * ρ * E1ᴴ) -
          (ρ + ((dt : ℂ) • (K * ρ * Kᴴ) -
            (dt : ℂ) • ((2⁻¹ : ℂ) • (Kᴴ * K * ρ + ρ * (Kᴴ * K)))))
        = (B0 * ρ + ρ * B0ᴴ) + (dt : ℂ) • ((2⁻¹ : ℂ) • (Kᴴ * K * ρ + ρ * (Kᴴ * K))) +
            B0 * ρ * B0ᴴ + ((-Complex.I * (s : ℂ)) • K) * ρ * E1ᴴ +
            E1 * ρ * ((-Complex.I * (s : ℂ)) • K)ᴴ + E1 * ρ * E1ᴴ := by abel
      _ = E0 * ρ + ρ * E0ᴴ + B0 * ρ * B0ᴴ + ((-Complex.I * (s : ℂ)) • K) * ρ * E1ᴴ +
            E1 * ρ * ((-Complex.I * (s : ℂ)) • K)ᴴ + E1 * ρ * E1ᴴ := by rw [hlin]; abel
  rw [hdiff]
  have hn1 : ‖E0 * ρ‖ ≤ Rbound * dt ^ 2 * ‖ρ‖ :=
    (norm_mul_le E0 ρ).trans (mul_le_mul_of_nonneg_right hE0_norm (norm_nonneg ρ))
  have hn2 : ‖ρ * E0ᴴ‖ ≤ Rbound * dt ^ 2 * ‖ρ‖ := by
    calc ‖ρ * E0ᴴ‖ ≤ ‖ρ‖ * ‖E0ᴴ‖ := norm_mul_le _ _
      _ = ‖E0‖ * ‖ρ‖ := by rw [Matrix.l2_opNorm_conjTranspose, mul_comm]
      _ ≤ Rbound * dt ^ 2 * ‖ρ‖ := mul_le_mul_of_nonneg_right hE0_norm (norm_nonneg ρ)
  have hn3 : ‖B0 * ρ * B0ᴴ‖ ≤ (C0 + Rbound) ^ 2 * dt ^ 2 * ‖ρ‖ := by
    calc ‖B0 * ρ * B0ᴴ‖ ≤ ‖B0 * ρ‖ * ‖B0ᴴ‖ := norm_mul_le _ _
      _ ≤ (‖B0‖ * ‖ρ‖) * ‖B0‖ := by
          rw [Matrix.l2_opNorm_conjTranspose]
          exact mul_le_mul_of_nonneg_right (norm_mul_le B0 ρ) (norm_nonneg B0)
      _ = ‖B0‖ ^ 2 * ‖ρ‖ := by ring
      _ ≤ ((C0 + Rbound) * dt) ^ 2 * ‖ρ‖ :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg B0) hB0_norm 2) (norm_nonneg ρ)
      _ = (C0 + Rbound) ^ 2 * dt ^ 2 * ‖ρ‖ := by ring
  have hsK : ‖(-Complex.I * (s : ℂ)) • K‖ = s * ‖K‖ := by
    rw [norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hs0]
  have hs_dts : s * (dt * s) = dt ^ 2 := by
    calc s * (dt * s) = dt * s ^ 2 := by ring
      _ = dt ^ 2 := by rw [hsq, sq]
  have hn4 : ‖((-Complex.I * (s : ℂ)) • K) * ρ * E1ᴴ‖ ≤ ‖K‖ * C1 * dt ^ 2 * ‖ρ‖ := by
    calc ‖((-Complex.I * (s : ℂ)) • K) * ρ * E1ᴴ‖
        ≤ ‖((-Complex.I * (s : ℂ)) • K) * ρ‖ * ‖E1ᴴ‖ := norm_mul_le _ _
      _ ≤ (‖(-Complex.I * (s : ℂ)) • K‖ * ‖ρ‖) * ‖E1‖ := by
          rw [Matrix.l2_opNorm_conjTranspose]
          exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg E1)
      _ = s * ‖K‖ * ‖E1‖ * ‖ρ‖ := by rw [hsK]; ring
      _ ≤ s * ‖K‖ * (C1 * (dt * s)) * ‖ρ‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hE1_norm (mul_nonneg hs0 (norm_nonneg K))) (norm_nonneg ρ)
      _ = ‖K‖ * C1 * (s * (dt * s)) * ‖ρ‖ := by ring
      _ = ‖K‖ * C1 * dt ^ 2 * ‖ρ‖ := by rw [hs_dts]
  have hn5 : ‖E1 * ρ * ((-Complex.I * (s : ℂ)) • K)ᴴ‖ ≤ ‖K‖ * C1 * dt ^ 2 * ‖ρ‖ := by
    calc ‖E1 * ρ * ((-Complex.I * (s : ℂ)) • K)ᴴ‖
        ≤ ‖E1 * ρ‖ * ‖((-Complex.I * (s : ℂ)) • K)ᴴ‖ := norm_mul_le _ _
      _ ≤ (‖E1‖ * ‖ρ‖) * ‖(-Complex.I * (s : ℂ)) • K‖ := by
          rw [Matrix.l2_opNorm_conjTranspose]
          exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ = s * ‖K‖ * ‖E1‖ * ‖ρ‖ := by rw [hsK]; ring
      _ ≤ s * ‖K‖ * (C1 * (dt * s)) * ‖ρ‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hE1_norm (mul_nonneg hs0 (norm_nonneg K))) (norm_nonneg ρ)
      _ = ‖K‖ * C1 * (s * (dt * s)) * ‖ρ‖ := by ring
      _ = ‖K‖ * C1 * dt ^ 2 * ‖ρ‖ := by rw [hs_dts]
  have hn6 : ‖E1 * ρ * E1ᴴ‖ ≤ C1 ^ 2 * dt ^ 2 * ‖ρ‖ := by
    have hdt3 : (dt * s) ^ 2 ≤ dt ^ 2 := by
      have : (dt * s) ^ 2 = dt ^ 2 * dt := by rw [mul_pow, hsq]
      rw [this]
      exact mul_le_of_le_one_right (sq_nonneg dt) hdt1
    calc ‖E1 * ρ * E1ᴴ‖ ≤ ‖E1 * ρ‖ * ‖E1ᴴ‖ := norm_mul_le _ _
      _ ≤ (‖E1‖ * ‖ρ‖) * ‖E1‖ := by
          rw [Matrix.l2_opNorm_conjTranspose]
          exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg E1)
      _ = ‖E1‖ ^ 2 * ‖ρ‖ := by ring
      _ ≤ (C1 * (dt * s)) ^ 2 * ‖ρ‖ :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg E1) hE1_norm 2) (norm_nonneg ρ)
      _ = C1 ^ 2 * (dt * s) ^ 2 * ‖ρ‖ := by ring
      _ ≤ C1 ^ 2 * dt ^ 2 * ‖ρ‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdt3 (sq_nonneg C1)) (norm_nonneg ρ)
  have htri := norm_add_le (E0 * ρ + ρ * E0ᴴ + B0 * ρ * B0ᴴ +
      ((-Complex.I * (s : ℂ)) • K) * ρ * E1ᴴ + E1 * ρ * ((-Complex.I * (s : ℂ)) • K)ᴴ)
      (E1 * ρ * E1ᴴ)
  have htri2 := norm_add_le (E0 * ρ + ρ * E0ᴴ + B0 * ρ * B0ᴴ +
      ((-Complex.I * (s : ℂ)) • K) * ρ * E1ᴴ) (E1 * ρ * ((-Complex.I * (s : ℂ)) • K)ᴴ)
  have htri3 := norm_add_le (E0 * ρ + ρ * E0ᴴ + B0 * ρ * B0ᴴ)
      (((-Complex.I * (s : ℂ)) • K) * ρ * E1ᴴ)
  have htri4 := norm_add_le (E0 * ρ + ρ * E0ᴴ) (B0 * ρ * B0ᴴ)
  have htri5 := norm_add_le (E0 * ρ) (ρ * E0ᴴ)
  calc ‖E0 * ρ + ρ * E0ᴴ + B0 * ρ * B0ᴴ + ((-Complex.I * (s : ℂ)) • K) * ρ * E1ᴴ +
          E1 * ρ * ((-Complex.I * (s : ℂ)) • K)ᴴ + E1 * ρ * E1ᴴ‖
      ≤ Rbound * dt ^ 2 * ‖ρ‖ + Rbound * dt ^ 2 * ‖ρ‖ + (C0 + Rbound) ^ 2 * dt ^ 2 * ‖ρ‖ +
          ‖K‖ * C1 * dt ^ 2 * ‖ρ‖ + ‖K‖ * C1 * dt ^ 2 * ‖ρ‖ + C1 ^ 2 * dt ^ 2 * ‖ρ‖ := by
        linarith
    _ = C * dt ^ 2 * ‖ρ‖ := by simp [C]; ring

end StinespringChannels

end Papers.arxiv_2505_21308
