module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Santamaria, Jesus Gutierrez,
   Mohammad Soleymani, Eduard Jorswieck, "Rate Analysis and Optimization of LoS Beyond Diagonal
   RIS-assisted MIMO Systems", arXiv:2504.07647 (v1), https://arxiv.org/abs/2504.07647v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2504_07647.RateOptimization
public import Papers.arxiv_2504_07647.Waterfilling

import Mathlib.Analysis.Matrix.Order

/-!
# RIS Architectures, Algorithm 1 Instantiation, and Source Discrepancy Witnesses

Completes Section 3 of Santamaria, Gutierrez, Soleymani, and Jorswieck (`arXiv:2504.07647v1`)
under standard Lean axioms:
1. **Diagonal RIS & ULA Equivalence (Remark 1, `Main.tex` L275–278)**:
   `diagRisFeasibleSet`, `hadamardL1Norm`, `optDiagRisBase`, `optDiagRisMatrix`,
   `remark1_optimal_diagRis_rate`, `remark1_ula_diagRis_eq_bdRis`,
   `exists_bdRis_strictly_beats_diagRis`.
2. **Group-Connected BD-RIS (Remark 2, Eq. (13), `Main.tex` L279–284)**:
   `groupBdRisFeasibleSet`, `groupSlice`, `mimoEquivalentChannel_groupBdRis`, `groupGainBound`,
   `groupGainBound_le_bdRisGain`, `remark2_optimal_groupBdRis_rate`,
   `remark2_optimal_groupBdRis_svd`.
3. **Algorithm 1 SVD Instantiation (`\label{alg:BDRIS}`, `Main.tex` L255–273)**:
   `alg1_svd_bdris_converges`.
4. **Source Discrepancy Counterexamples**: `errata_collinear_ula_rank_one_svd_fails` (collinear
   broadside ULA has `rank(T) = 1` and non-symmetric literal SVD formula) and
   `errata_prop2_zero_vector_Z_eq_zero` (rank-deficient nonzero PSD `Rxx` gives `Z = 0`).

## Source correspondence

- `Main.tex`, Section 3:
  - Algorithm 1: `alg1_svd_bdris_converges`.
  - Remark 1 (Diagonal RIS): `diagRisFeasibleSet`, `hadamardL1Norm`, `optDiagRisBase`,
    `optDiagRisMatrix`, `remark1_optimal_diagRis_rate`, `remark1_ula_diagRis_eq_bdRis`,
    `exists_bdRis_strictly_beats_diagRis`.
  - Remark 2 (Group-connected BD-RIS, Eq. (13)): `groupBdRisFeasibleSet`, `groupSlice`,
    `mimoEquivalentChannel_groupBdRis`, `groupGainBound`, `groupGainBound_le_bdRisGain`,
    `remark2_optimal_groupBdRis_rate`, `remark2_optimal_groupBdRis_svd`.

## Formalization Notes

See `README.md#formalization-notes` (`errata_collinear_ula_rank_one_svd_fails` and
`errata_prop2_zero_vector_Z_eq_zero`).
-/

@[expose] public section
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder Topology
namespace Papers.arxiv_2504_07647

section PolarGainHelper
private lemma exp_neg_arg_mul_self (z : ℂ) :
    Complex.exp (Complex.I * ((-Complex.arg z : ℝ) : ℂ)) * z = (‖z‖ : ℂ) := by
  have hz : z = (‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I z).symm
  conv_lhs => rhs; rw [hz]
  rw [Complex.ofReal_neg, mul_neg, mul_left_comm, ← Complex.exp_add,
    mul_comm (Complex.arg z : ℂ) Complex.I, neg_add_cancel, Complex.exp_zero, mul_one]

private lemma mimoAchievableRate_pureLoS_le_of_norm_le {nR nT M : Type*}
    [Fintype nR] [Fintype nT] [Fintype M] [DecidableEq nR] [DecidableEq nT]
    {σ : ℝ} (hσ : 0 < σ) (Hd : Matrix nR nT ℂ) (fa : nR → ℂ) (fd ga : M → ℂ) (gd : nT → ℂ)
    {Rxx : Matrix nT nT ℂ} (hRxx : Rxx.PosSemidef) {B : ℝ} {Θ : Matrix M M ℂ}
    (hnorm : ‖star fd ⬝ᵥ (Θ *ᵥ ga)‖ ≤ B) :
    let A := absorpMatrix σ Hd Rxx; let g := absorpTxVec σ gd Rxx
    mimoAchievableRate σ (mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd) Θ
        (pureLoSForwardChannel gd ga)) Rxx ≤
      mimoAchievableRate σ Hd Rxx +
        Real.log (1 + B ^ 2 * rankOneZ A fa g + 2 * B * ‖rankOneGamma3 A fa g‖) := by
  intro A g
  set z := star fd ⬝ᵥ (Θ *ᵥ ga)
  set θ : ℝ := Complex.arg z
  set Θtilde : Matrix M M ℂ := Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) • Θ
  have hB : 0 ≤ B := (norm_nonneg z).trans hnorm
  have hΘ_eq : Θ = Complex.exp (Complex.I * (θ : ℂ)) • Θtilde := by
    simp only [Θtilde, smul_smul, ← Complex.exp_add, Complex.ofReal_neg, mul_neg,
      add_neg_cancel, Complex.exp_zero, one_smul]
  have hα : star fd ⬝ᵥ (Θtilde *ᵥ ga) = (‖z‖ : ℂ) := by
    rw [show Θtilde = Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) • Θ from rfl,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact exp_neg_arg_mul_self z
  have hpol := mimoAchievableRate_pureLoS_polar hσ Hd fa fd ga gd hRxx hΘ_eq hα
  dsimp only at hpol
  have hexp := prop1_rankOneDetExpansion A fa g ‖z‖ θ
  have hZ_nn : 0 ≤ rankOneZ A fa g := hexp.2.1.2.2.2
  have h1Δ_pos : 0 < 1 + rankOneDelta A fa g ‖z‖ θ := hexp.2.2.2.1
  have hZ_le : rankOneZ A fa g * ‖z‖ ^ 2 ≤ B ^ 2 * rankOneZ A fa g := by
    rw [mul_comm (B ^ 2)]
    exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg z) hB).mpr hnorm) hZ_nn
  have hnorm_exp : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
  have hre_le : RCLike.re (Complex.exp (Complex.I * (θ : ℂ)) * rankOneGamma3 A fa g) ≤
      ‖rankOneGamma3 A fa g‖ :=
    (RCLike.re_le_norm _).trans (by rw [norm_mul, hnorm_exp, one_mul])
  have hlin_le : 2 * ‖z‖ * RCLike.re (Complex.exp (Complex.I * (θ : ℂ)) * rankOneGamma3 A fa g) ≤
      2 * B * ‖rankOneGamma3 A fa g‖ :=
    (mul_le_mul_of_nonneg_left hre_le (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hΔ_le : rankOneDelta A fa g ‖z‖ θ ≤
      B ^ 2 * rankOneZ A fa g + 2 * B * ‖rankOneGamma3 A fa g‖ := by
    rw [rankOneDelta_def]; linarith
  rw [hpol]
  exact add_le_add_right (Real.log_le_log h1Δ_pos (by linarith)) _

private lemma mimoAchievableRate_pureLoS_eq_of_polar_attains {nR nT M : Type*}
    [Fintype nR] [Fintype nT] [Fintype M] [DecidableEq nR] [DecidableEq nT]
    {σ : ℝ} (hσ : 0 < σ) (Hd : Matrix nR nT ℂ) (fa : nR → ℂ) (fd ga : M → ℂ) (gd : nT → ℂ)
    {Rxx : Matrix nT nT ℂ} (hRxx : Rxx.PosSemidef) {Θ Θ₀ : Matrix M M ℂ} {B : ℝ}
    (hΘ : Θ = Complex.exp (Complex.I * optBdRisPhase σ Hd fa gd Rxx) • Θ₀)
    (hdot : star fd ⬝ᵥ (Θ₀ *ᵥ ga) = (B : ℂ)) :
    let H := mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd) Θ
      (pureLoSForwardChannel gd ga)
    let A := absorpMatrix σ Hd Rxx; let g := absorpTxVec σ gd Rxx
    mimoAchievableRate σ H Rxx =
      mimoAchievableRate σ Hd Rxx +
        Real.log (1 + B ^ 2 * rankOneZ A fa g + 2 * B * ‖rankOneGamma3 A fa g‖) := by
  intro H A g
  have hpol := mimoAchievableRate_pureLoS_polar hσ Hd fa fd ga gd hRxx hΘ hdot
  dsimp only at hpol
  obtain ⟨_, _, halign⟩ := optBdRisPhase_eq_neg_arg_gamma3 hσ Hd fa gd hRxx
  have hΔ : rankOneDelta A fa g B (optBdRisPhase σ Hd fa gd Rxx) =
      B ^ 2 * rankOneZ A fa g + 2 * B * ‖rankOneGamma3 A fa g‖ := by
    rw [rankOneDelta_def, halign]; ring
  rwa [hΔ, ← add_assoc] at hpol
end PolarGainHelper

section DiagonalRIS
/-- Feasible scattering set of a conventional diagonal RIS with unit-modulus diagonal entries. -/
def diagRisFeasibleSet (M : Type*) [DecidableEq M] : Set (Matrix M M ℂ) :=
  {Θ | ∃ d : M → ℂ, (∀ m, ‖d m‖ = 1) ∧ Θ = Matrix.diagonal d}
/-- Definitional expansion of `diagRisFeasibleSet`. -/
theorem diagRisFeasibleSet_def (M : Type*) [DecidableEq M] :
    diagRisFeasibleSet M = {Θ | ∃ d : M → ℂ, (∀ m, ‖d m‖ = 1) ∧ Θ = Matrix.diagonal d} := rfl
/-- Membership characterization for `diagRisFeasibleSet`. -/
@[simp, grind =] theorem mem_diagRisFeasibleSet_iff {M : Type*} [DecidableEq M]
    (Θ : Matrix M M ℂ) :
    Θ ∈ diagRisFeasibleSet M ↔ ∃ d : M → ℂ, (∀ m, ‖d m‖ = 1) ∧ Θ = Matrix.diagonal d := Iff.rfl
/-- Every conventional diagonal RIS matrix is a reciprocal unitary BD-RIS matrix. -/
theorem diagRisFeasibleSet_subset_bdRisFeasibleSet {M : Type*} [Fintype M] [DecidableEq M] :
    diagRisFeasibleSet M ⊆ bdRisFeasibleSet M := by
  rintro _ ⟨d, hd, rfl⟩
  rw [mem_bdRisFeasibleSet_iff]
  refine ⟨Matrix.diagonal_transpose d, ?_⟩
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := M) (α := ℂ) using 2
  ext m
  rw [Pi.star_apply, RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    hd m, one_pow, Complex.ofReal_one]
/-- Hadamard `ℓ₁` alignment gain `∑ m, ‖star (fd m) * ga m‖` of a diagonal RIS. -/
noncomputable def hadamardL1Norm {M : Type*} [Fintype M] (fd ga : M → ℂ) : ℝ :=
  ∑ m : M, ‖star (fd m) * ga m‖
/-- Definitional expansion of `hadamardL1Norm`. -/
theorem hadamardL1Norm_def {M : Type*} [Fintype M] (fd ga : M → ℂ) :
    hadamardL1Norm fd ga = ∑ m : M, ‖star (fd m) * ga m‖ := rfl
/-- Nonnegativity of `hadamardL1Norm`. -/
theorem hadamardL1Norm_nonneg {M : Type*} [Fintype M] (fd ga : M → ℂ) :
    0 ≤ hadamardL1Norm fd ga :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
/-- For every diagonal RIS matrix `Θ ∈ diagRisFeasibleSet M`, the bilinear gain magnitude
`‖star fd ⬝ᵥ (Θ *ᵥ ga)‖` is bounded above by `hadamardL1Norm fd ga`. -/
theorem norm_dotProduct_mulVec_le_hadamardL1Norm_of_mem_diagRisFeasibleSet
    {M : Type*} [Fintype M] [DecidableEq M] (fd ga : M → ℂ) {Θ : Matrix M M ℂ}
    (hΘ : Θ ∈ diagRisFeasibleSet M) :
    ‖star fd ⬝ᵥ (Θ *ᵥ ga)‖ ≤ hadamardL1Norm fd ga := by
  rcases hΘ with ⟨d, hd, rfl⟩
  rw [hadamardL1Norm_def, dotProduct]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  rw [Pi.star_apply, Matrix.mulVec_diagonal, mul_left_comm, norm_mul, hd m, one_mul]
/-- Base phase-aligning diagonal RIS matrix
`diag(m ↦ exp(j * (-arg(star (fd m) * ga m))))`. -/
noncomputable def optDiagRisBase {M : Type*} [DecidableEq M] (fd ga : M → ℂ) : Matrix M M ℂ :=
  Matrix.diagonal fun m ↦
    Complex.exp (Complex.I * ((-Complex.arg (star (fd m) * ga m) : ℝ) : ℂ))
/-- Definitional expansion of `optDiagRisBase`. -/
theorem optDiagRisBase_def {M : Type*} [DecidableEq M] (fd ga : M → ℂ) :
    optDiagRisBase fd ga = Matrix.diagonal fun m ↦
      Complex.exp (Complex.I * ((-Complex.arg (star (fd m) * ga m) : ℝ) : ℂ)) := rfl
/-- `optDiagRisBase fd ga` belongs to `diagRisFeasibleSet M` and attains the Hadamard `ℓ₁`
bilinear gain `star fd ⬝ᵥ (optDiagRisBase fd ga *ᵥ ga) = hadamardL1Norm fd ga`. -/
theorem optDiagRisBase_mem_and_attains {M : Type*} [Fintype M] [DecidableEq M]
    (fd ga : M → ℂ) :
    optDiagRisBase fd ga ∈ diagRisFeasibleSet M ∧
      star fd ⬝ᵥ (optDiagRisBase fd ga *ᵥ ga) = (hadamardL1Norm fd ga : ℂ) := by
  refine ⟨⟨_, fun m ↦ ?_, rfl⟩, ?_⟩
  · rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  · rw [optDiagRisBase_def, dotProduct, hadamardL1Norm_def, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Pi.star_apply, Matrix.mulVec_diagonal, mul_left_comm]
    exact exp_neg_arg_mul_self (star (fd m) * ga m)
/-- Closed-form rate-maximizing diagonal RIS scattering matrix
`exp(j * optBdRisPhase σ Hd fa gd Rxx) • optDiagRisBase fd ga`. -/
noncomputable def optDiagRisMatrix {nR nT M : Type*} [Fintype nR] [Fintype nT]
    [DecidableEq nR] [DecidableEq M] (σ : ℝ) (Hd : Matrix nR nT ℂ) (fa : nR → ℂ)
    (fd ga : M → ℂ) (gd : nT → ℂ) (Rxx : Matrix nT nT ℂ) : Matrix M M ℂ :=
  Complex.exp (Complex.I * optBdRisPhase σ Hd fa gd Rxx) • optDiagRisBase fd ga
/-- Definitional expansion of `optDiagRisMatrix`. -/
theorem optDiagRisMatrix_def {nR nT M : Type*} [Fintype nR] [Fintype nT]
    [DecidableEq nR] [DecidableEq M] (σ : ℝ) (Hd : Matrix nR nT ℂ) (fa : nR → ℂ)
    (fd ga : M → ℂ) (gd : nT → ℂ) (Rxx : Matrix nT nT ℂ) :
    optDiagRisMatrix σ Hd fa fd ga gd Rxx =
      Complex.exp (Complex.I * optBdRisPhase σ Hd fa gd Rxx) • optDiagRisBase fd ga := rfl
/-- **Optimal conventional diagonal RIS rate**: `optDiagRisMatrix` lies in `diagRisFeasibleSet M`,
globally maximizes `mimoAchievableRate` over `diagRisFeasibleSet M`, and achieves rate gain
`log(1 + hadamardL1Norm fd ga ^ 2 * Z + 2 * hadamardL1Norm fd ga * ‖γ₃‖)`. -/
theorem remark1_optimal_diagRis_rate {nR nT M : Type*} [Fintype nR] [Fintype nT] [Fintype M]
    [DecidableEq nR] [DecidableEq nT] [DecidableEq M] {σ : ℝ} (hσ : 0 < σ)
    (Hd : Matrix nR nT ℂ) (fa : nR → ℂ) (fd ga : M → ℂ) (gd : nT → ℂ)
    {Rxx : Matrix nT nT ℂ} (hRxx : Rxx.PosSemidef) :
    let Θopt := optDiagRisMatrix σ Hd fa fd ga gd Rxx
    let Hopt := mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd) Θopt
      (pureLoSForwardChannel gd ga)
    let A := absorpMatrix σ Hd Rxx; let g := absorpTxVec σ gd Rxx
    Θopt ∈ diagRisFeasibleSet M ∧
      (∀ Θ ∈ diagRisFeasibleSet M,
        mimoAchievableRate σ (mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd) Θ
          (pureLoSForwardChannel gd ga)) Rxx ≤ mimoAchievableRate σ Hopt Rxx) ∧
      mimoAchievableRate σ Hopt Rxx - mimoAchievableRate σ Hd Rxx =
        Real.log (1 + hadamardL1Norm fd ga ^ 2 * rankOneZ A fa g +
          2 * hadamardL1Norm fd ga * ‖rankOneGamma3 A fa g‖) := by
  intro Θopt Hopt A g
  obtain ⟨⟨d, hd, hbase⟩, hdot⟩ := optDiagRisBase_mem_and_attains fd ga
  have hmem : Θopt ∈ diagRisFeasibleSet M := by
    refine ⟨fun m ↦ Complex.exp (Complex.I * optBdRisPhase σ Hd fa gd Rxx) * d m, fun m ↦ ?_, ?_⟩
    · rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, hd m]
    · rw [show Θopt = Complex.exp (Complex.I * optBdRisPhase σ Hd fa gd Rxx) •
        optDiagRisBase fd ga from rfl, hbase, ← Matrix.diagonal_smul]; rfl
  have hrate_opt := mimoAchievableRate_pureLoS_eq_of_polar_attains hσ Hd fa fd ga gd hRxx
    (optDiagRisMatrix_def σ Hd fa fd ga gd Rxx) hdot
  dsimp only at hrate_opt
  refine ⟨hmem, fun Θ hΘ ↦ ?_, by linarith⟩
  rw [hrate_opt]
  exact mimoAchievableRate_pureLoS_le_of_norm_le hσ Hd fa fd ga gd hRxx
    (norm_dotProduct_mulVec_le_hadamardL1Norm_of_mem_diagRisFeasibleSet fd ga hΘ)
/-- **Pure-LoS ULA equivalence between diagonal RIS and fully-connected BD-RIS**: when `fd` and
`ga` are scaled ULA steering vectors (`0 < M`), `hadamardL1Norm fd ga = ‖fd‖₂ * ‖ga‖₂`, and the
diagonal matrix `optDiagRisMatrix` globally maximizes `mimoAchievableRate` over the entire
reciprocal unitary manifold `bdRisFeasibleSet (Fin M)`. -/
theorem remark1_ula_diagRis_eq_bdRis {nR nT : Type*} {M : ℕ} [Fintype nR] [Fintype nT]
    [DecidableEq nR] [DecidableEq nT] (hM : 0 < M) {σ : ℝ} (hσ : 0 < σ)
    (Hd : Matrix nR nT ℂ) (fa : nR → ℂ) (gd : nT → ℂ) (βd βa : ℂ) (φ ψ : ℝ)
    {Rxx : Matrix nT nT ℂ} (hRxx : Rxx.PosSemidef) :
    let fd := βd • ulaSteeringVector M φ; let ga := βa • ulaSteeringVector M ψ
    let Θopt := optDiagRisMatrix σ Hd fa fd ga gd Rxx
    let Hopt := mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd) Θopt
      (pureLoSForwardChannel gd ga)
    hadamardL1Norm fd ga = ‖WithLp.toLp 2 fd‖ * ‖WithLp.toLp 2 ga‖ ∧
      Θopt ∈ diagRisFeasibleSet (Fin M) ∧
      (∀ Θ ∈ bdRisFeasibleSet (Fin M),
        mimoAchievableRate σ (mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd) Θ
          (pureLoSForwardChannel gd ga)) Rxx ≤ mimoAchievableRate σ Hopt Rxx) ∧
      mimoAchievableRate σ Hopt Rxx - mimoAchievableRate σ Hd Rxx =
        Real.log (1 + optBdRisGainUpperBound σ Hd fa fd ga gd Rxx) := by
  intro fd ga Θopt Hopt
  have hnorm_eq : hadamardL1Norm fd ga = ‖WithLp.toLp 2 fd‖ * ‖WithLp.toLp 2 ga‖ := by
    rw [hadamardL1Norm_def]; exact sum_norm_mul_ulaSteeringVector hM βd βa φ ψ
  obtain ⟨hmem, _, hgain⟩ := remark1_optimal_diagRis_rate hσ Hd fa fd ga gd hRxx
  have hbound_eq :
      hadamardL1Norm fd ga ^ 2 * rankOneZ (absorpMatrix σ Hd Rxx) fa (absorpTxVec σ gd Rxx) +
          2 * hadamardL1Norm fd ga *
            ‖rankOneGamma3 (absorpMatrix σ Hd Rxx) fa (absorpTxVec σ gd Rxx)‖ =
        optBdRisGainUpperBound σ Hd fa fd ga gd Rxx := by
    rw [hnorm_eq, optBdRisGainUpperBound_def, mul_pow]; ring
  rw [add_assoc 1, hbound_eq] at hgain
  refine ⟨hnorm_eq, hmem, fun Θ hΘ ↦ ?_, hgain⟩
  have hle := mimoAchievableRate_pureLoS_le_optBound hσ Hd fa fd ga gd hRxx hΘ
  linarith
/-- **Strict BD-RIS rate advantage for unequal-amplitude channels**: on a `2 × 2` MIMO link
with `2`-element RIS vectors `fd = ![1, 0]` and `ga = ![0, 1]`, `hadamardL1Norm fd ga = 0 < 1 =
‖fd‖₂ * ‖ga‖₂`, and there exists `Θ_bdris ∈ bdRisFeasibleSet (Fin 2)` strictly outperforming
every diagonal RIS `Θ_diag ∈ diagRisFeasibleSet (Fin 2)`. -/
theorem exists_bdRis_strictly_beats_diagRis :
    let Hd : Matrix (Fin 2) (Fin 2) ℂ := 1; let Rxx : Matrix (Fin 2) (Fin 2) ℂ := 1
    let fa : Fin 2 → ℂ := ![1, 0]; let gd : Fin 2 → ℂ := ![1, 0]
    let fd : Fin 2 → ℂ := ![1, 0]; let ga : Fin 2 → ℂ := ![0, 1]
    hadamardL1Norm fd ga = 0 ∧ ‖WithLp.toLp 2 fd‖ * ‖WithLp.toLp 2 ga‖ = 1 ∧
      ∃ Θ_bdris ∈ bdRisFeasibleSet (Fin 2),
        ∀ Θ_diag ∈ diagRisFeasibleSet (Fin 2),
          mimoAchievableRate 1 (mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd) Θ_diag
              (pureLoSForwardChannel gd ga)) Rxx <
            mimoAchievableRate 1 (mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd) Θ_bdris
              (pureLoSForwardChannel gd ga)) Rxx := by
  intro Hd Rxx fa gd fd ga
  have hl1 : hadamardL1Norm fd ga = 0 := by simp [hadamardL1Norm_def, fd, ga, Fin.sum_univ_two]
  have hfd_norm : ‖WithLp.toLp 2 fd‖ = 1 := by
    rw [PiLp.norm_eq_of_L2]; simp [fd, Fin.sum_univ_two]
  have hga_norm : ‖WithLp.toLp 2 ga‖ = 1 := by
    rw [PiLp.norm_eq_of_L2]; simp [ga, Fin.sum_univ_two]
  obtain ⟨Θ_bdris, hΘ_mem, _, hgain_bd⟩ :=
    prop2_optimal_bdris_takagi zero_lt_one Hd fa fd ga gd Matrix.PosSemidef.one
  obtain ⟨_, hdiag_max, hgain_diag⟩ :=
    remark1_optimal_diagRis_rate zero_lt_one Hd fa fd ga gd Matrix.PosSemidef.one
  have hsqrt1 : CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    CFC.sqrt_unique (a := (1 : Matrix (Fin 2) (Fin 2) ℂ)) (mul_one 1) zero_le_one
  have hfa_ne : fa ≠ 0 := fun h ↦ by simpa [fa] using congrFun h 0
  have hg_ne : absorpTxVec 1 gd Rxx ≠ 0 := by
    rw [absorpTxVec_def, show Rxx = 1 from rfl, hsqrt1]; intro h; simpa [gd] using congrFun h 0
  have hZ_pos : 0 < rankOneZ (absorpMatrix 1 Hd Rxx) fa (absorpTxVec 1 gd Rxx) :=
    ((prop1_rankOneDetExpansion (absorpMatrix 1 Hd Rxx) fa (absorpTxVec 1 gd Rxx) 0 0).2.2.1
      hfa_ne hg_ne).2.2
  have hΔ_pos : 0 < optBdRisGainUpperBound 1 Hd fa fd ga gd Rxx := by
    rw [optBdRisGainUpperBound_def, hfd_norm, hga_norm]
    nlinarith [norm_nonneg (rankOneGamma3 (absorpMatrix 1 Hd Rxx) fa (absorpTxVec 1 gd Rxx))]
  have hlog_pos : 0 < Real.log (1 + optBdRisGainUpperBound 1 Hd fa fd ga gd Rxx) :=
    Real.log_pos (by linarith)
  have hdiag_zero : mimoAchievableRate 1 (mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd)
      (optDiagRisMatrix 1 Hd fa fd ga gd Rxx) (pureLoSForwardChannel gd ga)) Rxx -
      mimoAchievableRate 1 Hd Rxx = 0 := by rw [hgain_diag, hl1]; simp
  refine ⟨hl1, by rw [hfd_norm, hga_norm, mul_one], Θ_bdris, hΘ_mem, fun Θ_diag hΘ_diag ↦ ?_⟩
  have hle := hdiag_max Θ_diag hΘ_diag
  linarith [hgain_bd, hdiag_zero]
end DiagonalRIS

section GroupConnectedBDRIS
/-- Feasible scattering set of a group-connected BD-RIS partitioned into `G` groups of `Mg`
elements via Mathlib's canonical `Matrix.blockDiagonal`. -/
def groupBdRisFeasibleSet (G Mg : Type*) [Fintype Mg]
    [DecidableEq G] [DecidableEq Mg] : Set (Matrix (Mg × G) (Mg × G) ℂ) :=
  {Θ | ∃ Θg : G → Matrix Mg Mg ℂ, (∀ g, Θg g ∈ bdRisFeasibleSet Mg) ∧
    Θ = Matrix.blockDiagonal Θg}
/-- Definitional expansion of `groupBdRisFeasibleSet`. -/
theorem groupBdRisFeasibleSet_def (G Mg : Type*) [Fintype Mg]
    [DecidableEq G] [DecidableEq Mg] :
    groupBdRisFeasibleSet G Mg = {Θ | ∃ Θg : G → Matrix Mg Mg ℂ,
      (∀ g, Θg g ∈ bdRisFeasibleSet Mg) ∧ Θ = Matrix.blockDiagonal Θg} := rfl
/-- Membership characterization for `groupBdRisFeasibleSet`. -/
@[simp, grind =] theorem mem_groupBdRisFeasibleSet_iff {G Mg : Type*} [Fintype Mg]
    [DecidableEq G] [DecidableEq Mg] (Θ : Matrix (Mg × G) (Mg × G) ℂ) :
    Θ ∈ groupBdRisFeasibleSet G Mg ↔
      ∃ Θg : G → Matrix Mg Mg ℂ, (∀ g, Θg g ∈ bdRisFeasibleSet Mg) ∧
        Θ = Matrix.blockDiagonal Θg := Iff.rfl
/-- Every group-connected BD-RIS scattering matrix is a reciprocal unitary BD-RIS matrix on
`Mg × G`. -/
theorem groupBdRisFeasibleSet_subset_bdRisFeasibleSet {G Mg : Type*} [Fintype G] [Fintype Mg]
    [DecidableEq G] [DecidableEq Mg] :
    groupBdRisFeasibleSet G Mg ⊆ bdRisFeasibleSet (Mg × G) := by
  rintro _ ⟨Θg, hΘg, rfl⟩
  rw [mem_bdRisFeasibleSet_iff]
  have h1 : (fun g ↦ (Θg g)ᴴ * Θg g) = (1 : G → Matrix Mg Mg ℂ) :=
    funext fun g ↦ ((mem_bdRisFeasibleSet_iff (Θg g)).mp (hΘg g)).2
  refine ⟨?_, ?_⟩
  · rw [Matrix.blockDiagonal_transpose]; congr 1
    exact funext fun g ↦ ((mem_bdRisFeasibleSet_iff (Θg g)).mp (hΘg g)).1
  · rw [Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul, h1,
      Matrix.blockDiagonal_one]
/-- Every diagonal RIS on `Mg × G` is a special case of a group-connected BD-RIS. -/
theorem diagRisFeasibleSet_subset_groupBdRisFeasibleSet {G Mg : Type*} [Fintype Mg]
    [DecidableEq G] [DecidableEq Mg] :
    diagRisFeasibleSet (Mg × G) ⊆ groupBdRisFeasibleSet G Mg := by
  rintro _ ⟨d, hd, rfl⟩
  exact ⟨fun g ↦ Matrix.diagonal fun m ↦ d (m, g),
    fun g ↦ diagRisFeasibleSet_subset_bdRisFeasibleSet ⟨fun m ↦ d (m, g), fun m ↦ hd (m, g), rfl⟩,
    (Matrix.blockDiagonal_diagonal fun g m ↦ d (m, g)).symm⟩
/-- Subvector slice `m ↦ v (m, g)` of the `g`-th BD-RIS group. -/
def groupSlice {G Mg α : Type*} (v : Mg × G → α) (g : G) : Mg → α := fun m ↦ v (m, g)
/-- Definitional expansion of `groupSlice`. -/
theorem groupSlice_def {G Mg α : Type*} (v : Mg × G → α) (g : G) :
    groupSlice v g = fun m ↦ v (m, g) := rfl
/-- Pointwise evaluation of `groupSlice`. -/
@[simp, grind =] theorem groupSlice_apply {G Mg α : Type*} (v : Mg × G → α) (g : G) (m : Mg) :
    groupSlice v g m = v (m, g) := rfl
private lemma blockDiagonal_mulVec_apply {G Mg : Type*} [Fintype G] [Fintype Mg] [DecidableEq G]
    (Θg : G → Matrix Mg Mg ℂ) (ga : Mg × G → ℂ) (m : Mg) (g : G) :
    (Matrix.blockDiagonal Θg *ᵥ ga) (m, g) = (Θg g *ᵥ groupSlice ga g) m := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.blockDiagonal_apply', ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, groupSlice_apply]
/-- Bilinear form of `Matrix.blockDiagonal Θg` decomposes as the sum of group bilinear forms. -/
theorem dotProduct_blockDiagonal_mulVec {G Mg : Type*} [Fintype G] [Fintype Mg] [DecidableEq G]
    (fd ga : Mg × G → ℂ) (Θg : G → Matrix Mg Mg ℂ) :
    star fd ⬝ᵥ (Matrix.blockDiagonal Θg *ᵥ ga) =
      ∑ g : G, star (groupSlice fd g) ⬝ᵥ (Θg g *ᵥ groupSlice ga g) := by
  simp only [dotProduct, Fintype.sum_prod_type_right, Pi.star_apply,
    blockDiagonal_mulVec_apply, groupSlice_apply]
/-- **Group-connected BD-RIS equivalent MIMO channel**: for `Θ = exp(j θ) • blockDiagonal Θg`,
the equivalent MIMO channel equals
`Hd + (exp(j θ) * ∑ g, star (groupSlice fd g) ⬝ᵥ (Θg g *ᵥ groupSlice ga g)) • fa gdᴴ`. -/
theorem mimoEquivalentChannel_groupBdRis {nR nT G Mg : Type*} [Fintype G] [Fintype Mg]
    [DecidableEq G] (Hd : Matrix nR nT ℂ) (fa : nR → ℂ) (fd ga : Mg × G → ℂ) (gd : nT → ℂ)
    (θ : ℝ) (Θg : G → Matrix Mg Mg ℂ) :
    mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd)
        (Complex.exp (Complex.I * θ) • Matrix.blockDiagonal Θg) (pureLoSForwardChannel gd ga) =
      Hd + (Complex.exp (Complex.I * θ) *
          ∑ g : G, star (groupSlice fd g) ⬝ᵥ (Θg g *ᵥ groupSlice ga g)) •
        Matrix.colOuterProduct fa gd := by
  rw [mimoEquivalentChannel_pureLoS, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_blockDiagonal_mulVec]
/-- Coherent group-connected BD-RIS amplitude upper bound
`∑ g, ‖groupSlice fd g‖₂ * ‖groupSlice ga g‖₂`. -/
noncomputable def groupGainBound {G Mg : Type*} [Fintype G] [Fintype Mg]
    (fd ga : Mg × G → ℂ) : ℝ :=
  ∑ g : G, ‖WithLp.toLp 2 (groupSlice fd g)‖ * ‖WithLp.toLp 2 (groupSlice ga g)‖
/-- Definitional expansion of `groupGainBound`. -/
theorem groupGainBound_def {G Mg : Type*} [Fintype G] [Fintype Mg] (fd ga : Mg × G → ℂ) :
    groupGainBound fd ga =
      ∑ g : G, ‖WithLp.toLp 2 (groupSlice fd g)‖ * ‖WithLp.toLp 2 (groupSlice ga g)‖ := rfl
/-- Nonnegativity of `groupGainBound`. -/
theorem groupGainBound_nonneg {G Mg : Type*} [Fintype G] [Fintype Mg] (fd ga : Mg × G → ℂ) :
    0 ≤ groupGainBound fd ga :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
/-- Group-connected BD-RIS bilinear gain is bounded by `groupGainBound fd ga`. -/
theorem norm_dotProduct_mulVec_le_groupGainBound_of_mem_groupBdRisFeasibleSet
    {G Mg : Type*} [Fintype G] [Fintype Mg] [DecidableEq G] [DecidableEq Mg]
    (fd ga : Mg × G → ℂ) {Θ : Matrix (Mg × G) (Mg × G) ℂ}
    (hΘ : Θ ∈ groupBdRisFeasibleSet G Mg) :
    ‖star fd ⬝ᵥ (Θ *ᵥ ga)‖ ≤ groupGainBound fd ga := by
  rcases hΘ with ⟨Θg, hΘg, rfl⟩
  rw [dotProduct_blockDiagonal_mulVec, groupGainBound_def]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ ↦
    norm_dotProduct_mulVec_le_of_mem_bdRisFeasibleSet (groupSlice fd g) (groupSlice ga g) (hΘg g))
/-- **Architectural gain hierarchy (Diagonal RIS `≤` Group-Connected BD-RIS `≤` Fully-Connected
BD-RIS)**: `hadamardL1Norm fd ga ≤ groupGainBound fd ga ≤ ‖fd‖₂ * ‖ga‖₂`. -/
theorem groupGainBound_le_bdRisGain {G Mg : Type*} [Fintype G] [Fintype Mg]
    (fd ga : Mg × G → ℂ) :
    hadamardL1Norm fd ga ≤ groupGainBound fd ga ∧
      groupGainBound fd ga ≤ ‖WithLp.toLp 2 fd‖ * ‖WithLp.toLp 2 ga‖ := by
  classical
  refine ⟨?_, ?_⟩
  · rw [hadamardL1Norm_def, Fintype.sum_prod_type_right, groupGainBound_def]
    refine Finset.sum_le_sum fun g _ ↦ ?_
    obtain ⟨hmem, hdot⟩ := optDiagRisBase_mem_and_attains (groupSlice fd g) (groupSlice ga g)
    have hle := norm_dotProduct_mulVec_le_of_mem_bdRisFeasibleSet (groupSlice fd g)
      (groupSlice ga g) (diagRisFeasibleSet_subset_bdRisFeasibleSet hmem)
    rw [hdot, Complex.norm_of_nonneg (hadamardL1Norm_nonneg _ _), hadamardL1Norm_def] at hle
    exact hle
  · choose Θg hΘg_mem hΘg_dot using fun g : G ↦
      Matrix.exists_mem_complexSymmetricUnitarySet_dotProduct_mulVec_eq
        (groupSlice fd g) (groupSlice ga g)
    have hgrp_mem : Matrix.blockDiagonal Θg ∈ groupBdRisFeasibleSet G Mg :=
      ⟨Θg, fun g ↦ by rw [bdRisFeasibleSet_def]; exact hΘg_mem g, rfl⟩
    have hsum : star fd ⬝ᵥ (Matrix.blockDiagonal Θg *ᵥ ga) = (groupGainBound fd ga : ℂ) := by
      rw [dotProduct_blockDiagonal_mulVec, groupGainBound_def, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun g _ ↦ hΘg_dot g
    have hle := norm_dotProduct_mulVec_le_of_mem_bdRisFeasibleSet fd ga
      (groupBdRisFeasibleSet_subset_bdRisFeasibleSet hgrp_mem)
    rwa [hsum, Complex.norm_of_nonneg (groupGainBound_nonneg fd ga)] at hle
/-- **Optimal group-connected BD-RIS rate (per-group Takagi alignment)**: every
`Θ ∈ groupBdRisFeasibleSet G Mg` has gain bounded by `groupGainBound fd ga`, and there exists
`Θ_grp_opt ∈ groupBdRisFeasibleSet G Mg` with common phase `optBdRisPhase σ Hd fa gd Rxx` and
coherent zero group phases (`θ_g = 0`) that globally maximizes `mimoAchievableRate` over
`groupBdRisFeasibleSet G Mg` and achieves rate gain
`log(1 + groupGainBound fd ga ^ 2 * Z + 2 * groupGainBound fd ga * ‖γ₃‖)`. -/
theorem remark2_optimal_groupBdRis_rate {nR nT G Mg : Type*}
    [Fintype nR] [Fintype nT] [Fintype G] [Fintype Mg]
    [DecidableEq nR] [DecidableEq nT] [DecidableEq G] [DecidableEq Mg]
    {σ : ℝ} (hσ : 0 < σ) (Hd : Matrix nR nT ℂ) (fa : nR → ℂ)
    (fd ga : Mg × G → ℂ) (gd : nT → ℂ) {Rxx : Matrix nT nT ℂ} (hRxx : Rxx.PosSemidef) :
    let A := absorpMatrix σ Hd Rxx; let g := absorpTxVec σ gd Rxx
    (∀ Θ ∈ groupBdRisFeasibleSet G Mg, ‖star fd ⬝ᵥ (Θ *ᵥ ga)‖ ≤ groupGainBound fd ga) ∧
      ∃ Θ_grp_opt ∈ groupBdRisFeasibleSet G Mg,
        let Hopt := mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd) Θ_grp_opt
          (pureLoSForwardChannel gd ga)
        (∀ Θ ∈ groupBdRisFeasibleSet G Mg,
          mimoAchievableRate σ (mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd) Θ
            (pureLoSForwardChannel gd ga)) Rxx ≤ mimoAchievableRate σ Hopt Rxx) ∧
        mimoAchievableRate σ Hopt Rxx - mimoAchievableRate σ Hd Rxx =
          Real.log (1 + groupGainBound fd ga ^ 2 * rankOneZ A fa g +
            2 * groupGainBound fd ga * ‖rankOneGamma3 A fa g‖) := by
  intro A g
  refine ⟨fun Θ hΘ ↦
    norm_dotProduct_mulVec_le_groupGainBound_of_mem_groupBdRisFeasibleSet fd ga hΘ, ?_⟩
  choose Θg₀ hΘg₀_mem hΘg₀_dot using fun grp : G ↦
    Matrix.exists_mem_complexSymmetricUnitarySet_dotProduct_mulVec_eq
      (groupSlice fd grp) (groupSlice ga grp)
  let θopt := optBdRisPhase σ Hd fa gd Rxx
  let Θ₀ := Matrix.blockDiagonal Θg₀
  let Θ_grp_opt := Complex.exp (Complex.I * θopt) • Θ₀
  have hmem : Θ_grp_opt ∈ groupBdRisFeasibleSet G Mg :=
    ⟨fun grp ↦ Complex.exp (Complex.I * θopt) • Θg₀ grp, fun grp ↦
      exp_smul_mem_bdRisFeasibleSet (by rw [bdRisFeasibleSet_def]; exact hΘg₀_mem grp) θopt,
      (Matrix.blockDiagonal_smul (Complex.exp (Complex.I * θopt)) Θg₀).symm⟩
  have hdot : star fd ⬝ᵥ (Θ₀ *ᵥ ga) = (groupGainBound fd ga : ℂ) := by
    rw [dotProduct_blockDiagonal_mulVec, groupGainBound_def, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun grp _ ↦ hΘg₀_dot grp
  have hrate_opt := mimoAchievableRate_pureLoS_eq_of_polar_attains hσ Hd fa fd ga gd hRxx
    (rfl : Θ_grp_opt = Complex.exp (Complex.I * θopt) • Θ₀) hdot
  dsimp only at hrate_opt
  refine ⟨Θ_grp_opt, hmem, fun Θ hΘ ↦ ?_, by linarith⟩
  rw [hrate_opt]
  exact mimoAchievableRate_pureLoS_le_of_norm_le hσ Hd fa fd ga gd hRxx
    (norm_dotProduct_mulVec_le_groupGainBound_of_mem_groupBdRisFeasibleSet fd ga hΘ)
/-- **Closed-form SVD block-diagonal optimal group-connected BD-RIS**: when each group `grp : G`
on `Fin Mg` (`2 ≤ Mg`) has rank-2 symmetrized outer product `T_g = U_g * diag(σsv_g) * V_gᴴ`,
`blockDiagonal (grp ↦ optBdRisMatrix hr (U grp) (V grp) θ_opt (Qrot grp))` lies in
`groupBdRisFeasibleSet G (Fin Mg)`, maximizes `mimoAchievableRate` over
`groupBdRisFeasibleSet G (Fin Mg)`, and achieves the exact coherent group gain. -/
theorem remark2_optimal_groupBdRis_svd {nR nT G : Type*} {Mg : ℕ}
    [Fintype nR] [Fintype nT] [Fintype G] [DecidableEq nR] [DecidableEq nT] [DecidableEq G]
    (hr : 2 ≤ Mg) {σ : ℝ} (hσ : 0 < σ) (Hd : Matrix nR nT ℂ) (fa : nR → ℂ)
    (fd ga : Fin Mg × G → ℂ) (gd : nT → ℂ) {Rxx : Matrix nT nT ℂ} (hRxx : Rxx.PosSemidef)
    {U V : G → Matrix.unitaryGroup (Fin Mg) ℂ} {σsv : G → Fin Mg → ℝ}
    (hσsv : ∀ grp i, 0 ≤ σsv grp i) (hσsv_anti : ∀ grp, Antitone (σsv grp))
    (hSVD : ∀ grp, Matrix.symmOuterProduct (groupSlice fd grp) (groupSlice ga grp) =
      (U grp : Matrix (Fin Mg) (Fin Mg) ℂ) * Matrix.diagonal (fun i ↦ (σsv grp i : ℂ)) *
        (V grp : Matrix (Fin Mg) (Fin Mg) ℂ)ᴴ)
    (hrank : ∀ grp, (Matrix.symmOuterProduct (groupSlice fd grp) (groupSlice ga grp)).rank = 2)
    (Qrot : G → Matrix.unitaryGroup (Fin (Mg - 2)) ℂ) :
    let θopt := optBdRisPhase σ Hd fa gd Rxx
    let Θ_grp_opt := Matrix.blockDiagonal fun grp ↦
      optBdRisMatrix hr (U grp) (V grp) θopt (Qrot grp)
    let Hopt := mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd) Θ_grp_opt
      (pureLoSForwardChannel gd ga)
    let A := absorpMatrix σ Hd Rxx; let g := absorpTxVec σ gd Rxx
    Θ_grp_opt ∈ groupBdRisFeasibleSet G (Fin Mg) ∧
      (∀ Θ ∈ groupBdRisFeasibleSet G (Fin Mg),
        mimoAchievableRate σ (mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd) Θ
          (pureLoSForwardChannel gd ga)) Rxx ≤ mimoAchievableRate σ Hopt Rxx) ∧
      mimoAchievableRate σ Hopt Rxx - mimoAchievableRate σ Hd Rxx =
        Real.log (1 + groupGainBound fd ga ^ 2 * rankOneZ A fa g +
          2 * groupGainBound fd ga * ‖rankOneGamma3 A fa g‖) := by
  intro θopt Θ_grp_opt Hopt A g
  let Θg₀ : G → Matrix (Fin Mg) (Fin Mg) ℂ := fun grp ↦
    optBdRisMatrix hr (U grp) (V grp) 0 (Qrot grp)
  have hbase : ∀ grp, Θg₀ grp ∈ bdRisFeasibleSet (Fin Mg) ∧
      star (groupSlice fd grp) ⬝ᵥ (Θg₀ grp *ᵥ groupSlice ga grp) =
        ((‖WithLp.toLp 2 (groupSlice fd grp)‖ *
          ‖WithLp.toLp 2 (groupSlice ga grp)‖ : ℝ) : ℂ) := by
    intro grp
    obtain ⟨hm, hd⟩ := Matrix.svd_nullspace_extension_dotProduct_mulVec_eq hr
      (groupSlice fd grp) (groupSlice ga grp) (hσsv grp) (hσsv_anti grp) (hSVD grp)
      (hrank grp) (Qrot grp)
    have h0 : Θg₀ grp =
        Matrix.subColsLeft hr (U grp : Matrix (Fin Mg) (Fin Mg) ℂ) *
            (Matrix.subColsLeft hr (V grp : Matrix (Fin Mg) (Fin Mg) ℂ))ᴴ +
          (Matrix.subColsRight hr (V grp : Matrix (Fin Mg) (Fin Mg) ℂ)).map star *
            (Qrot grp : Matrix (Fin (Mg - 2)) (Fin (Mg - 2)) ℂ).map star *
            (Qrot grp : Matrix (Fin (Mg - 2)) (Fin (Mg - 2)) ℂ)ᴴ *
            (Matrix.subColsRight hr (V grp : Matrix (Fin Mg) (Fin Mg) ℂ))ᴴ := by
      simp [Θg₀, optBdRisMatrix_def]
    rw [h0, bdRisFeasibleSet_def]; exact ⟨hm, hd⟩
  have hsmul_grp : ∀ grp, optBdRisMatrix hr (U grp) (V grp) θopt (Qrot grp) =
      Complex.exp (Complex.I * θopt) • Θg₀ grp := fun grp ↦ by simp [Θg₀, optBdRisMatrix_def]
  have hmem : Θ_grp_opt ∈ groupBdRisFeasibleSet G (Fin Mg) :=
    ⟨fun grp ↦ optBdRisMatrix hr (U grp) (V grp) θopt (Qrot grp), fun grp ↦ by
      dsimp only; rw [hsmul_grp grp]
      exact exp_smul_mem_bdRisFeasibleSet (hbase grp).1 θopt, rfl⟩
  have hΘ_eq : Θ_grp_opt = Complex.exp (Complex.I * θopt) • Matrix.blockDiagonal Θg₀ := by
    rw [show Θ_grp_opt = Matrix.blockDiagonal (fun grp ↦
      optBdRisMatrix hr (U grp) (V grp) θopt (Qrot grp)) from rfl, ← Matrix.blockDiagonal_smul]
    congr 1; exact funext hsmul_grp
  have hdot : star fd ⬝ᵥ (Matrix.blockDiagonal Θg₀ *ᵥ ga) = (groupGainBound fd ga : ℂ) := by
    rw [dotProduct_blockDiagonal_mulVec, groupGainBound_def, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun grp _ ↦ (hbase grp).2
  have hrate_opt := mimoAchievableRate_pureLoS_eq_of_polar_attains hσ Hd fa fd ga gd hRxx
    hΘ_eq hdot
  dsimp only at hrate_opt
  refine ⟨hmem, fun Θ hΘ ↦ ?_, by linarith⟩
  rw [hrate_opt]
  exact mimoAchievableRate_pureLoS_le_of_norm_le hσ Hd fa fd ga gd hRxx
    (norm_dotProduct_mulVec_le_groupGainBound_of_mem_groupBdRisFeasibleSet fd ga hΘ)
end GroupConnectedBDRIS

section Algorithm1Concrete
/-- **Alternating SVD BD-RIS and waterfilling monotone convergence**: initializing
`Θtilde := optBdRisMatrix hr U V 0 Qrot` from the rank-2 SVD of `T = symmOuterProduct fd ga`,
every iterate `seq k := algBDRISIter σ Pt Hd fa fd ga gd Θtilde k` is jointly feasible, each
alternating sub-step `(seq (k + 1)).1 = optBdRisMatrix hr U V (optBdRisPhase σ Hd fa gd
(seq k).2) Qrot` and `(seq (k + 1)).2` globally maximizes `mimoAchievableRate` over
`bdRisFeasibleSet (Fin M)` and `txCovarianceSet nT Pt` respectively, and the achievable rate
sequence is monotone nondecreasing and converges to a finite limit `R_lim`. -/
theorem alg1_svd_bdris_converges {nR nT : Type*} {M : ℕ} [Fintype nR] [Fintype nT]
    [DecidableEq nR] [DecidableEq nT] [Nonempty nT] (hr : 2 ≤ M) {σ Pt : ℝ}
    (hσ : 0 < σ) (hPt : 0 ≤ Pt)
    (Hd : Matrix nR nT ℂ) (fa : nR → ℂ) (fd ga : Fin M → ℂ) (gd : nT → ℂ)
    {U V : Matrix.unitaryGroup (Fin M) ℂ} {σsv : Fin M → ℝ}
    (hσsv : ∀ i, 0 ≤ σsv i) (hσsv_anti : Antitone σsv)
    (hSVD : Matrix.symmOuterProduct fd ga = (U : Matrix (Fin M) (Fin M) ℂ) *
      Matrix.diagonal (fun i ↦ (σsv i : ℂ)) * (V : Matrix (Fin M) (Fin M) ℂ)ᴴ)
    (hrank : (Matrix.symmOuterProduct fd ga).rank = 2)
    (Qrot : Matrix.unitaryGroup (Fin (M - 2)) ℂ) :
    let Θtilde := optBdRisMatrix hr U V 0 Qrot
    let seq := algBDRISIter σ Pt Hd fa fd ga gd Θtilde
    let rate : ℕ → ℝ := fun k ↦ mimoAchievableRate σ (mimoEquivalentChannel Hd
      (pureLoSBackwardChannel fa fd) (seq k).1 (pureLoSForwardChannel gd ga)) (seq k).2
    (∀ k, (seq k).1 ∈ bdRisFeasibleSet (Fin M) ∧ (seq k).2 ∈ txCovarianceSet nT Pt) ∧
      (∀ k, (seq (k + 1)).1 = optBdRisMatrix hr U V (optBdRisPhase σ Hd fa gd (seq k).2) Qrot ∧
        (∀ Θ ∈ bdRisFeasibleSet (Fin M),
          mimoAchievableRate σ (mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd) Θ
            (pureLoSForwardChannel gd ga)) (seq k).2 ≤
          mimoAchievableRate σ (mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd)
            (seq (k + 1)).1 (pureLoSForwardChannel gd ga)) (seq k).2) ∧
        (∀ Rxx ∈ txCovarianceSet nT Pt,
          mimoAchievableRate σ (mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd)
            (seq (k + 1)).1 (pureLoSForwardChannel gd ga)) Rxx ≤
          mimoAchievableRate σ (mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd)
            (seq (k + 1)).1 (pureLoSForwardChannel gd ga)) (seq (k + 1)).2)) ∧
      Monotone rate ∧
      ∃ R_lim : ℝ, (∀ k, rate k ≤ R_lim) ∧ Filter.Tendsto rate Filter.atTop (𝓝 R_lim) := by
  intro Θtilde seq rate
  obtain ⟨hm, hdot0⟩ :=
    Matrix.svd_nullspace_extension_dotProduct_mulVec_eq hr fd ga hσsv hσsv_anti hSVD hrank Qrot
  have hΘtilde_eq : Θtilde =
      Matrix.subColsLeft hr (U : Matrix (Fin M) (Fin M) ℂ) *
          (Matrix.subColsLeft hr (V : Matrix (Fin M) (Fin M) ℂ))ᴴ +
        (Matrix.subColsRight hr (V : Matrix (Fin M) (Fin M) ℂ)).map star *
          (Qrot : Matrix (Fin (M - 2)) (Fin (M - 2)) ℂ).map star *
          (Qrot : Matrix (Fin (M - 2)) (Fin (M - 2)) ℂ)ᴴ *
          (Matrix.subColsRight hr (V : Matrix (Fin M) (Fin M) ℂ))ᴴ := by
    simp [Θtilde, optBdRisMatrix_def]
  have hΘtilde_feas : Θtilde ∈ bdRisFeasibleSet (Fin M) := by
    rwa [hΘtilde_eq, bdRisFeasibleSet_def]
  have hΘtilde_dot :
      star fd ⬝ᵥ (Θtilde *ᵥ ga) = ((‖WithLp.toLp 2 fd‖ * ‖WithLp.toLp 2 ga‖ : ℝ) : ℂ) := by
    rwa [hΘtilde_eq]
  obtain ⟨hfeas, hmono, hconv⟩ := algBDRISIter_feasible_and_converges hσ hPt Hd fa fd ga gd
    hΘtilde_feas (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hΘtilde_dot
  refine ⟨hfeas, fun k ↦ ?_, hmono, hconv⟩
  have hstep1 : (seq (k + 1)).1 =
      Complex.exp (Complex.I * optBdRisPhase σ Hd fa gd (seq k).2) • Θtilde := rfl
  have hstep1' : (seq (k + 1)).1 =
      optBdRisMatrix hr U V (optBdRisPhase σ Hd fa gd (seq k).2) Qrot := by
    rw [hstep1, hΘtilde_eq, optBdRisMatrix_def]
  have hstep2 : (seq (k + 1)).2 = waterfillingCovariance σ (mimoEquivalentChannel Hd
      (pureLoSBackwardChannel fa fd) (seq (k + 1)).1 (pureLoSForwardChannel gd ga)) Pt := rfl
  have hopt_bd := (prop2_optimal_bdris_rate hr hσ Hd fa fd ga gd (hfeas k).2.1
    hσsv hσsv_anti hSVD hrank Qrot).2.1
  have hopt_wf := (waterfillingCovariance_optimal hσ (mimoEquivalentChannel Hd
    (pureLoSBackwardChannel fa fd) (seq (k + 1)).1 (pureLoSForwardChannel gd ga)) hPt).2
  exact ⟨hstep1', fun Θ hΘ ↦ hstep1' ▸ hopt_bd Θ hΘ, fun Rxx hRxx ↦ hstep2 ▸ hopt_wf Rxx hRxx⟩
end Algorithm1Concrete

section SourceErrataWitnesses
/-- **Collinear pure-LoS ULA counterexample (`rank(T) = 1`)**: for valid
broadside ULA steering vectors `fd = ga = ulaSteeringVector 4 0`, both vectors have unit norm,
`T = symmOuterProduct fd ga` has rank `1` (not `2`), and there exists an explicit ordered SVD
`T = U * diag(σsv) * Vᴴ` for which the literal closed-form formula
`Θ_literal = optBdRisMatrix (by decide : 2 ≤ 4) U V 0 1` is non-symmetric
(`Θ_literalᵀ ≠ Θ_literal`, so `Θ_literal ∉ bdRisFeasibleSet (Fin 4)`), whereas
`prop2_optimal_bdris_takagi` produces a feasible optimal `Θopt ∈ bdRisFeasibleSet (Fin 4)`. -/
theorem errata_collinear_ula_rank_one_svd_fails :
    let fd : Fin 4 → ℂ := ulaSteeringVector 4 0; let ga : Fin 4 → ℂ := ulaSteeringVector 4 0
    let hr : 2 ≤ 4 := by decide
    ‖WithLp.toLp 2 fd‖ = 1 ∧ ‖WithLp.toLp 2 ga‖ = 1 ∧
      (Matrix.symmOuterProduct fd ga).rank = 1 ∧
      (∃ (U V : Matrix.unitaryGroup (Fin 4) ℂ) (σsv : Fin 4 → ℝ),
        (∀ i, 0 ≤ σsv i) ∧ Antitone σsv ∧
        Matrix.symmOuterProduct fd ga = (U : Matrix (Fin 4) (Fin 4) ℂ) *
          Matrix.diagonal (fun i ↦ (σsv i : ℂ)) * (V : Matrix (Fin 4) (Fin 4) ℂ)ᴴ ∧
        let Θ_literal := optBdRisMatrix hr U V 0 1
        Θ_literalᵀ ≠ Θ_literal ∧ Θ_literal ∉ bdRisFeasibleSet (Fin 4)) ∧
      ∃ Θopt ∈ bdRisFeasibleSet (Fin 4),
        ∀ Θ ∈ bdRisFeasibleSet (Fin 4),
          mimoAchievableRate 1 (mimoEquivalentChannel (1 : Matrix (Fin 2) (Fin 2) ℂ)
              (pureLoSBackwardChannel (![1, 0] : Fin 2 → ℂ) fd) Θ
              (pureLoSForwardChannel (![1, 0] : Fin 2 → ℂ) ga)) 1 ≤
            mimoAchievableRate 1 (mimoEquivalentChannel (1 : Matrix (Fin 2) (Fin 2) ℂ)
              (pureLoSBackwardChannel (![1, 0] : Fin 2 → ℂ) fd) Θopt
              (pureLoSForwardChannel (![1, 0] : Fin 2 → ℂ) ga)) 1 := by
  intro fd ga hr
  have hnorm_fd : ‖WithLp.toLp 2 fd‖ = 1 := norm_ulaSteeringVector (by decide) 0
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hfd_val : ∀ k : Fin 4, fd k = ((1 / 2 : ℝ) : ℂ) := fun k ↦ by
    simp [fd, ulaSteeringVector_apply, hsqrt4]
  have hT_val : ∀ i j : Fin 4, Matrix.symmOuterProduct fd ga i j = ((1 / 2 : ℝ) : ℂ) := by
    intro i j
    change fd i * star (fd j) + fd j * star (fd i) = ((1 / 2 : ℝ) : ℂ)
    rw [hfd_val i, hfd_val j]; norm_num
  have hrank_le : (Matrix.symmOuterProduct fd ga).rank ≤ 1 := by
    rw [Matrix.rank_eq_finrank_span_cols]
    have hle : Submodule.span ℂ (Set.range (Matrix.symmOuterProduct fd ga).col) ≤
        Submodule.span ℂ {fun _ : Fin 4 ↦ (1 : ℂ)} := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      have hcol : (Matrix.symmOuterProduct fd ga).col j =
          ((1 / 2 : ℝ) : ℂ) • (fun _ : Fin 4 ↦ (1 : ℂ)) := by
        ext i; rw [Matrix.col_apply, hT_val]; simp
      rw [hcol]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    exact (Submodule.finrank_mono hle).trans ((finrank_span_le_card _).trans (by simp))
  have hrank_ge : 1 ≤ (Matrix.symmOuterProduct fd ga).rank := by
    let S := (Matrix.symmOuterProduct fd ga).submatrix
      (![0] : Fin 1 → Fin 4) (![0] : Fin 1 → Fin 4)
    have hdet : S.det ≠ 0 := by
      rw [Matrix.det_fin_one]; change Matrix.symmOuterProduct fd ga 0 0 ≠ 0; rw [hT_val]; norm_num
    have hrank_sub : S.rank = 1 := by
      simpa using Matrix.rank_of_isUnit S ((Matrix.isUnit_iff_isUnit_det S).mpr hdet.isUnit)
    exact hrank_sub ▸ Matrix.rank_submatrix_le _ _ _
  have hrank : (Matrix.symmOuterProduct fd ga).rank = 1 := le_antisymm hrank_le hrank_ge
  let c : ℂ := ((1 / 2 : ℝ) : ℂ)
  let U_mat : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of ![![c, c, c, c], ![c, -c, c, -c], ![c, c, -c, -c], ![c, -c, -c, c]]
  let V_mat : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of ![![c, c, c, c], ![c, c, -c, -c], ![c, -c, c, -c], ![c, -c, -c, c]]
  have hU_unit : U_mat ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U_mat, c, Matrix.mul_apply, Fin.sum_univ_four, map_ofNat] <;> norm_num
  have hV_unit : V_mat ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [V_mat, c, Matrix.mul_apply, Fin.sum_univ_four, map_ofNat] <;> norm_num
  let U : Matrix.unitaryGroup (Fin 4) ℂ := ⟨U_mat, hU_unit⟩
  let V : Matrix.unitaryGroup (Fin 4) ℂ := ⟨V_mat, hV_unit⟩
  let σsv : Fin 4 → ℝ := ![2, 0, 0, 0]
  have hσsv_nn : ∀ i, 0 ≤ σsv i := fun i ↦ by fin_cases i <;> norm_num [σsv]
  have hσsv_anti : Antitone σsv := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [σsv]
  have hSVD : Matrix.symmOuterProduct fd ga =
      U_mat * Matrix.diagonal (fun i ↦ (σsv i : ℂ)) * V_matᴴ := by
    ext i j; rw [hT_val i j, Matrix.mul_apply, Fin.sum_univ_four]
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j <;> simp [U_mat, V_mat, σsv, c]
  have h_nonsymm : (optBdRisMatrix hr U V 0 1)ᵀ ≠ optBdRisMatrix hr U V 0 1 := by
    intro hsymm; have h01 := congrFun (congrFun hsymm 0) 1; revert h01
    simp [optBdRisMatrix_def, Matrix.subColsLeft_def, Matrix.subColsRight_def, U, V, U_mat,
      V_mat, c, Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨Θopt, hΘopt_mem, hΘopt_max, _⟩ := prop2_optimal_bdris_takagi zero_lt_one
    (1 : Matrix (Fin 2) (Fin 2) ℂ) (![1, 0] : Fin 2 → ℂ) fd ga (![1, 0] : Fin 2 → ℂ)
    Matrix.PosSemidef.one
  exact ⟨hnorm_fd, hnorm_fd, hrank, ⟨U, V, σsv, hσsv_nn, hσsv_anti, hSVD, h_nonsymm,
    fun hmem ↦ h_nonsymm ((mem_bdRisFeasibleSet_iff _).mp hmem).1⟩, ⟨Θopt, hΘopt_mem, hΘopt_max⟩⟩
/-- **Rank-deficient covariance counterexample (`Z = 0`)**:
on a full-rank `2 × 2` direct link `Hd = 1` with nonzero single-stream PSD transmit covariance
`Rxx = diag(1, 0)` and nonzero vectors `fa = ![1, 0]`, `gd = ![0, 1]`, the absorbed vector
`absorpTxVec 1 gd Rxx` vanishes and `rankOneZ (absorpMatrix 1 Hd Rxx) fa (absorpTxVec 1 gd Rxx)
= 0` (`¬ 0 < Z`), while `0 ≤ Z` and closed-form BD-RIS rate optimality remain valid. -/
theorem errata_prop2_zero_vector_Z_eq_zero :
    let Hd : Matrix (Fin 2) (Fin 2) ℂ := 1
    let Rxx : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
    let fa : Fin 2 → ℂ := ![1, 0]; let gd : Fin 2 → ℂ := ![0, 1]
    let A := absorpMatrix 1 Hd Rxx; let g := absorpTxVec 1 gd Rxx
    Hd.rank = 2 ∧ Rxx.PosSemidef ∧ Rxx ≠ 0 ∧ fa ≠ 0 ∧ gd ≠ 0 ∧
      g = 0 ∧ rankOneZ A fa g = 0 ∧ ¬ 0 < rankOneZ A fa g ∧ 0 ≤ rankOneZ A fa g ∧
      ∀ fd ga : Fin 4 → ℂ,
        ∃ Θopt ∈ bdRisFeasibleSet (Fin 4),
          let Hopt := mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd) Θopt
            (pureLoSForwardChannel gd ga)
          (∀ Θ ∈ bdRisFeasibleSet (Fin 4),
            mimoAchievableRate 1 (mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd) Θ
              (pureLoSForwardChannel gd ga)) Rxx ≤ mimoAchievableRate 1 Hopt Rxx) ∧
          mimoAchievableRate 1 Hopt Rxx - mimoAchievableRate 1 Hd Rxx =
            Real.log (1 + optBdRisGainUpperBound 1 Hd fa fd ga gd Rxx) := by
  intro Hd Rxx fa gd A g
  have hHd_rank : Hd.rank = 2 := by simp [Hd]
  have hRxx_sq : Rxxᴴ * Rxx = Rxx := by ext i j; fin_cases i <;> fin_cases j <;> simp [Rxx]
  have hRxx_psd : Rxx.PosSemidef := hRxx_sq ▸ Matrix.posSemidef_conjTranspose_mul_self Rxx
  have hRxx_idem : Rxx * Rxx = Rxx := by ext i j; fin_cases i <;> fin_cases j <;> simp [Rxx]
  have hRxx_ne : Rxx ≠ 0 := fun h ↦ by simpa [Rxx] using congrFun (congrFun h 0) 0
  have hfa_ne : fa ≠ 0 := fun h ↦ by simpa [fa] using congrFun h 0
  have hgd_ne : gd ≠ 0 := fun h ↦ by simpa [gd] using congrFun h 1
  have hsqrt : CFC.sqrt Rxx = Rxx :=
    CFC.sqrt_unique (a := Rxx) hRxx_idem (Matrix.PosSemidef.nonneg hRxx_psd)
  have hg_zero : g = 0 := by
    ext i; fin_cases i <;> simp [g, absorpTxVec_def, hsqrt, Rxx, gd, Matrix.mulVec_diagonal]
  have hZ_zero : rankOneZ A fa g = 0 := by
    rw [hg_zero, rankOneZ_def, rankOneGamma3_def, rankOneGamma2_def]; simp
  exact ⟨hHd_rank, hRxx_psd, hRxx_ne, hfa_ne, hgd_ne, hg_zero, hZ_zero, by linarith, by linarith,
    fun fd ga ↦ prop2_optimal_bdris_takagi zero_lt_one Hd fa fd ga gd hRxx_psd⟩
end SourceErrataWitnesses

end Papers.arxiv_2504_07647
