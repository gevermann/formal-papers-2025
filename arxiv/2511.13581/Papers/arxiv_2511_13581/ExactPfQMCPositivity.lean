module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Detlef Lehmann, "Thermodynamics of the
   Fermi-Hubbard Model through Stochastic Calculus and Girsanov Transformation",
   arXiv:2511.13581 (v1), https://arxiv.org/abs/2511.13581v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13581.ExactPfQMCSymmetries
public import Papers.arxiv_2511_13581.FockSpinFactorization
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Exact PfQMC Partition Positivity and Strict Integral Positivity

Establishes reality and sign-free nonnegativity of the exact Pfaffian QMC partition weight $Z_k$
in the sign-free Hubbard regimes (`w₁ = 1` attractive, `w₁ = 1` half-filling bipartite for arbitrary
$u$, and `w₂ = 1` half-filling bipartite for repulsive $u \ge 0$), together with integrability and
strict positivity of the partition integral $0 < \int \mathrm{Re}(Z_k) \, dP_k$ for all $k$.
-/

public section
noncomputable section

namespace Papers.arxiv_2511_13581

open Filter Topology MeasureTheory ProbabilityTheory Matrix
open scoped Matrix

local notation:max "CMat " Γ:arg => Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ
local notation:max "RMat " Γ:arg => Matrix (SpinSite Γ) (SpinSite Γ) ℝ

section ImportedDefAPI

private lemma hubbardMatrixList_eq {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (ε : Matrix Γ Γ ℝ)
    (μ r s : ℝ) (sqrtU ν₁ ν₂ ν₃ : ℂ) (ε₁ ε₂ ε₃ dt : ℝ) {k : ℕ} (ω : HubbardPathNoise Γ k) :
    hubbardMatrixList ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt ω =
      (List.finRange k).flatMap fun ℓ ↦
        hubbardStepList ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt (ω ℓ) := rfl

private lemma hubbardStepList_eq {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (ε : Matrix Γ Γ ℝ)
    (μ r s : ℝ) (sqrtU ν₁ ν₂ ν₃ : ℂ) (ε₁ ε₂ ε₃ dt : ℝ) (step : HubbardStepNoise Γ) :
    hubbardStepList ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt step =
      [Complex.I • ((dt : ℂ) • h0Matrix ε μ r s),
       Complex.I • dh1Mat sqrtU ν₁ ε₁ dt step.1,
       Complex.I • dh2Mat sqrtU ν₂ ε₂ dt step.2.1,
       Complex.I • dh3Mat sqrtU ν₃ ε₃ dt step.2.2] := rfl

private lemma fockEvolution_eq {Γ : Type*} [Fintype Γ] [LinearOrder Γ] (hs : List (CMat Γ)) :
    fockEvolution hs = (hs.map fun h ↦ NormedSpace.exp (-majoranaQuadRaw h)).prod := rfl

private lemma hubbardFockEvolution_eq {Γ : Type*} [Fintype Γ] [LinearOrder Γ] (ε : Matrix Γ Γ ℝ)
    (μ r s : ℝ) (sqrtU ν₁ ν₂ ν₃ : ℂ) (ε₁ ε₂ ε₃ dt : ℝ) {k : ℕ} (ω : HubbardPathNoise Γ k) :
    hubbardFockEvolution ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt ω =
      fockEvolution (hubbardMatrixList ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt ω) := rfl

private lemma hubbardPartitionWeight_eq {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s : ℝ) (sqrtU ν₁ ν₂ ν₃ : ℂ) (ε₁ ε₂ ε₃ dt : ℝ) {k : ℕ}
    (ω : HubbardPathNoise Γ k) :
    hubbardPartitionWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt ω =
      Matrix.trace (hubbardFockEvolution ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt ω) := rfl

private lemma dh1Mat_eq' {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (sqrtU ν₁ : ℂ) (ε₁ dt : ℝ)
    (φ : Γ → ℝ) :
    dh1Mat sqrtU ν₁ ε₁ dt φ =
      ∑ j : Γ, (sqrtU * ((Real.sqrt dt : ℝ) : ℂ) * (φ j : ℂ)) • chanD ν₁ (ε₁ : ℂ) j := rfl

private lemma dh2Mat_eq' {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (sqrtU ν₂ : ℂ) (ε₂ dt : ℝ)
    (ξ : Γ → ℝ) :
    dh2Mat sqrtU ν₂ ε₂ dt ξ =
      ∑ j : Γ, (sqrtU * ((Real.sqrt dt : ℝ) : ℂ) * (ξ j : ℂ)) • chanE ν₂ (ε₂ : ℂ) j := rfl

private lemma dh3Mat_eq' {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (sqrtU ν₃ : ℂ) (ε₃ dt : ℝ)
    (θ : Γ → ℝ) :
    dh3Mat sqrtU ν₃ ε₃ dt θ =
      ∑ j : Γ, (sqrtU * ((Real.sqrt dt : ℝ) : ℂ) * (θ j : ℂ)) • chanF ν₃ (ε₃ : ℂ) j := rfl

private lemma dh1Mat_zero' {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (sqrtU : ℂ) (ε₁ dt : ℝ) (φ : Γ → ℝ) : dh1Mat sqrtU 0 ε₁ dt φ = 0 := by
  rw [dh1Mat_eq']; refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [chanD_def]; simp

private lemma dh2Mat_zero' {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (sqrtU : ℂ) (ε₂ dt : ℝ) (ξ : Γ → ℝ) : dh2Mat sqrtU 0 ε₂ dt ξ = 0 := by
  rw [dh2Mat_eq']; refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [chanE_def]; simp

private lemma dh3Mat_zero' {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (sqrtU : ℂ) (ε₃ dt : ℝ) (θ : Γ → ℝ) : dh3Mat sqrtU 0 ε₃ dt θ = 0 := by
  rw [dh3Mat_eq']; refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [chanF_def]; simp

private lemma hubbardH_zero_int {Γ : Type*} [Fintype Γ] [LinearOrder Γ] (ε : Matrix Γ Γ ℝ) :
    hubbardH (Γ := Γ) ε 0 0 0 0 = hubbardH0 ε 0 0 0 := by
  have hint0 : hubbardInt (Γ := Γ) 0 = 0 := by rw [hubbardInt_eq_majorana]; simp
  change hubbardH0 ε 0 0 0 + hubbardInt 0 = hubbardH0 ε 0 0 0
  rw [hint0, add_zero]

private lemma hubbardH0_zero_rs_eq' {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (ε : Matrix Γ Γ ℝ) (μ : ℝ) :
    hubbardH0 (Γ := Γ) ε μ 0 0 = (Complex.I / 2) • ∑ i : Γ, ∑ j : Γ,
      ((ε i j - μ * (if i = j then 1 else 0) : ℝ) : ℂ) •
        (majoranaA (.up, i) * majoranaB (.up, j) +
          majoranaA (.down, i) * majoranaB (.down, j)) := by
  change (Complex.I / 2) • ((∑ i : Γ, ∑ j : Γ,
      ((ε i j - μ * (if i = j then 1 else 0) : ℝ) : ℂ) •
        (majoranaA (.up, i) * majoranaB (.up, j) +
          majoranaA (.down, i) * majoranaB (.down, j))) +
    ((0 - 0 : ℝ) : ℂ) • _ + ((0 + 0 : ℝ) : ℂ) • _) = _
  simp

private lemma spinUpFock_zero {Γ : Type*} [DecidableEq Γ] :
    spinUpFock (0 : Matrix (Finset Γ) (Finset Γ) ℂ) = 0 := by
  rw [← zero_smul ℂ (1 : Matrix (Finset Γ) (Finset Γ) ℂ), spinUpFock_smul, zero_smul]

private lemma spinDownFock_zero {Γ : Type*} [DecidableEq Γ] :
    spinDownFock (0 : Matrix (Finset Γ) (Finset Γ) ℂ) = 0 := by
  rw [← zero_smul ℂ (1 : Matrix (Finset Γ) (Finset Γ) ℂ), spinDownFock_smul, zero_smul]

private lemma createOp_eq' {Γ : Type*} [DecidableEq Γ] (p : SpinSite Γ) (x : FockSpace Γ) :
    createOp p x = ExteriorAlgebra.ι ℂ (Pi.single p (1 : ℂ)) * x := rfl

private lemma createMat_eq' {Γ : Type*} [Fintype Γ] [LinearOrder Γ] (p : SpinSite Γ) :
    createMat p = LinearMap.toMatrixAlgEquiv (fockBasis Γ) (createOp p) := rfl

private lemma fockBasis_eq' {Γ : Type*} [Fintype Γ] [LinearOrder Γ] (s : Finset (SpinSite Γ)) :
    fockBasis Γ s =
      (Module.Basis.ExteriorAlgebra (singleParticleBasis Γ)).reindex
        (finsetLexEquiv Γ) s := rfl

private lemma singleParticleBasis_eq' {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (x : Lex (SpinSite Γ)) :
    singleParticleBasis Γ x = Pi.single (ofLex x) (1 : ℂ) := by
  ext y
  change ((Pi.basisFun ℂ (SpinSite Γ)).reindex toLex) x y = _
  rw [Module.Basis.reindex_apply, Pi.basisFun_apply]
  simp [Pi.single_apply]

private lemma majoranaA_eq' {Γ : Type*} [Fintype Γ] [LinearOrder Γ] (p : SpinSite Γ) :
    majoranaA p = annihilMat p + createMat p := rfl

private lemma majoranaB_eq' {Γ : Type*} [Fintype Γ] [LinearOrder Γ] (p : SpinSite Γ) :
    majoranaB p = (-Complex.I) • (annihilMat p - createMat p) := rfl

private lemma hsSiteOp2_eq' {Γ : Type*} [Fintype Γ] [LinearOrder Γ] (ε₂ : ℝ) (j : Γ) :
    hsSiteOp2 (Γ := Γ) ε₂ j = majoranaA (.up, j) * majoranaB (.down, j) +
      (ε₂ : ℂ) • (majoranaA (.down, j) * majoranaB (.up, j)) := rfl

private lemma hubbardQMCMeasure_def' (Γ : Type*) [Fintype Γ] (k : ℕ) :
    hubbardQMCMeasure Γ k = Measure.pi fun _ : Fin k ↦ hubbardStepMeasure Γ := rfl

end ImportedDefAPI

section UnusedSignInvariance

/-- When $\nu_1 = 0$, the PfQMC matrix list, thermodynamic evolution, partition weight, and
correlation weight are independent of $\varepsilon_1$. -/
theorem hubbardMatrixList_indep_eps1 {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s : ℝ) (sqrtU ν₂ ν₃ : ℂ) (ε₁ ε₁' ε₂ ε₃ dt : ℝ) {k : ℕ}
    (ω : HubbardPathNoise Γ k) :
    hubbardMatrixList ε μ r s sqrtU 0 ν₂ ν₃ ε₁ ε₂ ε₃ dt ω =
      hubbardMatrixList ε μ r s sqrtU 0 ν₂ ν₃ ε₁' ε₂ ε₃ dt ω := by
  simp only [hubbardMatrixList_eq]
  refine List.flatMap_congr fun ℓ _ ↦ ?_
  simp only [hubbardStepList_eq, dh1Mat_zero']

/-- When $\nu_3 = 0$, the PfQMC matrix list is independent of $\varepsilon_3$. -/
theorem hubbardMatrixList_indep_eps3 {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s : ℝ) (sqrtU ν₁ ν₂ : ℂ) (ε₁ ε₂ ε₃ ε₃' dt : ℝ) {k : ℕ}
    (ω : HubbardPathNoise Γ k) :
    hubbardMatrixList ε μ r s sqrtU ν₁ ν₂ 0 ε₁ ε₂ ε₃ dt ω =
      hubbardMatrixList ε μ r s sqrtU ν₁ ν₂ 0 ε₁ ε₂ ε₃' dt ω := by
  simp only [hubbardMatrixList_eq]
  refine List.flatMap_congr fun ℓ _ ↦ ?_
  simp only [hubbardStepList_eq, dh3Mat_zero']

/-- When $\nu_1 = 0$, `hubbardPartitionWeight` is independent of $\varepsilon_1$. -/
theorem hubbardPartitionWeight_indep_eps1 {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s : ℝ) (sqrtU ν₂ ν₃ : ℂ) (ε₁ ε₁' ε₂ ε₃ dt : ℝ) {k : ℕ}
    (ω : HubbardPathNoise Γ k) :
    hubbardPartitionWeight ε μ r s sqrtU 0 ν₂ ν₃ ε₁ ε₂ ε₃ dt ω =
      hubbardPartitionWeight ε μ r s sqrtU 0 ν₂ ν₃ ε₁' ε₂ ε₃ dt ω := by
  rw [hubbardPartitionWeight_eq, hubbardPartitionWeight_eq, hubbardFockEvolution_eq,
    hubbardFockEvolution_eq, hubbardMatrixList_indep_eps1 ε μ r s sqrtU ν₂ ν₃ ε₁ ε₁' ε₂ ε₃ dt ω]

/-- When $\nu_3 = 0$, `hubbardPartitionWeight` is independent of $\varepsilon_3$. -/
theorem hubbardPartitionWeight_indep_eps3 {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s : ℝ) (sqrtU ν₁ ν₂ : ℂ) (ε₁ ε₂ ε₃ ε₃' dt : ℝ) {k : ℕ}
    (ω : HubbardPathNoise Γ k) :
    hubbardPartitionWeight ε μ r s sqrtU ν₁ ν₂ 0 ε₁ ε₂ ε₃ dt ω =
      hubbardPartitionWeight ε μ r s sqrtU ν₁ ν₂ 0 ε₁ ε₂ ε₃' dt ω := by
  rw [hubbardPartitionWeight_eq, hubbardPartitionWeight_eq, hubbardFockEvolution_eq,
    hubbardFockEvolution_eq, hubbardMatrixList_indep_eps3 ε μ r s sqrtU ν₁ ν₂ ε₁ ε₂ ε₃ ε₃' dt ω]

/-- When $\nu_1 = 0$, `hubbardCorrWeight` is independent of $\varepsilon_1$. -/
theorem hubbardCorrWeight_indep_eps1 {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s : ℝ) (sqrtU ν₂ ν₃ : ℂ) (ε₁ ε₁' ε₂ ε₃ dt : ℝ) {k : ℕ}
    (ω : HubbardPathNoise Γ k) :
    hubbardCorrWeight ε μ r s sqrtU 0 ν₂ ν₃ ε₁ ε₂ ε₃ dt ω =
      hubbardCorrWeight ε μ r s sqrtU 0 ν₂ ν₃ ε₁' ε₂ ε₃ dt ω := by
  change (2 : ℂ) • (1 + thermoEvolution (hubbardMatrixList ε μ r s sqrtU 0 ν₂ ν₃ ε₁ ε₂ ε₃ dt ω))⁻¹ -
      1 =
    (2 : ℂ) • (1 + thermoEvolution (hubbardMatrixList ε μ r s sqrtU 0 ν₂ ν₃ ε₁' ε₂ ε₃ dt ω))⁻¹ - 1
  rw [hubbardMatrixList_indep_eps1 ε μ r s sqrtU ν₂ ν₃ ε₁ ε₁' ε₂ ε₃ dt ω]

/-- When $\nu_3 = 0$, `hubbardCorrWeight` is independent of $\varepsilon_3$. -/
theorem hubbardCorrWeight_indep_eps3 {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s : ℝ) (sqrtU ν₁ ν₂ : ℂ) (ε₁ ε₂ ε₃ ε₃' dt : ℝ) {k : ℕ}
    (ω : HubbardPathNoise Γ k) :
    hubbardCorrWeight ε μ r s sqrtU ν₁ ν₂ 0 ε₁ ε₂ ε₃ dt ω =
      hubbardCorrWeight ε μ r s sqrtU ν₁ ν₂ 0 ε₁ ε₂ ε₃' dt ω := by
  change (2 : ℂ) • (1 + thermoEvolution (hubbardMatrixList ε μ r s sqrtU ν₁ ν₂ 0 ε₁ ε₂ ε₃ dt ω))⁻¹ -
      1 =
    (2 : ℂ) • (1 + thermoEvolution (hubbardMatrixList ε μ r s sqrtU ν₁ ν₂ 0 ε₁ ε₂ ε₃' dt ω))⁻¹ - 1
  rw [hubbardMatrixList_indep_eps3 ε μ r s sqrtU ν₁ ν₂ ε₁ ε₂ ε₃ ε₃' dt ω]

end UnusedSignInvariance

section TracePositivity

private lemma majoranaQuad_sum_smul {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (s : Finset Γ) (c : Γ → ℂ) (M : Γ → CMat Γ) :
    majoranaQuad (∑ j ∈ s, c j • M j) = ∑ j ∈ s, c j • majoranaQuad (M j) := by
  induction s using Finset.induction with
  | empty => simp [majoranaQuad_eq_majoranaQuadRaw, majoranaQuadRaw_zero]
  | insert j s hjs ih =>
    rw [Finset.sum_insert hjs, Finset.sum_insert hjs, majoranaQuad_eq_majoranaQuadRaw,
      smul_add, majoranaQuadRaw_add, ← majoranaQuad_eq_majoranaQuadRaw,
      ← majoranaQuad_eq_majoranaQuadRaw, ih, majoranaQuad_eq_majoranaQuadRaw, smul_comm,
      majoranaQuadRaw_smul, ← majoranaQuad_eq_majoranaQuadRaw]

private lemma majoranaQuadRaw_neg_i_h0' {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s dt : ℝ) :
    -majoranaQuadRaw (Complex.I • ((dt : ℂ) • h0Matrix (Γ := Γ) ε μ r s)) =
      -(dt : ℂ) • hubbardH0 ε μ r s := by
  rw [smul_comm, majoranaQuadRaw_smul, ← majoranaQuad_eq_majoranaQuadRaw,
    ← hubbardH0_eq_majoranaQuad, neg_smul]

private lemma majoranaQuadRaw_neg_i_dh1' {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (sqrtU ν₁ : ℂ) (ε₁ dt : ℝ) (φ : Γ → ℝ) :
    -majoranaQuadRaw (Complex.I • dh1Mat sqrtU ν₁ ε₁ dt φ) =
      ∑ j : Γ, ((-(Complex.I * sqrtU * ((Real.sqrt dt : ℝ) : ℂ) * ν₁ / 2)) * (φ j : ℂ)) •
        hsSiteOp1 ε₁ j := by
  rw [← majoranaQuad_eq_majoranaQuadRaw, dh1Mat_eq', majoranaQuad_sum_smul,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [majoranaQuad_chanD_eq, smul_smul, ← neg_smul]; congr 1; ring

private lemma majoranaQuadRaw_neg_i_dh2' {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (sqrtU ν₂ : ℂ) (ε₂ dt : ℝ) (ξ : Γ → ℝ) :
    -majoranaQuadRaw (Complex.I • dh2Mat sqrtU ν₂ ε₂ dt ξ) =
      ∑ j : Γ, ((-(Complex.I * sqrtU * ((Real.sqrt dt : ℝ) : ℂ) * ν₂ / 2)) * (ξ j : ℂ)) •
        hsSiteOp2 ε₂ j := by
  rw [← majoranaQuad_eq_majoranaQuadRaw, dh2Mat_eq', majoranaQuad_sum_smul,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [majoranaQuad_chanE_eq, smul_smul, ← neg_smul]; congr 1; ring

private lemma shibaUnitary_conj_hubbardH0 {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ} (hε_off : P.IsOffMatrix ε) :
    shibaUnitary P * hubbardH0 ε 0 0 0 * (shibaUnitary P)⁻¹ = hubbardH0 ε 0 0 0 := by
  simpa only [hubbardH_zero_int, neg_zero] using shibaUnitary_conj_hubbardH P hε_off 0

private lemma fock_exp_list_conj_trace {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    {U Uinv : FockMat Γ} (h1 : U * Uinv = 1) (h2 : Uinv * U = 1) (l : List (FockMat Γ)) :
    Matrix.trace (l.map NormedSpace.exp).prod =
      Matrix.trace (l.map fun X ↦ NormedSpace.exp (U * X * Uinv)).prod := by
  have hunit : IsUnit U := IsUnit.of_mul_eq_one Uinv h1
  have hinv : U⁻¹ = Uinv := Matrix.inv_eq_right_inv h1
  have htr : Matrix.trace (l.map NormedSpace.exp).prod =
      Matrix.trace (U * (l.map NormedSpace.exp).prod * Uinv) := by
    rw [Matrix.trace_mul_comm (U * (l.map NormedSpace.exp).prod) Uinv, ← Matrix.mul_assoc, h2,
      Matrix.one_mul]
  rw [htr, fock_list_prod_conj U Uinv h1 h2, List.map_map]
  congr 2; refine List.map_congr_left fun X _ ↦ ?_
  have hexp := Matrix.exp_conj U X hunit
  rw [hinv] at hexp
  exact hexp.symm

private lemma fock_conj_smul {Γ : Type*} [Fintype Γ]
    (U Uinv : FockMat Γ) (c : ℂ) (X : FockMat Γ) :
    U * (c • X) * Uinv = c • (U * X * Uinv) := by
  simp only [Matrix.mul_smul, Matrix.smul_mul]

private lemma fock_conj_sum {Γ ι : Type*} [Fintype Γ]
    (U Uinv : FockMat Γ) (s : Finset ι) (f : ι → FockMat Γ) :
    U * (∑ j ∈ s, f j) * Uinv = ∑ j ∈ s, U * f j * Uinv := by
  simp only [Matrix.mul_sum, Matrix.sum_mul]

private lemma prod_im_zero_of_sign {u εu : ℝ} {sqrtU ν : ℂ} (hεu : εu ^ 2 = 1) (hu : u = εu * |u|)
    (hsu : sqrtU ^ 2 = (u : ℂ)) (hν : ν ^ 2 = (εu : ℂ)) :
    (sqrtU * ν).im = 0 := by
  refine complex_real_of_sq_nonneg (abs_nonneg u) ?_
  rw [mul_pow, hsu, hν]
  nth_rw 1 [hu]
  push_cast
  have hεc : (εu : ℂ) ^ 2 = 1 := by exact_mod_cast hεu
  linear_combination ((|u| : ℝ) : ℂ) * hεc

private lemma c_coupling_parts {sqrtU ν : ℂ} {dt : ℝ} (him : (sqrtU * ν).im = 0) :
    let c := -(Complex.I * sqrtU * ((Real.sqrt dt : ℝ) : ℂ) * ν / 2)
    (-Complex.I * c).im = 0 ∧ (Complex.I * (-1 : ℂ) * c).im = 0 ∧
      (Complex.I * (1 : ℂ) * c).im = 0 ∧
      (-Complex.I * c) = (Complex.I * (-1 : ℂ) * c) ∧ (Complex.I * c).im = 0 := by
  intro c
  have hc : -Complex.I * c = -(sqrtU * ν * ((Real.sqrt dt : ℝ) : ℂ) / 2) := by
    dsimp only [c]
    calc -Complex.I * -(Complex.I * sqrtU * ((Real.sqrt dt : ℝ) : ℂ) * ν / 2)
        = (Complex.I ^ 2) * (sqrtU * ν * ((Real.sqrt dt : ℝ) : ℂ) / 2) := by ring
      _ = -(sqrtU * ν * ((Real.sqrt dt : ℝ) : ℂ) / 2) := by rw [Complex.I_sq]; ring
  have him1 : (-Complex.I * c).im = 0 := by
    rw [hc, Complex.neg_im, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im,
      Complex.mul_im, him]
    simp
  have heq : Complex.I * (-1 : ℂ) * c = -Complex.I * c := by ring
  have hpos : Complex.I * (1 : ℂ) * c = -(-Complex.I * c) := by ring
  have hIc : Complex.I * c = -(-Complex.I * c) := by ring
  exact ⟨him1, by rw [heq, him1], by rw [hpos, Complex.neg_im, him1, neg_zero], heq.symm,
    by rw [hIc, Complex.neg_im, him1, neg_zero]⟩

private lemma sum_singleRealAB_im_zero {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (a : ℂ) (ha : a.im = 0) (φ : Γ → ℝ) :
    ∀ u v : Finset Γ, ((∑ j : Γ, (a * (φ j : ℂ)) • singleRealAB j j) u v).im = 0 := by
  intro u v
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.im_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hap : (a * (φ j : ℂ)).im = 0 := by simp [Complex.mul_im, ha]
  simp [Complex.mul_im, hap, singleRealAB_im_zero]

private lemma exp_map_star_local {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    (NormedSpace.exp M).map star = NormedSpace.exp (M.map star) := by
  have hmap : ∀ N : Matrix ι ι ℂ, N.map star = (Nᵀ)ᴴ := fun N ↦ by ext i j; simp
  rw [hmap (NormedSpace.exp M), ← Matrix.exp_transpose, ← Matrix.exp_conjTranspose, ← hmap M]

private lemma real_mat_list_trace_im_zero {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ l : List (Matrix ι ι ℂ), (∀ M ∈ l, ∀ u v, (M u v).im = 0) →
      (Matrix.trace (l.map NormedSpace.exp).prod).im = 0 := by
  have hexp : ∀ M : Matrix ι ι ℂ,
      (∀ u v, (M u v).im = 0) → ∀ u v, ((NormedSpace.exp M) u v).im = 0 := fun M hM u v ↦ by
    have hst : M.map star = M := by ext a b; exact Complex.conj_eq_iff_im.mpr (hM a b)
    have hexp_star : (NormedSpace.exp M).map star = NormedSpace.exp M := by
      rw [exp_map_star_local, hst]
    exact Complex.conj_eq_iff_im.mp (congr_fun (congr_fun hexp_star u) v)
  have hprod : ∀ xs : List (Matrix ι ι ℂ),
      (∀ X ∈ xs, ∀ u v, (X u v).im = 0) → ∀ u v, (xs.prod u v).im = 0 := fun xs hxs ↦ by
    induction xs with
    | nil => intro u v; by_cases huv : u = v <;> simp [huv]
    | cons X t ih =>
      intro u v
      simp only [List.prod_cons, Matrix.mul_apply, Complex.im_sum]
      exact Finset.sum_eq_zero fun w _ ↦ by
        simp [Complex.mul_im, hxs X (List.mem_cons_self ..) u w,
          ih (fun Y hY ↦ hxs Y (List.mem_cons_of_mem X hY)) w v]
  intro l hl
  have him : ∀ u v, ((l.map NormedSpace.exp).prod u v).im = 0 := hprod _ fun Y hY ↦ by
    rcases List.mem_map.mp hY with ⟨M, hM, rfl⟩; exact hexp M (hl M hM)
  simp [Matrix.trace, him]

private lemma spinSplit_exp_list_trace_im_zero {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (pairs : List (Matrix (Finset Γ) (Finset Γ) ℂ × Matrix (Finset Γ) (Finset Γ) ℂ))
    (h1 : ∀ p ∈ pairs, ∀ u v, (p.1 u v).im = 0)
    (h2 : ∀ p ∈ pairs, ∀ u v, (p.2 u v).im = 0) :
    (Matrix.trace (pairs.map
      fun (p : Matrix (Finset Γ) (Finset Γ) ℂ × Matrix (Finset Γ) (Finset Γ) ℂ) ↦
        NormedSpace.exp (spinUpFock p.1 + spinDownFock p.2)).prod).im = 0 := by
  have hprod : (pairs.map
      fun (p : Matrix (Finset Γ) (Finset Γ) ℂ × Matrix (Finset Γ) (Finset Γ) ℂ) ↦
        NormedSpace.exp (spinUpFock p.1 + spinDownFock p.2)).prod =
      spinUpFock (pairs.map fun p ↦ NormedSpace.exp p.1).prod *
      spinDownFock (pairs.map fun p ↦ NormedSpace.exp p.2).prod := by
    induction pairs with
    | nil => simp [spinUpFock_one, spinDownFock_one]
    | cons p ps ih =>
      simp only [List.map_cons, List.prod_cons,
        ih (fun q hq ↦ h1 q (List.mem_cons_of_mem p hq))
           (fun q hq ↦ h2 q (List.mem_cons_of_mem p hq))]
      rw [Matrix.exp_add_of_commute _ _ (spinUpFock_comm_spinDownFock p.1 p.2),
        exp_spinUpFock, exp_spinDownFock]
      calc (spinUpFock (NormedSpace.exp p.1) * spinDownFock (NormedSpace.exp p.2)) *
            (spinUpFock (ps.map fun q ↦ NormedSpace.exp q.1).prod *
             spinDownFock (ps.map fun q ↦ NormedSpace.exp q.2).prod)
          = spinUpFock (NormedSpace.exp p.1) *
              (spinDownFock (NormedSpace.exp p.2) *
               spinUpFock (ps.map fun q ↦ NormedSpace.exp q.1).prod) *
              spinDownFock (ps.map fun q ↦ NormedSpace.exp q.2).prod := by
            simp only [Matrix.mul_assoc]
        _ = (spinUpFock (NormedSpace.exp p.1) *
              spinUpFock (ps.map fun q ↦ NormedSpace.exp q.1).prod) *
              (spinDownFock (NormedSpace.exp p.2) *
               spinDownFock (ps.map fun q ↦ NormedSpace.exp q.2).prod) := by
            rw [← (spinUpFock_comm_spinDownFock _ _).eq]; simp only [Matrix.mul_assoc]
        _ = spinUpFock (NormedSpace.exp p.1 * (ps.map fun q ↦ NormedSpace.exp q.1).prod) *
              spinDownFock (NormedSpace.exp p.2 * (ps.map fun q ↦ NormedSpace.exp q.2).prod) := by
            rw [spinUpFock_mul, spinDownFock_mul]
  rw [hprod, trace_spinUpFock_mul_spinDownFock]
  have htrA := real_mat_list_trace_im_zero (pairs.map Prod.fst) fun M hM ↦ by
    rcases List.mem_map.mp hM with ⟨p, hp, rfl⟩; exact h1 p hp
  have htrB := real_mat_list_trace_im_zero (pairs.map Prod.snd) fun M hM ↦ by
    rcases List.mem_map.mp hM with ⟨p, hp, rfl⟩; exact h2 p hp
  simp only [List.map_map, Function.comp_def] at htrA htrB
  rw [Complex.mul_im, htrA, htrB]; ring

private lemma step_exps_w1 {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (ε : Matrix Γ Γ ℝ) (μ u εu dt : ℝ) (sqrtU ν₁ : ℂ)
    (hεu : εu ^ 2 = 1) (hu : u = εu * |u|) (hsqrtU : sqrtU ^ 2 = (u : ℂ))
    (hν₁ : ν₁ ^ 2 = (εu : ℂ)) {k : ℕ} (ω : HubbardPathNoise Γ k) :
    ∃ pairs : List (Matrix (Finset Γ) (Finset Γ) ℂ × Matrix (Finset Γ) (Finset Γ) ℂ),
      ((∀ p ∈ pairs, ∀ u v, (p.1 u v).im = 0) ∧ (∀ p ∈ pairs, ∀ u v, (p.2 u v).im = 0)) ∧
      (εu = -1 → ∀ p ∈ pairs, p.2 = p.1) ∧
      hubbardFockEvolution ε μ 0 0 sqrtU ν₁ 0 0 εu εu 0 dt ω =
        (pairs.map fun (p : Matrix (Finset Γ) (Finset Γ) ℂ × Matrix (Finset Γ) (Finset Γ) ℂ) ↦
          NormedSpace.exp (spinUpFock p.1 + spinDownFock p.2)).prod := by
  obtain ⟨H, hHim, hHsplit⟩ := h0_real_spinSplit ε μ dt
  have h0_eq : -majoranaQuadRaw (Complex.I • ((dt : ℂ) • h0Matrix (Γ := Γ) ε μ 0 0)) =
      spinUpFock H + spinDownFock H := by
    rw [majoranaQuadRaw_neg_i_h0', hHsplit]
  have himProd : (sqrtU * ν₁).im = 0 := prod_im_zero_of_sign hεu hu hsqrtU hν₁
  let c₁ : ℂ := -(Complex.I * sqrtU * ((Real.sqrt dt : ℝ) : ℂ) * ν₁ / 2)
  have hcp := c_coupling_parts (sqrtU := sqrtU) (ν := ν₁) (dt := dt) himProd
  have hRup_im : (-Complex.I * c₁).im = 0 := hcp.1
  have hRdn_im : (Complex.I * (εu : ℂ) * c₁).im = 0 := by
    rcases sq_eq_one_iff.mp hεu with rfl | rfl
    · rw [Complex.ofReal_one]; exact hcp.2.2.1
    · rw [Complex.ofReal_neg, Complex.ofReal_one]; exact hcp.2.1
  let stepPairs : HubbardStepNoise Γ →
      List (Matrix (Finset Γ) (Finset Γ) ℂ × Matrix (Finset Γ) (Finset Γ) ℂ) := fun st ↦
    [(H, H),
     (∑ j : Γ, ((-Complex.I * c₁) * (st.1 j : ℂ)) • singleRealAB j j,
      ∑ j : Γ, ((Complex.I * (εu : ℂ) * c₁) * (st.1 j : ℂ)) • singleRealAB j j),
     (0, 0), (0, 0)]
  refine ⟨(List.finRange k).flatMap fun ℓ ↦ stepPairs (ω ℓ), ⟨?_, ?_⟩, ?_, ?_⟩
  · intro p hp u v
    rcases List.mem_flatMap.mp hp with ⟨ℓ, _, hmem⟩
    simp only [stepPairs, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact hHim u v
    · exact sum_singleRealAB_im_zero _ hRup_im _ u v
    · simp
    · simp
  · intro p hp u v
    rcases List.mem_flatMap.mp hp with ⟨ℓ, _, hmem⟩
    simp only [stepPairs, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact hHim u v
    · exact sum_singleRealAB_im_zero _ hRdn_im _ u v
    · simp
    · simp
  · intro hneg p hp
    rcases List.mem_flatMap.mp hp with ⟨ℓ, _, hmem⟩
    simp only [stepPairs, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · rfl
    · subst hneg
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hheq := hcp.2.2.2.1
      dsimp only [c₁] at hheq ⊢
      rw [Complex.ofReal_neg, Complex.ofReal_one, ← hheq]
    · rfl
    · rfl
  · rw [hubbardFockEvolution_eq, fockEvolution_eq, hubbardMatrixList_eq, List.map_flatMap,
      List.map_flatMap]
    congr 1; refine List.flatMap_congr fun ℓ _ ↦ ?_
    rw [hubbardStepList_eq]
    simp only [List.map_cons, List.map_nil, stepPairs, h0_eq, dh2Mat_zero', dh3Mat_zero',
      smul_zero, majoranaQuadRaw_zero, neg_zero, spinUpFock_zero, spinDownFock_zero, add_zero]
    congr 3
    rw [majoranaQuadRaw_neg_i_dh1', hsSiteOp1_spinSplit c₁ εu (ω ℓ).1]

private lemma single_exterior_eq_ι {Γ : Type*} [Fintype Γ] [LinearOrder Γ] (p : SpinSite Γ) :
    (singleParticleBasis Γ).ExteriorAlgebra {toLex p} =
      ExteriorAlgebra.ι ℂ (Pi.single p (1 : ℂ)) := by
  rw [ExteriorAlgebra.basis_apply_ofCard (singleParticleBasis Γ) (Finset.card_singleton _)]
  change ExteriorAlgebra.ιMulti ℂ 1
    (singleParticleBasis Γ ∘ Set.powersetCard.ofFinEmbEquiv.symm
      (Set.powersetCard.ofCard (Finset.card_singleton (toLex p)))) = _
  rw [ExteriorAlgebra.ιMulti_apply]
  have hmem0 := Finset.orderEmbOfFin_mem ({toLex p} : Finset (Lex (SpinSite Γ)))
    (Finset.card_singleton (toLex p)) (0 : Fin 1)
  have h1 : (List.ofFn fun i : Fin 1 ↦ ExteriorAlgebra.ι ℂ
      (singleParticleBasis Γ (Set.powersetCard.ofFinEmbEquiv.symm
        (Set.powersetCard.ofCard (Finset.card_singleton (toLex p))) i))).prod =
      ExteriorAlgebra.ι ℂ (singleParticleBasis Γ (toLex p)) := by
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    congr 2; exact Finset.mem_singleton.mp hmem0
  simpa [Function.comp_apply, singleParticleBasis_eq'] using h1

private lemma finsetLexEquiv_symm_eq {Γ : Type*} (v : Finset (SpinSite Γ)) :
    (finsetLexEquiv Γ).symm v = v.map toLex.toEmbedding := rfl

private lemma createMat_im_zero' {Γ : Type*} [Fintype Γ] [LinearOrder Γ] (p : SpinSite Γ) :
    ∀ u v : Finset (SpinSite Γ), (createMat p u v).im = 0 := fun u v ↦ by
  rw [createMat_eq', LinearMap.toMatrixAlgEquiv_apply]
  change ((fockBasis Γ).repr (createOp p (fockBasis Γ v)) u).im = 0
  by_cases hp : p ∈ v
  · have hnd : ¬ Disjoint ({toLex p} : Finset (Lex (SpinSite Γ))) ((finsetLexEquiv Γ).symm v) := by
      rw [Finset.disjoint_singleton_left, not_not, finsetLexEquiv_symm_eq, Finset.mem_map]
      exact ⟨p, hp, rfl⟩
    have h0 : createOp p (fockBasis Γ v) = 0 := by
      rw [fockBasis_eq', Module.Basis.reindex_apply, createOp_eq', ← single_exterior_eq_ι]
      exact ExteriorAlgebra.basis_mul_of_not_disjoint (singleParticleBasis Γ)
        ⟨{toLex p}, Finset.card_singleton _⟩ ⟨(finsetLexEquiv Γ).symm v, rfl⟩ hnd
    rw [h0, map_zero, Finsupp.zero_apply, Complex.zero_im]
  · have hdisj : Disjoint ({toLex p} : Finset (Lex (SpinSite Γ)))
        ((finsetLexEquiv Γ).symm v) := by
      rw [Finset.disjoint_singleton_left, finsetLexEquiv_symm_eq, Finset.mem_map]
      rintro ⟨q, hqv, hqp⟩
      have : q = p := toLex.injective hqp
      subst this; exact hp hqv
    set t := (finsetLexEquiv Γ).symm v
    let σ : Set.powersetCard (Lex (SpinSite Γ)) 1 := ⟨{toLex p}, Finset.card_singleton _⟩
    let τ : Set.powersetCard (Lex (SpinSite Γ)) t.card := ⟨t, rfl⟩
    let ε : ℤˣ := (Set.powersetCard.permOfDisjoint (s := σ) (t := τ) hdisj).sign
    have hdisjEq : (Set.powersetCard.disjUnion (s := σ) (t := τ) hdisj).val =
        (finsetLexEquiv Γ).symm (insert p v) := by
      rw [finsetLexEquiv_symm_eq]
      ext x
      simp only [Set.powersetCard.disjUnion, σ, τ, t, finsetLexEquiv_symm_eq,
        Finset.mem_disjUnion, Finset.mem_singleton, Finset.mem_map, Finset.mem_insert,
        Equiv.toEmbedding_apply]
      constructor
      · rintro (hx | ⟨q, hqv, hq⟩)
        · exact ⟨p, Or.inl rfl, hx.symm⟩
        · exact ⟨q, Or.inr hqv, hq⟩
      · rintro ⟨q, rfl | hqv, hq⟩
        · exact Or.inl hq.symm
        · exact Or.inr ⟨q, hqv, hq⟩
    have hcr : createOp p (fockBasis Γ v) = (ε : ℂ) • fockBasis Γ (insert p v) := by
      rw [fockBasis_eq', fockBasis_eq', Module.Basis.reindex_apply, Module.Basis.reindex_apply,
        createOp_eq', ← single_exterior_eq_ι]
      have hmul := ExteriorAlgebra.basis_mul_of_disjoint (singleParticleBasis Γ) σ τ hdisj
      rw [hdisjEq] at hmul
      simpa [σ, τ, ε, Units.smul_def, Int.cast_smul_eq_zsmul] using hmul
    rw [hcr, map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hs : insert p v = u
    · simp only [hs, ↓reduceIte]
      rcases Int.units_eq_one_or ε with hε | hε <;> simp [hε]
    · simp [hs]

private lemma annihilMat_im_zero' {Γ : Type*} [Fintype Γ] [LinearOrder Γ] (p : SpinSite Γ) :
    ∀ u v : Finset (SpinSite Γ), (annihilMat p u v).im = 0 := fun u v ↦ by
  rw [annihilMat_eq_conjTranspose, Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im,
    createMat_im_zero', neg_zero]

private lemma i_mul_majoranaAB_im_zero {Γ : Type*} [Fintype Γ] [LinearOrder Γ] (p q : SpinSite Γ) :
    ∀ u v : Finset (SpinSite Γ), ((Complex.I • (majoranaA p * majoranaB q)) u v).im = 0 := by
  have heq : Complex.I • (majoranaA (Γ := Γ) p * majoranaB q) =
      majoranaA p * (annihilMat q - createMat q) := by
    rw [majoranaB_eq', Matrix.mul_smul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  intro u v
  rw [heq, Matrix.mul_apply, Complex.im_sum]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  have ha : (majoranaA (Γ := Γ) p u w).im = 0 := by
    simp [majoranaA_eq', annihilMat_im_zero', createMat_im_zero']
  simp [Complex.mul_im, ha, annihilMat_im_zero', createMat_im_zero']

/-- Reality (`im = 0`) of the exact PfQMC partition weight $Z_k$ in the $w_1 = 1, r = s = 0$
representation for arbitrary $\varepsilon, \mu, u, dt$. -/
theorem hubbardPartitionWeight_im_zero_w1 {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (ε : Matrix Γ Γ ℝ) (μ u εu dt : ℝ) (sqrtU ν₁ : ℂ)
    (hεu : εu ^ 2 = 1) (hu : u = εu * |u|) (hsqrtU : sqrtU ^ 2 = (u : ℂ))
    (hν₁ : ν₁ ^ 2 = (εu : ℂ)) {k : ℕ} (ω : HubbardPathNoise Γ k) :
    (hubbardPartitionWeight ε μ 0 0 sqrtU ν₁ 0 0 εu εu 0 dt ω).im = 0 := by
  obtain ⟨pairs, ⟨h1, h2⟩, _, hfe⟩ := step_exps_w1 ε μ u εu dt sqrtU ν₁ hεu hu hsqrtU hν₁ ω
  rw [hubbardPartitionWeight_eq, hfe]
  exact spinSplit_exp_list_trace_im_zero pairs h1 h2

/-- Sign-free positivity ($Z_k \ge 0$, i.e. $\mathrm{Im}(Z_k) = 0$ and $\mathrm{Re}(Z_k) \ge 0$) of
the exact PfQMC partition weight in the attractive $w_1 = 1$ ($\varepsilon_u = -1$, $u \le 0$)
representation for arbitrary $\varepsilon$ and chemical potential $\mu$. -/
theorem hubbardPartitionWeight_nonneg_w1_attr {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (ε : Matrix Γ Γ ℝ) (μ u dt : ℝ) (sqrtU ν₁ : ℂ)
    (hu : u = -|u|) (hsqrtU : sqrtU ^ 2 = (u : ℂ)) (hν₁ : ν₁ ^ 2 = (-1 : ℂ))
    {k : ℕ} (ω : HubbardPathNoise Γ k) :
    (hubbardPartitionWeight ε μ 0 0 sqrtU ν₁ 0 0 (-1) (-1) 0 dt ω).im = 0 ∧
      0 ≤ (hubbardPartitionWeight ε μ 0 0 sqrtU ν₁ 0 0 (-1) (-1) 0 dt ω).re := by
  have hu' : u = (-1 : ℝ) * |u| := by linarith
  obtain ⟨pairs, ⟨h1, _⟩, hsame, hfe⟩ :=
    step_exps_w1 ε μ u (-1) dt sqrtU ν₁ (by norm_num) hu' hsqrtU (by simpa using hν₁) ω
  rw [hubbardPartitionWeight_eq, hfe]
  exact spinSplit_exp_list_trace_nonneg pairs (Or.inl fun p hp ↦ ⟨hsame rfl p hp, h1 p hp⟩)

/-- Sign-free positivity ($Z_k \ge 0$) of the exact PfQMC partition weight in the half-filled
bipartite $w_1 = 1$ representation ($\mu = r = s = 0$) for arbitrary coupling $u$ (both $u > 0$ via
Shiba conjugation and $u \le 0$). -/
theorem hubbardPartitionWeight_nonneg_w1_halfFilling {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ} (hε_off : P.IsOffMatrix ε)
    (u εu dt : ℝ) (sqrtU ν₁ : ℂ) (hεu : εu ^ 2 = 1) (hu : u = εu * |u|)
    (hsqrtU : sqrtU ^ 2 = (u : ℂ)) (hν₁ : ν₁ ^ 2 = (εu : ℂ))
    {k : ℕ} (ω : HubbardPathNoise Γ k) :
    (hubbardPartitionWeight ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0 dt ω).im = 0 ∧
      0 ≤ (hubbardPartitionWeight ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0 dt ω).re := by
  rcases sq_eq_one_iff.mp hεu with rfl | rfl
  · obtain ⟨H, hHim, hHsplit⟩ := h0_real_spinSplit ε 0 dt
    have h0_conj : shibaUnitary P *
        (-majoranaQuadRaw (Complex.I • ((dt : ℂ) • h0Matrix (Γ := Γ) ε 0 0 0))) *
        (shibaUnitary P)⁻¹ = spinUpFock H + spinDownFock H := by
      rw [majoranaQuadRaw_neg_i_h0', neg_smul, Matrix.mul_neg, Matrix.neg_mul, fock_conj_smul,
        shibaUnitary_conj_hubbardH0 P hε_off, ← neg_smul, hHsplit]
    have himProd : (sqrtU * ν₁).im = 0 := prod_im_zero_of_sign hεu hu hsqrtU hν₁
    let c₁ : ℂ := -(Complex.I * sqrtU * ((Real.sqrt dt : ℝ) : ℂ) * ν₁ / 2)
    have hcp := c_coupling_parts (sqrtU := sqrtU) (ν := ν₁) (dt := dt) himProd
    have h1_conj (φ : Γ → ℝ) : shibaUnitary P *
        (-majoranaQuadRaw (Complex.I • dh1Mat sqrtU ν₁ 1 dt φ)) * (shibaUnitary P)⁻¹ =
        spinUpFock (∑ j : Γ, ((-Complex.I * c₁) * (φ j : ℂ)) • singleRealAB j j) +
        spinDownFock (∑ j : Γ, ((-Complex.I * c₁) * (φ j : ℂ)) • singleRealAB j j) := by
      rw [majoranaQuadRaw_neg_i_dh1', fock_conj_sum]
      have hs : ∑ j : Γ, shibaUnitary P * ((c₁ * (φ j : ℂ)) • hsSiteOp1 1 j) *
            (shibaUnitary P)⁻¹ =
          ∑ j : Γ, (c₁ * (φ j : ℂ)) • hsSiteOp1 (-1) j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [fock_conj_smul, shibaUnitary_conj_hsSiteOp1]
      rw [hs, hsSiteOp1_spinSplit c₁ (-1) φ]
      congr 2; congr 1; funext j; congr 1
      have hheq := hcp.2.2.2.1
      dsimp only [c₁] at hheq ⊢
      rw [Complex.ofReal_neg, Complex.ofReal_one, ← hheq]
    let stepPairs : HubbardStepNoise Γ →
        List (Matrix (Finset Γ) (Finset Γ) ℂ × Matrix (Finset Γ) (Finset Γ) ℂ) := fun st ↦
      [(H, H),
       (∑ j : Γ, ((-Complex.I * c₁) * (st.1 j : ℂ)) • singleRealAB j j,
        ∑ j : Γ, ((-Complex.I * c₁) * (st.1 j : ℂ)) • singleRealAB j j),
       (0, 0), (0, 0)]
    let pairs := (List.finRange k).flatMap fun ℓ ↦ stepPairs (ω ℓ)
    have htr : hubbardPartitionWeight ε 0 0 0 sqrtU ν₁ 0 0 1 1 0 dt ω =
        Matrix.trace (pairs.map
          fun (p : Matrix (Finset Γ) (Finset Γ) ℂ × Matrix (Finset Γ) (Finset Γ) ℂ) ↦
            NormedSpace.exp (spinUpFock p.1 + spinDownFock p.2)).prod := by
      rw [hubbardPartitionWeight_eq, hubbardFockEvolution_eq, fockEvolution_eq,
        show ((hubbardMatrixList ε 0 0 0 sqrtU ν₁ 0 0 1 1 0 dt ω).map
            fun h ↦ NormedSpace.exp (-majoranaQuadRaw h)) =
          ((hubbardMatrixList ε 0 0 0 sqrtU ν₁ 0 0 1 1 0 dt ω).map
            fun h ↦ -majoranaQuadRaw h).map NormedSpace.exp by rw [List.map_map]; rfl,
        fock_exp_list_conj_trace (shibaUnitary_mul_inv P) (inv_mul_shibaUnitary P),
        List.map_map, hubbardMatrixList_eq, List.map_flatMap]
      dsimp only [pairs]
      rw [List.map_flatMap]
      congr 2; refine List.flatMap_congr fun ℓ _ ↦ ?_
      rw [hubbardStepList_eq]
      simp only [List.map_cons, List.map_nil, Function.comp_apply, stepPairs, h0_conj, h1_conj,
        dh2Mat_zero', dh3Mat_zero', smul_zero, majoranaQuadRaw_zero, neg_zero, Matrix.mul_zero,
        Matrix.zero_mul, spinUpFock_zero, spinDownFock_zero, add_zero]
    rw [htr]
    refine spinSplit_exp_list_trace_nonneg pairs (Or.inl fun p hp ↦ ?_)
    rcases List.mem_flatMap.mp hp with ⟨ℓ, _, hmem⟩
    simp only [stepPairs, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact ⟨rfl, hHim⟩
    · exact ⟨rfl, sum_singleRealAB_im_zero _ hcp.1 _⟩
    · exact ⟨rfl, fun _ _ ↦ by simp⟩
    · exact ⟨rfl, fun _ _ ↦ by simp⟩
  · simpa using hubbardPartitionWeight_nonneg_w1_attr ε 0 u dt sqrtU ν₁ (by linarith)
      hsqrtU (by simpa using hν₁) ω

/-- Reality (`im = 0`) of the exact PfQMC partition weight $Z_k$ in the $w_2 = 1, r = s = 0$
representation for arbitrary $\varepsilon, \mu, u, dt$. -/
theorem hubbardPartitionWeight_im_zero_w2 {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (ε : Matrix Γ Γ ℝ) (μ u εu dt : ℝ) (sqrtU ν₂ : ℂ)
    (hεu : εu ^ 2 = 1) (hu : u = εu * |u|) (hsqrtU : sqrtU ^ 2 = (u : ℂ))
    (hν₂ : ν₂ ^ 2 = (εu : ℂ)) {k : ℕ} (ω : HubbardPathNoise Γ k) :
    (hubbardPartitionWeight ε μ 0 0 sqrtU 0 ν₂ 0 εu εu 0 dt ω).im = 0 := by
  have himProd : (sqrtU * ν₂).im = 0 := prod_im_zero_of_sign hεu hu hsqrtU hν₂
  let c₂ : ℂ := -(Complex.I * sqrtU * ((Real.sqrt dt : ℝ) : ℂ) * ν₂ / 2)
  have hcp := c_coupling_parts (sqrtU := sqrtU) (ν := ν₂) (dt := dt) himProd
  rcases sq_eq_one_iff.mp hεu with rfl | rfl
  · obtain ⟨H, hHim, hHsplit⟩ := h0_real_spinSplit ε μ dt
    have h0_conj : hadamardUnitary *
        (-majoranaQuadRaw (Complex.I • ((dt : ℂ) • h0Matrix (Γ := Γ) ε μ 0 0))) *
        hadamardUnitary = spinUpFock H + spinDownFock H := by
      rw [majoranaQuadRaw_neg_i_h0', neg_smul, Matrix.mul_neg, Matrix.neg_mul, fock_conj_smul,
        hadamardUnitary_conj_hubbardH0 ε μ, ← neg_smul, hHsplit]
    have h2_conj (ξ : Γ → ℝ) : hadamardUnitary *
        (-majoranaQuadRaw (Complex.I • dh2Mat sqrtU ν₂ 1 dt ξ)) * hadamardUnitary =
        spinUpFock (∑ j : Γ, ((-Complex.I * c₂) * (ξ j : ℂ)) • singleRealAB j j) +
        spinDownFock (∑ j : Γ, ((Complex.I * (1 : ℂ) * c₂) * (ξ j : ℂ)) • singleRealAB j j) := by
      rw [majoranaQuadRaw_neg_i_dh2', fock_conj_sum]
      have hs : ∑ j : Γ, hadamardUnitary * ((c₂ * (ξ j : ℂ)) • hsSiteOp2 1 j) *
            hadamardUnitary =
          ∑ j : Γ, (c₂ * (ξ j : ℂ)) • hsSiteOp1 1 j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [fock_conj_smul, hadamardUnitary_conj_hsSiteOp2_one]
      rw [hs, hsSiteOp1_spinSplit c₂ 1 ξ]; simp only [Complex.ofReal_one]
    let stepPairs : HubbardStepNoise Γ →
        List (Matrix (Finset Γ) (Finset Γ) ℂ × Matrix (Finset Γ) (Finset Γ) ℂ) := fun st ↦
      [(H, H), (0, 0),
       (∑ j : Γ, ((-Complex.I * c₂) * (st.2.1 j : ℂ)) • singleRealAB j j,
        ∑ j : Γ, ((Complex.I * (1 : ℂ) * c₂) * (st.2.1 j : ℂ)) • singleRealAB j j),
       (0, 0)]
    let pairs := (List.finRange k).flatMap fun ℓ ↦ stepPairs (ω ℓ)
    have htr : hubbardPartitionWeight ε μ 0 0 sqrtU 0 ν₂ 0 1 1 0 dt ω =
        Matrix.trace (pairs.map
          fun (p : Matrix (Finset Γ) (Finset Γ) ℂ × Matrix (Finset Γ) (Finset Γ) ℂ) ↦
            NormedSpace.exp (spinUpFock p.1 + spinDownFock p.2)).prod := by
      rw [hubbardPartitionWeight_eq, hubbardFockEvolution_eq, fockEvolution_eq,
        show ((hubbardMatrixList ε μ 0 0 sqrtU 0 ν₂ 0 1 1 0 dt ω).map
            fun h ↦ NormedSpace.exp (-majoranaQuadRaw h)) =
          ((hubbardMatrixList ε μ 0 0 sqrtU 0 ν₂ 0 1 1 0 dt ω).map
            fun h ↦ -majoranaQuadRaw h).map NormedSpace.exp by rw [List.map_map]; rfl,
        fock_exp_list_conj_trace hadamardUnitary_mul_self hadamardUnitary_mul_self,
        List.map_map, hubbardMatrixList_eq, List.map_flatMap]
      dsimp only [pairs]
      rw [List.map_flatMap]
      congr 2; refine List.flatMap_congr fun ℓ _ ↦ ?_
      rw [hubbardStepList_eq]
      simp only [List.map_cons, List.map_nil, Function.comp_apply, stepPairs, h0_conj, h2_conj,
        dh1Mat_zero', dh3Mat_zero', smul_zero, majoranaQuadRaw_zero, neg_zero, Matrix.mul_zero,
        Matrix.zero_mul, spinUpFock_zero, spinDownFock_zero, add_zero]
    rw [htr]
    refine spinSplit_exp_list_trace_im_zero pairs ?_ ?_
    · intro p hp u v
      rcases List.mem_flatMap.mp hp with ⟨ℓ, _, hmem⟩
      simp only [stepPairs, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact hHim u v
      · simp
      · exact sum_singleRealAB_im_zero _ hcp.1 _ u v
      · simp
    · intro p hp u v
      rcases List.mem_flatMap.mp hp with ⟨ℓ, _, hmem⟩
      simp only [stepPairs, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact hHim u v
      · simp
      · exact sum_singleRealAB_im_zero _ hcp.2.2.1 _ u v
      · simp
  · let Hmat : FockMat Γ := -majoranaQuadRaw (Complex.I • ((dt : ℂ) • h0Matrix (Γ := Γ) ε μ 0 0))
    have hHim_mat : ∀ u v, (Hmat u v).im = 0 := fun u v ↦ by
      have heq : Hmat = (-(dt / 2 : ℝ) : ℂ) • ∑ i : Γ, ∑ j : Γ,
          ((ε i j - μ * (if i = j then 1 else 0) : ℝ) : ℂ) •
            (Complex.I • (majoranaA (.up, i) * majoranaB (.up, j)) +
             Complex.I • (majoranaA (.down, i) * majoranaB (.down, j))) := by
        dsimp only [Hmat]
        rw [majoranaQuadRaw_neg_i_h0', hubbardH0_zero_rs_eq']
        ext a b
        simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.add_apply,
          smul_eq_mul, Finset.mul_sum, Complex.ofReal_div, Complex.ofReal_ofNat]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
      have hc0 : ((-(dt / 2 : ℝ) : ℂ)).im = 0 := by simp
      rw [heq, Matrix.smul_apply, smul_eq_mul, Complex.mul_im, hc0, zero_mul, add_zero,
        mul_eq_zero]
      right
      simp only [Matrix.sum_apply, Complex.im_sum]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Matrix.smul_apply, smul_eq_mul, Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero,
        Matrix.add_apply, Complex.add_im, i_mul_majoranaAB_im_zero, i_mul_majoranaAB_im_zero,
        add_zero, mul_zero]
    let stepMats : HubbardStepNoise Γ → List (FockMat Γ) := fun st ↦
      [Hmat, 0, -majoranaQuadRaw (Complex.I • dh2Mat sqrtU ν₂ (-1) dt st.2.1), 0]
    let mats := (List.finRange k).flatMap fun ℓ ↦ stepMats (ω ℓ)
    have htr : hubbardPartitionWeight ε μ 0 0 sqrtU 0 ν₂ 0 (-1) (-1) 0 dt ω =
        Matrix.trace (mats.map NormedSpace.exp).prod := by
      rw [hubbardPartitionWeight_eq, hubbardFockEvolution_eq, fockEvolution_eq,
        hubbardMatrixList_eq, List.map_flatMap]
      dsimp only [mats]
      rw [List.map_flatMap]
      congr 2; refine List.flatMap_congr fun ℓ _ ↦ ?_
      rw [hubbardStepList_eq]
      simp only [List.map_cons, List.map_nil, stepMats, Hmat, dh1Mat_zero', dh3Mat_zero',
        smul_zero, majoranaQuadRaw_zero, neg_zero]
    rw [htr]
    refine real_mat_list_trace_im_zero mats fun M hM u v ↦ ?_
    rcases List.mem_flatMap.mp hM with ⟨ℓ, _, hmem⟩
    simp only [stepMats, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact hHim_mat u v
    · simp
    · rw [majoranaQuadRaw_neg_i_dh2']
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.im_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hsj : ((Complex.I • hsSiteOp2 (Γ := Γ) (-1) j) u v).im = 0 := by
        have heq2 : Complex.I • hsSiteOp2 (Γ := Γ) (-1) j =
            Complex.I • (majoranaA (.up, j) * majoranaB (.down, j)) -
            Complex.I • (majoranaA (.down, j) * majoranaB (.up, j)) := by
          rw [hsSiteOp2_eq', Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, smul_add,
            smul_neg, sub_eq_add_neg]
        rw [heq2, Matrix.sub_apply, Complex.sub_im, i_mul_majoranaAB_im_zero,
          i_mul_majoranaAB_im_zero, sub_zero]
      have hterm : (c₂ * ((ω ℓ).2.1 j : ℂ)) * hsSiteOp2 (Γ := Γ) (-1) j u v =
          ((-Complex.I * c₂) * ((ω ℓ).2.1 j : ℂ)) * ((Complex.I • hsSiteOp2 (-1) j) u v) := by
        simp only [Matrix.smul_apply, smul_eq_mul]
        calc c₂ * ((ω ℓ).2.1 j : ℂ) * hsSiteOp2 (-1) j u v
            = -(Complex.I ^ 2) * c₂ * ((ω ℓ).2.1 j : ℂ) * hsSiteOp2 (-1) j u v := by
              rw [Complex.I_sq]; ring
          _ = ((-Complex.I * c₂) * ((ω ℓ).2.1 j : ℂ)) * (Complex.I * hsSiteOp2 (-1) j u v) := by
              ring
      rw [hterm, Complex.mul_im, hsj, Complex.mul_im, hcp.1]
      simp
    · simp

/-- Sign-free positivity ($Z_k \ge 0$) of the exact PfQMC partition weight in the half-filled
bipartite $w_2 = 1$ representation ($\mu = r = s = 0$) for repulsive coupling $u \ge 0$. -/
theorem hubbardPartitionWeight_nonneg_w2_halfFilling_repul {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ} (hε_off : P.IsOffMatrix ε)
    {u : ℝ} (hu : 0 ≤ u) (dt : ℝ) (sqrtU ν₂ : ℂ)
    (hsqrtU : sqrtU ^ 2 = (u : ℂ)) (hν₂ : ν₂ ^ 2 = (1 : ℂ))
    {k : ℕ} (ω : HubbardPathNoise Γ k) :
    (hubbardPartitionWeight ε 0 0 0 sqrtU 0 ν₂ 0 1 1 0 dt ω).im = 0 ∧
      0 ≤ (hubbardPartitionWeight ε 0 0 0 sqrtU 0 ν₂ 0 1 1 0 dt ω).re := by
  let U : FockMat Γ := shibaUnitary P * hadamardUnitary
  let Uinv : FockMat Γ := hadamardUnitary * (shibaUnitary P)⁻¹
  have hU1 : U * Uinv = 1 := by
    dsimp only [U, Uinv]
    calc (shibaUnitary P * hadamardUnitary) * (hadamardUnitary * (shibaUnitary P)⁻¹)
        = shibaUnitary P * (hadamardUnitary * hadamardUnitary) * (shibaUnitary P)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hadamardUnitary_mul_self, Matrix.mul_one, shibaUnitary_mul_inv]
  have hU2 : Uinv * U = 1 := by
    dsimp only [U, Uinv]
    calc (hadamardUnitary * (shibaUnitary P)⁻¹) * (shibaUnitary P * hadamardUnitary)
        = hadamardUnitary * ((shibaUnitary P)⁻¹ * shibaUnitary P) * hadamardUnitary := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [inv_mul_shibaUnitary, Matrix.mul_one, hadamardUnitary_mul_self]
  have hconj (X : FockMat Γ) :
      U * X * Uinv = shibaUnitary P * (hadamardUnitary * X * hadamardUnitary) *
        (shibaUnitary P)⁻¹ := by
    dsimp only [U, Uinv]; simp only [Matrix.mul_assoc]
  obtain ⟨H, hHim, hHsplit⟩ := h0_real_spinSplit ε 0 dt
  have h0_conj : U * (-majoranaQuadRaw (Complex.I • ((dt : ℂ) • h0Matrix (Γ := Γ) ε 0 0 0))) *
      Uinv = spinUpFock H + spinDownFock H := by
    rw [hconj, majoranaQuadRaw_neg_i_h0', neg_smul, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.neg_mul, fock_conj_smul, hadamardUnitary_conj_hubbardH0 ε 0,
      fock_conj_smul, shibaUnitary_conj_hubbardH0 P hε_off, ← neg_smul, hHsplit]
  have himProd : (sqrtU * ν₂).im = 0 :=
    prod_im_zero_of_sign (one_pow 2) (by rw [one_mul, abs_of_nonneg hu]) hsqrtU hν₂
  let c₂ : ℂ := -(Complex.I * sqrtU * ((Real.sqrt dt : ℝ) : ℂ) * ν₂ / 2)
  have hcp := c_coupling_parts (sqrtU := sqrtU) (ν := ν₂) (dt := dt) himProd
  have h2_conj (ξ : Γ → ℝ) : U *
      (-majoranaQuadRaw (Complex.I • dh2Mat sqrtU ν₂ 1 dt ξ)) * Uinv =
      spinUpFock (∑ j : Γ, ((-Complex.I * c₂) * (ξ j : ℂ)) • singleRealAB j j) +
      spinDownFock (∑ j : Γ, ((-Complex.I * c₂) * (ξ j : ℂ)) • singleRealAB j j) := by
    rw [hconj, majoranaQuadRaw_neg_i_dh2', fock_conj_sum]
    have hs1 : ∑ j : Γ, hadamardUnitary * ((c₂ * (ξ j : ℂ)) • hsSiteOp2 1 j) *
          hadamardUnitary =
        ∑ j : Γ, (c₂ * (ξ j : ℂ)) • hsSiteOp1 1 j :=
      Finset.sum_congr rfl fun j _ ↦ by rw [fock_conj_smul, hadamardUnitary_conj_hsSiteOp2_one]
    rw [hs1, fock_conj_sum]
    have hs2 : ∑ j : Γ, shibaUnitary P * ((c₂ * (ξ j : ℂ)) • hsSiteOp1 1 j) *
          (shibaUnitary P)⁻¹ =
        ∑ j : Γ, (c₂ * (ξ j : ℂ)) • hsSiteOp1 (-1) j :=
      Finset.sum_congr rfl fun j _ ↦ by rw [fock_conj_smul, shibaUnitary_conj_hsSiteOp1]
    rw [hs2, hsSiteOp1_spinSplit c₂ (-1) ξ]
    congr 2; congr 1; funext j; congr 1
    have hheq := hcp.2.2.2.1
    dsimp only [c₂] at hheq ⊢
    rw [Complex.ofReal_neg, Complex.ofReal_one, ← hheq]
  let stepPairs : HubbardStepNoise Γ →
      List (Matrix (Finset Γ) (Finset Γ) ℂ × Matrix (Finset Γ) (Finset Γ) ℂ) := fun st ↦
    [(H, H), (0, 0),
     (∑ j : Γ, ((-Complex.I * c₂) * (st.2.1 j : ℂ)) • singleRealAB j j,
      ∑ j : Γ, ((-Complex.I * c₂) * (st.2.1 j : ℂ)) • singleRealAB j j),
     (0, 0)]
  let pairs := (List.finRange k).flatMap fun ℓ ↦ stepPairs (ω ℓ)
  have htr : hubbardPartitionWeight ε 0 0 0 sqrtU 0 ν₂ 0 1 1 0 dt ω =
      Matrix.trace (pairs.map
        fun (p : Matrix (Finset Γ) (Finset Γ) ℂ × Matrix (Finset Γ) (Finset Γ) ℂ) ↦
          NormedSpace.exp (spinUpFock p.1 + spinDownFock p.2)).prod := by
    rw [hubbardPartitionWeight_eq, hubbardFockEvolution_eq, fockEvolution_eq,
      show ((hubbardMatrixList ε 0 0 0 sqrtU 0 ν₂ 0 1 1 0 dt ω).map
          fun h ↦ NormedSpace.exp (-majoranaQuadRaw h)) =
        ((hubbardMatrixList ε 0 0 0 sqrtU 0 ν₂ 0 1 1 0 dt ω).map
          fun h ↦ -majoranaQuadRaw h).map NormedSpace.exp by rw [List.map_map]; rfl,
      fock_exp_list_conj_trace hU1 hU2, List.map_map, hubbardMatrixList_eq, List.map_flatMap]
    dsimp only [pairs]
    rw [List.map_flatMap]
    congr 2; refine List.flatMap_congr fun ℓ _ ↦ ?_
    rw [hubbardStepList_eq]
    simp only [List.map_cons, List.map_nil, Function.comp_apply, stepPairs, h0_conj, h2_conj,
      dh1Mat_zero', dh3Mat_zero', smul_zero, majoranaQuadRaw_zero, neg_zero, Matrix.mul_zero,
      Matrix.zero_mul, spinUpFock_zero, spinDownFock_zero, add_zero]
  rw [htr]
  refine spinSplit_exp_list_trace_nonneg pairs (Or.inl fun p hp ↦ ?_)
  rcases List.mem_flatMap.mp hp with ⟨ℓ, _, hmem⟩
  simp only [stepPairs, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact ⟨rfl, hHim⟩
  · exact ⟨rfl, fun _ _ ↦ by simp⟩
  · exact ⟨rfl, sum_singleRealAB_im_zero _ hcp.1 _⟩
  · exact ⟨rfl, fun _ _ ↦ by simp⟩

section MatrixOpNorm
open scoped Matrix.Norms.Operator in
/-- Integrability of the exact PfQMC partition weight $Z_k$ under `hubbardQMCMeasure Γ k`. -/
theorem integrable_hubbardPartitionWeight {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β : ℝ) (sqrtU ν₁ ν₂ ν₃ : ℂ) (k : ℕ)
    (hβ : 0 ≤ β) (h1 : ε₁ ^ 2 = 1) (h2 : ε₂ ^ 2 = 1) (h3 : ε₃ ^ 2 = 1)
    (hsqrtU : sqrtU ^ 2 = (u : ℂ)) (hν₁ : ν₁ ^ 2 = ((w₁ * ε₁ : ℝ) : ℂ))
    (hν₂ : ν₂ ^ 2 = ((w₂ * ε₂ : ℝ) : ℂ)) (hν₃ : ν₃ ^ 2 = ((w₃ * ε₃ : ℝ) : ℂ)) :
    Integrable (hubbardPartitionWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k))
      (hubbardQMCMeasure Γ k) := by
  obtain ⟨hI, _⟩ := integrable_and_integral_hubbardFockEvolution ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β
    sqrtU ν₁ ν₂ ν₃ k hβ h1 h2 h3 hsqrtU hν₁ hν₂ hν₃
  let T : FockMat Γ →L[ℝ] ℂ :=
    { toFun := Matrix.trace
      map_add' := Matrix.trace_add
      map_smul' := fun c M ↦ by simp [Matrix.trace_smul]
      cont := continuous_finsetSum _ fun s _ ↦ (continuous_apply s).comp (continuous_apply s) }
  exact T.integrable_comp hI
end MatrixOpNorm

private lemma integral_re_pos_of_nonneg {Γ : Type*} [Fintype Γ] {k : ℕ}
    {Z : HubbardPathNoise Γ k → ℂ} (hInt : Integrable Z (hubbardQMCMeasure Γ k))
    (hIm : ∀ ω, (Z ω).im = 0) (hNonneg : ∀ ω, 0 ≤ (Z ω).re)
    (hAe : ∀ᵐ ω ∂(hubbardQMCMeasure Γ k), Z ω ≠ 0) :
    0 < ∫ ω, (Z ω).re ∂(hubbardQMCMeasure Γ k) := by
  let _ : IsProbabilityMeasure (hubbardQMCMeasure Γ k) := by
    rw [hubbardQMCMeasure_def']; infer_instance
  have hIntRe : Integrable (fun ω ↦ (Z ω).re) (hubbardQMCMeasure Γ k) :=
    Complex.reCLM.integrable_comp hInt
  have hPosAe : ∀ᵐ ω ∂(hubbardQMCMeasure Γ k), 0 < (Z ω).re :=
    hAe.mono fun ω hω ↦ lt_of_le_of_ne (hNonneg ω) fun h0 ↦
      hω (Complex.ext h0.symm (hIm ω))
  have hSuppAe : Function.support (fun ω ↦ (Z ω).re) =ᵐ[hubbardQMCMeasure Γ k] Set.univ :=
    ae_eq_univ.mpr (hPosAe.mono fun ω h ↦ h.ne')
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae (.of_forall hNonneg) hIntRe,
    measure_congr hSuppAe, measure_univ]
  exact zero_lt_one

/-- Strict positivity $0 < \int \mathrm{Re}(Z_k) \, dP_k$ for all $k$ in the half-filled
bipartite $w_1 = 1$ representation (for all $u$ and $\beta \ge 0$). -/
theorem integral_hubbardPartitionWeight_re_pos_w1_halfFilling {Γ : Type*} [Fintype Γ]
    [LinearOrder Γ] (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ} (hε_off : P.IsOffMatrix ε)
    (u εu β : ℝ) (sqrtU ν₁ : ℂ) (k : ℕ) (hβ : 0 ≤ β) (hεu : εu ^ 2 = 1) (hu : u = εu * |u|)
    (hsqrtU : sqrtU ^ 2 = (u : ℂ)) (hν₁ : ν₁ ^ 2 = (εu : ℂ)) :
    0 < ∫ ω, (hubbardPartitionWeight ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0 (β / k) ω).re
        ∂(hubbardQMCMeasure Γ k) := by
  have hint := integrable_hubbardPartitionWeight ε 0 0 0 u 1 0 0 εu εu 1 β sqrtU ν₁ 0 0 k hβ
    hεu hεu (one_pow 2) hsqrtU (by simpa [one_mul] using hν₁) (by simp) (by simp)
  have hindep : hubbardPartitionWeight ε 0 0 0 sqrtU ν₁ 0 0 εu εu 0 (β / k) (k := k) =
      hubbardPartitionWeight ε 0 0 0 sqrtU ν₁ 0 0 εu εu 1 (β / k) (k := k) :=
    funext fun ω ↦ hubbardPartitionWeight_indep_eps3 ε 0 0 0 sqrtU ν₁ 0 εu εu 0 1 (β / k) ω
  rw [hindep]
  exact integral_re_pos_of_nonneg hint
    (fun ω ↦ by rw [← hindep]; exact (hubbardPartitionWeight_nonneg_w1_halfFilling P hε_off u εu
      (β / k) sqrtU ν₁ hεu hu hsqrtU hν₁ ω).1)
    (fun ω ↦ by rw [← hindep]; exact (hubbardPartitionWeight_nonneg_w1_halfFilling P hε_off u εu
      (β / k) sqrtU ν₁ hεu hu hsqrtU hν₁ ω).2)
    (ae_hubbardPartitionWeight_ne_zero ε 0 0 0 sqrtU ν₁ 0 0 εu εu 1 (β / k) k)

/-- Strict positivity $0 < \int \mathrm{Re}(Z_k) \, dP_k$ for all $k$ in the half-filled
bipartite $w_2 = 1$ repulsive representation ($u \ge 0$, $\beta \ge 0$). -/
theorem integral_hubbardPartitionWeight_re_pos_w2_repul {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ} (hε_off : P.IsOffMatrix ε)
    {u : ℝ} (hu : 0 ≤ u) (β : ℝ) (sqrtU ν₂ : ℂ) (k : ℕ) (hβ : 0 ≤ β)
    (hsqrtU : sqrtU ^ 2 = (u : ℂ)) (hν₂ : ν₂ ^ 2 = (1 : ℂ)) :
    0 < ∫ ω, (hubbardPartitionWeight ε 0 0 0 sqrtU 0 ν₂ 0 1 1 0 (β / k) ω).re
        ∂(hubbardQMCMeasure Γ k) := by
  have hint := integrable_hubbardPartitionWeight ε 0 0 0 u 0 1 0 1 1 1 β sqrtU 0 ν₂ 0 k hβ
    (one_pow 2) (one_pow 2) (one_pow 2) hsqrtU (by simp) (by simpa [one_mul] using hν₂) (by simp)
  have hindep : hubbardPartitionWeight ε 0 0 0 sqrtU 0 ν₂ 0 1 1 0 (β / k) (k := k) =
      hubbardPartitionWeight ε 0 0 0 sqrtU 0 ν₂ 0 1 1 1 (β / k) (k := k) :=
    funext fun ω ↦ hubbardPartitionWeight_indep_eps3 ε 0 0 0 sqrtU 0 ν₂ 1 1 0 1 (β / k) ω
  rw [hindep]
  exact integral_re_pos_of_nonneg hint
    (fun ω ↦ by rw [← hindep]; exact (hubbardPartitionWeight_nonneg_w2_halfFilling_repul P hε_off hu
      (β / k) sqrtU ν₂ hsqrtU hν₂ ω).1)
    (fun ω ↦ by rw [← hindep]; exact (hubbardPartitionWeight_nonneg_w2_halfFilling_repul P hε_off hu
      (β / k) sqrtU ν₂ hsqrtU hν₂ ω).2)
    (ae_hubbardPartitionWeight_ne_zero ε 0 0 0 sqrtU 0 ν₂ 0 1 1 1 (β / k) k)

end TracePositivity

end Papers.arxiv_2511_13581
