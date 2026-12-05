module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyuan Cai, Sulaiman A. Alghunaim, Ali H.
   Sayed, "DAMA: A Unified Accelerated Approach for Decentralized Nonconvex Minimax
   Optimization-Part I: Algorithm Development and Results", arXiv:2512.13920,
   https://arxiv.org/abs/2512.13920. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13920.GraceAgentMoments
public import Papers.arxiv_2512_13920.GraceIncrementMoments
public import Papers.arxiv_2512_13920.TrajectoryPotentials
public import Papers.arxiv_2512_13920.TransformedRecursion

/-!
# Expectation-Domain Trajectory Potential and Coupled-Error Bounds

Bochner expectation telescoping bounds for the stochastic Algorithm 4 (**DAMA**) trajectory
`damaStochasticRun`: similarity conditioning constant `qPiFactor`, `L²(μ)` regularity along the
finite-horizon run, expectation-domain primal-dual potential telescoping (`sum_grad_sq_damaRun_le`),
and expectation-domain coupled-error telescoping (`sum_coupledError_damaRun_le`).

## Main declarations

* `qPiFactor`, `qPiFactor_def`, `qPiFactor_nonneg`: similarity conditioning constant
  `max ‖Q̂_x‖² ‖Q̂_y‖² * max ‖Q̂_x⁻¹‖² ‖Q̂_y⁻¹‖²`.
* `invLamMinBSq_nonneg`: nonnegativity of `invLamMinBSq W M` under `CombinationMatrixAssumption`.
* `sum_grad_sq_damaRun_le`: finite-horizon expectation telescoping of primal-dual potential gaps,
  gradient norms, centroid consensus drift, and centroid **GRACE** errors.
* `sum_coupledError_damaRun_le`: finite-horizon expectation telescoping of consensus disagreement
  `∑ C_i` and iterate increments `∑ ΔXY_i` via the transformed coupled-error recursion.

## Source correspondence

* `arXiv:2512.13920v1` (`Part_I_Arxiv.tex`, Section 3.3, lines 1623–1663): Theorem 1.

## Formalization Notes

None (auxiliary trajectory expectation bounds supporting `MainTheorem.lean`).
-/

public section

namespace Papers.arxiv_2512_13920

open MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace Matrix.Norms.L2Operator

noncomputable section

/-! ### 1. Similarity Conditioning & Spectral Positivity -/

section Conditioning

variable {K d₁ d₂ : ℕ}

/-- Similarity conditioning constant
`max {‖Sx.QHat‖², ‖Sy.QHat‖²} * max {‖Sx.QHatInv‖², ‖Sy.QHatInv‖²}`. -/
def qPiFactor (W : Matrix (Fin K) (Fin K) ℝ) (M : CombinationMatrices K d₁ d₂)
    (Sx : TransitionSimilarity (modeLamAx W M) (modeLamCx W M) (modeLamBx W M) (d := d₁))
    (Sy : TransitionSimilarity (modeLamAy W M) (modeLamCy W M) (modeLamBy W M) (d := d₂)) : ℝ :=
  max (‖Sx.QHat‖ ^ 2) (‖Sy.QHat‖ ^ 2) * max (‖Sx.QHatInv‖ ^ 2) (‖Sy.QHatInv‖ ^ 2)

theorem qPiFactor_def (W : Matrix (Fin K) (Fin K) ℝ) (M : CombinationMatrices K d₁ d₂)
    (Sx : TransitionSimilarity (modeLamAx W M) (modeLamCx W M) (modeLamBx W M) (d := d₁))
    (Sy : TransitionSimilarity (modeLamAy W M) (modeLamCy W M) (modeLamBy W M) (d := d₂)) :
    qPiFactor W M Sx Sy =
      max (‖Sx.QHat‖ ^ 2) (‖Sy.QHat‖ ^ 2) * max (‖Sx.QHatInv‖ ^ 2) (‖Sy.QHatInv‖ ^ 2) := by rfl

theorem qPiFactor_nonneg (W : Matrix (Fin K) (Fin K) ℝ) (M : CombinationMatrices K d₁ d₂)
    (Sx : TransitionSimilarity (modeLamAx W M) (modeLamCx W M) (modeLamBx W M) (d := d₁))
    (Sy : TransitionSimilarity (modeLamAy W M) (modeLamCy W M) (modeLamBy W M) (d := d₂)) :
    0 ≤ qPiFactor W M Sx Sy :=
  mul_nonneg (le_trans (sq_nonneg _) (le_max_left _ _))
    (le_trans (sq_nonneg _) (le_max_left _ _))

theorem invLamMinBSq_nonneg [NeZero d₁] {W : Matrix (Fin K) (Fin K) ℝ}
    {M : CombinationMatrices K d₁ d₂} (hM : CombinationMatrixAssumption W M) :
    0 ≤ invLamMinBSq W M :=
  le_trans (sq_nonneg _) (norm_modeDiagMat_inv_modeLamBx_sq_le hM)

end Conditioning

/-! ### 2. `L²(μ)` Trajectory Regularity & Potential Telescoping -/

section TrajectoryExpectations

private def stackTwoFstCLM (ι : Type*) [Fintype ι] :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ (Fin 2 × ι) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ stackTwoVec u 0
      map_add' := fun u₁ u₂ ↦ by rw [← stackTwoVec_add, add_zero]
      map_smul' := fun c u ↦ by rw [← stackTwoVec_smul, smul_zero]; rfl }

private def stackTwoSndCLM (ι : Type*) [Fintype ι] :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ (Fin 2 × ι) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ stackTwoVec 0 v
      map_add' := fun v₁ v₂ ↦ by rw [← stackTwoVec_add, zero_add]
      map_smul' := fun c v ↦ by rw [← stackTwoVec_smul, smul_zero]; rfl }

private lemma memLp_stackTwoVec {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype ι]
    {u v : Ω → EuclideanSpace ℝ ι} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    MemLp (fun ω ↦ stackTwoVec (u ω) (v ω)) 2 μ := by
  have heq : (fun ω ↦ stackTwoVec (u ω) (v ω)) =
      fun ω ↦ stackTwoFstCLM ι (u ω) + stackTwoSndCLM ι (v ω) := by
    ext ω ⟨r, q⟩; fin_cases r <;> simp [stackTwoFstCLM, stackTwoSndCLM]
  rw [heq]
  exact (hu.continuousLinearMap_comp (stackTwoFstCLM ι)).add
    (hv.continuousLinearMap_comp (stackTwoSndCLM ι))

private lemma integrable_norm_sq_add_sq {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {f : Ω → E} {g : Ω → F}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2 + ‖g ω‖ ^ 2) μ :=
  (integrable_norm_sq_of_memLp hf).add (integrable_norm_sq_of_memLp hg)

private structure RunLpAt {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {K d₁ d₂ b₀ B b : ℕ} (μ : Measure Ω) (W : Matrix (Fin K) (Fin K) ℝ)
    (M : CombinationMatrices K d₁ d₂)
    (Sx : TransitionSimilarity (modeLamAx W M) (modeLamCx W M) (modeLamBx W M) (d := d₁))
    (Sy : TransitionSimilarity (modeLamAy W M) (modeLamCy W M) (modeLamBy W M) (d := d₂))
    (gradXQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁)
    (gradYQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂)
    (gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁)
    (gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂)
    (gx : LocalVec d₁ → LocalVec d₂ → LocalVec d₁) (gy : LocalVec d₁ → LocalVec d₂ → LocalVec d₂)
    (μx μy β : ℝ) (inp : DamaRandomInputs Ω Ξ K d₁ d₂ b₀ B b) (i : ℕ) : Prop where
  xc : MemLp (fun ω ↦ centroid (damaRunState M gradXQ gradYQ μx μy β inp i ω).x) 2 μ
  yc : MemLp (fun ω ↦ centroid (damaRunState M gradXQ gradYQ μx μy β inp i ω).y) 2 μ
  mcx : MemLp (fun ω ↦ centroid (damaRunMx M gradXQ gradYQ μx μy β inp i ω)) 2 μ
  mcy : MemLp (fun ω ↦ centroid (damaRunMy M gradXQ gradYQ μx μy β inp i ω)) 2 μ
  gxC : MemLp (fun ω ↦ gx (centroid (damaRunState M gradXQ gradYQ μx μy β inp i ω).x)
    (centroid (damaRunState M gradXQ gradYQ μx μy β inp i ω).y)) 2 μ
  gyC : MemLp (fun ω ↦ gy (centroid (damaRunState M gradXQ gradYQ μx μy β inp i ω).x)
    (centroid (damaRunState M gradXQ gradYQ μx μy β inp i ω).y)) 2 μ
  gxErr : MemLp (fun ω ↦ gx (centroid (damaRunState M gradXQ gradYQ μx μy β inp i ω).x)
      (centroid (damaRunState M gradXQ gradYQ μx μy β inp i ω).y) -
    centroid (damaRunMx M gradXQ gradYQ μx μy β inp i ω)) 2 μ
  gyErr : MemLp (fun ω ↦ gy (centroid (damaRunState M gradXQ gradYQ μx μy β inp i ω).x)
      (centroid (damaRunState M gradXQ gradYQ μx μy β inp i ω).y) -
    centroid (damaRunMy M gradXQ gradYQ μx μy β inp i ω)) 2 μ
  disX : MemLp (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp i ω).x -
    consensusVec K (centroid (damaRunState M gradXQ gradYQ μx μy β inp i ω).x)) 2 μ
  disY : MemLp (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp i ω).y -
    consensusVec K (centroid (damaRunState M gradXQ gradYQ μx μy β inp i ω).y)) 2 μ
  errX : MemLp (fun ω ↦ coupledErrorX W M Sx 1
    (damaRunState M gradXQ gradYQ μx μy β inp i ω).x
    (auxZx M μx (damaRunState M gradXQ gradYQ μx μy β inp i ω)
      (damaRunMx M gradXQ gradYQ μx μy β inp i ω))) 2 μ
  errY : MemLp (fun ω ↦ coupledErrorY W M Sy 1
    (damaRunState M gradXQ gradYQ μx μy β inp i ω).y
    (auxZy M μy (damaRunState M gradXQ gradYQ μx μy β inp i ω)
      (damaRunMy M gradXQ gradYQ μx μy β inp i ω))) 2 μ
  cErrX : MemLp (fun ω ↦ centroidGradErrX gradXJ (damaRunMx M gradXQ gradYQ μx μy β inp i ω)
    (damaRunState M gradXQ gradYQ μx μy β inp i ω).x
    (damaRunState M gradXQ gradYQ μx μy β inp i ω).y) 2 μ
  cErrY : MemLp (fun ω ↦ centroidGradErrY gradYJ (damaRunMy M gradXQ gradYQ μx μy β inp i ω)
    (damaRunState M gradXQ gradYQ μx μy β inp i ω).x
    (damaRunState M gradXQ gradYQ μx μy β inp i ω).y) 2 μ

private lemma runLpAt_of_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {K d₁ d₂ b₀ B b : ℕ} [NeZero K] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν_data : Fin K → Measure Ξ} {W : Matrix (Fin K) (Fin K) ℝ}
    {M : CombinationMatrices K d₁ d₂}
    (Sx : TransitionSimilarity (modeLamAx W M) (modeLamCx W M) (modeLamBx W M) (d := d₁))
    (Sy : TransitionSimilarity (modeLamAy W M) (modeLamCy W M) (modeLamBy W M) (d := d₂))
    {gradXQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁}
    {gradYQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂}
    {gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁}
    {gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {gx : LocalVec d₁ → LocalVec d₂ → LocalVec d₁} {gy : LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {μx μy β p L_f σ : ℝ} {isOnline : Bool} {T : ℕ} {inp : DamaRandomInputs Ω Ξ K d₁ d₂ b₀ B b}
    (hO : LocalOracleAssumption ν_data gradXQ gradYQ gradXJ gradYJ L_f σ)
    (hS : DamaStochasticSampling μ ν_data M gradXQ gradYQ gradXJ gradYJ μx μy β p isOnline T inp)
    (hgx : ∀ x y, gx x y = (K : ℝ)⁻¹ • ∑ k, gradXJ k x y)
    (hgy : ∀ x y, gy x y = (K : ℝ)⁻¹ • ∑ k, gradYJ k x y)
    {i : ℕ} (hi : i ≤ T) :
    RunLpAt μ W M Sx Sy gradXQ gradYQ gradXJ gradYJ gx gy μx μy β inp i := by
  have hs := memLp_damaStochasticRun hO hS i hi
  have hLf : 0 ≤ L_f := ((localOracleAssumption_iff _ _ _ _ _ _ _).1 hO).2.1.le
  have hLipXJ := fun k x₁ x₂ y₁ y₂ ↦ (norm_localGrad_sub_sq_le_of_localOracle hO k x₁ x₂ y₁ y₂).1
  have hLipYJ := fun k x₁ x₂ y₁ y₂ ↦ (norm_localGrad_sub_sq_le_of_localOracle hO k x₁ x₂ y₁ y₂).2
  have hxc := memLp_centroid hs.1; have hyc := memLp_centroid hs.2.1
  have hmcx := memLp_centroid hs.2.2.2.2.1; have hmcy := memLp_centroid hs.2.2.2.2.2
  have hgxC := memLp_of_localLip_sq hLf (norm_avg_sub_sq_le hgx hLipXJ) hxc hyc
  have hgyC := memLp_of_localLip_sq hLf (norm_avg_sub_sq_le hgy hLipYJ) hxc hyc
  have hdisX : MemLp (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp i ω).x -
      consensusVec K (centroid (damaRunState M gradXQ gradYQ μx μy β inp i ω).x)) 2 μ := by
    simp_rw [← matAct_consensusMat]; exact hs.1.sub (memLp_matAct (consensusMat K d₁) hs.1)
  have hdisY : MemLp (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp i ω).y -
      consensusVec K (centroid (damaRunState M gradXQ gradYQ μx μy β inp i ω).y)) 2 μ := by
    simp_rw [← matAct_consensusMat]; exact hs.2.1.sub (memLp_matAct (consensusMat K d₂) hs.2.1)
  have hZx : MemLp (fun ω ↦ auxZx M μx (damaRunState M gradXQ gradYQ μx μy β inp i ω)
      (damaRunMx M gradXQ gradYQ μx μy β inp i ω)) 2 μ := by
    simp only [auxZx_def]
    exact (((memLp_matAct M.matAx hs.2.2.2.2.1).const_smul μx).add
      (memLp_matAct M.matBx hs.2.2.1)).sub (memLp_matAct (M.matBx ^ 2) hs.1)
  have hZy : MemLp (fun ω ↦ auxZy M μy (damaRunState M gradXQ gradYQ μx μy β inp i ω)
      (damaRunMy M gradXQ gradYQ μx μy β inp i ω)) 2 μ := by
    simp only [auxZy_def]
    exact (((memLp_matAct M.matAy hs.2.2.2.2.2).const_smul μy).neg.add
      (memLp_matAct M.matBy hs.2.2.2.1)).sub (memLp_matAct (M.matBy ^ 2) hs.2.1)
  have herrX : MemLp (fun ω ↦ coupledErrorX W M Sx 1
      (damaRunState M gradXQ gradYQ μx μy β inp i ω).x
      (auxZx M μx (damaRunState M gradXQ gradYQ μx μy β inp i ω)
        (damaRunMx M gradXQ gradYQ μx μy β inp i ω))) 2 μ := by
    simp only [coupledErrorX_def, inv_one, one_smul]
    exact memLp_matAct Sx.QHatInv <| memLp_stackTwoVec (memLp_matAct (UHatBlock W d₁)ᵀ hs.1)
      (memLp_matAct (invModeDiagBx W M) (memLp_matAct (UHatBlock W d₁)ᵀ hZx))
  have herrY : MemLp (fun ω ↦ coupledErrorY W M Sy 1
      (damaRunState M gradXQ gradYQ μx μy β inp i ω).y
      (auxZy M μy (damaRunState M gradXQ gradYQ μx μy β inp i ω)
        (damaRunMy M gradXQ gradYQ μx μy β inp i ω))) 2 μ := by
    simp only [coupledErrorY_def, inv_one, one_smul]
    exact memLp_matAct Sy.QHatInv <| memLp_stackTwoVec (memLp_matAct (UHatBlock W d₂)ᵀ hs.2.1)
      (memLp_matAct (invModeDiagBy W M) (memLp_matAct (UHatBlock W d₂)ᵀ hZy))
  have hstX : MemLp (fun ω ↦ stackedGradX gradXJ
      (damaRunState M gradXQ gradYQ μx μy β inp i ω).x
      (damaRunState M gradXQ gradYQ μx μy β inp i ω).y) 2 μ := by
    simp only [stackedGradX_def]
    exact memLp_blockCol fun k ↦ memLp_of_localLip_sq hLf (hLipXJ k)
      (memLp_blockSlice hs.1 k) (memLp_blockSlice hs.2.1 k)
  have hstY : MemLp (fun ω ↦ stackedGradY gradYJ
      (damaRunState M gradXQ gradYQ μx μy β inp i ω).x
      (damaRunState M gradXQ gradYQ μx μy β inp i ω).y) 2 μ := by
    simp only [stackedGradY_def]
    exact memLp_blockCol fun k ↦ memLp_of_localLip_sq hLf (hLipYJ k)
      (memLp_blockSlice hs.1 k) (memLp_blockSlice hs.2.1 k)
  have hcErrX : MemLp (fun ω ↦ centroidGradErrX gradXJ (damaRunMx M gradXQ gradYQ μx μy β inp i ω)
      (damaRunState M gradXQ gradYQ μx μy β inp i ω).x
      (damaRunState M gradXQ gradYQ μx μy β inp i ω).y) 2 μ := by
    simp only [centroidGradErrX_def]; exact memLp_centroid (hs.2.2.2.2.1.sub hstX)
  have hcErrY : MemLp (fun ω ↦ centroidGradErrY gradYJ (damaRunMy M gradXQ gradYQ μx μy β inp i ω)
      (damaRunState M gradXQ gradYQ μx μy β inp i ω).x
      (damaRunState M gradXQ gradYQ μx μy β inp i ω).y) 2 μ := by
    simp only [centroidGradErrY_def]; exact memLp_centroid (hs.2.2.2.2.2.sub hstY)
  exact ⟨hxc, hyc, hmcx, hmcy, hgxC, hgyC, hgxC.sub hmcx, hgyC.sub hmcy, hdisX, hdisY,
    herrX, herrY, hcErrX, hcErrY⟩

private lemma integral_finset_sum_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} {T : ℕ} (hf : ∀ i < T, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ Finset.range T, f i ω ∂μ = ∑ i ∈ Finset.range T, ∫ ω, f i ω ∂μ :=
  integral_finsetSum (Finset.range T) fun i hi ↦ hf i (Finset.mem_range.mp hi)

/-- Finite-horizon expectation-domain primal-dual potential telescoping along `damaStochasticRun`,
combining `sum_grad_sq_le_of_primalDual_trajectory_of_le` with consensus gradient drift bounds. -/
theorem sum_grad_sq_damaRun_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {K d₁ d₂ b₀ B b : ℕ} [NeZero K] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν_data : Fin K → Measure Ξ} {W : Matrix (Fin K) (Fin K) ℝ}
    {M : CombinationMatrices K d₁ d₂}
    (Sx : TransitionSimilarity (modeLamAx W M) (modeLamCx W M) (modeLamBx W M) (d := d₁))
    (Sy : TransitionSimilarity (modeLamAy W M) (modeLamCy W M) (modeLamBy W M) (d := d₂))
    {J : LocalVec d₁ → LocalVec d₂ → ℝ}
    {gradXQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁}
    {gradYQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂}
    {gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁}
    {gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {gx : LocalVec d₁ → LocalVec d₂ → LocalVec d₁} {gy : LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {μx μy β p L_f ν σ : ℝ} {isOnline : Bool} {T : ℕ}
    {inp : DamaRandomInputs Ω Ξ K d₁ d₂ b₀ B b}
    (hO : LocalOracleAssumption ν_data gradXQ gradYQ gradXJ gradYJ L_f σ)
    (hS : DamaStochasticSampling μ ν_data M gradXQ gradYQ gradXJ gradYJ μx μy β p isOnline T inp)
    (hM : CombinationMatrixAssumption W M)
    (hgx : ∀ x y, gx x y = (K : ℝ)⁻¹ • ∑ k, gradXJ k x y)
    (hgy : ∀ x y, gy x y = (K : ℝ)⁻¹ • ∑ k, gradYJ k x y)
    (hCost : CostFunctionAssumption J gx gy ν) (hνLf : ν ≤ L_f)
    (hμx_pos : 0 < μx) (hμy_pos : 0 < μy)
    (hμy_le : μy ≤ min (1 / (4 * L_f)) (1 / (4 * ν)))
    (hμx_le : μx ≤ μy / (32 * conditionNumber L_f ν ^ 2)) :
    let s := damaRunState M gradXQ gradYQ μx μy β inp
    let Mx := damaRunMx M gradXQ gradYQ μx μy β inp
    let My := damaRunMy M gradXQ gradYQ μx μy β inp
    let κ := conditionNumber L_f ν
    let C := fun i ↦ (K : ℝ)⁻¹ * ∫ ω, (‖(s i ω).x - consensusVec K (centroid (s i ω).x)‖ ^ 2 +
      ‖(s i ω).y - consensusVec K (centroid (s i ω).y)‖ ^ 2) ∂μ
    let SxE := fun i ↦ ∫ ω, ‖centroidGradErrX gradXJ (Mx i ω) (s i ω).x (s i ω).y‖ ^ 2 ∂μ
    let SyE := fun i ↦ ∫ ω, ‖centroidGradErrY gradYJ (My i ω) (s i ω).x (s i ω).y‖ ^ 2 ∂μ
    (μx / 4) * ∑ i ∈ Finset.range T,
        ((∫ ω, ‖gx (centroid (s i ω).x) (centroid (s i ω).y)‖ ^ 2 ∂μ) +
          (∫ ω, ‖gy (centroid (s i ω).x) (centroid (s i ω).y)‖ ^ 2 ∂μ)) +
        (μx / 8) * ∑ i ∈ Finset.range T, ∫ ω, ‖centroid (Mx i ω)‖ ^ 2 ∂μ +
        (3 / 2 * κ ^ 2 * μx) * ∑ i ∈ Finset.range T, ∫ ω, ‖centroid (My i ω)‖ ^ 2 ∂μ ≤
      (∫ ω, envelopeGap J (centroid (inp.init ω).x) ∂μ) +
        (12 * κ ^ 2 * (μx / μy)) *
          (∫ ω, dualSuboptGap J (centroid (inp.init ω).x) (centroid (inp.init ω).y) ∂μ) +
        14 * κ ^ 2 * μx * L_f ^ 2 * ∑ i ∈ Finset.range T, C i +
        12 * κ ^ 2 * μx * (∑ i ∈ Finset.range T, SxE i + ∑ i ∈ Finset.range T, SyE i) := by
  dsimp only
  set s := damaRunState M gradXQ gradYQ μx μy β inp
  set Mx := damaRunMx M gradXQ gradYQ μx μy β inp
  set My := damaRunMy M gradXQ gradYQ μx μy β inp
  set κ := conditionNumber L_f ν
  set α : ℝ := 12 * κ ^ 2 * (μx / μy)
  have hLf : 0 < L_f := ((localOracleAssumption_iff _ _ _ _ _ _ _).1 hO).2.1
  have hν : 0 < ν := ((costFunctionAssumption_iff J gx gy ν).1 hCost).1
  have hκ1 : 1 ≤ κ := by dsimp [κ]; rw [conditionNumber_def, one_le_div hν]; exact hνLf
  have hκ2 : 1 ≤ κ ^ 2 := by nlinarith only [hκ1]
  have hLipXJ := fun k x₁ x₂ y₁ y₂ ↦ (norm_localGrad_sub_sq_le_of_localOracle hO k x₁ x₂ y₁ y₂).1
  have hLipYJ := fun k x₁ x₂ y₁ y₂ ↦ (norm_localGrad_sub_sq_le_of_localOracle hO k x₁ x₂ y₁ y₂).2
  have hLipGx := norm_avg_sub_sq_le hgx hLipXJ
  have hLipGy := norm_avg_sub_sq_le hgy hLipYJ
  have hLp : ∀ i ≤ T, RunLpAt μ W M Sx Sy gradXQ gradYQ gradXJ gradYJ gx gy μx μy β inp i :=
    fun i hi ↦ runLpAt_of_le Sx Sy hO hS hgx hgy hi
  have hpt : ∀ ω, (μx / 4) * ∑ i ∈ Finset.range T,
        (‖gx (centroid (s i ω).x) (centroid (s i ω).y)‖ ^ 2 +
          ‖gy (centroid (s i ω).x) (centroid (s i ω).y)‖ ^ 2) +
        (μx / 8) * ∑ i ∈ Finset.range T, ‖centroid (Mx i ω)‖ ^ 2 +
        (α * μy / 8) * ∑ i ∈ Finset.range T, ‖centroid (My i ω)‖ ^ 2 ≤
      envelopeGap J (centroid (inp.init ω).x) +
        α * dualSuboptGap J (centroid (inp.init ω).x) (centroid (inp.init ω).y) +
        μx * ∑ i ∈ Finset.range T,
          ‖gx (centroid (s i ω).x) (centroid (s i ω).y) - centroid (Mx i ω)‖ ^ 2 +
        (α * μy / 2) * ∑ i ∈ Finset.range T,
          ‖gy (centroid (s i ω).x) (centroid (s i ω).y) - centroid (My i ω)‖ ^ 2 := by
    intro ω
    let xSeq : ℕ → LocalVec d₁ := fun i ↦ centroid (s i ω).x
    let ySeq : ℕ → LocalVec d₂ := fun i ↦ centroid (s i ω).y
    let mxSeq : ℕ → LocalVec d₁ := fun i ↦ centroid (Mx i ω)
    let mySeq : ℕ → LocalVec d₂ := fun i ↦ centroid (My i ω)
    have hx_step : ∀ i < T, xSeq (i + 1) = xSeq i - μx • mxSeq i := fun i _ ↦ by
      dsimp only [xSeq, mxSeq, s, Mx]
      simp_rw [damaRunState_eq_damaTrajectory]
      exact centroid_damaTrajectory_x_succ hM μx μy (inp.init ω)
        (fun t ↦ Mx t ω) (fun t ↦ My t ω) i
    have hy_step : ∀ i < T, ySeq (i + 1) = ySeq i + μy • mySeq i := fun i _ ↦ by
      dsimp only [ySeq, mySeq, s, My]
      simp_rw [damaRunState_eq_damaTrajectory]
      exact centroid_damaTrajectory_y_succ hM μx μy (inp.init ω)
        (fun t ↦ Mx t ω) (fun t ↦ My t ω) i
    simpa only [xSeq, ySeq, mxSeq, mySeq, s, damaRunState_zero] using
      sum_grad_sq_le_of_primalDual_trajectory_of_le hCost hLf hνLf hLipGx hLipGy
        hμx_pos hμy_pos hμy_le hμx_le hx_step hy_step
  have hLp0 := hLp 0 (Nat.zero_le T)
  have hint_G : ∀ i < T, Integrable (fun ω ↦
      ‖gx (centroid (s i ω).x) (centroid (s i ω).y)‖ ^ 2 +
        ‖gy (centroid (s i ω).x) (centroid (s i ω).y)‖ ^ 2) μ := fun i hi ↦
    integrable_norm_sq_add_sq (hLp i hi.le).gxC (hLp i hi.le).gyC
  have hint_Mcx : ∀ i < T, Integrable (fun ω ↦ ‖centroid (Mx i ω)‖ ^ 2) μ := fun i hi ↦
    integrable_norm_sq_of_memLp (hLp i hi.le).mcx
  have hint_Mcy : ∀ i < T, Integrable (fun ω ↦ ‖centroid (My i ω)‖ ^ 2) μ := fun i hi ↦
    integrable_norm_sq_of_memLp (hLp i hi.le).mcy
  have hint_ex : ∀ i < T, Integrable (fun ω ↦
      ‖gx (centroid (s i ω).x) (centroid (s i ω).y) - centroid (Mx i ω)‖ ^ 2) μ := fun i hi ↦
    integrable_norm_sq_of_memLp (hLp i hi.le).gxErr
  have hint_ey : ∀ i < T, Integrable (fun ω ↦
      ‖gy (centroid (s i ω).x) (centroid (s i ω).y) - centroid (My i ω)‖ ^ 2) μ := fun i hi ↦
    integrable_norm_sq_of_memLp (hLp i hi.le).gyErr
  have hint_env : Integrable (fun ω ↦ envelopeGap J (centroid (inp.init ω).x)) μ := by
    simpa only [s, damaRunState_zero] using
      integrable_envelopeGap_of_memLp hCost hLf.le hLipGx hLipGy hLp0.xc
  have hint_dual : Integrable (fun ω ↦
      dualSuboptGap J (centroid (inp.init ω).x) (centroid (inp.init ω).y)) μ := by
    simpa only [s, damaRunState_zero] using
      integrable_dualSuboptGap_of_memLp hCost hLf.le hLipGx hLipGy hLp0.xc hLp0.yc
  have hI_G : Integrable (fun ω ↦ ∑ i ∈ Finset.range T,
      (‖gx (centroid (s i ω).x) (centroid (s i ω).y)‖ ^ 2 +
        ‖gy (centroid (s i ω).x) (centroid (s i ω).y)‖ ^ 2)) μ :=
    integrable_finsetSum (Finset.range T) fun i hi ↦ hint_G i (Finset.mem_range.mp hi)
  have hI_Mcx : Integrable (fun ω ↦ ∑ i ∈ Finset.range T, ‖centroid (Mx i ω)‖ ^ 2) μ :=
    integrable_finsetSum (Finset.range T) fun i hi ↦ hint_Mcx i (Finset.mem_range.mp hi)
  have hI_Mcy : Integrable (fun ω ↦ ∑ i ∈ Finset.range T, ‖centroid (My i ω)‖ ^ 2) μ :=
    integrable_finsetSum (Finset.range T) fun i hi ↦ hint_Mcy i (Finset.mem_range.mp hi)
  have hI_ex : Integrable (fun ω ↦ ∑ i ∈ Finset.range T,
      ‖gx (centroid (s i ω).x) (centroid (s i ω).y) - centroid (Mx i ω)‖ ^ 2) μ :=
    integrable_finsetSum (Finset.range T) fun i hi ↦ hint_ex i (Finset.mem_range.mp hi)
  have hI_ey : Integrable (fun ω ↦ ∑ i ∈ Finset.range T,
      ‖gy (centroid (s i ω).x) (centroid (s i ω).y) - centroid (My i ω)‖ ^ 2) μ :=
    integrable_finsetSum (Finset.range T) fun i hi ↦ hint_ey i (Finset.mem_range.mp hi)
  have hIG_c : Integrable (fun ω ↦ (μx / 4) * ∑ i ∈ Finset.range T,
      (‖gx (centroid (s i ω).x) (centroid (s i ω).y)‖ ^ 2 +
        ‖gy (centroid (s i ω).x) (centroid (s i ω).y)‖ ^ 2)) μ := hI_G.const_mul (μx / 4)
  have hIMcx_c : Integrable (fun ω ↦ (μx / 8) * ∑ i ∈ Finset.range T,
      ‖centroid (Mx i ω)‖ ^ 2) μ := hI_Mcx.const_mul (μx / 8)
  have hIMcy_c : Integrable (fun ω ↦ (α * μy / 8) * ∑ i ∈ Finset.range T,
      ‖centroid (My i ω)‖ ^ 2) μ := hI_Mcy.const_mul (α * μy / 8)
  have hIL12 : Integrable (fun ω ↦ (μx / 4) * ∑ i ∈ Finset.range T,
        (‖gx (centroid (s i ω).x) (centroid (s i ω).y)‖ ^ 2 +
          ‖gy (centroid (s i ω).x) (centroid (s i ω).y)‖ ^ 2) +
      (μx / 8) * ∑ i ∈ Finset.range T, ‖centroid (Mx i ω)‖ ^ 2) μ := hIG_c.add hIMcx_c
  have hintL : Integrable (fun ω ↦ (μx / 4) * ∑ i ∈ Finset.range T,
        (‖gx (centroid (s i ω).x) (centroid (s i ω).y)‖ ^ 2 +
          ‖gy (centroid (s i ω).x) (centroid (s i ω).y)‖ ^ 2) +
      (μx / 8) * ∑ i ∈ Finset.range T, ‖centroid (Mx i ω)‖ ^ 2 +
      (α * μy / 8) * ∑ i ∈ Finset.range T, ‖centroid (My i ω)‖ ^ 2) μ := hIL12.add hIMcy_c
  have hIdual_c : Integrable (fun ω ↦
      α * dualSuboptGap J (centroid (inp.init ω).x) (centroid (inp.init ω).y)) μ :=
    hint_dual.const_mul α
  have hIex_c : Integrable (fun ω ↦ μx * ∑ i ∈ Finset.range T,
      ‖gx (centroid (s i ω).x) (centroid (s i ω).y) - centroid (Mx i ω)‖ ^ 2) μ :=
    hI_ex.const_mul μx
  have hIey_c : Integrable (fun ω ↦ (α * μy / 2) * ∑ i ∈ Finset.range T,
      ‖gy (centroid (s i ω).x) (centroid (s i ω).y) - centroid (My i ω)‖ ^ 2) μ :=
    hI_ey.const_mul (α * μy / 2)
  have hIR12 : Integrable (fun ω ↦ envelopeGap J (centroid (inp.init ω).x) +
      α * dualSuboptGap J (centroid (inp.init ω).x) (centroid (inp.init ω).y)) μ :=
    hint_env.add hIdual_c
  have hIR123 : Integrable (fun ω ↦ envelopeGap J (centroid (inp.init ω).x) +
      α * dualSuboptGap J (centroid (inp.init ω).x) (centroid (inp.init ω).y) +
      μx * ∑ i ∈ Finset.range T,
        ‖gx (centroid (s i ω).x) (centroid (s i ω).y) - centroid (Mx i ω)‖ ^ 2) μ :=
    hIR12.add hIex_c
  have hintR : Integrable (fun ω ↦ envelopeGap J (centroid (inp.init ω).x) +
      α * dualSuboptGap J (centroid (inp.init ω).x) (centroid (inp.init ω).y) +
      μx * ∑ i ∈ Finset.range T,
        ‖gx (centroid (s i ω).x) (centroid (s i ω).y) - centroid (Mx i ω)‖ ^ 2 +
      (α * μy / 2) * ∑ i ∈ Finset.range T,
        ‖gy (centroid (s i ω).x) (centroid (s i ω).y) - centroid (My i ω)‖ ^ 2) μ :=
    hIR123.add hIey_c
  have hmono := integral_mono hintL hintR hpt
  have hL_eq : ∫ ω, ((μx / 4) * ∑ i ∈ Finset.range T,
        (‖gx (centroid (s i ω).x) (centroid (s i ω).y)‖ ^ 2 +
          ‖gy (centroid (s i ω).x) (centroid (s i ω).y)‖ ^ 2) +
        (μx / 8) * ∑ i ∈ Finset.range T, ‖centroid (Mx i ω)‖ ^ 2 +
        (α * μy / 8) * ∑ i ∈ Finset.range T, ‖centroid (My i ω)‖ ^ 2) ∂μ =
      (μx / 4) * ∑ i ∈ Finset.range T, ∫ ω,
        (‖gx (centroid (s i ω).x) (centroid (s i ω).y)‖ ^ 2 +
          ‖gy (centroid (s i ω).x) (centroid (s i ω).y)‖ ^ 2) ∂μ +
        (μx / 8) * ∑ i ∈ Finset.range T, ∫ ω, ‖centroid (Mx i ω)‖ ^ 2 ∂μ +
        (α * μy / 8) * ∑ i ∈ Finset.range T, ∫ ω, ‖centroid (My i ω)‖ ^ 2 ∂μ := by
    rw [integral_add hIL12 hIMcy_c, integral_add hIG_c hIMcx_c,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_finset_sum_integrable hint_G, integral_finset_sum_integrable hint_Mcx,
      integral_finset_sum_integrable hint_Mcy]
  have hR_eq : ∫ ω, (envelopeGap J (centroid (inp.init ω).x) +
        α * dualSuboptGap J (centroid (inp.init ω).x) (centroid (inp.init ω).y) +
        μx * ∑ i ∈ Finset.range T,
          ‖gx (centroid (s i ω).x) (centroid (s i ω).y) - centroid (Mx i ω)‖ ^ 2 +
        (α * μy / 2) * ∑ i ∈ Finset.range T,
          ‖gy (centroid (s i ω).x) (centroid (s i ω).y) - centroid (My i ω)‖ ^ 2) ∂μ =
      (∫ ω, envelopeGap J (centroid (inp.init ω).x) ∂μ) +
        α * (∫ ω, dualSuboptGap J (centroid (inp.init ω).x) (centroid (inp.init ω).y) ∂μ) +
        μx * ∑ i ∈ Finset.range T,
          ∫ ω, ‖gx (centroid (s i ω).x) (centroid (s i ω).y) - centroid (Mx i ω)‖ ^ 2 ∂μ +
        (α * μy / 2) * ∑ i ∈ Finset.range T,
          ∫ ω, ‖gy (centroid (s i ω).x) (centroid (s i ω).y) - centroid (My i ω)‖ ^ 2 ∂μ := by
    rw [integral_add hIR123 hIey_c, integral_add hIR12 hIex_c, integral_add hint_env hIdual_c,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_finset_sum_integrable hint_ex, integral_finset_sum_integrable hint_ey]
  rw [hL_eq, hR_eq] at hmono
  have hα_μy : α * μy = 12 * κ ^ 2 * μx := by dsimp [α]; field_simp [hμy_pos.ne']
  have hG_eq : ∀ i ∈ Finset.range T, ∫ ω, (‖gx (centroid (s i ω).x) (centroid (s i ω).y)‖ ^ 2 +
        ‖gy (centroid (s i ω).x) (centroid (s i ω).y)‖ ^ 2) ∂μ =
      (∫ ω, ‖gx (centroid (s i ω).x) (centroid (s i ω).y)‖ ^ 2 ∂μ) +
        (∫ ω, ‖gy (centroid (s i ω).x) (centroid (s i ω).y)‖ ^ 2 ∂μ) := fun i hi ↦
    integral_add (integrable_norm_sq_of_memLp (hLp i (Finset.mem_range.mp hi).le).gxC)
      (integrable_norm_sq_of_memLp (hLp i (Finset.mem_range.mp hi).le).gyC)
  have hx_err : ∀ i < T, ∫ ω, ‖gx (centroid (s i ω).x) (centroid (s i ω).y) -
        centroid (Mx i ω)‖ ^ 2 ∂μ ≤
      2 * L_f ^ 2 * ((K : ℝ)⁻¹ * ∫ ω, (‖(s i ω).x - consensusVec K (centroid (s i ω).x)‖ ^ 2 +
        ‖(s i ω).y - consensusVec K (centroid (s i ω).y)‖ ^ 2) ∂μ) +
      2 * ∫ ω, ‖centroidGradErrX gradXJ (Mx i ω) (s i ω).x (s i ω).y‖ ^ 2 ∂μ := fun i hi ↦ by
    have hLi := hLp i hi.le
    have hint_r : Integrable (fun ω ↦ 2 * L_f ^ 2 * ((K : ℝ)⁻¹ *
          (‖(s i ω).x - consensusVec K (centroid (s i ω).x)‖ ^ 2 +
            ‖(s i ω).y - consensusVec K (centroid (s i ω).y)‖ ^ 2)) +
        2 * ‖centroidGradErrX gradXJ (Mx i ω) (s i ω).x (s i ω).y‖ ^ 2) μ :=
      (((integrable_norm_sq_add_sq hLi.disX hLi.disY).const_mul _).const_mul _).add
        ((integrable_norm_sq_of_memLp hLi.cErrX).const_mul _)
    have hm := integral_mono (hint_ex i hi) hint_r fun ω ↦
      norm_global_sub_centroid_mx_sq_le hgx hLipXJ (Mx i ω) (s i ω).x (s i ω).y
    rwa [integral_add (((integrable_norm_sq_add_sq hLi.disX hLi.disY).const_mul _).const_mul _)
        ((integrable_norm_sq_of_memLp hLi.cErrX).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul] at hm
  have hy_err : ∀ i < T, ∫ ω, ‖gy (centroid (s i ω).x) (centroid (s i ω).y) -
        centroid (My i ω)‖ ^ 2 ∂μ ≤
      2 * L_f ^ 2 * ((K : ℝ)⁻¹ * ∫ ω, (‖(s i ω).x - consensusVec K (centroid (s i ω).x)‖ ^ 2 +
        ‖(s i ω).y - consensusVec K (centroid (s i ω).y)‖ ^ 2) ∂μ) +
      2 * ∫ ω, ‖centroidGradErrY gradYJ (My i ω) (s i ω).x (s i ω).y‖ ^ 2 ∂μ := fun i hi ↦ by
    have hLi := hLp i hi.le
    have hint_r : Integrable (fun ω ↦ 2 * L_f ^ 2 * ((K : ℝ)⁻¹ *
          (‖(s i ω).x - consensusVec K (centroid (s i ω).x)‖ ^ 2 +
            ‖(s i ω).y - consensusVec K (centroid (s i ω).y)‖ ^ 2)) +
        2 * ‖centroidGradErrY gradYJ (My i ω) (s i ω).x (s i ω).y‖ ^ 2) μ :=
      (((integrable_norm_sq_add_sq hLi.disX hLi.disY).const_mul _).const_mul _).add
        ((integrable_norm_sq_of_memLp hLi.cErrY).const_mul _)
    have hm := integral_mono (hint_ey i hi) hint_r fun ω ↦
      norm_global_sub_centroid_my_sq_le hgy hLipYJ (My i ω) (s i ω).x (s i ω).y
    rwa [integral_add (((integrable_norm_sq_add_sq hLi.disX hLi.disY).const_mul _).const_mul _)
        ((integrable_norm_sq_of_memLp hLi.cErrY).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul] at hm
  have hsumX := (Finset.sum_le_sum fun i hi ↦ hx_err i (Finset.mem_range.mp hi)).trans_eq <|
    (by rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib] :
      2 * L_f ^ 2 * ∑ i ∈ Finset.range T, (K : ℝ)⁻¹ * ∫ ω,
          (‖(s i ω).x - consensusVec K (centroid (s i ω).x)‖ ^ 2 +
            ‖(s i ω).y - consensusVec K (centroid (s i ω).y)‖ ^ 2) ∂μ +
        2 * ∑ i ∈ Finset.range T,
          ∫ ω, ‖centroidGradErrX gradXJ (Mx i ω) (s i ω).x (s i ω).y‖ ^ 2 ∂μ = _).symm
  have hsumY := (Finset.sum_le_sum fun i hi ↦ hy_err i (Finset.mem_range.mp hi)).trans_eq <|
    (by rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib] :
      2 * L_f ^ 2 * ∑ i ∈ Finset.range T, (K : ℝ)⁻¹ * ∫ ω,
          (‖(s i ω).x - consensusVec K (centroid (s i ω).x)‖ ^ 2 +
            ‖(s i ω).y - consensusVec K (centroid (s i ω).y)‖ ^ 2) ∂μ +
        2 * ∑ i ∈ Finset.range T,
          ∫ ω, ‖centroidGradErrY gradYJ (My i ω) (s i ω).x (s i ω).y‖ ^ 2 ∂μ = _).symm
  have hC_nn : 0 ≤ ∑ i ∈ Finset.range T, (K : ℝ)⁻¹ * ∫ ω,
      (‖(s i ω).x - consensusVec K (centroid (s i ω).x)‖ ^ 2 +
        ‖(s i ω).y - consensusVec K (centroid (s i ω).y)‖ ^ 2) ∂μ :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)
  have hSx_nn : 0 ≤ ∑ i ∈ Finset.range T,
      ∫ ω, ‖centroidGradErrX gradXJ (Mx i ω) (s i ω).x (s i ω).y‖ ^ 2 ∂μ :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have h2le12 : 2 * μx ≤ 12 * κ ^ 2 * μx := by nlinarith only [hμx_pos, hκ2]
  have hC_le : (2 * μx + 12 * κ ^ 2 * μx) * L_f ^ 2 * ∑ i ∈ Finset.range T,
        (K : ℝ)⁻¹ * ∫ ω, (‖(s i ω).x - consensusVec K (centroid (s i ω).x)‖ ^ 2 +
          ‖(s i ω).y - consensusVec K (centroid (s i ω).y)‖ ^ 2) ∂μ ≤
      14 * κ ^ 2 * μx * L_f ^ 2 * ∑ i ∈ Finset.range T,
        (K : ℝ)⁻¹ * ∫ ω, (‖(s i ω).x - consensusVec K (centroid (s i ω).x)‖ ^ 2 +
          ‖(s i ω).y - consensusVec K (centroid (s i ω).y)‖ ^ 2) ∂μ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith only [hμx_pos, hκ2])
      (sq_nonneg L_f)) hC_nn
  have hSx_le := mul_le_mul_of_nonneg_right h2le12 hSx_nn
  rw [Finset.sum_congr rfl hG_eq, hα_μy] at hmono
  have hcomb : μx * ∑ i ∈ Finset.range T, ∫ ω,
          ‖gx (centroid (s i ω).x) (centroid (s i ω).y) - centroid (Mx i ω)‖ ^ 2 ∂μ ≤
        2 * μx * L_f ^ 2 * ∑ i ∈ Finset.range T, (K : ℝ)⁻¹ * ∫ ω,
          (‖(s i ω).x - consensusVec K (centroid (s i ω).x)‖ ^ 2 +
            ‖(s i ω).y - consensusVec K (centroid (s i ω).y)‖ ^ 2) ∂μ +
          2 * μx * ∑ i ∈ Finset.range T,
            ∫ ω, ‖centroidGradErrX gradXJ (Mx i ω) (s i ω).x (s i ω).y‖ ^ 2 ∂μ := by
    have hm := mul_le_mul_of_nonneg_left hsumX hμx_pos.le; linarith only [hm]
  have hcombY : (12 * κ ^ 2 * μx / 2) * ∑ i ∈ Finset.range T,
          ∫ ω, ‖gy (centroid (s i ω).x) (centroid (s i ω).y) - centroid (My i ω)‖ ^ 2 ∂μ ≤
        12 * κ ^ 2 * μx * L_f ^ 2 * ∑ i ∈ Finset.range T, (K : ℝ)⁻¹ * ∫ ω,
          (‖(s i ω).x - consensusVec K (centroid (s i ω).x)‖ ^ 2 +
            ‖(s i ω).y - consensusVec K (centroid (s i ω).y)‖ ^ 2) ∂μ +
          12 * κ ^ 2 * μx * ∑ i ∈ Finset.range T,
            ∫ ω, ‖centroidGradErrY gradYJ (My i ω) (s i ω).x (s i ω).y‖ ^ 2 ∂μ := by
    have hm := mul_le_mul_of_nonneg_left hsumY (by positivity : 0 ≤ 12 * κ ^ 2 * μx / 2)
    linarith only [hm]
  have hLHS_eq : 12 * κ ^ 2 * μx / 8 = 3 / 2 * κ ^ 2 * μx := by ring
  rw [hLHS_eq] at hmono
  linarith only [hmono, hcomb, hcombY, hC_le, hSx_le]

/-- Finite-horizon expectation-domain coupled-error telescoping along `damaStochasticRun`,
yielding consensus disagreement `∑ C_i` and iterate increment `∑ ΔXY_i` bounds. -/
theorem sum_coupledError_damaRun_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {K d₁ d₂ b₀ B b : ℕ} [NeZero K] [NeZero d₁] [NeZero d₂] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ν_data : Fin K → Measure Ξ} {W : Matrix (Fin K) (Fin K) ℝ}
    {M : CombinationMatrices K d₁ d₂} (hM : CombinationMatrixAssumption W M)
    (Sx : TransitionSimilarity (modeLamAx W M) (modeLamCx W M) (modeLamBx W M) (d := d₁))
    (Sy : TransitionSimilarity (modeLamAy W M) (modeLamCy W M) (modeLamBy W M) (d := d₂))
    (hρ : max ‖Sx.T‖ ‖Sy.T‖ < 1)
    {gradXQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁}
    {gradYQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂}
    {gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁}
    {gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {gx : LocalVec d₁ → LocalVec d₂ → LocalVec d₁} {gy : LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {μx μy β p L_f σ : ℝ} {isOnline : Bool} {T : ℕ}
    {inp : DamaRandomInputs Ω Ξ K d₁ d₂ b₀ B b}
    (hO : LocalOracleAssumption ν_data gradXQ gradYQ gradXJ gradYJ L_f σ)
    (hS : DamaStochasticSampling μ ν_data M gradXQ gradYQ gradXJ gradYJ μx μy β p isOnline T inp)
    (hgx : ∀ x y, gx x y = (K : ℝ)⁻¹ • ∑ k, gradXJ k x y)
    (hgy : ∀ x y, gy x y = (K : ℝ)⁻¹ • ∑ k, gradYJ k x y)
    (hμx_nn : 0 ≤ μx) (hμxy : μx ≤ μy) :
    let s := damaRunState M gradXQ gradYQ μx μy β inp
    let Mx := damaRunMx M gradXQ gradYQ μx μy β inp
    let My := damaRunMy M gradXQ gradYQ μx μy β inp
    let ρ := max ‖Sx.T‖ ‖Sy.T‖
    let QPi := qPiFactor W M Sx Sy
    let C := fun i ↦ (K : ℝ)⁻¹ * ∫ ω, (‖(s i ω).x - consensusVec K (centroid (s i ω).x)‖ ^ 2 +
      ‖(s i ω).y - consensusVec K (centroid (s i ω).y)‖ ^ 2) ∂μ
    let D := fun i ↦ (K : ℝ)⁻¹ * ∫ ω, (‖Mx (i + 1) ω - Mx i ω‖ ^ 2 +
      ‖My (i + 1) ω - My i ω‖ ^ 2) ∂μ
    let McSq := fun i ↦ μx ^ 2 * ∫ ω, ‖centroid (Mx i ω)‖ ^ 2 ∂μ +
      μy ^ 2 * ∫ ω, ‖centroid (My i ω)‖ ^ 2 ∂μ
    let ΔXY := fun i ↦ (K : ℝ)⁻¹ * ∫ ω, (‖(s (i + 1) ω).x - (s i ω).x‖ ^ 2 +
      ‖(s (i + 1) ω).y - (s i ω).y‖ ^ 2) ∂μ
    let ζ₀Sq := ∫ ω, sampleInitDisagreement M (Mx 0 ω) (My 0 ω) ∂μ
    (∑ i ∈ Finset.range T, C i ≤
      QPi * (2 / (1 - ρ)) * invLamMinBSq W M * μy ^ 2 * ζ₀Sq +
        QPi * (4 / (1 - ρ) ^ 2) * invLamMinBSq W M * lamMaxA W M ^ 2 * μy ^ 2 *
          ∑ i ∈ Finset.range T, D i) ∧
    (∑ i ∈ Finset.range T, ΔXY i ≤
      ∑ i ∈ Finset.range T, McSq i +
        QPi * (8 / (1 - ρ)) * invLamMinBSq W M * μy ^ 2 * ζ₀Sq +
        QPi * (16 / (1 - ρ) ^ 2) * invLamMinBSq W M * lamMaxA W M ^ 2 * μy ^ 2 *
          ∑ i ∈ Finset.range T, D i) := by
  dsimp only
  set s := damaRunState M gradXQ gradYQ μx μy β inp
  set Mx := damaRunMx M gradXQ gradYQ μx μy β inp
  set My := damaRunMy M gradXQ gradYQ μx μy β inp
  set ρ := max ‖Sx.T‖ ‖Sy.T‖
  set qSq := max (‖Sx.QHat‖ ^ 2) (‖Sy.QHat‖ ^ 2)
  set qInvSq := max (‖Sx.QHatInv‖ ^ 2) (‖Sy.QHatInv‖ ^ 2)
  set E := fun i ↦ (K : ℝ)⁻¹ * ∫ ω,
    (‖coupledErrorX W M Sx 1 (s i ω).x (auxZx M μx (s i ω) (Mx i ω))‖ ^ 2 +
      ‖coupledErrorY W M Sy 1 (s i ω).y (auxZy M μy (s i ω) (My i ω))‖ ^ 2) ∂μ
  set C := fun i ↦ (K : ℝ)⁻¹ * ∫ ω, (‖(s i ω).x - consensusVec K (centroid (s i ω).x)‖ ^ 2 +
    ‖(s i ω).y - consensusVec K (centroid (s i ω).y)‖ ^ 2) ∂μ
  set D := fun i ↦ (K : ℝ)⁻¹ * ∫ ω, (‖Mx (i + 1) ω - Mx i ω‖ ^ 2 +
    ‖My (i + 1) ω - My i ω‖ ^ 2) ∂μ
  set McSq := fun i ↦ μx ^ 2 * ∫ ω, ‖centroid (Mx i ω)‖ ^ 2 ∂μ +
    μy ^ 2 * ∫ ω, ‖centroid (My i ω)‖ ^ 2 ∂μ
  set ΔXY := fun i ↦ (K : ℝ)⁻¹ * ∫ ω, (‖(s (i + 1) ω).x - (s i ω).x‖ ^ 2 +
    ‖(s (i + 1) ω).y - (s i ω).y‖ ^ 2) ∂μ
  set ζ₀Sq := ∫ ω, sampleInitDisagreement M (Mx 0 ω) (My 0 ω) ∂μ
  have hLp : ∀ i ≤ T, RunLpAt μ W M Sx Sy gradXQ gradYQ gradXJ gradYJ gx gy μx μy β inp i :=
    fun i hi ↦ runLpAt_of_le Sx Sy hO hS hgx hgy hi
  have hs_lp : ∀ i ≤ T, _ := fun i hi ↦ memLp_damaStochasticRun hO hS i hi
  have hE_nn : ∀ i ≤ T, 0 ≤ E i := fun i _ ↦
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)
  have hCE : ∀ i ≤ T, C i ≤ qSq * E i := fun i hi ↦ by
    have hLi := hLp i hi
    have hL := integrable_norm_sq_add_sq hLi.disX hLi.disY
    have hR := (integrable_norm_sq_add_sq hLi.errX hLi.errY).const_mul qSq
    have hm := mul_le_mul_of_nonneg_left (integral_mono hL hR fun ω ↦
      consensus_error_le_coupledError_sq hM Sx Sy (s i ω).x (auxZx M μx (s i ω) (Mx i ω))
        (s i ω).y (auxZy M μy (s i ω) (My i ω))) (by positivity : 0 ≤ (K : ℝ)⁻¹)
    rw [integral_const_mul] at hm
    dsimp only [C, E]; linarith only [hm]
  have hζ₀ : 0 ≤ ζ₀Sq := integral_nonneg fun ω ↦ sampleInitDisagreement_nonneg M (Mx 0 ω) (My 0 ω)
  have hint_ζ₀ : Integrable (fun ω ↦ sampleInitDisagreement M (Mx 0 ω) (My 0 ω)) μ := by
    have h0 := hs_lp 0 (Nat.zero_le T)
    simp only [sampleInitDisagreement_def]
    exact (integrable_norm_sq_add_sq (memLp_matAct (M.matAx - consensusMat K d₁) h0.2.2.2.2.1)
      (memLp_matAct (M.matAy - consensusMat K d₂) h0.2.2.2.2.2)).const_mul _
  have hE0 : E 0 ≤ qInvSq * invLamMinBSq W M * μy ^ 2 * ζ₀Sq := by
    have hL0 := hLp 0 (Nat.zero_le T)
    have hL := (integrable_norm_sq_add_sq hL0.errX hL0.errY).const_mul (K : ℝ)⁻¹
    have hR := hint_ζ₀.const_mul (qInvSq * invLamMinBSq W M * μy ^ 2)
    have hm := integral_mono hL hR fun ω ↦ by
      have hc := hS.hInitCons ω
      simpa only [s, damaRunState_zero] using
        coupledError_init_sq_le hM Sx Sy hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hμx_nn hμxy
          (fun t ↦ Mx t ω) (fun t ↦ My t ω)
    rw [integral_const_mul, integral_const_mul] at hm; exact hm
  have hE_step : ∀ i < T, E (i + 1) ≤ ((1 + ρ) / 2) * E i +
      (2 / (1 - ρ)) * qInvSq * invLamMinBSq W M * lamMaxA W M ^ 2 * μy ^ 2 * D i := fun i hi ↦ by
    have hi1 : i + 1 ≤ T := hi
    have hLi := hLp i hi.le; have hLi1 := hLp (i + 1) hi1
    have hsi := hs_lp i hi.le; have hsi1 := hs_lp (i + 1) hi1
    have hL := integrable_norm_sq_add_sq hLi1.errX hLi1.errY
    have hR1 : Integrable (fun ω ↦ ((1 + ρ) / 2) *
        (‖coupledErrorX W M Sx 1 (s i ω).x (auxZx M μx (s i ω) (Mx i ω))‖ ^ 2 +
          ‖coupledErrorY W M Sy 1 (s i ω).y (auxZy M μy (s i ω) (My i ω))‖ ^ 2)) μ :=
      (integrable_norm_sq_add_sq hLi.errX hLi.errY).const_mul ((1 + ρ) / 2)
    have hR2 : Integrable (fun ω ↦
        ((2 / (1 - ρ)) * qInvSq * invLamMinBSq W M * lamMaxA W M ^ 2 * μy ^ 2) *
        (‖Mx (i + 1) ω - Mx i ω‖ ^ 2 + ‖My (i + 1) ω - My i ω‖ ^ 2)) μ :=
      (integrable_norm_sq_add_sq (hsi1.2.2.2.2.1.sub hsi.2.2.2.2.1)
        (hsi1.2.2.2.2.2.sub hsi.2.2.2.2.2)).const_mul _
    have hR : Integrable (fun ω ↦
        ((1 + ρ) / 2) * (‖coupledErrorX W M Sx 1 (s i ω).x (auxZx M μx (s i ω) (Mx i ω))‖ ^ 2 +
          ‖coupledErrorY W M Sy 1 (s i ω).y (auxZy M μy (s i ω) (My i ω))‖ ^ 2) +
        ((2 / (1 - ρ)) * qInvSq * invLamMinBSq W M * lamMaxA W M ^ 2 * μy ^ 2) *
        (‖Mx (i + 1) ω - Mx i ω‖ ^ 2 + ‖My (i + 1) ω - My i ω‖ ^ 2)) μ := hR1.add hR2
    have hm := mul_le_mul_of_nonneg_left (integral_mono hL hR fun ω ↦ by
      have hs_eq : ∀ t, s t ω = damaTrajectory M μx μy (inp.init ω)
          (fun r ↦ Mx r ω) (fun r ↦ My r ω) t :=
        fun t ↦ damaRunState_eq_damaTrajectory M gradXQ gradYQ μx μy β inp t ω
      have hpt := coupledError_step_sq_le hM Sx Sy hρ hμx_nn hμxy (inp.init ω)
        (fun r ↦ Mx r ω) (fun r ↦ My r ω) i
      dsimp only at hpt; simp_rw [← hs_eq] at hpt; exact hpt) (by positivity : 0 ≤ (K : ℝ)⁻¹)
    rw [integral_add hR1 hR2, integral_const_mul, integral_const_mul] at hm
    dsimp only [E, D]; linarith only [hm]
  have hΔ_step : ∀ i < T, ΔXY i ≤ McSq i + 2 * C (i + 1) + 2 * C i := fun i hi ↦ by
    have hLi := hLp i hi.le; have hLi1 := hLp (i + 1) hi
    have hsi := hs_lp i hi.le; have hsi1 := hs_lp (i + 1) hi
    have hL : Integrable (fun ω ↦ (K : ℝ)⁻¹ *
        (‖(s (i + 1) ω).x - (s i ω).x‖ ^ 2 + ‖(s (i + 1) ω).y - (s i ω).y‖ ^ 2)) μ :=
      (integrable_norm_sq_add_sq (hsi1.1.sub hsi.1) (hsi1.2.1.sub hsi.2.1)).const_mul (K : ℝ)⁻¹
    have hm_x : Integrable (fun ω ↦ μx ^ 2 * ‖centroid (Mx i ω)‖ ^ 2) μ :=
      (integrable_norm_sq_of_memLp hLi.mcx).const_mul (μx ^ 2)
    have hm_y : Integrable (fun ω ↦ μy ^ 2 * ‖centroid (My i ω)‖ ^ 2) μ :=
      (integrable_norm_sq_of_memLp hLi.mcy).const_mul (μy ^ 2)
    have hd_1 : Integrable (fun ω ↦ 2 * (K : ℝ)⁻¹ *
        (‖(s (i + 1) ω).x - consensusVec K (centroid (s (i + 1) ω).x)‖ ^ 2 +
          ‖(s (i + 1) ω).y - consensusVec K (centroid (s (i + 1) ω).y)‖ ^ 2)) μ :=
      (integrable_norm_sq_add_sq hLi1.disX hLi1.disY).const_mul (2 * (K : ℝ)⁻¹)
    have hd_0 : Integrable (fun ω ↦ 2 * (K : ℝ)⁻¹ *
        (‖(s i ω).x - consensusVec K (centroid (s i ω).x)‖ ^ 2 +
          ‖(s i ω).y - consensusVec K (centroid (s i ω).y)‖ ^ 2)) μ :=
      (integrable_norm_sq_add_sq hLi.disX hLi.disY).const_mul (2 * (K : ℝ)⁻¹)
    have hR1 : Integrable (fun ω ↦
        μx ^ 2 * ‖centroid (Mx i ω)‖ ^ 2 + μy ^ 2 * ‖centroid (My i ω)‖ ^ 2) μ := hm_x.add hm_y
    have hR2 : Integrable (fun ω ↦
        2 * (K : ℝ)⁻¹ * (‖(s (i + 1) ω).x - consensusVec K (centroid (s (i + 1) ω).x)‖ ^ 2 +
          ‖(s (i + 1) ω).y - consensusVec K (centroid (s (i + 1) ω).y)‖ ^ 2) +
        2 * (K : ℝ)⁻¹ * (‖(s i ω).x - consensusVec K (centroid (s i ω).x)‖ ^ 2 +
          ‖(s i ω).y - consensusVec K (centroid (s i ω).y)‖ ^ 2)) μ := hd_1.add hd_0
    have hR : Integrable (fun ω ↦
        (μx ^ 2 * ‖centroid (Mx i ω)‖ ^ 2 + μy ^ 2 * ‖centroid (My i ω)‖ ^ 2) +
        (2 * (K : ℝ)⁻¹ * (‖(s (i + 1) ω).x - consensusVec K (centroid (s (i + 1) ω).x)‖ ^ 2 +
            ‖(s (i + 1) ω).y - consensusVec K (centroid (s (i + 1) ω).y)‖ ^ 2) +
          2 * (K : ℝ)⁻¹ * (‖(s i ω).x - consensusVec K (centroid (s i ω).x)‖ ^ 2 +
            ‖(s i ω).y - consensusVec K (centroid (s i ω).y)‖ ^ 2))) μ := hR1.add hR2
    have hm := integral_mono hL hR fun ω ↦ by
      have hs_eq : ∀ t, s t ω = damaTrajectory M μx μy (inp.init ω)
          (fun r ↦ Mx r ω) (fun r ↦ My r ω) t :=
        fun t ↦ damaRunState_eq_damaTrajectory M gradXQ gradYQ μx μy β inp t ω
      have hst := step_increment_norm_sq_le hM μx μy (inp.init ω)
        (fun r ↦ Mx r ω) (fun r ↦ My r ω) i
      dsimp only at hst; simp_rw [← hs_eq] at hst; linarith only [hst]
    rw [integral_const_mul, integral_add hR1 hR2, integral_add hm_x hm_y, integral_add hd_1 hd_0,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hm
    dsimp only [ΔXY, McSq, C]; linarith only [hm]
  have hqSq_nn : 0 ≤ qSq := (sq_nonneg _).trans (le_max_left _ _)
  have hqInvSq_nn : 0 ≤ qInvSq := (sq_nonneg _).trans (le_max_left _ _)
  have hρ_nn : 0 ≤ ρ := (norm_nonneg Sx.T).trans (le_max_left _ _)
  simpa only [qPiFactor_def] using
    sum_consensus_and_increment_of_coupled_error hρ_nn hρ hqSq_nn hqInvSq_nn
      (invLamMinBSq_nonneg hM) hζ₀ hE_nn hCE hE0 hE_step hΔ_step

end TrajectoryExpectations

end

end Papers.arxiv_2512_13920
