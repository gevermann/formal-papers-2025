module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liyao Lyu, Huan Lei, "A stochastic
   branching particle method for solving non-conservative reaction-diffusion equations",
   arXiv:2510.27615 (v3), https://arxiv.org/abs/2510.27615. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27615.Eq37Counterexamples

/-!
# Combined $H^{-s}$ Convergence (Eq. (27)), Algorithms 4–5, and Stochastic 2D Joint Witness

Completes the full continuum-to-particle error assembly and multi-step discrete operator-splitting
algorithms of Lyu and Lei (`arXiv:2510.27615v3`), proved in Lean under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Combined Total Error Estimates (`combinedErrorConstGeneral`,
   `combined_hneg_s_error_bound_general`, `combined_hneg_s_error_bound` Eq. (27),
   `combinedLinearUniformConst`, `combined_hneg_s_error_bound_galerkin_linear_uniform`)**:
   Combines Proposition 2 (`prop_u_K_mu`), Proposition 3 (`prop_u_u_K`), explicit uniform
   constants (`combinedErrorConstGeneral`, `combinedLinearUniformConst`), and the initial i.i.d.
   Monte Carlo sampling bound `𝔼[E_K(0)] ≤ C_s / N` (`expected_sobErrEnergy_iid_le`,
   `main.tex:1027-1028`) directly from `IsScalarADRSolution`, `IsProjectedADRSolution`, and
   `IsBranchingDiffusionProcess` with zero detached bridge parameters.
2. **Discrete Operator-Splitting Time Loops (`sbmLinearRun`, `ksStepParticles`, `ksRun`)**:
   Formalizes the multi-step time-marching loops of Algorithm 4 (`alg:linear`, scalar linear ADR)
   and Algorithm 5 (`alg:ks`, two-species Keller–Segel chemotaxis) together with their exact
   one-step conditional post-branching expectations (`integral_sbmLinearStepField`,
   `integral_ksStepFieldU`, `integral_ksStepFieldV`).
3. **Genuine Non-Conservative Stochastic 2D Joint Witness (`witness_2d_error_estimates_joint`)**:
   Simultaneously inhabits `IsScalarADRSolution`, `IsProjectedADRSolution` (`u_K > 0`), and
   `IsBranchingDiffusionProcess` on `Torus2Pi 2` with non-conservative reaction `r ≡ -1`,
   stochastic Brownian-death particles sampled from `initDensityMeasure (u 0)`, strictly positive
   truncation error, strictly positive `expectedParticleSobErrEnergy`, and strictly positive
   `expectedFullSobErrSq`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2510_27615

/-! ### 1. Combined Continuum-to-Particle $H^{-s}(\mathbb{T}^d)$ Error Estimates (Eq. (27)) -/

section CombinedConvergence

private theorem agmonConst_sq_pos (d : ℕ) {s : ℝ} (hs : (d : ℝ) / 2 < s) :
    0 < (agmonConst d s) ^ 2 := by
  have hsum_pos : 0 < ∑' k : Fin d → ℤ, torusModeWeight k ^ (-s) := by
    have h0 : (1 : ℝ) ≤ ∑' k : Fin d → ℤ, torusModeWeight k ^ (-s) := by
      have hle := le_hasSum (summable_torusModeWeight_neg_rpow hs).hasSum (0 : Fin d → ℤ)
        fun k _ ↦ (torusModeWeight_rpow_pos (-s) k).le
      have hw0 : torusModeWeight (0 : Fin d → ℤ) ^ (-s) = 1 := by
        have h1 : torusModeWeight (0 : Fin d → ℤ) = 1 := by simp [torusModeWeight_def]
        rw [h1, Real.one_rpow]
      linarith
    linarith
  rw [agmonConst_def, Real.sq_sqrt (mul_nonneg (by positivity) hsum_pos.le)]
  exact mul_pos (by positivity) hsum_pos

/-- Explicit `(N, m, u, u_K, P, I, X)`-independent prefactor `C_tot > 0` for
`combined_hneg_s_error_bound_general` (`main.tex:1029`). -/
def combinedErrorConstGeneral (d q K : ℕ) (s D C_blip M_u C_u C_N B T : ℝ) : ℝ :=
  let C₁ := prop32GronwallConst d D T C_blip M_u
  let M_a := smoothCubeProjMultiplierBound d q K (s - 1) C_N B
  let M_r := smoothCubeProjMultiplierBound d q K s C_N B
  let C_gron := prop31GronwallRate d K s D M_a M_r C_blip C_u
  let C_qv := prop31TrueQvRate d s D C_blip C_N
  let C₂ := Real.exp (C_gron * T) * max 1 (2 * C_qv * T)
  max (2 * C₁) (4 * C₂)

/-- Strict positivity of `combinedErrorConstGeneral`. -/
theorem combinedErrorConstGeneral_pos (d q K : ℕ) (s D C_blip M_u C_u C_N B T : ℝ) :
    0 < combinedErrorConstGeneral d q K s D C_blip M_u C_u C_N B T := by
  dsimp only [combinedErrorConstGeneral]
  exact lt_of_lt_of_le (mul_pos zero_lt_two (prop32GronwallConst_pos _ _ _ _ _))
    (le_max_left _ _)

/-- **General Combined $H^{-s}(\mathbb{T}^d)$ Error Estimate (`main.tex:1029`)**: combines
`prop_u_K_mu` (Proposition 2) and `prop_u_u_K` (Proposition 3) via `norm_fullSobErr_sq_le` for
arbitrary initial data of `IsScalarADRSolution`, `IsProjectedADRSolution`, and
`IsBranchingDiffusionProcess`, automatically discharging all Sobolev integrability and energy
derivative obligations with explicit uniform constant `combinedErrorConstGeneral`. -/
theorem combined_hneg_s_error_bound_general {d m K N q : ℕ} {s : ℝ}
    (hs : (d : ℝ) / 2 + 1 < s) (hq : (d : ℝ) / 2 + s < 2 * (q : ℝ))
    (hK : 1 ≤ K) (hN : 1 ≤ N)
    {a : ℝ → Fin d → ℝ} {D : ℝ} (hD : 0 < D) {r : ℝ → ℝ}
    {C_blip M_u C_u C_N B T : ℝ}
    (hT : 0 < T) (hC : 0 ≤ C_blip) (hMu : 0 ≤ M_u) (hCu : 0 ≤ C_u)
    (hCN : 0 ≤ C_N) (hB : 0 ≤ B)
    (ha_smooth : ∀ j, ContDiff ℝ (2 * q) (fun y ↦ a y j))
    (hr_smooth : ContDiff ℝ (2 * q) r)
    (ha_bd : ∀ z j, |a z j| ≤ C_blip)
    (ha_lip : ∀ y z j, |a y j - a z j| ≤ C_blip * |y - z|)
    (hr_bd : ∀ z, |r z| ≤ C_blip)
    (hr_lip : ∀ y z, |r y - r z| ≤ C_blip * |y - z|)
    (ha_deriv : ∀ j, ∀ i ≤ 2 * q,
      ∀ y ∈ Set.Icc (-cubeProjMassBound d K C_N) (cubeProjMassBound d K C_N),
        |iteratedDeriv i (fun z ↦ a z j) y| ≤ B)
    (hr_deriv : ∀ i ≤ 2 * q,
      ∀ y ∈ Set.Icc (-cubeProjMassBound d K C_N) (cubeProjMassBound d K C_N),
        |iteratedDeriv i r y| ≤ B)
    {u uK : ℝ → Torus2Pi d → ℝ}
    (hu : IsScalarADRSolution a D r T u) (huK : IsProjectedADRSolution a D r K T uK)
    (hu_m : ∀ t, TorusContDiff m (u t))
    (hu_m_c : ContinuousOn (fun t ↦ ‖smoothToFracSobolev (hu_m t)‖ ^ 2) (Set.Icc 0 T))
    (hu_inf : ∀ t ∈ Set.Icc 0 T, ∀ x, |u t x| ≤ M_u)
    (huK_inf : ∀ t ∈ Set.Icc 0 T, ∀ x, |uK t x| ≤ C_u)
    (hu_c : ContinuousOn (fun p : ℝ × Torus2Pi d ↦ u p.1 p.2) (Set.Icc 0 T ×ˢ Set.univ))
    (huK_c : ContinuousOn (fun p : ℝ × Torus2Pi d ↦ uK p.1 p.2) (Set.Icc 0 T ×ˢ Set.univ))
    (hurhs_c : ContinuousOn (fun p : ℝ × Torus2Pi d ↦ scalarADRRhs a D r (u p.1) p.2)
      (Set.Ioo 0 T ×ˢ Set.univ))
    (huKrhs_c : ContinuousOn (fun p : ℝ × Torus2Pi d ↦ projectedADRRhs a D r K (uK p.1) p.2)
      (Set.Ioo 0 T ×ˢ Set.univ))
    {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {I : ℝ → Ω → Finset ι} {X : ℝ → Ω → ι → Torus2Pi d}
    (hbd : IsBranchingDiffusionProcess a D r K N T P I X)
    (hcard : ∀ t ∈ Set.Icc 0 T, ∀ ω, ((I t ω).card : ℝ) ≤ C_N * (N : ℝ)) :
    let C_tot := combinedErrorConstGeneral d q K s D C_blip M_u C_u C_N B T
    ∀ t ∈ Set.Icc 0 T,
      expectedFullSobErrSq N hs hu P I X t ≤
        C_tot * (expectedParticleSobErrEnergy N hs huK P I X 0 +
          (∫ x : Torus2Pi d, (u 0 x - uK 0 x) ^ 2 ∂torusMeasure d) +
          1 / (N : ℝ) +
          (K : ℝ) ^ (-2 * (m : ℝ)) *
            ∫ τ in (0 : ℝ)..t, ‖smoothToFracSobolev (hu_m τ)‖ ^ 2) := by
  intro C_tot t ht
  have hs_nonpos : -s ≤ 0 := by linarith [show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity]
  have hproj := prop_u_u_K hK hD hT hC hMu ha_bd ha_lip hr_bd hr_lip hu huK
    hu_m hu_m_c hu_inf hu_c huK_c hurhs_c huKrhs_c
  let C₁ := prop32GronwallConst d D T C_blip M_u
  let M_a := smoothCubeProjMultiplierBound d q K (s - 1) C_N B
  let M_r := smoothCubeProjMultiplierBound d q K s C_N B
  let C_gron := prop31GronwallRate d K s D M_a M_r C_blip C_u
  let C_qv := prop31TrueQvRate d s D C_blip C_N
  let C₂ : ℝ := Real.exp (C_gron * T) * max 1 (2 * C_qv * T)
  have hC₂ : 0 < C₂ := by
    dsimp only [C₂]
    exact mul_pos (Real.exp_pos _) (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))
  have hpart : ∀ t ∈ Set.Icc 0 T,
      2 * expectedParticleSobErrEnergy N hs huK P I X t ≤
        C₂ * (2 * expectedParticleSobErrEnergy N hs huK P I X 0 + 1 / (N : ℝ)) :=
    prop_u_K_mu hs hq hD hT hN hC hC hCu hCN hB ha_smooth hr_smooth
      ha_bd ha_lip hr_bd hr_lip ha_deriv hr_deriv huK huK_inf huK_c huKrhs_c hbd hcard
  let diffNormSq : ℝ :=
    ‖l2ToFracSobolev_of_nonpos hs_nonpos
      (memLp_two_cont_torus
        ((((isScalarADRSolution_def a D r T u).1 hu).1 t ht).continuous.sub
          (((isProjectedADRSolution_def a D r K T uK).1 huK).1 t ht).continuous))‖ ^ 2
  have hE_int := integrable_particleSobErrEnergy hN hs hCN huK hbd hcard t ht
  have hF_int := integrable_fullSobErrSq hN hs hCN hu hbd hcard t ht
  have hEt_bound :
      expectedFullSobErrSq N hs hu P I X t ≤
        2 * diffNormSq + 4 * expectedParticleSobErrEnergy N hs huK P I X t := by
    have hdom_int : Integrable
        (fun ω ↦ 2 * diffNormSq + 4 * sobErrEnergy (particleSobErr N hs huK I X t ht ω)) P :=
      ((integrable_const (2 * diffNormSq)).add (hE_int.const_mul 4)).congr
        (ae_of_all _ fun _ ↦ by dsimp only [Pi.add_apply])
    have hint := integral_mono hF_int hdom_int (norm_fullSobErr_sq_le N hs hu huK I X t ht)
    rw [integral_add (integrable_const _) (hE_int.const_mul 4),
      integral_const, integral_const_mul, probReal_univ, one_smul] at hint
    rw [expectedFullSobErrSq_def, expectedParticleSobErrEnergy_def]
    simp only [ht, ↓reduceDIte]
    exact hint
  have hdiff_t_bound :
      diffNormSq ≤
        C₁ * ((∫ x : Torus2Pi d, (u 0 x - uK 0 x) ^ 2 ∂torusMeasure d) +
          (K : ℝ) ^ (-2 * (m : ℝ)) *
            ∫ τ in (0 : ℝ)..t, ‖smoothToFracSobolev (hu_m τ)‖ ^ 2) := by
    have hf := memLp_two_cont_torus
      ((((isScalarADRSolution_def a D r T u).1 hu).1 t ht).continuous.sub
        (((isProjectedADRSolution_def a D r K T uK).1 huK).1 t ht).continuous)
    have hl2 : diffNormSq ≤ ∫ x : Torus2Pi d, (u t x - uK t x) ^ 2 ∂torusMeasure d :=
      (pow_le_pow_left₀ (norm_nonneg _)
        (norm_l2ToFracSobolev_of_nonpos_le hs_nonpos hf) 2).trans_eq (norm_l2ToFracSobolev_sq hf)
    exact hl2.trans (hproj t ht)
  have h0_cc : (0 : ℝ) ∈ Set.Icc 0 T := Set.left_mem_Icc.2 hT.le
  have hE0_nn : 0 ≤ expectedParticleSobErrEnergy N hs huK P I X 0 := by
    rw [expectedParticleSobErrEnergy_def]; simp only [h0_cc, ↓reduceDIte]
    exact integral_nonneg fun _ ↦ sobErrEnergy_nonneg _
  have hL2_0_nn : 0 ≤ ∫ x : Torus2Pi d, (u 0 x - uK 0 x) ^ 2 ∂torusMeasure d :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hN_nn : 0 ≤ 1 / (N : ℝ) := by positivity
  have hI_nn : 0 ≤ (K : ℝ) ^ (-2 * (m : ℝ)) *
      ∫ τ in (0 : ℝ)..t, ‖smoothToFracSobolev (hu_m τ)‖ ^ 2 :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg K) _)
      (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _)
  have hM1 : 2 * C₁ ≤ C_tot := by
    dsimp only [C_tot, combinedErrorConstGeneral]; exact le_max_left _ _
  have hM2 : 4 * C₂ ≤ C_tot := by
    dsimp only [C_tot, combinedErrorConstGeneral]; exact le_max_right _ _
  have h2C2 : 2 * C₂ ≤ C_tot := (by linarith : 2 * C₂ ≤ 4 * C₂).trans hM2
  calc expectedFullSobErrSq N hs hu P I X t
      ≤ 2 * diffNormSq + 2 * (2 * expectedParticleSobErrEnergy N hs huK P I X t) := by linarith
    _ ≤ 2 * (C₁ * ((∫ x : Torus2Pi d, (u 0 x - uK 0 x) ^ 2 ∂torusMeasure d) +
          (K : ℝ) ^ (-2 * (m : ℝ)) *
            ∫ τ in (0 : ℝ)..t, ‖smoothToFracSobolev (hu_m τ)‖ ^ 2)) +
        2 * (C₂ * (2 * expectedParticleSobErrEnergy N hs huK P I X 0 + 1 / (N : ℝ))) :=
        add_le_add (mul_le_mul_of_nonneg_left hdiff_t_bound zero_le_two)
          (mul_le_mul_of_nonneg_left (hpart t ht) zero_le_two)
    _ = (4 * C₂) * expectedParticleSobErrEnergy N hs huK P I X 0 +
        (2 * C₁) * (∫ x : Torus2Pi d, (u 0 x - uK 0 x) ^ 2 ∂torusMeasure d) +
        (2 * C₂) * (1 / (N : ℝ)) +
        (2 * C₁) * ((K : ℝ) ^ (-2 * (m : ℝ)) *
          ∫ τ in (0 : ℝ)..t, ‖smoothToFracSobolev (hu_m τ)‖ ^ 2) := by ring
    _ ≤ C_tot * expectedParticleSobErrEnergy N hs huK P I X 0 +
        C_tot * (∫ x : Torus2Pi d, (u 0 x - uK 0 x) ^ 2 ∂torusMeasure d) +
        C_tot * (1 / (N : ℝ)) +
        C_tot * ((K : ℝ) ^ (-2 * (m : ℝ)) *
          ∫ τ in (0 : ℝ)..t, ‖smoothToFracSobolev (hu_m τ)‖ ^ 2) := by gcongr
    _ = C_tot * (expectedParticleSobErrEnergy N hs huK P I X 0 +
          (∫ x : Torus2Pi d, (u 0 x - uK 0 x) ^ 2 ∂torusMeasure d) +
          1 / (N : ℝ) +
          (K : ℝ) ^ (-2 * (m : ℝ)) *
            ∫ τ in (0 : ℝ)..t, ‖smoothToFracSobolev (hu_m τ)‖ ^ 2) := by ring

/-- **Combined $H^{-s}(\mathbb{T}^d)$ Error Estimate (Eq. (27), `main.tex:1027-1030`)**:
when `u_K(0) = u(0)` and the initial empirical measure `μ^N(0)` is formed from `N` pairwise
independent particles sampled from probability density `u(0)` (so `𝔼[E_K(0)] ≤ C_s / N` with
`C_s = (agmonConst d s)^2 / 2` by `expected_sobErrEnergy_iid_le`), combining Proposition 2
(`prop_u_K_mu`) and Proposition 3 (`prop_u_u_K`) yields the exact headline bound Eq. (27)
(`main.tex:1029`):
`𝔼[‖u(t) - μ^N(t)‖_{H^{-s}}^2] ≤ C_T (C_s / N + K^{-2m} ∫_0^t ‖u(τ)‖_{H^m}^2 dτ)`. -/
theorem combined_hneg_s_error_bound {d m K N q : ℕ} {s : ℝ}
    (hs : (d : ℝ) / 2 + 1 < s) (hq : (d : ℝ) / 2 + s < 2 * (q : ℝ))
    (hK : 1 ≤ K) (hN : 1 ≤ N)
    {a : ℝ → Fin d → ℝ} {D : ℝ} (hD : 0 < D) {r : ℝ → ℝ}
    {C_blip M_u C_u C_N B T : ℝ}
    (hT : 0 < T) (hC : 0 ≤ C_blip) (hMu : 0 ≤ M_u) (hCu : 0 ≤ C_u)
    (hCN : 0 ≤ C_N) (hB : 0 ≤ B)
    (ha_smooth : ∀ j, ContDiff ℝ (2 * q) (fun y ↦ a y j))
    (hr_smooth : ContDiff ℝ (2 * q) r)
    (ha_bd : ∀ z j, |a z j| ≤ C_blip)
    (ha_lip : ∀ y z j, |a y j - a z j| ≤ C_blip * |y - z|)
    (hr_bd : ∀ z, |r z| ≤ C_blip)
    (hr_lip : ∀ y z, |r y - r z| ≤ C_blip * |y - z|)
    (ha_deriv : ∀ j, ∀ i ≤ 2 * q,
      ∀ y ∈ Set.Icc (-cubeProjMassBound d K C_N) (cubeProjMassBound d K C_N),
        |iteratedDeriv i (fun z ↦ a z j) y| ≤ B)
    (hr_deriv : ∀ i ≤ 2 * q,
      ∀ y ∈ Set.Icc (-cubeProjMassBound d K C_N) (cubeProjMassBound d K C_N),
        |iteratedDeriv i r y| ≤ B)
    {u uK : ℝ → Torus2Pi d → ℝ}
    (hu : IsScalarADRSolution a D r T u) (huK : IsProjectedADRSolution a D r K T uK)
    (hu_m : ∀ t, TorusContDiff m (u t))
    (hu_m_c : ContinuousOn (fun t ↦ ‖smoothToFracSobolev (hu_m t)‖ ^ 2) (Set.Icc 0 T))
    (hu_inf : ∀ t ∈ Set.Icc 0 T, ∀ x, |u t x| ≤ M_u)
    (huK_inf : ∀ t ∈ Set.Icc 0 T, ∀ x, |uK t x| ≤ C_u)
    (hu_c : ContinuousOn (fun p : ℝ × Torus2Pi d ↦ u p.1 p.2) (Set.Icc 0 T ×ˢ Set.univ))
    (huK_c : ContinuousOn (fun p : ℝ × Torus2Pi d ↦ uK p.1 p.2) (Set.Icc 0 T ×ˢ Set.univ))
    (hurhs_c : ContinuousOn (fun p : ℝ × Torus2Pi d ↦ scalarADRRhs a D r (u p.1) p.2)
      (Set.Ioo 0 T ×ˢ Set.univ))
    (huKrhs_c : ContinuousOn (fun p : ℝ × Torus2Pi d ↦ projectedADRRhs a D r K (uK p.1) p.2)
      (Set.Ioo 0 T ×ˢ Set.univ))
    (hu0_nonneg : ∀ x, 0 ≤ u 0 x)
    (hu0_mass : ∫ x : Torus2Pi d, u 0 x ∂torusMeasure d = 1)
    (huK0 : ∀ x, uK 0 x = u 0 x)
    {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {I : ℝ → Ω → Finset ι} {X : ℝ → Ω → ι → Torus2Pi d}
    (hbd : IsBranchingDiffusionProcess a D r K N T P I X)
    (hcard : ∀ t ∈ Set.Icc 0 T, ∀ ω, ((I t ω).card : ℝ) ≤ C_N * (N : ℝ))
    {X₀ : Ω → Fin N → Torus2Pi d}
    (hlaw0 : ∀ i : Fin N, HasLaw (fun ω ↦ X₀ ω i) (initDensityMeasure (u 0)) P)
    (hindep0 : Pairwise fun i l : Fin N ↦ IndepFun (fun ω ↦ X₀ ω i) (fun ω ↦ X₀ ω l) P)
    (hemp0 : ∀ ω, empiricalMeasure N (fun i : I 0 ω ↦ X 0 ω i) =
      empiricalMeasure N (fun i : Fin N ↦ X₀ ω i)) :
    let C_T := combinedErrorConstGeneral d q K s D C_blip M_u C_u C_N B T *
      (1 + ((agmonConst d s) ^ 2 / 2)⁻¹)
    ∀ t ∈ Set.Icc 0 T,
      expectedFullSobErrSq N hs hu P I X t ≤
        C_T * (((agmonConst d s) ^ 2 / 2) / (N : ℝ) +
          (K : ℝ) ^ (-2 * (m : ℝ)) *
            ∫ τ in (0 : ℝ)..t, ‖smoothToFracSobolev (hu_m τ)‖ ^ 2) := by
  intro C_T t ht
  have hs0 : (d : ℝ) / 2 < s := by linarith
  have h0_cc : (0 : ℝ) ∈ Set.Icc 0 T := Set.left_mem_Icc.2 hT.le
  have hu0_cont : Continuous (u 0) :=
    (((isScalarADRSolution_def a D r T u).1 hu).1 0 h0_cc).continuous
  have hgen := combined_hneg_s_error_bound_general hs hq hK hN hD hT hC hMu
    hCu hCN hB ha_smooth hr_smooth ha_bd ha_lip hr_bd hr_lip ha_deriv hr_deriv hu huK hu_m
    hu_m_c hu_inf huK_inf hu_c huK_c hurhs_c huKrhs_c hbd hcard
  let C_tot : ℝ := combinedErrorConstGeneral d q K s D C_blip M_u C_u C_N B T
  have hC_tot : 0 < C_tot := combinedErrorConstGeneral_pos d q K s D C_blip M_u C_u C_N B T
  have hE0_iid : expectedParticleSobErrEnergy N hs huK P I X 0 ≤
      ((agmonConst d s) ^ 2 / 2) / (N : ℝ) := by
    rw [expectedParticleSobErrEnergy_def]
    simp only [h0_cc, ↓reduceDIte]
    have hpt : (fun ω ↦ sobErrEnergy (particleSobErr N hs huK I X 0 h0_cc ω)) =
        fun ω ↦ sobErrEnergy
          (l2ToFracSobolev_neg hs0 (memLp_two_cont_torus hu0_cont) -
            measureToFracSobolev hs0 (empiricalMeasure N (fun i : Fin N ↦ X₀ ω i))) := by
      ext ω
      congr 1
      ext k
      simp only [particleSobErr_def, TorusFracSobolev.sub_coeff,
        l2ToFracSobolev_of_nonpos_coeff, l2ToFracSobolev_neg_coeff,
        measureToFracSobolev_coeff, hemp0 ω, funext huK0]
    rw [hpt]
    exact expected_sobErrEnergy_iid_le hN hs0 hu0_cont hu0_nonneg hu0_mass hlaw0 hindep0
  have hL2_0 : (∫ x : Torus2Pi d, (u 0 x - uK 0 x) ^ 2 ∂torusMeasure d) = 0 := by
    have h0 : (fun x : Torus2Pi d ↦ (u 0 x - uK 0 x) ^ 2) = fun _ ↦ 0 := by
      ext x; rw [huK0 x, sub_self, sq, zero_mul]
    rw [h0, integral_zero]
  let C_s : ℝ := (agmonConst d s) ^ 2 / 2
  have hCs_pos : 0 < C_s := div_pos (agmonConst_sq_pos d hs0) zero_lt_two
  let scale : ℝ := 1 + C_s⁻¹
  have h1_eq : 1 / (N : ℝ) = C_s⁻¹ * (C_s / (N : ℝ)) := by
    field_simp [hCs_pos.ne']
  have hI_nn : 0 ≤ (K : ℝ) ^ (-2 * (m : ℝ)) *
      ∫ τ in (0 : ℝ)..t, ‖smoothToFracSobolev (hu_m τ)‖ ^ 2 :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg K) _)
      (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _)
  have hscale_ge1 : 1 ≤ scale := by dsimp only [scale]; linarith [inv_pos.2 hCs_pos]
  calc expectedFullSobErrSq N hs hu P I X t
      ≤ C_tot * (expectedParticleSobErrEnergy N hs huK P I X 0 +
          (∫ x : Torus2Pi d, (u 0 x - uK 0 x) ^ 2 ∂torusMeasure d) +
          1 / (N : ℝ) +
          (K : ℝ) ^ (-2 * (m : ℝ)) *
            ∫ τ in (0 : ℝ)..t, ‖smoothToFracSobolev (hu_m τ)‖ ^ 2) := hgen t ht
    _ ≤ C_tot * (C_s / (N : ℝ) + 0 + C_s⁻¹ * (C_s / (N : ℝ)) +
          scale * ((K : ℝ) ^ (-2 * (m : ℝ)) *
            ∫ τ in (0 : ℝ)..t, ‖smoothToFracSobolev (hu_m τ)‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ hC_tot.le
        rw [hL2_0, h1_eq]
        exact add_le_add (add_le_add (add_le_add hE0_iid le_rfl) le_rfl)
          (le_mul_of_one_le_left hI_nn hscale_ge1)
    _ = C_T * (C_s / (N : ℝ) +
          (K : ℝ) ^ (-2 * (m : ℝ)) *
            ∫ τ in (0 : ℝ)..t, ‖smoothToFracSobolev (hu_m τ)‖ ^ 2) := by
        dsimp only [C_T, C_tot, scale, C_s]; ring

/-- Explicit `(K, N, m, u, u_K, P, I, X, X_0)`-independent prefactor `C_T > 0` for
`combined_hneg_s_error_bound_galerkin_linear_uniform` (`main.tex:1029`). -/
def combinedLinearUniformConst (d : ℕ) (s : ℝ) (a₀ : Fin d → ℝ)
    (D r₀ M_u C_N T : ℝ) : ℝ :=
  let M_a : ℝ := ∑ j : Fin d, |a₀ j|
  let C_rate : ℝ := max M_a |r₀|
  let C₁ := prop32GronwallConst d D T C_rate M_u
  let C_gron0 := prop31GronwallRate d 0 s D M_a |r₀| 0 0
  let C_qv0 := prop31TrueQvRate d s D |r₀| C_N
  let C₂ := Real.exp (C_gron0 * T) * max 1 (2 * C_qv0 * T)
  max (2 * C₂ * (2 * (agmonConst d s) ^ 2 + 1)) (2 * C₁ + 4 * C₂)

/-- Strict positivity of `combinedLinearUniformConst`. -/
theorem combinedLinearUniformConst_pos (d : ℕ) (s : ℝ) (a₀ : Fin d → ℝ)
    (D r₀ M_u C_N T : ℝ) :
    0 < combinedLinearUniformConst d s a₀ D r₀ M_u C_N T := by
  dsimp only [combinedLinearUniformConst]
  have h1 : 0 < prop32GronwallConst d D T (max (∑ j : Fin d, |a₀ j|) |r₀|) M_u :=
    prop32GronwallConst_pos _ _ _ _ _
  have h2 : 0 < Real.exp (prop31GronwallRate d 0 s D (∑ j : Fin d, |a₀ j|) |r₀| 0 0 * T) *
      max 1 (2 * prop31TrueQvRate d s D |r₀| C_N * T) :=
    mul_pos (Real.exp_pos _) (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))
  exact lt_of_lt_of_le (by positivity) (le_max_right _ _)

/-- **$K$- and $N$-Uniform Combined Convergence for Constant-Coefficient Non-Conservative ADR
with Galerkin-Projected Initial Data (`u_K(0) = 𝒫_K(u(0))`, `main.tex:1029`)**: combines
`prop_u_K_mu_linear_uniform`, `prop_u_u_K`, `norm_sq_sub_cubeProjFun_smooth_le`, and
`expected_sobErrEnergy_iid_le` with explicit `(K, N, m, u, u_K, P, I, X, X_0)`-independent
constant `combinedLinearUniformConst`. -/
theorem combined_hneg_s_error_bound_galerkin_linear_uniform {d m K N : ℕ} {s : ℝ}
    (hs : (d : ℝ) / 2 + 1 < s) (hK : 1 ≤ K) (hN : 1 ≤ N)
    (a₀ : Fin d → ℝ) {D : ℝ} (hD : 0 < D) (r₀ : ℝ)
    {M_u C_N T : ℝ} (hT : 0 < T) (hMu : 0 ≤ M_u) (hCN : 0 ≤ C_N)
    {u uK : ℝ → Torus2Pi d → ℝ}
    (hu : IsScalarADRSolution (fun _ ↦ a₀) D (fun _ ↦ r₀) T u)
    (huK : IsProjectedADRSolution (fun _ ↦ a₀) D (fun _ ↦ r₀) K T uK)
    (hu_m : ∀ t, TorusContDiff m (u t))
    (hu_m_c : ContinuousOn (fun t ↦ ‖smoothToFracSobolev (hu_m t)‖ ^ 2) (Set.Icc 0 T))
    (hu_inf : ∀ t ∈ Set.Icc 0 T, ∀ x, |u t x| ≤ M_u)
    (hu_c : ContinuousOn (fun p : ℝ × Torus2Pi d ↦ u p.1 p.2) (Set.Icc 0 T ×ˢ Set.univ))
    (huK_c : ContinuousOn (fun p : ℝ × Torus2Pi d ↦ uK p.1 p.2) (Set.Icc 0 T ×ˢ Set.univ))
    (hurhs_c : ContinuousOn
      (fun p : ℝ × Torus2Pi d ↦ scalarADRRhs (fun _ ↦ a₀) D (fun _ ↦ r₀) (u p.1) p.2)
      (Set.Ioo 0 T ×ˢ Set.univ))
    (huKrhs_c : ContinuousOn
      (fun p : ℝ × Torus2Pi d ↦ projectedADRRhs (fun _ ↦ a₀) D (fun _ ↦ r₀) K (uK p.1) p.2)
      (Set.Ioo 0 T ×ˢ Set.univ))
    (hu0_nonneg : ∀ x, 0 ≤ u 0 x)
    (hu0_mass : ∫ x : Torus2Pi d, u 0 x ∂torusMeasure d = 1)
    (huK0 : ∀ x, uK 0 x = cubeProjFun K (u 0) x)
    {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {I : ℝ → Ω → Finset ι} {X : ℝ → Ω → ι → Torus2Pi d}
    (hbd : IsBranchingDiffusionProcess (fun _ ↦ a₀) D (fun _ ↦ r₀) K N T P I X)
    (hcard : ∀ t ∈ Set.Icc 0 T, ∀ ω, ((I t ω).card : ℝ) ≤ C_N * (N : ℝ))
    {X₀ : Ω → Fin N → Torus2Pi d}
    (hlaw0 : ∀ i : Fin N, HasLaw (fun ω ↦ X₀ ω i) (initDensityMeasure (u 0)) P)
    (hindep0 : Pairwise fun i l : Fin N ↦ IndepFun (fun ω ↦ X₀ ω i) (fun ω ↦ X₀ ω l) P)
    (hemp0 : ∀ ω, empiricalMeasure N (fun i : I 0 ω ↦ X 0 ω i) =
      empiricalMeasure N (fun i : Fin N ↦ X₀ ω i)) :
    let C_T := combinedLinearUniformConst d s a₀ D r₀ M_u C_N T
    ∀ t ∈ Set.Icc 0 T,
      expectedFullSobErrSq N hs hu P I X t ≤
        C_T * (1 / (N : ℝ) +
          (K : ℝ) ^ (-2 * (m : ℝ)) *
            (‖smoothToFracSobolev (hu_m 0)‖ ^ 2 +
              ∫ τ in (0 : ℝ)..t, ‖smoothToFracSobolev (hu_m τ)‖ ^ 2)) := by
  intro C_T t ht
  have hs0 : (d : ℝ) / 2 < s := by linarith
  have hs_nonpos : -s ≤ 0 := by linarith [show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity]
  have h0_cc : (0 : ℝ) ∈ Set.Icc 0 T := Set.left_mem_Icc.2 hT.le
  let M_a : ℝ := ∑ j : Fin d, |a₀ j|
  let C_rate : ℝ := max M_a |r₀|
  have hMa : 0 ≤ M_a := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hCr : 0 ≤ C_rate := hMa.trans (le_max_left _ _)
  have ha_bd : ∀ _z : ℝ, ∀ j : Fin d, |a₀ j| ≤ C_rate := fun _ j ↦
    (Finset.single_le_sum (f := fun i : Fin d ↦ |a₀ i|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans (le_max_left _ _)
  have hr_bd : ∀ _z : ℝ, |r₀| ≤ C_rate := fun _ ↦ le_max_right _ _
  have hproj := prop_u_u_K hK hD hT hCr hMu ha_bd
    (fun _ _ _ ↦ by simp only [sub_self, abs_zero]; positivity) hr_bd
    (fun _ _ ↦ by simp only [sub_self, abs_zero]; positivity)
    hu huK hu_m hu_m_c hu_inf hu_c huK_c hurhs_c huKrhs_c
  let C₁ := prop32GronwallConst d D T C_rate M_u
  have hC₁ : 0 < C₁ := prop32GronwallConst_pos _ _ _ _ _
  let C_gron0 := prop31GronwallRate d 0 s D M_a |r₀| 0 0
  let C_qv0 := prop31TrueQvRate d s D |r₀| C_N
  let C₂ : ℝ := Real.exp (C_gron0 * T) * max 1 (2 * C_qv0 * T)
  have hpart : ∀ t ∈ Set.Icc 0 T,
      2 * expectedParticleSobErrEnergy N hs huK P I X t ≤
        C₂ * (2 * expectedParticleSobErrEnergy N hs huK P I X 0 + 1 / (N : ℝ)) :=
    prop_u_K_mu_linear_uniform hs a₀ hD r₀ hT hN hCN huK huK_c huKrhs_c hbd hcard
  let diffNormSq : ∀ τ (hτ : τ ∈ Set.Icc 0 T), ℝ := fun τ hτ ↦
    ‖l2ToFracSobolev_of_nonpos hs_nonpos
      (memLp_two_cont_torus
        ((((isScalarADRSolution_def (fun _ ↦ a₀) D (fun _ ↦ r₀) T u).1 hu).1 τ hτ).continuous.sub
          (((isProjectedADRSolution_def (fun _ ↦ a₀) D (fun _ ↦ r₀) K T uK).1 huK).1
            τ hτ).continuous))‖ ^ 2
  have hL2_0_le : (∫ x : Torus2Pi d, (u 0 x - uK 0 x) ^ 2 ∂torusMeasure d) ≤
      (K : ℝ) ^ (-2 * (m : ℝ)) * ‖smoothToFracSobolev (hu_m 0)‖ ^ 2 := by
    have heq : (fun x : Torus2Pi d ↦ (u 0 x - uK 0 x) ^ 2) =
        fun x ↦ (u 0 x - cubeProjFun K (u 0) x) ^ 2 := by
      ext x; rw [huK0 x]
    rw [heq]
    exact norm_sq_sub_cubeProjFun_smooth_le hK (hu_m 0)
  have hd0_le : diffNormSq 0 h0_cc ≤
      (K : ℝ) ^ (-2 * (m : ℝ)) * ‖smoothToFracSobolev (hu_m 0)‖ ^ 2 := by
    have hf := memLp_two_cont_torus
      ((((isScalarADRSolution_def (fun _ ↦ a₀) D (fun _ ↦ r₀) T u).1 hu).1 0 h0_cc).continuous.sub
        (((isProjectedADRSolution_def (fun _ ↦ a₀) D (fun _ ↦ r₀) K T uK).1 huK).1
          0 h0_cc).continuous)
    exact ((pow_le_pow_left₀ (norm_nonneg _)
      (norm_l2ToFracSobolev_of_nonpos_le hs_nonpos hf) 2).trans_eq
      (norm_l2ToFracSobolev_sq hf)).trans hL2_0_le
  have hF0_le : expectedFullSobErrSq N hs hu P I X 0 ≤
      (agmonConst d s) ^ 2 * (1 / (N : ℝ)) := by
    have hu0_cont : Continuous (u 0) :=
      (((isScalarADRSolution_def (fun _ ↦ a₀) D (fun _ ↦ r₀) T u).1 hu).1 0 h0_cc).continuous
    rw [expectedFullSobErrSq_def]
    simp only [h0_cc, ↓reduceDIte]
    have hpt : (fun ω ↦ ‖fullSobErr N hs hu I X 0 h0_cc ω‖ ^ 2) =
        fun ω ↦ 2 * sobErrEnergy
          (l2ToFracSobolev_neg hs0 (memLp_two_cont_torus hu0_cont) -
            measureToFracSobolev hs0 (empiricalMeasure N (fun i : Fin N ↦ X₀ ω i))) := by
      ext ω
      rw [two_mul_sobErrEnergy]
      congr 2
      ext k
      simp only [fullSobErr_def, TorusFracSobolev.sub_coeff,
        l2ToFracSobolev_of_nonpos_coeff, l2ToFracSobolev_neg_coeff,
        measureToFracSobolev_coeff, hemp0 ω]
    rw [hpt, integral_const_mul]
    have hiid := expected_sobErrEnergy_iid_le hN hs0 hu0_cont hu0_nonneg hu0_mass hlaw0 hindep0
    calc 2 * _
        ≤ 2 * (((agmonConst d s) ^ 2 / 2) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hiid zero_le_two
      _ = (agmonConst d s) ^ 2 * (1 / (N : ℝ)) := by ring
  have hE0_int := integrable_particleSobErrEnergy hN hs hCN huK hbd hcard 0 h0_cc
  have hF0_int := integrable_fullSobErrSq hN hs hCN hu hbd hcard 0 h0_cc
  have hE0_bound :
      2 * expectedParticleSobErrEnergy N hs huK P I X 0 ≤
        2 * ((K : ℝ) ^ (-2 * (m : ℝ)) * ‖smoothToFracSobolev (hu_m 0)‖ ^ 2) +
          2 * (agmonConst d s) ^ 2 * (1 / (N : ℝ)) := by
    have hdom0 : Integrable
        (fun ω ↦ 2 * diffNormSq 0 h0_cc + 2 * ‖fullSobErr N hs hu I X 0 h0_cc ω‖ ^ 2) P :=
      ((integrable_const (2 * diffNormSq 0 h0_cc)).add (hF0_int.const_mul 2)).congr
        (ae_of_all _ fun _ ↦ by dsimp only [Pi.add_apply])
    have hint := integral_mono (hE0_int.const_mul 2) hdom0
      (two_mul_sobErrEnergy_particleSobErr_le N hs hu huK I X 0 h0_cc)
    rw [integral_const_mul, integral_add (integrable_const _) (hF0_int.const_mul 2),
      integral_const, integral_const_mul, probReal_univ, one_smul] at hint
    rw [expectedParticleSobErrEnergy_def]
    rw [expectedFullSobErrSq_def] at hF0_le
    simp only [h0_cc, ↓reduceDIte] at hF0_le ⊢
    linarith [hd0_le, hF0_le]
  let CN_pref : ℝ := 2 * C₂ * (2 * (agmonConst d s) ^ 2 + 1)
  let CK_pref : ℝ := 2 * C₁ + 4 * C₂
  have hEt_int := integrable_particleSobErrEnergy hN hs hCN huK hbd hcard t ht
  have hFt_int := integrable_fullSobErrSq hN hs hCN hu hbd hcard t ht
  have hEt_bound :
      expectedFullSobErrSq N hs hu P I X t ≤
        2 * diffNormSq t ht + 4 * expectedParticleSobErrEnergy N hs huK P I X t := by
    have hdom_t : Integrable
        (fun ω ↦ 2 * diffNormSq t ht +
          4 * sobErrEnergy (particleSobErr N hs huK I X t ht ω)) P :=
      ((integrable_const (2 * diffNormSq t ht)).add (hEt_int.const_mul 4)).congr
        (ae_of_all _ fun _ ↦ by dsimp only [Pi.add_apply])
    have hint := integral_mono hFt_int hdom_t (norm_fullSobErr_sq_le N hs hu huK I X t ht)
    rw [integral_add (integrable_const _) (hEt_int.const_mul 4),
      integral_const, integral_const_mul, probReal_univ, one_smul] at hint
    rw [expectedFullSobErrSq_def, expectedParticleSobErrEnergy_def]
    simp only [ht, ↓reduceDIte]
    exact hint
  have hdiff_t_bound :
      diffNormSq t ht ≤
        C₁ * ((K : ℝ) ^ (-2 * (m : ℝ)) *
          (‖smoothToFracSobolev (hu_m 0)‖ ^ 2 +
            ∫ τ in (0 : ℝ)..t, ‖smoothToFracSobolev (hu_m τ)‖ ^ 2)) := by
    have hf := memLp_two_cont_torus
      ((((isScalarADRSolution_def (fun _ ↦ a₀) D (fun _ ↦ r₀) T u).1 hu).1 t ht).continuous.sub
        (((isProjectedADRSolution_def (fun _ ↦ a₀) D (fun _ ↦ r₀) K T uK).1 huK).1
          t ht).continuous)
    have hl2 : diffNormSq t ht ≤ ∫ x : Torus2Pi d, (u t x - uK t x) ^ 2 ∂torusMeasure d :=
      (pow_le_pow_left₀ (norm_nonneg _)
        (norm_l2ToFracSobolev_of_nonpos_le hs_nonpos hf) 2).trans_eq (norm_l2ToFracSobolev_sq hf)
    calc diffNormSq t ht
        ≤ C₁ * ((∫ x : Torus2Pi d, (u 0 x - uK 0 x) ^ 2 ∂torusMeasure d) +
            (K : ℝ) ^ (-2 * (m : ℝ)) *
              ∫ τ in (0 : ℝ)..t, ‖smoothToFracSobolev (hu_m τ)‖ ^ 2) :=
          hl2.trans (hproj t ht)
      _ ≤ C₁ * ((K : ℝ) ^ (-2 * (m : ℝ)) * ‖smoothToFracSobolev (hu_m 0)‖ ^ 2 +
            (K : ℝ) ^ (-2 * (m : ℝ)) *
              ∫ τ in (0 : ℝ)..t, ‖smoothToFracSobolev (hu_m τ)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add hL2_0_le le_rfl) hC₁.le
      _ = C₁ * ((K : ℝ) ^ (-2 * (m : ℝ)) *
            (‖smoothToFracSobolev (hu_m 0)‖ ^ 2 +
              ∫ τ in (0 : ℝ)..t, ‖smoothToFracSobolev (hu_m τ)‖ ^ 2)) := by ring
  have hKm_nn : 0 ≤ (K : ℝ) ^ (-2 * (m : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg K) _
  have hIt_nn : 0 ≤ ∫ τ in (0 : ℝ)..t, ‖smoothToFracSobolev (hu_m τ)‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _
  have hKterm_nn : 0 ≤ (K : ℝ) ^ (-2 * (m : ℝ)) *
      (‖smoothToFracSobolev (hu_m 0)‖ ^ 2 +
        ∫ τ in (0 : ℝ)..t, ‖smoothToFracSobolev (hu_m τ)‖ ^ 2) :=
    mul_nonneg hKm_nn (add_nonneg (sq_nonneg _) hIt_nn)
  have hpart_t := hpart t ht
  have hpart_0 : 2 * C₂ * (2 * expectedParticleSobErrEnergy N hs huK P I X 0 + 1 / (N : ℝ)) ≤
      CN_pref * (1 / (N : ℝ)) +
        4 * C₂ * ((K : ℝ) ^ (-2 * (m : ℝ)) *
          (‖smoothToFracSobolev (hu_m 0)‖ ^ 2 +
            ∫ τ in (0 : ℝ)..t, ‖smoothToFracSobolev (hu_m τ)‖ ^ 2)) := by
    have hstep := mul_le_mul_of_nonneg_left
      (add_le_add hE0_bound (le_rfl : 1 / (N : ℝ) ≤ 1 / (N : ℝ)))
      (show 0 ≤ 2 * C₂ by positivity)
    have hextra : 0 ≤ 4 * C₂ * ((K : ℝ) ^ (-2 * (m : ℝ)) *
        ∫ τ in (0 : ℝ)..t, ‖smoothToFracSobolev (hu_m τ)‖ ^ 2) :=
      mul_nonneg (by positivity) (mul_nonneg hKm_nn hIt_nn)
    dsimp only [CN_pref]
    linarith
  have hCN_le : CN_pref ≤ C_T := by
    dsimp only [C_T, combinedLinearUniformConst, CN_pref]; exact le_max_left _ _
  have hCK_le : CK_pref ≤ C_T := by
    dsimp only [C_T, combinedLinearUniformConst, CK_pref]; exact le_max_right _ _
  calc expectedFullSobErrSq N hs hu P I X t
      ≤ 2 * diffNormSq t ht + 2 * (2 * expectedParticleSobErrEnergy N hs huK P I X t) := by linarith
    _ ≤ 2 * (C₁ * ((K : ℝ) ^ (-2 * (m : ℝ)) *
          (‖smoothToFracSobolev (hu_m 0)‖ ^ 2 +
            ∫ τ in (0 : ℝ)..t, ‖smoothToFracSobolev (hu_m τ)‖ ^ 2))) +
        2 * C₂ * (2 * expectedParticleSobErrEnergy N hs huK P I X 0 + 1 / (N : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left hdiff_t_bound zero_le_two
        have h2 := mul_le_mul_of_nonneg_left hpart_t zero_le_two
        linarith
    _ ≤ CN_pref * (1 / (N : ℝ)) +
        CK_pref * ((K : ℝ) ^ (-2 * (m : ℝ)) *
          (‖smoothToFracSobolev (hu_m 0)‖ ^ 2 +
            ∫ τ in (0 : ℝ)..t, ‖smoothToFracSobolev (hu_m τ)‖ ^ 2)) := by
        dsimp only [CK_pref]
        linarith [hpart_0]
    _ ≤ C_T * (1 / (N : ℝ)) +
        C_T * ((K : ℝ) ^ (-2 * (m : ℝ)) *
          (‖smoothToFracSobolev (hu_m 0)‖ ^ 2 +
            ∫ τ in (0 : ℝ)..t, ‖smoothToFracSobolev (hu_m τ)‖ ^ 2)) :=
        add_le_add
          (mul_le_mul_of_nonneg_right hCN_le (by positivity))
          (mul_le_mul_of_nonneg_right hCK_le hKterm_nn)
    _ = C_T * (1 / (N : ℝ) +
          (K : ℝ) ^ (-2 * (m : ℝ)) *
            (‖smoothToFracSobolev (hu_m 0)‖ ^ 2 +
              ∫ τ in (0 : ℝ)..t, ‖smoothToFracSobolev (hu_m τ)‖ ^ 2)) := by ring

end CombinedConvergence

/-! ### 2. Discrete Multi-Step Splitting Algorithms (Algorithms 4 and 5) -/

section DiscreteSplittingAlgorithms

/-- Canonical periodic representative `Torus2Pi d → EuclideanSpace ℝ (Fin d)` via
`QuotientAddGroup.mk_surjective`. -/
noncomputable def torusLiftPoint {d : ℕ} (y : Torus2Pi d) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun j ↦
    Classical.choose (QuotientAddGroup.mk_surjective (y j))

/-- Projecting `torusLiftPoint y` back to `Torus2Pi d` recovers `y` identically. -/
@[simp, grind =] theorem euclideanToTorus2Pi_torusLiftPoint {d : ℕ} (y : Torus2Pi d) :
    euclideanToTorus2Pi (torusLiftPoint y) = y := by
  ext j
  simpa [euclideanToTorus2Pi_def, torusLiftPoint] using
    Classical.choose_spec (QuotientAddGroup.mk_surjective (y j))

/-- One discrete splitting particle step on `Torus2Pi d` in Algorithm 4 (`alg:linear`):
Euler–Maruyama propagation on `ℝ^d` projected modulo `2πℤ` followed by `birthDeathList`. -/
noncomputable def sbmLinearStepParticles {d : ℕ} (S : List (Torus2Pi d)) (τ : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (ξ : ℕ → EuclideanSpace ℝ (Fin d)) (mult : ℕ → ℕ) : List (Torus2Pi d) :=
  sbmTorusNextParticles (S.map torusLiftPoint) τ b σ
    (fun i : Fin (S.map torusLiftPoint).length ↦ ξ i.1)
    (fun i : Fin (sbmTorusPropagate (S.map torusLiftPoint) τ b σ
      (fun j : Fin (S.map torusLiftPoint).length ↦ ξ j.1)).length ↦ mult i.1)

/-- Refreshed Fourier-projected scalar field `ũ_{n+1} = Z * 𝒫_K(μ_{n+1})` after one step of
Algorithm 4 (`alg:linear`). -/
noncomputable def sbmLinearStepField {d : ℕ} (Z : ℝ) (K N : ℕ) (S : List (Torus2Pi d)) (τ : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (ξ : ℕ → EuclideanSpace ℝ (Fin d)) (mult : ℕ → ℕ) (x : Torus2Pi d) : ℝ :=
  Z * cubeProjMeasure K (listEmpiricalMeasure N (sbmLinearStepParticles S τ b σ ξ mult)) x

/-- Exact conditional post-branching expectation identity for one step of Algorithm 4
(`alg:linear`, `main.tex:1034-1065`). -/
theorem integral_sbmLinearStepField {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    (Z : ℝ) (K N : ℕ) (S : List (Torus2Pi d)) {τ : ℝ} (hτ : 0 ≤ τ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (ξ : ℕ → EuclideanSpace ℝ (Fin d)) {r : Torus2Pi d → ℝ} (hr : Measurable r)
    {mult : ℕ → Ω → ℕ}
    (hmult : ∀ (i : Fin (sbmTorusPropagate (S.map torusLiftPoint) τ b σ
      (fun j : Fin (S.map torusLiftPoint).length ↦ ξ j.1)).length),
      HasLaw (mult i.1)
        (branchOffspringLaw (r ((sbmTorusPropagate (S.map torusLiftPoint) τ b σ
          (fun j : Fin (S.map torusLiftPoint).length ↦ ξ j.1)).get i)) τ hτ) P)
    (x : Torus2Pi d) :
    ∫ ω, sbmLinearStepField Z K N S τ b σ ξ (fun k ↦ mult k ω) x ∂P =
      Z * cubeProjMeasure K (expReweightMeasure r τ
        (listEmpiricalMeasure N (sbmTorusPropagate (S.map torusLiftPoint) τ b σ
          (fun j : Fin (S.map torusLiftPoint).length ↦ ξ j.1)))) x := by
  dsimp only [sbmLinearStepField, sbmLinearStepParticles]
  have h := integral_sbmTorusStep Z K N (S.map torusLiftPoint) hτ b σ
    (fun j : Fin (S.map torusLiftPoint).length ↦ ξ j.1) hr hmult x
  simp only [sbmTorusStep_def] at h
  exact h

/-- Recursive multi-step state `(S_n, 𝒰_n)` for Algorithm 4 (`alg:linear`, `main.tex:1034-1065`)
over `nSteps` steps of size `τ`. -/
noncomputable def sbmLinearRunState {d : ℕ} (Z : ℝ) (K N : ℕ)
    (S₀ : List (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (ξ : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) (mult : ℕ → ℕ → ℕ) :
    ℕ → List (Torus2Pi d) × List (Torus2Pi d → ℝ)
  | 0 =>
      let S_init := S₀.map euclideanToTorus2Pi
      (S_init, [fun x ↦ Z * cubeProjMeasure K (listEmpiricalMeasure N S_init) x])
  | n + 1 =>
      let prev := sbmLinearRunState Z K N S₀ τ b σ ξ mult n
      let S_next := sbmLinearStepParticles prev.1 τ b σ (ξ n) (mult n)
      let u_next := fun x ↦ Z * cubeProjMeasure K (listEmpiricalMeasure N S_next) x
      (S_next, prev.2 ++ [u_next])

/-- Complete multi-step solution sequence `𝒰 = [ũ_0, ũ_1, ..., ũ_{nSteps}]` produced by
Algorithm 4 (`alg:linear`, `main.tex:1034-1065`). -/
noncomputable def sbmLinearRun {d : ℕ} (Z : ℝ) (K N : ℕ)
    (S₀ : List (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (ξ : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) (mult : ℕ → ℕ → ℕ) (nSteps : ℕ) :
    List (Torus2Pi d → ℝ) :=
  (sbmLinearRunState Z K N S₀ τ b σ ξ mult nSteps).2

/-- `sbmLinearRun` produces `nSteps + 1` time slices `[ũ_0, ..., ũ_{nSteps}]`. -/
@[simp, grind =] theorem length_sbmLinearRun {d : ℕ} (Z : ℝ) (K N : ℕ)
    (S₀ : List (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (ξ : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) (mult : ℕ → ℕ → ℕ) (nSteps : ℕ) :
    (sbmLinearRun Z K N S₀ τ b σ ξ mult nSteps).length = nSteps + 1 := by
  induction nSteps with
  | zero => simp [sbmLinearRun, sbmLinearRunState]
  | succ n ih => simp [sbmLinearRun, sbmLinearRunState] at ih ⊢; omega

/-- Starred-position torus particle list `S_{u,n,*}` for the cell species in Algorithm 5
(`alg:ks`, `main.tex:1124-1126`), driven by the coupled drift `ksKolmogorovDriftU` and
diffusion strength `σ_u = √2` (`kolmogorovDiffusionSigma 1`). -/
noncomputable def ksStarredParticlesU {d : ℕ} (Z_u Z_v : ℝ) (K N_u N_v : ℕ)
    (χ : ℝ → ℝ) (S_u S_v : List (Torus2Pi d)) (τ : ℝ)
    (ξ_u : ℕ → EuclideanSpace ℝ (Fin d)) : List (Torus2Pi d) :=
  let ρ_u := cubeProjMeasure K (listEmpiricalMeasure N_u S_u)
  let ρ_v := cubeProjMeasure K (listEmpiricalMeasure N_v S_v)
  let b_u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦
    (WithLp.equiv 2 (Fin d → ℝ)).symm
      (ksKolmogorovDriftU Z_u Z_v χ ρ_u ρ_v (euclideanToTorus2Pi y))
  sbmTorusPropagate (S_u.map torusLiftPoint) τ b_u (kolmogorovDiffusionSigma 1)
    (fun i : Fin (S_u.map torusLiftPoint).length ↦ ξ_u i.1)

/-- Starred-position torus particle list `S_{v,n,*}` for the chemical species in Algorithm 5
(`alg:ks`, `main.tex:1124-1126`), with zero drift and diffusion `σ_v = √2`. -/
noncomputable def ksStarredParticlesV {d : ℕ} (S_v : List (Torus2Pi d)) (τ : ℝ)
    (ξ_v : ℕ → EuclideanSpace ℝ (Fin d)) : List (Torus2Pi d) :=
  sbmTorusPropagate (S_v.map torusLiftPoint) τ (fun _ ↦ 0) (kolmogorovDiffusionSigma 1)
    (fun i : Fin (S_v.map torusLiftPoint).length ↦ ξ_v i.1)

/-- One discrete splitting step `(S_{u,n+1}, S_{v,n+1})` for the two-species Keller–Segel
system in Algorithm 5 (`alg:ks`, `main.tex:1122-1133`): SDE propagation to starred positions,
starred-position Fourier interpolation `ρ̃_u^*, ρ̃_v^*`, and two-species birth–death branching. -/
noncomputable def ksStepParticles {d : ℕ} (Z_u Z_v : ℝ) (K N_u N_v : ℕ)
    (χ : ℝ → ℝ) (S_u S_v : List (Torus2Pi d)) (τ : ℝ)
    (ξ_u ξ_v : ℕ → EuclideanSpace ℝ (Fin d)) (mult_u mult_v : ℕ → ℕ) :
    List (Torus2Pi d) × List (Torus2Pi d) :=
  let S_u_star := ksStarredParticlesU Z_u Z_v K N_u N_v χ S_u S_v τ ξ_u
  let S_v_star := ksStarredParticlesV S_v τ ξ_v
  (birthDeathList S_u_star (fun i : Fin S_u_star.length ↦ mult_u i.1),
   birthDeathList S_v_star (fun i : Fin S_v_star.length ↦ mult_v i.1))

/-- Refreshed cell field `ũ_{n+1} = Z_u * 𝒫_K(μ_{u,n+1})` after one step of Algorithm 5. -/
noncomputable def ksStepFieldU {d : ℕ} (Z_u Z_v : ℝ) (K N_u N_v : ℕ)
    (χ : ℝ → ℝ) (S_u S_v : List (Torus2Pi d)) (τ : ℝ)
    (ξ_u ξ_v : ℕ → EuclideanSpace ℝ (Fin d)) (mult_u mult_v : ℕ → ℕ) (x : Torus2Pi d) : ℝ :=
  Z_u * cubeProjMeasure K (listEmpiricalMeasure N_u
    (ksStepParticles Z_u Z_v K N_u N_v χ S_u S_v τ ξ_u ξ_v mult_u mult_v).1) x

/-- Refreshed chemical field `ṽ_{n+1} = Z_v * 𝒫_K(μ_{v,n+1})` after one step of Algorithm 5. -/
noncomputable def ksStepFieldV {d : ℕ} (Z_u Z_v : ℝ) (K N_u N_v : ℕ)
    (χ : ℝ → ℝ) (S_u S_v : List (Torus2Pi d)) (τ : ℝ)
    (ξ_u ξ_v : ℕ → EuclideanSpace ℝ (Fin d)) (mult_u mult_v : ℕ → ℕ) (x : Torus2Pi d) : ℝ :=
  Z_v * cubeProjMeasure K (listEmpiricalMeasure N_v
    (ksStepParticles Z_u Z_v K N_u N_v χ S_u S_v τ ξ_u ξ_v mult_u mult_v).2) x

/-- Exact conditional post-branching expectation for the cell field `ũ_{n+1}` in Algorithm 5
(`alg:ks`, `main.tex:1131-1137`) given starred-position rates
`r_u = ksReactionRateU Z_u Z_v f_u ρ̃_u^* ρ̃_v^*`. -/
theorem integral_ksStepFieldU {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    (Z_u Z_v : ℝ) (K N_u N_v : ℕ) (χ : ℝ → ℝ) (f_u : ℝ → ℝ → ℝ)
    (S_u S_v : List (Torus2Pi d)) {τ : ℝ} (hτ : 0 ≤ τ)
    (ξ_u ξ_v : ℕ → EuclideanSpace ℝ (Fin d))
    (hr_u : Measurable (ksReactionRateU Z_u Z_v f_u
      (cubeProjMeasure K (listEmpiricalMeasure N_u
        (ksStarredParticlesU Z_u Z_v K N_u N_v χ S_u S_v τ ξ_u)))
      (cubeProjMeasure K (listEmpiricalMeasure N_v (ksStarredParticlesV S_v τ ξ_v)))))
    {mult_u : ℕ → Ω → ℕ} (mult_v : ℕ → Ω → ℕ)
    (hmult_u : ∀ i : Fin (ksStarredParticlesU Z_u Z_v K N_u N_v χ S_u S_v τ ξ_u).length,
      HasLaw (mult_u i.1)
        (branchOffspringLaw (ksReactionRateU Z_u Z_v f_u
          (cubeProjMeasure K (listEmpiricalMeasure N_u
            (ksStarredParticlesU Z_u Z_v K N_u N_v χ S_u S_v τ ξ_u)))
          (cubeProjMeasure K (listEmpiricalMeasure N_v (ksStarredParticlesV S_v τ ξ_v)))
          ((ksStarredParticlesU Z_u Z_v K N_u N_v χ S_u S_v τ ξ_u).get i)) τ hτ) P)
    (x : Torus2Pi d) :
    ∫ ω, ksStepFieldU Z_u Z_v K N_u N_v χ S_u S_v τ ξ_u ξ_v
        (fun k ↦ mult_u k ω) (fun k ↦ mult_v k ω) x ∂P =
      Z_u * cubeProjMeasure K (expReweightMeasure
        (ksReactionRateU Z_u Z_v f_u
          (cubeProjMeasure K (listEmpiricalMeasure N_u
            (ksStarredParticlesU Z_u Z_v K N_u N_v χ S_u S_v τ ξ_u)))
          (cubeProjMeasure K (listEmpiricalMeasure N_v (ksStarredParticlesV S_v τ ξ_v)))) τ
        (listEmpiricalMeasure N_u
          (ksStarredParticlesU Z_u Z_v K N_u N_v χ S_u S_v τ ξ_u))) x := by
  dsimp only [ksStepFieldU, ksStepParticles, ksStarredParticlesU]
  have h := integral_sbmTorusStep Z_u K N_u (S_u.map torusLiftPoint) hτ
    (fun y ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm
      (ksKolmogorovDriftU Z_u Z_v χ
        (cubeProjMeasure K (listEmpiricalMeasure N_u S_u))
        (cubeProjMeasure K (listEmpiricalMeasure N_v S_v)) (euclideanToTorus2Pi y)))
    (kolmogorovDiffusionSigma 1)
    (fun j : Fin (S_u.map torusLiftPoint).length ↦ ξ_u j.1) hr_u hmult_u x
  dsimp only [ksStarredParticlesU] at h
  simp only [sbmTorusStep_def, sbmTorusNextParticles_def] at h
  exact h

/-- Exact conditional post-branching expectation for the chemical field `ṽ_{n+1}` in Algorithm 5
(`alg:ks`, `main.tex:1131-1137`) given starred-position rates
`r_v = ksReactionRateV Z_u Z_v f_v ρ̃_u^* ρ̃_v^*`. -/
theorem integral_ksStepFieldV {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    (Z_u Z_v : ℝ) (K N_u N_v : ℕ) (χ : ℝ → ℝ) (f_v : ℝ → ℝ → ℝ)
    (S_u S_v : List (Torus2Pi d)) {τ : ℝ} (hτ : 0 ≤ τ)
    (ξ_u ξ_v : ℕ → EuclideanSpace ℝ (Fin d))
    (hr_v : Measurable (ksReactionRateV Z_u Z_v f_v
      (cubeProjMeasure K (listEmpiricalMeasure N_u
        (ksStarredParticlesU Z_u Z_v K N_u N_v χ S_u S_v τ ξ_u)))
      (cubeProjMeasure K (listEmpiricalMeasure N_v (ksStarredParticlesV S_v τ ξ_v)))))
    (mult_u : ℕ → Ω → ℕ) {mult_v : ℕ → Ω → ℕ}
    (hmult_v : ∀ i : Fin (ksStarredParticlesV S_v τ ξ_v).length,
      HasLaw (mult_v i.1)
        (branchOffspringLaw (ksReactionRateV Z_u Z_v f_v
          (cubeProjMeasure K (listEmpiricalMeasure N_u
            (ksStarredParticlesU Z_u Z_v K N_u N_v χ S_u S_v τ ξ_u)))
          (cubeProjMeasure K (listEmpiricalMeasure N_v (ksStarredParticlesV S_v τ ξ_v)))
          ((ksStarredParticlesV S_v τ ξ_v).get i)) τ hτ) P)
    (x : Torus2Pi d) :
    ∫ ω, ksStepFieldV Z_u Z_v K N_u N_v χ S_u S_v τ ξ_u ξ_v
        (fun k ↦ mult_u k ω) (fun k ↦ mult_v k ω) x ∂P =
      Z_v * cubeProjMeasure K (expReweightMeasure
        (ksReactionRateV Z_u Z_v f_v
          (cubeProjMeasure K (listEmpiricalMeasure N_u
            (ksStarredParticlesU Z_u Z_v K N_u N_v χ S_u S_v τ ξ_u)))
          (cubeProjMeasure K (listEmpiricalMeasure N_v (ksStarredParticlesV S_v τ ξ_v)))) τ
        (listEmpiricalMeasure N_v (ksStarredParticlesV S_v τ ξ_v))) x := by
  dsimp only [ksStepFieldV, ksStepParticles, ksStarredParticlesV]
  have h := integral_sbmTorusStep Z_v K N_v (S_v.map torusLiftPoint) hτ (fun _ ↦ 0)
    (kolmogorovDiffusionSigma 1)
    (fun j : Fin (S_v.map torusLiftPoint).length ↦ ξ_v j.1) hr_v hmult_v x
  dsimp only [ksStarredParticlesV] at h
  simp only [sbmTorusStep_def, sbmTorusNextParticles_def] at h
  exact h

/-- Recursive multi-step state `(S_{u,n}, S_{v,n}, 𝒰_n, 𝒱_n)` for Algorithm 5
(`alg:ks`, `main.tex:1102-1143`). -/
noncomputable def ksRunState {d : ℕ} (Z_u Z_v : ℝ) (K N_u N_v : ℕ) (χ : ℝ → ℝ)
    (S_u0 S_v0 : List (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (ξ_u ξ_v : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) (mult_u mult_v : ℕ → ℕ → ℕ) :
    ℕ → (List (Torus2Pi d) × List (Torus2Pi d)) ×
      (List (Torus2Pi d → ℝ) × List (Torus2Pi d → ℝ))
  | 0 =>
      let Su_init := S_u0.map euclideanToTorus2Pi
      let Sv_init := S_v0.map euclideanToTorus2Pi
      ((Su_init, Sv_init),
       ([fun x ↦ Z_u * cubeProjMeasure K (listEmpiricalMeasure N_u Su_init) x],
        [fun x ↦ Z_v * cubeProjMeasure K (listEmpiricalMeasure N_v Sv_init) x]))
  | n + 1 =>
      let prev := ksRunState Z_u Z_v K N_u N_v χ S_u0 S_v0 τ ξ_u ξ_v mult_u mult_v n
      let S_next := ksStepParticles Z_u Z_v K N_u N_v χ prev.1.1 prev.1.2 τ
        (ξ_u n) (ξ_v n) (mult_u n) (mult_v n)
      let u_next := fun x ↦ Z_u * cubeProjMeasure K (listEmpiricalMeasure N_u S_next.1) x
      let v_next := fun x ↦ Z_v * cubeProjMeasure K (listEmpiricalMeasure N_v S_next.2) x
      (S_next, (prev.2.1 ++ [u_next], prev.2.2 ++ [v_next]))

/-- Complete multi-step discrete field sequences `(𝒰, 𝒱)` produced by Algorithm 5
(`alg:ks`, `main.tex:1102-1143`). -/
noncomputable def ksRun {d : ℕ} (Z_u Z_v : ℝ) (K N_u N_v : ℕ) (χ : ℝ → ℝ)
    (S_u0 S_v0 : List (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (ξ_u ξ_v : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) (mult_u mult_v : ℕ → ℕ → ℕ) (nSteps : ℕ) :
    List (Torus2Pi d → ℝ) × List (Torus2Pi d → ℝ) :=
  (ksRunState Z_u Z_v K N_u N_v χ S_u0 S_v0 τ ξ_u ξ_v mult_u mult_v nSteps).2

/-- `ksRun` produces `nSteps + 1` time slices for both `𝒰` and `𝒱`. -/
theorem length_ksRun {d : ℕ} (Z_u Z_v : ℝ) (K N_u N_v : ℕ) (χ : ℝ → ℝ)
    (S_u0 S_v0 : List (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (ξ_u ξ_v : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) (mult_u mult_v : ℕ → ℕ → ℕ) (nSteps : ℕ) :
    (ksRun Z_u Z_v K N_u N_v χ S_u0 S_v0 τ ξ_u ξ_v mult_u mult_v nSteps).1.length = nSteps + 1 ∧
    (ksRun Z_u Z_v K N_u N_v χ S_u0 S_v0 τ ξ_u ξ_v mult_u mult_v nSteps).2.length = nSteps + 1 := by
  induction nSteps with
  | zero => simp [ksRun, ksRunState]
  | succ n ih =>
      simp [ksRun, ksRunState] at ih ⊢
      omega

end DiscreteSplittingAlgorithms

/-! ### 3. Genuine Stochastic Non-Conservative 2D Joint Witness for Section 3 -/

section JointWitness2D

private theorem realTrigProd_zero_2d (x : Torus2Pi 2) :
    realTrigProd (0 : Fin 2 → ℤ) x = (2 * Real.pi)⁻¹ := by
  rw [realTrigProd_def, Fin.prod_univ_two]
  simp only [Pi.zero_apply, realTrig1D_def, ↓reduceIte]
  rw [← mul_inv, Real.mul_self_sqrt (by positivity)]

private theorem abs_realTrigProd_2d_le_inv_pi (k : Fin 2 → ℤ) (x : Torus2Pi 2) :
    |realTrigProd k x| ≤ Real.pi⁻¹ := by
  refine (abs_realTrigProd_le k x).trans_eq ?_
  rw [sq, ← mul_inv, Real.mul_self_sqrt Real.pi_pos.le]

private theorem torusLaplacian_realTrigProd10 (x : Torus2Pi 2) :
    torusLaplacian (realTrigProd ![1, 0]) x = -realTrigProd ![1, 0] x := by
  rw [torusLaplacian_realTrigProd]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Int.cast_one, Int.cast_zero]
  ring

private theorem torusLaplacian_realTrigProd20 (x : Torus2Pi 2) :
    torusLaplacian (realTrigProd ![2, 0]) x = -4 * realTrigProd ![2, 0] x := by
  rw [torusLaplacian_realTrigProd]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Int.cast_ofNat, Int.cast_zero]
  ring

private theorem cubeTrigCoeff_threeMode_2d (c₀ c₁ c₂ : ℝ) (k : Fin 2 → ℤ) :
    cubeTrigCoeff
      (fun x : Torus2Pi 2 ↦ c₀ * realTrigProd 0 x + c₁ * realTrigProd ![1, 0] x +
        c₂ * realTrigProd ![2, 0] x) k =
      (if (0 : Fin 2 → ℤ) = k then c₀ else 0) +
        (if (![1, 0] : Fin 2 → ℤ) = k then c₁ else 0) +
        (if (![2, 0] : Fin 2 → ℤ) = k then c₂ else 0) := by
  rw [cubeTrigCoeff_def]
  have hi0 : Integrable (fun x : Torus2Pi 2 ↦ (c₀ * realTrigProd 0 x) * realTrigProd k x)
      (torusMeasure 2) :=
    ((continuous_const.mul (continuous_realTrigProd 0)).mul (continuous_realTrigProd k))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi1 : Integrable (fun x : Torus2Pi 2 ↦ (c₁ * realTrigProd ![1, 0] x) * realTrigProd k x)
      (torusMeasure 2) :=
    ((continuous_const.mul (continuous_realTrigProd ![1, 0])).mul (continuous_realTrigProd k))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi2 : Integrable (fun x : Torus2Pi 2 ↦ (c₂ * realTrigProd ![2, 0] x) * realTrigProd k x)
      (torusMeasure 2) :=
    ((continuous_const.mul (continuous_realTrigProd ![2, 0])).mul (continuous_realTrigProd k))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi01 : Integrable (fun x : Torus2Pi 2 ↦
      (c₀ * realTrigProd 0 x) * realTrigProd k x +
        (c₁ * realTrigProd ![1, 0] x) * realTrigProd k x) (torusMeasure 2) :=
    (hi0.add hi1).congr (ae_of_all _ fun _ ↦ by dsimp only [Pi.add_apply])
  have hsplit : (fun x : Torus2Pi 2 ↦
      (c₀ * realTrigProd 0 x + c₁ * realTrigProd ![1, 0] x + c₂ * realTrigProd ![2, 0] x) *
        realTrigProd k x) =
      fun x ↦ ((c₀ * realTrigProd 0 x) * realTrigProd k x +
          (c₁ * realTrigProd ![1, 0] x) * realTrigProd k x) +
        (c₂ * realTrigProd ![2, 0] x) * realTrigProd k x := by
    ext x; ring
  rw [hsplit, integral_add hi01 hi2, integral_add hi0 hi1]
  simp_rw [mul_assoc, integral_const_mul, integral_realTrigProd_mul]
  by_cases h0 : (0 : Fin 2 → ℤ) = k <;>
    by_cases h1 : (![1, 0] : Fin 2 → ℤ) = k <;>
    by_cases h2 : (![2, 0] : Fin 2 → ℤ) = k <;>
    simp [h0, h1, h2]

private theorem norm_sub_single_bd_2d_pos_lb {v : TorusFracSobolev 2 (-3)}
    (hv0 : (2 * Real.pi)⁻¹ * Real.exp (-1) ≤ v.coeff 0)
    (hvy1 : v.coeff ![0, 1] = 0) (hvy2 : v.coeff ![0, -1] = 0)
    (I₀ : Finset (Fin 1)) (X₀ : Fin 1 → Torus2Pi 2) :
    min ((2 * Real.pi)⁻¹ ^ 2 * Real.exp (-2)) (1 / (16 * Real.pi ^ 2)) ≤
      ‖v - measureToFracSobolev (by norm_num : ((2 : ℕ) : ℝ) / 2 < 3)
        (empiricalMeasure 1 (fun i : I₀ ↦ X₀ i))‖ ^ 2 := by
  let μ := empiricalMeasure 1 (fun i : I₀ ↦ X₀ i)
  let diff := v - measureToFracSobolev (by norm_num : ((2 : ℕ) : ℝ) / 2 < 3) μ
  by_cases hmem : (0 : Fin 1) ∈ I₀
  · have hI_univ : I₀ = Finset.univ := by
      ext i; rw [Subsingleton.elim i 0]; simp [hmem]
    let kp : Fin 2 → ℤ := ![0, 1]
    let km : Fin 2 → ℤ := ![0, -1]
    have hne : kp ≠ km := by intro h; have h1 := congrFun h 1; simp [kp, km] at h1
    have htwo := sum_le_hasSum ({kp, km} : Finset (Fin 2 → ℤ))
      (fun k _ ↦ mul_nonneg (torusModeWeight_rpow_pos (-3) k).le (sq_nonneg _))
      (TorusFracSobolev.hasSum_norm_sq diff)
    rw [Finset.sum_pair hne] at htwo
    have hwp : torusModeWeight kp ^ (-3 : ℝ) = 1 / 8 := by
      have hw : torusModeWeight kp = 2 := by
        simp [torusModeWeight_def, Fin.sum_univ_two, kp]; norm_num
      rw [hw]; norm_num
    have hwm : torusModeWeight km ^ (-3 : ℝ) = 1 / 8 := by
      have hw : torusModeWeight km = 2 := by
        simp [torusModeWeight_def, Fin.sum_univ_two, km]; norm_num
      rw [hw]; norm_num
    have hm_val : ∀ k : Fin 2 → ℤ, cubeMeasureCoeff μ k = realTrigProd k (X₀ 0) := fun k ↦ by
      dsimp only [μ]
      rw [cubeMeasureCoeff_def, ← measurePairing_def,
        measurePairing_empiricalMeasure_finset 1 I₀ X₀ (continuous_realTrigProd k).measurable,
        hI_univ, Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul]
    have hcp : diff.coeff kp = -realTrigProd kp (X₀ 0) := by
      dsimp only [diff, kp]
      rw [TorusFracSobolev.sub_coeff, hvy1, measureToFracSobolev_coeff, hm_val, zero_sub]
    have hcm : diff.coeff km = -realTrigProd km (X₀ 0) := by
      dsimp only [diff, km]
      rw [TorusFracSobolev.sub_coeff, hvy2, measureToFracSobolev_coeff, hm_val, zero_sub]
    have hsq_sum : (realTrigProd kp (X₀ 0)) ^ 2 + (realTrigProd km (X₀ 0)) ^ 2 =
        1 / (2 * Real.pi ^ 2) := by
      rw [realTrigProd_def, realTrigProd_def, Fin.prod_univ_two, Fin.prod_univ_two]
      simp only [kp, km, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have h0_sq : (realTrig1D 0 (X₀ 0 0)) ^ 2 = (2 * Real.pi)⁻¹ := by
        rw [realTrig1D_def]; simp only [↓reduceIte, inv_pow]; rw [Real.sq_sqrt (by positivity)]
      rw [mul_pow, mul_pow, h0_sq, ← mul_add, realTrig1D_one_sq_add_neg_one_sq (X₀ 0 1)]
      field_simp [Real.pi_pos.ne']
    rw [hwp, hwm, hcp, hcm, neg_sq, neg_sq, ← mul_add, hsq_sum] at htwo
    refine (min_le_right _ _).trans (le_trans ?_ htwo)
    linarith [show (1 / 8 : ℝ) * (1 / (2 * Real.pi ^ 2)) = 1 / (16 * Real.pi ^ 2) by ring]
  · have hI_emp : I₀ = ∅ := by
      ext i; rw [Subsingleton.elim i 0]; simp [hmem]
    have hm0 : cubeMeasureCoeff μ 0 = 0 := by
      dsimp only [μ]
      rw [cubeMeasureCoeff_def, ← measurePairing_def,
        measurePairing_empiricalMeasure_finset 1 I₀ X₀ (continuous_realTrigProd 0).measurable,
        hI_emp]
      simp
    have hterm0 := le_hasSum (TorusFracSobolev.hasSum_norm_sq diff) (0 : Fin 2 → ℤ)
      fun k _ ↦ mul_nonneg (torusModeWeight_rpow_pos (-3) k).le (sq_nonneg _)
    have hw0 : torusModeWeight (0 : Fin 2 → ℤ) ^ (-3 : ℝ) = 1 := by
      have hw : torusModeWeight (0 : Fin 2 → ℤ) = 1 := by simp [torusModeWeight_def]
      rw [hw, Real.one_rpow]
    have hc0 : diff.coeff 0 = v.coeff 0 := by
      dsimp only [diff]
      rw [TorusFracSobolev.sub_coeff, measureToFracSobolev_coeff, hm0, sub_zero]
    rw [hw0, hc0, one_mul] at hterm0
    have hsq_lb : (2 * Real.pi)⁻¹ ^ 2 * Real.exp (-2) ≤ (v.coeff 0) ^ 2 := by
      have he2 : Real.exp (-2) = Real.exp (-1) ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [he2, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hv0 2
    exact (min_le_left _ _).trans (hsq_lb.trans hterm0)

/-- **Genuine Stochastic Non-Conservative 2D Joint Witness (`witness_2d_error_estimates_joint`)**:
simultaneously inhabits `IsScalarADRSolution`, `IsProjectedADRSolution` (with strictly positive
`u_K > 0` and `u_K(0) = 𝒫_1(u(0))`), and `IsBranchingDiffusionProcess` on `Torus2Pi 2` (`d = 2,
s = 3, m = 2, K = 1, N = 1, T = 1`) for the non-conservative reaction-diffusion PDE with death
rate `r ≡ -1` (`D = 1, a ≡ 0`), driven by a stochastic Brownian-death particle initialized from
`initDensityMeasure (u 0)`, with non-empty initial population, strictly positive $L^2$ truncation
error, strictly positive `expectedParticleSobErrEnergy`, strictly positive `expectedFullSobErrSq`,
and the quantitative convergence bound of `combined_hneg_s_error_bound_galerkin_linear_uniform`. -/
theorem witness_2d_error_estimates_joint :
    let hs : ((2 : ℕ) : ℝ) / 2 + 1 < (3 : ℝ) := by norm_num
    let u : ℝ → Torus2Pi 2 → ℝ := fun t x ↦
      Real.exp (-t) * (4 * Real.pi ^ 2)⁻¹ +
        Real.exp (-2 * t) * (16 * Real.pi)⁻¹ * realTrigProd ![1, 0] x +
        Real.exp (-5 * t) * (16 * Real.pi)⁻¹ * realTrigProd ![2, 0] x
    let uK : ℝ → Torus2Pi 2 → ℝ := fun t x ↦
      Real.exp (-t) * (4 * Real.pi ^ 2)⁻¹ +
        Real.exp (-2 * t) * (16 * Real.pi)⁻¹ * realTrigProd ![1, 0] x
    let ν₀ : Measure (Fin 1 → Torus2Pi 2) :=
      Measure.pi fun _ : Fin 1 ↦ initDensityMeasure (u 0)
    let P : Measure (ConstCoeffBDSpace 2 1) := constCoeffBDMeasure ν₀
    let I := constCoeffBDAlive (d := 2) (N := 1) 1
    let X := constCoeffBDPos (d := 2) (N := 1) (fun _ ↦ 0) 1
    let hm_t : ∀ t : ℝ, TorusContDiff (2 : ℕ) (u t) := fun t ↦
      ((torusContDiff_const 2 (Real.exp (-t) * (4 * Real.pi ^ 2)⁻¹)).add
        ((torusContDiff_realTrigProd 2 ![1, 0]).const_mul
          (Real.exp (-2 * t) * (16 * Real.pi)⁻¹))).add
        ((torusContDiff_realTrigProd 2 ![2, 0]).const_mul
          (Real.exp (-5 * t) * (16 * Real.pi)⁻¹))
    ∃ (hu : IsScalarADRSolution (fun _ _ ↦ 0) 1 (fun _ ↦ -(1 : ℝ)) 1 u)
      (huK : IsProjectedADRSolution (fun _ _ ↦ 0) 1 (fun _ ↦ -(1 : ℝ)) 1 1 uK)
      (_hbd : IsBranchingDiffusionProcess (fun _ _ ↦ 0) 1 (fun _ ↦ -(1 : ℝ)) 1 1 1 P I X),
      ((∀ ω, (I 0 ω).Nonempty) ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, 0 < uK t x)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        0 < ∫ x : Torus2Pi 2, (u t x - uK t x) ^ 2 ∂torusMeasure 2) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        0 < expectedParticleSobErrEnergy (s := 3) 1 hs huK P I X t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        0 < expectedFullSobErrSq (s := 3) 1 hs hu P I X t) ∧
      (∃ C_T > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        expectedFullSobErrSq (s := 3) 1 hs hu P I X t ≤
          C_T * (1 / ((1 : ℕ) : ℝ) +
            ((1 : ℕ) : ℝ) ^ (-2 * ((2 : ℕ) : ℝ)) *
              (‖smoothToFracSobolev (hm_t 0)‖ ^ 2 +
                ∫ τ in (0 : ℝ)..t, ‖smoothToFracSobolev (hm_t τ)‖ ^ 2))) := by
  intro hs u uK ν₀ P I X hm_t
  let k₁ : Fin 2 → ℤ := ![1, 0]
  let k₂ : Fin 2 → ℤ := ![2, 0]
  have hc_const : TorusContDiff 2 (fun _ : Torus2Pi 2 ↦ (4 * Real.pi ^ 2)⁻¹) :=
    torusContDiff_const 2 _
  have hc_k1 := torusContDiff_realTrigProd 2 k₁
  have hc_k2 := torusContDiff_realTrigProd 2 k₂
  -- 1. `u 0` is a positive smooth probability density on `Torus2Pi 2`
  have hu0_pos : ∀ x : Torus2Pi 2, 0 < u 0 x := fun x ↦ by
    dsimp only [u]
    simp only [neg_zero, mul_zero, Real.exp_zero, one_mul]
    have hb1 := abs_realTrigProd_2d_le_inv_pi k₁ x
    have hb2 := abs_realTrigProd_2d_le_inv_pi k₂ x
    have h1 : -(16 * Real.pi ^ 2)⁻¹ ≤ (16 * Real.pi)⁻¹ * realTrigProd k₁ x := by
      have h := neg_abs_le ((16 * Real.pi)⁻¹ * realTrigProd k₁ x)
      rw [abs_mul, abs_of_pos (by positivity : 0 < (16 * Real.pi)⁻¹)] at h
      have hm := mul_le_mul_of_nonneg_left hb1 (by positivity : 0 ≤ (16 * Real.pi)⁻¹)
      have heq : (16 * Real.pi)⁻¹ * Real.pi⁻¹ = (16 * Real.pi ^ 2)⁻¹ := by
        field_simp [Real.pi_pos.ne']
      linarith
    have h2 : -(16 * Real.pi ^ 2)⁻¹ ≤ (16 * Real.pi)⁻¹ * realTrigProd k₂ x := by
      have h := neg_abs_le ((16 * Real.pi)⁻¹ * realTrigProd k₂ x)
      rw [abs_mul, abs_of_pos (by positivity : 0 < (16 * Real.pi)⁻¹)] at h
      have hm := mul_le_mul_of_nonneg_left hb2 (by positivity : 0 ≤ (16 * Real.pi)⁻¹)
      have heq : (16 * Real.pi)⁻¹ * Real.pi⁻¹ = (16 * Real.pi ^ 2)⁻¹ := by
        field_simp [Real.pi_pos.ne']
      linarith
    have hbase : 2 * (16 * Real.pi ^ 2)⁻¹ < (4 * Real.pi ^ 2)⁻¹ := by
      have hpi2 : 0 < Real.pi ^ 2 := by positivity
      rw [show 2 * (16 * Real.pi ^ 2)⁻¹ = 2 / (16 * Real.pi ^ 2) by ring,
        show (4 * Real.pi ^ 2)⁻¹ = 4 / (16 * Real.pi ^ 2) by field_simp [Real.pi_pos.ne']; ring]
      exact div_lt_div_of_pos_right (by norm_num) (by positivity)
    dsimp only [k₁, k₂] at h1 h2
    linarith
  have hu0_nonneg : ∀ x : Torus2Pi 2, 0 ≤ u 0 x := fun x ↦ (hu0_pos x).le
  have hu_threeMode : ∀ t : ℝ, u t = fun x : Torus2Pi 2 ↦
      (Real.exp (-t) * (2 * Real.pi)⁻¹) * realTrigProd 0 x +
        (Real.exp (-2 * t) * (16 * Real.pi)⁻¹) * realTrigProd k₁ x +
        (Real.exp (-5 * t) * (16 * Real.pi)⁻¹) * realTrigProd k₂ x := fun t ↦ by
    ext x
    dsimp only [u, k₁, k₂]
    rw [realTrigProd_zero_2d]
    field_simp [Real.pi_pos.ne']
    ring
  have huK_threeMode : ∀ t : ℝ, uK t = fun x : Torus2Pi 2 ↦
      (Real.exp (-t) * (2 * Real.pi)⁻¹) * realTrigProd 0 x +
        (Real.exp (-2 * t) * (16 * Real.pi)⁻¹) * realTrigProd k₁ x +
        0 * realTrigProd k₂ x := fun t ↦ by
    ext x
    dsimp only [uK, k₁, k₂]
    rw [realTrigProd_zero_2d]
    field_simp [Real.pi_pos.ne']
    ring
  have hu0_mass : ∫ x : Torus2Pi 2, u 0 x ∂torusMeasure 2 = 1 := by
    have h1 : (fun x : Torus2Pi 2 ↦ u 0 x) =
        fun x ↦ (2 * Real.pi) * (u 0 x * realTrigProd 0 x) := by
      ext x; rw [realTrigProd_zero_2d]; field_simp [Real.pi_pos.ne']
    rw [h1, integral_const_mul, ← cubeTrigCoeff_def, hu_threeMode 0]
    dsimp only [k₁, k₂]
    rw [cubeTrigCoeff_threeMode_2d]
    have h10 : (![1, 0] : Fin 2 → ℤ) ≠ 0 := by intro h; have h0 := congrFun h 0; simp at h0
    have h20 : (![2, 0] : Fin 2 → ℤ) ≠ 0 := by intro h; have h0 := congrFun h 0; simp at h0
    simp only [↓reduceIte, h10, h20, neg_zero, Real.exp_zero, one_mul, add_zero]
    field_simp [Real.pi_pos.ne']
  have hu0_cont : Continuous (u 0) := (hm_t 0).continuous
  have : IsProbabilityMeasure (initDensityMeasure (u 0)) :=
    isProbabilityMeasure_initDensityMeasure hu0_cont hu0_nonneg hu0_mass
  have : IsProbabilityMeasure ν₀ := by dsimp only [ν₀]; infer_instance
  have : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  -- 2. Verify `IsScalarADRSolution`, `IsProjectedADRSolution`, and `IsBranchingDiffusionProcess`
  have hu : IsScalarADRSolution (fun _ _ ↦ 0) 1 (fun _ ↦ -(1 : ℝ)) 1 u := by
    rw [isScalarADRSolution_def]
    refine ⟨fun t _ ↦ hm_t t,
      fun _ _ _ ↦ by simpa only [zero_mul] using torusContDiff_const 1 (0 : ℝ), fun t _ x ↦ ?_⟩
    have hlap : torusLaplacian (u t) x =
        -(Real.exp (-2 * t) * (16 * Real.pi)⁻¹ * realTrigProd k₁ x) -
          4 * (Real.exp (-5 * t) * (16 * Real.pi)⁻¹ * realTrigProd k₂ x) := by
      let f₀ : Torus2Pi 2 → ℝ := fun _ ↦ Real.exp (-t) * (4 * Real.pi ^ 2)⁻¹
      let f₁ : Torus2Pi 2 → ℝ := fun y ↦
        (Real.exp (-2 * t) * (16 * Real.pi)⁻¹) * realTrigProd k₁ y
      let f₂ : Torus2Pi 2 → ℝ := fun y ↦
        (Real.exp (-5 * t) * (16 * Real.pi)⁻¹) * realTrigProd k₂ y
      have hu_split : u t = fun y ↦ f₀ y + (f₁ y + f₂ y) := by
        ext y; dsimp only [u, f₀, f₁, f₂, k₁, k₂]; ring
      have hf0 : TorusContDiff 2 f₀ := torusContDiff_const 2 _
      have hf1 : TorusContDiff 2 f₁ := hc_k1.const_mul _
      have hf2 : TorusContDiff 2 f₂ := hc_k2.const_mul _
      rw [hu_split, torusLaplacian_add hf0 (hf1.add hf2) x, torusLaplacian_add hf1 hf2 x]
      dsimp only [f₀, f₁, f₂]
      rw [torusLaplacian_const, torusLaplacian_const_mul _ hc_k1 x,
        torusLaplacian_const_mul _ hc_k2 x, torusLaplacian_realTrigProd10,
        torusLaplacian_realTrigProd20]
      ring
    have hrhs : scalarADRRhs (d := 2) (fun _ _ ↦ 0) 1 (fun _ ↦ -(1 : ℝ)) (u t) x =
        -(Real.exp (-t) * (4 * Real.pi ^ 2)⁻¹) -
          2 * (Real.exp (-2 * t) * (16 * Real.pi)⁻¹ * realTrigProd k₁ x) -
          5 * (Real.exp (-5 * t) * (16 * Real.pi)⁻¹ * realTrigProd k₂ x) := by
      rw [scalarADRRhs_def,
        show (fun y j ↦ (0 : ℝ) * u t y) = fun _ _ : _ ↦ (0 : ℝ) by ext; ring,
        torusDiv_zero, zero_add, one_mul, hlap]
      dsimp only [u, k₁, k₂]; ring
    rw [hrhs]
    have hd0 := (((hasDerivAt_id t).neg).exp).mul_const ((4 * Real.pi ^ 2)⁻¹)
    have hd1 := ((((hasDerivAt_id t).const_mul (-2 : ℝ)).exp).mul_const ((16 * Real.pi)⁻¹))
      |>.mul_const (realTrigProd k₁ x)
    have hd2 := ((((hasDerivAt_id t).const_mul (-5 : ℝ)).exp).mul_const ((16 * Real.pi)⁻¹))
      |>.mul_const (realTrigProd k₂ x)
    refine ((hd0.add hd1).add hd2).congr_deriv ?_
    simp only [Pi.neg_apply, id]; ring
  have huK : IsProjectedADRSolution (fun _ _ ↦ 0) 1 (fun _ ↦ -(1 : ℝ)) 1 1 uK := by
    rw [isProjectedADRSolution_def]
    refine ⟨fun t _ ↦ (hc_const.const_mul _).add (hc_k1.const_mul _),
      fun _ _ _ ↦ by simpa only [zero_mul] using torusContDiff_const 1 (0 : ℝ), fun t _ x ↦ ?_⟩
    have hlap : torusLaplacian (uK t) x =
        -(Real.exp (-2 * t) * (16 * Real.pi)⁻¹ * realTrigProd k₁ x) := by
      let f₀ : Torus2Pi 2 → ℝ := fun _ ↦ Real.exp (-t) * (4 * Real.pi ^ 2)⁻¹
      let f₁ : Torus2Pi 2 → ℝ := fun y ↦
        (Real.exp (-2 * t) * (16 * Real.pi)⁻¹) * realTrigProd k₁ y
      have hf0 : TorusContDiff 2 f₀ := torusContDiff_const 2 _
      have hf1 : TorusContDiff 2 f₁ := hc_k1.const_mul _
      have huK_split : uK t = fun y ↦ f₀ y + f₁ y := rfl
      rw [huK_split, torusLaplacian_add hf0 hf1 x]
      dsimp only [f₀, f₁]
      rw [torusLaplacian_const, torusLaplacian_const_mul _ hc_k1 x, torusLaplacian_realTrigProd10]
      ring
    have hrhs : projectedADRRhs (d := 2) (fun _ _ ↦ 0) 1 (fun _ ↦ -(1 : ℝ)) 1 (uK t) x =
        -(Real.exp (-t) * (4 * Real.pi ^ 2)⁻¹) -
          2 * (Real.exp (-2 * t) * (16 * Real.pi)⁻¹ * realTrigProd k₁ x) := by
      rw [projectedADRRhs_def,
        show (fun y j ↦ (0 : ℝ) * uK t y) = fun _ _ : _ ↦ (0 : ℝ) by ext; ring,
        torusDiv_zero, zero_add, one_mul, hlap]
      dsimp only [uK, k₁]; ring
    rw [hrhs]
    have hd0 := (((hasDerivAt_id t).neg).exp).mul_const ((4 * Real.pi ^ 2)⁻¹)
    have hd1 := ((((hasDerivAt_id t).const_mul (-2 : ℝ)).exp).mul_const ((16 * Real.pi)⁻¹))
      |>.mul_const (realTrigProd k₁ x)
    refine (hd0.add hd1).congr_deriv ?_
    simp only [Pi.neg_apply, id]; ring
  have hbd : IsBranchingDiffusionProcess (fun _ _ ↦ 0) 1 (fun _ ↦ -(1 : ℝ)) 1 1 1 P I X :=
    isBranchingDiffusionProcess_constCoeff (fun _ ↦ 0) zero_le_one zero_le_one 1 1 1 ν₀
  -- 3. Non-empty initial population & strict positivity `0 < uK t x`
  have hI0_ne : ∀ ω : ConstCoeffBDSpace 2 1, (I 0 ω).Nonempty := fun ω ↦ by
    dsimp only [I]
    rw [constCoeffBDAlive_zero]
    exact ⟨0, Finset.mem_univ 0⟩
  have huK_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : Torus2Pi 2, 0 < uK t x := fun t ht x ↦ by
    dsimp only [uK]
    have hexp_le : Real.exp (-2 * t) ≤ Real.exp (-t) :=
      Real.exp_le_exp.2 (by linarith [ht.1])
    have hb1 := abs_realTrigProd_2d_le_inv_pi k₁ x
    have hterm_abs : |Real.exp (-2 * t) * (16 * Real.pi)⁻¹ * realTrigProd k₁ x| ≤
        Real.exp (-t) * (16 * Real.pi ^ 2)⁻¹ := by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_pos (by positivity : 0 < (16 * Real.pi)⁻¹)]
      calc Real.exp (-2 * t) * (16 * Real.pi)⁻¹ * |realTrigProd k₁ x|
          ≤ Real.exp (-t) * (16 * Real.pi)⁻¹ * Real.pi⁻¹ :=
            mul_le_mul (mul_le_mul_of_nonneg_right hexp_le (by positivity)) hb1
              (abs_nonneg _) (by positivity)
        _ = Real.exp (-t) * (16 * Real.pi ^ 2)⁻¹ := by field_simp [Real.pi_pos.ne']
    have hlow := (neg_abs_le _).trans' (neg_le_neg hterm_abs)
    have hdiff_pos : 0 < Real.exp (-t) * ((4 * Real.pi ^ 2)⁻¹ - (16 * Real.pi ^ 2)⁻¹) := by
      refine mul_pos (Real.exp_pos _) ?_
      rw [show (4 * Real.pi ^ 2)⁻¹ - (16 * Real.pi ^ 2)⁻¹ = 3 / (16 * Real.pi ^ 2) by
        field_simp [Real.pi_pos.ne']; ring]
      positivity
    dsimp only [k₁] at hlow
    linarith
  -- 4. Strictly positive L^2 truncation error on `[0, 1]`
  have htrunc_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 < ∫ x : Torus2Pi 2, (u t x - uK t x) ^ 2 ∂torusMeasure 2 := fun t _ ↦ by
    have heq : (fun x : Torus2Pi 2 ↦ (u t x - uK t x) ^ 2) =
        fun x ↦ (Real.exp (-5 * t) * (16 * Real.pi)⁻¹) ^ 2 *
          (realTrigProd k₂ x * realTrigProd k₂ x) := by
      ext x; dsimp only [u, uK, k₂]; ring
    rw [heq, integral_const_mul, integral_realTrigProd_mul]
    simp only [↓reduceIte, mul_one]
    positivity
  -- 5. Strictly positive `expectedParticleSobErrEnergy` and `expectedFullSobErrSq` on `[0, 1]`
  let c_lb : ℝ := min ((2 * Real.pi)⁻¹ ^ 2 * Real.exp (-2)) (1 / (16 * Real.pi ^ 2))
  have hc_lb_pos : 0 < c_lb := lt_min (by positivity) (by positivity)
  have hk0_ne1 : (0 : Fin 2 → ℤ) ≠ ![1, 0] := by intro h; have h0 := congrFun h 0; simp at h0
  have hk0_ne2 : (0 : Fin 2 → ℤ) ≠ ![2, 0] := by intro h; have h0 := congrFun h 0; simp at h0
  have hk1_ne2 : (![1, 0] : Fin 2 → ℤ) ≠ ![2, 0] := by intro h; have h0 := congrFun h 0; simp at h0
  have hy1_0 : (0 : Fin 2 → ℤ) ≠ ![0, 1] := by intro h; have h1 := congrFun h 1; simp at h1
  have hy1_1 : (![1, 0] : Fin 2 → ℤ) ≠ ![0, 1] := by intro h; have h1 := congrFun h 1; simp at h1
  have hy1_2 : (![2, 0] : Fin 2 → ℤ) ≠ ![0, 1] := by intro h; have h1 := congrFun h 1; simp at h1
  have hy2_0 : (0 : Fin 2 → ℤ) ≠ ![0, -1] := by intro h; have h1 := congrFun h 1; simp at h1
  have hy2_1 : (![1, 0] : Fin 2 → ℤ) ≠ ![0, -1] := by intro h; have h1 := congrFun h 1; simp at h1
  have hy2_2 : (![2, 0] : Fin 2 → ℤ) ≠ ![0, -1] := by intro h; have h1 := congrFun h 1; simp at h1
  have hpart_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 < expectedParticleSobErrEnergy (s := 3) 1 hs huK P I X t := fun t ht ↦ by
    rw [expectedParticleSobErrEnergy_def]
    simp only [ht, ↓reduceDIte]
    have hE_int := integrable_particleSobErrEnergy le_rfl hs zero_le_one huK hbd
      (fun τ _ ω ↦ card_constCoeffBDAlive_le 1 τ ω) t ht
    let vK := l2ToFracSobolev_of_nonpos (by norm_num : -(3 : ℝ) ≤ 0)
      (memLp_two_cont_torus
        (((isProjectedADRSolution_def (fun _ _ ↦ 0) 1 (fun _ ↦ -(1 : ℝ)) 1 1 uK).1 huK).1
          t ht).continuous)
    have hvK0 : (2 * Real.pi)⁻¹ * Real.exp (-1) ≤ vK.coeff 0 := by
      rw [l2ToFracSobolev_of_nonpos_coeff, huK_threeMode t]
      dsimp only [k₁, k₂]
      rw [cubeTrigCoeff_threeMode_2d]
      simp only [↓reduceIte, Ne.symm hk0_ne1, Ne.symm hk0_ne2, add_zero, mul_comm (Real.exp (-t))]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [ht.2])) (by positivity)
    have hvK_y1 : vK.coeff ![0, 1] = 0 := by
      rw [l2ToFracSobolev_of_nonpos_coeff, huK_threeMode t]
      dsimp only [k₁, k₂]
      rw [cubeTrigCoeff_threeMode_2d]
      simp [hy1_0, hy1_1, hy1_2]
    have hvK_y2 : vK.coeff ![0, -1] = 0 := by
      rw [l2ToFracSobolev_of_nonpos_coeff, huK_threeMode t]
      dsimp only [k₁, k₂]
      rw [cubeTrigCoeff_threeMode_2d]
      simp [hy2_0, hy2_1, hy2_2]
    have hpt : ∀ ω : ConstCoeffBDSpace 2 1,
        (1 / 2 : ℝ) * c_lb ≤
          sobErrEnergy (particleSobErr (s := 3) 1 hs huK I X t ht ω) := fun ω ↦ by
      rw [sobErrEnergy_def, particleSobErr_def]
      exact mul_le_mul_of_nonneg_left
        (norm_sub_single_bd_2d_pos_lb hvK0 hvK_y1 hvK_y2 (I t ω) (X t ω)) (by positivity)
    have hint := integral_mono (integrable_const ((1 / 2 : ℝ) * c_lb)) hE_int hpt
    rw [integral_const, probReal_univ, one_smul] at hint
    exact (mul_pos (by positivity) hc_lb_pos).trans_le hint
  have hfull_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 < expectedFullSobErrSq (s := 3) 1 hs hu P I X t := fun t ht ↦ by
    rw [expectedFullSobErrSq_def]
    simp only [ht, ↓reduceDIte]
    have hF_int := integrable_fullSobErrSq le_rfl hs zero_le_one hu hbd
      (fun τ _ ω ↦ card_constCoeffBDAlive_le 1 τ ω) t ht
    let vu := l2ToFracSobolev_of_nonpos (by norm_num : -(3 : ℝ) ≤ 0)
      (memLp_two_cont_torus
        (((isScalarADRSolution_def (fun _ _ ↦ 0) 1 (fun _ ↦ -(1 : ℝ)) 1 u).1 hu).1
          t ht).continuous)
    have hvu0 : (2 * Real.pi)⁻¹ * Real.exp (-1) ≤ vu.coeff 0 := by
      rw [l2ToFracSobolev_of_nonpos_coeff, hu_threeMode t]
      dsimp only [k₁, k₂]
      rw [cubeTrigCoeff_threeMode_2d]
      simp only [↓reduceIte, Ne.symm hk0_ne1, Ne.symm hk0_ne2, add_zero, mul_comm (Real.exp (-t))]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [ht.2])) (by positivity)
    have hvu_y1 : vu.coeff ![0, 1] = 0 := by
      rw [l2ToFracSobolev_of_nonpos_coeff, hu_threeMode t]
      dsimp only [k₁, k₂]
      rw [cubeTrigCoeff_threeMode_2d]
      simp [hy1_0, hy1_1, hy1_2]
    have hvu_y2 : vu.coeff ![0, -1] = 0 := by
      rw [l2ToFracSobolev_of_nonpos_coeff, hu_threeMode t]
      dsimp only [k₁, k₂]
      rw [cubeTrigCoeff_threeMode_2d]
      simp [hy2_0, hy2_1, hy2_2]
    have hpt : ∀ ω : ConstCoeffBDSpace 2 1,
        c_lb ≤ ‖fullSobErr (s := 3) 1 hs hu I X t ht ω‖ ^ 2 := fun ω ↦ by
      rw [fullSobErr_def]
      exact norm_sub_single_bd_2d_pos_lb hvu0 hvu_y1 hvu_y2 (I t ω) (X t ω)
    have hint := integral_mono (integrable_const c_lb) hF_int hpt
    rw [integral_const, probReal_univ, one_smul] at hint
    exact hc_lb_pos.trans_le hint
  -- 6. Galerkin initial projection `uK 0 = cubeProjFun 1 (u 0)` & combined quantitative bound
  have huK0_gal : ∀ x : Torus2Pi 2, uK 0 x = cubeProjFun 1 (u 0) x := fun x ↦ by
    rw [cubeProjFun_def]
    have hk0_mem : (0 : Fin 2 → ℤ) ∈ cubeModes 2 1 := by simp [mem_cubeModes_iff]
    have hk1_mem : (![1, 0] : Fin 2 → ℤ) ∈ cubeModes 2 1 := by
      rw [mem_cubeModes_iff]; intro i; fin_cases i <;> simp
    have hk2_nmem : (![2, 0] : Fin 2 → ℤ) ∉ cubeModes 2 1 := by
      rw [mem_cubeModes_iff]; push Not; exact ⟨0, by simp⟩
    have hsum_eq : (∑ k ∈ cubeModes 2 1, cubeTrigCoeff (u 0) k * realTrigProd k x) =
        ∑ k ∈ ({0, ![1, 0]} : Finset (Fin 2 → ℤ)), cubeTrigCoeff (u 0) k * realTrigProd k x := by
      refine (Finset.sum_subset (fun k hk ↦ ?_) (fun k hk hnot ↦ ?_)).symm
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact hk0_mem
        · exact hk1_mem
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hk_ne2 : k ≠ ![2, 0] := fun h ↦ hk2_nmem (h ▸ hk)
        rw [hu_threeMode 0]
        dsimp only [k₁, k₂]
        rw [cubeTrigCoeff_threeMode_2d]
        simp [Ne.symm hnot.1, Ne.symm hnot.2, Ne.symm hk_ne2]
    rw [hsum_eq, Finset.sum_pair hk0_ne1, hu_threeMode 0, huK_threeMode 0]
    dsimp only [k₁, k₂]
    rw [cubeTrigCoeff_threeMode_2d, cubeTrigCoeff_threeMode_2d]
    simp [hk0_ne1, Ne.symm hk0_ne1, Ne.symm hk0_ne2, Ne.symm hk1_ne2]
  have hm_t_cont : ContinuousOn (fun t ↦ ‖smoothToFracSobolev (hm_t t)‖ ^ 2) (Set.Icc 0 1) := by
    have hnorm_eq : ∀ t : ℝ, ‖smoothToFracSobolev (hm_t t)‖ ^ 2 =
        Real.exp (-2 * t) * ((2 * Real.pi)⁻¹) ^ 2 +
          4 * Real.exp (-4 * t) * ((16 * Real.pi)⁻¹) ^ 2 +
          25 * Real.exp (-10 * t) * ((16 * Real.pi)⁻¹) ^ 2 := fun t ↦ by
      have hfin : ∀ k : Fin 2 → ℤ, k ∉ ({0, ![1, 0], ![2, 0]} : Finset (Fin 2 → ℤ)) →
          torusModeWeight k ^ ((2 : ℕ) : ℝ) * ((smoothToFracSobolev (hm_t t)).coeff k) ^ 2 = 0 := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        rw [smoothToFracSobolev_coeff, hu_threeMode t]
        dsimp only [k₁, k₂]
        rw [cubeTrigCoeff_threeMode_2d]
        simp [Ne.symm hk.1, Ne.symm hk.2.1, Ne.symm hk.2.2]
      rw [TorusFracSobolev.norm_sq_eq_tsum, tsum_eq_sum hfin,
        Finset.sum_insert (by simp [hk0_ne1, hk0_ne2]),
        Finset.sum_pair hk1_ne2]
      have hw0 : torusModeWeight (0 : Fin 2 → ℤ) ^ ((2 : ℕ) : ℝ) = 1 := by
        have h : torusModeWeight (0 : Fin 2 → ℤ) = 1 := by simp [torusModeWeight_def]
        rw [h]; norm_num
      have hw1 : torusModeWeight (![1, 0] : Fin 2 → ℤ) ^ ((2 : ℕ) : ℝ) = 4 := by
        have h : torusModeWeight (![1, 0] : Fin 2 → ℤ) = 2 := by
          simp [torusModeWeight_def, Fin.sum_univ_two]; norm_num
        rw [h]; norm_num
      have hw2 : torusModeWeight (![2, 0] : Fin 2 → ℤ) ^ ((2 : ℕ) : ℝ) = 25 := by
        have h : torusModeWeight (![2, 0] : Fin 2 → ℤ) = 5 := by
          simp [torusModeWeight_def, Fin.sum_univ_two]; norm_num
        rw [h]; norm_num
      rw [hw0, hw1, hw2]
      simp_rw [smoothToFracSobolev_coeff, hu_threeMode t]
      dsimp only [k₁, k₂]
      rw [cubeTrigCoeff_threeMode_2d, cubeTrigCoeff_threeMode_2d, cubeTrigCoeff_threeMode_2d]
      simp only [↓reduceIte, hk0_ne1, Ne.symm hk0_ne1, hk0_ne2, Ne.symm hk0_ne2,
        hk1_ne2, Ne.symm hk1_ne2, add_zero, zero_add]
      have he1 : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have he2 : Real.exp (-2 * t) ^ 2 = Real.exp (-4 * t) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have he5 : Real.exp (-5 * t) ^ 2 = Real.exp (-10 * t) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [mul_pow, mul_pow, mul_pow, he1, he2, he5]
      ring
    rw [funext hnorm_eq]
    fun_prop
  have hu_inf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : Torus2Pi 2, |u t x| ≤ 1 := fun t ht x ↦ by
    dsimp only [u]
    have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [ht.1])
    have he2 : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [ht.1])
    have he5 : Real.exp (-5 * t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [ht.1])
    have hpi : 2 ≤ Real.pi := Real.two_le_pi
    have hpi2 : 4 ≤ Real.pi ^ 2 := by nlinarith
    have hc0 : Real.exp (-t) * (4 * Real.pi ^ 2)⁻¹ ≤ 1 / 16 := by
      calc Real.exp (-t) * (4 * Real.pi ^ 2)⁻¹
          ≤ 1 * (4 * 4 : ℝ)⁻¹ := mul_le_mul he1
            (inv_anti₀ (by norm_num) (by linarith)) (by positivity) zero_le_one
        _ = 1 / 16 := by norm_num
    have hc1 : |Real.exp (-2 * t) * (16 * Real.pi)⁻¹ * realTrigProd k₁ x| ≤ 1 / 32 := by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_pos (by positivity : 0 < (16 * Real.pi)⁻¹)]
      calc Real.exp (-2 * t) * (16 * Real.pi)⁻¹ * |realTrigProd k₁ x|
          ≤ 1 * (16 * 2 : ℝ)⁻¹ * 1 := mul_le_mul
            (mul_le_mul he2 (inv_anti₀ (by norm_num) (by linarith)) (by positivity) zero_le_one)
            (abs_realTrigProd_le_one k₁ x) (abs_nonneg _) (by norm_num)
        _ = 1 / 32 := by norm_num
    have hc2 : |Real.exp (-5 * t) * (16 * Real.pi)⁻¹ * realTrigProd k₂ x| ≤ 1 / 32 := by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_pos (by positivity : 0 < (16 * Real.pi)⁻¹)]
      calc Real.exp (-5 * t) * (16 * Real.pi)⁻¹ * |realTrigProd k₂ x|
          ≤ 1 * (16 * 2 : ℝ)⁻¹ * 1 := mul_le_mul
            (mul_le_mul he5 (inv_anti₀ (by norm_num) (by linarith)) (by positivity) zero_le_one)
            (abs_realTrigProd_le_one k₂ x) (abs_nonneg _) (by norm_num)
        _ = 1 / 32 := by norm_num
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_of_pos (by positivity : 0 < Real.exp (-t) * (4 * Real.pi ^ 2)⁻¹)]
    dsimp only [k₁, k₂] at hc1 hc2
    linarith
  have hu_cont : Continuous (fun p : ℝ × Torus2Pi 2 ↦ u p.1 p.2) := by
    dsimp only [u]
    exact (((Real.continuous_exp.comp continuous_fst.neg).mul continuous_const).add
      (((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul continuous_const).mul
        ((continuous_realTrigProd k₁).comp continuous_snd))).add
      (((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul continuous_const).mul
        ((continuous_realTrigProd k₂).comp continuous_snd))
  have huK_cont : Continuous (fun p : ℝ × Torus2Pi 2 ↦ uK p.1 p.2) := by
    dsimp only [uK]
    exact ((Real.continuous_exp.comp continuous_fst.neg).mul continuous_const).add
      (((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul continuous_const).mul
        ((continuous_realTrigProd k₁).comp continuous_snd))
  have hurhs_cont : Continuous (fun p : ℝ × Torus2Pi 2 ↦
      scalarADRRhs (d := 2) (fun _ _ ↦ 0) 1 (fun _ ↦ -(1 : ℝ)) (u p.1) p.2) := by
    have heq : (fun p : ℝ × Torus2Pi 2 ↦
        scalarADRRhs (d := 2) (fun _ _ ↦ 0) 1 (fun _ ↦ -(1 : ℝ)) (u p.1) p.2) =
        fun p ↦ -(Real.exp (-p.1) * (4 * Real.pi ^ 2)⁻¹) -
          2 * (Real.exp (-2 * p.1) * (16 * Real.pi)⁻¹ * realTrigProd k₁ p.2) -
          5 * (Real.exp (-5 * p.1) * (16 * Real.pi)⁻¹ * realTrigProd k₂ p.2) := by
      ext p
      let f₀ : Torus2Pi 2 → ℝ := fun _ ↦ Real.exp (-p.1) * (4 * Real.pi ^ 2)⁻¹
      let f₁ : Torus2Pi 2 → ℝ := fun y ↦
        (Real.exp (-2 * p.1) * (16 * Real.pi)⁻¹) * realTrigProd k₁ y
      let f₂ : Torus2Pi 2 → ℝ := fun y ↦
        (Real.exp (-5 * p.1) * (16 * Real.pi)⁻¹) * realTrigProd k₂ y
      have hf0 : TorusContDiff 2 f₀ := torusContDiff_const 2 _
      have hf1 : TorusContDiff 2 f₁ := hc_k1.const_mul _
      have hf2 : TorusContDiff 2 f₂ := hc_k2.const_mul _
      have hu_split : u p.1 = fun y ↦ f₀ y + (f₁ y + f₂ y) := by
        ext y; dsimp only [u, f₀, f₁, f₂, k₁, k₂]; ring
      rw [scalarADRRhs_def,
        show (fun y j ↦ (0 : ℝ) * u p.1 y) = fun _ _ : _ ↦ (0 : ℝ) by ext; ring,
        torusDiv_zero, zero_add, one_mul, hu_split,
        torusLaplacian_add hf0 (hf1.add hf2) p.2,
        torusLaplacian_add hf1 hf2 p.2]
      dsimp only [f₀, f₁, f₂]
      rw [torusLaplacian_const, torusLaplacian_const_mul _ hc_k1 p.2,
        torusLaplacian_const_mul _ hc_k2 p.2, torusLaplacian_realTrigProd10,
        torusLaplacian_realTrigProd20]
      ring
    rw [heq]
    exact ((((Real.continuous_exp.comp continuous_fst.neg).mul continuous_const).neg.sub
      (continuous_const.mul (((Real.continuous_exp.comp
        (continuous_const.mul continuous_fst)).mul continuous_const).mul
        ((continuous_realTrigProd k₁).comp continuous_snd)))).sub
      (continuous_const.mul (((Real.continuous_exp.comp
        (continuous_const.mul continuous_fst)).mul continuous_const).mul
        ((continuous_realTrigProd k₂).comp continuous_snd))))
  have huKrhs_cont : Continuous (fun p : ℝ × Torus2Pi 2 ↦
      projectedADRRhs (d := 2) (fun _ _ ↦ 0) 1 (fun _ ↦ -(1 : ℝ)) 1 (uK p.1) p.2) := by
    have heq : (fun p : ℝ × Torus2Pi 2 ↦
        projectedADRRhs (d := 2) (fun _ _ ↦ 0) 1 (fun _ ↦ -(1 : ℝ)) 1 (uK p.1) p.2) =
        fun p ↦ -(Real.exp (-p.1) * (4 * Real.pi ^ 2)⁻¹) -
          2 * (Real.exp (-2 * p.1) * (16 * Real.pi)⁻¹ * realTrigProd k₁ p.2) := by
      ext p
      let f₀ : Torus2Pi 2 → ℝ := fun _ ↦ Real.exp (-p.1) * (4 * Real.pi ^ 2)⁻¹
      let f₁ : Torus2Pi 2 → ℝ := fun y ↦
        (Real.exp (-2 * p.1) * (16 * Real.pi)⁻¹) * realTrigProd k₁ y
      have hf0 : TorusContDiff 2 f₀ := torusContDiff_const 2 _
      have hf1 : TorusContDiff 2 f₁ := hc_k1.const_mul _
      have huK_split : uK p.1 = fun y ↦ f₀ y + f₁ y := rfl
      rw [projectedADRRhs_def,
        show (fun y j ↦ (0 : ℝ) * uK p.1 y) = fun _ _ : _ ↦ (0 : ℝ) by ext; ring,
        torusDiv_zero, zero_add, one_mul, huK_split,
        torusLaplacian_add hf0 hf1 p.2]
      dsimp only [f₀, f₁]
      rw [torusLaplacian_const, torusLaplacian_const_mul _ hc_k1 p.2, torusLaplacian_realTrigProd10]
      ring
    rw [heq]
    exact (((Real.continuous_exp.comp continuous_fst.neg).mul continuous_const).neg.sub
      (continuous_const.mul (((Real.continuous_exp.comp
        (continuous_const.mul continuous_fst)).mul continuous_const).mul
        ((continuous_realTrigProd k₁).comp continuous_snd))))
  obtain ⟨hlaw0, hindep0⟩ := constCoeffBD_iid_init (N := 1) hu0_cont hu0_nonneg hu0_mass
  have hcomb := combined_hneg_s_error_bound_galerkin_linear_uniform
    (m := 2) (K := 1) (N := 1) (s := 3) (M_u := 1) (C_N := 1) (T := 1)
    hs le_rfl le_rfl (fun _ ↦ 0) zero_lt_one (-(1 : ℝ)) zero_lt_one zero_le_one zero_le_one
    hu huK hm_t hm_t_cont hu_inf hu_cont.continuousOn huK_cont.continuousOn
    hurhs_cont.continuousOn huKrhs_cont.continuousOn hu0_nonneg hu0_mass huK0_gal hbd
    (fun t _ ω ↦ card_constCoeffBDAlive_le 1 t ω) hlaw0 hindep0
    (fun ω ↦ empiricalMeasure_constCoeffBD_zero (fun _ ↦ 0) 1 1 ω)
  exact ⟨hu, huK, hbd, ⟨hI0_ne, huK_pos⟩, htrunc_pos, hpart_pos, hfull_pos,
    ⟨_, combinedLinearUniformConst_pos _ _ _ _ _ _ _ _, hcomb⟩⟩

end JointWitness2D

end Papers.arxiv_2510_27615
