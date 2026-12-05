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

public import Papers.arxiv_2510_27615.ParticleConvergence

/-!
# Section 3 Counterexamples: Eq. (23) Rank-One QV Discrepancy & Homogeneous Gronwall Failure

Formalizes the two Section 3 source-manuscript counterexamples documented in
`README.md ## Formalization Notes` Item 2 for Lyu and Lei (`arXiv:2510.27615v3`), proved in Lean
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Rank-One vs. Trace Quadratic Variation Discrepancy in Eq. (23)
   (`eq37_rank_one_qv_discrepancy`, `main.tex:586-596`)**:
   For $d = 1, s = 3, K = 1, N = 1, T = 1, D = 1, a \equiv 0, r \equiv 0$, constant solution
   $u_K(t, x) \equiv (2\pi)^{-1}$, and the canonical $1$-particle Brownian motion on $\mathbb{T}^1$,
   the true expected $H^{-3}$ error energy $\mathbb{E}[E_K(t)]$ is identically constant on $[0, 1]$
   with `HasDerivAt ... 0 t` on $(0, 1)$, whereas the expectation of the paper's displayed rank-one
   Eq. (23) right-hand side satisfies $\mathbb{E}[I_1 + I_2 + I_3 + I_4 + I_5] \le -1 / (8\pi) < 0$
   at every $t \in (0, 1)$ (because $\nabla(I - \Delta)^{-3}e(X_t) = 0$ makes the rank-one term
   $I_4 = 0$ while the true trace QV term $I_4^{\mathrm{true}}$ cancels $-D\|e\|_{H^{-2}}^2$).
2. **Non-Uniformity in $N$ of Homogeneous Gronwall (`prop31_homogeneous_gronwall_not_uniform_in_N`,
   `main.tex:569-574`)**:
   For $d = 1, s = 3, K = 1, T = 1, D = 1, a \equiv 0, r \equiv 0, u_K \equiv (2\pi)^{-1}$, there
   is **no** $N$-uniform constant $C \in \mathbb{R}$ such that $\mathbb{E}[E_K(1)] \le C
   \mathbb{E}[E_K(0)]$ holds across all $N \ge 1$ and initial $N$-particle configurations: every
   initial configuration satisfies $\mathbb{E}[E_K(1)] \ge \frac{1 - e^{-2}}{16\pi N}$, whereas
   equispaced initial configurations satisfy $\mathbb{E}[E_K(0)] = O(N^{-2})$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2510_27615

section Section3Counterexamples

/-- Exact Pythagorean identity `(realTrig1D 1 y)^2 + (realTrig1D (-1) y)^2 = π⁻¹` on `ℝ / 2πℤ`. -/
theorem realTrig1D_one_sq_add_neg_one_sq (y : AddCircle (2 * Real.pi)) :
    (realTrig1D 1 y) ^ 2 + (realTrig1D (-1) y) ^ 2 = Real.pi⁻¹ := by
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [realTrig1D_coe, realTrig1D_coe]
  have h10 : (1 : ℤ) ≠ 0 := by decide
  have h1p : (0 : ℤ) < 1 := by decide
  have hm0 : (-1 : ℤ) ≠ 0 := by decide
  have hmp : ¬ (0 : ℤ) < -1 := by decide
  simp only [h10, h1p, hm0, hmp, ↓reduceIte, Int.cast_one, Int.cast_neg, neg_mul, one_mul,
    Real.sin_neg, mul_pow, inv_pow, Real.sq_sqrt Real.pi_pos.le, neg_sq]
  rw [← mul_add, Real.cos_sq_add_sin_sq, mul_one]

private theorem realTrigProd_zero_1d (x : Torus2Pi 1) :
    realTrigProd (0 : Fin 1 → ℤ) x = (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [realTrigProd_def, Fin.prod_univ_one]
  simp [realTrig1D_def]

private theorem cubeTrigCoeff_const_inv_two_pi (k : Fin 1 → ℤ) :
    cubeTrigCoeff (fun _ : Torus2Pi 1 ↦ (2 * Real.pi)⁻¹) k =
      if k = 0 then (Real.sqrt (2 * Real.pi))⁻¹ else 0 := by
  have hfun : (fun x : Torus2Pi 1 ↦ (2 * Real.pi)⁻¹) =
      fun x ↦ (Real.sqrt (2 * Real.pi))⁻¹ * realTrigProd (0 : Fin 1 → ℤ) x := by
    ext x
    rw [realTrigProd_zero_1d, ← mul_inv, Real.mul_self_sqrt (by positivity)]
  rw [cubeTrigCoeff_def]
  have hint : (fun x : Torus2Pi 1 ↦ (2 * Real.pi)⁻¹ * realTrigProd k x) =
      fun x ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
        (realTrigProd (0 : Fin 1 → ℤ) x * realTrigProd k x) := by
    ext x
    have hx := congrFun hfun x
    rw [hx, mul_assoc]
  rw [hint, integral_const_mul, integral_realTrigProd_mul]
  by_cases hk : k = 0
  · subst hk; simp
  · simp [Ne.symm hk, hk]

private theorem isProjectedADRSolution_const_inv_two_pi (K : ℕ) (T : ℝ) :
    IsProjectedADRSolution (d := 1) (fun _ _ ↦ 0) 1 (fun _ ↦ 0) K T
      (fun _ _ ↦ (2 * Real.pi)⁻¹) := by
  rw [isProjectedADRSolution_def]
  refine ⟨fun _ _ ↦ torusContDiff_const 2 (2 * Real.pi)⁻¹,
    fun _ _ _ ↦ by simpa only [zero_mul] using torusContDiff_const 1 (0 : ℝ), fun t _ x ↦ ?_⟩
  have hrhs : projectedADRRhs (d := 1) (fun _ _ ↦ 0) 1 (fun _ ↦ 0) K
      (fun _ ↦ (2 * Real.pi)⁻¹) x = 0 := by
    rw [projectedADRRhs_def,
      show (fun y j ↦ (0 : ℝ) * (2 * Real.pi)⁻¹) = fun _ _ : _ ↦ (0 : ℝ) by ext; ring,
      torusDiv_zero, torusLaplacian_const]
    ring
  rw [hrhs]
  exact hasDerivAt_const t (2 * Real.pi)⁻¹

private theorem norm_sobErr_single_particle_sq {σ : ℝ} (hσ : ((1 : ℕ) : ℝ) / 2 < σ)
    (y : Torus2Pi 1) :
    ‖l2ToFracSobolev_of_nonpos (by linarith : -σ ≤ 0)
        (memLp_two_cont_torus (g := fun _ : Torus2Pi 1 ↦ (2 * Real.pi)⁻¹) continuous_const) -
        measureToFracSobolev hσ
          (empiricalMeasure 1 (fun _ : (Finset.univ : Finset (Fin 1)) ↦ y))‖ ^ 2 =
      (2 * Real.pi) ^ (-((1 : ℕ) : ℝ)) * (∑' k : Fin 1 → ℤ, torusModeWeight k ^ (-σ)) -
        (2 * Real.pi)⁻¹ := by
  let u₀ : Torus2Pi 1 → ℝ := fun _ ↦ (2 * Real.pi)⁻¹
  let μ := empiricalMeasure 1 (fun _ : (Finset.univ : Finset (Fin 1)) ↦ y)
  let e := l2ToFracSobolev_of_nonpos (by linarith : -σ ≤ 0)
    (memLp_two_cont_torus (g := u₀) continuous_const) - measureToFracSobolev hσ μ
  have hm_coeff : ∀ k : Fin 1 → ℤ, cubeMeasureCoeff μ k = realTrigProd k y := fun k ↦ by
    dsimp only [μ]
    rw [cubeMeasureCoeff_def, ← measurePairing_def,
      measurePairing_empiricalMeasure_finset 1 Finset.univ (fun _ : Fin 1 ↦ y)
        (continuous_realTrigProd k).measurable]
    simp
  have he0 : e.coeff 0 = 0 := by
    dsimp only [e, u₀]
    rw [TorusFracSobolev.sub_coeff, l2ToFracSobolev_of_nonpos_coeff, measureToFracSobolev_coeff,
      cubeTrigCoeff_const_inv_two_pi, hm_coeff, realTrigProd_zero_1d]
    simp
  have he_ne : ∀ k : Fin 1 → ℤ, k ≠ 0 → e.coeff k = -realTrigProd k y := fun k hk ↦ by
    dsimp only [e, u₀]
    rw [TorusFracSobolev.sub_coeff, l2ToFracSobolev_of_nonpos_coeff, measureToFracSobolev_coeff,
      cubeTrigCoeff_const_inv_two_pi, hm_coeff]
    simp [hk]
  have hsum_e := TorusFracSobolev.hasSum_norm_sq e
  have hsum_0 : HasSum (fun k : Fin 1 → ℤ ↦ if k = 0 then (2 * Real.pi)⁻¹ else 0)
      (2 * Real.pi)⁻¹ := hasSum_ite_eq (0 : Fin 1 → ℤ) (2 * Real.pi)⁻¹
  have hsum_dirac : HasSum (fun k : Fin 1 → ℤ ↦
      torusModeWeight k ^ (-σ) * (e.coeff k) ^ 2 +
        (if k = 0 then (2 * Real.pi)⁻¹ else 0))
      ((2 * Real.pi) ^ (-((1 : ℕ) : ℝ)) * ∑' k : Fin 1 → ℤ, torusModeWeight k ^ (-σ)) := by
    rw [← norm_diracFracSobolev_sq hσ y]
    refine (TorusFracSobolev.hasSum_norm_sq (diracFracSobolev hσ y)).congr_fun fun k ↦ ?_
    rw [diracFracSobolev_coeff]
    by_cases hk : k = 0
    · subst hk
      have hw0 : torusModeWeight (0 : Fin 1 → ℤ) = 1 := by simp [torusModeWeight_def]
      rw [he0, hw0, Real.one_rpow, realTrigProd_zero_1d, inv_pow,
        Real.sq_sqrt (by positivity)]
      simp
    · simp [hk, he_ne k hk]
  have huniq := (hsum_e.add hsum_0).unique hsum_dirac
  linarith

private theorem cubeMeasureCoeff_empiricalMeasure_constCoeff0 (a₀ : Fin 1 → ℝ) (D τ : ℝ)
    (ω : ConstCoeffBDSpace 1 1) (k : Fin 1 → ℤ) :
    cubeMeasureCoeff
        (empiricalMeasure 1
          (fun i : constCoeffBDAlive (d := 1) (N := 1) 0 τ ω ↦
            constCoeffBDPos a₀ D τ ω i)) k =
      realTrigProd k (constCoeffBDPos a₀ D τ ω 0) := by
  rw [cubeMeasureCoeff_def, ← measurePairing_def,
    measurePairing_empiricalMeasure_finset 1
      (constCoeffBDAlive (d := 1) (N := 1) 0 τ ω) (constCoeffBDPos a₀ D τ ω)
      (continuous_realTrigProd k).measurable,
    constCoeffBDAlive_zero_rate, Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul]

private theorem cubeMeasureCoeff_empiricalMeasure_univ1 (y : Torus2Pi 1) (k : Fin 1 → ℤ) :
    cubeMeasureCoeff
        (empiricalMeasure 1 (fun _ : (Finset.univ : Finset (Fin 1)) ↦ y)) k =
      realTrigProd k y := by
  rw [cubeMeasureCoeff_def, ← measurePairing_def,
    measurePairing_empiricalMeasure_finset 1 Finset.univ (fun _ : Fin 1 ↦ y)
      (continuous_realTrigProd k).measurable,
    Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul]

/-- **Rank-One vs. Trace Quadratic Variation Discrepancy in Eq. (23) (`main.tex:586-596`,
`README.md ## Formalization Notes` Item 2)**: on $\mathbb{T}^1$ ($d = 1, s = 3, K = 1, N = 1,
T = 1, D = 1, a \equiv 0, r \equiv 0$) with constant solution $u_K(t, x) \equiv (2\pi)^{-1}$ and
the canonical $1$-particle Brownian process `(constCoeffBDAlive 0, constCoeffBDPos (fun _ ↦ 0) 1)`,
at **every** $t \in (0, 1)$:
1. the true expected error energy `expectedParticleSobErrEnergy` has exact time derivative `0`, yet
2. the expectation of the paper's displayed rank-one Eq. (23) right-hand side
   `prop31TermI1 + prop31TermI2 + prop31TermI3 + prop31TermI4 + prop31TermI5` is bounded above by
   `-1 / (8π) < 0` (hence strictly unequal to `d/dt 𝔼[E_K(t)] = 0`). -/
theorem eq37_rank_one_qv_discrepancy :
    let hs : ((1 : ℕ) : ℝ) / 2 + 1 < (3 : ℝ) := by norm_num
    let uK : ℝ → Torus2Pi 1 → ℝ := fun _ _ ↦ (2 * Real.pi)⁻¹
    let P : Measure (ConstCoeffBDSpace 1 1) := constCoeffBDMeasure (Measure.dirac ![0])
    let I := constCoeffBDAlive (d := 1) (N := 1) 0
    let X := constCoeffBDPos (d := 1) (N := 1) (fun _ ↦ 0) 1
    ∃ (huK : IsProjectedADRSolution (fun _ _ ↦ 0) 1 (fun _ ↦ 0) 1 1 uK)
      (_hbd : IsBranchingDiffusionProcess (fun _ _ ↦ 0) 1 (fun _ ↦ 0) 1 1 1 P I X),
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (expectedParticleSobErrEnergy (s := 3) 1 hs huK P I X) 0 t ∧
        (∫ ω, (let μ := empiricalMeasure 1 (fun i : I t ω ↦ X t ω i)
               let huK_t : Continuous (uK t) := continuous_const
               let e := sobErrHi hs (uK t) huK_t μ
               let e_s := TorusFracSobolev.toLower (by norm_num : -(3 : ℝ) ≤ -(3 - 1)) e
               prop31TermI1 e (concreteFluxDiff hs 1 (a := fun _ _ ↦ 0)
                   (fun _ ↦ continuous_const) (uK t) huK_t μ) +
                 prop31TermI2 1 e +
                 prop31TermI3 e_s (concreteReactDiff hs 1 (r := fun _ ↦ 0)
                   continuous_const (uK t) huK_t μ) +
                 prop31TermI4 1 1 (I t ω) (X t ω) e_s +
                 prop31TermI5 1 (I t ω) (X t ω) (fun _ ↦ 0) e_s) ∂P) ≤
          -(1 / (8 * Real.pi)) := by
  intro hs uK P I X
  have hs3 : ((1 : ℕ) : ℝ) / 2 < (3 : ℝ) := by norm_num
  have hs2 : ((1 : ℕ) : ℝ) / 2 < (3 - 1 : ℝ) := by norm_num
  have huK : IsProjectedADRSolution (fun _ _ ↦ 0) 1 (fun _ ↦ 0) 1 1 uK :=
    isProjectedADRSolution_const_inv_two_pi 1 1
  have hbd : IsBranchingDiffusionProcess (fun _ _ ↦ 0) 1 (fun _ ↦ 0) 1 1 1 P I X := by
    simpa only [neg_zero] using
      isBranchingDiffusionProcess_constCoeff (fun _ ↦ 0) zero_le_one le_rfl 1 1 1
        (Measure.dirac ![0])
  refine ⟨huK, hbd, fun t ht ↦ ?_⟩
  let c₃ : ℝ := (1 / 2 : ℝ) *
    ((2 * Real.pi) ^ (-((1 : ℕ) : ℝ)) * (∑' k : Fin 1 → ℤ, torusModeWeight k ^ (-3 : ℝ)) -
      (2 * Real.pi)⁻¹)
  have hE_const : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      expectedParticleSobErrEnergy (s := 3) 1 hs huK P I X τ = c₃ := by
    intro τ hτ
    rw [expectedParticleSobErrEnergy_def]
    simp only [hτ, ↓reduceDIte]
    have hpt : (fun ω : ConstCoeffBDSpace 1 1 ↦
        sobErrEnergy (particleSobErr 1 hs huK I X τ hτ ω)) = fun _ ↦ c₃ := by
      ext ω
      rw [sobErrEnergy_def]
      have heq_sob : particleSobErr 1 hs huK I X τ hτ ω =
          l2ToFracSobolev_of_nonpos (by norm_num : -(3 : ℝ) ≤ 0)
            (memLp_two_cont_torus (g := fun _ : Torus2Pi 1 ↦ (2 * Real.pi)⁻¹) continuous_const) -
            measureToFracSobolev hs3
              (empiricalMeasure 1 (fun _ : (Finset.univ : Finset (Fin 1)) ↦ X τ ω 0)) := by
        ext k
        dsimp only [I, X, uK]
        simp only [particleSobErr_def, TorusFracSobolev.sub_coeff,
          l2ToFracSobolev_of_nonpos_coeff, measureToFracSobolev_coeff,
          cubeMeasureCoeff_empiricalMeasure_constCoeff0, cubeMeasureCoeff_empiricalMeasure_univ1]
      rw [heq_sob, norm_sobErr_single_particle_sq hs3 (X τ ω 0)]
    rw [hpt, integral_const, probReal_univ, one_smul]
  have hderiv0 : HasDerivAt (expectedParticleSobErrEnergy (s := 3) 1 hs huK P I X) 0 t := by
    refine (hasDerivAt_const t c₃).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
    exact hE_const τ (Set.Ioo_subset_Icc_self hτ)
  refine ⟨hderiv0, ?_⟩
  -- Pointwise evaluation of the paper's displayed Eq. (23) RHS at `(t, ω)`
  let c₂ : ℝ := (2 * Real.pi) ^ (-((1 : ℕ) : ℝ)) *
      (∑' k : Fin 1 → ℤ, torusModeWeight k ^ (-3 : ℝ)) -
    (2 * Real.pi) ^ (-((1 : ℕ) : ℝ)) *
      (∑' k : Fin 1 → ℤ, torusModeWeight k ^ (-(3 - 1 : ℝ)))
  have hpt_rhs : ∀ ω : ConstCoeffBDSpace 1 1,
      (let μ := empiricalMeasure 1 (fun i : I t ω ↦ X t ω i)
       let huK_t : Continuous (uK t) := continuous_const
       let e := sobErrHi hs (uK t) huK_t μ
       let e_s := TorusFracSobolev.toLower (by norm_num : -(3 : ℝ) ≤ -(3 - 1)) e
       prop31TermI1 e (concreteFluxDiff hs 1 (a := fun _ _ ↦ 0)
                   (fun _ ↦ continuous_const) (uK t) huK_t μ) +
         prop31TermI2 1 e +
         prop31TermI3 e_s (concreteReactDiff hs 1 (r := fun _ ↦ 0)
                   continuous_const (uK t) huK_t μ) +
         prop31TermI4 1 1 (I t ω) (X t ω) e_s +
         prop31TermI5 1 (I t ω) (X t ω) (fun _ ↦ 0) e_s) = c₂ ∧
      c₂ ≤ -(1 / (8 * Real.pi)) := by
    intro ω
    let y : Torus2Pi 1 := X t ω 0
    let μ := empiricalMeasure 1 (fun i : I t ω ↦ X t ω i)
    let huK_t : Continuous (uK t) := continuous_const
    let e := sobErrHi hs (uK t) huK_t μ
    let e_s := TorusFracSobolev.toLower (by norm_num : -(3 : ℝ) ≤ -(3 - 1)) e
    have hm_coeff : ∀ k : Fin 1 → ℤ, cubeMeasureCoeff μ k = realTrigProd k y := fun k ↦ by
      dsimp only [μ, I, X, y]
      exact cubeMeasureCoeff_empiricalMeasure_constCoeff0 (fun _ ↦ 0) 1 t ω k
    have he0 : e.coeff 0 = 0 := by
      dsimp only [e, uK]
      rw [sobErrHi_coeff, cubeTrigCoeff_const_inv_two_pi, hm_coeff, realTrigProd_zero_1d]
      simp
    have he_ne : ∀ k : Fin 1 → ℤ, k ≠ 0 → e.coeff k = -realTrigProd k y := fun k hk ↦ by
      dsimp only [e, uK]
      rw [sobErrHi_coeff, cubeTrigCoeff_const_inv_two_pi, hm_coeff]
      simp [hk]
    have hI1_0 : prop31TermI1 e
        (concreteFluxDiff hs 1 (a := fun _ _ ↦ 0)
                   (fun _ ↦ continuous_const) (uK t) huK_t μ) = 0 := by
      have hf0 : ∀ j : Fin 1,
          concreteFluxDiff hs 1 (a := fun _ _ ↦ 0) (fun _ ↦ continuous_const)
            (uK t) huK_t μ j = 0 := fun j ↦ by
        ext k
        rw [concreteFluxDiff_coeff, TorusFracSobolev.zero_coeff, cubeTrigCoeff_def]
        simp
      rw [prop31TermI1_def]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hf0 j, fracSobolevPairing_def]; simp
    have hI3_0 : prop31TermI3 e_s
        (concreteReactDiff hs 1 (r := fun _ ↦ 0)
                   continuous_const (uK t) huK_t μ) = 0 := by
      have hr0 : concreteReactDiff hs 1 (r := fun _ ↦ 0) continuous_const
          (uK t) huK_t μ = 0 := by
        ext k
        rw [concreteReactDiff_coeff, TorusFracSobolev.zero_coeff, cubeTrigCoeff_def]
        simp
      rw [prop31TermI3_def, hr0, fracSobolevPairing_def]; simp
    have hI5_0 : prop31TermI5 1 (I t ω) (X t ω) (fun _ ↦ 0) e_s = 0 := by
      rw [prop31TermI5_def]; simp
    have hI4_0 : prop31TermI4 1 1 (I t ω) (X t ω) e_s = 0 := by
      rw [prop31TermI4_def]
      dsimp only [I]
      rw [constCoeffBDAlive_zero_rate, Fin.sum_univ_one, Fin.sum_univ_one]
      have hgrad0 : torusGrad (fracSobolevEval (besselPotential 1 3 e_s)) y 0 = 0 := by
        rw [torusGrad_fracSobolevEval_eq_pairing hs (besselPotential 1 3 e_s) y 0,
          fracSobolevPairing_eq_tsum]
        let g : (Fin 1 → ℤ) → ℝ := fun k ↦
          (partialDerivDiracFracSobolev hs 0 y).coeff k *
            (besselPotential 1 3 e_s).coeff k
        have hg_odd : ∀ k : Fin 1 → ℤ, g (-k) = -g k := fun k ↦ by
          dsimp only [g, e_s]
          rw [partialDerivDiracFracSobolev_coeff, partialDerivDiracFracSobolev_coeff,
            besselPotential_coeff, besselPotential_coeff, TorusFracSobolev.toLower_coeff,
            TorusFracSobolev.toLower_coeff]
          have hupd1 : Function.update k 0 (-k 0) = -k := by
            ext i; rw [Subsingleton.elim i 0]; simp
          have hupd2 : Function.update (-k) 0 (-((-k) 0)) = k := by
            ext i; rw [Subsingleton.elim i 0]; simp
          have hw_neg : torusModeWeight (-k) = torusModeWeight k := by
            simp [torusModeWeight_def]
          rw [hupd1, hupd2, hw_neg]
          by_cases hk : k = 0
          · subst hk; simp
          · have hnk : -k ≠ 0 := neg_ne_zero.2 hk
            rw [he_ne k hk, he_ne (-k) hnk]
            simp only [Pi.neg_apply, Int.cast_neg]
            ring
        have htsum_neg : (∑' k : Fin 1 → ℤ, g k) = -(∑' k : Fin 1 → ℤ, g k) := by
          calc (∑' k : Fin 1 → ℤ, g k)
              = ∑' k : Fin 1 → ℤ, g (-k) := ((Equiv.neg (Fin 1 → ℤ)).tsum_eq g).symm
            _ = ∑' k : Fin 1 → ℤ, -(g k) := tsum_congr hg_odd
            _ = -(∑' k : Fin 1 → ℤ, g k) := tsum_neg
        linarith
      dsimp only [y] at hgrad0
      rw [hgrad0]; ring
    have he_norm : ‖e‖ ^ 2 =
        (2 * Real.pi) ^ (-((1 : ℕ) : ℝ)) *
            (∑' k : Fin 1 → ℤ, torusModeWeight k ^ (-(3 - 1 : ℝ))) -
          (2 * Real.pi)⁻¹ := by
      have he_eq : e = l2ToFracSobolev_of_nonpos (by norm_num : -(3 - 1 : ℝ) ≤ 0)
          (memLp_two_cont_torus (g := fun _ : Torus2Pi 1 ↦ (2 * Real.pi)⁻¹) continuous_const) -
          measureToFracSobolev hs2
            (empiricalMeasure 1 (fun _ : (Finset.univ : Finset (Fin 1)) ↦ y)) := by
        ext k
        dsimp only [e, uK]
        rw [sobErrHi_coeff, TorusFracSobolev.sub_coeff, l2ToFracSobolev_of_nonpos_coeff,
          measureToFracSobolev_coeff, hm_coeff, cubeMeasureCoeff_empiricalMeasure_univ1]
      rw [he_eq]
      exact norm_sobErr_single_particle_sq hs2 y
    have hes_norm : ‖e_s‖ ^ 2 =
        (2 * Real.pi) ^ (-((1 : ℕ) : ℝ)) * (∑' k : Fin 1 → ℤ, torusModeWeight k ^ (-3 : ℝ)) -
          (2 * Real.pi)⁻¹ := by
      have hes_eq : e_s = l2ToFracSobolev_of_nonpos (by norm_num : -(3 : ℝ) ≤ 0)
          (memLp_two_cont_torus (g := fun _ : Torus2Pi 1 ↦ (2 * Real.pi)⁻¹) continuous_const) -
          measureToFracSobolev hs3
            (empiricalMeasure 1 (fun _ : (Finset.univ : Finset (Fin 1)) ↦ y)) := by
        ext k
        dsimp only [e_s, e, uK]
        rw [TorusFracSobolev.toLower_coeff, sobErrHi_coeff, TorusFracSobolev.sub_coeff,
          l2ToFracSobolev_of_nonpos_coeff, measureToFracSobolev_coeff, hm_coeff,
          cubeMeasureCoeff_empiricalMeasure_univ1]
      rw [hes_eq]
      exact norm_sobErr_single_particle_sq hs3 y
    have hI2_val : prop31TermI2 1 e = c₂ := by
      have h2 := prop31TermI2_eq 1 e
      dsimp only at h2
      change prop31TermI2 1 e = 2 * 1 * sobErrEnergy e_s - 1 * ‖e‖ ^ 2 at h2
      rw [h2, sobErrEnergy_def, hes_norm, he_norm]
      dsimp only [c₂]; ring
    have hc2_le : c₂ ≤ -(1 / (8 * Real.pi)) := by
      have hdiff_sum : HasSum (fun k : Fin 1 → ℤ ↦
          (torusModeWeight k ^ (-(3 - 1 : ℝ)) - torusModeWeight k ^ (-3 : ℝ)) * (e.coeff k) ^ 2)
          (‖e‖ ^ 2 - ‖e_s‖ ^ 2) := by
        refine ((TorusFracSobolev.hasSum_norm_sq e).sub
          (TorusFracSobolev.hasSum_norm_sq e_s)).congr_fun fun k ↦ ?_
        dsimp only [e_s]
        rw [TorusFracSobolev.toLower_coeff]
        ring
      let k₁ : Fin 1 → ℤ := ![1]
      let km₁ : Fin 1 → ℤ := ![-1]
      have hk_ne : k₁ ≠ km₁ := by
        intro h; have h0 := congrFun h 0; simp [k₁, km₁] at h0
      have htwo := sum_le_hasSum ({k₁, km₁} : Finset (Fin 1 → ℤ))
        (fun k _ ↦ mul_nonneg
          (sub_nonneg.2 (Real.rpow_le_rpow_of_exponent_le (one_le_torusModeWeight k)
            (by norm_num)))
          (sq_nonneg _)) hdiff_sum
      rw [Finset.sum_pair hk_ne] at htwo
      have hw1 : torusModeWeight k₁ = 2 := by simp [torusModeWeight_def, k₁]; norm_num
      have hwm1 : torusModeWeight km₁ = 2 := by simp [torusModeWeight_def, km₁]; norm_num
      have hk1_0 : k₁ ≠ 0 := by intro h; have h0 := congrFun h 0; simp [k₁] at h0
      have hkm1_0 : km₁ ≠ 0 := by intro h; have h0 := congrFun h 0; simp [km₁] at h0
      rw [hw1, hwm1, he_ne k₁ hk1_0, he_ne km₁ hkm1_0] at htwo
      have hrpow2 : (2 : ℝ) ^ (-(3 - 1 : ℝ)) - (2 : ℝ) ^ (-3 : ℝ) = 1 / 8 := by norm_num
      have htrig : (-realTrigProd k₁ y) ^ 2 + (-realTrigProd km₁ y) ^ 2 = Real.pi⁻¹ := by
        rw [neg_sq, neg_sq, realTrigProd_def, realTrigProd_def, Fin.prod_univ_one,
          Fin.prod_univ_one]
        simpa [k₁, km₁] using realTrig1D_one_sq_add_neg_one_sq (y 0)
      rw [hrpow2, ← mul_add, htrig] at htwo
      have hc2_eq : c₂ = -(‖e‖ ^ 2 - ‖e_s‖ ^ 2) := by
        rw [he_norm, hes_norm]; dsimp only [c₂]; ring
      rw [hc2_eq, one_div, mul_inv]
      linarith
    refine ⟨?_, hc2_le⟩
    dsimp only
    change prop31TermI1 e (concreteFluxDiff hs 1 (a := fun _ _ ↦ 0)
                   (fun _ ↦ continuous_const) (uK t) huK_t μ) +
        prop31TermI2 1 e +
        prop31TermI3 e_s (concreteReactDiff hs 1 (r := fun _ ↦ 0)
                   continuous_const (uK t) huK_t μ) +
        prop31TermI4 1 1 (I t ω) (X t ω) e_s +
        prop31TermI5 1 (I t ω) (X t ω) (fun _ ↦ 0) e_s = c₂
    rw [hI1_0, hI2_val, hI3_0, hI4_0, hI5_0]
    ring
  have hfun_eq : (fun ω : ConstCoeffBDSpace 1 1 ↦
      (let μ := empiricalMeasure 1 (fun i : I t ω ↦ X t ω i)
       let huK_t : Continuous (uK t) := continuous_const
       let e := sobErrHi hs (uK t) huK_t μ
       let e_s := TorusFracSobolev.toLower (by norm_num : -(3 : ℝ) ≤ -(3 - 1)) e
       prop31TermI1 e (concreteFluxDiff hs 1 (a := fun _ _ ↦ 0)
                   (fun _ ↦ continuous_const) (uK t) huK_t μ) +
         prop31TermI2 1 e +
         prop31TermI3 e_s (concreteReactDiff hs 1 (r := fun _ ↦ 0)
                   continuous_const (uK t) huK_t μ) +
         prop31TermI4 1 1 (I t ω) (X t ω) e_s +
         prop31TermI5 1 (I t ω) (X t ω) (fun _ ↦ 0) e_s)) = fun _ ↦ c₂ :=
    funext fun ω ↦ (hpt_rhs ω).1
  rw [hfun_eq, integral_const, probReal_univ, one_smul]
  exact (hpt_rhs (Classical.arbitrary _)).2

private theorem sum_equispaced_realTrig1D_eq_zero {N : ℕ} (hN : 2 ≤ N) {k : ℤ}
    (hk0 : k ≠ 0) (hkN : |k| < (N : ℤ)) :
    ∑ j : Fin N, realTrig1D k (((2 * Real.pi * (j : ℝ) / (N : ℝ)) : ℝ) :
      AddCircle (2 * Real.pi)) = 0 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let θ : ℝ := 2 * Real.pi * (k : ℝ) / (N : ℝ)
  let Sc : ℝ := ∑ j ∈ Finset.range N, Real.cos ((j : ℝ) * θ)
  let Ss : ℝ := ∑ j ∈ Finset.range N, Real.sin ((j : ℝ) * θ)
  have hNθ : (N : ℝ) * θ = (k : ℝ) * (2 * Real.pi) := by
    dsimp only [θ]; field_simp [hN_pos.ne']
  have hcos_Nθ : Real.cos ((N : ℝ) * θ) = 1 := by
    rw [hNθ, Real.cos_int_mul_two_pi]
  have hsin_Nθ : Real.sin ((N : ℝ) * θ) = 0 := by
    have h2 : (N : ℝ) * θ = ((2 * k : ℤ) : ℝ) * Real.pi := by
      rw [hNθ]; push_cast; ring
    rw [h2, Real.sin_int_mul_pi]
  have hSc_shift : (∑ j ∈ Finset.range N, Real.cos (((j + 1 : ℕ) : ℝ) * θ)) = Sc := by
    have h1 := Finset.sum_range_succ (fun j : ℕ ↦ Real.cos ((j : ℝ) * θ)) N
    have h2 := Finset.sum_range_succ' (fun j : ℕ ↦ Real.cos ((j : ℝ) * θ)) N
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero, hcos_Nθ] at h1 h2
    dsimp only [Sc] at h1 h2 ⊢
    linarith
  have hSs_shift : (∑ j ∈ Finset.range N, Real.sin (((j + 1 : ℕ) : ℝ) * θ)) = Ss := by
    have h1 := Finset.sum_range_succ (fun j : ℕ ↦ Real.sin ((j : ℝ) * θ)) N
    have h2 := Finset.sum_range_succ' (fun j : ℕ ↦ Real.sin ((j : ℝ) * θ)) N
    simp only [Nat.cast_zero, zero_mul, Real.sin_zero, hsin_Nθ] at h1 h2
    dsimp only [Ss] at h1 h2 ⊢
    linarith
  have hSc_lin : (1 - Real.cos θ) * Sc + Real.sin θ * Ss = 0 := by
    have hexp : (∑ j ∈ Finset.range N, Real.cos (((j + 1 : ℕ) : ℝ) * θ)) =
        Real.cos θ * Sc - Real.sin θ * Ss := by
      have hpt : ∀ j : ℕ, Real.cos (((j + 1 : ℕ) : ℝ) * θ) =
          Real.cos θ * Real.cos ((j : ℝ) * θ) - Real.sin θ * Real.sin ((j : ℝ) * θ) := fun j ↦ by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.cos_add]
        ring
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
      dsimp only [Sc, Ss]
    linarith [hSc_shift, hexp]
  have hSs_lin : -Real.sin θ * Sc + (1 - Real.cos θ) * Ss = 0 := by
    have hexp : (∑ j ∈ Finset.range N, Real.sin (((j + 1 : ℕ) : ℝ) * θ)) =
        Real.cos θ * Ss + Real.sin θ * Sc := by
      have hpt : ∀ j : ℕ, Real.sin (((j + 1 : ℕ) : ℝ) * θ) =
          Real.cos θ * Real.sin ((j : ℝ) * θ) + Real.sin θ * Real.cos ((j : ℝ) * θ) := fun j ↦ by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.sin_add]
        ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      dsimp only [Sc, Ss]
    linarith [hSs_shift, hexp]
  have hcos_ne_one : Real.cos θ ≠ 1 := by
    have hk_lt : |(k : ℝ)| < (N : ℝ) := by exact_mod_cast hkN
    have habs_θ : |θ| < 2 * Real.pi := by
      dsimp only [θ]
      rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_of_pos hN_pos,
        div_lt_iff₀ hN_pos]
      nlinarith [Real.pi_pos, hk_lt]
    rw [abs_lt] at habs_θ
    rw [ne_eq, Real.cos_eq_one_iff_of_lt_of_lt habs_θ.1 habs_θ.2]
    dsimp only [θ]
    have hk_real : (k : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk0
    exact div_ne_zero (mul_ne_zero (by positivity) hk_real) hN_pos.ne'
  have hd_pos : 0 < (1 - Real.cos θ) ^ 2 + Real.sin θ ^ 2 := by
    have hne : 1 - Real.cos θ ≠ 0 := sub_ne_zero.2 (Ne.symm hcos_ne_one)
    have hsq_pos : 0 < (1 - Real.cos θ) ^ 2 := sq_pos_of_ne_zero hne
    nlinarith [sq_nonneg (Real.sin θ)]
  have hprod_zero : ((1 - Real.cos θ) ^ 2 + Real.sin θ ^ 2) * (Sc ^ 2 + Ss ^ 2) = 0 := by
    calc ((1 - Real.cos θ) ^ 2 + Real.sin θ ^ 2) * (Sc ^ 2 + Ss ^ 2)
        = ((1 - Real.cos θ) * Sc + Real.sin θ * Ss) ^ 2 +
            (-Real.sin θ * Sc + (1 - Real.cos θ) * Ss) ^ 2 := by ring
      _ = 0 := by rw [hSc_lin, hSs_lin]; ring
  have hsum_sq_zero : Sc ^ 2 + Ss ^ 2 = 0 :=
    (mul_eq_zero.1 hprod_zero).resolve_left hd_pos.ne'
  have hSc0 : Sc = 0 := by nlinarith [sq_nonneg Sc, sq_nonneg Ss]
  have hSs0 : Ss = 0 := by nlinarith [sq_nonneg Sc, sq_nonneg Ss]
  have hrange : (∑ j : Fin N,
      realTrig1D k (((2 * Real.pi * (j : ℝ) / (N : ℝ)) : ℝ) : AddCircle (2 * Real.pi))) =
      ∑ j ∈ Finset.range N,
        realTrig1D k (((2 * Real.pi * (j : ℝ) / (N : ℝ)) : ℝ) : AddCircle (2 * Real.pi)) :=
    Fin.sum_univ_eq_sum_range
      (fun j : ℕ ↦ realTrig1D k (((2 * Real.pi * (j : ℝ) / (N : ℝ)) : ℝ) :
        AddCircle (2 * Real.pi))) N
  rw [hrange]
  simp_rw [realTrig1D_coe]
  by_cases hkp : 0 < k
  · simp only [hk0, hkp, ↓reduceIte, ← Finset.mul_sum]
    have hc_eq : (∑ j ∈ Finset.range N,
        Real.cos ((k : ℝ) * (2 * Real.pi * (j : ℝ) / (N : ℝ)))) = Sc :=
      Finset.sum_congr rfl fun j _ ↦ congrArg Real.cos (by dsimp only [θ]; ring)
    rw [hc_eq, hSc0, mul_zero]
  · simp only [hk0, hkp, ↓reduceIte, ← Finset.mul_sum]
    have hs_eq : (∑ j ∈ Finset.range N,
        Real.sin ((k : ℝ) * (2 * Real.pi * (j : ℝ) / (N : ℝ)))) = Ss :=
      Finset.sum_congr rfl fun j _ ↦ congrArg Real.sin (by dsimp only [θ]; ring)
    rw [hs_eq, hSs0, mul_zero]

private theorem expectedParticleSobErrEnergy_one_ge_constCoeff {N : ℕ} (hN : 1 ≤ N)
    (x₀ : Fin N → Torus2Pi 1) :
    let hs : ((1 : ℕ) : ℝ) / 2 + 1 < (3 : ℝ) := by norm_num
    let huK := isProjectedADRSolution_const_inv_two_pi 1 1
    let P : Measure (ConstCoeffBDSpace 1 N) := constCoeffBDMeasure (Measure.dirac x₀)
    let I := constCoeffBDAlive (d := 1) (N := N) 0
    let X := constCoeffBDPos (d := 1) (N := N) (fun _ ↦ 0) 1
    (1 - Real.exp (-2)) / (16 * Real.pi * (N : ℝ)) ≤
      expectedParticleSobErrEnergy (s := 3) N hs huK P I X 1 := by
  intro hs huK P I X
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hbd : IsBranchingDiffusionProcess (fun _ _ ↦ 0) 1 (fun _ ↦ 0) 1 N 1 P I X := by
    simpa only [neg_zero] using
      isBranchingDiffusionProcess_constCoeff (fun _ ↦ 0) zero_le_one le_rfl 1 N 1
        (Measure.dirac x₀)
  obtain ⟨_, _, hm_cont, _, hm2_deriv⟩ :=
    (isBranchingDiffusionProcess_def (fun _ _ ↦ 0) 1 (fun _ ↦ 0) 1 N 1 P I X).1 hbd
  let k₁ : Fin 1 → ℤ := ![1]
  let km₁ : Fin 1 → ℤ := ![-1]
  let Q : ℝ → ℝ := fun t ↦
    (∫ ω, (measurePairing (realTrigProd k₁)
        (empiricalMeasure N (fun i : I t ω ↦ X t ω i))) ^ 2 ∂P) +
      (∫ ω, (measurePairing (realTrigProd km₁)
        (empiricalMeasure N (fun i : I t ω ↦ X t ω i))) ^ 2 ∂P)
  have hQ_cont : ContinuousOn Q (Set.Icc 0 1) :=
    (hm_cont (realTrigProd k₁) (torusContDiff_realTrigProd 2 k₁)).2.add
      (hm_cont (realTrigProd km₁) (torusContDiff_realTrigProd 2 km₁)).2
  have hQ0_nn : 0 ≤ Q 0 :=
    add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hQ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt Q (-2 * Q t + 2 / (Real.pi * (N : ℝ))) t := by
    intro t ht
    have ht_cc := Set.Ioo_subset_Icc_self ht
    obtain ⟨hI_m, hX_m, _⟩ :=
      (isBranchingDiffusionProcess_def (fun _ _ ↦ 0) 1 (fun _ ↦ 0) 1 N 1 P I X).1 hbd
    have hd1 := hm2_deriv (realTrigProd k₁) (torusContDiff_realTrigProd 2 k₁) t ht
    have hd2 := hm2_deriv (realTrigProd km₁) (torusContDiff_realTrigProd 2 km₁) t ht
    refine (hd1.add hd2).congr_deriv ?_
    have hgen : ∀ k : Fin 1 → ℤ, k = k₁ ∨ k = km₁ → ∀ ω : ConstCoeffBDSpace 1 N,
        branchingGeneratorPairing (fun _ _ ↦ 0) 1 (fun _ ↦ 0) 1 N (I t ω) (X t ω)
          (realTrigProd k) =
          -measurePairing (realTrigProd k)
            (empiricalMeasure N (fun i : I t ω ↦ X t ω i)) := by
      intro k hk ω
      rw [branchingGeneratorPairing_def]
      dsimp only
      have h0_adv : (fun x : Torus2Pi 1 ↦
          ∑ j : Fin 1, torusGrad (realTrigProd k) x j * (0 : ℝ)) = fun _ ↦ 0 := by ext; simp
      have h0_react : (fun x : Torus2Pi 1 ↦ realTrigProd k x * (0 : ℝ)) = fun _ ↦ 0 := by ext; simp
      have hlap_k : torusLaplacian (realTrigProd k) = fun x ↦ -realTrigProd k x := by
        ext x; rw [torusLaplacian_realTrigProd, Fin.sum_univ_one]
        rcases hk with rfl | rfl <;> simp [k₁, km₁]
      rw [h0_adv, h0_react, hlap_k, measurePairing_def]
      simp
    have hqv_sum : ∀ ω : ConstCoeffBDSpace 1 N,
        branchingMartingaleQv 1 (fun _ ↦ 0) 1 N (I t ω) (X t ω) (realTrigProd k₁) +
          branchingMartingaleQv 1 (fun _ ↦ 0) 1 N (I t ω) (X t ω) (realTrigProd km₁) =
          2 / (Real.pi * (N : ℝ)) := by
      intro ω
      rw [branchingMartingaleQv_def, branchingMartingaleQv_def]
      dsimp only [I]
      rw [constCoeffBDAlive_zero_rate]
      have hgrad_sum : ∀ x : Torus2Pi 1,
          (∑ j : Fin 1, (torusGrad (realTrigProd k₁) x j) ^ 2) +
            (∑ j : Fin 1, (torusGrad (realTrigProd km₁) x j) ^ 2) = Real.pi⁻¹ := fun x ↦ by
        rw [Fin.sum_univ_one, Fin.sum_univ_one, torusGrad_def, torusGrad_def,
          torusPartialDeriv_realTrigProd, torusPartialDeriv_realTrigProd]
        have hupd1 : Function.update k₁ 0 (-k₁ 0) = km₁ := by
          ext i; rw [Subsingleton.elim i 0]; simp [k₁, km₁]
        have hupd2 : Function.update km₁ 0 (-km₁ 0) = k₁ := by
          ext i; rw [Subsingleton.elim i 0]; simp [k₁, km₁]
        rw [hupd1, hupd2]
        simp only [k₁, km₁, Matrix.cons_val_zero, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul,
          neg_sq, realTrigProd_def, Fin.prod_univ_one]
        rw [add_comm]
        exact realTrig1D_one_sq_add_neg_one_sq (x 0)
      have h1 : (∑ i ∈ (Finset.univ : Finset (Fin N)),
          ∑ j : Fin 1, (torusGrad (realTrigProd k₁) (X t ω i) j) ^ 2) +
          (∑ i ∈ (Finset.univ : Finset (Fin N)),
            ∑ j : Fin 1, (torusGrad (realTrigProd km₁) (X t ω i) j) ^ 2) =
          (N : ℝ) * Real.pi⁻¹ := by
        rw [← Finset.sum_add_distrib]
        simp_rw [hgrad_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [abs_zero, mul_zero, Finset.sum_const_zero, add_zero]
      calc (2 * 1 / (N : ℝ) ^ 2) * (∑ i ∈ (Finset.univ : Finset (Fin N)),
              ∑ j : Fin 1, (torusGrad (realTrigProd k₁) (X t ω i) j) ^ 2) +
            (2 * 1 / (N : ℝ) ^ 2) * (∑ i ∈ (Finset.univ : Finset (Fin N)),
              ∑ j : Fin 1, (torusGrad (realTrigProd km₁) (X t ω i) j) ^ 2)
          = (2 / (N : ℝ) ^ 2) * ((∑ i ∈ (Finset.univ : Finset (Fin N)),
              ∑ j : Fin 1, (torusGrad (realTrigProd k₁) (X t ω i) j) ^ 2) +
            ∑ i ∈ (Finset.univ : Finset (Fin N)),
              ∑ j : Fin 1, (torusGrad (realTrigProd km₁) (X t ω i) j) ^ 2) := by ring
        _ = (2 / (N : ℝ) ^ 2) * ((N : ℝ) * Real.pi⁻¹) := by rw [h1]
        _ = 2 / (Real.pi * (N : ℝ)) := by field_simp [hN_pos.ne', Real.pi_pos.ne']
    have hm_int : ∀ k : Fin 1 → ℤ, Integrable (fun ω ↦
        (measurePairing (realTrigProd k)
          (empiricalMeasure N (fun i : I t ω ↦ X t ω i))) ^ 2) P := fun k ↦ by
      have hm_meas : Measurable fun ω ↦
          measurePairing (realTrigProd k) (empiricalMeasure N (fun i : I t ω ↦ X t ω i)) := by
        simp_rw [measurePairing_def, ← cubeMeasureCoeff_def]
        exact measurable_cubeMeasureCoeff_particles (I t) (X t) (hI_m t ht_cc) (hX_m t ht_cc) k
      refine Integrable.of_bound (hm_meas.pow_const 2).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, measurePairing_def,
        ← cubeMeasureCoeff_def]
      simpa using pow_le_pow_left₀ (abs_nonneg _)
        (abs_cubeMeasureCoeff_emp_le hN (I t ω) (card_constCoeffBDAlive_le 0 t ω) (X t ω) k) 2
    have hint1 : ∀ k : Fin 1 → ℤ, k = k₁ ∨ k = km₁ → Integrable (fun ω ↦
        2 * measurePairing (realTrigProd k) (empiricalMeasure N (fun i : I t ω ↦ X t ω i)) *
          branchingGeneratorPairing (fun _ _ ↦ 0) 1 (fun _ ↦ 0) 1 N (I t ω) (X t ω)
            (realTrigProd k) +
        branchingMartingaleQv 1 (fun _ ↦ 0) 1 N (I t ω) (X t ω) (realTrigProd k)) P := by
      intro k hk
      have hqv_int : Integrable (fun ω ↦
          branchingMartingaleQv 1 (fun _ ↦ 0) 1 N (I t ω) (X t ω) (realTrigProd k)) P := by
        have heq : (fun ω ↦
            branchingMartingaleQv 1 (fun _ ↦ 0) 1 N (I t ω) (X t ω) (realTrigProd k)) =
            fun ω ↦ (2 * 1 / (N : ℝ) ^ 2) *
              ∑ i ∈ (Finset.univ : Finset (Fin N)),
                (torusGrad (realTrigProd k) (X t ω i) 0) ^ 2 := by
          ext ω; rw [branchingMartingaleQv_def]; dsimp only [I]
          rw [constCoeffBDAlive_zero_rate]
          simp_rw [Fin.sum_univ_one]
          simp
        rw [heq]
        refine Integrable.of_bound
          ((measurable_const.mul
            (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)).aestronglyMeasurable)
          ((2 / (N : ℝ) ^ 2) * (N : ℝ)) (ae_of_all _ fun ω ↦ ?_)
        · simp_rw [torusGrad_def]
          exact ((continuous_torusPartialDeriv 0 (torusContDiff_realTrigProd 1 k)).pow 2)
            |>.measurable.comp (hX_m t ht_cc i)
        · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * 1 / (N : ℝ) ^ 2),
            abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_one]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc (∑ i ∈ (Finset.univ : Finset (Fin N)),
                (torusGrad (realTrigProd k) (X t ω i) 0) ^ 2)
              ≤ ∑ _i ∈ (Finset.univ : Finset (Fin N)), (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
                  rw [torusGrad_def, torusPartialDeriv_realTrigProd]
                  rcases hk with rfl | rfl <;>
                    simp only [k₁, km₁, Matrix.cons_val_zero, Int.cast_one, Int.cast_neg, one_mul,
                      neg_one_mul, neg_sq] <;>
                    (rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_realTrigProd_le_one _ _))
            _ = (N : ℝ) := by simp
      have hterm1 : Integrable (fun ω ↦
          2 * measurePairing (realTrigProd k) (empiricalMeasure N (fun i : I t ω ↦ X t ω i)) *
            branchingGeneratorPairing (fun _ _ ↦ 0) 1 (fun _ ↦ 0) 1 N (I t ω) (X t ω)
              (realTrigProd k)) P := by
        have heq : (fun ω ↦
            2 * measurePairing (realTrigProd k) (empiricalMeasure N (fun i : I t ω ↦ X t ω i)) *
              branchingGeneratorPairing (fun _ _ ↦ 0) 1 (fun _ ↦ 0) 1 N (I t ω) (X t ω)
                (realTrigProd k)) =
            fun ω ↦ (-2 : ℝ) * (measurePairing (realTrigProd k)
              (empiricalMeasure N (fun i : I t ω ↦ X t ω i))) ^ 2 := by
          ext ω; rw [hgen k hk ω]; ring
        rw [heq]; exact (hm_int k).const_mul (-2)
      exact (hterm1.add hqv_int).congr (ae_of_all _ fun _ ↦ by dsimp only [Pi.add_apply])
    rw [← integral_add (hint1 k₁ (Or.inl rfl)) (hint1 km₁ (Or.inr rfl))]
    have hsum_pt : (fun ω ↦
        (2 * measurePairing (realTrigProd k₁) (empiricalMeasure N (fun i : I t ω ↦ X t ω i)) *
            branchingGeneratorPairing (fun _ _ ↦ 0) 1 (fun _ ↦ 0) 1 N (I t ω) (X t ω)
              (realTrigProd k₁) +
          branchingMartingaleQv 1 (fun _ ↦ 0) 1 N (I t ω) (X t ω) (realTrigProd k₁)) +
        (2 * measurePairing (realTrigProd km₁) (empiricalMeasure N (fun i : I t ω ↦ X t ω i)) *
            branchingGeneratorPairing (fun _ _ ↦ 0) 1 (fun _ ↦ 0) 1 N (I t ω) (X t ω)
              (realTrigProd km₁) +
          branchingMartingaleQv 1 (fun _ ↦ 0) 1 N (I t ω) (X t ω) (realTrigProd km₁))) =
        fun ω ↦ ((-2 : ℝ) * (measurePairing (realTrigProd k₁)
            (empiricalMeasure N (fun i : I t ω ↦ X t ω i))) ^ 2 +
          (-2 : ℝ) * (measurePairing (realTrigProd km₁)
            (empiricalMeasure N (fun i : I t ω ↦ X t ω i))) ^ 2) +
          2 / (Real.pi * (N : ℝ)) := by
      ext ω
      have hq := hqv_sum ω
      rw [hgen k₁ (Or.inl rfl) ω, hgen km₁ (Or.inr rfl) ω]
      linarith
    have hm12_int : Integrable (fun ω ↦
        (-2 : ℝ) * (measurePairing (realTrigProd k₁)
            (empiricalMeasure N (fun i : I t ω ↦ X t ω i))) ^ 2 +
          (-2 : ℝ) * (measurePairing (realTrigProd km₁)
            (empiricalMeasure N (fun i : I t ω ↦ X t ω i))) ^ 2) P :=
      (((hm_int k₁).const_mul (-2)).add ((hm_int km₁).const_mul (-2))).congr
        (ae_of_all _ fun _ ↦ by dsimp only [Pi.add_apply])
    rw [hsum_pt, integral_add hm12_int (integrable_const _),
      integral_add ((hm_int k₁).const_mul (-2)) ((hm_int km₁).const_mul (-2)),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
    dsimp only [Q]; ring
  -- Solve `Q'(t) = -2 Q(t) + 2 / (π N)` via `H(t) = -exp(2t) Q(t) + (exp(2t) - 1) / (π N)`
  let H : ℝ → ℝ := fun t ↦
    -Real.exp (2 * t) * Q t + (Real.exp (2 * t) - 1) / (Real.pi * (N : ℝ))
  have hH_cont : ContinuousOn H (Set.Icc 0 1) :=
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).neg.continuousOn.mul hQ_cont)
      |>.add (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
        continuous_const).div_const _).continuousOn)
  have hH_deriv0 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt H 0 t := by
    intro t ht
    have hexp : HasDerivAt (fun τ ↦ Real.exp (2 * τ)) (2 * Real.exp (2 * t)) t := by
      refine (((hasDerivAt_id t).const_mul 2).exp).congr_deriv ?_
      dsimp only [id]; ring
    have h1 := (hexp.neg.mul (hQ_deriv t ht)).add
      ((hexp.sub_const 1).div_const (Real.pi * (N : ℝ)))
    refine h1.congr_deriv ?_
    simp only [Pi.neg_apply]
    field_simp [Real.pi_pos.ne', hN_pos.ne']
    ring
  have hmono := antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) 1) hH_cont
    (fun t ht ↦ by
      rw [interior_Icc] at ht
      exact (hH_deriv0 t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      rw [interior_Icc] at ht
      rw [(hH_deriv0 t ht).deriv])
  have hH1_le : H 1 ≤ H 0 := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hQ1_lb : (1 - Real.exp (-2)) / (Real.pi * (N : ℝ)) ≤ Q 1 := by
    dsimp only [H] at hH1_le
    simp only [mul_zero, mul_one, Real.exp_zero, sub_self, zero_div, add_zero,
      neg_one_mul] at hH1_le
    have hexp_inv : Real.exp (-2) * Real.exp 2 = 1 := by
      rw [← Real.exp_add]; norm_num
    have hmul := mul_le_mul_of_nonneg_left (by linarith :
      (Real.exp 2 - 1) / (Real.pi * (N : ℝ)) ≤ Real.exp 2 * Q 1) (Real.exp_pos (-2)).le
    have hlhs : Real.exp (-2) * ((Real.exp 2 - 1) / (Real.pi * (N : ℝ))) =
        (1 - Real.exp (-2)) / (Real.pi * (N : ℝ)) := by
      rw [← mul_div_assoc, mul_sub, hexp_inv, mul_one]
    have hrhs : Real.exp (-2) * (Real.exp 2 * Q 1) = Q 1 := by
      rw [← mul_assoc, hexp_inv, one_mul]
    linarith
  -- Compare `expectedParticleSobErrEnergy` at `t = 1` with `(1 / 16) * Q 1`
  have h1_cc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hE1_int := integrable_particleSobErrEnergy hN hs zero_le_one huK hbd
    (fun τ _ ω ↦ card_constCoeffBDAlive_le 0 τ ω) 1 h1_cc
  have hm_sq_int : ∀ k : Fin 1 → ℤ, Integrable (fun ω ↦
      (measurePairing (realTrigProd k)
        (empiricalMeasure N (fun i : I 1 ω ↦ X 1 ω i))) ^ 2) P := fun k ↦ by
    obtain ⟨hI_m, hX_m, _⟩ :=
      (isBranchingDiffusionProcess_def (fun _ _ ↦ 0) 1 (fun _ ↦ 0) 1 N 1 P I X).1 hbd
    have hm_meas : Measurable fun ω ↦
        measurePairing (realTrigProd k) (empiricalMeasure N (fun i : I 1 ω ↦ X 1 ω i)) := by
      simp_rw [measurePairing_def, ← cubeMeasureCoeff_def]
      exact measurable_cubeMeasureCoeff_particles (I 1) (X 1) (hI_m 1 h1_cc) (hX_m 1 h1_cc) k
    refine Integrable.of_bound (hm_meas.pow_const 2).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, measurePairing_def,
      ← cubeMeasureCoeff_def]
    simpa using pow_le_pow_left₀ (abs_nonneg _)
      (abs_cubeMeasureCoeff_emp_le hN (I 1 ω) (card_constCoeffBDAlive_le 0 1 ω) (X 1 ω) k) 2
  have hpt_lb : ∀ ω : ConstCoeffBDSpace 1 N,
      (1 / 16 : ℝ) *
        ((measurePairing (realTrigProd k₁)
            (empiricalMeasure N (fun i : I 1 ω ↦ X 1 ω i))) ^ 2 +
          (measurePairing (realTrigProd km₁)
            (empiricalMeasure N (fun i : I 1 ω ↦ X 1 ω i))) ^ 2) ≤
        sobErrEnergy (particleSobErr N hs huK I X 1 h1_cc ω) := by
    intro ω
    rw [sobErrEnergy_def]
    have hk_ne : k₁ ≠ km₁ := by intro h; have h0 := congrFun h 0; simp [k₁, km₁] at h0
    have hk1_0 : k₁ ≠ 0 := by intro h; have h0 := congrFun h 0; simp [k₁] at h0
    have hkm1_0 : km₁ ≠ 0 := by intro h; have h0 := congrFun h 0; simp [km₁] at h0
    have htwo := sum_le_hasSum ({k₁, km₁} : Finset (Fin 1 → ℤ))
      (fun k _ ↦ mul_nonneg (torusModeWeight_rpow_pos (-3) k).le (sq_nonneg _))
      (TorusFracSobolev.hasSum_norm_sq (particleSobErr N hs huK I X 1 h1_cc ω))
    rw [Finset.sum_pair hk_ne] at htwo
    have hw1 : torusModeWeight k₁ ^ (-3 : ℝ) = 1 / 8 := by
      have h : torusModeWeight k₁ = 2 := by simp [torusModeWeight_def, k₁]; norm_num
      rw [h]; norm_num
    have hwm1 : torusModeWeight km₁ ^ (-3 : ℝ) = 1 / 8 := by
      have h : torusModeWeight km₁ = 2 := by simp [torusModeWeight_def, km₁]; norm_num
      rw [h]; norm_num
    have hc1 : (particleSobErr N hs huK I X 1 h1_cc ω).coeff k₁ =
        -measurePairing (realTrigProd k₁) (empiricalMeasure N (fun i : I 1 ω ↦ X 1 ω i)) := by
      rw [particleSobErr_def, TorusFracSobolev.sub_coeff, l2ToFracSobolev_of_nonpos_coeff,
        measureToFracSobolev_coeff, cubeMeasureCoeff_def, measurePairing_def,
        cubeTrigCoeff_const_inv_two_pi]
      simp [hk1_0]
    have hcm1 : (particleSobErr N hs huK I X 1 h1_cc ω).coeff km₁ =
        -measurePairing (realTrigProd km₁) (empiricalMeasure N (fun i : I 1 ω ↦ X 1 ω i)) := by
      rw [particleSobErr_def, TorusFracSobolev.sub_coeff, l2ToFracSobolev_of_nonpos_coeff,
        measureToFracSobolev_coeff, cubeMeasureCoeff_def, measurePairing_def,
        cubeTrigCoeff_const_inv_two_pi]
      simp [hkm1_0]
    rw [hw1, hwm1, hc1, hcm1, neg_sq, neg_sq] at htwo
    linarith
  have hsum_int : Integrable (fun ω ↦
      (1 / 16 : ℝ) *
        ((measurePairing (realTrigProd k₁)
            (empiricalMeasure N (fun i : I 1 ω ↦ X 1 ω i))) ^ 2 +
          (measurePairing (realTrigProd km₁)
            (empiricalMeasure N (fun i : I 1 ω ↦ X 1 ω i))) ^ 2)) P :=
    (((hm_sq_int k₁).add (hm_sq_int km₁)).congr
      (ae_of_all _ fun _ ↦ by dsimp only [Pi.add_apply])).const_mul (1 / 16 : ℝ)
  have hint_le := integral_mono hsum_int hE1_int hpt_lb
  have hlhs_int : (∫ ω, (1 / 16 : ℝ) *
      ((measurePairing (realTrigProd k₁)
          (empiricalMeasure N (fun i : I 1 ω ↦ X 1 ω i))) ^ 2 +
        (measurePairing (realTrigProd km₁)
          (empiricalMeasure N (fun i : I 1 ω ↦ X 1 ω i))) ^ 2) ∂P) = (1 / 16 : ℝ) * Q 1 := by
    rw [integral_const_mul]
    congr 1
    exact integral_add (hm_sq_int k₁) (hm_sq_int km₁)
  rw [hlhs_int] at hint_le
  rw [expectedParticleSobErrEnergy_def]
  simp only [h1_cc, ↓reduceDIte]
  calc (1 - Real.exp (-2)) / (16 * Real.pi * (N : ℝ))
      = (1 / 16 : ℝ) * ((1 - Real.exp (-2)) / (Real.pi * (N : ℝ))) := by ring
    _ ≤ (1 / 16 : ℝ) * Q 1 := mul_le_mul_of_nonneg_left hQ1_lb (by positivity)
    _ ≤ _ := hint_le

/-- **Failure of $N$-Uniform Homogeneous Gronwall (`main.tex:569-574`,
`README.md ## Formalization Notes` Item 2)**:
for $d = 1, s = 3, K = 1, T = 1, D = 1, a \equiv 0, r \equiv 0$, constant solution
$u_K(t, x) \equiv (2\pi)^{-1}$, and the canonical $N$-particle Brownian process
`(constCoeffBDAlive 0, constCoeffBDPos (fun _ ↦ 0) 1)` (`IsBranchingDiffusionProcess`), there does
**not** exist any $N$-uniform constant $C \in \mathbb{R}$ such that
`𝔼[E_K(1)] ≤ C * 𝔼[E_K(0)]` holds across all $N \ge 1$ and initial configurations
`x₀ : Fin N → Torus2Pi 1` (confirming that the inhomogeneous $O(1 / N)$ martingale trace source in
Proposition 2 is indispensable). -/
theorem prop31_homogeneous_gronwall_not_uniform_in_N :
    let hs : ((1 : ℕ) : ℝ) / 2 + 1 < (3 : ℝ) := by norm_num
    let uK : ℝ → Torus2Pi 1 → ℝ := fun _ _ ↦ (2 * Real.pi)⁻¹
    ∃ (huK : IsProjectedADRSolution (fun _ _ ↦ 0) 1 (fun _ ↦ 0) 1 1 uK),
      (∀ (N : ℕ) (x₀ : Fin N → Torus2Pi 1),
        IsBranchingDiffusionProcess (fun _ _ ↦ 0) 1 (fun _ ↦ 0) 1 N 1
          (constCoeffBDMeasure (Measure.dirac x₀))
          (constCoeffBDAlive 0) (constCoeffBDPos (fun _ ↦ 0) 1)) ∧
      ¬ ∃ C : ℝ, ∀ (N : ℕ), 1 ≤ N → ∀ (x₀ : Fin N → Torus2Pi 1),
          expectedParticleSobErrEnergy (s := 3) N hs huK
            (constCoeffBDMeasure (Measure.dirac x₀))
            (constCoeffBDAlive 0) (constCoeffBDPos (fun _ ↦ 0) 1) 1 ≤
          C * expectedParticleSobErrEnergy (s := 3) N hs huK
            (constCoeffBDMeasure (Measure.dirac x₀))
            (constCoeffBDAlive 0) (constCoeffBDPos (fun _ ↦ 0) 1) 0 := by
  intro hs uK
  have hs2 : ((1 : ℕ) : ℝ) / 2 < (2 : ℝ) := by norm_num
  let huK := isProjectedADRSolution_const_inv_two_pi 1 1
  refine ⟨huK, fun N x₀ ↦ by
    simpa only [neg_zero] using
      isBranchingDiffusionProcess_constCoeff (fun _ ↦ 0) zero_le_one le_rfl 1 N 1
        (Measure.dirac x₀), ?_⟩
  rintro ⟨C, hC⟩
  let C_pos : ℝ := max C 1
  have hC_pos : 0 < C_pos := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  let S₂ : ℝ := (1 / 2 : ℝ) * ∑' k : Fin 1 → ℤ, torusModeWeight k ^ (-2 : ℝ)
  let c₁ : ℝ := (1 - Real.exp (-2)) / (16 * Real.pi)
  have hc₁_pos : 0 < c₁ := by
    have hexp_lt : Real.exp (-2) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    dsimp only [c₁]
    exact div_pos (by linarith) (by positivity)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 2 ((C_pos * S₂ + 1) / c₁))
  have hN2 : 2 ≤ N := by
    have h2 : (2 : ℝ) < (N : ℝ) := (le_max_left 2 _).trans_lt hN_gt
    exact_mod_cast h2.le
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  let x₀ : Fin N → Torus2Pi 1 := fun j ↦
    ![(((2 * Real.pi * (j : ℝ) / (N : ℝ)) : ℝ) : AddCircle (2 * Real.pi))]
  -- 1. Universal lower bound at `t = 1`
  have hE1_lb : c₁ / (N : ℝ) ≤ expectedParticleSobErrEnergy (s := 3) N hs huK
      (constCoeffBDMeasure (Measure.dirac x₀))
      (constCoeffBDAlive 0) (constCoeffBDPos (fun _ ↦ 0) 1) 1 := by
    have h := expectedParticleSobErrEnergy_one_ge_constCoeff hN1 x₀
    dsimp only [c₁]
    simpa [div_mul_eq_div_div, mul_assoc] using h
  -- 2. O(1 / N^2) upper bound at `t = 0` for equispaced `x₀`
  have h0_cc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hE0_ub : expectedParticleSobErrEnergy (s := 3) N hs huK
      (constCoeffBDMeasure (Measure.dirac x₀))
      (constCoeffBDAlive 0) (constCoeffBDPos (fun _ ↦ 0) 1) 0 ≤ S₂ / (N : ℝ) ^ 2 := by
    let e₀ := l2ToFracSobolev_of_nonpos (by norm_num : -(3 : ℝ) ≤ 0)
      (memLp_two_cont_torus (g := uK 0) continuous_const) -
      measureToFracSobolev (by norm_num : ((1 : ℕ) : ℝ) / 2 < 3) (empiricalMeasure N x₀)
    have hE0_det : expectedParticleSobErrEnergy (s := 3) N hs huK
        (constCoeffBDMeasure (Measure.dirac x₀))
        (constCoeffBDAlive 0) (constCoeffBDPos (fun _ ↦ 0) 1) 0 = sobErrEnergy e₀ := by
      rw [expectedParticleSobErrEnergy_def]
      simp only [h0_cc, ↓reduceDIte]
      have hpt : (fun ω : ConstCoeffBDSpace 1 N ↦
          sobErrEnergy (particleSobErr N hs huK
            (constCoeffBDAlive 0) (constCoeffBDPos (fun _ ↦ 0) 1) 0 h0_cc ω)) =
          fun ω ↦ sobErrEnergy (l2ToFracSobolev_of_nonpos (by norm_num : -(3 : ℝ) ≤ 0)
            (memLp_two_cont_torus (g := uK 0) continuous_const) -
            measureToFracSobolev (by norm_num : ((1 : ℕ) : ℝ) / 2 < 3)
              (empiricalMeasure N ω.1)) := by
        ext ω
        congr 1
        ext k
        simp only [particleSobErr_def, TorusFracSobolev.sub_coeff,
          l2ToFracSobolev_of_nonpos_coeff, measureToFracSobolev_coeff,
          empiricalMeasure_constCoeffBD_zero]
        rfl
      rw [hpt]
      have hlaw : HasLaw (Prod.fst : ConstCoeffBDSpace 1 N → Fin N → Torus2Pi 1)
          (Measure.dirac x₀) (constCoeffBDMeasure (Measure.dirac x₀)) :=
        { aemeasurable := measurable_fst.aemeasurable
          map_eq := by
            rw [constCoeffBDMeasure_def]
            exact Measure.fst_prod }
      have hg_meas : Measurable (fun y : Fin N → Torus2Pi 1 ↦
          sobErrEnergy (l2ToFracSobolev_of_nonpos (by norm_num : -(3 : ℝ) ≤ 0)
            (memLp_two_cont_torus (g := uK 0) continuous_const) -
            measureToFracSobolev (by norm_num : ((1 : ℕ) : ℝ) / 2 < 3)
              (empiricalMeasure N y))) := by
        have hcont_y : Continuous (fun y : Fin N → Torus2Pi 1 ↦
            ∑' k : Fin 1 → ℤ, torusModeWeight k ^ (-3 : ℝ) *
              (cubeTrigCoeff (uK 0) k - (N : ℝ)⁻¹ * ∑ j : Fin N, realTrigProd k (y j)) ^ 2) := by
          refine continuous_tsum (fun k ↦ ?_)
            ((summable_torusModeWeight_neg_rpow (by norm_num : ((1 : ℕ) : ℝ) / 2 < 3)).mul_left 4)
            (fun k y ↦ ?_)
          · exact continuous_const.mul ((continuous_const.sub (continuous_const.mul
              (continuous_sum_finset Finset.univ fun j _ ↦
                (continuous_realTrigProd k).comp (continuous_apply j)))).pow 2)
          · have hc0 : |cubeTrigCoeff (uK 0) k| ≤ 1 := by
              dsimp only [uK]; rw [cubeTrigCoeff_const_inv_two_pi]
              split_ifs
              · rw [abs_of_pos (by positivity)]
                exact inv_le_one_of_one_le₀
                  (Real.one_le_sqrt.2 (by linarith [Real.two_le_pi]))
              · simp
            have hm0 : |(N : ℝ)⁻¹ * ∑ j : Fin N, realTrigProd k (y j)| ≤ 1 := by
              rw [abs_mul, abs_of_pos (inv_pos.2 hN_pos), inv_mul_le_iff₀ hN_pos, mul_one]
              exact (Finset.abs_sum_le_sum_abs _ _).trans
                ((Finset.sum_le_sum fun j _ ↦ abs_realTrigProd_le_one k (y j)).trans_eq (by simp))
            have hsub2 : (cubeTrigCoeff (uK 0) k -
                (N : ℝ)⁻¹ * ∑ j : Fin N, realTrigProd k (y j)) ^ 2 ≤ 4 := by
              have habs : |cubeTrigCoeff (uK 0) k -
                  (N : ℝ)⁻¹ * ∑ j : Fin N, realTrigProd k (y j)| ≤ 2 :=
                (abs_sub _ _).trans (by linarith)
              rw [← sq_abs]
              exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by norm_num)
            rw [Real.norm_eq_abs, abs_of_nonneg
              (mul_nonneg (torusModeWeight_rpow_pos (-3) k).le (sq_nonneg _)), mul_comm 4]
            exact mul_le_mul_of_nonneg_left hsub2 (torusModeWeight_rpow_pos (-3) k).le
        have heq_y : (fun y : Fin N → Torus2Pi 1 ↦
            sobErrEnergy (l2ToFracSobolev_of_nonpos (by norm_num : -(3 : ℝ) ≤ 0)
              (memLp_two_cont_torus (g := uK 0) continuous_const) -
              measureToFracSobolev (by norm_num : ((1 : ℕ) : ℝ) / 2 < 3) (empiricalMeasure N y))) =
            fun y ↦ (1 / 2 : ℝ) * ∑' k : Fin 1 → ℤ, torusModeWeight k ^ (-3 : ℝ) *
              (cubeTrigCoeff (uK 0) k - (N : ℝ)⁻¹ * ∑ j : Fin N, realTrigProd k (y j)) ^ 2 := by
          ext y
          rw [sobErrEnergy_def, TorusFracSobolev.norm_sq_eq_tsum]
          congr 1
          refine tsum_congr fun k ↦ ?_
          rw [TorusFracSobolev.sub_coeff, l2ToFracSobolev_of_nonpos_coeff,
            measureToFracSobolev_coeff, empiricalMeasure_def, cubeMeasureCoeff_dirac_sum]
        rw [heq_y]
        exact continuous_const.mul hcont_y |>.measurable
      have hc := hlaw.integral_comp hg_meas.aestronglyMeasurable
      dsimp only [Function.comp_def] at hc
      rw [hc, integral_dirac]
    rw [hE0_det, sobErrEnergy_def, TorusFracSobolev.norm_sq_eq_tsum]
    have hterm_le : ∀ k : Fin 1 → ℤ,
        torusModeWeight k ^ (-3 : ℝ) * (e₀.coeff k) ^ 2 ≤
          ((N : ℝ) ^ 2)⁻¹ * torusModeWeight k ^ (-2 : ℝ) := fun k ↦ by
      have he0_coeff : e₀.coeff k =
          cubeTrigCoeff (uK 0) k - (N : ℝ)⁻¹ * ∑ j : Fin N, realTrigProd k (x₀ j) := by
        dsimp only [e₀]
        rw [TorusFracSobolev.sub_coeff, l2ToFracSobolev_of_nonpos_coeff,
          measureToFracSobolev_coeff, empiricalMeasure_def, cubeMeasureCoeff_dirac_sum]
      by_cases hk0 : k = 0
      · subst hk0
        have hc0 : e₀.coeff 0 = 0 := by
          rw [he0_coeff]
          dsimp only [uK]
          rw [cubeTrigCoeff_const_inv_two_pi]
          simp only [↓reduceIte, realTrigProd_zero_1d, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          field_simp [hN_pos.ne']
          ring
        rw [hc0, sq, zero_mul, mul_zero]
        exact mul_nonneg (by positivity) (torusModeWeight_rpow_pos (-2) 0).le
      · have hk0_val : k 0 ≠ 0 := fun h0 ↦ hk0 (by ext i; rw [Subsingleton.elim i 0]; exact h0)
        by_cases hkN : |k 0| < (N : ℤ)
        · have hc_zero : e₀.coeff k = 0 := by
            rw [he0_coeff]
            dsimp only [uK]
            rw [cubeTrigCoeff_const_inv_two_pi]
            simp only [hk0, ↓reduceIte, zero_sub, neg_eq_zero, mul_eq_zero, inv_eq_zero,
              hN_pos.ne', false_or]
            have hprod_1d : ∀ j : Fin N, realTrigProd k (x₀ j) =
                realTrig1D (k 0) (((2 * Real.pi * (j : ℝ) / (N : ℝ)) : ℝ) :
                  AddCircle (2 * Real.pi)) := fun j ↦ by
              rw [realTrigProd_def, Fin.prod_univ_one]; simp [x₀]
            simp_rw [hprod_1d]
            exact sum_equispaced_realTrig1D_eq_zero hN2 hk0_val hkN
          rw [hc_zero, sq, zero_mul, mul_zero]
          exact mul_nonneg (by positivity) (torusModeWeight_rpow_pos (-2) k).le
        · push Not at hkN
          have hk_ge_N : (N : ℝ) ≤ |(k 0 : ℝ)| := by exact_mod_cast hkN
          have hw_ge_N2 : (N : ℝ) ^ 2 ≤ torusModeWeight k := by
            rw [torusModeWeight_def, Fin.sum_univ_one]
            have hsq : (N : ℝ) ^ 2 ≤ (k 0 : ℝ) ^ 2 := by
              rw [← sq_abs (k 0 : ℝ)]
              exact pow_le_pow_left₀ hN_pos.le hk_ge_N 2
            linarith
          have hw_rpow : torusModeWeight k ^ (-3 : ℝ) ≤
              ((N : ℝ) ^ 2)⁻¹ * torusModeWeight k ^ (-2 : ℝ) := by
            have hsplit : torusModeWeight k ^ (-3 : ℝ) =
                (torusModeWeight k)⁻¹ * torusModeWeight k ^ (-2 : ℝ) := by
              rw [← Real.rpow_neg_one, ← Real.rpow_add (torusModeWeight_pos k)]
              norm_num
            rw [hsplit]
            exact mul_le_mul_of_nonneg_right
              (inv_anti₀ (by positivity) hw_ge_N2)
              (torusModeWeight_rpow_pos (-2) k).le
          have hc_le1 : (e₀.coeff k) ^ 2 ≤ 1 := by
            rw [he0_coeff]
            dsimp only [uK]
            rw [cubeTrigCoeff_const_inv_two_pi]
            simp only [hk0, ↓reduceIte, zero_sub, neg_sq]
            rw [← sq_abs, abs_mul, abs_of_pos (inv_pos.2 hN_pos)]
            have hm_le1 : (N : ℝ)⁻¹ * |∑ j : Fin N, realTrigProd k (x₀ j)| ≤ 1 := by
              rw [inv_mul_le_iff₀ hN_pos, mul_one]
              exact (Finset.abs_sum_le_sum_abs _ _).trans
                ((Finset.sum_le_sum fun j _ ↦ abs_realTrigProd_le_one k (x₀ j)).trans_eq (by simp))
            exact pow_le_one₀ (by positivity) hm_le1
          calc torusModeWeight k ^ (-3 : ℝ) * (e₀.coeff k) ^ 2
              ≤ torusModeWeight k ^ (-3 : ℝ) * 1 :=
                mul_le_mul_of_nonneg_left hc_le1 (torusModeWeight_rpow_pos (-3) k).le
            _ = torusModeWeight k ^ (-3 : ℝ) := mul_one _
            _ ≤ ((N : ℝ) ^ 2)⁻¹ * torusModeWeight k ^ (-2 : ℝ) := hw_rpow
    have htsum_le := e₀.summable_sq.tsum_le_tsum hterm_le
      ((summable_torusModeWeight_neg_rpow hs2).mul_left (((N : ℝ) ^ 2)⁻¹))
    rw [tsum_mul_left] at htsum_le
    calc (1 / 2 : ℝ) * ∑' k : Fin 1 → ℤ, torusModeWeight k ^ (-3 : ℝ) * (e₀.coeff k) ^ 2
        ≤ (1 / 2 : ℝ) * (((N : ℝ) ^ 2)⁻¹ * ∑' k : Fin 1 → ℤ, torusModeWeight k ^ (-2 : ℝ)) :=
          mul_le_mul_of_nonneg_left htsum_le (by positivity)
      _ = S₂ / (N : ℝ) ^ 2 := by dsimp only [S₂]; ring
  -- 3. Contradiction for large `N`
  have hE0_nn : 0 ≤ expectedParticleSobErrEnergy (s := 3) N hs huK
      (constCoeffBDMeasure (Measure.dirac x₀))
      (constCoeffBDAlive 0) (constCoeffBDPos (fun _ ↦ 0) 1) 0 := by
    rw [expectedParticleSobErrEnergy_def]
    simp only [h0_cc, ↓reduceDIte]
    exact integral_nonneg fun _ ↦ sobErrEnergy_nonneg _
  have hchain : c₁ / (N : ℝ) ≤ C_pos * (S₂ / (N : ℝ) ^ 2) :=
    hE1_lb.trans ((hC N hN1 x₀).trans
      ((mul_le_mul_of_nonneg_right (le_max_left C 1) hE0_nn).trans
        (mul_le_mul_of_nonneg_left hE0_ub hC_pos.le)))
  have hmulN2 := mul_le_mul_of_nonneg_left hchain (sq_nonneg (N : ℝ))
  have hlhs_N : (N : ℝ) ^ 2 * (c₁ / (N : ℝ)) = c₁ * (N : ℝ) := by
    field_simp [hN_pos.ne']
  have hrhs_N : (N : ℝ) ^ 2 * (C_pos * (S₂ / (N : ℝ) ^ 2)) = C_pos * S₂ := by
    field_simp [hN_pos.ne']
  rw [hlhs_N, hrhs_N] at hmulN2
  have hN_big : (C_pos * S₂ + 1) / c₁ < (N : ℝ) :=
    (le_max_right 2 _).trans_lt hN_gt
  rw [div_lt_iff₀ hc₁_pos] at hN_big
  linarith

end Section3Counterexamples

end Papers.arxiv_2510_27615
