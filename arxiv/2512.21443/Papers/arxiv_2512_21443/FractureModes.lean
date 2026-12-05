module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. M. Mallikarjunaiah, "An $hp$-adaptive
   finite element framework for static cracks: The impact of pointwise density variations on
   mode I, mode II, and mixed-mode fracture", arXiv:2512.21443 (v1),
   https://arxiv.org/abs/2512.21443. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2512_21443.NewtonSolver

/-!
# Staggered $hp$-Adaptive Loop, Static Fracture Modes, and $\beta$-Parametric Sensitivity

Formalization of Sections 5 and 6 (`hp_DDM_draft.tex`, lines 539-852, Figure 2, Algorithm 2) of
Mallikarjunaiah (`arXiv:2512.21443v1`):
- Algorithm 2 staggered outer-inner $hp$-adaptive Newton-Raphson loop (`HpAdaptiveStepRecord`,
  `HpAdaptiveTrace`) built directly over `NewtonSolver.globalKellyError` and
  `NewtonSolver.newtonConverged`, strict degree-of-freedom monotonicity, tolerance convergence,
  and a concrete 3-cycle execution trace witness (`concreteHpAdaptiveTrace : HpAdaptiveTrace 2`,
  4 → 7 → 13 elements, 18 → 42 → 98 DOFs).
- Figure 2 edge-cracked unit-square benchmark geometry (`unitSquareDomain`, `crackLineSegment`,
  `crackTip`, `crackedUnitSquare`, `bottomClampedBoundary`, `topLoadedBoundary`), Mode I tensile,
  Mode II in-plane shear, and Mixed-Mode Dirichlet boundary prescriptions (`clampedBoundaryLoad`,
  `modeITensileLoad`, `modeIIShearLoad`, `mixedModeLoad`, `mixedModeLoad_eq_add`).
- Crack-face displacement jump kinematics (`crackFaceJump`, `modeIOpeningJump`,
  `modeIISlidingJump`, `crackFaceJump_eq_modeI_add_modeII`), Signorini unilateral non-penetration
  (`SatisfiesSignoriniNonPenetration`), and unconstrained compressive Mode I interpenetration
  (`interpenetration_under_compressive_affine_modeI`, Section 6, line 847).
- Exact $\beta$-parametric sensitivity, singularity/screening dichotomy, and hyperelastic strain
  energy behavior across Mode I, Mode II, and Mixed-Mode fracture
  (`scalarVolumetricStress_sub_linear`, `volumetricStrainOfReducedTraceStress`,
  `volumetricStrain_gt_linear_of_neg_beta`,
  `volumetricStrainOfReducedTraceStress_mixed_superadditive`,
  `tendsto_abs_scalarVolumetricStress_nhdsGT_crit`, `tendsto_strainEnergyPotential_nhdsGT_crit`,
  `volumetricStrain_screening_of_pos_beta`, `scalarVolumetricStress_screening_of_pos_beta`,
  `strainEnergyDensity_orthogonal_shear_add`, `strainEnergyDensity_parallelogram_zero_beta`,
  `strainEnergyDensity_not_parallelogram_nonlinear`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
- Algorithm 2 staggered $hp$-adaptive execution trace and concrete witness:
  `HpAdaptiveStepRecord`, `HpAdaptiveStepRecord.errorEstimate`,
  `HpAdaptiveStepRecord.innerNewtonConverged`, `HpAdaptiveTrace`,
  `HpAdaptiveTrace.dofs_strictMono`, `HpAdaptiveTrace.dofs_ge_initial_add`,
  `HpAdaptiveTrace.converged_by_tolerance`, `concreteHpAdaptiveTrace`.
- Figure 2 benchmark geometry, fracture loading modes, and crack-face jump kinematics:
  `unitSquareDomain`, `crackLineSegment`, `crackTip`, `crackedUnitSquare`,
  `bottomClampedBoundary`, `topLoadedBoundary`, `clampedBoundaryLoad`, `modeITensileLoad`,
  `modeIIShearLoad`, `mixedModeLoad`, `mixedModeLoad_eq_add`, `crackFaceJump`,
  `modeIOpeningJump`, `modeIISlidingJump`, `crackFaceJump_eq_modeI_add_modeII`,
  `SatisfiesSignoriniNonPenetration`, `interpenetration_under_compressive_affine_modeI`.
- $\beta$-parametric stress, dilatation, and strain-energy sensitivity:
  `scalarVolumetricStress_sub_linear`, `volumetricStrainOfReducedTraceStress`,
  `volumetricStrainOfReducedTraceStress_sub_linear`, `volumetricStrain_gt_linear_of_neg_beta`,
  `volumetricStrainOfReducedTraceStress_mixed_superadditive`,
  `scalarVolumetricStress_compressive_amplification_of_neg_beta`,
  `tendsto_abs_scalarVolumetricStress_nhdsGT_crit`, `tendsto_strainEnergyPotential_nhdsGT_crit`,
  `volumetricStrain_screening_of_pos_beta`, `scalarVolumetricStress_screening_of_pos_beta`,
  `volumetricStrain_screening_on_unit_beta_interval`, `strainEnergyDensity_orthogonal_shear_add`,
  `strainEnergyDensity_parallelogram_zero_beta`, `strainEnergyDensity_not_parallelogram_nonlinear`.

## Source correspondence
- Edge-cracked benchmark domain, boundary conditions, and Mode I / Mode II / Mixed-Mode loading:
  Section 5, Figure 2 (`hp_DDM_draft.tex`, lines 543-594).
- Staggered $hp$-adaptive Newton-Raphson algorithm: Section 5, Algorithm 2 (`hp_DDM_draft.tex`,
  lines 596-640).
- Parametric sensitivity to $\beta$ in Mode I, Mode II, and Mixed-Mode fracture: Sections 5.1-5.3
  (`hp_DDM_draft.tex`, lines 699-704, 754-761, 811-819).
- Crack-face interpenetration without unilateral Signorini contact constraints: Section 6, fourth
  bullet (`hp_DDM_draft.tex`, line 847).
-/

public section

noncomputable section

namespace Papers.arxiv_2512_21443

section HpAdaptiveAlgorithm

/-- State record of one outer $hp$-adaptive cycle `k` in Algorithm 2 (`hp_DDM_draft.tex`,
lines 596-640). -/
structure HpAdaptiveStepRecord where
  /-- Outer adaptive iteration index `k`. -/
  stepIndex : ℕ
  /-- Number of mesh elements `|T_k|`. -/
  numElements : ℕ
  /-- Total finite element degrees of freedom on `(T_k, Q_k)`. -/
  dofs : ℕ
  /-- Inner Newton-Raphson iteration count `n` executed on mesh `T_k`. -/
  newtonIterations : ℕ
  /-- Initial Newton residual norm `‖R^(0)‖`. -/
  initialResidualNorm : ℝ
  /-- Final Newton residual norm `‖R^(n)‖` after inner convergence. -/
  finalResidualNorm : ℝ
  /-- Elementwise Kelly error indicators `η_K(u_{h,k})` for `K ∈ T_k`. -/
  localIndicators : Fin numElements → ℝ
  /-- Count of geometrically marked elements `|M_h|`. -/
  hMarkedCount : ℕ
  /-- Count of polynomially enriched elements `|M_p|`. -/
  pMarkedCount : ℕ

/-- Global Kelly error estimate `E_global = globalKellyError rec.localIndicators` associated with
an adaptive step record (Algorithm 2, line 624). -/
def HpAdaptiveStepRecord.errorEstimate (rec : HpAdaptiveStepRecord) : ℝ :=
  globalKellyError rec.localIndicators

theorem HpAdaptiveStepRecord.errorEstimate_def (rec : HpAdaptiveStepRecord) :
    rec.errorEstimate = globalKellyError rec.localIndicators := by
  unfold HpAdaptiveStepRecord.errorEstimate; rfl

theorem HpAdaptiveStepRecord.errorEstimate_nonneg (rec : HpAdaptiveStepRecord) :
    0 ≤ rec.errorEstimate :=
  globalKellyError_nonneg rec.localIndicators

@[simp]
theorem HpAdaptiveStepRecord.errorEstimate_sq (rec : HpAdaptiveStepRecord) :
    rec.errorEstimate ^ 2 = ∑ i : Fin rec.numElements, (rec.localIndicators i) ^ 2 := by
  rw [HpAdaptiveStepRecord.errorEstimate_def, globalKellyError_sq]

/-- Inner Newton-Raphson relative stopping predicate `‖R^(n)‖ < ε_Newton ‖R^(0)‖`
(Algorithm 1 Step 5 / Algorithm 2 line 614). -/
def HpAdaptiveStepRecord.innerNewtonConverged (epsNewton : ℝ)
    (rec : HpAdaptiveStepRecord) : Prop :=
  rec.finalResidualNorm < epsNewton * rec.initialResidualNorm

@[simp]
theorem HpAdaptiveStepRecord.innerNewtonConverged_iff (epsNewton : ℝ)
    (rec : HpAdaptiveStepRecord) :
    rec.innerNewtonConverged epsNewton ↔
      rec.finalResidualNorm < epsNewton * rec.initialResidualNorm := by
  unfold HpAdaptiveStepRecord.innerNewtonConverged; exact Iff.rfl

/-- Equivalence between `HpAdaptiveStepRecord.innerNewtonConverged` on nonnegative residual norms
and `NewtonSolver.newtonConverged` on scalar residuals. -/
theorem HpAdaptiveStepRecord.innerNewtonConverged_iff_newtonConverged
    {epsNewton : ℝ} {rec : HpAdaptiveStepRecord}
    (h0 : 0 ≤ rec.initialResidualNorm) (hf : 0 ≤ rec.finalResidualNorm) :
    rec.innerNewtonConverged epsNewton ↔
      newtonConverged rec.initialResidualNorm rec.finalResidualNorm epsNewton := by
  rw [HpAdaptiveStepRecord.innerNewtonConverged_iff, newtonConverged_iff,
    Real.norm_of_nonneg h0, Real.norm_of_nonneg hf]

/-- Finite execution trace of Algorithm 2 over `steps + 1` outer cycles `0, …, steps`. -/
structure HpAdaptiveTrace (steps : ℕ) where
  /-- Outer error tolerance `ε_tol`. -/
  tol : ℝ
  /-- Inner Newton relative tolerance `ε_Newton`. -/
  epsNewton : ℝ
  /-- Maximum allowed degrees of freedom. -/
  maxDofs : ℕ
  /-- Maximum allowed outer adaptive iterations. -/
  maxIterations : ℕ
  /-- Sequence of outer adaptive step records. -/
  records : Fin (steps + 1) → HpAdaptiveStepRecord
  /-- Total adaptive steps respect the outer iteration cap. -/
  hStepsBound : steps ≤ maxIterations
  /-- Step records are indexed sequentially by `0, 1, …, steps`. -/
  hIndex : ∀ k : Fin (steps + 1), (records k).stepIndex = k.val
  /-- Every outer step satisfies the inner Newton-Raphson stopping criterion. -/
  hNewton : ∀ k : Fin (steps + 1), (records k).innerNewtonConverged epsNewton
  /-- Refinement and polynomial enrichment strictly increase the DOF count at each step. -/
  hStrictDofMono : ∀ (k : ℕ) (hk : k + 1 ≤ steps),
    (records ⟨k, by omega⟩).dofs < (records ⟨k + 1, by omega⟩).dofs
  /-- Before termination, the outer tolerance has not been met and the DOF cap is unreached. -/
  hRefinedBeforeStop : ∀ (k : ℕ) (hk : k + 1 ≤ steps),
    tol ≤ (records ⟨k, by omega⟩).errorEstimate ∧
      (records ⟨k, by omega⟩).dofs < maxDofs
  /-- At termination, either `E_global < ε_tol` holds or the DOF / iteration cap was hit. -/
  hTerminalStop :
    (records ⟨steps, Nat.lt_succ_self steps⟩).errorEstimate < tol ∨
      maxDofs ≤ (records ⟨steps, Nat.lt_succ_self steps⟩).dofs ∨
      steps = maxIterations

theorem HpAdaptiveTrace.stepIndex_eq {steps : ℕ} (tr : HpAdaptiveTrace steps)
    (k : Fin (steps + 1)) :
    (tr.records k).stepIndex = k.val :=
  tr.hIndex k

theorem HpAdaptiveTrace.dofs_strictMono {steps : ℕ} (tr : HpAdaptiveTrace steps)
    {i j : Fin (steps + 1)} (hij : i < j) :
    (tr.records i).dofs < (tr.records j).dofs := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  have hij' : i < j := hij
  clear hij
  revert hj hij'
  induction j with
  | zero => intro _ hij'; omega
  | succ j ih =>
    intro hj hij'
    have hstep := tr.hStrictDofMono j (by omega)
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hij') with hlt | rfl
    · exact Nat.lt_trans (ih (by omega) hlt) hstep
    · exact hstep

theorem HpAdaptiveTrace.dofs_ge_initial_add {steps : ℕ} (tr : HpAdaptiveTrace steps)
    (k : Fin (steps + 1)) :
    (tr.records ⟨0, Nat.zero_lt_succ steps⟩).dofs + k.val ≤ (tr.records k).dofs := by
  rcases k with ⟨k, hk⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (by omega)
    have hstep := tr.hStrictDofMono k (by omega)
    dsimp only at hprev ⊢
    omega

theorem HpAdaptiveTrace.converged_by_tolerance {steps : ℕ} (tr : HpAdaptiveTrace steps)
    (hIter : steps < tr.maxIterations)
    (hDof : (tr.records ⟨steps, Nat.lt_succ_self steps⟩).dofs < tr.maxDofs) :
    (tr.records ⟨steps, Nat.lt_succ_self steps⟩).errorEstimate < tr.tol := by
  rcases tr.hTerminalStop with hConv | hMaxDof | hMaxIter
  · exact hConv
  · exact False.elim ((Nat.not_le_of_gt hDof) hMaxDof)
  · exact False.elim ((Nat.ne_of_lt hIter) hMaxIter)

private abbrev hpWitnessStep0 : HpAdaptiveStepRecord where
  stepIndex := 0
  numElements := 4
  dofs := 18
  newtonIterations := 4
  initialResidualNorm := 1
  finalResidualNorm := 1 / 10000
  localIndicators := fun _ ↦ 1 / 4
  hMarkedCount := 1
  pMarkedCount := 1

private abbrev hpWitnessStep1 : HpAdaptiveStepRecord where
  stepIndex := 1
  numElements := 7
  dofs := 42
  newtonIterations := 5
  initialResidualNorm := 1
  finalResidualNorm := 1 / 20000
  localIndicators := fun _ ↦ 1 / 10
  hMarkedCount := 2
  pMarkedCount := 2

private abbrev hpWitnessStep2 : HpAdaptiveStepRecord where
  stepIndex := 2
  numElements := 13
  dofs := 98
  newtonIterations := 5
  initialResidualNorm := 1
  finalResidualNorm := 1 / 50000
  localIndicators := fun _ ↦ 1 / 50
  hMarkedCount := 0
  pMarkedCount := 0

/-- **Concrete 3-cycle (`steps = 2`) Algorithm 2 execution trace witness**: starting from a 4-cell
coarse $\mathbb{Q}_1$ mesh (18 DOFs, `E_global = 0.5 ≥ 0.1`), refining to 7 cells (42 DOFs,
`E_global = √0.07 ≥ 0.1`), and converging on 13 cells (98 DOFs, `E_global = √(13/2500) < 0.1`). -/
def concreteHpAdaptiveTrace : HpAdaptiveTrace 2 where
  tol := 1 / 10
  epsNewton := 1 / 1000
  maxDofs := 500
  maxIterations := 10
  records := ![hpWitnessStep0, hpWitnessStep1, hpWitnessStep2]
  hStepsBound := by decide
  hIndex k := by fin_cases k <;> rfl
  hNewton k := by
    fin_cases k <;> simp [HpAdaptiveStepRecord.innerNewtonConverged] <;> norm_num
  hStrictDofMono k hk := by
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> decide +revert
  hRefinedBeforeStop k hk := by
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · refine ⟨?_, by decide +revert⟩
      change (1 / 10 : ℝ) ≤ hpWitnessStep0.errorEstimate
      rw [HpAdaptiveStepRecord.errorEstimate_def, globalKellyError_def]
      refine Real.le_sqrt_of_sq_le ?_
      change (1 / 10 : ℝ) ^ 2 ≤ ∑ _ : Fin 4, (1 / 4 : ℝ) ^ 2
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      norm_num
    · refine ⟨?_, by decide +revert⟩
      change (1 / 10 : ℝ) ≤ hpWitnessStep1.errorEstimate
      rw [HpAdaptiveStepRecord.errorEstimate_def, globalKellyError_def]
      refine Real.le_sqrt_of_sq_le ?_
      change (1 / 10 : ℝ) ^ 2 ≤ ∑ _ : Fin 7, (1 / 10 : ℝ) ^ 2
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      norm_num
  hTerminalStop := by
    left
    change hpWitnessStep2.errorEstimate < 1 / 10
    rw [HpAdaptiveStepRecord.errorEstimate_def, globalKellyError_lt_iff _ (by norm_num)]
    change (∑ _ : Fin 13, (1 / 50 : ℝ) ^ 2) < (1 / 10 : ℝ) ^ 2
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    norm_num

theorem concreteHpAdaptiveTrace_converged :
    (concreteHpAdaptiveTrace.records ⟨2, by decide⟩).errorEstimate <
      concreteHpAdaptiveTrace.tol :=
  concreteHpAdaptiveTrace.converged_by_tolerance (by decide) (by decide)

end HpAdaptiveAlgorithm

section BenchmarkDomainAndLoadingModes

/-- Unit square domain `[0, 1] × [0, 1]` from Figure 2 (`fig:loading_scenarios`). -/
def unitSquareDomain : Set (Fin 2 → ℝ) :=
  {x | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1}

theorem unitSquareDomain_def :
    unitSquareDomain = {x : Fin 2 → ℝ | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1} := by
  unfold unitSquareDomain; rfl

@[simp]
theorem mem_unitSquareDomain_iff (x : Fin 2 → ℝ) :
    x ∈ unitSquareDomain ↔ x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1 := by
  rw [unitSquareDomain_def]; exact Iff.rfl

/-- Edge crack line segment `[0.5, 1.0] × {0.5}` from Figure 2. -/
def crackLineSegment : Set (Fin 2 → ℝ) :=
  {x | x 0 ∈ Set.Icc (1 / 2 : ℝ) 1 ∧ x 1 = 1 / 2}

theorem crackLineSegment_def :
    crackLineSegment = {x : Fin 2 → ℝ | x 0 ∈ Set.Icc (1 / 2 : ℝ) 1 ∧ x 1 = 1 / 2} := by
  unfold crackLineSegment; rfl

@[simp]
theorem mem_crackLineSegment_iff (x : Fin 2 → ℝ) :
    x ∈ crackLineSegment ↔ x 0 ∈ Set.Icc (1 / 2 : ℝ) 1 ∧ x 1 = 1 / 2 := by
  rw [crackLineSegment_def]; exact Iff.rfl

/-- Interior crack tip `(0.5, 0.5)` from Figure 2. -/
def crackTip : Fin 2 → ℝ := ![1 / 2, 1 / 2]

theorem crackTip_def : crackTip = ![1 / 2, 1 / 2] := by unfold crackTip; rfl

@[simp] theorem crackTip_apply_zero : crackTip 0 = 1 / 2 := by simp [crackTip_def]

@[simp] theorem crackTip_apply_one : crackTip 1 = 1 / 2 := by simp [crackTip_def]

/-- Cracked benchmark domain `[0, 1]^2 \ ([0.5, 1.0] × {0.5})`. -/
def crackedUnitSquare : Set (Fin 2 → ℝ) :=
  unitSquareDomain \ crackLineSegment

theorem crackedUnitSquare_def :
    crackedUnitSquare = unitSquareDomain \ crackLineSegment := by
  unfold crackedUnitSquare; rfl

@[simp]
theorem mem_crackedUnitSquare_iff (x : Fin 2 → ℝ) :
    x ∈ crackedUnitSquare ↔ x ∈ unitSquareDomain ∧ x ∉ crackLineSegment := by
  rw [crackedUnitSquare_def]; exact Iff.rfl

/-- Clamped bottom boundary `[0, 1] × {0}` where `u = (0, 0)` in Figure 2. -/
def bottomClampedBoundary : Set (Fin 2 → ℝ) :=
  {x | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 = 0}

theorem bottomClampedBoundary_def :
    bottomClampedBoundary = {x : Fin 2 → ℝ | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 = 0} := by
  unfold bottomClampedBoundary; rfl

@[simp]
theorem mem_bottomClampedBoundary_iff (x : Fin 2 → ℝ) :
    x ∈ bottomClampedBoundary ↔ x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 = 0 := by
  rw [bottomClampedBoundary_def]; exact Iff.rfl

/-- Loaded top boundary `[0, 1] × {1}` in Figure 2. -/
def topLoadedBoundary : Set (Fin 2 → ℝ) :=
  {x | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 = 1}

theorem topLoadedBoundary_def :
    topLoadedBoundary = {x : Fin 2 → ℝ | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 = 1} := by
  unfold topLoadedBoundary; rfl

@[simp]
theorem mem_topLoadedBoundary_iff (x : Fin 2 → ℝ) :
    x ∈ topLoadedBoundary ↔ x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 = 1 := by
  rw [topLoadedBoundary_def]; exact Iff.rfl

theorem crackTip_mem_crackLineSegment : crackTip ∈ crackLineSegment := by
  rw [mem_crackLineSegment_iff]
  exact ⟨⟨by norm_num, by norm_num⟩, by simp⟩

theorem crackLineSegment_subset_unitSquareDomain : crackLineSegment ⊆ unitSquareDomain := by
  intro x hx
  rw [mem_crackLineSegment_iff] at hx
  rw [mem_unitSquareDomain_iff]
  exact ⟨⟨by linarith [hx.1.1], hx.1.2⟩, ⟨by linarith [hx.2], by linarith [hx.2]⟩⟩

theorem crackTip_notMem_crackedUnitSquare : crackTip ∉ crackedUnitSquare := by
  rw [mem_crackedUnitSquare_iff]
  exact fun h ↦ h.2 crackTip_mem_crackLineSegment

theorem bottomClampedBoundary_subset_unitSquareDomain :
    bottomClampedBoundary ⊆ unitSquareDomain := by
  intro x hx
  rw [mem_bottomClampedBoundary_iff] at hx
  rw [mem_unitSquareDomain_iff]
  exact ⟨hx.1, ⟨by linarith [hx.2], by linarith [hx.2]⟩⟩

theorem topLoadedBoundary_subset_unitSquareDomain :
    topLoadedBoundary ⊆ unitSquareDomain := by
  intro x hx
  rw [mem_topLoadedBoundary_iff] at hx
  rw [mem_unitSquareDomain_iff]
  exact ⟨hx.1, ⟨by linarith [hx.2], by linarith [hx.2]⟩⟩

theorem bottomClampedBoundary_disjoint_crackLineSegment :
    Disjoint bottomClampedBoundary crackLineSegment := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  rw [mem_bottomClampedBoundary_iff] at hx1
  rw [mem_crackLineSegment_iff] at hx2
  linarith [hx1.2, hx2.2]

theorem topLoadedBoundary_disjoint_crackLineSegment :
    Disjoint topLoadedBoundary crackLineSegment := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  rw [mem_topLoadedBoundary_iff] at hx1
  rw [mem_crackLineSegment_iff] at hx2
  linarith [hx1.2, hx2.2]

theorem bottomClampedBoundary_disjoint_topLoadedBoundary :
    Disjoint bottomClampedBoundary topLoadedBoundary := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  rw [mem_bottomClampedBoundary_iff] at hx1
  rw [mem_topLoadedBoundary_iff] at hx2
  linarith [hx1.2, hx2.2]

/-- Homogeneous clamped Dirichlet prescription `u = (0, 0)` on `bottomClampedBoundary`. -/
def clampedBoundaryLoad : Fin 2 → ℝ := ![0, 0]

theorem clampedBoundaryLoad_def : clampedBoundaryLoad = ![0, 0] := by
  unfold clampedBoundaryLoad; rfl

@[simp]
theorem clampedBoundaryLoad_apply (i : Fin 2) : clampedBoundaryLoad i = 0 := by
  fin_cases i <;> simp [clampedBoundaryLoad_def]

/-- Mode I uniaxial tensile Dirichlet load `u = (0, vBar)` on `topLoadedBoundary` (Fig. 2(a)). -/
def modeITensileLoad (vBar : ℝ) : Fin 2 → ℝ := ![0, vBar]

theorem modeITensileLoad_def (vBar : ℝ) : modeITensileLoad vBar = ![0, vBar] := by
  unfold modeITensileLoad; rfl

@[simp]
theorem modeITensileLoad_apply_zero (vBar : ℝ) : modeITensileLoad vBar 0 = 0 := by
  simp [modeITensileLoad_def]

@[simp]
theorem modeITensileLoad_apply_one (vBar : ℝ) : modeITensileLoad vBar 1 = vBar := by
  simp [modeITensileLoad_def]

/-- Mode II pure shear Dirichlet load `u = (uBar, 0)` on `topLoadedBoundary` (Fig. 2(b)). -/
def modeIIShearLoad (uBar : ℝ) : Fin 2 → ℝ := ![uBar, 0]

theorem modeIIShearLoad_def (uBar : ℝ) : modeIIShearLoad uBar = ![uBar, 0] := by
  unfold modeIIShearLoad; rfl

@[simp]
theorem modeIIShearLoad_apply_zero (uBar : ℝ) : modeIIShearLoad uBar 0 = uBar := by
  simp [modeIIShearLoad_def]

@[simp]
theorem modeIIShearLoad_apply_one (uBar : ℝ) : modeIIShearLoad uBar 1 = 0 := by
  simp [modeIIShearLoad_def]

/-- Mixed-mode Dirichlet load `u = (uBar, vBar)` on `topLoadedBoundary` (Fig. 2(c)). -/
def mixedModeLoad (uBar vBar : ℝ) : Fin 2 → ℝ := ![uBar, vBar]

theorem mixedModeLoad_def (uBar vBar : ℝ) : mixedModeLoad uBar vBar = ![uBar, vBar] := by
  unfold mixedModeLoad; rfl

@[simp]
theorem mixedModeLoad_apply_zero (uBar vBar : ℝ) : mixedModeLoad uBar vBar 0 = uBar := by
  simp [mixedModeLoad_def]

@[simp]
theorem mixedModeLoad_apply_one (uBar vBar : ℝ) : mixedModeLoad uBar vBar 1 = vBar := by
  simp [mixedModeLoad_def]

/-- Exact linear superposition of Mode II shear and Mode I tensile Dirichlet boundary loads. -/
theorem mixedModeLoad_eq_add (uBar vBar : ℝ) :
    mixedModeLoad uBar vBar = modeIIShearLoad uBar + modeITensileLoad vBar := by
  ext i; fin_cases i <;> simp

theorem mixedModeLoad_zero_left (vBar : ℝ) :
    mixedModeLoad 0 vBar = modeITensileLoad vBar := by
  ext i; fin_cases i <;> simp

theorem mixedModeLoad_zero_right (uBar : ℝ) :
    mixedModeLoad uBar 0 = modeIIShearLoad uBar := by
  ext i; fin_cases i <;> simp

/-- Displacement jump `⟦u⟧(x) = u^+(x) - u^-(x)` across the crack interface `y = 0.5`. -/
def crackFaceJump (uPlus uMinus : ℝ → Fin 2 → ℝ) (x : ℝ) : Fin 2 → ℝ :=
  uPlus x - uMinus x

theorem crackFaceJump_def (uPlus uMinus : ℝ → Fin 2 → ℝ) (x : ℝ) :
    crackFaceJump uPlus uMinus x = uPlus x - uMinus x := by
  unfold crackFaceJump; rfl

@[simp]
theorem crackFaceJump_apply (uPlus uMinus : ℝ → Fin 2 → ℝ) (x : ℝ) (i : Fin 2) :
    crackFaceJump uPlus uMinus x i = uPlus x i - uMinus x i := by
  rw [crackFaceJump_def]; rfl

/-- Normal crack-opening jump `⟦u_y⟧(x) = u_y^+(x) - u_y^-(x)` (Mode I kinematics, Fig. 5(b)). -/
def modeIOpeningJump (uPlus uMinus : ℝ → Fin 2 → ℝ) (x : ℝ) : ℝ :=
  crackFaceJump uPlus uMinus x 1

theorem modeIOpeningJump_def (uPlus uMinus : ℝ → Fin 2 → ℝ) (x : ℝ) :
    modeIOpeningJump uPlus uMinus x = uPlus x 1 - uMinus x 1 := by
  unfold modeIOpeningJump; simp

/-- Tangential crack-sliding jump `⟦u_x⟧(x) = u_x^+(x) - u_x^-(x)`
(Mode II kinematics, Fig. 8(a)). -/
def modeIISlidingJump (uPlus uMinus : ℝ → Fin 2 → ℝ) (x : ℝ) : ℝ :=
  crackFaceJump uPlus uMinus x 0

theorem modeIISlidingJump_def (uPlus uMinus : ℝ → Fin 2 → ℝ) (x : ℝ) :
    modeIISlidingJump uPlus uMinus x = uPlus x 0 - uMinus x 0 := by
  unfold modeIISlidingJump; simp

/-- Orthogonal decomposition of the crack-face jump vector into Mode II sliding and Mode I
opening components (Figure 11). -/
theorem crackFaceJump_eq_modeI_add_modeII (uPlus uMinus : ℝ → Fin 2 → ℝ) (x : ℝ) :
    crackFaceJump uPlus uMinus x =
      modeIIShearLoad (modeIISlidingJump uPlus uMinus x) +
        modeITensileLoad (modeIOpeningJump uPlus uMinus x) := by
  ext i; fin_cases i <;> simp [modeIISlidingJump_def, modeIOpeningJump_def]

theorem crackFaceJump_pure_modeI {uPlus uMinus : ℝ → Fin 2 → ℝ} {x : ℝ}
    (hNoSlide : uPlus x 0 = uMinus x 0) :
    modeIISlidingJump uPlus uMinus x = 0 ∧
      crackFaceJump uPlus uMinus x = modeITensileLoad (modeIOpeningJump uPlus uMinus x) := by
  have h0 : modeIISlidingJump uPlus uMinus x = 0 := by
    rw [modeIISlidingJump_def, hNoSlide, sub_self]
  refine ⟨h0, ?_⟩
  ext i; fin_cases i <;> simp [hNoSlide, modeIOpeningJump_def]

theorem crackFaceJump_pure_modeII {uPlus uMinus : ℝ → Fin 2 → ℝ} {x : ℝ}
    (hNoOpen : uPlus x 1 = uMinus x 1) :
    modeIOpeningJump uPlus uMinus x = 0 ∧
      crackFaceJump uPlus uMinus x = modeIIShearLoad (modeIISlidingJump uPlus uMinus x) := by
  have h1 : modeIOpeningJump uPlus uMinus x = 0 := by
    rw [modeIOpeningJump_def, hNoOpen, sub_self]
  refine ⟨h1, ?_⟩
  ext i; fin_cases i <;> simp [hNoOpen, modeIISlidingJump_def]

/-- Signorini unilateral non-penetration condition `⟦u_y⟧(x) ≥ 0` on `[0.5, 1.0]` (Section 6). -/
def SatisfiesSignoriniNonPenetration (uPlus uMinus : ℝ → Fin 2 → ℝ) : Prop :=
  ∀ x ∈ Set.Icc (1 / 2 : ℝ) 1, 0 ≤ modeIOpeningJump uPlus uMinus x

theorem satisfiesSignoriniNonPenetration_iff (uPlus uMinus : ℝ → Fin 2 → ℝ) :
    SatisfiesSignoriniNonPenetration uPlus uMinus ↔
      ∀ x ∈ Set.Icc (1 / 2 : ℝ) 1, 0 ≤ modeIOpeningJump uPlus uMinus x := by
  unfold SatisfiesSignoriniNonPenetration; exact Iff.rfl

/-- Under compressive Mode I loading `vBar < 0` without Signorini contact constraints, the
unconstrained upper-flank translation `u^+(x) = (0, vBar / 2)`, `u^-(x) = (0, 0)` exhibits
strict crack-face interpenetration `⟦u_y⟧(x) < 0` along the entire crack `[0.5, 1.0]`
(Section 6, fourth bullet, line 847). -/
theorem interpenetration_under_compressive_affine_modeI {vBar : ℝ} (hv : vBar < 0) :
    let uPlus : ℝ → Fin 2 → ℝ := fun _ ↦ ![0, vBar / 2]
    let uMinus : ℝ → Fin 2 → ℝ := fun _ ↦ ![0, 0]
    (∀ x ∈ Set.Icc (1 / 2 : ℝ) 1, modeIOpeningJump uPlus uMinus x < 0) ∧
      ¬ SatisfiesSignoriniNonPenetration uPlus uMinus := by
  intro uPlus uMinus
  have hneg : ∀ x ∈ Set.Icc (1 / 2 : ℝ) 1, modeIOpeningJump uPlus uMinus x < 0 := by
    intro x _
    simp only [uPlus, uMinus, modeIOpeningJump_def, Matrix.cons_val_one, Matrix.cons_val_zero,
      sub_zero]
    linarith
  refine ⟨hneg, fun hSig ↦ ?_⟩
  have htip : (1 / 2 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  linarith [hneg (1 / 2) htip, hSig (1 / 2) htip]

end BenchmarkDomainAndLoadingModes

section BetaParametricSensitivity

/-- Exact deviation `h(ξ, β) - h(ξ, 0)` of the scalar volumetric stress response from the
linear elastic baseline `β = 0` (Sections 5.1-5.3). -/
theorem scalarVolumetricStress_sub_linear {E₁ E₂ dim β ξ : ℝ}
    (hBulk : E₁ + dim * E₂ ≠ 0) (hD : constitutiveDenom E₁ E₂ dim β ξ ≠ 0) :
    scalarVolumetricStress E₁ E₂ dim β ξ - scalarVolumetricStress E₁ E₂ dim 0 ξ =
      (-E₁ * E₂ * β * ξ ^ 2) / ((E₁ + dim * E₂) * constitutiveDenom E₁ E₂ dim β ξ) := by
  rw [scalarVolumetricStress_def, scalarVolumetricStress_def, constitutiveDenom_zero_beta,
    constitutiveDenom_def]
  have hD' : E₁ + dim * E₂ * (1 + β * ξ) ≠ 0 := by
    rw [← constitutiveDenom_def]; exact hD
  have hprod : (E₁ + dim * E₂) * (E₁ + dim * E₂ * (1 + β * ξ)) ≠ 0 :=
    mul_ne_zero hBulk hD'
  apply mul_right_cancel₀ hprod
  have h1 : -E₂ * ((ξ + β * ξ ^ 2) / (E₁ + dim * E₂ * (1 + β * ξ))) *
      ((E₁ + dim * E₂) * (E₁ + dim * E₂ * (1 + β * ξ))) =
      -E₂ * (ξ + β * ξ ^ 2) * (E₁ + dim * E₂) := by
    calc -E₂ * ((ξ + β * ξ ^ 2) / (E₁ + dim * E₂ * (1 + β * ξ))) *
          ((E₁ + dim * E₂) * (E₁ + dim * E₂ * (1 + β * ξ))) =
        -E₂ * (((ξ + β * ξ ^ 2) / (E₁ + dim * E₂ * (1 + β * ξ))) *
          (E₁ + dim * E₂ * (1 + β * ξ))) * (E₁ + dim * E₂) := by ring
      _ = -E₂ * (ξ + β * ξ ^ 2) * (E₁ + dim * E₂) := by
          rw [div_mul_cancel₀ _ hD']
  have h2 : -E₂ * ((ξ + 0 * ξ ^ 2) / (E₁ + dim * E₂)) *
      ((E₁ + dim * E₂) * (E₁ + dim * E₂ * (1 + β * ξ))) =
      -E₂ * ξ * (E₁ + dim * E₂ * (1 + β * ξ)) := by
    calc -E₂ * ((ξ + 0 * ξ ^ 2) / (E₁ + dim * E₂)) *
          ((E₁ + dim * E₂) * (E₁ + dim * E₂ * (1 + β * ξ))) =
        -E₂ * (((ξ + 0 * ξ ^ 2) / (E₁ + dim * E₂)) * (E₁ + dim * E₂)) *
          (E₁ + dim * E₂ * (1 + β * ξ)) := by ring
      _ = -E₂ * ξ * (E₁ + dim * E₂ * (1 + β * ξ)) := by
          rw [div_mul_cancel₀ _ hBulk]; ring
  rw [sub_mul, h1, h2, div_mul_cancel₀ _ hprod]
  ring

/-- Volumetric strain `ξ_stress(τ, β) = (E₁ + dim E₂) τ + dim E₂ β τ^2` induced by mean normal
stress `τ = tr(T)` in the reduced implicit constitutive law Eq. (11). -/
def volumetricStrainOfReducedTraceStress (E₁ E₂ dim β τ : ℝ) : ℝ :=
  (E₁ + dim * E₂) * τ + dim * E₂ * β * τ ^ 2

theorem volumetricStrainOfReducedTraceStress_def (E₁ E₂ dim β τ : ℝ) :
    volumetricStrainOfReducedTraceStress E₁ E₂ dim β τ =
      (E₁ + dim * E₂) * τ + dim * E₂ * β * τ ^ 2 := by
  unfold volumetricStrainOfReducedTraceStress; rfl

@[simp]
theorem volumetricStrainOfReducedTraceStress_zero_beta (E₁ E₂ dim τ : ℝ) :
    volumetricStrainOfReducedTraceStress E₁ E₂ dim 0 τ = (E₁ + dim * E₂) * τ := by
  simp [volumetricStrainOfReducedTraceStress_def]

theorem volumetricStrainOfReducedTraceStress_eq_mul_constitutiveDenom (E₁ E₂ dim β τ : ℝ) :
    volumetricStrainOfReducedTraceStress E₁ E₂ dim β τ =
      τ * constitutiveDenom E₁ E₂ dim β τ := by
  rw [volumetricStrainOfReducedTraceStress_def, constitutiveDenom_def]
  ring

theorem trace_of_reducedImplicitLaw {d : ℕ} {E₁ E₂ β : ℝ}
    {eps T : Matrix (Fin d) (Fin d) ℝ}
    (h : SatisfiesReducedImplicitLaw E₁ E₂ β eps T) :
    Matrix.trace eps = volumetricStrainOfReducedTraceStress E₁ E₂ (d : ℝ) β (Matrix.trace T) := by
  rw [satisfiesReducedImplicitLaw_iff] at h
  have htr := congrArg Matrix.trace h
  simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul] at htr
  rw [volumetricStrainOfReducedTraceStress_def]
  linarith

/-- Exact quadratic shift `ξ_stress(τ, β) - ξ_stress(τ, 0) = dim E₂ β τ^2`. -/
theorem volumetricStrainOfReducedTraceStress_sub_linear (E₁ E₂ dim β τ : ℝ) :
    volumetricStrainOfReducedTraceStress E₁ E₂ dim β τ -
      volumetricStrainOfReducedTraceStress E₁ E₂ dim 0 τ =
      dim * E₂ * β * τ ^ 2 := by
  rw [volumetricStrainOfReducedTraceStress_def, volumetricStrainOfReducedTraceStress_zero_beta]
  ring

/-- Strain amplification for `β < 0` (`E₂ < 0`, `dim > 0`): `ξ_stress(τ, β) > ξ_stress(τ, 0)`
for every nonzero trace stress `τ ≠ 0` (Sections 5.1-5.3). -/
theorem volumetricStrain_gt_linear_of_neg_beta {E₁ E₂ dim β τ : ℝ}
    (hE₂ : E₂ < 0) (hdim : 0 < dim) (hβ : β < 0) (hτ : τ ≠ 0) :
    volumetricStrainOfReducedTraceStress E₁ E₂ dim 0 τ <
      volumetricStrainOfReducedTraceStress E₁ E₂ dim β τ := by
  have hcoeff : 0 < dim * E₂ * β := mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hdim hE₂) hβ
  have hshift : 0 < dim * E₂ * β * τ ^ 2 := mul_pos hcoeff (sq_pos_of_ne_zero hτ)
  linarith [volumetricStrainOfReducedTraceStress_sub_linear E₁ E₂ dim β τ]

/-- Super-additive quadratic amplification of volumetric strain under mixed-mode loading
`τ_mixed = τ_I + τ_II` when `β < 0`, `E₂ < 0`, `dim > 0`, and `τ_I τ_II > 0` (Section 5.3). -/
theorem volumetricStrainOfReducedTraceStress_mixed_superadditive {E₁ E₂ dim β τI τII : ℝ}
    (hE₂ : E₂ < 0) (hdim : 0 < dim) (hβ : β < 0) (hprod : 0 < τI * τII) :
    (volumetricStrainOfReducedTraceStress E₁ E₂ dim β τI -
        volumetricStrainOfReducedTraceStress E₁ E₂ dim 0 τI) +
      (volumetricStrainOfReducedTraceStress E₁ E₂ dim β τII -
        volumetricStrainOfReducedTraceStress E₁ E₂ dim 0 τII) <
      volumetricStrainOfReducedTraceStress E₁ E₂ dim β (τI + τII) -
        volumetricStrainOfReducedTraceStress E₁ E₂ dim 0 (τI + τII) := by
  rw [volumetricStrainOfReducedTraceStress_sub_linear,
    volumetricStrainOfReducedTraceStress_sub_linear,
    volumetricStrainOfReducedTraceStress_sub_linear]
  have hcoeff : 0 < dim * E₂ * β := mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hdim hE₂) hβ
  have hdiff : dim * E₂ * β * (τI + τII) ^ 2 -
      (dim * E₂ * β * τI ^ 2 + dim * E₂ * β * τII ^ 2) =
      2 * (dim * E₂ * β) * (τI * τII) := by ring
  have hpos : 0 < 2 * (dim * E₂ * β) * (τI * τII) := by positivity
  linarith

/-- Compressive volumetric stress amplification for `β < 0` above the critical volumetric
strain: `h(ξ, β) < h(ξ, 0) < 0` for all `ξ_crit < ξ < 0` (Sections 5.1-5.3). -/
theorem scalarVolumetricStress_compressive_amplification_of_neg_beta {E₁ E₂ dim β ξ : ℝ}
    (hE₁ : 0 < E₁) (hE₂ : E₂ < 0) (hdim : 0 < dim) (hβ : β < 0)
    (hBulk : 0 < E₁ + dim * E₂) (hξ : criticalVolumetricStrain E₁ E₂ dim β < ξ)
    (hξ0 : ξ < 0) :
    scalarVolumetricStress E₁ E₂ dim β ξ < scalarVolumetricStress E₁ E₂ dim 0 ξ ∧
      scalarVolumetricStress E₁ E₂ dim 0 ξ < 0 := by
  have hDpos : 0 < constitutiveDenom E₁ E₂ dim β ξ :=
    constitutiveDenom_pos_of_gt_criticalVolumetricStrain hE₂ hdim hβ hξ
  refine ⟨?_, ?_⟩
  · rw [← sub_neg, scalarVolumetricStress_sub_linear (ne_of_gt hBulk) (ne_of_gt hDpos)]
    have hnum : -E₁ * E₂ * β * ξ ^ 2 < 0 := by
      have : -E₁ * E₂ * β * ξ ^ 2 = -(E₁ * (-E₂) * (-β) * ξ ^ 2) := by ring
      rw [this, neg_lt_zero]
      have h1 : 0 < -E₂ := neg_pos.mpr hE₂
      have h2 : 0 < -β := neg_pos.mpr hβ
      have h3 : 0 < ξ ^ 2 := sq_pos_of_ne_zero (ne_of_lt hξ0)
      positivity
    exact div_neg_of_neg_of_pos hnum (mul_pos hBulk hDpos)
  · rw [scalarVolumetricStress_def, constitutiveDenom_zero_beta]
    have hE₂pos : 0 < -E₂ := neg_pos.mpr hE₂
    have hnum : ξ + 0 * ξ ^ 2 < 0 := by linarith
    exact mul_neg_of_pos_of_neg hE₂pos (div_neg_of_neg_of_pos hnum hBulk)

private lemma scalarVolumetricStress_num_at_crit_ne_zero {E₁ E₂ dim β : ℝ}
    (hE₁ : 0 < E₁) (hE₂ : E₂ < 0) (hdim : 0 < dim) (hβ : β < 0)
    (hBulk : 0 < E₁ + dim * E₂) :
    -E₂ * (criticalVolumetricStrain E₁ E₂ dim β +
      β * (criticalVolumetricStrain E₁ E₂ dim β) ^ 2) ≠ 0 := by
  have hE₂ne : E₂ ≠ 0 := ne_of_lt hE₂
  have hdimne : dim ≠ 0 := ne_of_gt hdim
  have hcrit : criticalVolumetricStrain E₁ E₂ dim β < 0 :=
    criticalVolumetricStrain_neg hE₂ hdim hβ hBulk
  have h1b : 1 + β * criticalVolumetricStrain E₁ E₂ dim β = -E₁ / (dim * E₂) := by
    rw [criticalVolumetricStrain_def]
    field_simp [hdimne, hE₂ne, ne_of_lt hβ]
    ring
  have hfac : criticalVolumetricStrain E₁ E₂ dim β +
      β * (criticalVolumetricStrain E₁ E₂ dim β) ^ 2 =
      criticalVolumetricStrain E₁ E₂ dim β *
        (1 + β * criticalVolumetricStrain E₁ E₂ dim β) := by ring
  rw [hfac, h1b]
  refine mul_ne_zero (neg_ne_zero.mpr hE₂ne) (mul_ne_zero (ne_of_lt hcrit) ?_)
  exact div_ne_zero (neg_ne_zero.mpr (ne_of_gt hE₁)) (mul_ne_zero hdimne hE₂ne)

/-- Singularity blow-up `|h(ξ, β)| → +∞` as `ξ → (ξ_crit)^+` for `β < 0` (Remark 2 and
Sections 5.1-5.3). -/
theorem tendsto_abs_scalarVolumetricStress_nhdsGT_crit {E₁ E₂ dim β : ℝ}
    (hE₁ : 0 < E₁) (hE₂ : E₂ < 0) (hdim : 0 < dim) (hβ : β < 0)
    (hBulk : 0 < E₁ + dim * E₂) :
    Filter.Tendsto (fun ξ ↦ |scalarVolumetricStress E₁ E₂ dim β ξ|)
      (nhdsWithin (criticalVolumetricStrain E₁ E₂ dim β)
        (Set.Ioi (criticalVolumetricStrain E₁ E₂ dim β)))
      Filter.atTop := by
  let ξc := criticalVolumetricStrain E₁ E₂ dim β
  let c := dim * E₂ * β
  have hc : 0 < c := mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hdim hE₂) hβ
  have hnum0 : 0 < |-E₂ * (ξc + β * ξc ^ 2)| :=
    abs_pos.mpr (scalarVolumetricStress_num_at_crit_ne_zero hE₁ hE₂ hdim hβ hBulk)
  have hnumTendsto :
      Filter.Tendsto (fun ξ ↦ |-E₂ * (ξ + β * ξ ^ 2)|) (nhdsWithin ξc (Set.Ioi ξc))
        (nhds |-E₂ * (ξc + β * ξc ^ 2)|) := by
    have hcont : Continuous (fun ξ : ℝ ↦ |-E₂ * (ξ + β * ξ ^ 2)|) := by fun_prop
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hsubTendsto :
      Filter.Tendsto (fun ξ ↦ ξ - ξc) (nhdsWithin ξc (Set.Ioi ξc))
        (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun ξ : ℝ ↦ ξ - ξc) := by fun_prop
      have h0 : ξc - ξc = 0 := sub_self ξc
      simpa [h0] using (hcont.tendsto ξc).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ξ hξ
      exact sub_pos.mpr hξ
  have hinvSub :
      Filter.Tendsto (fun ξ ↦ (ξ - ξc)⁻¹) (nhdsWithin ξc (Set.Ioi ξc)) Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp hsubTendsto
  have hdenInv :
      Filter.Tendsto (fun ξ ↦ |constitutiveDenom E₁ E₂ dim β ξ|⁻¹)
        (nhdsWithin ξc (Set.Ioi ξc)) Filter.atTop := by
    refine (Filter.Tendsto.const_mul_atTop (inv_pos.mpr hc) hinvSub).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ξ hξ
    have hpos : 0 < ξ - ξc := sub_pos.mpr hξ
    rw [constitutiveDenom_eq_mul_sub (ne_of_gt hc), abs_mul, abs_of_pos hc,
      abs_of_pos hpos, mul_inv]
    simp only [c, ξc, mul_inv]
  have hprodTendsto :
      Filter.Tendsto (fun ξ ↦ |-E₂ * (ξ + β * ξ ^ 2)| * |constitutiveDenom E₁ E₂ dim β ξ|⁻¹)
        (nhdsWithin ξc (Set.Ioi ξc)) Filter.atTop :=
    Filter.Tendsto.pos_mul_atTop hnum0 hnumTendsto hdenInv
  have hrewrite :
      (fun ξ ↦ |scalarVolumetricStress E₁ E₂ dim β ξ|) =
        fun ξ ↦ |-E₂ * (ξ + β * ξ ^ 2)| * |constitutiveDenom E₁ E₂ dim β ξ|⁻¹ := by
    ext ξ
    rw [scalarVolumetricStress_def, abs_mul, abs_div, div_eq_mul_inv, ← mul_assoc, ← abs_mul]
  rw [hrewrite]
  exact hprodTendsto

/-- **Logarithmic strain-energy blow-up `W_vol(ξ) → +∞` as `ξ → (ξ_crit)^+` for `β < 0`**
(Sections 5.1-5.3, Figures 6, 9, 12): in the physical softening regime, the volumetric strain
energy potential diverges to `+∞` as dilatation approaches the critical threshold from above. -/
theorem tendsto_strainEnergyPotential_nhdsGT_crit {E₁ E₂ dim β : ℝ}
    (hE₁ : 0 < E₁) (hE₂ : E₂ < 0) (hdim : 0 < dim) (hβ : β < 0)
    (hBulk : 0 < E₁ + dim * E₂) :
    Filter.Tendsto (fun ξ ↦ strainEnergyPotential E₁ E₂ dim β ξ)
      (nhdsWithin (criticalVolumetricStrain E₁ E₂ dim β)
        (Set.Ioi (criticalVolumetricStrain E₁ E₂ dim β)))
      Filter.atTop := by
  let ξc := criticalVolumetricStrain E₁ E₂ dim β
  let c := dim * E₂ * β
  have hc : 0 < c := mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hdim hE₂) hβ
  have hK : 0 < E₁ * (E₁ + dim * E₂) / (dim ^ 3 * E₂ ^ 2 * β ^ 2) :=
    div_pos (mul_pos hE₁ hBulk)
      (mul_pos (mul_pos (pow_pos hdim 3) (sq_pos_of_ne_zero hE₂.ne)) (sq_pos_of_ne_zero hβ.ne))
  have hdenTendsto :
      Filter.Tendsto (fun ξ ↦ |constitutiveDenom E₁ E₂ dim β ξ|)
        (nhdsWithin ξc (Set.Ioi ξc)) (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun ξ : ℝ ↦ |constitutiveDenom E₁ E₂ dim β ξ|) := by
        have hfn : (fun ξ : ℝ ↦ |constitutiveDenom E₁ E₂ dim β ξ|) =
            fun ξ : ℝ ↦ |E₁ + dim * E₂ * (1 + β * ξ)| :=
          funext fun ξ ↦ congrArg abs (constitutiveDenom_def E₁ E₂ dim β ξ)
        rw [hfn]
        exact continuous_abs.comp (by fun_prop)
      have h0 : |constitutiveDenom E₁ E₂ dim β ξc| = 0 := by
        rw [constitutiveDenom_eq_mul_sub hc.ne', sub_self, mul_zero, abs_zero]
      simpa [h0] using (hcont.tendsto ξc).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ξ hξ
      exact abs_pos.mpr
        (constitutiveDenom_pos_of_gt_criticalVolumetricStrain hE₂ hdim hβ hξ).ne'
  have hnegLog :
      Filter.Tendsto (fun ξ ↦ -Real.log |constitutiveDenom E₁ E₂ dim β ξ|)
        (nhdsWithin ξc (Set.Ioi ξc)) Filter.atTop :=
    Filter.tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hdenTendsto)
  have hlogShift :
      Filter.Tendsto
        (fun ξ ↦ E₁ * (E₁ + dim * E₂) / (dim ^ 3 * E₂ ^ 2 * β ^ 2) *
          (-Real.log |constitutiveDenom E₁ E₂ dim β ξ| + Real.log |E₁ + dim * E₂|))
        (nhdsWithin ξc (Set.Ioi ξc)) Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hK (hnegLog.atTop_add tendsto_const_nhds)
  have hpoly :
      Filter.Tendsto (fun ξ : ℝ ↦ -(ξ ^ 2 / (2 * dim)) + E₁ / (dim ^ 2 * E₂ * β) * ξ)
        (nhdsWithin ξc (Set.Ioi ξc))
        (nhds (-(ξc ^ 2 / (2 * dim)) + E₁ / (dim ^ 2 * E₂ * β) * ξc)) :=
    ((by fun_prop : Continuous fun ξ : ℝ ↦
      -(ξ ^ 2 / (2 * dim)) + E₁ / (dim ^ 2 * E₂ * β) * ξ).tendsto ξc).mono_left
      nhdsWithin_le_nhds
  refine (hpoly.add_atTop hlogShift).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ξ _
  simp only [strainEnergyPotential_def, hβ.ne, ↓reduceIte]
  ring

/-- Screening / regularization of volumetric strain for `β > 0` in the tensile elliptic regime
`τ > 0`, `constitutiveDenom E₁ E₂ dim β τ > 0`: `0 < ξ_stress(τ, β) < ξ_stress(τ, 0)`
(Sections 5.1-5.3). -/
theorem volumetricStrain_screening_of_pos_beta {E₁ E₂ dim β τ : ℝ}
    (hE₂ : E₂ < 0) (hdim : 0 < dim) (hβ : 0 < β) (hτ : 0 < τ)
    (hD : 0 < constitutiveDenom E₁ E₂ dim β τ) :
    0 < volumetricStrainOfReducedTraceStress E₁ E₂ dim β τ ∧
      volumetricStrainOfReducedTraceStress E₁ E₂ dim β τ <
        volumetricStrainOfReducedTraceStress E₁ E₂ dim 0 τ := by
  refine ⟨?_, ?_⟩
  · rw [volumetricStrainOfReducedTraceStress_eq_mul_constitutiveDenom]
    exact mul_pos hτ hD
  · have hcoeff : dim * E₂ * β < 0 := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hdim hE₂) hβ
    have hshift : dim * E₂ * β * τ ^ 2 < 0 :=
      mul_neg_of_neg_of_pos hcoeff (sq_pos_of_ne_zero (ne_of_gt hτ))
    linarith [volumetricStrainOfReducedTraceStress_sub_linear E₁ E₂ dim β τ]

/-- Screening / regularization of scalar volumetric stress for `β > 0` in the compressive
regularization regime `-1 / β < ξ < 0`: `h(ξ, 0) < h(ξ, β) < 0` (Sections 5.1-5.3). -/
theorem scalarVolumetricStress_screening_of_pos_beta {E₁ E₂ dim β ξ : ℝ}
    (hE₁ : 0 < E₁) (hE₂ : E₂ < 0) (hdim : 0 < dim) (hβ : 0 < β)
    (hBulk : 0 < E₁ + dim * E₂) (hξ_low : -(1 / β) < ξ) (hξ_high : ξ < 0) :
    scalarVolumetricStress E₁ E₂ dim 0 ξ < scalarVolumetricStress E₁ E₂ dim β ξ ∧
      scalarVolumetricStress E₁ E₂ dim β ξ < 0 := by
  have hβξ : -1 < β * ξ := by
    have hlow' : -1 / β < ξ := by
      have : -1 / β = -(1 / β) := neg_div β 1
      linarith
    have h1 : -1 < ξ * β := (div_lt_iff₀ hβ).mp hlow'
    linarith
  have hD : 0 < constitutiveDenom E₁ E₂ dim β ξ := by
    rw [constitutiveDenom_def]
    have hcoeff : dim * E₂ * β < 0 := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hdim hE₂) hβ
    have hterm : 0 < dim * E₂ * β * ξ := mul_pos_of_neg_of_neg hcoeff hξ_high
    have hexp : E₁ + dim * E₂ * (1 + β * ξ) = (E₁ + dim * E₂) + dim * E₂ * β * ξ := by ring
    linarith
  refine ⟨?_, ?_⟩
  · rw [← sub_pos, scalarVolumetricStress_sub_linear (ne_of_gt hBulk) (ne_of_gt hD)]
    have hnum : 0 < -E₁ * E₂ * β * ξ ^ 2 := by
      have : -E₁ * E₂ * β * ξ ^ 2 = E₁ * (-E₂) * β * ξ ^ 2 := by ring
      rw [this]
      have hE₂pos : 0 < -E₂ := neg_pos.mpr hE₂
      have hξsq : 0 < ξ ^ 2 := sq_pos_of_ne_zero (ne_of_lt hξ_high)
      positivity
    exact div_pos hnum (mul_pos hBulk hD)
  · rw [scalarVolumetricStress_def]
    have hE₂pos : 0 < -E₂ := neg_pos.mpr hE₂
    have hfac : ξ + β * ξ ^ 2 = ξ * (1 + β * ξ) := by ring
    have hnum : ξ + β * ξ ^ 2 < 0 := by
      rw [hfac]
      exact mul_neg_of_neg_of_pos hξ_high (by linarith)
    exact mul_neg_of_pos_of_neg hE₂pos (div_neg_of_neg_of_pos hnum hD)

/-- Tensile volumetric strain screening corollary on `0 < τ < 1 / β` when `E₁ + 2 dim E₂ > 0`. -/
theorem volumetricStrain_screening_on_unit_beta_interval {E₁ E₂ dim β τ : ℝ}
    (hE₂ : E₂ < 0) (hdim : 0 < dim) (hβ : 0 < β)
    (hBulk2 : 0 < E₁ + 2 * dim * E₂) (hτ0 : 0 < τ) (hτ1 : τ < 1 / β) :
    0 < volumetricStrainOfReducedTraceStress E₁ E₂ dim β τ ∧
      volumetricStrainOfReducedTraceStress E₁ E₂ dim β τ <
        volumetricStrainOfReducedTraceStress E₁ E₂ dim 0 τ := by
  have hβτ : β * τ < 1 := (lt_div_iff₀' hβ).mp hτ1
  have hD : 0 < constitutiveDenom E₁ E₂ dim β τ := by
    rw [constitutiveDenom_def]
    have hneg : dim * E₂ < 0 := mul_neg_of_pos_of_neg hdim hE₂
    nlinarith
  exact volumetricStrain_screening_of_pos_beta hE₂ hdim hβ hτ0 hD

/-- Orthogonal trace-free pure-shear additivity of `strainEnergyDensity`: when a trace-free shear
strain `epsShear` (`tr epsShear = 0`) is Frobenius-orthogonal to `epsDil`, the hyperelastic strain
energy is additive (`W(epsDil + epsShear) = W(epsDil) + W(epsShear)`), demonstrating that Mode II
sensitivity to `β` arises specifically through crack-tip dilatation `tr ε ≠ 0` (Section 5.2). -/
theorem strainEnergyDensity_orthogonal_shear_add {d : ℕ} (E₁ E₂ β : ℝ)
    {epsDil epsShear : Matrix (Fin d) (Fin d) ℝ}
    (htr : Matrix.trace epsShear = 0) (horth : frobeniusInner epsDil epsShear = 0) :
    strainEnergyDensity E₁ E₂ β (epsDil + epsShear) =
      strainEnergyDensity E₁ E₂ β epsDil + strainEnergyDensity E₁ E₂ β epsShear := by
  rw [strainEnergyDensity_def, strainEnergyDensity_def, strainEnergyDensity_def,
    frobeniusNormSq_add, horth, Matrix.trace_add, htr, add_zero, strainEnergyPotential_zero]
  ring

/-- Quadratic strain-energy parallelogram law in linear elasticity (`β = 0`). -/
theorem strainEnergyDensity_parallelogram_zero_beta {d : ℕ} (E₁ E₂ : ℝ)
    (eps₁ eps₂ : Matrix (Fin d) (Fin d) ℝ) :
    strainEnergyDensity E₁ E₂ 0 (eps₁ + eps₂) + strainEnergyDensity E₁ E₂ 0 (eps₁ - eps₂) =
      2 * strainEnergyDensity E₁ E₂ 0 eps₁ + 2 * strainEnergyDensity E₁ E₂ 0 eps₂ := by
  have hsub : eps₁ - eps₂ = eps₁ + (-1 : ℝ) • eps₂ := by ext i j; simp [sub_eq_add_neg]
  rw [hsub, strainEnergyDensity_def, strainEnergyDensity_def, strainEnergyDensity_def,
    strainEnergyDensity_def, frobeniusNormSq_add, frobeniusNormSq_add,
    frobeniusInner_smul_right, frobeniusNormSq_def ((-1 : ℝ) • eps₂),
    frobeniusInner_smul_left, frobeniusInner_smul_right, ← frobeniusNormSq_def,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    strainEnergyPotential_def, strainEnergyPotential_def,
    strainEnergyPotential_def, strainEnergyPotential_def]
  simp only [↓reduceIte]
  ring

/-- **Failure of linear-elastic quadratic strain-energy superposition for `β ≠ 0`** (Section 5.3):
for `d = 2, E₁ = 5/4, E₂ = -1/4, β = -1` and dilatational strain `eps = (1/4) I` (`tr eps = 1/2`),
`W(eps + eps) + W(eps - eps) ≠ 4 W(eps)`. -/
theorem strainEnergyDensity_not_parallelogram_nonlinear :
    let eps : Matrix (Fin 2) (Fin 2) ℝ := (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    strainEnergyDensity (5 / 4) (-(1 / 4)) (-1) (eps + eps) +
        strainEnergyDensity (5 / 4) (-(1 / 4)) (-1) (eps - eps) ≠
      2 * strainEnergyDensity (5 / 4) (-(1 / 4)) (-1) eps +
        2 * strainEnergyDensity (5 / 4) (-(1 / 4)) (-1) eps := by
  intro eps hpar
  have htr : Matrix.trace eps = 1 / 2 := by simp [eps]; norm_num
  have htr2 : Matrix.trace (eps + eps) = 1 := by rw [Matrix.trace_add, htr]; norm_num
  have hfn : frobeniusNormSq eps = 1 / 8 := by
    simp only [eps, frobeniusNormSq_def, frobeniusInner_smul_left, frobeniusInner_smul_right,
      frobeniusInner_one_left, Matrix.trace_one, Fintype.card_fin]
    norm_num
  have hfn2 : frobeniusNormSq (eps + eps) = 1 / 2 := by
    rw [frobeniusNormSq_add, hfn, ← frobeniusNormSq_def, hfn]; norm_num
  have hne : (-1 : ℝ) ≠ 0 := by norm_num
  rw [sub_self, strainEnergyDensity_zero, add_zero, strainEnergyDensity_def,
    strainEnergyDensity_def, hfn2, hfn, htr2, htr, strainEnergyPotential_def,
    strainEnergyPotential_def] at hpar
  simp only [hne, ↓reduceIte, constitutiveDenom_def] at hpar
  norm_num at hpar
  have hlog_eq : Real.log (5 / 4 : ℝ) + 3 * Real.log (3 / 4 : ℝ) = -(2 / 3) := by linarith
  have hcomb : Real.log (256 / 135 : ℝ) = 2 / 3 := by
    have hprod : (256 / 135 : ℝ) * ((5 / 4 : ℝ) * (3 / 4 : ℝ) ^ 3) = 1 := by norm_num
    have hsum0 := congrArg Real.log hprod
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_one] at hsum0
    push_cast at hsum0
    linarith
  have hexp2 : Real.exp 2 = (256 / 135 : ℝ) ^ 3 := by
    have h3 : (2 : ℝ) = (3 : ℕ) * (2 / 3 : ℝ) := by norm_num
    rw [h3, Real.exp_nat_mul, ← hcomb, Real.exp_log (by norm_num)]
  have he16 : (17 / 16 : ℝ) ≤ Real.exp (1 / 16 : ℝ) := by
    linarith [Real.add_one_le_exp (1 / 16 : ℝ)]
  have he32 : (17 / 16 : ℝ) ^ 32 ≤ Real.exp 2 := by
    calc (17 / 16 : ℝ) ^ 32 ≤ (Real.exp (1 / 16 : ℝ)) ^ 32 :=
          pow_le_pow_left₀ (by norm_num) he16 32
      _ = Real.exp ((32 : ℕ) * (1 / 16 : ℝ)) := (Real.exp_nat_mul _ 32).symm
      _ = Real.exp 2 := by congr 1; norm_num
  have hgt : (256 / 135 : ℝ) ^ 3 < (17 / 16 : ℝ) ^ 32 := by norm_num
  linarith

end BetaParametricSensitivity

end Papers.arxiv_2512_21443
