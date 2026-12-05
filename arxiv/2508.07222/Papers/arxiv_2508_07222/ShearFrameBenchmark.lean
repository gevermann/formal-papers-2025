module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mordechay Buzaglo, Nicolò Pollini,
   "First-order equivalent static loads for dynamic response structural optimization",
   arXiv:2508.07222v1, https://arxiv.org/abs/2508.07222v1, DOI:
   https://doi.org/10.1016/j.compstruc.2025.108071. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07222.DirectSensitivity
public import Papers.arxiv_2508_07222.Optimality
public import Papers.arxiv_2508_07222.ShearFrame

/-!
# Section 5.2 Two-Story Seismic Shear Frame Benchmark and F-ESL Optimality

Formalization under standard Lean axioms of the two-story seismic shear frame dynamic response
optimization program $(\mathcal{P}^2_D)$ and its first-order equivalent static loads (F-ESL)
static sub-program $(\mathcal{P}^2_{S,W})$ from Section 5.2 of Mordechay Buzaglo and Nicolò Pollini,
*First-order equivalent static loads for dynamic response structural optimization*
(`arXiv:2508.07222v1`, `manuscript.tex`).

## Main declarations

- **Active-constraint smoothness (`|φ z| / M - 1`)**: `continuousAt_abs_div_sub_one`,
  `contDiffAt_abs_div_sub_one`, `hasFDerivAt_abs_div_sub_one`,
  `differentiableAt_abs_div_sub_one`, `fderiv_abs_div_sub_one`.
- **Section 5.2 two-story seismic shear frame ($(\mathcal{P}^2_D)$ and $(\mathcal{P}^2_{S,W})$)**:
  `shearNewmarkDispl`, `shearNewmarkDispl_def`, `shearNewmarkVel`, `shearNewmarkVel_def`,
  `shearNewmarkAccel`, `shearNewmarkAccel_def`, `isDynamicEquilibrium_shearNewmark_succ`,
  `contDiffAt_shearNewmarkDispl`, `differentiableAt_shearNewmarkDispl`,
  `fderiv_shearNewmarkDispl_eq_directSens`, `shearDynProgram`, `shearDynProgram_def`,
  `shearFeslProgram`, `shearFeslProgram_def`, `shearDefaultDynProgram`,
  `shearDefaultDynProgram_def`, `shearDefaultFeslProgram`, `shearDefaultFeslProgram_def`,
  `shearDriftCon_card_eq`, `shearDefaultDynProgram_ineq_card_eq`,
  `shearFeslProgram_isKKTPoint_iff`, `shearFeslProgram_hasLICQ_iff`,
  `existsUnique_shearDynKKT_of_isLocalMinOn_fesl`, `shearDefaultFeslProgram_isKKTPoint_iff`,
  `shearDefaultFeslProgram_hasLICQ_iff`, `existsUnique_shearDefaultDynKKT_of_isLocalMinOn_fesl`,
  `shearDefault_exists_nonzero_ag_feasible_hasLICQ`,
  `shearDefault_exists_nonzero_ag_localMin_feasible_hasLICQ`.

## Source correspondence

Anchored to `manuscript.tex` (`arXiv:2508.07222v1`), Section 5.2
(`\label{subsec:secondex}`,
`1001` time steps and `2002` drift constraints at `n_t = 1000`, line 692).
-/

public section

namespace Papers.arxiv_2508_07222

open Optimization Filter Matrix Set
open scoped Topology BigOperators ContDiff

/-! ### 1. Active-Constraint Smoothness Calculus for `|φ(z)| / M - 1 ≤ 0` -/

section AbsDivCalculus

/-- Continuity of the normalized absolute-value constraint `w ↦ |φ w| / M - 1` at `z`. -/
theorem continuousAt_abs_div_sub_one {E : Type*} [TopologicalSpace E] {φ : E → ℝ} {z : E}
    (M : ℝ) (hφ : ContinuousAt φ z) :
    ContinuousAt (fun w ↦ |φ w| / M - 1) z :=
  ((hφ.abs).div_const M).sub continuousAt_const

private lemma abs_div_sub_one_eventuallyEq {E : Type*} [TopologicalSpace E] {φ : E → ℝ} {M : ℝ}
    {z : E} (hM : 0 < M) (hact : |φ z| / M - 1 = 0) (hφ : ContinuousAt φ z) :
    (fun w ↦ |φ w| / M - 1) =ᶠ[𝓝 z]
      fun w ↦ (if 0 < φ z then 1 / M else -(1 / M)) * φ w - 1 := by
  have habs : |φ z| = M := by
    have hdiv : |φ z| / M = 1 := sub_eq_zero.mp hact
    rw [← one_mul M, ← hdiv, div_mul_cancel₀ _ hM.ne']
  have hne : φ z ≠ 0 := abs_ne_zero.mp (habs.symm ▸ hM.ne')
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hnot : ¬ 0 < φ z := not_lt.mpr hneg.le
    filter_upwards [hφ.eventually (Iio_mem_nhds hneg)] with w hw
    simp [hnot, abs_of_neg hw, div_eq_mul_inv, mul_comm]
  · filter_upwards [hφ.eventually (Ioi_mem_nhds hpos)] with w hw
    simp [hpos, abs_of_pos hw, div_eq_mul_inv, mul_comm]

/-- Local $C^r$ regularity of `w ↦ |φ w| / M - 1` at an active point `|φ z| / M - 1 = 0` when
`0 < M` and `φ` is $C^r$ at `z`. -/
theorem contDiffAt_abs_div_sub_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : WithTop ℕ∞} {φ : E → ℝ} {M : ℝ} {z : E} (hM : 0 < M) (hact : |φ z| / M - 1 = 0)
    (hφ : ContDiffAt ℝ r φ z) :
    ContDiffAt ℝ r (fun w ↦ |φ w| / M - 1) z :=
  ((contDiffAt_const.mul hφ).sub contDiffAt_const).congr_of_eventuallyEq
    (abs_div_sub_one_eventuallyEq hM hact hφ.continuousAt)

/-- Fréchet derivative rule (`HasFDerivAt`) for `w ↦ |φ w| / M - 1` at an active point
`|φ z| / M - 1 = 0` when `0 < M`. -/
theorem hasFDerivAt_abs_div_sub_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {φ' : StrongDual ℝ E} {M : ℝ} {z : E} (hM : 0 < M)
    (hact : |φ z| / M - 1 = 0) (hφ : HasFDerivAt φ φ' z) :
    HasFDerivAt (fun w ↦ |φ w| / M - 1)
      ((if 0 < φ z then 1 / M else -(1 / M)) • φ') z :=
  ((hφ.const_mul _).sub_const 1).congr_of_eventuallyEq
    (abs_div_sub_one_eventuallyEq hM hact hφ.continuousAt)

/-- Fréchet differentiability of `w ↦ |φ w| / M - 1` at an active point `|φ z| / M - 1 = 0`
when `0 < M`. -/
theorem differentiableAt_abs_div_sub_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {M : ℝ} {z : E} (hM : 0 < M) (hact : |φ z| / M - 1 = 0)
    (hφ : DifferentiableAt ℝ φ z) :
    DifferentiableAt ℝ (fun w ↦ |φ w| / M - 1) z :=
  (hasFDerivAt_abs_div_sub_one hM hact hφ.hasFDerivAt).differentiableAt

/-- Explicit `fderiv` of `w ↦ |φ w| / M - 1` at an active point `|φ z| / M - 1 = 0` when
`0 < M`. -/
theorem fderiv_abs_div_sub_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {M : ℝ} {z : E} (hM : 0 < M) (hact : |φ z| / M - 1 = 0)
    (hφ : DifferentiableAt ℝ φ z) :
    fderiv ℝ (fun w ↦ |φ w| / M - 1) z =
      (if 0 < φ z then 1 / M else -(1 / M)) • fderiv ℝ φ z :=
  (hasFDerivAt_abs_div_sub_one hM hact hφ.hasFDerivAt).fderiv

end AbsDivCalculus

/-! ### 2. Shared Rollout & Box-Constraint LICQ Helpers -/

section SharedHelpers

private lemma newmarkRollout_eq_of_pointwise {E F ν : Type*} [Fintype ν] [DecidableEq ν]
    (scheme : GeneralizedAlphaScheme ℝ) (M C K : E → Matrix ν ν ℝ) (p : ℕ → E → (ν → ℝ))
    (a₀ : E → (ν → ℝ)) (x : E) (M' C' K' : F → Matrix ν ν ℝ) (p' : ℕ → F → (ν → ℝ))
    (a₀' : F → (ν → ℝ)) (y : F) (hM : M x = M' y) (hC : C x = C' y) (hK : K x = K' y)
    (hp : ∀ m, p m x = p' m y) (ha₀ : a₀ x = a₀' y) (k : ℕ) :
    newmarkRollout scheme M C K p a₀ k x = newmarkRollout scheme M' C' K' p' a₀' k y := by
  induction k with
  | zero => simp [ha₀]
  | succ k ih =>
    simp only [newmarkRollout_succ, newmarkStep_def, ih, hM, hC, hK, hp]

private lemma newmarkDispl_eq_of_pointwise {E F ν : Type*} [Fintype ν] [DecidableEq ν]
    (scheme : GeneralizedAlphaScheme ℝ) (M C K : E → Matrix ν ν ℝ) (p : ℕ → E → (ν → ℝ))
    (a₀ : E → (ν → ℝ)) (x : E) (M' C' K' : F → Matrix ν ν ℝ) (p' : ℕ → F → (ν → ℝ))
    (a₀' : F → (ν → ℝ)) (y : F) (hM : M x = M' y) (hC : C x = C' y) (hK : K x = K' y)
    (hp : ∀ m, p m x = p' m y) (ha₀ : a₀ x = a₀' y) (k : ℕ) :
    newmarkDispl scheme M C K p a₀ k x = newmarkDispl scheme M' C' K' p' a₀' k y := by
  rw [newmarkDispl_def, newmarkDispl_def]
  exact congrArg Prod.fst
    (newmarkRollout_eq_of_pointwise scheme M C K p a₀ x M' C' K' p' a₀' y hM hC hK hp ha₀ k)

private lemma newmarkDispl_zero_of_zero_load {E ν : Type*} [Fintype ν] [DecidableEq ν]
    (scheme : GeneralizedAlphaScheme ℝ) (M C K : E → Matrix ν ν ℝ) (p : ℕ → E → (ν → ℝ))
    (a₀ : E → (ν → ℝ)) (x : E) (hp : ∀ m, p m x = 0) (ha₀ : a₀ x = 0) (k : ℕ) :
    newmarkDispl scheme M C K p a₀ k x = 0 := by
  have hroll : ∀ m, newmarkRollout scheme M C K p a₀ m x = (0, 0, 0) := by
    intro m
    induction m with
    | zero => simp [ha₀]
    | succ m ih =>
      simp [newmarkRollout_succ, newmarkStep_def, ih, hp,
        GeneralizedAlphaScheme.displPred_apply, GeneralizedAlphaScheme.velPred_apply,
        GeneralizedAlphaScheme.displUpdate_apply, GeneralizedAlphaScheme.velUpdate_apply]
  rw [newmarkDispl_def]
  exact congrArg Prod.fst (hroll k)

private lemma newmarkDispl_zero_and_continuousAt {ν : Type*} [Fintype ν] [DecidableEq ν]
    {dt : ℝ} (hdt : 0 < dt) {M₀ C₀ K₀ : Matrix ν ν ℝ} (hM : M₀.PosDef) (hC : C₀.PosSemidef)
    (hK : K₀.PosSemidef) (p : ℕ → ℝ → (ν → ℝ)) (hp₀ : ∀ m, p m 0 = 0)
    (hp_cd : ∀ m, ContDiffAt ℝ ⊤ (p m) 0) (k : ℕ) :
    newmarkDispl (averageAccelerationScheme dt) (fun _ ↦ M₀) (fun _ ↦ C₀) (fun _ ↦ K₀) p 0 k 0 =
        0 ∧
      ContinuousAt (newmarkDispl (averageAccelerationScheme dt) (fun _ ↦ M₀) (fun _ ↦ C₀)
        (fun _ ↦ K₀) p 0 k) 0 := by
  have hunit := (averageAccelerationScheme dt).isUnit_accelEffectiveMatrix
    (GeneralizedAlphaScheme.isAdmissible_averageAccelerationScheme hdt) hM hC hK
  exact ⟨newmarkDispl_zero_of_zero_load _ _ _ _ p 0 0 hp₀ rfl k,
    (contDiffAt_newmarkRollout (averageAccelerationScheme dt) (M := fun _ ↦ M₀)
      (C := fun _ ↦ C₀) (K := fun _ ↦ K₀) (p := p) (a₀ := 0)
      ((isMatrixContDiffAt_iff _ _ _).2 fun _ _ ↦ contDiffAt_const)
      ((isMatrixContDiffAt_iff _ _ _).2 fun _ _ ↦ contDiffAt_const)
      ((isMatrixContDiffAt_iff _ _ _).2 fun _ _ ↦ contDiffAt_const) hp_cd contDiffAt_const
      hunit k).1.continuousAt⟩

private lemma hasLICQ_responseProgram_of_strict_ineq {ι κ ν μIneq : Type*} [Fintype ι]
    (xMin xMax : ι → ℝ) (fc : EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (g : μIneq → EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (resp : κ → EuclideanSpace ℝ ι → (ν → ℝ)) {x : EuclideanSpace ℝ ι}
    (hg : ∀ m, g m x (fun k ↦ resp k x) < 0)
    (hbox : ∀ i, xMin i < x i ∨ x i < xMax i) :
    (responseProgram xMin xMax fc g resp).HasLICQ x := by
  classical
  let P := responseProgram xMin xMax fc g resp
  have hnot_inl : ∀ m, P.ineqCon (Sum.inl m) x ≠ 0 := fun m h ↦ by
    have hm : g m x (fun k ↦ resp k x) = 0 :=
      neg_eq_zero.mp (by simpa [P] using h)
    exact (hg m).ne hm
  have hnot_both : ∀ i,
      ¬ (P.ineqCon (Sum.inr (Sum.inl i)) x = 0 ∧
        P.ineqCon (Sum.inr (Sum.inr i)) x = 0) := by
    rintro i ⟨h1, h2⟩
    simp only [P, responseProgram_ineqCon_lower, responseProgram_ineqCon_upper,
      sub_eq_zero] at h1 h2
    rcases hbox i with h | h <;> linarith
  let toBox : Empty ⊕ {j : μIneq ⊕ (ι ⊕ ι) // P.ineqCon j x = 0} → ι := fun s ↦
    match s with
    | Sum.inl i => isEmptyElim i
    | Sum.inr ⟨Sum.inl m, hm⟩ => absurd hm (hnot_inl m)
    | Sum.inr ⟨Sum.inr (Sum.inl i), _⟩ => i
    | Sum.inr ⟨Sum.inr (Sum.inr i), _⟩ => i
  have hinj : Function.Injective toBox := by
    rintro (i | ⟨m | (i | i), hm⟩) (j | ⟨m' | (j | j), hm'⟩) heq
    all_goals first
      | exact isEmptyElim i | exact isEmptyElim j
      | exact absurd hm (hnot_inl m) | exact absurd hm' (hnot_inl m')
      | (subst heq; first | rfl | exact absurd ⟨hm, hm'⟩ (hnot_both _) |
          exact absurd ⟨hm', hm⟩ (hnot_both _))
  let ε : ι → ℝ := fun i ↦ if xMin i < x i then -1 else 1
  have hε_ne : ∀ i, ε i ≠ 0 := fun i ↦ by dsimp only [ε]; split_ifs <;> norm_num
  have hbasis : LinearIndependent ℝ
      (fun i : ι ↦
        ε i • (EuclideanSpace.proj (𝕜 := ℝ) i : StrongDual ℝ (EuclideanSpace ℝ ι))) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have hk := congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ ι) ↦
      L (EuclideanSpace.single k 1)) hc
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      PiLp.proj_apply, EuclideanSpace.single, PiLp.single_apply, zero_apply] at hk
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hk
    exact (mul_eq_zero.mp hk).resolve_right (hε_ne k)
  have hcomp : Sum.elim (fun i : Empty ↦ fderiv ℝ (P.eqCon i) x)
      (fun j : {j : μIneq ⊕ (ι ⊕ ι) // P.ineqCon j x = 0} ↦ fderiv ℝ (P.ineqCon j.1) x) =
      (fun i : ι ↦
        ε i • (EuclideanSpace.proj (𝕜 := ℝ) i : StrongDual ℝ (EuclideanSpace ℝ ι))) ∘
        toBox := by
    funext s
    rcases s with i | ⟨m | (i | i), hm⟩
    · exact isEmptyElim i
    · exact absurd hm (hnot_inl m)
    · simp only [P, responseProgram_ineqCon_lower, sub_eq_zero] at hm
      have hε : ε i = 1 := ite_eq_right_iff.mpr (fun h ↦ by linarith)
      have heq : P.ineqCon (Sum.inr (Sum.inl i)) =
          fun y : EuclideanSpace ℝ ι ↦ (EuclideanSpace.proj (𝕜 := ℝ) i) y - xMin i :=
        funext fun y ↦ responseProgram_ineqCon_lower xMin xMax fc g resp i y
      dsimp only [Function.comp_def, toBox]
      rw [Sum.elim_inr, heq,
        ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.sub_const (xMin i)).fderiv, hε, one_smul]
    · simp only [P, responseProgram_ineqCon_upper, sub_eq_zero] at hm
      have hlt : xMin i < x i := (hbox i).resolve_right (by linarith)
      have hε : ε i = -1 := ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)
      have heq : P.ineqCon (Sum.inr (Sum.inr i)) =
          fun y : EuclideanSpace ℝ ι ↦ xMax i - (EuclideanSpace.proj (𝕜 := ℝ) i) y :=
        funext fun y ↦ responseProgram_ineqCon_upper xMin xMax fc g resp i y
      dsimp only [Function.comp_def, toBox]
      rw [Sum.elim_inr, heq,
        ((hasFDerivAt_const (xMax i) x).fun_sub
          (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt).fderiv, zero_sub, hε, neg_one_smul]
  rw [NonlinearProgram.hasLICQ_iff, hcomp]
  exact hbasis.comp toBox hinj

end SharedHelpers

/-! ### 3. Section 5.2 Shear Frame Programs $(\mathcal{P}^2_D)$ and $(\mathcal{P}^2_{S,W})$ -/

section ShearFrameBenchmarks

/-- Newmark-$\beta$ (`averageAccelerationScheme dt`) displacement trajectory $\mathbf{u}_k$ for the
two-story seismic shear frame of Section 5.2. -/
noncomputable def shearNewmarkDispl (m₁ m₂ E₁ E₂ L₁ L₂ ξ dt : ℝ) (ag : ℕ → ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ :=
  newmarkDispl (averageAccelerationScheme dt) (fun _ ↦ shearMassMatrix m₁ m₂)
    (shearDampingMatrix m₁ m₂ E₁ E₂ L₁ L₂ ξ) (shearStiffnessMatrix E₁ E₂ L₁ L₂)
    (fun m _ ↦ seismicLoad m₁ m₂ (ag m))
    (fun _ ↦ (shearMassMatrix m₁ m₂)⁻¹ *ᵥ seismicLoad m₁ m₂ (ag 0)) k x

/-- Definitional unfolding of `shearNewmarkDispl`. -/
theorem shearNewmarkDispl_def (m₁ m₂ E₁ E₂ L₁ L₂ ξ dt : ℝ) (ag : ℕ → ℝ) :
    shearNewmarkDispl m₁ m₂ E₁ E₂ L₁ L₂ ξ dt ag = fun k x ↦
      newmarkDispl (averageAccelerationScheme dt) (fun _ ↦ shearMassMatrix m₁ m₂)
        (shearDampingMatrix m₁ m₂ E₁ E₂ L₁ L₂ ξ) (shearStiffnessMatrix E₁ E₂ L₁ L₂)
        (fun m _ ↦ seismicLoad m₁ m₂ (ag m))
        (fun _ ↦ (shearMassMatrix m₁ m₂)⁻¹ *ᵥ seismicLoad m₁ m₂ (ag 0)) k x := by
  unfold shearNewmarkDispl; rfl

/-- Newmark-$\beta$ (`averageAccelerationScheme dt`) velocity trajectory $\dot{\mathbf{u}}_k$. -/
noncomputable def shearNewmarkVel (m₁ m₂ E₁ E₂ L₁ L₂ ξ dt : ℝ) (ag : ℕ → ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ :=
  newmarkVel (averageAccelerationScheme dt) (fun _ ↦ shearMassMatrix m₁ m₂)
    (shearDampingMatrix m₁ m₂ E₁ E₂ L₁ L₂ ξ) (shearStiffnessMatrix E₁ E₂ L₁ L₂)
    (fun m _ ↦ seismicLoad m₁ m₂ (ag m))
    (fun _ ↦ (shearMassMatrix m₁ m₂)⁻¹ *ᵥ seismicLoad m₁ m₂ (ag 0)) k x

/-- Definitional unfolding of `shearNewmarkVel`. -/
theorem shearNewmarkVel_def (m₁ m₂ E₁ E₂ L₁ L₂ ξ dt : ℝ) (ag : ℕ → ℝ) :
    shearNewmarkVel m₁ m₂ E₁ E₂ L₁ L₂ ξ dt ag = fun k x ↦
      newmarkVel (averageAccelerationScheme dt) (fun _ ↦ shearMassMatrix m₁ m₂)
        (shearDampingMatrix m₁ m₂ E₁ E₂ L₁ L₂ ξ) (shearStiffnessMatrix E₁ E₂ L₁ L₂)
        (fun m _ ↦ seismicLoad m₁ m₂ (ag m))
        (fun _ ↦ (shearMassMatrix m₁ m₂)⁻¹ *ᵥ seismicLoad m₁ m₂ (ag 0)) k x := by
  unfold shearNewmarkVel; rfl

/-- Newmark-$\beta$ (`averageAccelerationScheme dt`) acceleration trajectory
$\ddot{\mathbf{u}}_k$. -/
noncomputable def shearNewmarkAccel (m₁ m₂ E₁ E₂ L₁ L₂ ξ dt : ℝ) (ag : ℕ → ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ :=
  newmarkAccel (averageAccelerationScheme dt) (fun _ ↦ shearMassMatrix m₁ m₂)
    (shearDampingMatrix m₁ m₂ E₁ E₂ L₁ L₂ ξ) (shearStiffnessMatrix E₁ E₂ L₁ L₂)
    (fun m _ ↦ seismicLoad m₁ m₂ (ag m))
    (fun _ ↦ (shearMassMatrix m₁ m₂)⁻¹ *ᵥ seismicLoad m₁ m₂ (ag 0)) k x

/-- Definitional unfolding of `shearNewmarkAccel`. -/
theorem shearNewmarkAccel_def (m₁ m₂ E₁ E₂ L₁ L₂ ξ dt : ℝ) (ag : ℕ → ℝ) :
    shearNewmarkAccel m₁ m₂ E₁ E₂ L₁ L₂ ξ dt ag = fun k x ↦
      newmarkAccel (averageAccelerationScheme dt) (fun _ ↦ shearMassMatrix m₁ m₂)
        (shearDampingMatrix m₁ m₂ E₁ E₂ L₁ L₂ ξ) (shearStiffnessMatrix E₁ E₂ L₁ L₂)
        (fun m _ ↦ seismicLoad m₁ m₂ (ag m))
        (fun _ ↦ (shearMassMatrix m₁ m₂)⁻¹ *ᵥ seismicLoad m₁ m₂ (ag 0)) k x := by
  unfold shearNewmarkAccel; rfl

/-- Dynamic equilibrium at every step `k + 1` of the two-story shear-frame Newmark-$\beta$
trajectory. -/
theorem isDynamicEquilibrium_shearNewmark_succ {m₁ m₂ E₁ E₂ L₁ L₂ ξ dt : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hξ : 0 ≤ ξ) (hdt : 0 < dt) (ag : ℕ → ℝ) (k : ℕ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : 0 < x 0) (hx₁ : 0 < x 1) :
    IsDynamicEquilibrium (shearMassMatrix m₁ m₂)
      (shearDampingMatrix m₁ m₂ E₁ E₂ L₁ L₂ ξ x) (shearStiffnessMatrix E₁ E₂ L₁ L₂ x)
      (shearNewmarkDispl m₁ m₂ E₁ E₂ L₁ L₂ ξ dt ag (k + 1) x)
      (shearNewmarkVel m₁ m₂ E₁ E₂ L₁ L₂ ξ dt ag (k + 1) x)
      (shearNewmarkAccel m₁ m₂ E₁ E₂ L₁ L₂ ξ dt ag (k + 1) x)
      (seismicLoad m₁ m₂ (ag (k + 1))) :=
  isDynamicEquilibrium_newmarkRollout_succ_of_isAdmissible
    (GeneralizedAlphaScheme.isNewmark_averageAccelerationScheme dt)
    (GeneralizedAlphaScheme.isAdmissible_averageAccelerationScheme hdt)
    (fun _ ↦ shearMassMatrix m₁ m₂) (shearDampingMatrix m₁ m₂ E₁ E₂ L₁ L₂ ξ)
    (shearStiffnessMatrix E₁ E₂ L₁ L₂) (fun m _ ↦ seismicLoad m₁ m₂ (ag m))
    (fun _ ↦ (shearMassMatrix m₁ m₂)⁻¹ *ᵥ seismicLoad m₁ m₂ (ag 0)) k
    (posDef_shearMassMatrix hm₁ hm₂)
    (posSemidef_shearDampingMatrix hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁ hξ)
    (posDef_shearStiffnessMatrix hE₁ hE₂ hL₁ hL₂ hx₀ hx₁).posSemidef

private lemma shear_hunit {m₁ m₂ E₁ E₂ L₁ L₂ ξ dt : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hξ : 0 ≤ ξ) (hdt : 0 < dt)
    {x : EuclideanSpace ℝ (Fin 2)} (hx₀ : 0 < x 0) (hx₁ : 0 < x 1) :
    IsUnit ((averageAccelerationScheme dt).accelEffectiveMatrix (shearMassMatrix m₁ m₂)
      (shearDampingMatrix m₁ m₂ E₁ E₂ L₁ L₂ ξ x) (shearStiffnessMatrix E₁ E₂ L₁ L₂ x)) :=
  (averageAccelerationScheme dt).isUnit_accelEffectiveMatrix
    (GeneralizedAlphaScheme.isAdmissible_averageAccelerationScheme hdt)
    (posDef_shearMassMatrix hm₁ hm₂)
    (posSemidef_shearDampingMatrix hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁ hξ)
    (posDef_shearStiffnessMatrix hE₁ hE₂ hL₁ hL₂ hx₀ hx₁).posSemidef

/-- Smoothness (`ContDiffAt ℝ ⊤`) of `shearNewmarkDispl ... k` on `{x | 0 < x 0 ∧ 0 < x 1}`. -/
theorem contDiffAt_shearNewmarkDispl {m₁ m₂ E₁ E₂ L₁ L₂ ξ dt : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hξ : 0 ≤ ξ) (hdt : 0 < dt) (ag : ℕ → ℝ) (k : ℕ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : 0 < x 0) (hx₁ : 0 < x 1) :
    ContDiffAt ℝ ⊤ (shearNewmarkDispl m₁ m₂ E₁ E₂ L₁ L₂ ξ dt ag k) x := by
  rw [shearNewmarkDispl_def]
  exact (contDiffAt_newmarkRollout (averageAccelerationScheme dt)
    (M := fun _ ↦ shearMassMatrix m₁ m₂) (C := shearDampingMatrix m₁ m₂ E₁ E₂ L₁ L₂ ξ)
    (K := shearStiffnessMatrix E₁ E₂ L₁ L₂) (p := fun m _ ↦ seismicLoad m₁ m₂ (ag m))
    (a₀ := fun _ ↦ (shearMassMatrix m₁ m₂)⁻¹ *ᵥ seismicLoad m₁ m₂ (ag 0))
    ((isMatrixContDiffAt_iff _ _ _).2 fun _ _ ↦ contDiffAt_const)
    ((isMatrixContDiffAt_iff _ _ _).2 fun a b ↦
      contDiffAt_shearDampingMatrix_apply hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁ ξ a b)
    ((isMatrixContDiffAt_iff _ _ _).2 fun a b ↦
      contDiffAt_shearStiffnessMatrix_apply E₁ E₂ L₁ L₂ a b x)
    (fun _ ↦ contDiffAt_const) contDiffAt_const
    (shear_hunit hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hξ hdt hx₀ hx₁) k).1

/-- Fréchet differentiability of `shearNewmarkDispl ... k` on `{x | 0 < x 0 ∧ 0 < x 1}`. -/
theorem differentiableAt_shearNewmarkDispl {m₁ m₂ E₁ E₂ L₁ L₂ ξ dt : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hξ : 0 ≤ ξ) (hdt : 0 < dt) (ag : ℕ → ℝ) (k : ℕ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : 0 < x 0) (hx₁ : 0 < x 1) :
    DifferentiableAt ℝ (shearNewmarkDispl m₁ m₂ E₁ E₂ L₁ L₂ ξ dt ag k) x :=
  ((contDiffAt_shearNewmarkDispl hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hξ hdt ag k hx₀ hx₁).of_le
    le_top).differentiableAt one_ne_zero

/-- Direct Sensitivity Analysis recurrence for `shearNewmarkDispl` on `{x | 0 < x 0 ∧ 0 < x 1}`. -/
theorem fderiv_shearNewmarkDispl_eq_directSens {m₁ m₂ E₁ E₂ L₁ L₂ ξ dt : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hξ : 0 ≤ ξ) (hdt : 0 < dt) (ag : ℕ → ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : 0 < x 0) (hx₁ : 0 < x 1) (dir : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    fderiv ℝ (shearNewmarkDispl m₁ m₂ E₁ E₂ L₁ L₂ ξ dt ag k) x dir =
      newmarkDispl (averageAccelerationScheme dt) (fun _ ↦ shearMassMatrix m₁ m₂)
        (fun _ ↦ shearDampingMatrix m₁ m₂ E₁ E₂ L₁ L₂ ξ x)
        (fun _ ↦ shearStiffnessMatrix E₁ E₂ L₁ L₂ x)
        (fun m _ ↦ -(matrixFDeriv (shearDampingMatrix m₁ m₂ E₁ E₂ L₁ L₂ ξ) x dir *ᵥ
            shearNewmarkVel m₁ m₂ E₁ E₂ L₁ L₂ ξ dt ag m x) -
          matrixFDeriv (shearStiffnessMatrix E₁ E₂ L₁ L₂) x dir *ᵥ
            shearNewmarkDispl m₁ m₂ E₁ E₂ L₁ L₂ ξ dt ag m x) 0 k x := by
  have hC_diff : IsMatrixDifferentiableAt (shearDampingMatrix m₁ m₂ E₁ E₂ L₁ L₂ ξ) x :=
    (isMatrixDifferentiableAt_iff _ _).2 fun a b ↦
      ((contDiffAt_shearDampingMatrix_apply hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁ ξ a
        b).of_le le_top).differentiableAt one_ne_zero
  have hK_diff : IsMatrixDifferentiableAt (shearStiffnessMatrix E₁ E₂ L₁ L₂) x :=
    (isMatrixDifferentiableAt_iff _ _).2 fun a b ↦
      ((contDiffAt_shearStiffnessMatrix_apply E₁ E₂ L₁ L₂ a b x).of_le le_top).differentiableAt
        one_ne_zero
  let S := averageAccelerationScheme dt
  let Mf : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ shearMassMatrix m₁ m₂
  let Cf := shearDampingMatrix m₁ m₂ E₁ E₂ L₁ L₂ ξ
  let Kf := shearStiffnessMatrix E₁ E₂ L₁ L₂
  let pf : ℕ → EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun m _ ↦ seismicLoad m₁ m₂ (ag m)
  let a0f : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ :=
    fun _ ↦ (shearMassMatrix m₁ m₂)⁻¹ *ᵥ seismicLoad m₁ m₂ (ag 0)
  have hds := fderiv_newmarkDispl_eq_directSens
    (GeneralizedAlphaScheme.isNewmark_averageAccelerationScheme dt) Mf Cf Kf pf a0f
    ((isMatrixDifferentiableAt_iff _ _).2 fun _ _ ↦ differentiableAt_const _) hC_diff hK_diff
    (fun _ ↦ differentiableAt_const _) (differentiableAt_const _)
    (shear_hunit hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hξ hdt hx₀ hx₁) dir k
  have hp_eq : (fun m _ ↦ directSensPseudoLoad Mf Cf Kf (newmarkDispl S Mf Cf Kf pf a0f m)
      (newmarkVel S Mf Cf Kf pf a0f m) (newmarkAccel S Mf Cf Kf pf a0f m) (pf m) x dir) =
      fun m (_ : EuclideanSpace ℝ (Fin 2)) ↦
        -(matrixFDeriv Cf x dir *ᵥ shearNewmarkVel m₁ m₂ E₁ E₂ L₁ L₂ ξ dt ag m x) -
          matrixFDeriv Kf x dir *ᵥ shearNewmarkDispl m₁ m₂ E₁ E₂ L₁ L₂ ξ dt ag m x := by
    funext m _; simp [directSensPseudoLoad_apply, S, Mf, Cf, Kf, pf, a0f,
      shearNewmarkDispl_def, shearNewmarkVel_def]
  have ha_eq : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ a0f x dir) = 0 := by ext _ _; simp [a0f]
  rw [shearNewmarkDispl_def]; rw [hp_eq, ha_eq] at hds; exact hds

/-- Dynamic optimization problem $(\mathcal{P}^2_D)$. -/
noncomputable def shearDynProgram (m₁ m₂ E₁ E₂ L₁ L₂ ξ dt dMax : ℝ)
    (xMin xMax : Fin 2 → ℝ) (n_t : ℕ) (ag : ℕ → ℝ) :
    NonlinearProgram (EuclideanSpace ℝ (Fin 2)) Empty
      ((Fin 2 × Fin (n_t + 1)) ⊕ (Fin 2 ⊕ Fin 2)) :=
  dynResponseProgram xMin xMax (fun x _ ↦ shearVolumeObj L₁ L₂ x)
    (fun m _ u ↦ shearDriftCon dMax m.1 (u m.2))
    (fun k x ↦ shearNewmarkDispl m₁ m₂ E₁ E₂ L₁ L₂ ξ dt ag k.1 x)

/-- Definitional unfolding of `shearDynProgram`. -/
theorem shearDynProgram_def (m₁ m₂ E₁ E₂ L₁ L₂ ξ dt dMax : ℝ) (xMin xMax : Fin 2 → ℝ)
    (n_t : ℕ) (ag : ℕ → ℝ) : shearDynProgram m₁ m₂ E₁ E₂ L₁ L₂ ξ dt dMax xMin xMax n_t ag =
      dynResponseProgram xMin xMax (fun x _ ↦ shearVolumeObj L₁ L₂ x)
        (fun m _ u ↦ shearDriftCon dMax m.1 (u m.2))
        (fun k x ↦ shearNewmarkDispl m₁ m₂ E₁ E₂ L₁ L₂ ξ dt ag k.1 x) := by
  unfold shearDynProgram; rfl

/-- F-ESL sub-problem $(\mathcal{P}^2_{S,W})$ at `xW`. -/
noncomputable def shearFeslProgram (m₁ m₂ E₁ E₂ L₁ L₂ ξ dt dMax : ℝ)
    (xMin xMax : Fin 2 → ℝ) (n_t : ℕ) (ag : ℕ → ℝ) (xW : EuclideanSpace ℝ (Fin 2)) :
    NonlinearProgram (EuclideanSpace ℝ (Fin 2)) Empty
      ((Fin 2 × Fin (n_t + 1)) ⊕ (Fin 2 ⊕ Fin 2)) :=
  feslSubproblemProgram xMin xMax (fun x _ ↦ shearVolumeObj L₁ L₂ x)
    (fun m _ u ↦ shearDriftCon dMax m.1 (u m.2)) (shearStiffnessMatrix E₁ E₂ L₁ L₂)
    (fun k x ↦ shearNewmarkDispl m₁ m₂ E₁ E₂ L₁ L₂ ξ dt ag k.1 x) xW

/-- Definitional unfolding of `shearFeslProgram`. -/
theorem shearFeslProgram_def (m₁ m₂ E₁ E₂ L₁ L₂ ξ dt dMax : ℝ) (xMin xMax : Fin 2 → ℝ)
    (n_t : ℕ) (ag : ℕ → ℝ) (xW : EuclideanSpace ℝ (Fin 2)) :
    shearFeslProgram m₁ m₂ E₁ E₂ L₁ L₂ ξ dt dMax xMin xMax n_t ag xW =
      feslSubproblemProgram xMin xMax (fun x _ ↦ shearVolumeObj L₁ L₂ x)
        (fun m _ u ↦ shearDriftCon dMax m.1 (u m.2)) (shearStiffnessMatrix E₁ E₂ L₁ L₂)
        (fun k x ↦ shearNewmarkDispl m₁ m₂ E₁ E₂ L₁ L₂ ξ dt ag k.1 x) xW := by
  unfold shearFeslProgram; rfl

/-- Section 5.2 specialization of `shearDynProgram` ($\Delta t = 0.02\text{ s}$). -/
noncomputable def shearDefaultDynProgram (n_t : ℕ) (ag : ℕ → ℝ) :
    NonlinearProgram (EuclideanSpace ℝ (Fin 2)) Empty
      ((Fin 2 × Fin (n_t + 1)) ⊕ (Fin 2 ⊕ Fin 2)) :=
  shearDynProgram shearMassVal shearMassVal shearYoungModulus shearYoungModulus
    shearStoryHeight shearStoryHeight shearDampingRatioVal (1 / 50) shearDriftMax
    (fun _ ↦ shearXMin) (fun _ ↦ shearXMax) n_t ag

/-- Definitional unfolding of `shearDefaultDynProgram`. -/
theorem shearDefaultDynProgram_def (n_t : ℕ) (ag : ℕ → ℝ) : shearDefaultDynProgram n_t ag =
    shearDynProgram shearMassVal shearMassVal shearYoungModulus shearYoungModulus
      shearStoryHeight shearStoryHeight shearDampingRatioVal (1 / 50) shearDriftMax
      (fun _ ↦ shearXMin) (fun _ ↦ shearXMax) n_t ag := by
  unfold shearDefaultDynProgram; rfl

/-- Section 5.2 specialization of `shearFeslProgram` ($\Delta t = 0.02\text{ s}$). -/
noncomputable def shearDefaultFeslProgram (n_t : ℕ) (ag : ℕ → ℝ)
    (xW : EuclideanSpace ℝ (Fin 2)) :
    NonlinearProgram (EuclideanSpace ℝ (Fin 2)) Empty
      ((Fin 2 × Fin (n_t + 1)) ⊕ (Fin 2 ⊕ Fin 2)) :=
  shearFeslProgram shearMassVal shearMassVal shearYoungModulus shearYoungModulus
    shearStoryHeight shearStoryHeight shearDampingRatioVal (1 / 50) shearDriftMax
    (fun _ ↦ shearXMin) (fun _ ↦ shearXMax) n_t ag xW

/-- Definitional unfolding of `shearDefaultFeslProgram`. -/
theorem shearDefaultFeslProgram_def (n_t : ℕ) (ag : ℕ → ℝ) (xW : EuclideanSpace ℝ (Fin 2)) :
    shearDefaultFeslProgram n_t ag xW =
      shearFeslProgram shearMassVal shearMassVal shearYoungModulus shearYoungModulus
        shearStoryHeight shearStoryHeight shearDampingRatioVal (1 / 50) shearDriftMax
        (fun _ ↦ shearXMin) (fun _ ↦ shearXMax) n_t ag xW := by
  unfold shearDefaultFeslProgram; rfl

/-- Drift-constraint count `2 * (1000 + 1) = 2002` for `n_t = 1000` ($t = 20\text{ s}$,
`1001` time steps). -/
theorem shearDriftCon_card_eq : Fintype.card (Fin 2 × Fin (1000 + 1)) = 2002 := by simp

/-- Total scalar inequality count `2006` (including box bounds on 2 variables) for `n_t = 1000`.
-/
theorem shearDefaultDynProgram_ineq_card_eq :
    Fintype.card ((Fin 2 × Fin (1000 + 1)) ⊕ (Fin 2 ⊕ Fin 2)) = 2006 := by simp

private lemma contDiff_shearDriftArg {n_steps : ℕ} (i : Fin 2) (k : Fin n_steps) :
    ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) × (Fin n_steps → Fin 2 → ℝ) ↦
      interStoryDrift (p.2 k) i) := by
  let evalK : (Fin n_steps → Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.proj (R := ℝ) k
  let evalC (j : Fin 2) :
      EuclideanSpace ℝ (Fin 2) × (Fin n_steps → Fin 2 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) j).comp (evalK.comp (ContinuousLinearMap.snd ℝ _ _))
  fin_cases i
  · have heq : (fun p : EuclideanSpace ℝ (Fin 2) × (Fin n_steps → Fin 2 → ℝ) ↦
        interStoryDrift (p.2 k) ⟨0, by omega⟩) = fun p ↦ evalC 0 p := by
      ext p; exact interStoryDrift_zero (p.2 k)
    rw [heq]; exact (evalC 0).contDiff
  · have heq : (fun p : EuclideanSpace ℝ (Fin 2) × (Fin n_steps → Fin 2 → ℝ) ↦
        interStoryDrift (p.2 k) ⟨1, by omega⟩) = fun p ↦ evalC 1 p - evalC 0 p := by
      ext p; exact interStoryDrift_one (p.2 k)
    rw [heq]; exact (evalC 1).contDiff.sub (evalC 0).contDiff

private lemma shear_hK_cd {E₁ E₂ L₁ L₂ : ℝ} (xStar : EuclideanSpace ℝ (Fin 2)) :
    IsMatrixContDiffAt 1 (shearStiffnessMatrix E₁ E₂ L₁ L₂) xStar :=
  (isMatrixContDiffAt_iff _ _ _).2 fun a b ↦
    (contDiffAt_shearStiffnessMatrix_apply E₁ E₂ L₁ L₂ a b xStar).of_le le_top

private lemma shear_hK_diff {E₁ E₂ L₁ L₂ : ℝ} (xStar : EuclideanSpace ℝ (Fin 2)) :
    IsMatrixDifferentiableAt (shearStiffnessMatrix E₁ E₂ L₁ L₂) xStar :=
  (shear_hK_cd xStar).isMatrixDifferentiableAt one_ne_zero

private lemma shear_hfc {n_steps : ℕ} (L₁ L₂ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × (Fin n_steps → Fin 2 → ℝ)) :
    DifferentiableAt ℝ (Function.uncurry
      (fun (x : EuclideanSpace ℝ (Fin 2)) (_ : Fin n_steps → Fin 2 → ℝ) ↦
        shearVolumeObj L₁ L₂ x)) z :=
  (((contDiff_shearVolumeObj L₁ L₂).comp contDiff_fst).of_le
    le_top).differentiable one_ne_zero |>.differentiableAt

private lemma shear_drift_uncurry_eq {n_steps : ℕ} (dMax : ℝ) (m : Fin 2 × Fin n_steps) :
    Function.uncurry (fun (_ : EuclideanSpace ℝ (Fin 2)) (u : Fin n_steps → Fin 2 → ℝ) ↦
      shearDriftCon dMax m.1 (u m.2)) =
      fun p ↦ |interStoryDrift (p.2 m.2) m.1| / dMax - 1 := by
  ext p; exact shearDriftCon_def dMax m.1 (p.2 m.2)

private lemma shear_hgCont {n_steps : ℕ} (dMax : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × (Fin n_steps → Fin 2 → ℝ)) (m : Fin 2 × Fin n_steps) :
    ContinuousAt (Function.uncurry (fun _ u ↦ shearDriftCon dMax m.1 (u m.2))) z := by
  rw [shear_drift_uncurry_eq]
  exact continuousAt_abs_div_sub_one dMax (contDiff_shearDriftArg m.1 m.2).continuous.continuousAt

private lemma shear_hgSmooth {n_steps : ℕ} {dMax : ℝ} (hdMax : 0 < dMax)
    (xStar : EuclideanSpace ℝ (Fin 2)) (uStar : Fin n_steps → Fin 2 → ℝ) (m : Fin 2 × Fin n_steps)
    (hm : shearDriftCon dMax m.1 (uStar m.2) = 0) :
    ContDiffAt ℝ 1 (Function.uncurry (fun _ u ↦ shearDriftCon dMax m.1 (u m.2)))
      (xStar, uStar) := by
  rw [shear_drift_uncurry_eq]
  exact contDiffAt_abs_div_sub_one hdMax (by simpa [shearDriftCon_def] using hm)
    ((contDiff_shearDriftArg m.1 m.2).contDiffAt.of_le le_top)

private lemma shear_fesl_equiv {m₁ m₂ E₁ E₂ L₁ L₂ ξ dt dMax : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hξ : 0 ≤ ξ) (hdt : 0 < dt) (hdMax : 0 < dMax) (xMin xMax : Fin 2 → ℝ) (n_t : ℕ)
    (ag : ℕ → ℝ) {xStar : EuclideanSpace ℝ (Fin 2)} (hx₀ : 0 < xStar 0) (hx₁ : 0 < xStar 1)
    (μ : Empty → ℝ) (lam : (Fin 2 × Fin (n_t + 1)) ⊕ (Fin 2 ⊕ Fin 2) → ℝ) :
    ((shearFeslProgram m₁ m₂ E₁ E₂ L₁ L₂ ξ dt dMax xMin xMax n_t ag xStar).IsKKTPoint
        xStar μ lam ↔
      (shearDynProgram m₁ m₂ E₁ E₂ L₁ L₂ ξ dt dMax xMin xMax n_t ag).IsKKTPoint
        xStar μ lam) ∧
    ((shearFeslProgram m₁ m₂ E₁ E₂ L₁ L₂ ξ dt dMax xMin xMax n_t ag xStar).HasLICQ xStar ↔
      (shearDynProgram m₁ m₂ E₁ E₂ L₁ L₂ ξ dt dMax xMin xMax n_t ag).HasLICQ xStar) := by
  rw [shearFeslProgram_def, shearDynProgram_def]
  let fc := fun (x : EuclideanSpace ℝ (Fin 2)) (_ : Fin (n_t + 1) → Fin 2 → ℝ) ↦
    shearVolumeObj L₁ L₂ x
  let g := fun (m : Fin 2 × Fin (n_t + 1)) (_ : EuclideanSpace ℝ (Fin 2))
      (u : Fin (n_t + 1) → Fin 2 → ℝ) ↦
    shearDriftCon dMax m.1 (u m.2)
  let K := shearStiffnessMatrix E₁ E₂ L₁ L₂
  let u := fun (k : Fin (n_t + 1)) x ↦ shearNewmarkDispl m₁ m₂ E₁ E₂ L₁ L₂ ξ dt ag k.1 x
  have hunit : IsUnit (K xStar) := (posDef_shearStiffnessMatrix hE₁ hE₂ hL₁ hL₂ hx₀ hx₁).isUnit
  have hK : IsMatrixDifferentiableAt K xStar := shear_hK_diff xStar
  have hu : ∀ k, DifferentiableAt ℝ (u k) xStar := fun k ↦
    differentiableAt_shearNewmarkDispl hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hξ hdt ag k.1 hx₀ hx₁
  have hfc : DifferentiableAt ℝ (Function.uncurry fc) (xStar, fun k ↦ u k xStar) :=
    shear_hfc L₁ L₂ _
  have hg : ∀ m, g m xStar (fun k ↦ u k xStar) = 0 →
      DifferentiableAt ℝ (Function.uncurry (g m)) (xStar, fun k ↦ u k xStar) := fun m hm ↦
    (shear_hgSmooth hdMax xStar (fun k ↦ u k xStar) m hm).differentiableAt one_ne_zero
  exact ⟨feslSubproblemProgram_isKKTPoint_iff xMin xMax fc g (K := K) (u := u) (xStar := xStar)
      μ lam hunit hK hu hfc hg,
    feslSubproblemProgram_hasLICQ_iff xMin xMax fc g (K := K) (u := u) (xStar := xStar)
      hunit hK hu hg⟩

/-- **Section 5.2 KKT equivalence**: at any `xStar` with `∀ i, 0 < xStar i` (in particular, any
feasible point with `0 < xMin i`), `(μ, lam)` is a KKT pair for `shearFeslProgram ... xStar` iff it
is a KKT pair for `shearDynProgram`, with no assumption that inactive drifts are nonzero. -/
theorem shearFeslProgram_isKKTPoint_iff {m₁ m₂ E₁ E₂ L₁ L₂ ξ dt dMax : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hξ : 0 ≤ ξ) (hdt : 0 < dt) (hdMax : 0 < dMax) (xMin xMax : Fin 2 → ℝ) (n_t : ℕ)
    (ag : ℕ → ℝ) {xStar : EuclideanSpace ℝ (Fin 2)} (hx₀ : 0 < xStar 0) (hx₁ : 0 < xStar 1)
    (μ : Empty → ℝ) (lam : (Fin 2 × Fin (n_t + 1)) ⊕ (Fin 2 ⊕ Fin 2) → ℝ) :
    (shearFeslProgram m₁ m₂ E₁ E₂ L₁ L₂ ξ dt dMax xMin xMax n_t ag xStar).IsKKTPoint xStar μ lam ↔
      (shearDynProgram m₁ m₂ E₁ E₂ L₁ L₂ ξ dt dMax xMin xMax n_t ag).IsKKTPoint xStar μ lam :=
  (shear_fesl_equiv hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hξ hdt hdMax xMin xMax n_t ag hx₀ hx₁ μ lam).1

/-- **Section 5.2 LICQ equivalence**: at any `xStar` with `0 < xStar 0` and `0 < xStar 1`,
`shearFeslProgram ... xStar` satisfies LICQ at `xStar` iff `shearDynProgram` satisfies LICQ at
`xStar`. -/
theorem shearFeslProgram_hasLICQ_iff {m₁ m₂ E₁ E₂ L₁ L₂ ξ dt dMax : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hξ : 0 ≤ ξ) (hdt : 0 < dt) (hdMax : 0 < dMax) (xMin xMax : Fin 2 → ℝ) (n_t : ℕ)
    (ag : ℕ → ℝ) {xStar : EuclideanSpace ℝ (Fin 2)} (hx₀ : 0 < xStar 0) (hx₁ : 0 < xStar 1) :
    (shearFeslProgram m₁ m₂ E₁ E₂ L₁ L₂ ξ dt dMax xMin xMax n_t ag xStar).HasLICQ xStar ↔
      (shearDynProgram m₁ m₂ E₁ E₂ L₁ L₂ ξ dt dMax xMin xMax n_t ag).HasLICQ xStar :=
  (shear_fesl_equiv hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hξ hdt hdMax xMin xMax n_t ag hx₀ hx₁
    isEmptyElim 0).2

/-- **Section 5.2 F-ESL fixed-point optimality theorem**: if `xStar` is a feasible local minimizer
of `shearFeslProgram ... xStar` satisfying LICQ (with `∀ i, 0 < xMin i`), then there exists a
unique multiplier pair `(μ, lam)` certifying KKT optimality for both `shearFeslProgram` and
`shearDynProgram`. -/
theorem existsUnique_shearDynKKT_of_isLocalMinOn_fesl {m₁ m₂ E₁ E₂ L₁ L₂ ξ dt dMax : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hξ : 0 ≤ ξ) (hdt : 0 < dt) (hdMax : 0 < dMax) {xMin xMax : Fin 2 → ℝ}
    (hxMin : ∀ i, 0 < xMin i) (n_t : ℕ) (ag : ℕ → ℝ) {xStar : EuclideanSpace ℝ (Fin 2)}
    (hfeas : (shearFeslProgram m₁ m₂ E₁ E₂ L₁ L₂ ξ dt dMax xMin xMax n_t ag xStar).IsFeasible xStar)
    (hmin : IsLocalMinOn
      (shearFeslProgram m₁ m₂ E₁ E₂ L₁ L₂ ξ dt dMax xMin xMax n_t ag xStar).obj
      (shearFeslProgram m₁ m₂ E₁ E₂ L₁ L₂ ξ dt dMax xMin xMax n_t ag xStar).feasibleSet xStar)
    (hlicq : (shearFeslProgram m₁ m₂ E₁ E₂ L₁ L₂ ξ dt dMax xMin xMax n_t ag xStar).HasLICQ xStar) :
    ∃! p : (Empty → ℝ) × ((Fin 2 × Fin (n_t + 1)) ⊕ (Fin 2 ⊕ Fin 2) → ℝ),
      (shearFeslProgram m₁ m₂ E₁ E₂ L₁ L₂ ξ dt dMax xMin xMax n_t ag xStar).IsKKTPoint
          xStar p.1 p.2 ∧
        (shearDynProgram m₁ m₂ E₁ E₂ L₁ L₂ ξ dt dMax xMin xMax n_t ag).IsKKTPoint
          xStar p.1 p.2 := by
  rw [shearFeslProgram_def] at hfeas hmin hlicq ⊢; rw [shearDynProgram_def]
  have hlow0 := hfeas.2 (Sum.inr (Sum.inl 0))
  have hlow1 := hfeas.2 (Sum.inr (Sum.inl 1))
  simp only [feslSubproblemProgram_ineqCon_lower, sub_nonneg] at hlow0 hlow1
  have hx₀ : 0 < xStar 0 := (hxMin 0).trans_le hlow0
  have hx₁ : 0 < xStar 1 := (hxMin 1).trans_le hlow1
  let fc := fun (x : EuclideanSpace ℝ (Fin 2)) (_ : Fin (n_t + 1) → Fin 2 → ℝ) ↦
    shearVolumeObj L₁ L₂ x
  let g := fun (m : Fin 2 × Fin (n_t + 1)) (_ : EuclideanSpace ℝ (Fin 2))
      (u : Fin (n_t + 1) → Fin 2 → ℝ) ↦
    shearDriftCon dMax m.1 (u m.2)
  let K := shearStiffnessMatrix E₁ E₂ L₁ L₂
  let u := fun (k : Fin (n_t + 1)) x ↦ shearNewmarkDispl m₁ m₂ E₁ E₂ L₁ L₂ ξ dt ag k.1 x
  have hunit : IsUnit (K xStar) := (posDef_shearStiffnessMatrix hE₁ hE₂ hL₁ hL₂ hx₀ hx₁).isUnit
  have hK_cd : IsMatrixContDiffAt 1 K xStar := shear_hK_cd xStar
  have hu : ∀ k, DifferentiableAt ℝ (u k) xStar := fun k ↦
    differentiableAt_shearNewmarkDispl hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hξ hdt ag k.1 hx₀ hx₁
  have hfc : DifferentiableAt ℝ (Function.uncurry fc) (xStar, fun k ↦ u k xStar) :=
    shear_hfc L₁ L₂ _
  have hgCont : ∀ m, ContinuousAt (Function.uncurry (g m)) (xStar, fun k ↦ u k xStar) :=
    fun m ↦ shear_hgCont dMax _ m
  have hgSmooth : ∀ m, g m xStar (fun k ↦ u k xStar) = 0 →
      ContDiffAt ℝ 1 (Function.uncurry (g m)) (xStar, fun k ↦ u k xStar) := fun m hm ↦
    shear_hgSmooth hdMax xStar (fun k ↦ u k xStar) m hm
  exact existsUnique_dynKKT_of_isLocalMinOn_feslSubproblem_of_feslHasLICQ
    xMin xMax fc g (K := K) (u := u) (xStar := xStar)
    hfeas hmin hunit hK_cd hu hfc hgCont hgSmooth hlicq

/-- Concrete Section 5.2 KKT equivalence for default parameters. -/
theorem shearDefaultFeslProgram_isKKTPoint_iff (n_t : ℕ) (ag : ℕ → ℝ)
    {xStar : EuclideanSpace ℝ (Fin 2)} (hx₀ : 0 < xStar 0) (hx₁ : 0 < xStar 1)
    (μ : Empty → ℝ) (lam : (Fin 2 × Fin (n_t + 1)) ⊕ (Fin 2 ⊕ Fin 2) → ℝ) :
    (shearDefaultFeslProgram n_t ag xStar).IsKKTPoint xStar μ lam ↔
      (shearDefaultDynProgram n_t ag).IsKKTPoint xStar μ lam :=
  shearFeslProgram_isKKTPoint_iff shearMassVal_pos shearMassVal_pos shearYoungModulus_pos
    shearYoungModulus_pos shearStoryHeight_pos shearStoryHeight_pos shearDampingRatioVal_pos.le
    (by norm_num) shearDriftMax_pos _ _ n_t ag hx₀ hx₁ μ lam

/-- Concrete Section 5.2 LICQ equivalence for default parameters. -/
theorem shearDefaultFeslProgram_hasLICQ_iff (n_t : ℕ) (ag : ℕ → ℝ)
    {xStar : EuclideanSpace ℝ (Fin 2)} (hx₀ : 0 < xStar 0) (hx₁ : 0 < xStar 1) :
    (shearDefaultFeslProgram n_t ag xStar).HasLICQ xStar ↔
      (shearDefaultDynProgram n_t ag).HasLICQ xStar :=
  shearFeslProgram_hasLICQ_iff shearMassVal_pos shearMassVal_pos shearYoungModulus_pos
    shearYoungModulus_pos shearStoryHeight_pos shearStoryHeight_pos shearDampingRatioVal_pos.le
    (by norm_num) shearDriftMax_pos _ _ n_t ag hx₀ hx₁

/-- Concrete Section 5.2 specialization of `existsUnique_shearDynKKT_of_isLocalMinOn_fesl`. -/
theorem existsUnique_shearDefaultDynKKT_of_isLocalMinOn_fesl (n_t : ℕ) (ag : ℕ → ℝ)
    {xStar : EuclideanSpace ℝ (Fin 2)}
    (hfeas : (shearDefaultFeslProgram n_t ag xStar).IsFeasible xStar)
    (hmin : IsLocalMinOn (shearDefaultFeslProgram n_t ag xStar).obj
      (shearDefaultFeslProgram n_t ag xStar).feasibleSet xStar)
    (hlicq : (shearDefaultFeslProgram n_t ag xStar).HasLICQ xStar) :
    ∃! p : (Empty → ℝ) × ((Fin 2 × Fin (n_t + 1)) ⊕ (Fin 2 ⊕ Fin 2) → ℝ),
      (shearDefaultFeslProgram n_t ag xStar).IsKKTPoint xStar p.1 p.2 ∧
        (shearDefaultDynProgram n_t ag).IsKKTPoint xStar p.1 p.2 :=
  existsUnique_shearDynKKT_of_isLocalMinOn_fesl shearMassVal_pos shearMassVal_pos
    shearYoungModulus_pos shearYoungModulus_pos shearStoryHeight_pos shearStoryHeight_pos
    shearDampingRatioVal_pos.le (by norm_num) shearDriftMax_pos (fun _ ↦ shearXMin_pos)
    n_t ag hfeas hmin hlicq

private lemma exists_nonzero_ag_strict_drift (n_t : ℕ) {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : 0 < x₀ 0) (hx₁ : 0 < x₀ 1) :
    ∃ ag : ℕ → ℝ, ag ≠ 0 ∧
      ∀ m : Fin 2 × Fin (n_t + 1),
        shearDriftCon shearDriftMax m.1
          (shearNewmarkDispl shearMassVal shearMassVal shearYoungModulus shearYoungModulus
            shearStoryHeight shearStoryHeight shearDampingRatioVal (1 / 50) ag m.2.1 x₀) < 0 := by
  let S := averageAccelerationScheme (1 / 50 : ℝ)
  let M₀ := shearMassMatrix shearMassVal shearMassVal
  let C₀ := shearDampingMatrix shearMassVal shearMassVal shearYoungModulus shearYoungModulus
    shearStoryHeight shearStoryHeight shearDampingRatioVal x₀
  let K₀ := shearStiffnessMatrix shearYoungModulus shearYoungModulus
    shearStoryHeight shearStoryHeight x₀
  let agOf : ℝ → ℕ → ℝ := fun s m ↦ if m = 1 then s else 0
  let pScale : ℕ → ℝ → (Fin 2 → ℝ) := fun m s ↦ seismicLoad shearMassVal shearMassVal (agOf s m)
  have hp_cd : ∀ m, ContDiff ℝ ⊤ (pScale m) := fun m ↦ by
    rw [contDiff_pi]; intro i
    have hag : ContDiff ℝ ⊤ (fun s : ℝ ↦ agOf s m) := by
      dsimp only [agOf]; split_ifs <;> [exact contDiff_id; exact contDiff_const]
    fin_cases i <;> dsimp only
    · simpa [pScale, seismicLoad_apply_zero] using (hag.mul contDiff_const).neg
    · simpa [pScale, seismicLoad_apply_one] using (hag.mul contDiff_const).neg
  have hzc : ∀ k, newmarkDispl S (fun _ ↦ M₀) (fun _ ↦ C₀) (fun _ ↦ K₀) pScale 0 k 0 = 0 ∧
      ContinuousAt (newmarkDispl S (fun _ ↦ M₀) (fun _ ↦ C₀) (fun _ ↦ K₀) pScale 0 k) 0 :=
    newmarkDispl_zero_and_continuousAt (dt := (1 / 50 : ℝ)) (by norm_num)
      (posDef_shearMassMatrix shearMassVal_pos shearMassVal_pos)
      (posSemidef_shearDampingMatrix shearMassVal_pos shearMassVal_pos shearYoungModulus_pos
        shearYoungModulus_pos shearStoryHeight_pos shearStoryHeight_pos hx₀ hx₁
        shearDampingRatioVal_pos.le)
      (posDef_shearStiffnessMatrix shearYoungModulus_pos shearYoungModulus_pos
        shearStoryHeight_pos shearStoryHeight_pos hx₀ hx₁).posSemidef
      pScale (fun m ↦ by simp [pScale, agOf, seismicLoad_def]) (fun m ↦ (hp_cd m).contDiffAt)
  have heq_displ : ∀ s k, shearNewmarkDispl shearMassVal shearMassVal shearYoungModulus
      shearYoungModulus shearStoryHeight shearStoryHeight shearDampingRatioVal (1 / 50)
      (agOf s) k x₀ =
      newmarkDispl S (fun _ ↦ M₀) (fun _ ↦ C₀) (fun _ ↦ K₀) pScale 0 k s := fun s k ↦ by
    rw [shearNewmarkDispl_def]
    exact newmarkDispl_eq_of_pointwise _ _ _ _ _ _ x₀ _ _ _ _ _ s rfl rfl rfl (fun _ ↦ rfl)
      (by simp [agOf, seismicLoad_def]) k
  have hevt : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ m : Fin 2 × Fin (n_t + 1),
      shearDriftCon shearDriftMax m.1 (shearNewmarkDispl shearMassVal shearMassVal
        shearYoungModulus shearYoungModulus shearStoryHeight shearStoryHeight
        shearDampingRatioVal (1 / 50) (agOf s) m.2.1 x₀) < 0 := by
    rw [Filter.eventually_all]; rintro ⟨i, k⟩
    have hu := (hzc k.1).2
    have hd : ContinuousAt (fun s : ℝ ↦ interStoryDrift
        (newmarkDispl S (fun _ ↦ M₀) (fun _ ↦ C₀) (fun _ ↦ K₀) pScale 0 k.1 s) i) 0 := by
      fin_cases i <;> dsimp only
      · simpa [interStoryDrift_zero] using (continuousAt_pi.mp hu) 0
      · simpa [interStoryDrift_one] using
          ((continuousAt_pi.mp hu) 1).fun_sub ((continuousAt_pi.mp hu) 0)
    have hcon : ContinuousAt (fun s : ℝ ↦ shearDriftCon shearDriftMax i
        (shearNewmarkDispl shearMassVal shearMassVal shearYoungModulus shearYoungModulus
          shearStoryHeight shearStoryHeight shearDampingRatioVal (1 / 50) (agOf s) k.1 x₀)) 0 := by
      simp_rw [heq_displ, shearDriftCon_def]; exact continuousAt_abs_div_sub_one shearDriftMax hd
    exact hcon.eventually (Iio_mem_nhds (by
      dsimp only; rw [heq_displ, (hzc k.1).1, shearDriftCon_def]; fin_cases i <;> norm_num))
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.nhds_basis_ball.eventually_iff.mp hevt
  let s : ℝ := r / 2
  refine ⟨agOf s, fun h0 ↦ ?_, hr_ball (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
      abs_of_pos (half_pos hr_pos)]; linarith)⟩
  have h1 : agOf s 1 = 0 := congr_fun h0 1
  simp only [agOf, ↓reduceIte] at h1; dsimp only [s] at h1; linarith [half_pos hr_pos]

/-- Non-vacuity, feasibility, and LICQ certificate for Section 5.2 at $x^0 = (0.5, 0.5)$: there
exists a nonzero acceleration pulse `ag` keeping all drifts `< shearDriftMax`. -/
theorem shearDefault_exists_nonzero_ag_feasible_hasLICQ (n_t : ℕ) :
    ∃ ag : ℕ → ℝ, ag ≠ 0 ∧
      let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![shearXMax, shearXMax]
      (shearDefaultDynProgram n_t ag).IsFeasible x₀ ∧
        (shearDefaultFeslProgram n_t ag x₀).IsFeasible x₀ ∧
        (shearDefaultDynProgram n_t ag).HasLICQ x₀ ∧
        (shearDefaultFeslProgram n_t ag x₀).HasLICQ x₀ := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![shearXMax, shearXMax]
  have hx₀ : 0 < x₀ 0 := by simp [x₀]
  have hx₁ : 0 < x₀ 1 := by simp [x₀]
  obtain ⟨ag, hag, hstrict⟩ := exists_nonzero_ag_strict_drift n_t hx₀ hx₁
  have hfeas_dyn : (shearDefaultDynProgram n_t ag).IsFeasible x₀ := by
    rw [shearDefaultDynProgram_def, shearDynProgram_def, dynResponseProgram_def,
      responseProgram_isFeasible_iff]
    exact ⟨fun m ↦ (hstrict m).le, fun i ↦ by fin_cases i <;> simp [x₀, shearXMin_lt_shearXMax.le]⟩
  have hK_unit : IsUnit (shearStiffnessMatrix shearYoungModulus shearYoungModulus
      shearStoryHeight shearStoryHeight x₀) :=
    (posDef_shearStiffnessMatrix shearYoungModulus_pos shearYoungModulus_pos
      shearStoryHeight_pos shearStoryHeight_pos hx₀ hx₁).isUnit
  have hfeas_fesl : (shearDefaultFeslProgram n_t ag x₀).IsFeasible x₀ := by
    rw [shearDefaultFeslProgram_def, shearFeslProgram_def,
      feslSubproblemProgram_isFeasible_iff _ _ _ _ _ hK_unit]
    simpa [shearDefaultDynProgram_def, shearDynProgram_def] using hfeas_dyn
  have hlicq_dyn : (shearDefaultDynProgram n_t ag).HasLICQ x₀ := by
    rw [shearDefaultDynProgram_def, shearDynProgram_def, dynResponseProgram_def]
    exact hasLICQ_responseProgram_of_strict_ineq _ _ _ _ _ hstrict
      (fun i ↦ Or.inl (by fin_cases i <;> simp [x₀, shearXMin_lt_shearXMax]))
  have hlicq_fesl : (shearDefaultFeslProgram n_t ag x₀).HasLICQ x₀ :=
    (shearDefaultFeslProgram_hasLICQ_iff n_t ag hx₀ hx₁).2 hlicq_dyn
  exact ⟨ag, hag, hfeas_dyn, hfeas_fesl, hlicq_dyn, hlicq_fesl⟩

/-- Joint-hypothesis non-vacuity certificate for Section 5.2 at the lower box corner
$x^{\min} = (0.001, 0.001)$: there exists a nonzero acceleration pulse `ag` keeping all drifts
`< shearDriftMax` such that `xMinVec` is feasible for both `shearDefaultDynProgram` and
`shearDefaultFeslProgram`, is a local minimizer of `shearDefaultFeslProgram ... xMinVec`,
satisfies LICQ for both programs, and admits a unique KKT multiplier pair `(μ, lam)` for both
programs. -/
theorem shearDefault_exists_nonzero_ag_localMin_feasible_hasLICQ (n_t : ℕ) :
    ∃ ag : ℕ → ℝ, ag ≠ 0 ∧
      let xMinVec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![shearXMin, shearXMin]
      (shearDefaultDynProgram n_t ag).IsFeasible xMinVec ∧
        (shearDefaultFeslProgram n_t ag xMinVec).IsFeasible xMinVec ∧
        IsLocalMinOn (shearDefaultFeslProgram n_t ag xMinVec).obj
          (shearDefaultFeslProgram n_t ag xMinVec).feasibleSet xMinVec ∧
        (shearDefaultDynProgram n_t ag).HasLICQ xMinVec ∧
        (shearDefaultFeslProgram n_t ag xMinVec).HasLICQ xMinVec ∧
        (∃! p : (Empty → ℝ) × ((Fin 2 × Fin (n_t + 1)) ⊕ (Fin 2 ⊕ Fin 2) → ℝ),
          (shearDefaultFeslProgram n_t ag xMinVec).IsKKTPoint xMinVec p.1 p.2 ∧
            (shearDefaultDynProgram n_t ag).IsKKTPoint xMinVec p.1 p.2) := by
  let xMinVec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![shearXMin, shearXMin]
  have hx₀ : 0 < xMinVec 0 := by simp [xMinVec]
  have hx₁ : 0 < xMinVec 1 := by simp [xMinVec]
  obtain ⟨ag, hag, hstrict⟩ := exists_nonzero_ag_strict_drift n_t hx₀ hx₁
  have hfeas_dyn : (shearDefaultDynProgram n_t ag).IsFeasible xMinVec := by
    rw [shearDefaultDynProgram_def, shearDynProgram_def, dynResponseProgram_def,
      responseProgram_isFeasible_iff]
    exact ⟨fun m ↦ (hstrict m).le,
      fun i ↦ by fin_cases i <;> simp [xMinVec, shearXMin_lt_shearXMax.le]⟩
  have hK_unit : IsUnit (shearStiffnessMatrix shearYoungModulus shearYoungModulus
      shearStoryHeight shearStoryHeight xMinVec) :=
    (posDef_shearStiffnessMatrix shearYoungModulus_pos shearYoungModulus_pos
      shearStoryHeight_pos shearStoryHeight_pos hx₀ hx₁).isUnit
  have hfeas_fesl : (shearDefaultFeslProgram n_t ag xMinVec).IsFeasible xMinVec := by
    rw [shearDefaultFeslProgram_def, shearFeslProgram_def,
      feslSubproblemProgram_isFeasible_iff _ _ _ _ _ hK_unit]
    simpa [shearDefaultDynProgram_def, shearDynProgram_def] using hfeas_dyn
  have hmin_on : IsMinOn (shearDefaultFeslProgram n_t ag xMinVec).obj
      (shearDefaultFeslProgram n_t ag xMinVec).feasibleSet xMinVec := by
    intro y hy
    rw [NonlinearProgram.mem_feasibleSet_iff, shearDefaultFeslProgram_def, shearFeslProgram_def,
      feslSubproblemProgram_def, responseProgram_isFeasible_iff] at hy
    have hy0 : shearXMin ≤ y 0 := (hy.2 0).1
    have hy1 : shearXMin ≤ y 1 := (hy.2 1).1
    have hsq0 : (xMinVec 0) ^ 2 ≤ (y 0) ^ 2 := by
      have hx0_eq : xMinVec 0 = shearXMin := by simp [xMinVec]
      rw [hx0_eq]; nlinarith [shearXMin_pos]
    have hsq1 : (xMinVec 1) ^ 2 ≤ (y 1) ^ 2 := by
      have hx1_eq : xMinVec 1 = shearXMin := by simp [xMinVec]
      rw [hx1_eq]; nlinarith [shearXMin_pos]
    simp only [shearDefaultFeslProgram_def, shearFeslProgram_def, feslSubproblemProgram_obj,
      shearVolumeObj_eq_add, circularArea_def, Set.mem_ofPred_eq]
    have h2L : 0 ≤ 2 * shearStoryHeight := mul_nonneg (by norm_num) shearStoryHeight_pos.le
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    gcongr
  have hmin_fesl : IsLocalMinOn (shearDefaultFeslProgram n_t ag xMinVec).obj
      (shearDefaultFeslProgram n_t ag xMinVec).feasibleSet xMinVec := hmin_on.isLocalMinOn
  have hlicq_dyn : (shearDefaultDynProgram n_t ag).HasLICQ xMinVec := by
    rw [shearDefaultDynProgram_def, shearDynProgram_def, dynResponseProgram_def]
    exact hasLICQ_responseProgram_of_strict_ineq _ _ _ _ _ hstrict
      (fun i ↦ Or.inr (by fin_cases i <;> simp [xMinVec, shearXMin_lt_shearXMax]))
  have hlicq_fesl : (shearDefaultFeslProgram n_t ag xMinVec).HasLICQ xMinVec :=
    (shearDefaultFeslProgram_hasLICQ_iff n_t ag hx₀ hx₁).2 hlicq_dyn
  exact ⟨ag, hag, hfeas_dyn, hfeas_fesl, hmin_fesl, hlicq_dyn, hlicq_fesl,
    existsUnique_shearDefaultDynKKT_of_isLocalMinOn_fesl n_t ag hfeas_fesl hmin_fesl hlicq_fesl⟩

end ShearFrameBenchmarks

end Papers.arxiv_2508_07222
