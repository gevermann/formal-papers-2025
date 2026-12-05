module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre-Yves Bouchet, Thibaut Vidal,
   "Optimization by Directional Attacks: Solving Problems with Neural Network Surrogates",
   arXiv:2510.01461, https://arxiv.org/abs/2510.01461. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Papers.arxiv_2510_01461.DirectionalAttacks

/-!
# Remarks on Directional Attacks: Radius Halving, Empty Attacks, Simplex Derivatives, and Active
Subspaces

Formalization of Remarks 3–6 from Pierre-Yves Bouchet and Thibaut Vidal, *Optimization by
Directional Attacks: Solving Problems with Neural Network Surrogates* (`arXiv:2510.01461`, Section
3.2.1), covering dyadic radius halving, empty successful attack sets and the 2D paraboloid
counterexample, forward simplex gradients and Hessians, and active subspaces.

## Main declarations

- `exists_halving_radius_ascent_direction`, `careful_attack_exists_halving_radius`
- `successfulAttackSet_eq_empty_of_inner_nonpos`, `attack_eq_empty_of_inner_nonpos`
- `paraboloidGoal`, `paraboloidConstraint`, `paraboloidWitnessDir`,
  `squareErrorLoss_paraboloid_lt_iff`, `successfulAttackSet_paraboloid_eq_empty`,
  `paraboloid_empty_successfulAttackSet_with_ascentDirection`
- `simplexGradient`, `simplexHessian`, `simplexHessian_isSymm`,
  `tendsto_simplexGradient_nhdsWithin_zero`, `tendsto_simplexGradient_nhdsWithin_Ioi_zero`
- `HasActiveSubspace`, `HasActiveSubspace.goal_add_diffNN_eq`, `HasActiveSubspace.gradient_eq`,
  `firstCoordsProj`, `hasActiveSubspace_firstCoordsProj`
-/

public section

namespace Papers.arxiv_2510_01461

open scoped InnerProductSpace Topology

/-! ### Dyadic radius halving (Remark 3) -/

section RadiusHalving

/-- Dyadic halving search: for any `rBar > 0` below which all outputs of `attack x r` are ascent
directions, there exists `k : ℕ` with `(1 / 2 : ℝ) ^ k ∈ Set.Ioc 0 rBar` such that every
`d ∈ attack x ((1 / 2 : ℝ) ^ k)` is an ascent direction. -/
theorem exists_halving_radius_ascent_direction {X : Type*} [Add X] {m p : ℕ}
    {Φ : X → EuclideanSpace ℝ (Fin m)} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    {c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ}
    {attack : X → ℝ → Set X} {x : X} {rBar : ℝ} (hrBar : 0 < rBar)
    (hasc : ∀ r ∈ Set.Icc 0 rBar, ∀ d ∈ attack x r, IsAscentDirection Φ f c x d) :
    ∃ k : ℕ, (1 / 2 : ℝ) ^ k ∈ Set.Ioc 0 rBar ∧
      ∀ d ∈ attack x ((1 / 2 : ℝ) ^ k), IsAscentDirection Φ f c x d := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hrBar (by norm_num : (1 / 2 : ℝ) < 1)
  have hpos : 0 < (1 / 2 : ℝ) ^ k := pow_pos (by norm_num) k
  exact ⟨k, ⟨hpos, hk.le⟩, hasc _ ⟨hpos.le, hk.le⟩⟩

/-- Direct combination of `careful_attack_yields_ascent_direction` with dyadic radius halving. -/
theorem careful_attack_exists_halving_radius
    {X : Type*} [NormedAddCommGroup X] {m p : ℕ}
    {Φ : X → EuclideanSpace ℝ (Fin m)} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    {c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ}
    {L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ} {attack : X → ℝ → Set X}
    (hprob : IsRegularCompositeProblem Φ f c)
    (hattack : IsSuccessfulAttackOperator Φ f c L attack) (x : X) :
    ∃ k : ℕ, 0 < (1 / 2 : ℝ) ^ k ∧
      ∀ d ∈ attack x ((1 / 2 : ℝ) ^ k), IsAscentDirection Φ f c x d := by
  obtain ⟨rBar, hrBar, hasc⟩ := careful_attack_yields_ascent_direction hprob hattack x
  obtain ⟨k, hk, hd⟩ := exists_halving_radius_ascent_direction hrBar hasc
  exact ⟨k, hk.1, hd⟩

end RadiusHalving

/-! ### Empty attack sets and the 2D paraboloid example (Remark 4) -/

section EmptyAttacksAndParaboloid

/-- Under `IsWellSuitedLoss L`, if every feasible perturbation `d ∈ Metric.closedBall 0 r` satisfies
`⟪diffNN Φ x d, gradient f (Φ x)⟫_ℝ ≤ 0`, then
`successfulAttackSet Φ c L x r (gradient f (Φ x)) = ∅`. -/
theorem successfulAttackSet_eq_empty_of_inner_nonpos
    {X : Type*} [PseudoMetricSpace X] [AddZeroClass X] {m p : ℕ}
    {Φ : X → EuclideanSpace ℝ (Fin m)} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    {c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ}
    {L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hL : IsWellSuitedLoss L) {x : X} {r : ℝ}
    (hopt : ∀ d ∈ Metric.closedBall (0 : X) r,
      x + d ∈ feasibleSet Φ c → ⟪diffNN Φ x d, gradient f (Φ x)⟫_ℝ ≤ 0) :
    successfulAttackSet Φ c L x r (gradient f (Φ x)) = ∅ := by
  obtain ⟨cWs, hcWs, hWs⟩ := isWellSuitedLoss_iff.mp hL
  refine Set.eq_empty_iff_forall_notMem.mpr fun d hd ↦ ?_
  obtain ⟨hfeas0, hlt⟩ := mem_successfulAttackSet_iff.mp hd
  obtain ⟨hball0, hc0⟩ := mem_feasibleAttackSet_iff.mp hfeas0
  have hle := hopt d hball0 (mem_feasibleSet_iff.mpr (by simpa using hc0))
  have hcone := hWs (diffNN Φ x d) (normalizedDir (gradient f (Φ x))) (by simpa using hlt)
  rw [normalizedDir_eq_inv_norm_smul, inner_smul_right] at hcone
  have hnonpos : ‖gradient f (Φ x)‖⁻¹ * ⟪diffNN Φ x d, gradient f (Φ x)⟫_ℝ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) hle
  exact not_le_of_gt (lt_of_le_of_lt (mul_nonneg hcWs.le (norm_nonneg _)) hcone) hnonpos

/-- Corollary of `successfulAttackSet_eq_empty_of_inner_nonpos` for `IsSuccessfulAttackOperator`. -/
theorem attack_eq_empty_of_inner_nonpos {X : Type*} [NormedAddCommGroup X] {m p : ℕ}
    {Φ : X → EuclideanSpace ℝ (Fin m)} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    {c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ}
    {L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ} {attack : X → ℝ → Set X}
    (hattack : IsSuccessfulAttackOperator Φ f c L attack) {x : X} {r : ℝ} (hr : 0 ≤ r)
    (hopt : ∀ d ∈ Metric.closedBall (0 : X) r,
      x + d ∈ feasibleSet Φ c → ⟪diffNN Φ x d, gradient f (Φ x)⟫_ℝ ≤ 0) :
    attack x r = ∅ :=
  Set.eq_empty_of_subset (hattack.subset_successfulAttackSet x hr)
    (successfulAttackSet_eq_empty_of_inner_nonpos hattack.isWellSuitedLoss hopt)

/-- Goal functional `f(y) = y 1` on `EuclideanSpace ℝ (Fin 2)` for the 2D paraboloid example. -/
def paraboloidGoal (y : EuclideanSpace ℝ (Fin 2)) : ℝ := y 1

lemma paraboloidGoal_def (y : EuclideanSpace ℝ (Fin 2)) : paraboloidGoal y = y 1 := by rfl

@[simp, grind =] lemma paraboloidGoal_apply (y : EuclideanSpace ℝ (Fin 2)) :
    paraboloidGoal y = y 1 := by rfl

/-- Constraint map `c(y) = fun _ ↦ y 1 - (y 0) ^ 2 / 2` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def paraboloidConstraint (y : EuclideanSpace ℝ (Fin 2)) : Fin 1 → ℝ :=
  fun _ ↦ y 1 - (y 0) ^ 2 / 2

lemma paraboloidConstraint_def (y : EuclideanSpace ℝ (Fin 2)) :
    paraboloidConstraint y = fun _ ↦ y 1 - (y 0) ^ 2 / 2 := by rfl

@[simp, grind =] lemma paraboloidConstraint_apply (y : EuclideanSpace ℝ (Fin 2)) (i : Fin 1) :
    paraboloidConstraint y i = y 1 - (y 0) ^ 2 / 2 := by rfl

/-- Witness perturbation `!₂[1 / 2, 1 / 8]` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def paraboloidWitnessDir : EuclideanSpace ℝ (Fin 2) := !₂[(1 / 2 : ℝ), 1 / 8]

lemma paraboloidWitnessDir_def :
    paraboloidWitnessDir = (!₂[(1 / 2 : ℝ), 1 / 8] : EuclideanSpace ℝ (Fin 2)) := by rfl

@[grind =] lemma paraboloidWitnessDir_apply (i : Fin 2) :
    paraboloidWitnessDir i = (!₂[(1 / 2 : ℝ), 1 / 8] : EuclideanSpace ℝ (Fin 2)) i := by rfl

private lemma hasGradientAt_paraboloidGoal (y : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt paraboloidGoal !₂[(0 : ℝ), 1] y := by
  have heq : paraboloidGoal =
      ⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) !₂[(0 : ℝ), 1]) := by
    ext z
    simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
  rw [hasGradientAt_iff_hasFDerivAt, heq]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) !₂[(0 : ℝ), 1]).hasFDerivAt

/-- At every `y : EuclideanSpace ℝ (Fin 2)`, `gradient paraboloidGoal y = !₂[0, 1]`. -/
theorem gradient_paraboloidGoal (y : EuclideanSpace ℝ (Fin 2)) :
    gradient paraboloidGoal y = !₂[(0 : ℝ), 1] := (hasGradientAt_paraboloidGoal y).gradient

private lemma norm_unit_e2 : ‖(!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  have hsq : ‖(!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
  nlinarith [norm_nonneg (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2))]

/-- Unconstrained loss-descent characterization for the 2D paraboloid example:
`squareErrorLoss (diffNN id 0 d) (normalizedDir (gradient paraboloidGoal 0))` strictly improves on
`squareErrorLoss (diffNN id 0 0) (normalizedDir (gradient paraboloidGoal 0))` if and only if
`‖d - !₂[0, 1]‖ < 1`. -/
theorem squareErrorLoss_paraboloid_lt_iff (d : EuclideanSpace ℝ (Fin 2)) :
    squareErrorLoss (diffNN (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 0 d)
        (normalizedDir (gradient paraboloidGoal 0)) <
      squareErrorLoss (diffNN (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 0 0)
        (normalizedDir (gradient paraboloidGoal 0)) ↔ ‖d - !₂[(0 : ℝ), 1]‖ < 1 := by
  have hnorm_dir : normalizedDir (gradient paraboloidGoal 0) = !₂[(0 : ℝ), 1] := by
    rw [gradient_paraboloidGoal, normalizedDir_eq_inv_norm_smul, norm_unit_e2, inv_one, one_smul]
  have hdiff : diffNN (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 0 d = d := by
    simp [diffNN_def]
  rw [hnorm_dir, diffNN_zero, squareErrorLoss_zero_left, norm_unit_e2, one_pow, hdiff,
    squareErrorLoss_apply, norm_sub_rev]
  constructor
  · intro hlt; nlinarith [norm_nonneg (d - !₂[(0 : ℝ), 1])]
  · intro hlt; nlinarith [norm_nonneg (d - !₂[(0 : ℝ), 1])]

/-- For the 2D paraboloid example (`Φ = id`, `x = 0`, `r = 1`, `L = squareErrorLoss`), the set of
successful directional attacks in direction `gradient paraboloidGoal 0` is empty. -/
theorem successfulAttackSet_paraboloid_eq_empty :
    successfulAttackSet (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      paraboloidConstraint squareErrorLoss 0 1 (gradient paraboloidGoal 0) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun d hd ↦ ?_
  obtain ⟨hfeas0, hlt0⟩ := mem_successfulAttackSet_iff.mp hd
  have hfeas : d 1 - (d 0) ^ 2 / 2 ≤ 0 := by
    have h0 := (mem_feasibleAttackSet_iff.mp hfeas0).2 0
    rwa [add_diffNN_eq, zero_add, id_eq, paraboloidConstraint_apply] at h0
  have hlt : ‖d - !₂[(0 : ℝ), 1]‖ < 1 := (squareErrorLoss_paraboloid_lt_iff d).mp hlt0
  have hsq : ‖d - !₂[(0 : ℝ), 1]‖ ^ 2 < 1 := by nlinarith [norm_nonneg (d - !₂[(0 : ℝ), 1])]
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hsq
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    at hsq
  nlinarith [sq_nonneg (d 1)]

/-- `paraboloidWitnessDir = !₂[1 / 2, 1 / 8]` lies in `Metric.closedBall 0 1`. -/
theorem paraboloidWitnessDir_mem_closedBall :
    paraboloidWitnessDir ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [EuclideanSpace.closedBall_zero_eq 1 zero_le_one]
  simp only [Set.mem_ofPred_eq, paraboloidWitnessDir_def, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num

/-- `paraboloidWitnessDir = !₂[1 / 2, 1 / 8]` is an ascent direction at `0` for the paraboloid. -/
theorem isAscentDirection_paraboloidWitnessDir :
    IsAscentDirection (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      paraboloidGoal paraboloidConstraint 0 paraboloidWitnessDir := by
  rw [isAscentDirection_iff]; refine ⟨fun _ ↦ ?_, ?_⟩
  · simp only [id_eq, zero_add, paraboloidConstraint_apply, paraboloidWitnessDir_def]; norm_num
  · simp only [id_eq, zero_add, paraboloidGoal_apply, paraboloidWitnessDir_def]; norm_num

/-- `paraboloidWitnessDir` has strictly positive inner product with `gradient paraboloidGoal 0`. -/
theorem inner_paraboloidWitnessDir_pos :
    0 < ⟪diffNN (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 0 paraboloidWitnessDir,
      gradient paraboloidGoal 0⟫_ℝ := by
  rw [gradient_paraboloidGoal, diffNN_def]
  simp only [id_eq, zero_add, sub_zero, paraboloidWitnessDir_def, PiLp.inner_apply,
    Fin.sum_univ_two]
  norm_num

/-- Complete 2D paraboloid phenomenon: `successfulAttackSet` at `0` of radius `1` under
`squareErrorLoss` is empty, yet `paraboloidWitnessDir = !₂[1 / 2, 1 / 8]` lies in
`Metric.closedBall 0 1`, is an ascent direction, and makes an acute angle with the gradient. -/
theorem paraboloid_empty_successfulAttackSet_with_ascentDirection :
    successfulAttackSet (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        paraboloidConstraint squareErrorLoss 0 1 (gradient paraboloidGoal 0) = ∅ ∧
      paraboloidWitnessDir ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      IsAscentDirection (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        paraboloidGoal paraboloidConstraint 0 paraboloidWitnessDir ∧
      0 < ⟪diffNN (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 0 paraboloidWitnessDir,
        gradient paraboloidGoal 0⟫_ℝ :=
  ⟨successfulAttackSet_paraboloid_eq_empty, paraboloidWitnessDir_mem_closedBall,
    isAscentDirection_paraboloidWitnessDir, inner_paraboloidWitnessDir_pos⟩

end EmptyAttacksAndParaboloid

/-! ### Forward simplex derivatives and active subspaces (Remarks 5–6) -/

section SimplexAndActive
variable {m : ℕ}

/-- Canonical forward simplex gradient `r⁻¹ * (f (y + r • e_i) - f y)` of `f` at `y`. -/
noncomputable def simplexGradient (f : EuclideanSpace ℝ (Fin m) → ℝ) (r : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ r⁻¹ * (f (y + r • EuclideanSpace.single i 1) - f y)

lemma simplexGradient_def (f : EuclideanSpace ℝ (Fin m) → ℝ) (r : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    simplexGradient f r y =
      WithLp.toLp 2 fun i ↦ r⁻¹ * (f (y + r • EuclideanSpace.single i 1) - f y) := by rfl

@[simp, grind =] lemma simplexGradient_apply (f : EuclideanSpace ℝ (Fin m) → ℝ) (r : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    simplexGradient f r y i = r⁻¹ * (f (y + r • EuclideanSpace.single i 1) - f y) := by rfl

/-- Canonical forward simplex Hessian matrix of `f` of step radius `r` at `y`. -/
noncomputable def simplexHessian (f : EuclideanSpace ℝ (Fin m) → ℝ) (r : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    r⁻¹ * (simplexGradient f r (y + r • EuclideanSpace.single j 1) i - simplexGradient f r y i)

lemma simplexHessian_def (f : EuclideanSpace ℝ (Fin m) → ℝ) (r : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : simplexHessian f r y = Matrix.of fun i j ↦
      r⁻¹ * (simplexGradient f r (y + r • EuclideanSpace.single j 1) i -
        simplexGradient f r y i) := by rfl

@[simp, grind =] lemma simplexHessian_apply (f : EuclideanSpace ℝ (Fin m) → ℝ) (r : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (i j : Fin m) :
    simplexHessian f r y i j =
      r⁻¹ * (simplexGradient f r (y + r • EuclideanSpace.single j 1) i -
        simplexGradient f r y i) := by rfl

/-- `simplexHessian f r y` is always a symmetric `m × m` matrix. -/
theorem simplexHessian_isSymm (f : EuclideanSpace ℝ (Fin m) → ℝ) (r : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : (simplexHessian f r y).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, simplexHessian_apply, simplexGradient_apply]
  rw [add_right_comm y (r • EuclideanSpace.single i (1 : ℝ)) (r • EuclideanSpace.single j (1 : ℝ))]
  ring

/-- As `r → 0` through nonzero radii (`𝓝[≠] 0`), `simplexGradient f r y` converges to
`gradient f y` whenever `f` is differentiable at `y`. -/
theorem tendsto_simplexGradient_nhdsWithin_zero {f : EuclideanSpace ℝ (Fin m) → ℝ}
    {y : EuclideanSpace ℝ (Fin m)} (hf : DifferentiableAt ℝ f y) :
    Filter.Tendsto (fun r : ℝ ↦ simplexGradient f r y)
      (nhdsWithin 0 ({0}ᶜ)) (nhds (gradient f y)) := by
  have hcoord : ∀ i : Fin m,
      Filter.Tendsto (fun r : ℝ ↦ r⁻¹ * (f (y + r • EuclideanSpace.single i 1) - f y))
        (nhdsWithin 0 ({0}ᶜ)) (nhds ((gradient f y).ofLp i)) := fun i ↦ by
    set e := EuclideanSpace.single i (1 : ℝ)
    have hline : HasDerivAt (fun t : ℝ ↦ y + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add y
    have hf0 : HasFDerivAt f (fderiv ℝ f y) (y + (0 : ℝ) • e) := by simpa using hf.hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ ↦ f (y + t • e)) (fderiv ℝ f y e) 0 :=
      hf0.comp_hasDerivAt 0 hline
    have hval : fderiv ℝ f y e = (gradient f y).ofLp i := by
      rw [← inner_gradient_left (𝕜 := ℝ), EuclideanSpace.inner_single_right]; simp
    rw [← hval]; simpa [smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hcomp
  exact (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).tendsto _ |>.comp (tendsto_pi_nhds.mpr hcoord)

/-- Specialization of `tendsto_simplexGradient_nhdsWithin_zero` to `r → 0⁺` (`𝓝[>] 0`). -/
theorem tendsto_simplexGradient_nhdsWithin_Ioi_zero {f : EuclideanSpace ℝ (Fin m) → ℝ}
    {y : EuclideanSpace ℝ (Fin m)} (hf : DifferentiableAt ℝ f y) :
    Filter.Tendsto (fun r : ℝ ↦ simplexGradient f r y)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (gradient f y)) :=
  (tendsto_simplexGradient_nhdsWithin_zero hf).mono_left (nhdsWithin_mono 0 fun _ hr ↦ ne_of_gt hr)

/-- `f` admits an active subspace `(g, P)` if `P` is symmetric, `P.comp P = P`, and `f = g ∘ P`. -/
def HasActiveSubspace (f g : EuclideanSpace ℝ (Fin m) → ℝ)
    (P : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) : Prop :=
  P.IsSymmetric ∧ P.comp P = P ∧ ∀ y, f y = g (P y)

lemma hasActiveSubspace_def (f g : EuclideanSpace ℝ (Fin m) → ℝ)
    (P : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    HasActiveSubspace f g P = (P.IsSymmetric ∧ P.comp P = P ∧ ∀ y, f y = g (P y)) := by rfl

@[grind =] lemma hasActiveSubspace_iff {f g : EuclideanSpace ℝ (Fin m) → ℝ}
    {P : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)} :
    HasActiveSubspace f g P ↔ P.IsSymmetric ∧ P.comp P = P ∧ ∀ y, f y = g (P y) := by
  rw [hasActiveSubspace_def]

/-- Under `HasActiveSubspace f g P`, `f (Φ x + diffNN Φ x d) = f (Φ x + P (diffNN Φ x d))`. -/
theorem HasActiveSubspace.goal_add_diffNN_eq {X : Type*} [Add X]
    {f g : EuclideanSpace ℝ (Fin m) → ℝ}
    {P : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (h : HasActiveSubspace f g P) (Φ : X → EuclideanSpace ℝ (Fin m)) (x d : X) :
    f (Φ x + diffNN Φ x d) = f (Φ x + P (diffNN Φ x d)) := by
  obtain ⟨_, hP_idem, hfg⟩ := hasActiveSubspace_iff.mp h
  have hPP : P (P (diffNN Φ x d)) = P (diffNN Φ x d) := DFunLike.congr_fun hP_idem (diffNN Φ x d)
  rw [hfg, hfg, map_add, map_add, hPP]

/-- Under `HasActiveSubspace f g P` with `Differentiable ℝ g`,
`gradient f y = P (gradient g (P y))`. -/
theorem HasActiveSubspace.gradient_eq {f g : EuclideanSpace ℝ (Fin m) → ℝ}
    {P : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (h : HasActiveSubspace f g P) (hg : Differentiable ℝ g) (y : EuclideanSpace ℝ (Fin m)) :
    gradient f y = P (gradient g (P y)) := by
  obtain ⟨hP_symm, _, hfg⟩ := hasActiveSubspace_iff.mp h
  have hcomp : HasFDerivAt f
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) (gradient g (P y))).comp P) y := by
    rw [funext hfg]; exact (hg (P y)).hasGradientAt.hasFDerivAt.comp y P.hasFDerivAt
  have hdual :
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) (gradient g (P y))).comp P =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) (P (gradient g (P y))) := by
    ext w; simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
    exact (hP_symm (gradient g (P y)) w).symm
  rw [hdual, ← hasGradientAt_iff_hasFDerivAt] at hcomp; exact hcomp.gradient

end SimplexAndActive

/-- Orthogonal coordinate projection on `EuclideanSpace ℝ (Fin (k + n))` retaining the first `k`
coordinates and zeroing the remaining `n` coordinates. -/
noncomputable def firstCoordsProj (k n : ℕ) :
    EuclideanSpace ℝ (Fin (k + n)) →L[ℝ] EuclideanSpace ℝ (Fin (k + n)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ WithLp.toLp 2 (fun i : Fin (k + n) ↦ if (i : ℕ) < k then y i else 0)
      map_add' := fun x y ↦ by ext i; by_cases hi : (i : ℕ) < k <;> simp [hi]
      map_smul' := fun r x ↦ by ext i; by_cases hi : (i : ℕ) < k <;> simp [hi] }

lemma firstCoordsProj_def (k n : ℕ) :
    firstCoordsProj k n = LinearMap.toContinuousLinearMap
      ({ toFun := fun y ↦ WithLp.toLp 2 (fun i : Fin (k + n) ↦ if (i : ℕ) < k then y i else 0)
         map_add' := fun x y ↦ by ext i; by_cases hi : (i : ℕ) < k <;> simp [hi]
         map_smul' := fun r x ↦ by ext i; by_cases hi : (i : ℕ) < k <;> simp [hi] } :
        EuclideanSpace ℝ (Fin (k + n)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + n))) := by rfl

@[simp, grind =] lemma firstCoordsProj_apply (k n : ℕ) (y : EuclideanSpace ℝ (Fin (k + n)))
    (i : Fin (k + n)) : firstCoordsProj k n y i = if (i : ℕ) < k then y i else 0 := by rfl

/-- Any objective on `EuclideanSpace ℝ (Fin (k + n))` factoring through the first `k` coordinates
satisfies `HasActiveSubspace` with respect to `firstCoordsProj k n`. -/
theorem hasActiveSubspace_firstCoordsProj (k n : ℕ) (g : EuclideanSpace ℝ (Fin (k + n)) → ℝ) :
    HasActiveSubspace (fun y ↦ g (firstCoordsProj k n y)) g (firstCoordsProj k n) := by
  refine hasActiveSubspace_iff.mpr ⟨fun x y ↦ ?_, ?_, fun _ ↦ rfl⟩
  · simp only [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; by_cases hi : (i : ℕ) < k <;> simp [hi]
  · ext y i; simp only [ContinuousLinearMap.comp_apply, firstCoordsProj_apply]
    by_cases hi : (i : ℕ) < k <;> simp [hi]

end Papers.arxiv_2510_01461
