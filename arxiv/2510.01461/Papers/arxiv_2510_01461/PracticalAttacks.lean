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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2510_01461.DirectionalAttacks

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Practical Attack Operators and Surrogate Optimization Applications

This module formalizes the heuristic construction of directional attack operators from unconstrained
unit-cube targeted solvers (Section 3.2.2) and the concrete composite neural-network optimization
formulations of target image recovery, counterfactual Warcraft maps, and multi-tank bio-diesel
production (Sections 5.2–5.4) from Pierre-Yves Bouchet and Thibaut Vidal, *Optimization by
Directional Attacks: Solving Problems with Neural Network Surrogates* (`arXiv:2510.01461`), in Lean
with standard axioms. Loss alignment properties and Remark 7 live in
`Papers.arxiv_2510_01461.LossAlignment`.

## Main declarations

- `Papers.arxiv_2510_01461.firstBlockCLM`, `Papers.arxiv_2510_01461.secondBlockCLM`,
  `Papers.arxiv_2510_01461.firstBlock`, `Papers.arxiv_2510_01461.secondBlock`,
  `Papers.arxiv_2510_01461.penalizedSurrogate`, `Papers.arxiv_2510_01461.penalizedGoal`,
  `Papers.arxiv_2510_01461.continuous_penalizedSurrogate`,
  `Papers.arxiv_2510_01461.differentiable_penalizedGoal`,
  `Papers.arxiv_2510_01461.gradient_penalizedGoal`,
  `Papers.arxiv_2510_01461.penalizedGoal_comp_eq_of_mem_feasibleSet`,
  `Papers.arxiv_2510_01461.penalizedGoal_comp_le`,
  `Papers.arxiv_2510_01461.penalizedGoal_comp_lt_of_notMem_feasibleSet`.
- `Papers.arxiv_2510_01461.allOnesPi`, `Papers.arxiv_2510_01461.halfOnesPi`,
  `Papers.arxiv_2510_01461.cubeToBallMap`,
  `Papers.arxiv_2510_01461.cubeToBallMap_image_unitCube`,
  `Papers.arxiv_2510_01461.cubeToBallMap_halfOnes_add`,
  `Papers.arxiv_2510_01461.scaledDiffNN`,
  `Papers.arxiv_2510_01461.mem_feasibleAttack_scaled_iff`,
  `Papers.arxiv_2510_01461.mem_successfulAttack_scaled_iff`,
  `Papers.arxiv_2510_01461.mem_optimalAttack_scaled_iff`.
- `Papers.arxiv_2510_01461.lineProj`, `Papers.arxiv_2510_01461.lineProj_self`,
  `Papers.arxiv_2510_01461.lineProj_comp_self`, `Papers.arxiv_2510_01461.lineProj_isSymmetric`,
  `Papers.arxiv_2510_01461.practicalAttackOperator`,
  `Papers.arxiv_2510_01461.practicalAttackOperator_subset_closedBall`.
- `Papers.arxiv_2510_01461.barycenterMap`, `Papers.arxiv_2510_01461.targetImageSurrogate`,
  `Papers.arxiv_2510_01461.targetImageGoal`, `Papers.arxiv_2510_01461.boxConstraint`,
  `Papers.arxiv_2510_01461.boxConstraint_le_zero_iff`, `Papers.arxiv_2510_01461.isAmple_pi_Icc`,
  `Papers.arxiv_2510_01461.isCompact_pi_Icc`, `Papers.arxiv_2510_01461.warcraftEntryNorm`,
  `Papers.arxiv_2510_01461.warcraftCostPath`, `Papers.arxiv_2510_01461.warcraftSurrogate`,
  `Papers.arxiv_2510_01461.warcraftGoal`, `Papers.arxiv_2510_01461.warcraftConstraint`,
  `Papers.arxiv_2510_01461.warcraftConstraint_le_zero_iff`,
  `Papers.arxiv_2510_01461.biodieselEnergyWeight`,
  `Papers.arxiv_2510_01461.biodieselDiscretizedSurrogate`,
  `Papers.arxiv_2510_01461.biodieselGoal`, `Papers.arxiv_2510_01461.biodieselConstraint`,
  `Papers.arxiv_2510_01461.biodieselConstraint_le_zero_iff`.

## Source correspondence

- Section 3.2.2, Definition, and Relaxed Problem in `main.tex`:
  `penalizedSurrogate`, `penalizedGoal`, `cubeToBallMap`, `scaledDiffNN`, `lineProj`,
  `practicalAttackOperator`.
- Sections 5.2–5.4: `barycenterMap`,
  `boxConstraint`, `warcraftCostPath`, `warcraftSurrogate`, `warcraftGoal`, `warcraftConstraint`,
  `biodieselEnergyWeight`, `biodieselDiscretizedSurrogate`, `biodieselGoal`, `biodieselConstraint`.
-/

public section

namespace Papers.arxiv_2510_01461

open scoped InnerProductSpace Topology

/-! ### Quadratic ReLU penalty relaxation -/

section PenaltyRelaxation

/-- Continuous linear block projection extracting the first `m` coordinates of
`EuclideanSpace ℝ (Fin (m + p))`. -/
noncomputable def firstBlockCLM (m p : ℕ) :
    EuclideanSpace ℝ (Fin (m + p)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ WithLp.toLp 2 (fun i : Fin m ↦ w (Fin.castAdd p i))
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun r x ↦ by ext i; simp }

/-- Continuous linear block projection extracting the last `p` coordinates of
`EuclideanSpace ℝ (Fin (m + p))`. -/
noncomputable def secondBlockCLM (m p : ℕ) :
    EuclideanSpace ℝ (Fin (m + p)) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ WithLp.toLp 2 (fun j : Fin p ↦ w (Fin.natAdd m j))
      map_add' := fun x y ↦ by ext j; simp
      map_smul' := fun r x ↦ by ext j; simp }

lemma firstBlockCLM_def (m p : ℕ) :
    firstBlockCLM m p = LinearMap.toContinuousLinearMap
      { toFun := fun w ↦ WithLp.toLp 2 (fun i : Fin m ↦ w (Fin.castAdd p i))
        map_add' := fun x y ↦ by ext i; simp
        map_smul' := fun r x ↦ by ext i; simp } := by rfl

lemma secondBlockCLM_def (m p : ℕ) :
    secondBlockCLM m p = LinearMap.toContinuousLinearMap
      { toFun := fun w ↦ WithLp.toLp 2 (fun j : Fin p ↦ w (Fin.natAdd m j))
        map_add' := fun x y ↦ by ext j; simp
        map_smul' := fun r x ↦ by ext j; simp } := by rfl

@[simp, grind =] lemma firstBlockCLM_apply (m p : ℕ) (w : EuclideanSpace ℝ (Fin (m + p)))
    (i : Fin m) : firstBlockCLM m p w i = w (Fin.castAdd p i) := by rfl

@[simp, grind =] lemma secondBlockCLM_apply (m p : ℕ) (w : EuclideanSpace ℝ (Fin (m + p)))
    (j : Fin p) : secondBlockCLM m p w j = w (Fin.natAdd m j) := by rfl

/-- First coordinate block `y ∈ EuclideanSpace ℝ (Fin m)` of `w`. -/
noncomputable def firstBlock {m p : ℕ} (w : EuclideanSpace ℝ (Fin (m + p))) :
    EuclideanSpace ℝ (Fin m) := firstBlockCLM m p w

/-- Second coordinate block `z ∈ EuclideanSpace ℝ (Fin p)` of `w`. -/
noncomputable def secondBlock {m p : ℕ} (w : EuclideanSpace ℝ (Fin (m + p))) :
    EuclideanSpace ℝ (Fin p) := secondBlockCLM m p w

lemma firstBlock_def {m p : ℕ} (w : EuclideanSpace ℝ (Fin (m + p))) :
    firstBlock w = firstBlockCLM m p w := by rfl

lemma secondBlock_def {m p : ℕ} (w : EuclideanSpace ℝ (Fin (m + p))) :
    secondBlock w = secondBlockCLM m p w := by rfl

@[simp, grind =] lemma firstBlock_apply {m p : ℕ} (w : EuclideanSpace ℝ (Fin (m + p)))
    (i : Fin m) : firstBlock w i = w (Fin.castAdd p i) := by rfl

@[simp, grind =] lemma secondBlock_apply {m p : ℕ} (w : EuclideanSpace ℝ (Fin (m + p)))
    (j : Fin p) : secondBlock w j = w (Fin.natAdd m j) := by rfl

@[simp, grind =] lemma firstBlock_toLp_append {m p : ℕ} (y : Fin m → ℝ) (z : Fin p → ℝ) :
    firstBlock (WithLp.toLp 2 (Fin.append y z)) = WithLp.toLp 2 y := by
  ext i; simp [firstBlock_apply, Fin.append_left]

@[simp, grind =] lemma secondBlock_toLp_append {m p : ℕ} (y : Fin m → ℝ) (z : Fin p → ℝ) :
    secondBlock (WithLp.toLp 2 (Fin.append y z)) = WithLp.toLp 2 z := by
  ext j; simp [secondBlock_apply, Fin.append_right]

private lemma inner_eq_inner_blocks {m p : ℕ} (u v : EuclideanSpace ℝ (Fin (m + p))) :
    ⟪u, v⟫_ℝ = ⟪firstBlock u, firstBlock v⟫_ℝ + ⟪secondBlock u, secondBlock v⟫_ℝ := by
  simp only [PiLp.inner_apply, firstBlock_apply, secondBlock_apply]
  exact Fin.sum_univ_add fun i ↦ inner ℝ (u i) (v i)

/-- Quadratic-penalty augmented surrogate packing `(Φ x).ofLp` and `reluVec (c (Φ x))` into
`EuclideanSpace ℝ (Fin (m + p))`. -/
noncomputable def penalizedSurrogate {X : Type*} {m p : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ) (x : X) :
    EuclideanSpace ℝ (Fin (m + p)) :=
  WithLp.toLp 2 (Fin.append (Φ x).ofLp (reluVec (c (Φ x))))

lemma penalizedSurrogate_def {X : Type*} {m p : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ) (x : X) :
    penalizedSurrogate Φ c x = WithLp.toLp 2 (Fin.append (Φ x).ofLp (reluVec (c (Φ x)))) := by rfl

@[grind =] lemma penalizedSurrogate_apply {X : Type*} {m p : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ)
    (x : X) (k : Fin (m + p)) :
    penalizedSurrogate Φ c x k = Fin.append (Φ x).ofLp (reluVec (c (Φ x))) k := by rfl

@[simp, grind =] lemma firstBlock_penalizedSurrogate {X : Type*} {m p : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ) (x : X) :
    firstBlock (penalizedSurrogate Φ c x) = Φ x := by simp [penalizedSurrogate]

@[simp, grind =] lemma secondBlock_penalizedSurrogate {X : Type*} {m p : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ) (x : X) :
    secondBlock (penalizedSurrogate Φ c x) = WithLp.toLp 2 (reluVec (c (Φ x))) := by
  simp [penalizedSurrogate]

/-- Quadratic-penalty relaxed objective `f (firstBlock w) - lam * ‖secondBlock w‖ ^ 2` on
`EuclideanSpace ℝ (Fin (m + p))`. -/
noncomputable def penalizedGoal {m p : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ) (lam : ℝ)
    (w : EuclideanSpace ℝ (Fin (m + p))) : ℝ :=
  f (firstBlock w) - lam * ‖secondBlock w‖ ^ 2

lemma penalizedGoal_def {m p : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ) (lam : ℝ)
    (w : EuclideanSpace ℝ (Fin (m + p))) :
    penalizedGoal f lam w = f (firstBlock w) - lam * ‖secondBlock w‖ ^ 2 := by rfl

@[grind =] lemma penalizedGoal_apply {m p : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ) (lam : ℝ)
    (w : EuclideanSpace ℝ (Fin (m + p))) :
    penalizedGoal f lam w = f (firstBlock w) - lam * ‖secondBlock w‖ ^ 2 := by rfl

@[simp, grind =] lemma penalizedGoal_toLp_append {m p : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin p)) :
    penalizedGoal f lam (WithLp.toLp 2 (Fin.append y.ofLp z.ofLp)) = f y - lam * ‖z‖ ^ 2 := by
  simp [penalizedGoal]

/-- Continuity of `penalizedSurrogate Φ c` whenever both `Φ` and `c` are continuous. -/
theorem continuous_penalizedSurrogate {X : Type*} [TopologicalSpace X] {m p : ℕ}
    {Φ : X → EuclideanSpace ℝ (Fin m)} {c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ}
    (hΦ : Continuous Φ) (hc : Continuous c) :
    Continuous (penalizedSurrogate Φ c) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
  refine Fin.addCases (motive := fun k ↦
      Continuous fun x : X ↦ Fin.append (Φ x).ofLp (reluVec (c (Φ x))) k)
    (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp only [Fin.append_left]
    exact (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp hΦ)
  · simp only [Fin.append_right]
    exact (continuous_apply j).comp (continuous_reluVec.comp (hc.comp hΦ))

/-- Pointwise gradient derivation for `penalizedGoal f lam` when `f` is differentiable at
`firstBlock w`. -/
theorem hasGradientAt_penalizedGoal {m p : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ} (lam : ℝ)
    {w : EuclideanSpace ℝ (Fin (m + p))} (hf : DifferentiableAt ℝ f (firstBlock w)) :
    HasGradientAt (penalizedGoal f lam)
      (WithLp.toLp 2
        (Fin.append (gradient f (firstBlock w)).ofLp (((-2 * lam) • secondBlock w).ofLp))) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hf1 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin (m + p)) ↦ f (firstBlock u))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))
        (gradient f (firstBlock w))).comp (firstBlockCLM m p)) w :=
    (hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt).comp w (firstBlockCLM m p).hasFDerivAt
  have hf2 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin (m + p)) ↦ lam * ‖secondBlock u‖ ^ 2)
      (lam • (((2 : ℕ) • innerSL ℝ (secondBlock w)).comp (secondBlockCLM m p))) w :=
    (((hasFDerivAt_id (secondBlock w)).norm_sq).comp w
      (secondBlockCLM m p).hasFDerivAt).const_mul lam
  refine (hf1.sub hf2).congr_fderiv ?_
  ext v
  simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply,
    InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat,
    smul_eq_mul]
  rw [inner_eq_inner_blocks, firstBlock_toLp_append, secondBlock_toLp_append]
  change ⟪gradient f (firstBlock w), firstBlock v⟫_ℝ -
      lam * (2 * ⟪secondBlock w, secondBlock v⟫_ℝ) =
    ⟪gradient f (firstBlock w), firstBlock v⟫_ℝ + ⟪(-2 * lam) • secondBlock w, secondBlock v⟫_ℝ
  rw [inner_smul_left]
  simp only [conj_trivial]
  ring

/-- `penalizedGoal f lam` is differentiable everywhere over `ℝ` whenever `f` is differentiable. -/
theorem differentiable_penalizedGoal {m p : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : Differentiable ℝ f) (lam : ℝ) :
    Differentiable ℝ (penalizedGoal (p := p) f lam) :=
  fun w ↦ (hasGradientAt_penalizedGoal lam (hf (firstBlock w))).differentiableAt

/-- Explicit block formula `(gradient f (firstBlock w), (-2 * lam) • secondBlock w)` for the
gradient of `penalizedGoal f lam`. -/
theorem gradient_penalizedGoal {m p : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : Differentiable ℝ f) (lam : ℝ) (w : EuclideanSpace ℝ (Fin (m + p))) :
    gradient (penalizedGoal f lam) w =
      WithLp.toLp 2
        (Fin.append (gradient f (firstBlock w)).ofLp (((-2 * lam) • secondBlock w).ofLp)) :=
  (hasGradientAt_penalizedGoal lam (hf (firstBlock w))).gradient

/-- On `feasibleSet Φ c`, the quadratic penalty vanishes and `penalizedGoal` recovers `f (Φ x)`. -/
theorem penalizedGoal_comp_eq_of_mem_feasibleSet {X : Type*} {m p : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin m)) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ) (lam : ℝ)
    {x : X} (hx : x ∈ feasibleSet Φ c) :
    penalizedGoal f lam (penalizedSurrogate Φ c x) = f (Φ x) := by
  rw [mem_feasibleSet_iff] at hx
  have hzero : WithLp.toLp 2 (reluVec (c (Φ x))) = (0 : EuclideanSpace ℝ (Fin p)) := by
    ext j
    exact le_antisymm (reluVec_le_zero_iff.mpr hx j) (reluVec_nonneg (c (Φ x)) j)
  rw [penalizedGoal_def, firstBlock_penalizedSurrogate, secondBlock_penalizedSurrogate, hzero]
  simp

/-- For any nonnegative penalty weight `0 ≤ lam`, the penalized objective never exceeds `f (Φ x)`.
-/
theorem penalizedGoal_comp_le {X : Type*} {m p : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin m)) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (x : X) :
    penalizedGoal f lam (penalizedSurrogate Φ c x) ≤ f (Φ x) := by
  rw [penalizedGoal_def, firstBlock_penalizedSurrogate]
  exact sub_le_self _ (mul_nonneg hlam (sq_nonneg _))

/-- For any strictly positive penalty weight `0 < lam`, every infeasible input `x ∉ feasibleSet Φ c`
incurs a strictly positive quadratic penalty
`penalizedGoal f lam (penalizedSurrogate Φ c x) < f (Φ x)`. -/
theorem penalizedGoal_comp_lt_of_notMem_feasibleSet {X : Type*} {m p : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin m)) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ) {lam : ℝ} (hlam : 0 < lam)
    {x : X} (hx : x ∉ feasibleSet Φ c) :
    penalizedGoal f lam (penalizedSurrogate Φ c x) < f (Φ x) := by
  rw [mem_feasibleSet_iff, ← reluVec_le_zero_iff] at hx
  have hne : secondBlock (penalizedSurrogate Φ c x) ≠ 0 := by
    intro h0
    apply hx
    intro j
    have hj : reluVec (c (Φ x)) j = 0 := by
      simpa [secondBlock_penalizedSurrogate] using congr_arg (fun v ↦ v j) h0
    exact hj.le
  rw [penalizedGoal_def, firstBlock_penalizedSurrogate]
  exact sub_lt_self _ (mul_pos hlam (sq_pos_of_pos (norm_pos_iff.mpr hne)))

end PenaltyRelaxation

/-! ### Unit-cube affine scaling and attack classification equivalence -/

section UnitCubeScaling

/-- All-ones vector `(1, …, 1)` in `Fin n → ℝ`. -/
def allOnesPi (n : ℕ) : Fin n → ℝ := fun _ ↦ 1

/-- Midpoint vector `(1 / 2, …, 1 / 2)` of the unit hypercube `[0, 1]^n` in `Fin n → ℝ`. -/
noncomputable def halfOnesPi (n : ℕ) : Fin n → ℝ := fun _ ↦ 1 / 2

/-- Affine scaling map `δ ↦ 2 * r * (δ - 1 / 2)` sending `[0, 1]^n` onto `Metric.closedBall 0 r`
in `Fin n → ℝ` (whose canonical norm is `‖·‖_∞`). -/
noncomputable def cubeToBallMap {n : ℕ} (r : ℝ) (δ : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ 2 * r * (δ i - 1 / 2)

lemma allOnesPi_def (n : ℕ) : allOnesPi n = fun _ ↦ 1 := by rfl

lemma halfOnesPi_def (n : ℕ) : halfOnesPi n = fun _ ↦ 1 / 2 := by rfl

lemma cubeToBallMap_def {n : ℕ} (r : ℝ) (δ : Fin n → ℝ) :
    cubeToBallMap r δ = fun i ↦ 2 * r * (δ i - 1 / 2) := by rfl

@[simp, grind =] lemma allOnesPi_apply (n : ℕ) (i : Fin n) : allOnesPi n i = 1 := by rfl

@[simp, grind =] lemma halfOnesPi_apply (n : ℕ) (i : Fin n) : halfOnesPi n i = 1 / 2 := by rfl

@[simp, grind =] lemma cubeToBallMap_apply {n : ℕ} (r : ℝ) (δ : Fin n → ℝ) (i : Fin n) :
    cubeToBallMap r δ i = 2 * r * (δ i - 1 / 2) := by rfl

@[simp, grind =] theorem cubeToBallMap_halfOnes {n : ℕ} (r : ℝ) :
    cubeToBallMap r (halfOnesPi n) = 0 := by
  ext i; simp [cubeToBallMap_apply, halfOnesPi_apply]

/-- Shifting around `halfOnesPi n` converts `cubeToBallMap r` into linear scaling `(2 * r) • δ`. -/
@[simp, grind =] theorem cubeToBallMap_halfOnes_add {n : ℕ} (r : ℝ) (δ : Fin n → ℝ) :
    cubeToBallMap r (halfOnesPi n + δ) = (2 * r) • δ := by
  ext i
  simp only [cubeToBallMap_apply, Pi.add_apply, halfOnesPi_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- For `0 ≤ r`, `cubeToBallMap r` maps the unit hypercube `Set.Icc 0 (allOnesPi n)` surjectively
onto the `ℓ_∞` closed ball `Metric.closedBall 0 r` in `Fin n → ℝ`. -/
theorem cubeToBallMap_image_unitCube {n : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    cubeToBallMap r '' Set.Icc 0 (allOnesPi n) = Metric.closedBall (0 : Fin n → ℝ) r := by
  ext d
  simp only [Set.mem_image, Set.mem_Icc, Metric.mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg hr]
  constructor
  · rintro ⟨δ, ⟨h0, h1⟩, rfl⟩ i
    have hi0 : 0 ≤ δ i := h0 i
    have hi1 : δ i ≤ 1 := h1 i
    rw [cubeToBallMap_apply, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  · intro hd
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · refine ⟨halfOnesPi n, ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩, ?_⟩
      ext i
      have hdi : ‖d i‖ ≤ 0 := hd i
      simp [cubeToBallMap_apply, norm_le_zero_iff.mp hdi]
    · refine ⟨fun i ↦ d i / (2 * r) + 1 / 2, ⟨fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩
      · have hdi := (abs_le.mp (Real.norm_eq_abs (d i) ▸ hd i)).1
        dsimp only [Pi.zero_apply]
        have : -(1 / 2 : ℝ) ≤ d i / (2 * r) := by
          rw [le_div_iff₀ (by linarith)]
          linarith
        linarith
      · have hdi := (abs_le.mp (Real.norm_eq_abs (d i) ▸ hd i)).2
        have : d i / (2 * r) ≤ 1 / 2 := by
          rw [div_le_iff₀ (by linarith)]
          linarith
        linarith [allOnesPi_apply n i]
      · ext i
        rw [cubeToBallMap_apply]
        have hne : 2 * r ≠ 0 := by linarith
        field_simp
        ring

/-- Scaled differential surrogate `δ ↦ diffNN Φ x (cubeToBallMap r δ)` mapping `[0, 1]^n` to output
increments of `Φ` over `Metric.closedBall 0 r`. -/
noncomputable def scaledDiffNN {n m : ℕ} (Φ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin m))
    (x : Fin n → ℝ) (r : ℝ) (δ : Fin n → ℝ) : EuclideanSpace ℝ (Fin m) :=
  diffNN Φ x (cubeToBallMap r δ)

lemma scaledDiffNN_def {n m : ℕ} (Φ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin m))
    (x : Fin n → ℝ) (r : ℝ) (δ : Fin n → ℝ) :
    scaledDiffNN Φ x r δ = diffNN Φ x (cubeToBallMap r δ) := by rfl

@[grind =] lemma scaledDiffNN_apply {n m : ℕ} (Φ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin m))
    (x : Fin n → ℝ) (r : ℝ) (δ : Fin n → ℝ) :
    scaledDiffNN Φ x r δ = diffNN Φ x (cubeToBallMap r δ) := by rfl

@[simp, grind =] lemma scaledDiffNN_halfOnes {n m : ℕ}
    (Φ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin m)) (x : Fin n → ℝ) (r : ℝ) :
    scaledDiffNN Φ x r (halfOnesPi n) = 0 := by
  simp [scaledDiffNN]

@[simp, grind =] lemma scaledDiffNN_halfOnes_add {n m : ℕ}
    (Φ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin m)) (x : Fin n → ℝ) (r : ℝ) (δ : Fin n → ℝ) :
    scaledDiffNN Φ x r (halfOnesPi n + δ) = diffNN Φ x ((2 * r) • δ) := by
  simp [scaledDiffNN]

private lemma smul_mem_closedBall_of_half {n : ℕ} {r : ℝ} (hr : 0 ≤ r) {δ : Fin n → ℝ}
    (hδ : δ ∈ Metric.closedBall (0 : Fin n → ℝ) (1 / 2)) :
    (2 * r) • δ ∈ Metric.closedBall (0 : Fin n → ℝ) r := by
  rw [Metric.mem_closedBall, dist_zero_right] at hδ ⊢
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  nlinarith

/-- Exact feasible-attack classification equivalence: for `0 ≤ r` and
`δ ∈ Metric.closedBall 0 (1 / 2)`, `δ` is a feasible targeted attack on `scaledDiffNN Φ x r` at
`halfOnesPi n` of radius `1 / 2` and target `normalizedDir u` if and only if `(2 * r) • δ` is a
feasible directional attack on `Φ` at `x` of radius `r` in direction `u`. -/
theorem mem_feasibleAttack_scaled_iff {n m p : ℕ}
    (Φ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ)
    (L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) (u : EuclideanSpace ℝ (Fin m))
    {δ : Fin n → ℝ} (hδ : δ ∈ Metric.closedBall (0 : Fin n → ℝ) (1 / 2)) :
    δ ∈ feasibleTargetedAttackSet (scaledDiffNN Φ x r) (fun w ↦ c (Φ x + w)) L
        (halfOnesPi n) (1 / 2) (normalizedDir u) ↔
      (2 * r) • δ ∈ feasibleAttackSet Φ c L x r u := by
  simp only [mem_feasibleTargetedAttackSet_iff, mem_feasibleAttackSet_iff,
    scaledDiffNN_halfOnes_add, hδ, smul_mem_closedBall_of_half hr hδ, true_and]

/-- Exact successful-attack classification equivalence between targeted attacks on
`scaledDiffNN Φ x r` at `halfOnesPi n` of radius `1 / 2` and directional attacks on `Φ` at `x` of
radius `r`. -/
theorem mem_successfulAttack_scaled_iff {n m p : ℕ}
    (Φ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ)
    (L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) (u : EuclideanSpace ℝ (Fin m))
    {δ : Fin n → ℝ} (hδ : δ ∈ Metric.closedBall (0 : Fin n → ℝ) (1 / 2)) :
    δ ∈ successfulTargetedAttackSet (scaledDiffNN Φ x r) (fun w ↦ c (Φ x + w)) L
        (halfOnesPi n) (1 / 2) (normalizedDir u) ↔
      (2 * r) • δ ∈ successfulAttackSet Φ c L x r u := by
  rw [mem_successfulTargetedAttackSet_iff, mem_successfulAttackSet_iff,
    mem_feasibleAttack_scaled_iff Φ c L x hr u hδ, scaledDiffNN_halfOnes_add,
    scaledDiffNN_halfOnes, diffNN_zero]

/-- Exact optimal-attack classification equivalence between targeted attacks on `scaledDiffNN Φ x r`
at `halfOnesPi n` of radius `1 / 2` and directional attacks on `Φ` at `x` of radius `r`. -/
theorem mem_optimalAttack_scaled_iff {n m p : ℕ}
    (Φ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ)
    (L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) (u : EuclideanSpace ℝ (Fin m))
    {δ : Fin n → ℝ} (hδ : δ ∈ Metric.closedBall (0 : Fin n → ℝ) (1 / 2)) :
    δ ∈ optimalTargetedAttackSet (scaledDiffNN Φ x r) (fun w ↦ c (Φ x + w)) L
        (halfOnesPi n) (1 / 2) (normalizedDir u) ↔
      (2 * r) • δ ∈ optimalAttackSet Φ c L x r u := by
  rw [mem_optimalTargetedAttackSet_iff, mem_optimalAttackSet_iff,
    mem_feasibleAttack_scaled_iff Φ c L x hr u hδ]
  refine and_congr_right fun hfeas ↦ ⟨fun hmin d hd ↦ ?_, fun hmin δ' hδ' ↦ ?_⟩
  · rcases eq_or_lt_of_le hr with rfl | hr_pos
    · have hd0 : d = 0 := by simpa using (mem_feasibleAttackSet_iff.mp hd).1
      subst hd0
      simp
    · set δ' : Fin n → ℝ := (2 * r)⁻¹ • d
      have hd_eq : (2 * r) • δ' = d := smul_inv_smul₀ (by linarith) d
      have hδ'_ball : δ' ∈ Metric.closedBall (0 : Fin n → ℝ) (1 / 2) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hd_norm : ‖d‖ ≤ r := by
          simpa [Metric.mem_closedBall, dist_zero_right] using (mem_feasibleAttackSet_iff.mp hd).1
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith)]
        rw [inv_mul_le_iff₀ (by linarith)]
        linarith
      have hδ'_feas : δ' ∈ feasibleTargetedAttackSet (scaledDiffNN Φ x r) (fun w ↦ c (Φ x + w)) L
          (halfOnesPi n) (1 / 2) (normalizedDir u) := by
        rw [mem_feasibleAttack_scaled_iff Φ c L x hr u hδ'_ball, hd_eq]
        exact hd
      simpa [scaledDiffNN_halfOnes_add, hd_eq] using hmin hδ'_feas
  · have hδ'_feas : (2 * r) • δ' ∈ feasibleAttackSet Φ c L x r u :=
      (mem_feasibleAttack_scaled_iff Φ c L x hr u
        (mem_feasibleTargetedAttackSet_iff.mp hδ').1).mp hδ'
    simpa [scaledDiffNN_halfOnes_add] using hmin hδ'_feas

end UnitCubeScaling

/-! ### Orthogonal rank-one line projection and practical attack operator -/

section PracticalOperator

/-- Orthogonal projection `z ↦ ‖y‖⁻¹ ^ 2 • ⟪y, z⟫_ℝ • y` onto `ℝ ∙ y` in
`EuclideanSpace ℝ (Fin q)` (equal to `0` when `y = 0`). -/
noncomputable def lineProj {q : ℕ} (y : EuclideanSpace ℝ (Fin q)) :
    EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
  (‖y‖⁻¹ ^ 2) • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin q)) y).smulRight y

lemma lineProj_def {q : ℕ} (y : EuclideanSpace ℝ (Fin q)) :
    lineProj y =
      (‖y‖⁻¹ ^ 2) • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin q)) y).smulRight y := by rfl

@[simp, grind =] lemma lineProj_zero {q : ℕ} :
    lineProj (0 : EuclideanSpace ℝ (Fin q)) = 0 := by
  ext z; simp [lineProj]

@[simp, grind =] lemma lineProj_apply {q : ℕ} (y z : EuclideanSpace ℝ (Fin q)) :
    lineProj y z = (‖y‖⁻¹ ^ 2 * ⟪y, z⟫_ℝ) • y := by
  simp [lineProj, ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply,
    smul_smul]

/-- For every `y`, `lineProj y y = y` (when `y ≠ 0`; and `lineProj 0 0 = 0`). -/
@[grind =] theorem lineProj_self {q : ℕ} (y : EuclideanSpace ℝ (Fin q)) :
    lineProj y y = y := by
  by_cases hy : y = 0
  · simp [hy]
  · rw [lineProj_apply, real_inner_self_eq_norm_sq,
      inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy)), one_smul]

/-- `lineProj y` is idempotent: `(lineProj y).comp (lineProj y) = lineProj y`. -/
@[simp, grind =] theorem lineProj_comp_self {q : ℕ} (y : EuclideanSpace ℝ (Fin q)) :
    (lineProj y).comp (lineProj y) = lineProj y := by
  ext z : 1
  rw [ContinuousLinearMap.comp_apply]
  conv_lhs => arg 2; rw [lineProj_apply]
  rw [map_smul, lineProj_self, ← lineProj_apply]

/-- `lineProj y` is symmetric with respect to the Euclidean inner product. -/
theorem lineProj_isSymmetric {q : ℕ} (y : EuclideanSpace ℝ (Fin q)) :
    (lineProj y).IsSymmetric := by
  intro u v
  change ⟪lineProj y u, v⟫_ℝ = ⟪u, lineProj y v⟫_ℝ
  rw [lineProj_apply, lineProj_apply, inner_smul_left, inner_smul_right, real_inner_comm y u]
  simp only [conj_trivial]
  ring

/-- Practical set-valued attack operator `{(2 * r) • δ}` induced by a unit-cube unconstrained
targeted attack solver `S` and quadratic penalty weight `lam`, attacking the rank-one projected
scaled differential surrogate `lineProj g ∘ scaledDiffNN (penalizedSurrogate Φ c) x r` at
`halfOnesPi n` with radius `1 / 2` and target `lineProj g g`, where
`g = gradient (penalizedGoal f lam) (penalizedSurrogate Φ c x)`. -/
noncomputable def practicalAttackOperator {n m p : ℕ}
    (S : ((Fin n → ℝ) → EuclideanSpace ℝ (Fin (m + p))) →
      (Fin n → ℝ) → ℝ → EuclideanSpace ℝ (Fin (m + p)) → (Fin n → ℝ))
    (Φ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ)
    (lam : ℝ) (x : Fin n → ℝ) (r : ℝ) : Set (Fin n → ℝ) :=
  let g := gradient (penalizedGoal f lam) (penalizedSurrogate Φ c x)
  {(2 * r) • S (fun δ ↦ lineProj g (scaledDiffNN (penalizedSurrogate Φ c) x r δ))
    (halfOnesPi n) (1 / 2) (lineProj g g)}

lemma practicalAttackOperator_def {n m p : ℕ}
    (S : ((Fin n → ℝ) → EuclideanSpace ℝ (Fin (m + p))) →
      (Fin n → ℝ) → ℝ → EuclideanSpace ℝ (Fin (m + p)) → (Fin n → ℝ))
    (Φ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ)
    (lam : ℝ) (x : Fin n → ℝ) (r : ℝ) :
    practicalAttackOperator S Φ f c lam x r =
      let g := gradient (penalizedGoal f lam) (penalizedSurrogate Φ c x)
      {(2 * r) • S (fun δ ↦ lineProj g (scaledDiffNN (penalizedSurrogate Φ c) x r δ))
        (halfOnesPi n) (1 / 2) (lineProj g g)} := by rfl

@[grind =] lemma practicalAttackOperator_apply {n m p : ℕ}
    (S : ((Fin n → ℝ) → EuclideanSpace ℝ (Fin (m + p))) →
      (Fin n → ℝ) → ℝ → EuclideanSpace ℝ (Fin (m + p)) → (Fin n → ℝ))
    (Φ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ)
    (lam : ℝ) (x : Fin n → ℝ) (r : ℝ) :
    practicalAttackOperator S Φ f c lam x r =
      let g := gradient (penalizedGoal f lam) (penalizedSurrogate Φ c x)
      {(2 * r) • S (fun δ ↦ lineProj g (scaledDiffNN (penalizedSurrogate Φ c) x r δ))
        (halfOnesPi n) (1 / 2) (lineProj g g)} := by rfl

@[simp, grind =] lemma mem_practicalAttackOperator_iff {n m p : ℕ}
    (S : ((Fin n → ℝ) → EuclideanSpace ℝ (Fin (m + p))) →
      (Fin n → ℝ) → ℝ → EuclideanSpace ℝ (Fin (m + p)) → (Fin n → ℝ))
    (Φ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ)
    (lam : ℝ) (x : Fin n → ℝ) (r : ℝ) (d : Fin n → ℝ) :
    d ∈ practicalAttackOperator S Φ f c lam x r ↔
      d = (2 * r) • S (fun δ ↦
          lineProj (gradient (penalizedGoal f lam) (penalizedSurrogate Φ c x))
            (scaledDiffNN (penalizedSurrogate Φ c) x r δ))
        (halfOnesPi n) (1 / 2)
        (lineProj (gradient (penalizedGoal f lam) (penalizedSurrogate Φ c x))
          (gradient (penalizedGoal f lam) (penalizedSurrogate Φ c x))) := by
  rw [practicalAttackOperator_def]
  exact Set.mem_singleton_iff

/-- Whenever the targeted solver `S` returns perturbations inside `Metric.closedBall 0 (1 / 2)` when
called at radius `1 / 2`, `practicalAttackOperator S Φ f c lam x r` lies inside
`Metric.closedBall 0 r` for every `0 ≤ r`. -/
theorem practicalAttackOperator_subset_closedBall {n m p : ℕ}
    {S : ((Fin n → ℝ) → EuclideanSpace ℝ (Fin (m + p))) →
      (Fin n → ℝ) → ℝ → EuclideanSpace ℝ (Fin (m + p)) → (Fin n → ℝ)}
    (hS : ∀ Ψ x₀ y, S Ψ x₀ (1 / 2) y ∈ Metric.closedBall (0 : Fin n → ℝ) (1 / 2))
    (Φ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ)
    (lam : ℝ) (x : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    practicalAttackOperator S Φ f c lam x r ⊆ Metric.closedBall (0 : Fin n → ℝ) r := by
  intro d hd
  rw [practicalAttackOperator_def] at hd
  rcases Set.mem_singleton_iff.mp hd with rfl
  exact smul_mem_closedBall_of_half hr (hS _ _ _)

end PracticalOperator

/-! ### Concrete composite surrogate optimization applications -/

section Applications

/-- Linear barycentric image combination `∑ l, w l • I l` of `n` reference elements `I : Fin n → E`.
-/
def barycenterMap {E : Type*} [AddCommMonoid E] [Module ℝ E] {n : ℕ}
    (I : Fin n → E) (w : Fin n → ℝ) : E :=
  ∑ l : Fin n, w l • I l

lemma barycenterMap_def {E : Type*} [AddCommMonoid E] [Module ℝ E] {n : ℕ}
    (I : Fin n → E) (w : Fin n → ℝ) :
    barycenterMap I w = ∑ l : Fin n, w l • I l := by rfl

@[grind =] lemma barycenterMap_apply {E : Type*} [AddCommMonoid E] [Module ℝ E] {n : ℕ}
    (I : Fin n → E) (w : Fin n → ℝ) :
    barycenterMap I w = ∑ l : Fin n, w l • I l := by rfl

/-- Target image recovery surrogate `x ↦ resnet (barycenterMap I (softmax x))`. -/
noncomputable def targetImageSurrogate {E : Type*} [AddCommMonoid E] [Module ℝ E] {n m : ℕ}
    (resnet : E → EuclideanSpace ℝ (Fin m)) (I : Fin n → E) (x : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  resnet (barycenterMap I (Finset.univ.softmax x))

lemma targetImageSurrogate_def {E : Type*} [AddCommMonoid E] [Module ℝ E] {n m : ℕ}
    (resnet : E → EuclideanSpace ℝ (Fin m)) (I : Fin n → E) (x : Fin n → ℝ) :
    targetImageSurrogate resnet I x = resnet (barycenterMap I (Finset.univ.softmax x)) := by rfl

@[grind =] lemma targetImageSurrogate_apply {E : Type*} [AddCommMonoid E] [Module ℝ E] {n m : ℕ}
    (resnet : E → EuclideanSpace ℝ (Fin m)) (I : Fin n → E) (x : Fin n → ℝ) :
    targetImageSurrogate resnet I x = resnet (barycenterMap I (Finset.univ.softmax x)) := by rfl

/-- Target image recovery proximity goal `y ↦ -‖y - yTarget‖`. -/
noncomputable def targetImageGoal {m : ℕ} (yTarget y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  -‖y - yTarget‖

lemma targetImageGoal_def {m : ℕ} (yTarget y : EuclideanSpace ℝ (Fin m)) :
    targetImageGoal yTarget y = -‖y - yTarget‖ := by rfl

@[simp, grind =] lemma targetImageGoal_apply {m : ℕ} (yTarget y : EuclideanSpace ℝ (Fin m)) :
    targetImageGoal yTarget y = -‖y - yTarget‖ := by rfl

/-- Continuity of `targetImageSurrogate` when `n ≠ 0` and `resnet` is continuous. -/
theorem continuous_targetImageSurrogate {E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [ContinuousAdd E] [Module ℝ E] [ContinuousSMul ℝ E] {n m : ℕ} [NeZero n]
    {resnet : E → EuclideanSpace ℝ (Fin m)} (hres : Continuous resnet) (I : Fin n → E) :
    Continuous (targetImageSurrogate resnet I) := by
  have hsm : Continuous (fun x : Fin n → ℝ ↦ Finset.univ.softmax x) := by
    convert continuous_softmaxVec (a := n) using 1
    funext x
    exact (softmaxVec_def x).symm
  exact hres.comp (continuous_finsetSum _ fun l _ ↦
    ((continuous_apply l).comp hsm).smul continuous_const)

/-- Componentwise quadratic hypercube constraint `i ↦ (x i - B) * (x i + B)` on `Fin n → ℝ`. -/
def boxConstraint {n : ℕ} (B : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ (x i - B) * (x i + B)

lemma boxConstraint_def {n : ℕ} (B : ℝ) (x : Fin n → ℝ) :
    boxConstraint B x = fun i ↦ (x i - B) * (x i + B) := by rfl

@[simp, grind =] lemma boxConstraint_apply {n : ℕ} (B : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    boxConstraint B x i = (x i - B) * (x i + B) := by rfl

/-- For `0 ≤ B`, `boxConstraint B x ≤ 0` holds if and only if every coordinate `x i` belongs to
`Set.Icc (-B) B`. -/
theorem boxConstraint_le_zero_iff {n : ℕ} {B : ℝ} (hB : 0 ≤ B) {x : Fin n → ℝ} :
    boxConstraint B x ≤ 0 ↔ ∀ i : Fin n, x i ∈ Set.Icc (-B) B := by
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · have hi : (x i - B) * (x i + B) ≤ 0 := h i
    exact ⟨by nlinarith, by nlinarith⟩
  · rcases h i with ⟨hlo, hhi⟩
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

/-- Every finite-dimensional hypercube `Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (-B) B)` is
compact. -/
theorem isCompact_pi_Icc (n : ℕ) (B : ℝ) :
    IsCompact (Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-B) B) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- For `0 < B`, the hypercube `Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (-B) B)` is ample. -/
theorem isAmple_pi_Icc (n : ℕ) {B : ℝ} (hB : 0 < B) :
    IsAmple (Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-B) B) := by
  rw [isAmple_iff]
  set U : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ Set.Ioo (-B) B
  have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hU_sub : U ⊆ interior (Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-B) B) :=
    interior_maximal (fun y hy i _ ↦ ⟨(hy i trivial).1.le, (hy i trivial).2.le⟩) hU_open
  intro x hx
  refine closure_mono hU_sub (mem_closure_iff_seq_limit.mpr
    ⟨fun k : ℕ ↦ ((k : ℝ) / ((k : ℝ) + 1)) • x, fun k i _ ↦ ?_, ?_⟩)
  · rcases hx i trivial with ⟨hlo, hhi⟩
    have hk0 : 0 ≤ (k : ℝ) / ((k : ℝ) + 1) := by positivity
    have hk1 : (k : ℝ) / ((k : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith, by nlinarith⟩
  · have hlim : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 1) := by
      have hrew : (fun k : ℕ ↦ (k : ℝ) / ((k : ℝ) + 1)) = fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 1) := by
        ext k; have : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp; ring
      rw [hrew]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa using hlim.smul_const x

/-- Entrywise `ℓ_1` sum-of-entries norm `∑ j, |v j|` on `Fin g → ℝ` for Warcraft cost grids. -/
def warcraftEntryNorm {g : ℕ} (v : Fin g → ℝ) : ℝ :=
  ∑ j : Fin g, |v j|

lemma warcraftEntryNorm_def {g : ℕ} (v : Fin g → ℝ) :
    warcraftEntryNorm v = ∑ j : Fin g, |v j| := by rfl

@[grind =] lemma warcraftEntryNorm_apply {g : ℕ} (v : Fin g → ℝ) :
    warcraftEntryNorm v = ∑ j : Fin g, |v j| := by rfl

/-- Path traversal cost `‖costmap w ⊙ path‖_C` of `path` along map `w`. -/
def warcraftCostPath {W : Type*} {g : ℕ} (costmap : W → Fin g → ℝ) (w : W)
    (path : Fin g → ℝ) : ℝ :=
  warcraftEntryNorm fun j ↦ costmap w j * path j

lemma warcraftCostPath_def {W : Type*} {g : ℕ} (costmap : W → Fin g → ℝ) (w : W)
    (path : Fin g → ℝ) :
    warcraftCostPath costmap w path = warcraftEntryNorm fun j ↦ costmap w j * path j := by rfl

@[grind =] lemma warcraftCostPath_apply {W : Type*} {g : ℕ} (costmap : W → Fin g → ℝ) (w : W)
    (path : Fin g → ℝ) :
    warcraftCostPath costmap w path = warcraftEntryNorm fun j ↦ costmap w j * path j := by rfl

/-- When both `costmap w` and `path` have nonnegative entries, `warcraftCostPath` equals the raw
dot product `∑ j, costmap w j * path j`. -/
theorem warcraftCostPath_of_nonneg {W : Type*} {g : ℕ} {costmap : W → Fin g → ℝ} {w : W}
    {path : Fin g → ℝ} (hc : 0 ≤ costmap w) (hp : 0 ≤ path) :
    warcraftCostPath costmap w path = ∑ j : Fin g, costmap w j * path j := by
  rw [warcraftCostPath_def, warcraftEntryNorm]
  exact Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (mul_nonneg (hc j) (hp j))

/-- Latent-space Warcraft surrogate packing `x` and `costmap (warcraft x)` into
`EuclideanSpace ℝ (Fin (n + g))`. -/
noncomputable def warcraftSurrogate {W : Type*} {n g : ℕ}
    (warcraft : EuclideanSpace ℝ (Fin n) → W) (costmap : W → Fin g → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + g)) :=
  WithLp.toLp 2 (Fin.append x.ofLp (costmap (warcraft x)))

lemma warcraftSurrogate_def {W : Type*} {n g : ℕ}
    (warcraft : EuclideanSpace ℝ (Fin n) → W) (costmap : W → Fin g → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    warcraftSurrogate warcraft costmap x =
      WithLp.toLp 2 (Fin.append x.ofLp (costmap (warcraft x))) := by rfl

@[grind =] lemma warcraftSurrogate_apply {W : Type*} {n g : ℕ}
    (warcraft : EuclideanSpace ℝ (Fin n) → W) (costmap : W → Fin g → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (k : Fin (n + g)) :
    warcraftSurrogate warcraft costmap x k =
      Fin.append x.ofLp (costmap (warcraft x)) k := by rfl

@[simp, grind =] lemma firstBlock_warcraftSurrogate {W : Type*} {n g : ℕ}
    (warcraft : EuclideanSpace ℝ (Fin n) → W) (costmap : W → Fin g → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    firstBlock (warcraftSurrogate warcraft costmap x) = x := by
  simp [warcraftSurrogate_def]

@[simp, grind =] lemma secondBlock_warcraftSurrogate {W : Type*} {n g : ℕ}
    (warcraft : EuclideanSpace ℝ (Fin n) → W) (costmap : W → Fin g → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    secondBlock (warcraftSurrogate warcraft costmap x) =
      WithLp.toLp 2 (costmap (warcraft x)) := by
  simp [warcraftSurrogate_def]

/-- Counterfactual Warcraft proximity objective
`-(‖firstBlock y - xIni‖ ^ 2 + warcraftEntryNorm ((secondBlock y).ofLp - cIni) ^ 2)`. -/
noncomputable def warcraftGoal {n g : ℕ} (xIni : EuclideanSpace ℝ (Fin n)) (cIni : Fin g → ℝ)
    (y : EuclideanSpace ℝ (Fin (n + g))) : ℝ :=
  -(‖firstBlock y - xIni‖ ^ 2 + warcraftEntryNorm ((secondBlock y).ofLp - cIni) ^ 2)

lemma warcraftGoal_def {n g : ℕ} (xIni : EuclideanSpace ℝ (Fin n)) (cIni : Fin g → ℝ)
    (y : EuclideanSpace ℝ (Fin (n + g))) :
    warcraftGoal xIni cIni y =
      -(‖firstBlock y - xIni‖ ^ 2 + warcraftEntryNorm ((secondBlock y).ofLp - cIni) ^ 2) := by rfl

@[grind =] lemma warcraftGoal_apply {n g : ℕ} (xIni : EuclideanSpace ℝ (Fin n)) (cIni : Fin g → ℝ)
    (y : EuclideanSpace ℝ (Fin (n + g))) :
    warcraftGoal xIni cIni y =
      -(‖firstBlock y - xIni‖ ^ 2 + warcraftEntryNorm ((secondBlock y).ofLp - cIni) ^ 2) := by rfl

/-- Two-component Warcraft constraint encoding latent spherical-shell credibility
`|‖x‖ - √n| ≤ 1` and the `ε`-relative path-cost preference. -/
noncomputable def warcraftConstraint {n g : ℕ} (ε : ℝ) (pSharp pIni : Fin g → ℝ)
    (y : EuclideanSpace ℝ (Fin (n + g))) : Fin 2 → ℝ :=
  ![(‖firstBlock y‖ - Real.sqrt n - 1) * (‖firstBlock y‖ - Real.sqrt n + 1),
    (1 + ε) * warcraftEntryNorm (fun j ↦ secondBlock y j * pSharp j) -
      warcraftEntryNorm (fun j ↦ secondBlock y j * pIni j)]

lemma warcraftConstraint_def {n g : ℕ} (ε : ℝ) (pSharp pIni : Fin g → ℝ)
    (y : EuclideanSpace ℝ (Fin (n + g))) :
    warcraftConstraint ε pSharp pIni y =
      ![(‖firstBlock y‖ - Real.sqrt n - 1) * (‖firstBlock y‖ - Real.sqrt n + 1),
        (1 + ε) * warcraftEntryNorm (fun j ↦ secondBlock y j * pSharp j) -
          warcraftEntryNorm (fun j ↦ secondBlock y j * pIni j)] := by rfl

@[simp, grind =] lemma warcraftConstraint_apply {n g : ℕ} (ε : ℝ) (pSharp pIni : Fin g → ℝ)
    (y : EuclideanSpace ℝ (Fin (n + g))) (i : Fin 2) :
    warcraftConstraint ε pSharp pIni y i =
      ![(‖firstBlock y‖ - Real.sqrt n - 1) * (‖firstBlock y‖ - Real.sqrt n + 1),
        (1 + ε) * warcraftEntryNorm (fun j ↦ secondBlock y j * pSharp j) -
          warcraftEntryNorm (fun j ↦ secondBlock y j * pIni j)] i := by rfl

@[simp, grind =] lemma warcraftGoal_surrogate_apply {W : Type*} {n g : ℕ}
    (warcraft : EuclideanSpace ℝ (Fin n) → W) (costmap : W → Fin g → ℝ)
    (xIni : EuclideanSpace ℝ (Fin n)) (cIni : Fin g → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    warcraftGoal xIni cIni (warcraftSurrogate warcraft costmap x) =
      -(‖x - xIni‖ ^ 2 + warcraftEntryNorm (costmap (warcraft x) - cIni) ^ 2) := by
  simp [warcraftGoal]

/-- Exact characterization of feasibility in the Counterfactual Warcraft Maps problem:
`warcraftConstraint ε pSharp pIni (warcraftSurrogate warcraft costmap x) ≤ 0` holds if and only if
`|‖x‖ - Real.sqrt n| ≤ 1` and
`(1 + ε) * warcraftCostPath costmap (warcraft x) pSharp ≤
  warcraftCostPath costmap (warcraft x) pIni`. -/
theorem warcraftConstraint_le_zero_iff {W : Type*} {n g : ℕ}
    (warcraft : EuclideanSpace ℝ (Fin n) → W) (costmap : W → Fin g → ℝ)
    (ε : ℝ) (pSharp pIni : Fin g → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    warcraftConstraint ε pSharp pIni (warcraftSurrogate warcraft costmap x) ≤ 0 ↔
      |‖x‖ - Real.sqrt n| ≤ 1 ∧
        (1 + ε) * warcraftCostPath costmap (warcraft x) pSharp ≤
          warcraftCostPath costmap (warcraft x) pIni := by
  have hshell : (‖x‖ - Real.sqrt n - 1) * (‖x‖ - Real.sqrt n + 1) ≤ 0 ↔
      |‖x‖ - Real.sqrt n| ≤ 1 := by
    rw [abs_le]
    set u : ℝ := ‖x‖ - Real.sqrt n
    exact ⟨fun h ↦ ⟨by nlinarith, by nlinarith⟩,
      fun ⟨hlo, hhi⟩ ↦ mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)⟩
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ i ↦ ?_⟩
  · have h0 := h 0
    simp only [warcraftConstraint_apply, firstBlock_warcraftSurrogate, Pi.zero_apply,
      Matrix.cons_val_zero] at h0
    exact hshell.mp h0
  · have h1 := h 1
    simp only [warcraftConstraint_apply, secondBlock_warcraftSurrogate, Pi.zero_apply,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    exact sub_nonpos.mp h1
  · fin_cases i
    · simp only [warcraftConstraint_apply, firstBlock_warcraftSurrogate, Pi.zero_apply]
      exact hshell.mpr h1
    · simp only [warcraftConstraint_apply, secondBlock_warcraftSurrogate, Pi.zero_apply]
      exact sub_nonpos.mpr h2

/-- Tank-specific energetic cost weight `1 + (3 / 4) * sin (2 * π * k / K)` in bio-diesel
production. -/
noncomputable def biodieselEnergyWeight (K k : ℕ) : ℝ :=
  1 + (3 / 4 : ℝ) * Real.sin (2 * Real.pi * (k : ℝ) / K)

lemma biodieselEnergyWeight_def (K k : ℕ) :
    biodieselEnergyWeight K k = 1 + (3 / 4 : ℝ) * Real.sin (2 * Real.pi * (k : ℝ) / K) := by rfl

@[grind =] lemma biodieselEnergyWeight_apply (K k : ℕ) :
    biodieselEnergyWeight K k = 1 + (3 / 4 : ℝ) * Real.sin (2 * Real.pi * (k : ℝ) / K) := by rfl

/-- Uniform positive lower bound `1 / 4 ≤ biodieselEnergyWeight K k` breaking tank symmetry while
keeping every tank energy cost strictly positive. -/
theorem quarter_le_biodieselEnergyWeight (K k : ℕ) :
    (1 / 4 : ℝ) ≤ biodieselEnergyWeight K k := by
  rw [biodieselEnergyWeight_def]
  linarith [Real.neg_one_le_sin (2 * Real.pi * (k : ℝ) / K)]

/-- Every tank energy weight `biodieselEnergyWeight K k` is strictly positive. -/
theorem biodieselEnergyWeight_pos (K k : ℕ) : 0 < biodieselEnergyWeight K k :=
  lt_of_lt_of_le (by norm_num) (quarter_le_biodieselEnergyWeight K k)

/-- Discretized `K`-tank bio-diesel PINN surrogate evaluating `pinn` at `N + 1` time steps
`(i * t_k / N, Q_k)` for each tank `k : Fin K` alongside the control pair `x = (t_k, Q_k)_k`. -/
noncomputable def biodieselDiscretizedSurrogate (K N : ℕ) (pinn : ℝ × ℝ → Fin 6 → ℝ)
    (x : Fin K → ℝ × ℝ) : (Fin K → Fin (N + 1) → Fin 6 → ℝ) × (Fin K → ℝ × ℝ) :=
  (fun k i ↦ pinn ((i : ℝ) * (x k).1 / N, (x k).2), x)

lemma biodieselDiscretizedSurrogate_def (K N : ℕ) (pinn : ℝ × ℝ → Fin 6 → ℝ)
    (x : Fin K → ℝ × ℝ) :
    biodieselDiscretizedSurrogate K N pinn x =
      (fun (k : Fin K) (i : Fin (N + 1)) ↦ pinn (((i : ℕ) : ℝ) * (x k).1 / N, (x k).2), x) := by
  rfl

@[simp, grind =] lemma biodieselDiscretizedSurrogate_fst (K N : ℕ) (pinn : ℝ × ℝ → Fin 6 → ℝ)
    (x : Fin K → ℝ × ℝ) (k : Fin K) (i : Fin (N + 1)) :
    (biodieselDiscretizedSurrogate K N pinn x).1 k i =
      pinn ((i : ℝ) * (x k).1 / N, (x k).2) := by rfl

@[simp, grind =] lemma biodieselDiscretizedSurrogate_snd (K N : ℕ) (pinn : ℝ × ℝ → Fin 6 → ℝ)
    (x : Fin K → ℝ × ℝ) :
    (biodieselDiscretizedSurrogate K N pinn x).2 = x := by rfl

/-- Multi-tank bio-diesel purity-ratio objective averaging the terminal methyl-ester fraction
`z_{(k, N, 4)} / ∑_{s < 5} z_{(k, N, s)}` across the `K` reactor tanks. -/
noncomputable def biodieselGoal {K N : ℕ}
    (zx : (Fin K → Fin (N + 1) → Fin 6 → ℝ) × (Fin K → ℝ × ℝ)) : ℝ :=
  (1 / (K : ℝ)) * ∑ k : Fin K,
    zx.1 k (Fin.last N) 4 / ∑ s : Fin 5, zx.1 k (Fin.last N) (Fin.castSucc s)

lemma biodieselGoal_def {K N : ℕ}
    (zx : (Fin K → Fin (N + 1) → Fin 6 → ℝ) × (Fin K → ℝ × ℝ)) :
    biodieselGoal zx =
      (1 / (K : ℝ)) * ∑ k : Fin K,
        zx.1 k (Fin.last N) 4 / ∑ s : Fin 5, zx.1 k (Fin.last N) (Fin.castSucc s) := by rfl

@[grind =] lemma biodieselGoal_apply {K N : ℕ}
    (zx : (Fin K → Fin (N + 1) → Fin 6 → ℝ) × (Fin K → ℝ × ℝ)) :
    biodieselGoal zx =
      (1 / (K : ℝ)) * ∑ k : Fin K,
        zx.1 k (Fin.last N) 4 / ∑ s : Fin 5, zx.1 k (Fin.last N) (Fin.castSucc s) := by rfl

/-- Combined bio-diesel constraint map enforcing total energy budget `≤ 300 * K`, control bounds
`t_k ∈ [0, 600]` and `Q_k ∈ [0, 12]`, nonnegativity of all five species concentrations, and
reactor temperature `≤ 65` across all tanks and discretized steps. -/
noncomputable def biodieselConstraint {K N : ℕ}
    (zx : (Fin K → Fin (N + 1) → Fin 6 → ℝ) × (Fin K → ℝ × ℝ)) :
    Unit ⊕ (Fin K × Fin 4) ⊕ (Fin K × Fin (N + 1) × Fin 6) → ℝ
  | Sum.inl () =>
      (∑ k : Fin K, biodieselEnergyWeight K k * (zx.2 k).2 * (zx.2 k).1) - 300 * (K : ℝ)
  | Sum.inr (Sum.inl (k, j)) =>
      ![-(zx.2 k).1, (zx.2 k).1 - 600, -(zx.2 k).2, (zx.2 k).2 - 12] j
  | Sum.inr (Sum.inr (k, i, u)) =>
      Fin.lastCases (zx.1 k i 5 - 65) (fun s : Fin 5 ↦ -zx.1 k i (Fin.castSucc s)) u

lemma biodieselConstraint_def {K N : ℕ}
    (zx : (Fin K → Fin (N + 1) → Fin 6 → ℝ) × (Fin K → ℝ × ℝ)) :
    biodieselConstraint zx = fun idx ↦ match idx with
      | Sum.inl () =>
          (∑ k : Fin K, biodieselEnergyWeight K k * (zx.2 k).2 * (zx.2 k).1) - 300 * (K : ℝ)
      | Sum.inr (Sum.inl (k, j)) =>
          ![-(zx.2 k).1, (zx.2 k).1 - 600, -(zx.2 k).2, (zx.2 k).2 - 12] j
      | Sum.inr (Sum.inr (k, i, u)) =>
          Fin.lastCases (zx.1 k i 5 - 65) (fun s : Fin 5 ↦ -zx.1 k i (Fin.castSucc s)) u := by
  ext idx
  rcases idx with ⟨⟩ | ⟨k, j⟩ | ⟨k, i, u⟩ <;> rfl

@[simp, grind =] lemma biodieselConstraint_inl {K N : ℕ}
    (zx : (Fin K → Fin (N + 1) → Fin 6 → ℝ) × (Fin K → ℝ × ℝ)) :
    biodieselConstraint zx (Sum.inl ()) =
      (∑ k : Fin K, biodieselEnergyWeight K k * (zx.2 k).2 * (zx.2 k).1) - 300 * (K : ℝ) := by rfl

@[simp, grind =] lemma biodieselConstraint_inr_inl {K N : ℕ}
    (zx : (Fin K → Fin (N + 1) → Fin 6 → ℝ) × (Fin K → ℝ × ℝ)) (k : Fin K) (j : Fin 4) :
    biodieselConstraint zx (Sum.inr (Sum.inl (k, j))) =
      ![-(zx.2 k).1, (zx.2 k).1 - 600, -(zx.2 k).2, (zx.2 k).2 - 12] j := by rfl

@[simp, grind =] lemma biodieselConstraint_inr_inr {K N : ℕ}
    (zx : (Fin K → Fin (N + 1) → Fin 6 → ℝ) × (Fin K → ℝ × ℝ))
    (k : Fin K) (i : Fin (N + 1)) (u : Fin 6) :
    biodieselConstraint zx (Sum.inr (Sum.inr (k, i, u))) =
      Fin.lastCases (zx.1 k i 5 - 65) (fun s : Fin 5 ↦ -zx.1 k i (Fin.castSucc s)) u := by rfl

/-- When `N ≠ 0`, `biodieselGoal` composed with `biodieselDiscretizedSurrogate` recovers the exact
end-of-reaction purity-ratio objective at `(t_k, Q_k)`. -/
theorem biodieselGoal_surrogate_eq {K N : ℕ} [NeZero N] (pinn : ℝ × ℝ → Fin 6 → ℝ)
    (x : Fin K → ℝ × ℝ) :
    biodieselGoal (biodieselDiscretizedSurrogate K N pinn x) =
      (1 / (K : ℝ)) * ∑ k : Fin K,
        pinn (x k) 4 / ∑ s : Fin 5, pinn (x k) (Fin.castSucc s) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp only [biodieselGoal_def, biodieselDiscretizedSurrogate_fst, Fin.val_last,
    mul_div_cancel_left₀ _ hN, Prod.mk.eta]

/-- Active-subspace independence of `biodieselGoal`: its value depends solely on the five terminal
species concentrations `(zx.1 k (Fin.last N) (Fin.castSucc s))_{k, s}` and is invariant under
arbitrary changes to `zx.2`, to all intermediate steps `i < Fin.last N`, and to terminal
temperatures `zx.1 k (Fin.last N) 5`. -/
theorem biodieselGoal_eq_of_terminal_species_eq {K N : ℕ}
    {zx₁ zx₂ : (Fin K → Fin (N + 1) → Fin 6 → ℝ) × (Fin K → ℝ × ℝ)}
    (h : ∀ (k : Fin K) (s : Fin 5),
      zx₁.1 k (Fin.last N) (Fin.castSucc s) = zx₂.1 k (Fin.last N) (Fin.castSucc s)) :
    biodieselGoal zx₁ = biodieselGoal zx₂ := by
  have h4 : ∀ k : Fin K, zx₁.1 k (Fin.last N) 4 = zx₂.1 k (Fin.last N) 4 :=
    fun k ↦ h k ⟨4, by decide⟩
  simp only [biodieselGoal_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [h4 k]
  congr 1
  exact Finset.sum_congr rfl fun s _ ↦ h k s

/-- Exact characterization of the discretized bio-diesel constraints:
`biodieselConstraint (biodieselDiscretizedSurrogate K N pinn x) ≤ 0` holds if and only if the
total energy budget, control box bounds, species nonnegativity, and `65 °C` temperature cap all
hold at every tank and discretized time step. -/
theorem biodieselConstraint_le_zero_iff {K N : ℕ} (pinn : ℝ × ℝ → Fin 6 → ℝ)
    (x : Fin K → ℝ × ℝ) :
    biodieselConstraint (biodieselDiscretizedSurrogate K N pinn x) ≤ 0 ↔
      (∑ k : Fin K, biodieselEnergyWeight K k * (x k).2 * (x k).1 ≤ 300 * (K : ℝ)) ∧
      (∀ k : Fin K, (x k).1 ∈ Set.Icc 0 600) ∧
      (∀ k : Fin K, (x k).2 ∈ Set.Icc 0 12) ∧
      (∀ (k : Fin K) (i : Fin (N + 1)) (s : Fin 5),
        0 ≤ pinn ((i : ℝ) * (x k).1 / N, (x k).2) (Fin.castSucc s)) ∧
      (∀ (k : Fin K) (i : Fin (N + 1)),
        pinn ((i : ℝ) * (x k).1 / N, (x k).2) 5 ≤ 65) := by
  constructor
  · intro h
    refine ⟨?_, fun k ↦ ⟨?_, ?_⟩, fun k ↦ ⟨?_, ?_⟩, fun k i s ↦ ?_, fun k i ↦ ?_⟩
    · have h0 := h (Sum.inl ())
      simp only [biodieselConstraint_inl, biodieselDiscretizedSurrogate_snd, Pi.zero_apply] at h0
      linarith
    · have h0 := h (Sum.inr (Sum.inl (k, 0)))
      simp only [biodieselConstraint_inr_inl, biodieselDiscretizedSurrogate_snd,
        Pi.zero_apply] at h0
      change -(x k).1 ≤ 0 at h0
      linarith
    · have h1 := h (Sum.inr (Sum.inl (k, 1)))
      simp only [biodieselConstraint_inr_inl, biodieselDiscretizedSurrogate_snd,
        Pi.zero_apply] at h1
      change (x k).1 - 600 ≤ 0 at h1
      linarith
    · have h2 := h (Sum.inr (Sum.inl (k, 2)))
      simp only [biodieselConstraint_inr_inl, biodieselDiscretizedSurrogate_snd,
        Pi.zero_apply] at h2
      change -(x k).2 ≤ 0 at h2
      linarith
    · have h3 := h (Sum.inr (Sum.inl (k, 3)))
      simp only [biodieselConstraint_inr_inl, biodieselDiscretizedSurrogate_snd,
        Pi.zero_apply] at h3
      change (x k).2 - 12 ≤ 0 at h3
      linarith
    · have hs := h (Sum.inr (Sum.inr (k, i, Fin.castSucc s)))
      simp only [biodieselConstraint_inr_inr, biodieselDiscretizedSurrogate_fst,
        Fin.lastCases_castSucc, Pi.zero_apply] at hs
      linarith
    · have h5 := h (Sum.inr (Sum.inr (k, i, Fin.last 5)))
      simp only [biodieselConstraint_inr_inr, biodieselDiscretizedSurrogate_fst,
        Fin.lastCases_last, Pi.zero_apply] at h5
      exact sub_nonpos.mp h5
  · rintro ⟨henergy, ht, hQ, hspec, htemp⟩ idx
    rcases idx with u | ⟨k, j⟩ | ⟨k, i, u⟩
    · cases u
      simp only [biodieselConstraint_inl, biodieselDiscretizedSurrogate_snd, Pi.zero_apply]
      linarith
    · fin_cases j <;>
        simp only [biodieselConstraint_inr_inl, biodieselDiscretizedSurrogate_snd, Pi.zero_apply]
      · change -(x k).1 ≤ 0; linarith [(ht k).1]
      · change (x k).1 - 600 ≤ 0; linarith [(ht k).2]
      · change -(x k).2 ≤ 0; linarith [(hQ k).1]
      · change (x k).2 - 12 ≤ 0; linarith [(hQ k).2]
    · refine Fin.lastCases ?_ (fun s ↦ ?_) u
      · simp only [biodieselConstraint_inr_inr, biodieselDiscretizedSurrogate_fst,
          Fin.lastCases_last, Pi.zero_apply]
        exact sub_nonpos.mpr (htemp k i)
      · simp only [biodieselConstraint_inr_inr, biodieselDiscretizedSurrogate_fst,
          Fin.lastCases_castSucc, Pi.zero_apply]
        linarith [hspec k i s]

end Applications

end Papers.arxiv_2510_01461
