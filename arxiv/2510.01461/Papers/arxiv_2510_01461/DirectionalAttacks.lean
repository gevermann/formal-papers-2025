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

public import Papers.arxiv_2510_01461.Defs

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Directional Neural Network Attacks and Local Ascent Guarantees

Formalization of counterfactual alignment, targeted and directional neural network attacks, standard
and well-suited losses, subspace-projected attacks, attack operators, and the local ascent
guarantee (`careful_attack_yields_ascent_direction`) from Pierre-Yves Bouchet and Thibaut Vidal,
*Optimization by Directional Attacks: Solving Problems with Neural Network Surrogates*
(`arXiv:2510.01461`, Sections 1 and 3.1.2–3.2.1). Remarks 3–6 live in
`Papers.arxiv_2510_01461.AttackRemarks`.
-/

public section

namespace Papers.arxiv_2510_01461

open scoped InnerProductSpace Topology

/-! ### Counterfactual alignment (Section 1) -/

section Counterfactual
variable {X α : Type*} [SeminormedAddCommGroup X] {m : ℕ}

/-- Augmented surrogate `(Φ x, ‖x - xIni‖ ^ 2)` in `EuclideanSpace ℝ (Fin (m + 1))`. -/
noncomputable def counterfactualSurrogate (Φ : X → EuclideanSpace ℝ (Fin m)) (xIni x : X) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (Φ x).ofLp (‖x - xIni‖ ^ 2))
lemma counterfactualSurrogate_def (Φ : X → EuclideanSpace ℝ (Fin m)) (xIni x : X) :
    counterfactualSurrogate Φ xIni x =
      WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (Φ x).ofLp (‖x - xIni‖ ^ 2)) := by rfl
@[simp, grind =] lemma counterfactualSurrogate_apply (Φ : X → EuclideanSpace ℝ (Fin m))
    (xIni x : X) (i : Fin (m + 1)) : counterfactualSurrogate Φ xIni x i =
      Fin.snoc (α := fun _ ↦ ℝ) (Φ x).ofLp (‖x - xIni‖ ^ 2) i := by rfl

/-- Linear goal functional `-z (Fin.last m)` for counterfactual composite maximization. -/
def counterfactualGoal (z : EuclideanSpace ℝ (Fin (m + 1))) : ℝ := -z (Fin.last m)
lemma counterfactualGoal_def (z : EuclideanSpace ℝ (Fin (m + 1))) :
    counterfactualGoal z = -z (Fin.last m) := by rfl
@[grind =] lemma counterfactualGoal_apply (z : EuclideanSpace ℝ (Fin (m + 1))) :
    counterfactualGoal z = -z (Fin.last m) := by rfl

/-- Single-component constraint `(1 + ε) * g y ySharp - g y yStarIni` on the `Fin m` prefix. -/
noncomputable def counterfactualConstraint (g : EuclideanSpace ℝ (Fin m) → α → ℝ) (ε : ℝ)
    (ySharp yStarIni : α) (z : EuclideanSpace ℝ (Fin (m + 1))) : Fin 1 → ℝ :=
  fun _ ↦ (1 + ε) * g (WithLp.toLp 2 (Fin.init z.ofLp)) ySharp -
    g (WithLp.toLp 2 (Fin.init z.ofLp)) yStarIni
lemma counterfactualConstraint_def (g : EuclideanSpace ℝ (Fin m) → α → ℝ) (ε : ℝ)
    (ySharp yStarIni : α) (z : EuclideanSpace ℝ (Fin (m + 1))) :
    counterfactualConstraint g ε ySharp yStarIni z =
      fun _ ↦ (1 + ε) * g (WithLp.toLp 2 (Fin.init z.ofLp)) ySharp -
        g (WithLp.toLp 2 (Fin.init z.ofLp)) yStarIni := by rfl
@[simp, grind =] lemma counterfactualConstraint_apply (g : EuclideanSpace ℝ (Fin m) → α → ℝ)
    (ε : ℝ) (ySharp yStarIni : α) (z : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin 1) :
    counterfactualConstraint g ε ySharp yStarIni z i =
      (1 + ε) * g (WithLp.toLp 2 (Fin.init z.ofLp)) ySharp -
        g (WithLp.toLp 2 (Fin.init z.ofLp)) yStarIni := by rfl

@[simp, grind =] lemma counterfactualGoal_surrogate_apply (Φ : X → EuclideanSpace ℝ (Fin m))
    (xIni x : X) : counterfactualGoal (counterfactualSurrogate Φ xIni x) = -‖x - xIni‖ ^ 2 := by
  simp [counterfactualGoal_def]

@[grind =] lemma mem_feasibleSet_counterfactual_iff {Φ : X → EuclideanSpace ℝ (Fin m)} {xIni : X}
    {g : EuclideanSpace ℝ (Fin m) → α → ℝ} {ε : ℝ} {ySharp yStarIni : α} {x : X} :
    x ∈ feasibleSet (counterfactualSurrogate Φ xIni)
      (counterfactualConstraint g ε ySharp yStarIni) ↔
        (1 + ε) * g (Φ x) ySharp ≤ g (Φ x) yStarIni := by
  rw [mem_feasibleSet_iff]
  refine ⟨fun h ↦ sub_nonpos.mp ?_, fun h _ ↦ ?_⟩
  · simpa [counterfactualSurrogate_def, Fin.init_snoc] using h 0
  · simpa [counterfactualSurrogate_def, Fin.init_snoc] using sub_nonpos.mpr h

/-- Continuity of `counterfactualSurrogate Φ xIni` whenever `Φ` is continuous. -/
theorem continuous_counterfactualSurrogate {Φ : X → EuclideanSpace ℝ (Fin m)} (hΦ : Continuous Φ)
    (xIni : X) : Continuous (counterfactualSurrogate Φ xIni) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  refine Fin.lastCases (motive := fun i ↦
      Continuous fun x : X ↦ Fin.snoc (α := fun _ ↦ ℝ) (Φ x).ofLp (‖x - xIni‖ ^ 2) i)
    ?_ (fun j ↦ ?_) i
  · simp only [Fin.snoc_last]; exact (((continuous_id' (X := X)).sub continuous_const).norm).pow 2
  · have hj : (fun x : X ↦ (Φ x).ofLp j) = (fun v : Fin m → ℝ ↦ v j) ∘ (WithLp.ofLp ∘ Φ) := rfl
    simpa only [Fin.snoc_castSucc, hj] using
      (continuous_apply j).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ)).comp hΦ)

/-- `counterfactualGoal` is differentiable everywhere over `ℝ`. -/
theorem differentiable_counterfactualGoal : Differentiable ℝ (counterfactualGoal (m := m)) := by
  have heq : counterfactualGoal (m := m) =
      ⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1)))
        (-EuclideanSpace.single (Fin.last m) (1 : ℝ))) := by
    ext z; simp [counterfactualGoal_def, InnerProductSpace.toDual_apply_apply,
      EuclideanSpace.inner_single_left]
  rw [heq]; exact fun _ ↦
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1))) _).hasFDerivAt.differentiableAt

/-- Alignment of the $\varepsilon$-relative counterfactual problem with composite maximization. -/
theorem isGlobalSolution_counterfactual_iff {Φ : X → EuclideanSpace ℝ (Fin m)} {xIni : X}
    {g : EuclideanSpace ℝ (Fin m) → α → ℝ} {ε : ℝ} {ySharp yStarIni : α} {xStar : X} :
    IsGlobalSolution (counterfactualSurrogate Φ xIni) counterfactualGoal
      (counterfactualConstraint g ε ySharp yStarIni) xStar ↔
        (1 + ε) * g (Φ xStar) ySharp ≤ g (Φ xStar) yStarIni ∧
          IsMinOn (fun x ↦ ‖x - xIni‖ ^ 2)
            {x | (1 + ε) * g (Φ x) ySharp ≤ g (Φ x) yStarIni} xStar := by
  have hset : feasibleSet (counterfactualSurrogate Φ xIni)
      (counterfactualConstraint g ε ySharp yStarIni) =
        {x | (1 + ε) * g (Φ x) ySharp ≤ g (Φ x) yStarIni} := by
    ext x; exact mem_feasibleSet_counterfactual_iff
  rw [isGlobalSolution_iff, hset]
  refine and_congr_right fun _ ↦ ⟨fun hmax x hx ↦ ?_, fun hmin x hx ↦ ?_⟩
  · simpa only [Function.comp_apply, counterfactualGoal_surrogate_apply, neg_le_neg_iff]
      using hmax hx
  · simp only [Function.comp_apply, counterfactualGoal_surrogate_apply, neg_le_neg_iff]
    exact hmin hx

end Counterfactual

/-! ### Targeted and directional neural network attacks (Section 3.1.2) -/

section Attacks
variable {m : ℕ}

/-- Differential surrogate `(diffNN Φ x) d = Φ (x + d) - Φ x`. -/
def diffNN {X : Type*} [Add X] (Φ : X → EuclideanSpace ℝ (Fin m)) (x d : X) :
    EuclideanSpace ℝ (Fin m) := Φ (x + d) - Φ x
lemma diffNN_def {X : Type*} [Add X] (Φ : X → EuclideanSpace ℝ (Fin m)) (x d : X) :
    diffNN Φ x d = Φ (x + d) - Φ x := by rfl
@[grind =] lemma diffNN_apply {X : Type*} [Add X] (Φ : X → EuclideanSpace ℝ (Fin m)) (x d : X) :
    diffNN Φ x d = Φ (x + d) - Φ x := by rfl
@[simp, grind =] lemma diffNN_zero {X : Type*} [AddZeroClass X]
    (Φ : X → EuclideanSpace ℝ (Fin m)) (x : X) : diffNN Φ x 0 = 0 := by simp [diffNN_def]
@[simp, grind =] lemma add_diffNN_eq {X : Type*} [Add X]
    (Φ : X → EuclideanSpace ℝ (Fin m)) (x d : X) : Φ x + diffNN Φ x d = Φ (x + d) := by
  rw [diffNN_def]; exact add_sub_cancel (Φ x) (Φ (x + d))

/-- Continuity of `diffNN Φ x` when `Φ` is continuous and left translation is continuous. -/
theorem continuous_diffNN {X : Type*} [TopologicalSpace X] [Add X] [ContinuousConstVAdd X X]
    {Φ : X → EuclideanSpace ℝ (Fin m)} (hΦ : Continuous Φ) (x : X) :
    Continuous (diffNN Φ x) := by
  rw [funext (diffNN_def Φ x)]; exact (hΦ.comp (continuous_const_vadd x)).sub continuous_const

/-- Normalized direction `‖u‖⁻¹ • u` in `EuclideanSpace ℝ (Fin m)` (`0` when `u = 0`). -/
noncomputable def normalizedDir (u : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  if u = 0 then 0 else ‖u‖⁻¹ • u
lemma normalizedDir_def (u : EuclideanSpace ℝ (Fin m)) :
    normalizedDir u = if u = 0 then 0 else ‖u‖⁻¹ • u := by rfl
@[grind =] lemma normalizedDir_apply (u : EuclideanSpace ℝ (Fin m)) :
    normalizedDir u = if u = 0 then 0 else ‖u‖⁻¹ • u := by rfl
/-- `normalizedDir u` coincides unconditionally with `‖u‖⁻¹ • u`. -/
theorem normalizedDir_eq_inv_norm_smul (u : EuclideanSpace ℝ (Fin m)) :
    normalizedDir u = ‖u‖⁻¹ • u := by by_cases hu : u = 0 <;> simp [normalizedDir_def, hu]
@[simp, grind =] lemma normalizedDir_zero :
    normalizedDir (0 : EuclideanSpace ℝ (Fin m)) = 0 := by simp [normalizedDir_def]
lemma normalizedDir_of_ne_zero {u : EuclideanSpace ℝ (Fin m)} (hu : u ≠ 0) :
    normalizedDir u = ‖u‖⁻¹ • u := by simp [normalizedDir_def, hu]

/-- For any nonzero vector `u`, `normalizedDir u` has unit Euclidean norm. -/
theorem norm_normalizedDir_of_ne_zero {u : EuclideanSpace ℝ (Fin m)} (hu : u ≠ 0) :
    ‖normalizedDir u‖ = 1 := by
  rw [normalizedDir_of_ne_zero hu, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

/-- `‖normalizedDir u‖ ≤ 1` for every `u : EuclideanSpace ℝ (Fin m)`. -/
theorem norm_normalizedDir_le_one (u : EuclideanSpace ℝ (Fin m)) : ‖normalizedDir u‖ ≤ 1 := by
  by_cases hu : u = 0; · simp [hu]
  · exact (norm_normalizedDir_of_ne_zero hu).le

section AttackSets
variable {X : Type*} [PseudoMetricSpace X] [Zero X] [Add X] {p : ℕ}
  (Φ : X → EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ)

/-- Feasible targeted attacks on `Φ` at `x` within `Metric.closedBall 0 r`. -/
def feasibleTargetedAttackSet (_L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : X) (r : ℝ) (_y : EuclideanSpace ℝ (Fin m)) : Set X :=
  {d ∈ Metric.closedBall 0 r | c (Φ (x + d)) ≤ 0}

/-- Successful targeted attacks on `Φ` at `x` of radius `r` and target `y`. -/
def successfulTargetedAttackSet (L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : X) (r : ℝ) (y : EuclideanSpace ℝ (Fin m)) : Set X :=
  {d ∈ feasibleTargetedAttackSet Φ c L x r y | L (Φ (x + d)) y < L (Φ x) y}

/-- Optimal targeted attacks on `Φ` at `x` of radius `r` and target `y`. -/
def optimalTargetedAttackSet (L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : X) (r : ℝ) (y : EuclideanSpace ℝ (Fin m)) : Set X :=
  {d ∈ feasibleTargetedAttackSet Φ c L x r y |
    IsMinOn (fun d' ↦ L (Φ (x + d')) y) (feasibleTargetedAttackSet Φ c L x r y) d}

/-- Feasible directional attacks of `Φ` at `x` of radius `r` in output direction `_u`. -/
def feasibleAttackSet (_L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : X) (r : ℝ) (_u : EuclideanSpace ℝ (Fin m)) : Set X :=
  {d ∈ Metric.closedBall 0 r | c (Φ x + diffNN Φ x d) ≤ 0}

/-- Successful directional attacks of `Φ` at `x` of radius `r` in output direction `u`. -/
def successfulAttackSet (L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : X) (r : ℝ) (u : EuclideanSpace ℝ (Fin m)) : Set X :=
  {d ∈ feasibleAttackSet Φ c L x r u |
    L (diffNN Φ x d) (normalizedDir u) < L (diffNN Φ x 0) (normalizedDir u)}

/-- Optimal directional attacks of `Φ` at `x` of radius `r` in output direction `u`. -/
def optimalAttackSet (L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : X) (r : ℝ) (u : EuclideanSpace ℝ (Fin m)) : Set X :=
  {d ∈ feasibleAttackSet Φ c L x r u |
    IsMinOn (fun d' ↦ L (diffNN Φ x d') (normalizedDir u)) (feasibleAttackSet Φ c L x r u) d}

section AttackDefs
variable (L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ) (x : X) (r : ℝ)

lemma feasibleTargetedAttackSet_def (y : EuclideanSpace ℝ (Fin m)) :
    feasibleTargetedAttackSet Φ c L x r y = {d ∈ Metric.closedBall 0 r | c (Φ (x + d)) ≤ 0} := by
  rfl
lemma successfulTargetedAttackSet_def (y : EuclideanSpace ℝ (Fin m)) :
    successfulTargetedAttackSet Φ c L x r y =
      {d ∈ feasibleTargetedAttackSet Φ c L x r y | L (Φ (x + d)) y < L (Φ x) y} := by rfl
lemma optimalTargetedAttackSet_def (y : EuclideanSpace ℝ (Fin m)) :
    optimalTargetedAttackSet Φ c L x r y =
      {d ∈ feasibleTargetedAttackSet Φ c L x r y |
        IsMinOn (fun d' ↦ L (Φ (x + d')) y) (feasibleTargetedAttackSet Φ c L x r y) d} := by rfl
lemma feasibleAttackSet_def (u : EuclideanSpace ℝ (Fin m)) :
    feasibleAttackSet Φ c L x r u =
      {d ∈ Metric.closedBall 0 r | c (Φ x + diffNN Φ x d) ≤ 0} := by rfl
lemma successfulAttackSet_def (u : EuclideanSpace ℝ (Fin m)) :
    successfulAttackSet Φ c L x r u =
      {d ∈ feasibleAttackSet Φ c L x r u |
        L (diffNN Φ x d) (normalizedDir u) < L (diffNN Φ x 0) (normalizedDir u)} := by rfl
lemma optimalAttackSet_def (u : EuclideanSpace ℝ (Fin m)) :
    optimalAttackSet Φ c L x r u =
      {d ∈ feasibleAttackSet Φ c L x r u |
        IsMinOn (fun d' ↦ L (diffNN Φ x d') (normalizedDir u))
          (feasibleAttackSet Φ c L x r u) d} := by rfl

/-- Every successful directional attack is a feasible directional attack. -/
theorem successfulAttackSet_subset_feasibleAttackSet (u : EuclideanSpace ℝ (Fin m)) :
    successfulAttackSet Φ c L x r u ⊆ feasibleAttackSet Φ c L x r u := by
  intro d hd; rw [successfulAttackSet_def] at hd; exact hd.1

/-- Every optimal directional attack is a feasible directional attack. -/
theorem optimalAttackSet_subset_feasibleAttackSet (u : EuclideanSpace ℝ (Fin m)) :
    optimalAttackSet Φ c L x r u ⊆ feasibleAttackSet Φ c L x r u := by
  intro d hd; rw [optimalAttackSet_def] at hd; exact hd.1

end AttackDefs
end AttackSets

section AttackSetMem
variable {X : Type*} [PseudoMetricSpace X] [Zero X] [Add X] {p : ℕ}
  {Φ : X → EuclideanSpace ℝ (Fin m)} {c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ}
  {L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ} {x : X} {r : ℝ}

@[simp, grind =] lemma mem_feasibleTargetedAttackSet_iff {y : EuclideanSpace ℝ (Fin m)} {d : X} :
    d ∈ feasibleTargetedAttackSet Φ c L x r y ↔
      d ∈ Metric.closedBall 0 r ∧ c (Φ (x + d)) ≤ 0 := by rw [feasibleTargetedAttackSet_def]; rfl
@[simp, grind =] lemma mem_successfulTargetedAttackSet_iff {y : EuclideanSpace ℝ (Fin m)} {d : X} :
    d ∈ successfulTargetedAttackSet Φ c L x r y ↔
      d ∈ feasibleTargetedAttackSet Φ c L x r y ∧ L (Φ (x + d)) y < L (Φ x) y := by
  rw [successfulTargetedAttackSet_def]; rfl
@[simp, grind =] lemma mem_optimalTargetedAttackSet_iff {y : EuclideanSpace ℝ (Fin m)} {d : X} :
    d ∈ optimalTargetedAttackSet Φ c L x r y ↔
      d ∈ feasibleTargetedAttackSet Φ c L x r y ∧
        IsMinOn (fun d' ↦ L (Φ (x + d')) y) (feasibleTargetedAttackSet Φ c L x r y) d := by
  rw [optimalTargetedAttackSet_def]; rfl
@[simp, grind =] lemma mem_feasibleAttackSet_iff {u : EuclideanSpace ℝ (Fin m)} {d : X} :
    d ∈ feasibleAttackSet Φ c L x r u ↔
      d ∈ Metric.closedBall 0 r ∧ c (Φ x + diffNN Φ x d) ≤ 0 := by rw [feasibleAttackSet_def]; rfl
@[simp, grind =] lemma mem_successfulAttackSet_iff {u : EuclideanSpace ℝ (Fin m)} {d : X} :
    d ∈ successfulAttackSet Φ c L x r u ↔
      d ∈ feasibleAttackSet Φ c L x r u ∧
        L (diffNN Φ x d) (normalizedDir u) < L (diffNN Φ x 0) (normalizedDir u) := by
  rw [successfulAttackSet_def]; rfl
@[simp, grind =] lemma mem_optimalAttackSet_iff {u : EuclideanSpace ℝ (Fin m)} {d : X} :
    d ∈ optimalAttackSet Φ c L x r u ↔
      d ∈ feasibleAttackSet Φ c L x r u ∧
        IsMinOn (fun d' ↦ L (diffNN Φ x d') (normalizedDir u))
          (feasibleAttackSet Φ c L x r u) d := by rw [optimalAttackSet_def]; rfl

end AttackSetMem

section AttackReductions
variable {X : Type*} [PseudoMetricSpace X] [AddZeroClass X] {p : ℕ}
  (Φ : X → EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ)
  (L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
  (x : X) (r : ℝ) (u : EuclideanSpace ℝ (Fin m))

/-- Reduction of feasible directional attacks on `Φ` at `x` to targeted attacks on `diffNN Φ x`. -/
theorem feasibleAttackSet_eq_feasibleTargetedAttackSet :
    feasibleAttackSet Φ c L x r u =
      feasibleTargetedAttackSet (diffNN Φ x) (fun w ↦ c (Φ x + w)) L 0 r (normalizedDir u) := by
  ext d; simp

/-- Reduction of successful directional attacks on `Φ` at `x` to targeted attacks on `diffNN Φ x`.
-/
theorem successfulAttackSet_eq_successfulTargetedAttackSet :
    successfulAttackSet Φ c L x r u =
      successfulTargetedAttackSet (diffNN Φ x) (fun w ↦ c (Φ x + w)) L 0 r (normalizedDir u) := by
  ext d; simp

/-- Reduction of optimal directional attacks on `Φ` at `x` to targeted attacks on `diffNN Φ x`. -/
theorem optimalAttackSet_eq_optimalTargetedAttackSet :
    optimalAttackSet Φ c L x r u =
      optimalTargetedAttackSet (diffNN Φ x) (fun w ↦ c (Φ x + w)) L 0 r (normalizedDir u) := by
  ext d; simp [feasibleAttackSet_eq_feasibleTargetedAttackSet]

end AttackReductions

/-- If `x` is feasible and `0 ≤ r`, then `0` belongs to `feasibleAttackSet Φ c L x r u`. -/
theorem zero_mem_feasibleAttackSet {X : Type*} [PseudoMetricSpace X] [AddZeroClass X] {p : ℕ}
    {Φ : X → EuclideanSpace ℝ (Fin m)} {c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ}
    (L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ) {x : X}
    (hx : x ∈ feasibleSet Φ c) {r : ℝ} (hr : 0 ≤ r) (u : EuclideanSpace ℝ (Fin m)) :
    0 ∈ feasibleAttackSet Φ c L x r u :=
  mem_feasibleAttackSet_iff.mpr ⟨Metric.mem_closedBall_self hr,
    by simpa using mem_feasibleSet_iff.mp hx⟩

/-- If `x` is feasible and `0 ≤ r`, then `feasibleAttackSet Φ c L x r u` is nonempty. -/
theorem feasibleAttackSet_nonempty {X : Type*} [PseudoMetricSpace X] [AddZeroClass X] {p : ℕ}
    {Φ : X → EuclideanSpace ℝ (Fin m)} {c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ}
    (L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ) {x : X}
    (hx : x ∈ feasibleSet Φ c) {r : ℝ} (hr : 0 ≤ r) (u : EuclideanSpace ℝ (Fin m)) :
    (feasibleAttackSet Φ c L x r u).Nonempty :=
  ⟨0, zero_mem_feasibleAttackSet L hx hr u⟩

/-- For any nonpositive radius `r ≤ 0` in a metric space, no successful directional attack exists.
-/
theorem successfulAttackSet_of_nonpos_eq_empty {X : Type*} [MetricSpace X] [AddZeroClass X] {p : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ)
    (L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : X) {r : ℝ} (hr : r ≤ 0) (u : EuclideanSpace ℝ (Fin m)) :
    successfulAttackSet Φ c L x r u = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun d hd ↦ ?_
  obtain ⟨hfeas, hlt⟩ := mem_successfulAttackSet_iff.mp hd
  have hd0 : d = 0 := dist_le_zero.mp ((mem_feasibleAttackSet_iff.mp hfeas).1.trans hr)
  rw [hd0] at hlt; exact lt_irrefl _ hlt

/-- At zero radius `r = 0` in a metric space, `successfulAttackSet` is empty. -/
@[simp] theorem successfulAttackSet_zero_radius_eq_empty {X : Type*} [MetricSpace X]
    [AddZeroClass X] {p : ℕ} (Φ : X → EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ)
    (L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : X) (u : EuclideanSpace ℝ (Fin m)) : successfulAttackSet Φ c L x 0 u = ∅ :=
  successfulAttackSet_of_nonpos_eq_empty Φ c L x le_rfl u

section FiniteDimCompactness
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {p : ℕ}
  {Φ : X → EuclideanSpace ℝ (Fin m)} {c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ}

/-- Compactness of `feasibleAttackSet` on a finite-dimensional normed space when `feasibleSet Φ c`
is closed. -/
theorem isCompact_feasibleAttackSet (L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (hF : IsClosed (feasibleSet Φ c)) (x : X) (r : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    IsCompact (feasibleAttackSet Φ c L x r u) := by
  have hrew : feasibleAttackSet Φ c L x r u =
      Metric.closedBall 0 r ∩ (fun d ↦ x + d) ⁻¹' feasibleSet Φ c := by ext d; simp
  rw [hrew]; exact (isCompact_closedBall (0 : X) r).inter_right
    (hF.preimage (continuous_const.add continuous_id))

/-- Compactness of `optimalAttackSet` on a finite-dimensional normed space under continuity and
closed feasibility. -/
theorem isCompact_optimalAttackSet {L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : X} {r : ℝ} {u : EuclideanSpace ℝ (Fin m)}
    (hΦ : Continuous Φ) (hL : Continuous (fun y ↦ L y (normalizedDir u)))
    (hF : IsClosed (feasibleSet Φ c)) : IsCompact (optimalAttackSet Φ c L x r u) := by
  set S := feasibleAttackSet Φ c L x r u
  set g : X → ℝ := fun d ↦ L (diffNN Φ x d) (normalizedDir u)
  have hg : Continuous g := hL.comp (continuous_diffNN hΦ x)
  have hrew : optimalAttackSet Φ c L x r u = S ∩ ⋂ d' ∈ S, {d | g d ≤ g d'} := by
    ext d; simp [IsMinOn, IsMinFilter, S, g]
  rw [hrew]; exact (isCompact_feasibleAttackSet L hF x r u).inter_right
    (isClosed_biInter fun d' _ ↦ isClosed_Iic.preimage hg)

/-- Nonemptiness of `optimalAttackSet` on a finite-dimensional normed space when `x` is feasible and
`0 ≤ r`. -/
theorem optimalAttackSet_nonempty {L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : X} {r : ℝ} {u : EuclideanSpace ℝ (Fin m)}
    (hΦ : Continuous Φ) (hL : Continuous (fun y ↦ L y (normalizedDir u)))
    (hF : IsClosed (feasibleSet Φ c)) (hx : x ∈ feasibleSet Φ c) (hr : 0 ≤ r) :
    (optimalAttackSet Φ c L x r u).Nonempty :=
  (isCompact_feasibleAttackSet L hF x r u).exists_isMinOn
    (feasibleAttackSet_nonempty L hx hr u) (hL.comp (continuous_diffNN hΦ x)).continuousOn

end FiniteDimCompactness
end Attacks

/-! ### Standard attack losses and subspace-projected directional attacks (Remarks 1–2) -/

section LossesAndSubspaces
variable {m : ℕ}

/-- Square-error loss `‖y₂ - y₁‖ ^ 2` on `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def squareErrorLoss (y₁ y₂ : EuclideanSpace ℝ (Fin m)) : ℝ := ‖y₂ - y₁‖ ^ 2
lemma squareErrorLoss_def (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    squareErrorLoss y₁ y₂ = ‖y₂ - y₁‖ ^ 2 := by rfl
@[grind =] lemma squareErrorLoss_apply (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    squareErrorLoss y₁ y₂ = ‖y₂ - y₁‖ ^ 2 := by rfl
/-- `squareErrorLoss` is nonnegative everywhere. -/
theorem squareErrorLoss_nonneg (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    0 ≤ squareErrorLoss y₁ y₂ := by rw [squareErrorLoss_def]; exact sq_nonneg _
@[simp, grind =] lemma squareErrorLoss_self (y : EuclideanSpace ℝ (Fin m)) :
    squareErrorLoss y y = 0 := by simp [squareErrorLoss_def]
@[simp, grind =] lemma squareErrorLoss_zero_left (y : EuclideanSpace ℝ (Fin m)) :
    squareErrorLoss 0 y = ‖y‖ ^ 2 := by simp [squareErrorLoss_def]
/-- `squareErrorLoss y₁ y₂ = 0` if and only if `y₁ = y₂`. -/
@[simp, grind =] theorem squareErrorLoss_eq_zero_iff {y₁ y₂ : EuclideanSpace ℝ (Fin m)} :
    squareErrorLoss y₁ y₂ = 0 ↔ y₁ = y₂ := by
  rw [squareErrorLoss_def, sq_eq_zero_iff, norm_sub_eq_zero_iff, eq_comm]
theorem squareErrorLoss_symm (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    squareErrorLoss y₁ y₂ = squareErrorLoss y₂ y₁ := by
  rw [squareErrorLoss_def, squareErrorLoss_def, norm_sub_rev]

/-- Joint continuity of `squareErrorLoss`. -/
theorem continuous_squareErrorLoss :
    Continuous
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦ squareErrorLoss p.1 p.2) := by
  rw [show (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      squareErrorLoss p.1 p.2) =
        fun p ↦ ‖p.2 - p.1‖ ^ 2 from funext fun p ↦ squareErrorLoss_def _ _]
  exact ((continuous_snd.sub continuous_fst).norm).pow 2

/-- Continuity of `squareErrorLoss` in its first argument. -/
theorem continuous_squareErrorLoss_left (y₂ : EuclideanSpace ℝ (Fin m)) :
    Continuous (fun y₁ ↦ squareErrorLoss y₁ y₂) := by
  rw [funext fun y₁ ↦ squareErrorLoss_def y₁ y₂]
  exact ((continuous_const.sub continuous_id).norm).pow 2

/-- Softmax cross-entropy loss `-∑ i, log (softmax y₁ i) * softmax y₂ i`. -/
noncomputable def crossEntropyLoss (y₁ y₂ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  -∑ i : Fin m, Real.log (Finset.univ.softmax y₁.ofLp i) * Finset.univ.softmax y₂.ofLp i
lemma crossEntropyLoss_def (y₁ y₂ : EuclideanSpace ℝ (Fin m)) : crossEntropyLoss y₁ y₂ =
    -∑ i : Fin m, Real.log (Finset.univ.softmax y₁.ofLp i) * Finset.univ.softmax y₂.ofLp i := by rfl
@[grind =] lemma crossEntropyLoss_apply (y₁ y₂ : EuclideanSpace ℝ (Fin m))
  : crossEntropyLoss y₁ y₂ =
    -∑ i : Fin m, Real.log (Finset.univ.softmax y₁.ofLp i) * Finset.univ.softmax y₂.ofLp i := by rfl

/-- `crossEntropyLoss` is nonnegative for all `y₁, y₂ : EuclideanSpace ℝ (Fin m)`. -/
theorem crossEntropyLoss_nonneg (y₁ y₂ : EuclideanSpace ℝ (Fin m)) : 0 ≤
    crossEntropyLoss y₁ y₂ := by
  rw [crossEntropyLoss_def]
  refine neg_nonneg.mpr (Finset.sum_nonpos fun i _ ↦ ?_)
  exact mul_nonpos_of_nonpos_of_nonneg
    (Real.log_nonpos (Finset.univ.softmax_nonneg y₁.ofLp i)
      (Finset.univ.softmax_le_one y₁.ofLp (Finset.mem_univ i)))
    (Finset.univ.softmax_nonneg y₂.ofLp i)

/-- Log-sum-exp decomposition of `crossEntropyLoss` when `m ≠ 0`. -/
theorem crossEntropyLoss_eq_logSumExp_sub [NeZero m] (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    crossEntropyLoss y₁ y₂ = Finset.univ.logSumExp y₁.ofLp -
      ∑ i : Fin m, y₁.ofLp i * Finset.univ.softmax y₂.ofLp i := by
  have hs : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty
  simp_rw [crossEntropyLoss_def, Finset.log_softmax hs y₁.ofLp, sub_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_softmax hs y₂.ofLp, mul_one, neg_sub]

/-- Euclidean inner-product form of `crossEntropyLoss_eq_logSumExp_sub` when `m ≠ 0`. -/
theorem crossEntropyLoss_eq_logSumExp_sub_inner [NeZero m] (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    crossEntropyLoss y₁ y₂ =
      Finset.univ.logSumExp y₁.ofLp - ⟪y₁, WithLp.toLp 2 (Finset.univ.softmax y₂.ofLp)⟫_ℝ := by
  rw [crossEntropyLoss_eq_logSumExp_sub]; congr 1; simp [PiLp.inner_apply, mul_comm]

/-- Joint continuity of `crossEntropyLoss` when `m ≠ 0`. -/
theorem continuous_crossEntropyLoss [NeZero m] :
    Continuous
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦ crossEntropyLoss p.1 p.2) := by
  have hs : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty
  simp_rw [crossEntropyLoss_eq_logSumExp_sub, Finset.logSumExp_def, ← softmaxVec_apply]
  have h₁ : Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦ p.1.ofLp) :=
    (PiLp.continuous_ofLp 2 _).comp continuous_fst
  have h₂ : Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦ p.2.ofLp) :=
    (PiLp.continuous_ofLp 2 _).comp continuous_snd
  have hlse := (continuous_finsetSum _ fun i _ ↦
      Real.continuous_exp.comp ((continuous_apply i).comp h₁)).log
      fun p ↦ (Finset.sum_exp_pos hs p.1.ofLp).ne'
  have hsm := continuous_softmaxVec.comp h₂
  exact hlse.sub (continuous_finsetSum _ fun i _ ↦
    ((continuous_apply i).comp h₁).mul ((continuous_apply i).comp hsm))

/-- Continuous linear operators commute with taking differential surrogates:
`(P ∘ Φ)_x d = P (Φ_x d)`. -/
@[simp, grind =] theorem diffNN_comp_clm {X : Type*} [Add X] {k : ℕ}
    (P : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (Φ : X → EuclideanSpace ℝ (Fin m)) (x d : X) : diffNN (P ∘ Φ) x d = P (diffNN Φ x d) := by
  rw [diffNN_def, diffNN_def]; exact (map_sub P (Φ (x + d)) (Φ x)).symm

/-- Function-level identity `diffNN (P ∘ Φ) x = P ∘ diffNN Φ x` for continuous linear `P`. -/
theorem diffNN_comp_clm_eq {X : Type*} [Add X] {k : ℕ}
    (P : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (Φ : X → EuclideanSpace ℝ (Fin m)) (x : X) : diffNN (P ∘ Φ) x = P ∘ diffNN Φ x :=
  funext (diffNN_comp_clm P Φ x)

section SubspaceAttacks
variable {X : Type*} [PseudoMetricSpace X] [Zero X] [Add X] {p : ℕ}

/-- Feasible directional attacks of `Φ` at `x` of radius `r` in direction `_u` w.r.t. `P`. -/
def feasibleSubspaceAttackSet (_P : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Φ : X → EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ)
    (_L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : X) (r : ℝ) (_u : EuclideanSpace ℝ (Fin m)) : Set X :=
  {d ∈ Metric.closedBall 0 r | c (Φ x + diffNN Φ x d) ≤ 0}

/-- Successful directional attacks of `Φ` at `x` of radius `r` in direction `u` w.r.t. `P`. -/
def successfulSubspaceAttackSet (P : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Φ : X → EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ)
    (L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : X) (r : ℝ) (u : EuclideanSpace ℝ (Fin m)) : Set X :=
  {d ∈ feasibleSubspaceAttackSet P Φ c L x r u |
    L (P (diffNN Φ x d)) (normalizedDir (P u)) < L (P (diffNN Φ x 0)) (normalizedDir (P u))}

/-- Optimal directional attacks of `Φ` at `x` of radius `r` in direction `u` w.r.t. `P`. -/
def optimalSubspaceAttackSet (P : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Φ : X → EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ)
    (L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : X) (r : ℝ) (u : EuclideanSpace ℝ (Fin m)) : Set X :=
  {d ∈ feasibleSubspaceAttackSet P Φ c L x r u |
    IsMinOn (fun d' ↦ L (P (diffNN Φ x d')) (normalizedDir (P u)))
      (feasibleSubspaceAttackSet P Φ c L x r u) d}

section SubspaceAttackAPI
variable {P : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
  {Φ : X → EuclideanSpace ℝ (Fin m)} {c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ}
  {L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
  {x : X} {r : ℝ} {u : EuclideanSpace ℝ (Fin m)}

lemma feasibleSubspaceAttackSet_def : feasibleSubspaceAttackSet P Φ c L x r u =
    {d ∈ Metric.closedBall 0 r | c (Φ x + diffNN Φ x d) ≤ 0} := by rfl
lemma successfulSubspaceAttackSet_def : successfulSubspaceAttackSet P Φ c L x r u =
    {d ∈ feasibleSubspaceAttackSet P Φ c L x r u |
      L (P (diffNN Φ x d)) (normalizedDir (P u)) <
        L (P (diffNN Φ x 0)) (normalizedDir (P u))} := by rfl
lemma optimalSubspaceAttackSet_def : optimalSubspaceAttackSet P Φ c L x r u =
    {d ∈ feasibleSubspaceAttackSet P Φ c L x r u |
      IsMinOn (fun d' ↦ L (P (diffNN Φ x d')) (normalizedDir (P u)))
        (feasibleSubspaceAttackSet P Φ c L x r u) d} := by rfl
@[simp, grind =] lemma mem_feasibleSubspaceAttackSet_iff {d : X} :
    d ∈ feasibleSubspaceAttackSet P Φ c L x r u ↔
      d ∈ Metric.closedBall 0 r ∧ c (Φ x + diffNN Φ x d) ≤ 0 := by
  rw [feasibleSubspaceAttackSet_def]; rfl
@[simp, grind =] lemma mem_successfulSubspaceAttackSet_iff {d : X} :
    d ∈ successfulSubspaceAttackSet P Φ c L x r u ↔
      d ∈ feasibleSubspaceAttackSet P Φ c L x r u ∧
        L (P (diffNN Φ x d)) (normalizedDir (P u)) <
          L (P (diffNN Φ x 0)) (normalizedDir (P u)) := by
  rw [successfulSubspaceAttackSet_def]; rfl
@[simp, grind =] lemma mem_optimalSubspaceAttackSet_iff {d : X} :
    d ∈ optimalSubspaceAttackSet P Φ c L x r u ↔
      d ∈ feasibleSubspaceAttackSet P Φ c L x r u ∧
        IsMinOn (fun d' ↦ L (P (diffNN Φ x d')) (normalizedDir (P u)))
          (feasibleSubspaceAttackSet P Φ c L x r u) d := by
  rw [optimalSubspaceAttackSet_def]; rfl

end SubspaceAttackAPI

/-- When `c = 0`, successful subspace directional attacks of `Φ` w.r.t. `P` in direction `u`
coincide with successful directional attacks on `P ∘ Φ` in direction `P u`. -/
theorem successfulSubspaceAttackSet_eq_successfulAttackSet_comp
    (P : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Φ : X → EuclideanSpace ℝ (Fin m))
    (L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : X) (r : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    successfulSubspaceAttackSet P Φ (0 : EuclideanSpace ℝ (Fin m) → Fin p → ℝ) L x r u =
      successfulAttackSet (P ∘ Φ) (0 : EuclideanSpace ℝ (Fin m) → Fin p → ℝ) L x r (P u) := by
  ext d; simp [diffNN_comp_clm]

/-- When `c = 0`, optimal subspace directional attacks of `Φ` w.r.t. `P` in direction `u`
coincide with optimal directional attacks on `P ∘ Φ` in direction `P u`. -/
theorem optimalSubspaceAttackSet_eq_optimalAttackSet_comp
    (P : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Φ : X → EuclideanSpace ℝ (Fin m))
    (L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : X) (r : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    optimalSubspaceAttackSet P Φ (0 : EuclideanSpace ℝ (Fin m) → Fin p → ℝ) L x r u =
      optimalAttackSet (P ∘ Φ) (0 : EuclideanSpace ℝ (Fin m) → Fin p → ℝ) L x r (P u) := by
  have hfeas :
      feasibleSubspaceAttackSet P Φ (0 : EuclideanSpace ℝ (Fin m) → Fin p → ℝ) L x r u =
        feasibleAttackSet (P ∘ Φ) (0 : EuclideanSpace ℝ (Fin m) → Fin p → ℝ) L x r (P u) := by
    ext d; simp
  ext d; simp [hfeas, diffNN_comp_clm]

end SubspaceAttacks
end LossesAndSubspaces

/-! ### Attack operators, well-suited losses, and local ascent guarantees (Section 3.2) -/

section AscentGuarantees

section Operators
variable {X : Type*} [NormedAddCommGroup X] {m p : ℕ} (Φ : X → EuclideanSpace ℝ (Fin m))
  (f : EuclideanSpace ℝ (Fin m) → ℝ) (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ)
  (L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)

/-- `attack : X → ℝ → Set X` is an attack operator if `attack x r ⊆ feasibleAttackSet` for
`0 ≤ r`. -/
def IsAttackOperator (attack : X → ℝ → Set X) : Prop :=
  ∀ (x : X) {r : ℝ}, 0 ≤ r → attack x r ⊆ feasibleAttackSet Φ c L x r (gradient f (Φ x))
lemma isAttackOperator_def (attack : X → ℝ → Set X) : IsAttackOperator Φ f c L attack =
    (∀ (x : X) {r : ℝ}, 0 ≤ r →
      attack x r ⊆ feasibleAttackSet Φ c L x r (gradient f (Φ x))) := by rfl

/-- The identically empty set-valued operator satisfies `IsAttackOperator`. -/
theorem isAttackOperator_empty : IsAttackOperator Φ f c L (fun _ _ ↦ ∅) :=
  fun _ _ _ ↦ Set.empty_subset _

/-- The ideal operator returning `optimalAttackSet` satisfies `IsAttackOperator`. -/
theorem isAttackOperator_optimalAttackSet :
    IsAttackOperator Φ f c L (fun x r ↦ optimalAttackSet Φ c L x r (gradient f (Φ x))) :=
  fun x r _ ↦ optimalAttackSet_subset_feasibleAttackSet Φ c L x r (gradient f (Φ x))

/-- The operator returning `successfulAttackSet` satisfies `IsAttackOperator`. -/
theorem isAttackOperator_successfulAttackSet :
    IsAttackOperator Φ f c L (fun x r ↦ successfulAttackSet Φ c L x r (gradient f (Φ x))) :=
  fun x r _ ↦ successfulAttackSet_subset_feasibleAttackSet Φ c L x r (gradient f (Φ x))

end Operators

@[grind =] lemma isAttackOperator_iff {X : Type*} [NormedAddCommGroup X] {m p : ℕ}
    {Φ : X → EuclideanSpace ℝ (Fin m)} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    {c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ}
    {L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ} {attack : X → ℝ → Set X} :
    IsAttackOperator Φ f c L attack ↔
      ∀ (x : X) {r : ℝ}, 0 ≤ r →
        attack x r ⊆ feasibleAttackSet Φ c L x r (gradient f (Φ x)) := by
  rw [isAttackOperator_def]

/-- When `c = 0`, normalizing `backprop x` to radius `r` yields a singleton attack operator. -/
theorem isAttackOperator_backprop_singleton
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {m p : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin m)) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    {c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ} (hc : c = 0)
    (L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ) (backprop : X → X) :
    IsAttackOperator Φ f c L (fun x r ↦ {r • ‖backprop x‖⁻¹ • backprop x}) := by
  intro x r hr d hd
  rw [Set.mem_singleton_iff] at hd; subst hd
  refine mem_feasibleAttackSet_iff.mpr ⟨?_, by simp [hc]⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  by_cases hv : backprop x = 0; · simp [hv, hr]
  · rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, Real.norm_eq_abs, abs_inv,
      abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv), mul_one]

/-- Unconstrained backpropagation specialization for `squareErrorLoss` when `c = 0`. -/
theorem isAttackOperator_backprop_squareErrorLoss
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {m p : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin m)) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    {c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ} (hc : c = 0)
    (backprop : X → EuclideanSpace ℝ (Fin m) → X) :
    IsAttackOperator Φ f c squareErrorLoss
      (fun x r ↦ {r • ‖backprop x (gradient f (Φ x))‖⁻¹ • backprop x (gradient f (Φ x))}) :=
  isAttackOperator_backprop_singleton Φ f hc squareErrorLoss
    (fun x ↦ backprop x (gradient f (Φ x)))

/-- Well-Suited Loss Property (`IsWellSuitedLoss L`). -/
def IsWellSuitedLoss {m : ℕ} (L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  ∃ c > 0, ∀ y₁ y₂ : EuclideanSpace ℝ (Fin m), L y₁ y₂ < L 0 y₂ → c * ‖y₁‖ < ⟪y₁, y₂⟫_ℝ
lemma isWellSuitedLoss_def {m : ℕ} (L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ) :
    IsWellSuitedLoss L =
      (∃ c > 0, ∀ y₁ y₂ : EuclideanSpace ℝ (Fin m), L y₁ y₂ < L 0 y₂ → c * ‖y₁‖ < ⟪y₁, y₂⟫_ℝ) := by
  rfl
@[grind =] lemma isWellSuitedLoss_iff {m : ℕ}
    {L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ} :
    IsWellSuitedLoss L ↔
      ∃ c > 0, ∀ y₁ y₂ : EuclideanSpace ℝ (Fin m), L y₁ y₂ < L 0 y₂ → c * ‖y₁‖ < ⟪y₁, y₂⟫_ℝ := by
  rw [isWellSuitedLoss_def]

/-- Exponential-cone loss `exp (γ * ‖y₁‖ - ⟪y₁, y₂⟫_ℝ)` on `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def expConeLoss {m : ℕ} (γ : ℝ) (y₁ y₂ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Real.exp (γ * ‖y₁‖ - ⟪y₁, y₂⟫_ℝ)
lemma expConeLoss_def {m : ℕ} (γ : ℝ) (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    expConeLoss γ y₁ y₂ = Real.exp (γ * ‖y₁‖ - ⟪y₁, y₂⟫_ℝ) := by rfl
@[grind =] lemma expConeLoss_apply {m : ℕ} (γ : ℝ) (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    expConeLoss γ y₁ y₂ = Real.exp (γ * ‖y₁‖ - ⟪y₁, y₂⟫_ℝ) := by rfl
@[simp, grind =] lemma expConeLoss_zero_left {m : ℕ} (γ : ℝ) (y₂ : EuclideanSpace ℝ (Fin m)) :
    expConeLoss γ 0 y₂ = 1 := by simp [expConeLoss_def]
/-- `expConeLoss γ y₁ y₂` is strictly positive everywhere. -/
theorem expConeLoss_pos {m : ℕ} (γ : ℝ) (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    0 < expConeLoss γ y₁ y₂ := by rw [expConeLoss_def]; exact Real.exp_pos _
/-- `expConeLoss γ y₁ y₂` is nonnegative everywhere. -/
theorem expConeLoss_nonneg {m : ℕ} (γ : ℝ) (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    0 ≤ expConeLoss γ y₁ y₂ := (expConeLoss_pos γ y₁ y₂).le

/-- Joint continuity of `expConeLoss γ`. -/
theorem continuous_expConeLoss {m : ℕ} (γ : ℝ) :
    Continuous
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦ expConeLoss γ p.1 p.2) := by
  rw [show (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      expConeLoss γ p.1 p.2) = fun p ↦ Real.exp (γ * ‖p.1‖ - ⟪p.1, p.2⟫_ℝ) from
    funext fun p ↦ expConeLoss_def _ _ _]
  exact Real.continuous_exp.comp
    ((continuous_const.mul continuous_fst.norm).sub (continuous_fst.inner continuous_snd))

/-- Continuity of `expConeLoss γ` in its first argument. -/
theorem continuous_expConeLoss_left {m : ℕ} (γ : ℝ) (y₂ : EuclideanSpace ℝ (Fin m)) :
    Continuous (fun y₁ ↦ expConeLoss γ y₁ y₂) := by
  rw [funext fun y₁ ↦ expConeLoss_def γ y₁ y₂]
  exact Real.continuous_exp.comp
    ((continuous_const.mul continuous_id.norm).sub (continuous_id.inner continuous_const))

/-- For every `γ > 0`, `expConeLoss γ` satisfies `IsWellSuitedLoss` with cone constant `γ`. -/
theorem isWellSuitedLoss_expConeLoss {m : ℕ} {γ : ℝ} (hγ : 0 < γ) :
    IsWellSuitedLoss (expConeLoss (m := m) γ) := by
  refine isWellSuitedLoss_iff.mpr ⟨γ, hγ, fun y₁ y₂ hlt ↦ ?_⟩
  rw [expConeLoss_def, expConeLoss_zero_left, ← Real.exp_zero, Real.exp_lt_exp] at hlt
  linarith

section SuccessfulOperators
variable {X : Type*} [NormedAddCommGroup X] {m p : ℕ} (Φ : X → EuclideanSpace ℝ (Fin m))
  (f : EuclideanSpace ℝ (Fin m) → ℝ) (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ)

/-- Standing assumption for a successful attack operator (`IsSuccessfulAttackOperator`). -/
def IsSuccessfulAttackOperator (L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (attack : X → ℝ → Set X) : Prop :=
  IsWellSuitedLoss L ∧
    (∀ (x : X) {r : ℝ}, 0 ≤ r →
      attack x r ⊆ successfulAttackSet Φ c L x r (gradient f (Φ x))) ∧
    (∀ (x : X) {r : ℝ}, 0 ≤ r →
      (successfulAttackSet Φ c L x r (gradient f (Φ x))).Nonempty → (attack x r).Nonempty)
lemma isSuccessfulAttackOperator_def (L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (attack : X → ℝ → Set X) : IsSuccessfulAttackOperator Φ f c L attack =
      (IsWellSuitedLoss L ∧
        (∀ (x : X) {r : ℝ}, 0 ≤ r →
          attack x r ⊆ successfulAttackSet Φ c L x r (gradient f (Φ x))) ∧
        (∀ (x : X) {r : ℝ}, 0 ≤ r →
          (successfulAttackSet Φ c L x r (gradient f (Φ x))).Nonempty →
          (attack x r).Nonempty)) := by rfl

/-- For any well-suited loss `L`, `successfulAttackSet` satisfies `IsSuccessfulAttackOperator`. -/
theorem isSuccessfulAttackOperator_successfulAttackSet
    {L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ} (hL : IsWellSuitedLoss L) :
    IsSuccessfulAttackOperator Φ f c L
      (fun x r ↦ successfulAttackSet Φ c L x r (gradient f (Φ x))) := by
  rw [isSuccessfulAttackOperator_def]
  exact ⟨hL, fun _ _ _ ↦ Set.Subset.rfl, fun _ _ _ hne ↦ hne⟩

end SuccessfulOperators

section SuccessfulOperatorsLemmas
variable {X : Type*} [NormedAddCommGroup X] {m p : ℕ} {Φ : X → EuclideanSpace ℝ (Fin m)}
  {f : EuclideanSpace ℝ (Fin m) → ℝ} {c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ}
  {L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ} {attack : X → ℝ → Set X}

@[grind =] lemma isSuccessfulAttackOperator_iff :
    IsSuccessfulAttackOperator Φ f c L attack ↔
      IsWellSuitedLoss L ∧
        (∀ (x : X) {r : ℝ}, 0 ≤ r →
          attack x r ⊆ successfulAttackSet Φ c L x r (gradient f (Φ x))) ∧
        (∀ (x : X) {r : ℝ}, 0 ≤ r →
          (successfulAttackSet Φ c L x r (gradient f (Φ x))).Nonempty →
          (attack x r).Nonempty) := by rw [isSuccessfulAttackOperator_def]
theorem IsSuccessfulAttackOperator.isWellSuitedLoss
    (h : IsSuccessfulAttackOperator Φ f c L attack) : IsWellSuitedLoss L :=
  (isSuccessfulAttackOperator_iff.mp h).1
theorem IsSuccessfulAttackOperator.subset_successfulAttackSet
    (h : IsSuccessfulAttackOperator Φ f c L attack) (x : X) {r : ℝ} (hr : 0 ≤ r) :
    attack x r ⊆ successfulAttackSet Φ c L x r (gradient f (Φ x)) :=
  (isSuccessfulAttackOperator_iff.mp h).2.1 x hr
theorem IsSuccessfulAttackOperator.nonempty_of_successfulAttackSet_nonempty
    (h : IsSuccessfulAttackOperator Φ f c L attack) (x : X) {r : ℝ} (hr : 0 ≤ r)
    (hne : (successfulAttackSet Φ c L x r (gradient f (Φ x))).Nonempty) :
    (attack x r).Nonempty :=
  (isSuccessfulAttackOperator_iff.mp h).2.2 x hr hne
/-- Every successful attack operator is an attack operator. -/
theorem IsSuccessfulAttackOperator.isAttackOperator
    (h : IsSuccessfulAttackOperator Φ f c L attack) : IsAttackOperator Φ f c L attack :=
  fun x _ hr ↦ (h.subset_successfulAttackSet x hr).trans
    (successfulAttackSet_subset_feasibleAttackSet Φ c L x _ _)

end SuccessfulOperatorsLemmas

/-- Local ascent guarantee (Proposition 1): under `IsRegularCompositeProblem` and
`IsSuccessfulAttackOperator`, for every `x : X` there exists `rBar > 0` such that for all
`r ∈ Set.Icc 0 rBar`, every `d ∈ attack x r` is an ascent direction emanating from `x`. -/
theorem careful_attack_yields_ascent_direction
    {X : Type*} [NormedAddCommGroup X] {m p : ℕ}
    {Φ : X → EuclideanSpace ℝ (Fin m)} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    {c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ}
    {L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ} {attack : X → ℝ → Set X}
    (hprob : IsRegularCompositeProblem Φ f c)
    (hattack : IsSuccessfulAttackOperator Φ f c L attack) (x : X) :
    ∃ rBar > 0, ∀ r ∈ Set.Icc 0 rBar, ∀ d ∈ attack x r, IsAscentDirection Φ f c x d := by
  obtain ⟨cWs, hcWs, hWs⟩ := isWellSuitedLoss_iff.mp hattack.isWellSuitedLoss
  set u := gradient f (Φ x)
  by_cases hu : u = 0
  · refine ⟨1, zero_lt_one, fun r hr d hd ↦ ?_⟩
    obtain ⟨_, hlt⟩ := mem_successfulAttackSet_iff.mp (hattack.subset_successfulAttackSet x hr.1 hd)
    have hcone := hWs (diffNN Φ x d) 0 (by simpa [u, hu] using hlt)
    rw [inner_zero_right] at hcone
    exact False.elim (not_le_of_gt hcone (mul_nonneg hcWs.le (norm_nonneg _)))
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hgrad : HasGradientAt f u (Φ x) := (hprob.differentiable_goal (Φ x)).hasGradientAt
    obtain ⟨ρ, hρ, hball_y⟩ := Metric.mem_nhds_iff.mp
      ((hasGradientAt_iff_isLittleO_nhds_zero.mp hgrad).bound (mul_pos hcWs hu_pos))
    obtain ⟨δ, hδ, hball_x⟩ := Metric.continuousAt_iff.mp
      (continuous_diffNN hprob.continuous_surrogate x).continuousAt ρ hρ
    refine ⟨δ / 2, half_pos hδ, fun r hr d hd ↦ ?_⟩
    obtain ⟨hfeas0, hlt⟩ := mem_successfulAttackSet_iff.mp
      (hattack.subset_successfulAttackSet x hr.1 hd)
    obtain ⟨hball0, hc0⟩ := mem_feasibleAttackSet_iff.mp hfeas0
    have hfeas : c (Φ (x + d)) ≤ 0 := by simpa using hc0
    have hd_norm : dist d 0 < δ := by linarith [Metric.mem_closedBall.mp hball0, hr.2, hδ]
    have hw_lt : ‖diffNN Φ x d‖ < ρ := by
      simpa [diffNN_zero Φ x, dist_zero_right] using hball_x hd_norm
    have hcone := hWs (diffNN Φ x d) (normalizedDir u) (by simpa using hlt)
    rw [normalizedDir_of_ne_zero hu, inner_smul_right] at hcone
    have hcone_scaled : cWs * ‖u‖ * ‖diffNN Φ x d‖ < ⟪diffNN Φ x d, u⟫_ℝ := by
      have hmul := mul_lt_mul_of_pos_left hcone hu_pos
      rwa [← mul_assoc, mul_comm ‖u‖ cWs, mul_inv_cancel_left₀ hu_pos.ne'] at hmul
    have happrox :
        ‖f (Φ x + diffNN Φ x d) - f (Φ x) - ⟪u, diffNN Φ x d⟫_ℝ‖ ≤
          cWs * ‖u‖ * ‖diffNN Φ x d‖ :=
      hball_y (by simpa [Metric.mem_ball, dist_zero_right] using hw_lt)
    have hlow :
        ⟪u, diffNN Φ x d⟫_ℝ - cWs * ‖u‖ * ‖diffNN Φ x d‖ ≤
          f (Φ x + diffNN Φ x d) - f (Φ x) := by
      rw [Real.norm_eq_abs] at happrox; linarith [(abs_le.mp happrox).1]
    rw [real_inner_comm (diffNN Φ x d) u, add_diffNN_eq] at hlow
    exact isAscentDirection_iff.mpr ⟨hfeas, by linarith⟩

private lemma hasGradientAt_secondCoord (y : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) !₂[(0 : ℝ), 1] y := by
  have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) =
      ⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) !₂[(0 : ℝ), 1]) := by
    ext z; simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
  rw [hasGradientAt_iff_hasFDerivAt, heq]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) !₂[(0 : ℝ), 1]).hasFDerivAt

/-- Joint intended-domain non-vacuity of `careful_attack_yields_ascent_direction` on the closed
Euclidean unit disk in `EuclideanSpace ℝ (Fin 2)` with `expConeLoss (1 / 2)`. -/
theorem exists_regular_and_successfulAttack_nonempty :
    let Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ y 1
    let c : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ := fun y _ ↦ ‖y‖ ^ 2 - 1
    let L := expConeLoss (m := 2) (1 / 2)
    let attack := fun x r ↦ successfulAttackSet Φ c L x r (gradient f (Φ x))
    IsRegularCompositeProblem Φ f c ∧
      IsSuccessfulAttackOperator Φ f c L attack ∧ (attack 0 (1 / 2)).Nonempty := by
  intro Φ f c L attack
  have hF_eq : feasibleSet Φ c = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    ext y; rw [mem_feasibleSet_iff, Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun h ↦ by have h0 := h 0; dsimp [Φ, c] at h0; nlinarith [norm_nonneg y],
      fun h _ ↦ by dsimp [Φ, c]; nlinarith [norm_nonneg y]⟩
  have hreg : IsRegularCompositeProblem Φ f c := isRegularCompositeProblem_iff.mpr
    ⟨continuous_id, fun y ↦ (hasGradientAt_secondCoord y).differentiableAt,
      hF_eq ▸ ⟨0, Metric.mem_closedBall_self zero_le_one⟩,
      by rw [hF_eq, isAmple_iff, interior_closedBall (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero,
        closure_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero],
      hF_eq ▸ isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1⟩
  have hsucc : IsSuccessfulAttackOperator Φ f c L attack :=
    isSuccessfulAttackOperator_successfulAttackSet Φ f c
      (isWellSuitedLoss_expConeLoss (by norm_num : (0 : ℝ) < 1 / 2))
  have hunit : ‖(!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    have hsq : ‖(!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
    nlinarith [norm_nonneg (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2))]
  have hd_norm : ‖(!₂[(0 : ℝ), 1 / 2] : EuclideanSpace ℝ (Fin 2))‖ = 1 / 2 := by
    have hsq : ‖(!₂[(0 : ℝ), 1 / 2] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = (1 / 2) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
    nlinarith [norm_nonneg (!₂[(0 : ℝ), 1 / 2] : EuclideanSpace ℝ (Fin 2))]
  refine ⟨hreg, hsucc, ⟨!₂[(0 : ℝ), 1 / 2], mem_successfulAttackSet_iff.mpr
    ⟨mem_feasibleAttackSet_iff.mpr ⟨by rw [Metric.mem_closedBall, dist_zero_right, hd_norm],
      fun _ ↦ ?_⟩, ?_⟩⟩⟩
  · rw [add_diffNN_eq, zero_add]; dsimp only [Φ, c, id_eq]; rw [hd_norm]; norm_num
  · have hnorm_dir : normalizedDir (gradient f (Φ 0)) = !₂[(0 : ℝ), 1] := by
      rw [show Φ 0 = 0 from rfl, show gradient f 0 = !₂[(0 : ℝ), 1] from
        (hasGradientAt_secondCoord 0).gradient, normalizedDir_eq_inv_norm_smul,
        hunit, inv_one, one_smul]
    have hdiff : diffNN Φ 0 !₂[(0 : ℝ), 1 / 2] = !₂[(0 : ℝ), 1 / 2] := by simp [Φ, diffNN_def]
    dsimp only [L]
    rw [hnorm_dir, diffNN_zero, expConeLoss_zero_left, hdiff, expConeLoss_def, hd_norm,
      Real.exp_lt_one_iff]
    simp only [PiLp.inner_apply, Fin.sum_univ_two]; norm_num

end AscentGuarantees

end Papers.arxiv_2510_01461
