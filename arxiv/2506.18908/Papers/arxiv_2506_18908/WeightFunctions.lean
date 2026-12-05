module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Yu, "Proof of admissible weights",
   arXiv:2506.18908 (v1), https://arxiv.org/abs/2506.18908. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18908.Defs

import Mathlib.Analysis.Normed.Group.Int

/-!
# Weight Functions and Left-Invariant Length Metrics

Formalization of Section 2 (group weights, two-variable kernel weights, left-invariant
group-norm metrics, and polynomial and sub-exponential weight examples) of Hao Yu's
*"Proof of admissible weights"* (`arXiv:2506.18908v1`).

## Main declarations

- **Group weights**: `instIsGroupWeightConst`, `IsGroupWeight.pos`, `IsGroupWeight.nonneg`,
  `IsGroupWeight.ne_zero`, `IsGroupWeight.inv_pos`, `IsGroupWeight.inv_le_one`,
  `IsGroupWeight.mul`, `IsGroupWeight.rpow`.
- **Kernel weights & left-invariance**: `instIsKernelWeightConst`, `IsKernelWeight.pos`,
  `IsKernelWeight.nonneg`, `IsKernelWeight.ne_zero`, `IsKernelWeight.inv_pos`,
  `IsKernelWeight.inv_le_one`, `IsKernelWeight.mul`, `IsKernelWeight.rpow`,
  `isLeftInvariant_constKernelWeight`, `isLeftInvariant_leftInvariantKernel`,
  `isKernelWeight_leftInvariantKernel_iff`, `isGroupWeight_of_isKernelWeight_of_isLeftInvariant`,
  `isLeftInvariant_and_isKernelWeight_iff`.
- **Length-metric API**: `wordLengthGroupNorm`, `wordLengthGroupNorm_apply`,
  `dist_toSeminormedGroup`, `dist_toNormedGroup`, `isIsometricSMul_of_groupSeminorm`,
  `isIsometricSMul_of_groupNorm`, `discreteTopology_toNormedGroup_of_sep`,
  `discreteTopology_wordLengthGroupNorm`, `discreteTopology_withWordDist`,
  `normedGroupWordLengthEquiv`, `normedGroupWordLengthEquiv_apply`,
  `normedGroupWordLengthEquiv_symm_apply`.
- **Classic weight examples**: `polynomialWeight_zero`, `polynomialWeight_self`,
  `isKernelWeight_polynomialWeight`, `isLeftInvariant_polynomialWeight`,
  `isGroupWeight_polynomialGroupWeight`, `polynomialWeight_toSeminormedGroup_eq`,
  `polynomialWeight_toNormedGroup_eq`, `not_isKernelWeight_polynomialWeight_of_neg`,
  `isKernelWeight_subExponentialWeight`, `isLeftInvariant_subExponentialWeight`,
  `isGroupWeight_subExponentialGroupWeight`, `subExponentialWeight_toSeminormedGroup_eq`,
  `subExponentialWeight_toNormedGroup_eq`,
  `not_isKernelWeight_subExponentialWeight_multiplicative_int_of_one_lt`.
-/

public section

open Set

namespace Papers.arxiv_2506_18908

/-! ### Group Weights -/

section GroupWeights

/-- The constant function `constGroupWeight G` is a group weight. -/
instance instIsGroupWeightConst (G : Type*) [Group G] : IsGroupWeight (constGroupWeight G) where
  one_le _ := by simp
  mul_le _ _ := by simp
  map_inv _ := by simp
  map_one := by simp

section GroupWeightAPI
variable {G : Type*} [Group G] {w : G → ℝ}

/-- Strict positivity $0 < w(x)$ of a group weight. -/
theorem IsGroupWeight.pos [hw : IsGroupWeight w] (x : G) : 0 < w x :=
  zero_lt_one.trans_le (hw.one_le x)

/-- Nonnegativity $0 \le w(x)$ of a group weight. -/
theorem IsGroupWeight.nonneg [hw : IsGroupWeight w] (x : G) : 0 ≤ w x := (hw.pos x).le

/-- Nonvanishing $w(x) \ne 0$ of a group weight. -/
theorem IsGroupWeight.ne_zero [hw : IsGroupWeight w] (x : G) : w x ≠ 0 := (hw.pos x).ne'

/-- Strict positivity $0 < w(x)^{-1}$ of the reciprocal of a group weight. -/
theorem IsGroupWeight.inv_pos [hw : IsGroupWeight w] (x : G) : 0 < (w x)⁻¹ :=
  _root_.inv_pos.mpr (hw.pos x)

/-- Upper bound $w(x)^{-1} \le 1$ on the reciprocal of a group weight. -/
theorem IsGroupWeight.inv_le_one [hw : IsGroupWeight w] (x : G) : (w x)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (hw.one_le x)

/-- Pointwise product of two group weights is a group weight. -/
theorem IsGroupWeight.mul {w₁ w₂ : G → ℝ} (h₁ : IsGroupWeight w₁) (h₂ : IsGroupWeight w₂) :
    IsGroupWeight (fun x ↦ w₁ x * w₂ x) where
  one_le x := one_le_mul_of_one_le_of_one_le (h₁.one_le x) (h₂.one_le x)
  mul_le x y := (mul_le_mul (h₁.mul_le x y) (h₂.mul_le x y) (h₂.nonneg _)
    (mul_nonneg (h₁.nonneg x) (h₁.nonneg y))).trans_eq (by ring)
  map_inv x := by rw [h₁.map_inv x, h₂.map_inv x]
  map_one := by rw [h₁.map_one, h₂.map_one, mul_one]

/-- Nonnegative real power $x \mapsto w(x)^s$ ($s \ge 0$) of a group weight is a group weight. -/
theorem IsGroupWeight.rpow (hw : IsGroupWeight w) {s : ℝ} (hs : 0 ≤ s) :
    IsGroupWeight (fun x ↦ w x ^ s) where
  one_le x := Real.one_le_rpow (hw.one_le x) hs
  mul_le x y := (Real.rpow_le_rpow (hw.nonneg _) (hw.mul_le x y) hs).trans_eq
    (Real.mul_rpow (hw.nonneg x) (hw.nonneg y))
  map_inv x := by rw [hw.map_inv x]
  map_one := by rw [hw.map_one, Real.one_rpow]

end GroupWeightAPI

end GroupWeights

/-! ### Two-Variable Kernel Weights and Left-Invariance -/

section KernelWeights

/-- The constant kernel `constKernelWeight X` satisfies `IsKernelWeight`. -/
instance instIsKernelWeightConst (X : Type*) : IsKernelWeight (constKernelWeight X) where
  one_le _ _ := by simp
  mul_le _ _ _ := by simp
  symm _ _ := by simp
  diag _ := by simp

section KernelWeightAPI
variable {X : Type*} {w : X → X → ℝ}

/-- Strict positivity $0 < w(x, y)$ of a kernel weight. -/
theorem IsKernelWeight.pos [hw : IsKernelWeight w] (x y : X) : 0 < w x y :=
  zero_lt_one.trans_le (hw.one_le x y)

/-- Nonnegativity $0 \le w(x, y)$ of a kernel weight. -/
theorem IsKernelWeight.nonneg [hw : IsKernelWeight w] (x y : X) : 0 ≤ w x y := (hw.pos x y).le

/-- Nonvanishing $w(x, y) \ne 0$ of a kernel weight. -/
theorem IsKernelWeight.ne_zero [hw : IsKernelWeight w] (x y : X) : w x y ≠ 0 := (hw.pos x y).ne'

/-- Strict positivity $0 < w(x, y)^{-1}$ of the reciprocal of a kernel weight. -/
theorem IsKernelWeight.inv_pos [hw : IsKernelWeight w] (x y : X) : 0 < (w x y)⁻¹ :=
  _root_.inv_pos.mpr (hw.pos x y)

/-- Upper bound $w(x, y)^{-1} \le 1$ on the reciprocal of a kernel weight. -/
theorem IsKernelWeight.inv_le_one [hw : IsKernelWeight w] (x y : X) : (w x y)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (hw.one_le x y)

/-- Pointwise product of two kernel weights is a kernel weight. -/
theorem IsKernelWeight.mul {w₁ w₂ : X → X → ℝ} (h₁ : IsKernelWeight w₁) (h₂ : IsKernelWeight w₂) :
    IsKernelWeight (fun x y ↦ w₁ x y * w₂ x y) where
  one_le x y := one_le_mul_of_one_le_of_one_le (h₁.one_le x y) (h₂.one_le x y)
  mul_le x z y := (mul_le_mul (h₁.mul_le x z y) (h₂.mul_le x z y) (h₂.nonneg _ _)
    (mul_nonneg (h₁.nonneg x z) (h₁.nonneg z y))).trans_eq (by ring)
  symm x y := by rw [h₁.symm x y, h₂.symm x y]
  diag x := by rw [h₁.diag x, h₂.diag x, mul_one]

/-- Nonnegative real power $(x, y) \mapsto w(x, y)^s$ ($s \ge 0$) of a kernel weight is a kernel
weight. -/
theorem IsKernelWeight.rpow (hw : IsKernelWeight w) {s : ℝ} (hs : 0 ≤ s) :
    IsKernelWeight (fun x y ↦ w x y ^ s) where
  one_le x y := Real.one_le_rpow (hw.one_le x y) hs
  mul_le x z y := (Real.rpow_le_rpow (hw.nonneg _ _) (hw.mul_le x z y) hs).trans_eq
    (Real.mul_rpow (hw.nonneg x z) (hw.nonneg z y))
  symm x y := by rw [hw.symm x y]
  diag x := by rw [hw.diag x, Real.one_rpow]

end KernelWeightAPI

/-- `constKernelWeight G` is left-invariant under any multiplication on $G$. -/
theorem isLeftInvariant_constKernelWeight (G : Type*) [Mul G] :
    IsLeftInvariant (constKernelWeight G) := by
  rw [isLeftInvariant_iff]; intro _ _ _; simp

/-- Every `leftInvariantKernel w` is left-invariant. -/
theorem isLeftInvariant_leftInvariantKernel {G : Type*} [Group G] (w : G → ℝ) :
    IsLeftInvariant (leftInvariantKernel w) := by
  rw [isLeftInvariant_iff]; intro g x y; simp [mul_inv_rev, mul_assoc]

/-- `leftInvariantKernel w` is a kernel weight if and only if `w` is a group weight. -/
theorem isKernelWeight_leftInvariantKernel_iff {G : Type*} [Group G] {w : G → ℝ} :
    IsKernelWeight (leftInvariantKernel w) ↔ IsGroupWeight w := by
  refine ⟨fun hw ↦ ⟨fun x ↦ ?_, fun x y ↦ ?_, fun x ↦ ?_, ?_⟩,
    fun hw ↦ ⟨fun x y ↦ ?_, fun x z y ↦ ?_, fun x y ↦ ?_, fun x ↦ ?_⟩⟩
  · simpa using hw.one_le 1 x
  · simpa using hw.mul_le x⁻¹ 1 y
  · simpa using hw.symm 1 x⁻¹
  · simpa using hw.diag 1
  · rw [leftInvariantKernel_apply]; exact hw.one_le (x⁻¹ * y)
  · have hmul : x⁻¹ * y = (x⁻¹ * z) * (z⁻¹ * y) := by simp [mul_assoc]
    rw [leftInvariantKernel_apply, leftInvariantKernel_apply, leftInvariantKernel_apply, hmul]
    exact hw.mul_le (x⁻¹ * z) (z⁻¹ * y)
  · have hinv : (x⁻¹ * y)⁻¹ = y⁻¹ * x := by simp [mul_inv_rev]
    rw [leftInvariantKernel_apply, leftInvariantKernel_apply, ← hinv, hw.map_inv]
  · simp [hw.map_one]

/-- A left-invariant kernel weight $w$ restricts on $(1, \cdot)$ to a group weight. -/
theorem isGroupWeight_of_isKernelWeight_of_isLeftInvariant {G : Type*} [Group G] {w : G → G → ℝ}
    (hw : IsKernelWeight w) (hinv : IsLeftInvariant w) : IsGroupWeight (fun x ↦ w 1 x) := by
  rw [← isKernelWeight_leftInvariantKernel_iff]
  rw [isLeftInvariant_iff] at hinv
  have heq : leftInvariantKernel (fun x ↦ w 1 x) = w := funext fun x ↦ funext fun y ↦ by
    rw [leftInvariantKernel_apply, ← hinv x 1 (x⁻¹ * y), mul_one, mul_inv_cancel_left]
  rw [heq]; exact hw

/-- A two-variable kernel $w : G \times G \to \mathbb{R}$ is both left-invariant and a kernel
weight if and only if it is induced by a group weight $w_0 : G \to \mathbb{R}$. -/
theorem isLeftInvariant_and_isKernelWeight_iff {G : Type*} [Group G] {w : G → G → ℝ} :
    IsLeftInvariant w ∧ IsKernelWeight w ↔
      ∃ w₀ : G → ℝ, IsGroupWeight w₀ ∧ w = leftInvariantKernel w₀ := by
  refine ⟨fun ⟨hinv, hw⟩ ↦ ⟨fun x ↦ w 1 x,
    isGroupWeight_of_isKernelWeight_of_isLeftInvariant hw hinv,
    funext fun x ↦ funext fun y ↦ ?_⟩, ?_⟩
  · rw [isLeftInvariant_iff] at hinv
    rw [leftInvariantKernel_apply, ← hinv x 1 (x⁻¹ * y), mul_one, mul_inv_cancel_left]
  · rintro ⟨w₀, hw₀, rfl⟩
    exact ⟨isLeftInvariant_leftInvariantKernel w₀,
      isKernelWeight_leftInvariantKernel_iff.mpr hw₀⟩

end KernelWeights

/-! ### Length Functions and Left-Invariant Metrics -/

section LengthMetrics

/-- Canonical integer-valued `GroupNorm G` induced by `Group.wordLength A` for any generating
subset $A \subseteq G$ satisfying $\langle A \rangle = G$. -/
noncomputable def wordLengthGroupNorm {G : Type*} [Group G] (A : Set G)
    (hA : Subgroup.closure A = ⊤) : GroupNorm G where
  toFun g := (Group.wordLength A g : ℝ)
  map_one' := by simp
  mul_le' x y := by exact_mod_cast Group.wordLength_mul_le hA x y
  inv' x := by simp
  eq_one_of_map_eq_zero' x hx :=
    (Group.wordLength_eq_zero_iff (hA ▸ Subgroup.mem_top x)).mp (Nat.cast_eq_zero.mp hx)

/-- Evaluation of `wordLengthGroupNorm`. -/
@[simp, grind =] lemma wordLengthGroupNorm_apply {G : Type*} [Group G] (A : Set G)
    (hA : Subgroup.closure A = ⊤) (g : G) :
    wordLengthGroupNorm A hA g = (Group.wordLength A g : ℝ) := by rfl

/-- Evaluation of the distance on `G` under `l.toSeminormedGroup`. -/
lemma dist_toSeminormedGroup {G : Type*} [Group G] (l : GroupSeminorm G) (x y : G) :
    @dist G l.toSeminormedGroup.toDist x y = l (x⁻¹ * y) := by rfl

/-- Evaluation of the distance on `G` under `l.toNormedGroup`. -/
lemma dist_toNormedGroup {G : Type*} [Group G] (l : GroupNorm G) (x y : G) :
    @dist G l.toNormedGroup.toDist x y = l (x⁻¹ * y) := by rfl

/-- Left multiplication on $G$ acts by isometries for the pseudometric induced by a
`GroupSeminorm G`. -/
theorem isIsometricSMul_of_groupSeminorm {G : Type*} [Group G] (l : GroupSeminorm G) :
    @IsIsometricSMul G G l.toSeminormedGroup.toPseudoMetricSpace.toPseudoEMetricSpace _ :=
  @NormedGroup.to_isIsometricSMul G l.toSeminormedGroup

/-- Left multiplication on $G$ acts by isometries for the metric induced by a `GroupNorm G`. -/
theorem isIsometricSMul_of_groupNorm {G : Type*} [Group G] (l : GroupNorm G) :
    @IsIsometricSMul G G l.toNormedGroup.toPseudoMetricSpace.toPseudoEMetricSpace _ :=
  @NormedGroup.to_isIsometricSMul G l.toNormedGroup.toSeminormedGroup

/-- If a `GroupNorm G` separates $1$ from $G \setminus \{1\}$ by a positive constant $\delta > 0$,
then `l.toNormedGroup` induces the discrete topology on $G$. -/
theorem discreteTopology_toNormedGroup_of_sep {G : Type*} [Group G] (l : GroupNorm G)
    (hsep : ∃ δ : ℝ, 0 < δ ∧ ∀ g : G, g ≠ 1 → δ ≤ l g) :
    @DiscreteTopology G l.toNormedGroup.toUniformSpace.toTopologicalSpace := by
  let _ : NormedGroup G := l.toNormedGroup
  obtain ⟨δ, hδ_pos, hδ⟩ := hsep
  refine discreteTopology_iff_isOpen_singleton.mpr fun x ↦ ?_
  have hball : Metric.ball x δ = {x} := by
    ext y
    simp only [Metric.mem_ball, Set.mem_singleton_iff]
    refine ⟨fun hy ↦ ?_, fun h ↦ h ▸ by simpa using hδ_pos⟩
    by_contra hne
    have hle := hδ (y⁻¹ * x) fun heq ↦ hne (inv_mul_eq_one.mp heq)
    rw [dist_toNormedGroup] at hy
    exact hle.not_gt hy
  exact hball ▸ Metric.isOpen_ball

/-- `(wordLengthGroupNorm A hA).toNormedGroup` always induces the discrete topology on $G$. -/
theorem discreteTopology_wordLengthGroupNorm {G : Type*} [Group G] (A : Set G)
    (hA : Subgroup.closure A = ⊤) :
    @DiscreteTopology G
      (wordLengthGroupNorm A hA).toNormedGroup.toUniformSpace.toTopologicalSpace := by
  refine discreteTopology_toNormedGroup_of_sep (wordLengthGroupNorm A hA)
    ⟨1, zero_lt_one, fun g hg ↦ ?_⟩
  have hne : Group.wordLength A g ≠ 0 := fun h0 ↦
    hg ((Group.wordLength_eq_zero_iff (hA ▸ Subgroup.mem_top g)).mp h0)
  rw [wordLengthGroupNorm_apply]
  exact_mod_cast Nat.pos_of_ne_zero hne

/-- `Group.WithWordDist A` always carries the discrete topology. -/
theorem discreteTopology_withWordDist {G : Type*} [Group G] (A : Set G)
    [hA : Fact (Subgroup.closure A = ⊤)] : DiscreteTopology (Group.WithWordDist A) := by
  refine discreteTopology_iff_isOpen_singleton.mpr fun x ↦ ?_
  have hball : Metric.ball x 1 = {x} := by
    ext y
    simp only [Metric.mem_ball, Group.dist_withWordDist, Group.wordDist_def,
      Set.mem_singleton_iff]
    refine ⟨fun hy ↦ ?_, fun h ↦ h ▸ by simp⟩
    have hlt : Group.wordLength A (y.toGroup⁻¹ * x.toGroup) < 1 := by exact_mod_cast hy
    have h0 : Group.wordLength A (y.toGroup⁻¹ * x.toGroup) = 0 := by omega
    exact Group.WithWordDist.ext
      (inv_mul_eq_one.mp ((Group.wordLength_eq_zero_iff (hA.out ▸ Subgroup.mem_top _)).mp h0))
  exact hball ▸ Metric.isOpen_ball

/-- Canonical isometry equivalence between `(G, (wordLengthGroupNorm A hA).toNormedGroup)` and
`Group.WithWordDist A` for any generating subset $A \subseteq G$. -/
noncomputable def normedGroupWordLengthEquiv {G : Type*} [Group G] (A : Set G)
    [hA : Fact (Subgroup.closure A = ⊤)] :
    let _ : NormedGroup G := (wordLengthGroupNorm A hA.out).toNormedGroup
    G ≃ᵢ Group.WithWordDist A :=
  let _ : NormedGroup G := (wordLengthGroupNorm A hA.out).toNormedGroup
  { toFun := Group.WithWordDist.ofGroup
    invFun := Group.WithWordDist.toGroup
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
      rw [Group.dist_withWordDist, Group.WithWordDist.toGroup_ofGroup,
        Group.WithWordDist.toGroup_ofGroup, Group.wordDist_def]
      exact (dist_toNormedGroup (wordLengthGroupNorm A hA.out) x y).symm }

/-- Evaluation of `normedGroupWordLengthEquiv`. -/
@[simp, grind =] lemma normedGroupWordLengthEquiv_apply {G : Type*} [Group G] (A : Set G)
    [hA : Fact (Subgroup.closure A = ⊤)] (x : G) :
    normedGroupWordLengthEquiv A x = .ofGroup x := by rfl

/-- Evaluation of the inverse of `normedGroupWordLengthEquiv`. -/
@[simp, grind =] lemma normedGroupWordLengthEquiv_symm_apply {G : Type*} [Group G] (A : Set G)
    [hA : Fact (Subgroup.closure A = ⊤)] (x : Group.WithWordDist A) :
    (@IsometryEquiv.symm G (Group.WithWordDist A)
      (wordLengthGroupNorm A hA.out).toNormedGroup.toPseudoMetricSpace.toPseudoEMetricSpace _
      (normedGroupWordLengthEquiv A)) x = x.toGroup := by rfl

end LengthMetrics

/-! ### Classic Weight Examples: Polynomial and Sub-Exponential Weights -/

section ClassicWeights

/-- At exponent $s = 0$, `polynomialWeight 0` reduces to `constKernelWeight X`. -/
@[simp] lemma polynomialWeight_zero {X : Type*} [PseudoMetricSpace X] :
    polynomialWeight (X := X) 0 = constKernelWeight X := by ext x y; simp [polynomialWeight_apply]

/-- On the diagonal, `polynomialWeight s x x = 1` for every exponent $s \in \mathbb{R}$. -/
lemma polynomialWeight_self {X : Type*} [PseudoMetricSpace X] (s : ℝ) (x : X) :
    polynomialWeight s x x = 1 := by simp [polynomialWeight_apply]

/-- For every $s \ge 0$, `polynomialWeight s` is a kernel weight. -/
theorem isKernelWeight_polynomialWeight {X : Type*} [PseudoMetricSpace X] {s : ℝ} (hs : 0 ≤ s) :
    IsKernelWeight (polynomialWeight (X := X) s) where
  one_le x y := by
    rw [polynomialWeight_apply]
    exact Real.one_le_rpow (by linarith [dist_nonneg (x := x) (y := y)]) hs
  mul_le x z y := by
    rw [polynomialWeight_apply, polynomialWeight_apply, polynomialWeight_apply]
    have hxz : 0 ≤ dist x z := dist_nonneg; have hzy : 0 ≤ dist z y := dist_nonneg
    have hbase : 1 + dist x y ≤ (1 + dist x z) * (1 + dist z y) := by
      have := dist_triangle x z y; nlinarith
    exact (Real.rpow_le_rpow (by linarith [dist_nonneg (x := x) (y := y)]) hbase hs).trans_eq
      (Real.mul_rpow (by linarith) (by linarith))
  symm x y := by simp [dist_comm]
  diag x := by simp

/-- On a group with a left-invariant pseudometric, `polynomialWeight s` is left-invariant. -/
theorem isLeftInvariant_polynomialWeight {G : Type*} [Group G] [PseudoMetricSpace G]
    [IsIsometricSMul G G] (s : ℝ) : IsLeftInvariant (polynomialWeight (X := G) s) := by
  rw [isLeftInvariant_iff]; intro g x y; simp [dist_mul_left]

/-- For every $s \ge 0$, `polynomialGroupWeight l s` is a group weight. -/
theorem isGroupWeight_polynomialGroupWeight {G : Type*} [Group G] (l : GroupSeminorm G) {s : ℝ}
    (hs : 0 ≤ s) : IsGroupWeight (polynomialGroupWeight l s) where
  one_le x := by
    rw [polynomialGroupWeight_apply]
    exact Real.one_le_rpow (by linarith [apply_nonneg l x]) hs
  mul_le x y := by
    rw [polynomialGroupWeight_apply, polynomialGroupWeight_apply, polynomialGroupWeight_apply]
    have hx := apply_nonneg l x; have hy := apply_nonneg l y
    have hbase : 1 + l (x * y) ≤ (1 + l x) * (1 + l y) := by
      have := map_mul_le_add l x y; nlinarith
    exact (Real.rpow_le_rpow (by linarith [apply_nonneg l (x * y)]) hbase hs).trans_eq
      (Real.mul_rpow (by linarith) (by linarith))
  map_inv x := by simp [map_inv_eq_map l]
  map_one := by simp [map_one_eq_zero l]

/-- On a group equipped with `l.toSeminormedGroup`, `polynomialWeight s` coincides with
`leftInvariantKernel (polynomialGroupWeight l s)`. -/
theorem polynomialWeight_toSeminormedGroup_eq {G : Type*} [Group G] (l : GroupSeminorm G)
    (s : ℝ) :
    @polynomialWeight G l.toSeminormedGroup.toPseudoMetricSpace s =
      leftInvariantKernel (polynomialGroupWeight l s) :=
  funext fun x ↦ funext fun y ↦ by
    rw [@polynomialWeight_apply G l.toSeminormedGroup.toPseudoMetricSpace,
      leftInvariantKernel_apply, polynomialGroupWeight_apply, dist_toSeminormedGroup]

/-- On a group equipped with `l.toNormedGroup`, `polynomialWeight s` coincides with
`leftInvariantKernel (polynomialGroupWeight l.toGroupSeminorm s)`. -/
theorem polynomialWeight_toNormedGroup_eq {G : Type*} [Group G] (l : GroupNorm G) (s : ℝ) :
    @polynomialWeight G l.toNormedGroup.toPseudoMetricSpace s =
      leftInvariantKernel (polynomialGroupWeight l.toGroupSeminorm s) :=
  funext fun x ↦ funext fun y ↦ by
    rw [@polynomialWeight_apply G l.toNormedGroup.toPseudoMetricSpace,
      leftInvariantKernel_apply, polynomialGroupWeight_apply, dist_toNormedGroup]; rfl

/-- Sharpness check: if $s < 0$ and $X$ has two points at positive distance, `polynomialWeight s`
is not a kernel weight. -/
theorem not_isKernelWeight_polynomialWeight_of_neg {X : Type*} [PseudoMetricSpace X] {s : ℝ}
    (hs : s < 0) (hXY : ∃ x y : X, 0 < dist x y) :
    ¬ IsKernelWeight (polynomialWeight (X := X) s) := fun hw ↦ by
  obtain ⟨x, y, hdist⟩ := hXY
  have h1 := hw.one_le x y
  rw [polynomialWeight_apply] at h1
  exact (Real.rpow_lt_one_of_one_lt_of_neg (by linarith) hs).not_ge h1

private lemma rpow_add_le_add_rpow {a b β : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) : (a + b) ^ β ≤ a ^ β + b ^ β := by
  have hle : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x ≤ x ^ β := fun x hx0 hx1 ↦ by
    rcases eq_or_lt_of_le hx0 with rfl | hxpos
    · simp [Real.zero_rpow hβ₀.ne']
    · simpa using Real.rpow_le_rpow_of_exponent_ge hxpos hx1 hβ₁
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hs0 | hspos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0, Real.zero_rpow hβ₀.ne']
  · have hs_rpow : 0 < (a + b) ^ β := Real.rpow_pos_of_pos hspos β
    have h1 := hle (a / (a + b)) (div_nonneg ha hspos.le)
      ((div_le_one hspos).mpr (le_add_of_nonneg_right hb))
    have h2 := hle (b / (a + b)) (div_nonneg hb hspos.le)
      ((div_le_one hspos).mpr (le_add_of_nonneg_left ha))
    rw [Real.div_rpow ha hspos.le] at h1
    rw [Real.div_rpow hb hspos.le] at h2
    have hsum : (a + b) / (a + b) ≤ (a ^ β + b ^ β) / (a + b) ^ β := by
      rw [add_div, add_div]; exact add_le_add h1 h2
    rw [div_self hspos.ne', one_le_div hs_rpow] at hsum
    exact hsum

/-- For $\alpha > 0$ and $0 < \beta < 1$, `subExponentialWeight α β` is a kernel weight. -/
theorem isKernelWeight_subExponentialWeight {X : Type*} [PseudoMetricSpace X] {α β : ℝ}
    (hα : 0 < α) (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    IsKernelWeight (subExponentialWeight (X := X) α β) where
  one_le x y := by
    rw [subExponentialWeight_apply]
    exact Real.one_le_exp (mul_nonneg hα.le (Real.rpow_nonneg dist_nonneg β))
  mul_le x z y := by
    rw [subExponentialWeight_apply, subExponentialWeight_apply, subExponentialWeight_apply]
    have htri := (Real.rpow_le_rpow dist_nonneg (dist_triangle x z y) hβ₀.le).trans
      (rpow_add_le_add_rpow dist_nonneg dist_nonneg hβ₀ hβ₁.le)
    have hexp := mul_le_mul_of_nonneg_left htri hα.le
    rw [mul_add] at hexp
    exact (Real.exp_le_exp.mpr hexp).trans_eq (Real.exp_add _ _)
  symm x y := by simp [dist_comm]
  diag x := by simp [Real.zero_rpow hβ₀.ne']

/-- On a group with a left-invariant pseudometric, `subExponentialWeight α β` is left-invariant. -/
theorem isLeftInvariant_subExponentialWeight {G : Type*} [Group G] [PseudoMetricSpace G]
    [IsIsometricSMul G G] (α β : ℝ) : IsLeftInvariant (subExponentialWeight (X := G) α β) := by
  rw [isLeftInvariant_iff]; intro g x y; simp [dist_mul_left]

/-- For $\alpha > 0$ and $0 < \beta < 1$, `subExponentialGroupWeight l α β` is a group weight. -/
theorem isGroupWeight_subExponentialGroupWeight {G : Type*} [Group G] (l : GroupSeminorm G)
    {α β : ℝ} (hα : 0 < α) (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    IsGroupWeight (subExponentialGroupWeight l α β) where
  one_le x := by
    rw [subExponentialGroupWeight_apply]
    exact Real.one_le_exp (mul_nonneg hα.le (Real.rpow_nonneg (apply_nonneg l x) β))
  mul_le x y := by
    rw [subExponentialGroupWeight_apply, subExponentialGroupWeight_apply,
      subExponentialGroupWeight_apply]
    have htri := (Real.rpow_le_rpow (apply_nonneg l (x * y)) (map_mul_le_add l x y) hβ₀.le).trans
      (rpow_add_le_add_rpow (apply_nonneg l x) (apply_nonneg l y) hβ₀ hβ₁.le)
    have hexp := mul_le_mul_of_nonneg_left htri hα.le
    rw [mul_add] at hexp
    exact (Real.exp_le_exp.mpr hexp).trans_eq (Real.exp_add _ _)
  map_inv x := by simp [map_inv_eq_map l]
  map_one := by simp [map_one_eq_zero l, Real.zero_rpow hβ₀.ne']

/-- On a group equipped with `l.toSeminormedGroup`, `subExponentialWeight α β` coincides with
`leftInvariantKernel (subExponentialGroupWeight l α β)`. -/
theorem subExponentialWeight_toSeminormedGroup_eq {G : Type*} [Group G] (l : GroupSeminorm G)
    (α β : ℝ) :
    @subExponentialWeight G l.toSeminormedGroup.toPseudoMetricSpace α β =
      leftInvariantKernel (subExponentialGroupWeight l α β) :=
  funext fun x ↦ funext fun y ↦ by
    rw [@subExponentialWeight_apply G l.toSeminormedGroup.toPseudoMetricSpace,
      leftInvariantKernel_apply, subExponentialGroupWeight_apply, dist_toSeminormedGroup]

/-- On a group equipped with `l.toNormedGroup`, `subExponentialWeight α β` coincides with
`leftInvariantKernel (subExponentialGroupWeight l.toGroupSeminorm α β)`. -/
theorem subExponentialWeight_toNormedGroup_eq {G : Type*} [Group G] (l : GroupNorm G)
    (α β : ℝ) :
    @subExponentialWeight G l.toNormedGroup.toPseudoMetricSpace α β =
      leftInvariantKernel (subExponentialGroupWeight l.toGroupSeminorm α β) :=
  funext fun x ↦ funext fun y ↦ by
    rw [@subExponentialWeight_apply G l.toNormedGroup.toPseudoMetricSpace,
      leftInvariantKernel_apply, subExponentialGroupWeight_apply, dist_toNormedGroup]; rfl

/-- Sharpness check on `Multiplicative ℤ`: for $\alpha > 0$ and $\beta > 1$,
`subExponentialWeight α β` is not a kernel weight. -/
theorem not_isKernelWeight_subExponentialWeight_multiplicative_int_of_one_lt {α β : ℝ}
    (hα : 0 < α) (hβ : 1 < β) :
    ¬ IsKernelWeight (subExponentialWeight (X := Multiplicative ℤ) α β) := fun hw ↦ by
  have hmul := hw.mul_le 1 (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 2)
  have hd02 : dist (1 : Multiplicative ℤ) (Multiplicative.ofAdd 2) = 2 := by
    rw [← dist_toAdd]; change dist (0 : ℤ) (2 : ℤ) = 2; rw [Int.dist_eq]; norm_num
  have hd01 : dist (1 : Multiplicative ℤ) (Multiplicative.ofAdd 1) = 1 := by
    rw [← dist_toAdd]; change dist (0 : ℤ) (1 : ℤ) = 1; rw [Int.dist_eq]; norm_num
  have hd12 : dist (Multiplicative.ofAdd (1 : ℤ)) (Multiplicative.ofAdd 2) = 1 := by
    rw [← dist_toAdd]; change dist (1 : ℤ) (2 : ℤ) = 1; rw [Int.dist_eq]; norm_num
  simp only [subExponentialWeight_apply, hd02, hd01, hd12, Real.one_rpow, mul_one,
    ← Real.exp_add, Real.exp_le_exp] at hmul
  have hlt : (2 : ℝ) < (2 : ℝ) ^ β := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hβ
  exact hlt.not_ge (by nlinarith : (2 : ℝ) ^ β ≤ 2)

end ClassicWeights

end Papers.arxiv_2506_18908

end
